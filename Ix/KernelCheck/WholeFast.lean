module

public import Ix.HostAdmission
public import Ix.KernelCheck.Stream
import Ix.KernelCheck.PhaseAPar
import IxCK.Kernel.Verify.Cached.KnotCongr
import all Init.Util
import all Init.Data.Array.QSort.Basic
import all IxCK.Address.Core
import all IxCK.Ixon.Types.Kinds
import all Ix.Common

/-! # Single-Pass Certified Whole-Artifact Admission (`Ix.KernelCheck.WholeFast`)

Eliminates redundant multi-pass `B2M16` authentication (`3× → 1×`), redundant
`.ixe` constant decoding (`6× → 1×`), redundant sequential `readStream`
(`2× → 1×`, parallelized across workers), and unmarked Phase-B execution in
`ixck check` while constructing the **exact same kernel-verified**
`Ix.HostAdmission.Checked statement artifact limits` (with genuine
`Artifact.Receipt` / `Artifact.TierReceipt` and `statementOf` equality proof,
zero `sorry`, zero custom axioms, zero unsafe coercions). -/

public section

namespace Ix.KernelCheck.WholeFast

open Ix.Kernel Ix.Kernel.Admission Ix.Kernel.Reader Ix.RoleBinding
open Benchmarks.Kernel.CheckIxeStep

-- Lean v4.37.1 requires a closed `Nonempty` witness for `unsafe Runtime.markPersistent`.
local instance {α : Type} : Nonempty (α → BaseIO α) := ⟨pure⟩

/-! ## O(1) Pointer-First Equality & Helpers -/

@[expose, inline] def byteArrayEqPtr (a b : ByteArray) : Bool :=
  withPtrEq a b (fun _ => decide (a = b)) (fun h => by subst h; simp)

theorem byteArrayEqPtr_eq (a b : ByteArray) : byteArrayEqPtr a b = decide (a = b) := rfl

theorem byteArray_eq_of_eqPtr {a b : ByteArray} (h : byteArrayEqPtr a b = true) : a = b :=
  of_decide_eq_true (byteArrayEqPtr_eq a b ▸ h)

/-- Decidable equality witness for `Admission.Limits` (without modifying `IxCK`). -/
def limitsEq (a b : Limits) : Option (PLift (a = b)) :=
  match a, b with
  | ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ =>
    if h1 : a1 = b1 then if h2 : a2 = b2 then if h3 : a3 = b3 then if h4 : a4 = b4 then
    if h5 : a5 = b5 then if h6 : a6 = b6 then if h7 : a7 = b7 then if h8 : a8 = b8 then
      some ⟨by subst h1 h2 h3 h4 h5 h6 h7 h8; rfl⟩
    else none else none else none else none else none else none else none else none

private def markPersistentAny {α : Type} (x : α) : BaseIO Unit := do
  let _ ← unsafe Runtime.markPersistent x
  pure ()

/-- Pure value-level lifetime retainer (no `IO.Ref`, no `lean_mark_mt`):
holds large intermediate structures alive across `finishCheckExit`'s `_exit`,
eliminating both synchronous single-threaded `lean_dec` cascades and
`IO.mkRef` -> `lean_mark_mt` bursts. -/
inductive KeepItem where
  | store (x : RecordStore)
  | rawArr (x : Array (Address × ByteArray))
  | addrs (x : Array Address)
  | addrList (x : List Address)
  | addrSet (x : Std.HashSet Address)
  | recArr (x : Array (Address × Ixon.Constant))
  | constList (x : List (Address × Ixon.Constant))
  | tierArr (x : Array (Nat × Address × Ixon.Constant))
  | decls (x : Array (Declaration .anon))
  | tierDecls (x : Array (Nat × Tier.TierDecl .anon))
  | pend (x : Array (Ix.Kernel.Cached.PendingCheck .anon))
  | state (x : State .anon)
  | ctx (x : Ctx .anon)
  | prepared (x : Artifact.PreparedRecords)
  | recIndex (x : RecIndex)
  | extraMap (x : Std.HashMap Address (Array Address))
  | fenv (x : FEnv .anon)
  | env (x : Ixon.Env)
  | namedRows (x : Array Ixon.NamedRow)

private def runPar {α : Type} (workers : Nat) (f : Unit → α) : Task α :=
  if workers > 1 then Task.spawn f else Task.pure (f ())

private theorem runPar_get {α : Type} (workers : Nat) (f : Unit → α) :
    (runPar workers f).get = f () := by
  unfold runPar
  split <;> rfl

private def chunksOfList {α : Type} (c : Nat) : List α → List (List α)
  | [] => []
  | a :: l => (a :: l.take c) :: chunksOfList c (l.drop c)
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

private theorem chunksOfList_flatten {α : Type} (c : Nat) :
    ∀ (l : List α), (chunksOfList c l).flatten = l
  | [] => by simp [chunksOfList]
  | a :: l => by
    rw [chunksOfList, List.flatten_cons, chunksOfList_flatten c (l.drop c),
      List.cons_append, List.take_append_drop]
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

private theorem spawn_get_eq {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl

private def findSomeParList {α β : Type} (workers : Nat) (f : α → Option β) (xs : List α) : Option β :=
  if workers ≤ 1 || xs.length ≤ 512 then
    xs.findSome? f
  else
    let chunk := Nat.max 256 ((xs.length + workers - 1) / workers)
    let tasks := (chunksOfList (chunk - 1) xs).map fun c => Task.spawn fun _ => c.findSome? f
    tasks.findSome? Task.get

private theorem findSome?_append_eq {α β : Type} (f : α → Option β) :
    ∀ (l₁ l₂ : List α), (l₁ ++ l₂).findSome? f = (l₁.findSome? f).or (l₂.findSome? f)
  | [], _ => rfl
  | a :: rest, l₂ => by
    simp only [List.cons_append, List.findSome?_cons]
    cases f a with
    | none => exact findSome?_append_eq f rest l₂
    | some b => rfl

private theorem findSome?_flatten_eq {α β : Type} (f : α → Option β) :
    ∀ (cs : List (List α)), (cs.map (·.findSome? f)).findSome? id = cs.flatten.findSome? f
  | [] => rfl
  | c :: rest => by
    rw [List.map_cons, List.findSome?_cons, List.flatten_cons, findSome?_append_eq]
    cases hc : c.findSome? f with
    | none => exact findSome?_flatten_eq f rest
    | some b => rfl

private theorem findSomeParList_eq {α β : Type} (workers : Nat) (f : α → Option β) (xs : List α) :
    findSomeParList workers f xs = xs.findSome? f := by
  unfold findSomeParList
  split
  · rfl
  · have h1 : ((chunksOfList (Nat.max 256 ((xs.length + workers - 1) / workers) - 1) xs).map
        fun c => Task.spawn fun _ => c.findSome? f).findSome? Task.get =
      ((chunksOfList (Nat.max 256 ((xs.length + workers - 1) / workers) - 1) xs).map
        (·.findSome? f)).findSome? id := by
      generalize chunksOfList (Nat.max 256 ((xs.length + workers - 1) / workers) - 1) xs = cs
      induction cs with
      | nil => rfl
      | cons c rest ih =>
        simp only [List.map_cons, List.findSome?_cons, spawn_get_eq, id_eq]
        cases c.findSome? f <;> simp [ih]
    rw [h1, findSome?_flatten_eq, chunksOfList_flatten]

private def findSomeArrayRange {α β : Type} (f : α → Option β) (arr : Array α) (lo hi : Nat) :
    Option β :=
  if h : lo < hi then
    if hlt : lo < arr.size then
      match f arr[lo] with
      | some b => some b
      | none => findSomeArrayRange f arr (lo + 1) hi
    else none
  else none
termination_by hi - lo

private theorem findSomeArrayRange_eq {α β : Type} (f : α → Option β) (arr : Array α) (lo hi : Nat) :
    findSomeArrayRange f arr lo hi = ((arr.toList.drop lo).take (hi - lo)).findSome? f := by
  unfold findSomeArrayRange
  by_cases h : lo < hi
  · simp only [h, ↓reduceDIte]
    by_cases hlt : lo < arr.size
    · simp only [hlt, ↓reduceDIte]
      have hdrop : arr.toList.drop lo = arr[lo] :: arr.toList.drop (lo + 1) := by
        have hlen : lo < arr.toList.length := by simpa using hlt
        rw [List.drop_eq_getElem_cons hlen]; rfl
      have hsub : hi - lo = (hi - (lo + 1)) + 1 := by omega
      rw [hdrop, hsub, List.take_succ_cons, List.findSome?_cons]
      cases hf : f arr[lo] with
      | some b => rfl
      | none => exact findSomeArrayRange_eq f arr (lo + 1) hi
    · simp only [hlt, ↓reduceDIte]
      have hge : arr.toList.length ≤ lo := by simp; omega
      rw [List.drop_eq_nil_of_le hge, List.take_nil]; rfl
  · simp only [h, ↓reduceDIte]
    have h0 : hi - lo = 0 := by omega
    rw [h0, List.take_zero]; rfl
termination_by hi - lo

private def rangesOf (step hi lo : Nat) : List (Nat × Nat) :=
  if lo < hi then
    let nxt := Nat.min hi (lo + step + 1)
    (lo, nxt) :: rangesOf step hi nxt
  else []
termination_by hi - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

private theorem take_append_drop_take {α : Type} (l : List α) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    (l.drop lo).take (mid - lo) ++ (l.drop mid).take (hi - mid) = (l.drop lo).take (hi - lo) := by
  have hmid : l.drop mid = (l.drop lo).drop (mid - lo) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hmid]
  have hadd : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [hadd, List.take_add]

private theorem rangesOf_flatten {α : Type} (l : List α) (step hi lo : Nat) :
    ((rangesOf step hi lo).map fun (a, b) => (l.drop a).take (b - a)).flatten =
      (l.drop lo).take (hi - lo) := by
  unfold rangesOf
  by_cases h : lo < hi
  · simp only [h, ↓reduceIte, List.map_cons, List.flatten_cons]
    rw [rangesOf_flatten l step hi (Nat.min hi (lo + step + 1))]
    exact take_append_drop_take l (Nat.le_min.mpr ⟨Nat.le_of_lt h, by omega⟩) (Nat.min_le_left _ _)
  · simp only [h, ↓reduceIte, List.map_nil, List.flatten_nil]
    have h0 : hi - lo = 0 := by omega
    rw [h0, List.take_zero]
termination_by hi - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

private def findSomeParArray {α β : Type} (workers : Nat) (f : α → Option β) (arr : Array α) :
    Option β :=
  if workers ≤ 1 || arr.size ≤ 512 then
    findSomeArrayRange f arr 0 arr.size
  else
    let chunk := Nat.max 256 ((arr.size + workers - 1) / workers)
    let tasks := (rangesOf (chunk - 1) arr.size 0).map fun (lo, hi) =>
      Task.spawn fun _ => findSomeArrayRange f arr lo hi
    tasks.findSome? Task.get

private theorem findSomeParArray_eq {α β : Type} (workers : Nat) (f : α → Option β) (arr : Array α) :
    findSomeParArray workers f arr = arr.toList.findSome? f := by
  unfold findSomeParArray
  split
  · rw [findSomeArrayRange_eq, List.drop_zero, Nat.sub_zero,
      List.take_of_length_le (by simp)]
  · dsimp only
    have h1 : ∀ (rs : List (Nat × Nat)),
        (rs.map fun (lo, hi) => Task.spawn fun _ => findSomeArrayRange f arr lo hi).findSome? Task.get =
        ((rs.map fun (lo, hi) => (arr.toList.drop lo).take (hi - lo)).map (·.findSome? f)).findSome? id := by
      intro rs
      induction rs with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨lo, hi⟩
        rw [List.map_cons, List.findSome?_cons, List.map_cons, List.map_cons,
          List.findSome?_cons, spawn_get_eq, id_eq, findSomeArrayRange_eq]
        cases ((arr.toList.drop lo).take (hi - lo)).findSome? f
        · exact ih
        · rfl
    rw [h1, findSome?_flatten_eq, rangesOf_flatten, List.drop_zero, Nat.sub_zero,
      List.take_of_length_le (by simp)]

private theorem hashSet_foldl_insert_contains {α β : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] (g : β → α) :
    ∀ (xs : List β) (s₁ s₂ : Std.HashSet α),
      (∀ x, s₁.contains x = s₂.contains x) →
      ∀ x, (xs.foldl (fun s b => s.insert (g b)) s₁).contains x =
           (xs.foldl (fun s b => s.insert (g b)) s₂).contains x
  | [], _, _, h, x => h x
  | b :: rest, s₁, s₂, h, x => by
    simp only [List.foldl_cons]
    refine hashSet_foldl_insert_contains g rest (s₁.insert (g b)) (s₂.insert (g b)) ?_ x
    intro y; simp only [Std.HashSet.contains_insert, h y]

/-- 32 KB L1d-resident 2-probe byte-Bloom filter (`0` = absent, `1` = present)
for `fenceOfPar`: rejects 98.9% of all 5M `c.refs` in 1–2 byte loads with zero
bitwise masking and zero `Std.HashSet` probes. -/
private def bloomSize : Nat := 32768

private def bloomEmpty : ByteArray := ByteArray.mk (Array.replicate bloomSize 0)

private theorem bloomEmpty_size : bloomEmpty.size = bloomSize := by
  simp [bloomEmpty, ByteArray.size]

@[inline] private def bloomIdx1 (a : @& Address) : Nat :=
  let h := a.hash
  if _ : 1 < h.size then
    (h.get 0 (by omega)).toNat ||| (((h.get 1 (by omega)).toNat &&& 0x7F) <<< 8)
  else 0

@[inline] private def bloomIdx2 (a : @& Address) : Nat :=
  let h := a.hash
  if _ : 3 < h.size then
    (h.get 2 (by omega)).toNat ||| (((h.get 3 (by omega)).toNat &&& 0x7F) <<< 8)
  else 0

private theorem bloomIdx_lt (b0 b1 : UInt8) :
    (b0.toNat ||| ((b1.toNat &&& 0x7F) <<< 8)) < bloomSize := by
  have h0 : b0.toNat < 256 := b0.toNat_lt
  have h1le : (b1.toNat &&& 0x7F) ≤ 0x7F := Nat.and_le_right
  have hOr : (b0.toNat ||| ((b1.toNat &&& 0x7F) <<< 8)) < 2 ^ 15 := by
    apply Nat.or_lt_two_pow
    · omega
    · rw [Nat.shiftLeft_eq]; omega
  simpa [bloomSize] using hOr

private theorem bloomIdx1_lt (a : Address) : bloomIdx1 a < bloomSize := by
  unfold bloomIdx1; dsimp only; split
  · exact bloomIdx_lt _ _
  · decide

private theorem bloomIdx2_lt (a : Address) : bloomIdx2 a < bloomSize := by
  unfold bloomIdx2; dsimp only; split
  · exact bloomIdx_lt _ _
  · decide

@[inline] private def bloomSetByte (b : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < b.size then b.set idx 1 h else b

private theorem bloomSetByte_size (b : ByteArray) (idx : Nat) :
    (bloomSetByte b idx).size = b.size := by
  unfold bloomSetByte
  split
  · cases b; simp [ByteArray.set, ByteArray.size]
  · rfl

private theorem bloomSetByte_get_ne_zero (b : ByteArray) (idx j : Nat) (h : j < b.size)
    (hj : b.get j h ≠ 0) :
    (bloomSetByte b idx).get j (by rw [bloomSetByte_size]; exact h) ≠ 0 := by
  unfold bloomSetByte
  split
  · next hidx =>
    cases b with
    | mk data =>
      by_cases heq : idx = j
      · subst heq; simp [ByteArray.set, ByteArray.get]
      · simpa [ByteArray.set, ByteArray.get, Array.getElem_set_ne hidx h heq] using hj
  · exact hj

private theorem bloomSetByte_get_self (b : ByteArray) (idx : Nat) (h : idx < b.size) :
    (bloomSetByte b idx).get idx (by rw [bloomSetByte_size]; exact h) ≠ 0 := by
  unfold bloomSetByte
  simp only [h, ↓reduceDIte]
  cases b; simp [ByteArray.set, ByteArray.get]

@[inline] private def bloomInsert (b : ByteArray) (a : Address) : ByteArray :=
  bloomSetByte (bloomSetByte b (bloomIdx1 a)) (bloomIdx2 a)

private theorem bloomInsert_size (b : ByteArray) (a : Address) :
    (bloomInsert b a).size = b.size := by
  unfold bloomInsert
  rw [bloomSetByte_size, bloomSetByte_size]

@[inline] private def bloomMayContain (b : @& ByteArray) (a : @& Address) : Bool :=
  let i1 := bloomIdx1 a
  if h1 : i1 < b.size then
    if b.get i1 h1 != 0 then
      let i2 := bloomIdx2 a
      if h2 : i2 < b.size then b.get i2 h2 != 0 else true
    else false
  else true

private theorem bloomMayContain_mono (b : ByteArray) (a x : Address)
    (hx : bloomMayContain b x = true) :
    bloomMayContain (bloomInsert b a) x = true := by
  unfold bloomMayContain at hx ⊢
  have hsz : (bloomInsert b a).size = b.size := bloomInsert_size b a
  by_cases h1 : bloomIdx1 x < b.size
  · have h1' : bloomIdx1 x < (bloomInsert b a).size := hsz ▸ h1
    simp only [h1, ↓reduceDIte] at hx
    simp only [h1', ↓reduceDIte]
    by_cases hg1 : (b.get (bloomIdx1 x) h1 != 0) = true
    · simp only [hg1, ↓reduceIte] at hx
      have hne1 : b.get (bloomIdx1 x) h1 ≠ 0 := by simpa using hg1
      have hne1' : (bloomInsert b a).get (bloomIdx1 x) h1' ≠ 0 := by
        unfold bloomInsert
        exact bloomSetByte_get_ne_zero _ _ _ _ (bloomSetByte_get_ne_zero _ _ _ h1 hne1)
      have hg1' : ((bloomInsert b a).get (bloomIdx1 x) h1' != 0) = true := by simpa using hne1'
      simp only [hg1', ↓reduceIte]
      by_cases h2 : bloomIdx2 x < b.size
      · have h2' : bloomIdx2 x < (bloomInsert b a).size := hsz ▸ h2
        simp only [h2, ↓reduceDIte] at hx
        simp only [h2', ↓reduceDIte]
        have hne2 : b.get (bloomIdx2 x) h2 ≠ 0 := by simpa using hx
        have hne2' : (bloomInsert b a).get (bloomIdx2 x) h2' ≠ 0 := by
          unfold bloomInsert
          exact bloomSetByte_get_ne_zero _ _ _ _ (bloomSetByte_get_ne_zero _ _ _ h2 hne2)
        simpa using hne2'
      · have h2' : ¬ bloomIdx2 x < (bloomInsert b a).size := hsz ▸ h2
        simp only [h2', ↓reduceDIte]
    · simp [hg1] at hx
  · have h1' : ¬ bloomIdx1 x < (bloomInsert b a).size := hsz ▸ h1
    simp only [h1', ↓reduceDIte]

private theorem bloomMayContain_self (b : ByteArray) (hb : b.size = bloomSize) (a : Address) :
    bloomMayContain (bloomInsert b a) a = true := by
  unfold bloomMayContain
  have hsz : (bloomInsert b a).size = bloomSize := (bloomInsert_size b a).trans hb
  have h1 : bloomIdx1 a < (bloomInsert b a).size := hsz ▸ bloomIdx1_lt a
  have h2 : bloomIdx2 a < (bloomInsert b a).size := hsz ▸ bloomIdx2_lt a
  have h1b : bloomIdx1 a < b.size := hb ▸ bloomIdx1_lt a
  have h2b : bloomIdx2 a < (bloomSetByte b (bloomIdx1 a)).size := by
    rw [bloomSetByte_size, hb]; exact bloomIdx2_lt a
  have hg1 : ((bloomInsert b a).get (bloomIdx1 a) h1 != 0) = true := by
    have hne : (bloomInsert b a).get (bloomIdx1 a) h1 ≠ 0 := by
      unfold bloomInsert
      exact bloomSetByte_get_ne_zero _ _ _ _ (bloomSetByte_get_self b (bloomIdx1 a) h1b)
    simpa using hne
  have hg2 : ((bloomInsert b a).get (bloomIdx2 a) h2 != 0) = true := by
    have hne : (bloomInsert b a).get (bloomIdx2 a) h2 ≠ 0 := by
      unfold bloomInsert
      exact bloomSetByte_get_self _ (bloomIdx2 a) h2b
    simpa using hne
  simp only [h1, ↓reduceDIte, hg1, ↓reduceIte, h2, hg2]

/-- 16 KiB L1d-resident 2-probe bit-Bloom filter (131,072 bits = 16,384 bytes):
for ~15k non-trivial keys (`byA`), achieves a ~4% false-positive rate in 2 bit
tests, rejecting ~96% of plain singleton refs in L1d without probing `byA`. -/
private def bitBloomBytes : Nat := 16384

private def bitBloomEmpty : ByteArray := ByteArray.mk (Array.replicate bitBloomBytes 0)

private theorem bitBloomEmpty_size : bitBloomEmpty.size = bitBloomBytes := by
  simp [bitBloomEmpty, ByteArray.size]

@[inline] private def bitBloomPos1 (a : @& Address) : Nat × UInt8 :=
  let h := a.hash
  if _ : 2 < h.size then
    let byteIdx := (h.get 0 (by omega)).toNat ||| (((h.get 1 (by omega)).toNat &&& 0x3F) <<< 8)
    let bitMask : UInt8 := (1 : UInt8) <<< (h.get 2 (by omega) &&& 7)
    (byteIdx, bitMask)
  else (0, 1)

@[inline] private def bitBloomPos2 (a : @& Address) : Nat × UInt8 :=
  let h := a.hash
  if _ : 5 < h.size then
    let byteIdx := (h.get 3 (by omega)).toNat ||| (((h.get 4 (by omega)).toNat &&& 0x3F) <<< 8)
    let bitMask : UInt8 := (1 : UInt8) <<< (h.get 5 (by omega) &&& 7)
    (byteIdx, bitMask)
  else (0, 1)

private theorem bitBloomByteIdx_lt (b0 b1 : UInt8) :
    (b0.toNat ||| ((b1.toNat &&& 0x3F) <<< 8)) < bitBloomBytes := by
  have h0 : b0.toNat < 256 := b0.toNat_lt
  have h1le : (b1.toNat &&& 0x3F) ≤ 0x3F := Nat.and_le_right
  have hOr : (b0.toNat ||| ((b1.toNat &&& 0x3F) <<< 8)) < 2 ^ 14 := by
    apply Nat.or_lt_two_pow
    · omega
    · rw [Nat.shiftLeft_eq]; omega
  simpa [bitBloomBytes] using hOr

private theorem bitBloomMask_ne_zero (b : UInt8) : ((1 : UInt8) <<< (b &&& 7)) ≠ 0 := by
  have hlt : (b &&& 7).toNat < 8 := by
    have : (b.toNat &&& 7) ≤ 7 := Nat.and_le_right
    simpa [UInt8.toNat_and] using Nat.lt_succ_of_le this
  have hmod : ((1 : UInt8) <<< (b &&& 7)).toNat = 2 ^ (b &&& 7).toNat := by
    rw [UInt8.toNat_shiftLeft]
    have hm1 : (b &&& 7).toNat % 8 = (b &&& 7).toNat := Nat.mod_eq_of_lt hlt
    rw [hm1]
    have hpow : 1 <<< (b &&& 7).toNat = 2 ^ (b &&& 7).toNat := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hlt256 : 2 ^ (b &&& 7).toNat < 256 := by
      have : 2 ^ (b &&& 7).toNat ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [show UInt8.toNat 1 = 1 from rfl, hpow]
    exact Nat.mod_eq_of_lt hlt256
  intro heq
  have h0 : ((1 : UInt8) <<< (b &&& 7)).toNat = 0 := by rw [heq]; rfl
  rw [hmod] at h0
  exact Nat.ne_of_gt (Nat.two_pow_pos _) h0

private theorem bitBloomPos1_spec (a : Address) :
    (bitBloomPos1 a).1 < bitBloomBytes ∧ (bitBloomPos1 a).2 ≠ 0 := by
  by_cases h : 2 < a.hash.size
  · simp only [bitBloomPos1, h, ↓reduceDIte]
    exact ⟨bitBloomByteIdx_lt _ _, bitBloomMask_ne_zero _⟩
  · simp only [bitBloomPos1, h, ↓reduceDIte]
    exact ⟨by decide, by decide⟩

private theorem bitBloomPos2_spec (a : Address) :
    (bitBloomPos2 a).1 < bitBloomBytes ∧ (bitBloomPos2 a).2 ≠ 0 := by
  by_cases h : 5 < a.hash.size
  · simp only [bitBloomPos2, h, ↓reduceDIte]
    exact ⟨bitBloomByteIdx_lt _ _, bitBloomMask_ne_zero _⟩
  · simp only [bitBloomPos2, h, ↓reduceDIte]
    exact ⟨by decide, by decide⟩

@[inline] private def bitBloomSet (b : ByteArray) (pos : Nat × UInt8) : ByteArray :=
  if h : pos.1 < b.size then
    b.set pos.1 (b.get pos.1 h ||| pos.2) h
  else b

private theorem bitBloomSet_size (b : ByteArray) (pos : Nat × UInt8) :
    (bitBloomSet b pos).size = b.size := by
  unfold bitBloomSet; split
  · cases b; simp [ByteArray.set, ByteArray.size]
  · rfl

private theorem uint8_or_and_ne_zero {x m k : UInt8} (h : (x &&& k) ≠ 0) :
    ((x ||| m) &&& k) ≠ 0 := by
  intro heq
  apply h
  have hnat : (x.toNat &&& k.toNat) = 0 := by
    have h0 : ((x ||| m) &&& k).toNat = 0 := by rw [heq]; rfl
    simp only [UInt8.toNat_and, UInt8.toNat_or] at h0
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n => Nat.testBit n i) h0
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hi ⊢
    cases hx : x.toNat.testBit i <;> cases hk : k.toNat.testBit i <;> simp_all
  rw [← UInt8.ofNat_toNat (x := x &&& k), UInt8.toNat_and, hnat]; rfl

private theorem uint8_or_and_self_ne_zero {x m : UInt8} (hm : m ≠ 0) :
    ((x ||| m) &&& m) ≠ 0 := by
  intro heq
  apply hm
  have hnat : m.toNat = 0 := by
    have h0 : ((x ||| m) &&& m).toNat = 0 := by rw [heq]; rfl
    simp only [UInt8.toNat_and, UInt8.toNat_or] at h0
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n => Nat.testBit n i) h0
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hi ⊢
    cases hmi : m.toNat.testBit i <;> simp_all
  rw [← UInt8.ofNat_toNat (x := m), hnat]; rfl

private theorem bitBloomSet_get_preserve (b : ByteArray) (pos : Nat × UInt8) (j : Nat) (k : UInt8)
    (h : j < b.size) (hj : (b.get j h &&& k) ≠ 0) :
    ((bitBloomSet b pos).get j (by rw [bitBloomSet_size]; exact h) &&& k) ≠ 0 := by
  unfold bitBloomSet; split
  · next hidx =>
    cases b with
    | mk data =>
      by_cases heq : pos.1 = j
      · subst heq
        simpa [ByteArray.set, ByteArray.get] using uint8_or_and_ne_zero (m := pos.2) hj
      · simpa [ByteArray.set, ByteArray.get, Array.getElem_set_ne hidx h heq] using hj
  · exact hj

private theorem bitBloomSet_get_self (b : ByteArray) (pos : Nat × UInt8)
    (h : pos.1 < b.size) (hm : pos.2 ≠ 0) :
    ((bitBloomSet b pos).get pos.1 (by rw [bitBloomSet_size]; exact h) &&& pos.2) ≠ 0 := by
  unfold bitBloomSet; simp only [h, ↓reduceDIte]
  cases b with
  | mk data =>
    simpa [ByteArray.set, ByteArray.get] using uint8_or_and_self_ne_zero (x := data[pos.1]) hm

@[inline] private def bitBloomInsert (b : ByteArray) (a : Address) : ByteArray :=
  bitBloomSet (bitBloomSet b (bitBloomPos1 a)) (bitBloomPos2 a)

private theorem bitBloomInsert_size (b : ByteArray) (a : Address) :
    (bitBloomInsert b a).size = b.size := by
  unfold bitBloomInsert; rw [bitBloomSet_size, bitBloomSet_size]

@[inline] private def bitBloomMayContain (b : @& ByteArray) (a : @& Address) : Bool :=
  let p1 := bitBloomPos1 a
  if h1 : p1.1 < b.size then
    if (b.get p1.1 h1 &&& p1.2) != 0 then
      let p2 := bitBloomPos2 a
      if h2 : p2.1 < b.size then (b.get p2.1 h2 &&& p2.2) != 0 else true
    else false
  else true

private theorem bitBloomMayContain_mono (b : ByteArray) (a x : Address)
    (hx : bitBloomMayContain b x = true) :
    bitBloomMayContain (bitBloomInsert b a) x = true := by
  unfold bitBloomMayContain at hx ⊢
  have hsz : (bitBloomInsert b a).size = b.size := bitBloomInsert_size b a
  by_cases h1 : (bitBloomPos1 x).1 < b.size
  · have h1' : (bitBloomPos1 x).1 < (bitBloomInsert b a).size := hsz ▸ h1
    simp only [h1, ↓reduceDIte] at hx
    simp only [h1', ↓reduceDIte]
    by_cases hg1 : ((b.get (bitBloomPos1 x).1 h1 &&& (bitBloomPos1 x).2) != 0) = true
    · simp only [hg1, ↓reduceIte] at hx
      have hne1 : (b.get (bitBloomPos1 x).1 h1 &&& (bitBloomPos1 x).2) ≠ 0 := by simpa using hg1
      have hne1' : ((bitBloomInsert b a).get (bitBloomPos1 x).1 h1' &&& (bitBloomPos1 x).2) ≠ 0 := by
        unfold bitBloomInsert
        exact bitBloomSet_get_preserve _ _ _ _ _ (bitBloomSet_get_preserve _ _ _ _ h1 hne1)
      have hg1' : (((bitBloomInsert b a).get (bitBloomPos1 x).1 h1' &&& (bitBloomPos1 x).2) != 0) = true := by
        simpa using hne1'
      simp only [hg1', ↓reduceIte]
      by_cases h2 : (bitBloomPos2 x).1 < b.size
      · have h2' : (bitBloomPos2 x).1 < (bitBloomInsert b a).size := hsz ▸ h2
        simp only [h2, ↓reduceDIte] at hx
        simp only [h2', ↓reduceDIte]
        have hne2 : (b.get (bitBloomPos2 x).1 h2 &&& (bitBloomPos2 x).2) ≠ 0 := by simpa using hx
        have hne2' : ((bitBloomInsert b a).get (bitBloomPos2 x).1 h2' &&& (bitBloomPos2 x).2) ≠ 0 := by
          unfold bitBloomInsert
          exact bitBloomSet_get_preserve _ _ _ _ _ (bitBloomSet_get_preserve _ _ _ _ h2 hne2)
        simpa using hne2'
      · have h2' : ¬ (bitBloomPos2 x).1 < (bitBloomInsert b a).size := hsz ▸ h2
        simp only [h2', ↓reduceDIte]
    · simp [hg1] at hx
  · have h1' : ¬ (bitBloomPos1 x).1 < (bitBloomInsert b a).size := hsz ▸ h1
    simp only [h1', ↓reduceDIte]

private theorem bitBloomMayContain_self (b : ByteArray) (hb : b.size = bitBloomBytes) (a : Address) :
    bitBloomMayContain (bitBloomInsert b a) a = true := by
  unfold bitBloomMayContain
  have hsz : (bitBloomInsert b a).size = bitBloomBytes := (bitBloomInsert_size b a).trans hb
  have hp1 := bitBloomPos1_spec a
  have hp2 := bitBloomPos2_spec a
  have h1 : (bitBloomPos1 a).1 < (bitBloomInsert b a).size := hsz ▸ hp1.1
  have h2 : (bitBloomPos2 a).1 < (bitBloomInsert b a).size := hsz ▸ hp2.1
  have h1b : (bitBloomPos1 a).1 < b.size := hb ▸ hp1.1
  have h2b : (bitBloomPos2 a).1 < (bitBloomSet b (bitBloomPos1 a)).size := by
    rw [bitBloomSet_size, hb]; exact hp2.1
  have hg1 : (((bitBloomInsert b a).get (bitBloomPos1 a).1 h1 &&& (bitBloomPos1 a).2) != 0) = true := by
    have hne : ((bitBloomInsert b a).get (bitBloomPos1 a).1 h1 &&& (bitBloomPos1 a).2) ≠ 0 := by
      unfold bitBloomInsert
      exact bitBloomSet_get_preserve _ _ _ _ _ (bitBloomSet_get_self b (bitBloomPos1 a) h1b hp1.2)
    simpa using hne
  have hg2 : (((bitBloomInsert b a).get (bitBloomPos2 a).1 h2 &&& (bitBloomPos2 a).2) != 0) = true := by
    have hne : ((bitBloomInsert b a).get (bitBloomPos2 a).1 h2 &&& (bitBloomPos2 a).2) ≠ 0 := by
      unfold bitBloomInsert
      exact bitBloomSet_get_self _ (bitBloomPos2 a) h2b hp2.2
    simpa using hne
  simp only [h1, ↓reduceDIte, hg1, ↓reduceIte, h2, hg2]

private def fenceRefsLoop (bloom : @& ByteArray) (tierAddresses : @& Std.HashSet Address)
    (refs : @& Array Address) (j : Nat) : Option Address :=
  if hj : j < refs.size then
    let ref := refs[j]
    if bloomMayContain bloom ref && tierAddresses.contains ref then some ref
    else fenceRefsLoop bloom tierAddresses refs (j + 1)
  else none
termination_by refs.size - j

private theorem fenceRefsLoop_eq (bloom : ByteArray) (tierAddresses : Std.HashSet Address)
    (hBloom : ∀ a, tierAddresses.contains a = true → bloomMayContain bloom a = true)
    (refs : Array Address) (j : Nat) :
    fenceRefsLoop bloom tierAddresses refs j = (refs.toList.drop j).find? tierAddresses.contains := by
  unfold fenceRefsLoop
  by_cases hj : j < refs.size
  · simp only [hj, ↓reduceDIte]
    have hdrop : refs.toList.drop j = refs[j] :: refs.toList.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hj)]; rfl
    rw [hdrop, List.find?_cons]
    have hcond : (bloomMayContain bloom refs[j] && tierAddresses.contains refs[j]) =
        tierAddresses.contains refs[j] := by
      cases hc : tierAddresses.contains refs[j] with
      | false => simp
      | true => simp [hBloom refs[j] hc]
    rw [hcond]
    cases tierAddresses.contains refs[j] with
    | true => rfl
    | false => exact fenceRefsLoop_eq bloom tierAddresses hBloom refs (j + 1)
  · simp only [hj, ↓reduceDIte]
    have hge : refs.toList.length ≤ j := by simp; omega
    rw [List.drop_eq_nil_of_le hge]; rfl
termination_by refs.size - j

private theorem array_find?_eq_toList_find? {α : Type} (p : α → Bool) (xs : Array α) :
    xs.find? p = xs.toList.find? p :=
  Array.find?_toList.symm

private def fenceRangeBloom (bloom : @& ByteArray) (tierAddresses : @& Std.HashSet Address)
    (recArr : @& Array (Address × Ixon.Constant)) (lo hi : Nat) : Option (Address × Address) :=
  if hlt : lo < hi then
    if hrec : lo < recArr.size then
      let p := recArr[lo]
      match fenceRefsLoop bloom tierAddresses p.2.refs 0 with
      | some dep => some (p.1, dep)
      | none => fenceRangeBloom bloom tierAddresses recArr (lo + 1) hi
    else none
  else none
termination_by hi - lo

private theorem fenceRangeBloom_eq (bloom : ByteArray) (tierAddresses : Std.HashSet Address)
    (hBloom : ∀ a, tierAddresses.contains a = true → bloomMayContain bloom a = true)
    (recArr : Array (Address × Ixon.Constant)) (lo hi : Nat) :
    fenceRangeBloom bloom tierAddresses recArr lo hi =
      findSomeArrayRange (fun (a, c) => (c.refs.find? tierAddresses.contains).map (a, ·)) recArr lo hi := by
  unfold fenceRangeBloom findSomeArrayRange
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceDIte]
    by_cases hrec : lo < recArr.size
    · simp only [hrec, ↓reduceDIte]
      have hrefs : fenceRefsLoop bloom tierAddresses recArr[lo].2.refs 0 =
          recArr[lo].2.refs.find? tierAddresses.contains := by
        rw [fenceRefsLoop_eq bloom tierAddresses hBloom, List.drop_zero, array_find?_eq_toList_find?]
      rw [hrefs]
      cases recArr[lo].2.refs.find? tierAddresses.contains with
      | some dep => rfl
      | none => exact fenceRangeBloom_eq bloom tierAddresses hBloom recArr (lo + 1) hi
    · simp only [hrec, ↓reduceDIte]
  · simp only [hlt, ↓reduceDIte]
termination_by hi - lo

private def fenceOfParWith (workers : Nat) (tierAddresses : Std.HashSet Address)
    (bloom : ByteArray) (recArr : Array (Address × Ixon.Constant))
    (tier : Array (Nat × Address × Ixon.Constant)) : Option (Address × Address) :=
  if tier.isEmpty then none
  else if workers ≤ 1 || recArr.size ≤ 512 then
    fenceRangeBloom bloom tierAddresses recArr 0 recArr.size
  else
    let chunk := Nat.max 256 ((recArr.size + workers - 1) / workers)
    let tasks := (rangesOf (chunk - 1) recArr.size 0).map fun (lo, hi) =>
      Task.spawn fun _ => fenceRangeBloom bloom tierAddresses recArr lo hi
    tasks.findSome? Task.get

private theorem fenceOfParWith_eq (workers : Nat) (tierAddresses : Std.HashSet Address)
    (bloom : ByteArray) (recArr : Array (Address × Ixon.Constant))
    (tier : Array (Nat × Address × Ixon.Constant))
    (hSet : ∀ a, tierAddresses.contains a =
      (tier.foldl (fun (s : Std.HashSet Address) (_, x, _) => s.insert x) {}).contains a)
    (hBloom : ∀ a, tierAddresses.contains a = true → bloomMayContain bloom a = true) :
    fenceOfParWith workers tierAddresses bloom recArr tier = fenceOf recArr.toList tier := by
  unfold fenceOfParWith fenceOf
  by_cases hemp : tier.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have ht : tier = #[] := Array.isEmpty_iff.mp hemp
    subst ht
    have hnone : ∀ (xs : List (Address × Ixon.Constant)),
        xs.findSome? (fun (a, c) => (c.refs.find? (({} : Std.HashSet Address).contains)).map (a, ·)) = none := by
      intro xs
      induction xs with
      | nil => rfl
      | cons p rest ih =>
        rw [List.findSome?_cons]
        have hf : p.2.refs.find? (({} : Std.HashSet Address).contains) = none := by
          rw [array_find?_eq_toList_find?]
          have hnil : ∀ (rs : List Address), rs.find? (({} : Std.HashSet Address).contains) = none := by
            intro rs; induction rs with | nil => rfl | cons r r' ihr => simp [ihr]
          exact hnil _
        simp [hf, ih]
    exact (hnone recArr.toList).symm
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hCont : tierAddresses.contains =
        (tier.foldl (fun (s : Std.HashSet Address) (_, a, _) => s.insert a) {}).contains :=
      funext hSet
    have hEqPar : (if workers ≤ 1 || recArr.size ≤ 512 then
        fenceRangeBloom bloom tierAddresses recArr 0 recArr.size
      else
        let chunk := Nat.max 256 ((recArr.size + workers - 1) / workers)
        let tasks := (rangesOf (chunk - 1) recArr.size 0).map fun (lo, hi) =>
          Task.spawn fun _ => fenceRangeBloom bloom tierAddresses recArr lo hi
        tasks.findSome? Task.get) =
      findSomeParArray workers (fun (a, c) => (c.refs.find? tierAddresses.contains).map (a, ·)) recArr := by
      unfold findSomeParArray
      split
      · exact fenceRangeBloom_eq bloom tierAddresses hBloom recArr 0 recArr.size
      · dsimp only
        have hMap : ∀ (rs : List (Nat × Nat)),
            (rs.map fun (lo, hi) => Task.spawn fun _ => fenceRangeBloom bloom tierAddresses recArr lo hi).findSome? Task.get =
            (rs.map fun (lo, hi) => Task.spawn fun _ =>
              findSomeArrayRange (fun (a, c) => (c.refs.find? tierAddresses.contains).map (a, ·)) recArr lo hi).findSome? Task.get := by
          intro rs
          induction rs with
          | nil => rfl
          | cons r rest ih =>
            simp only [List.map_cons, List.findSome?_cons]
            have hget : (Task.spawn fun _ => fenceRangeBloom bloom tierAddresses recArr r.1 r.2).get =
                (Task.spawn fun _ => findSomeArrayRange (fun (a, c) => (c.refs.find? tierAddresses.contains).map (a, ·)) recArr r.1 r.2).get :=
              fenceRangeBloom_eq bloom tierAddresses hBloom recArr r.1 r.2
            rw [hget]
            cases (Task.spawn fun _ => findSomeArrayRange (fun (a, c) => (c.refs.find? tierAddresses.contains).map (a, ·)) recArr r.1 r.2).get with
            | some v => rfl
            | none => exact ih
        exact hMap _
    rw [hEqPar, findSomeParArray_eq, hCont]

private def fenceOfPar (workers : Nat) (recArr : Array (Address × Ixon.Constant))
    (tier : Array (Nat × Address × Ixon.Constant)) : Option (Address × Address) :=
  if tier.isEmpty then none
  else
    let tierAddresses : Std.HashSet Address :=
      tier.foldl (fun s (_, a, _) => s.insert a) (Std.HashSet.emptyWithCapacity tier.size)
    let bloom : ByteArray :=
      tier.foldl (fun b (_, a, _) => bloomInsert b a) bloomEmpty
    if workers ≤ 1 || recArr.size ≤ 512 then
      fenceRangeBloom bloom tierAddresses recArr 0 recArr.size
    else
      let chunk := Nat.max 256 ((recArr.size + workers - 1) / workers)
      let tasks := (rangesOf (chunk - 1) recArr.size 0).map fun (lo, hi) =>
        Task.spawn fun _ => fenceRangeBloom bloom tierAddresses recArr lo hi
      tasks.findSome? Task.get

private theorem fenceOfPar_eq (workers : Nat) (recArr : Array (Address × Ixon.Constant))
    (tier : Array (Nat × Address × Ixon.Constant)) :
    fenceOfPar workers recArr tier = fenceOf recArr.toList tier := by
  unfold fenceOfPar fenceOf
  by_cases hemp : tier.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have ht : tier = #[] := Array.isEmpty_iff.mp hemp
    subst ht
    have hnone : ∀ (xs : List (Address × Ixon.Constant)),
        xs.findSome? (fun (a, c) => (c.refs.find? (({} : Std.HashSet Address).contains)).map (a, ·)) = none := by
      intro xs
      induction xs with
      | nil => rfl
      | cons p rest ih =>
        rw [List.findSome?_cons]
        have hf : p.2.refs.find? (({} : Std.HashSet Address).contains) = none := by
          rw [array_find?_eq_toList_find?]
          have hnil : ∀ (rs : List Address), rs.find? (({} : Std.HashSet Address).contains) = none := by
            intro rs; induction rs with | nil => rfl | cons r r' ihr => simp [ihr]
          exact hnil _
        simp [hf, ih]
    exact (hnone recArr.toList).symm
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    let tierAddresses : Std.HashSet Address :=
      tier.foldl (fun s (_, a, _) => s.insert a) (Std.HashSet.emptyWithCapacity tier.size)
    let bloom : ByteArray :=
      tier.foldl (fun b (_, a, _) => bloomInsert b a) bloomEmpty
    have hBloom : ∀ a, tierAddresses.contains a = true → bloomMayContain bloom a = true := by
      have hList : ∀ (xs : List (Nat × Address × Ixon.Constant))
          (s : Std.HashSet Address) (b : ByteArray),
          b.size = bloomSize →
          (∀ x, s.contains x = true → bloomMayContain b x = true) →
          ∀ x, (xs.foldl (fun s (_, a, _) => s.insert a) s).contains x = true →
               bloomMayContain (xs.foldl (fun b (_, a, _) => bloomInsert b a) b) x = true := by
        intro xs
        induction xs with
        | nil => intro s b _ h x hx; exact h x hx
        | cons p rest ih =>
          intro s b hbs h x hx
          simp only [List.foldl_cons] at hx ⊢
          refine ih (s.insert p.2.1) (bloomInsert b p.2.1)
            ((bloomInsert_size b p.2.1).trans hbs) ?_ x hx
          intro y hy
          rw [Std.HashSet.contains_insert, Bool.or_eq_true] at hy
          rcases hy with heq | hmem
          · rw [← eq_of_beq heq]; exact bloomMayContain_self b hbs p.2.1
          · exact bloomMayContain_mono b p.2.1 y (h y hmem)
      dsimp only [tierAddresses, bloom]
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      exact hList tier.toList _ bloomEmpty bloomEmpty_size (fun _ h => by simp at h)
    have hCont : tierAddresses.contains =
        (tier.foldl (fun (s : Std.HashSet Address) (_, a, _) => s.insert a) {}).contains := by
      funext x
      dsimp only [tierAddresses]
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      exact hashSet_foldl_insert_contains (fun p : Nat × Address × Ixon.Constant => p.2.1)
        tier.toList (Std.HashSet.emptyWithCapacity tier.size) {} (fun y => by simp) x
    have hEqPar : (if workers ≤ 1 || recArr.size ≤ 512 then
          fenceRangeBloom bloom tierAddresses recArr 0 recArr.size
        else
          let chunk := Nat.max 256 ((recArr.size + workers - 1) / workers)
          let tasks := (rangesOf (chunk - 1) recArr.size 0).map fun (lo, hi) =>
            Task.spawn fun _ => fenceRangeBloom bloom tierAddresses recArr lo hi
          tasks.findSome? Task.get) =
        findSomeParArray workers (fun (a, c) => (c.refs.find? tierAddresses.contains).map (a, ·)) recArr := by
      unfold findSomeParArray
      split
      · exact fenceRangeBloom_eq bloom tierAddresses hBloom recArr 0 recArr.size
      · dsimp only
        congr 1
        apply List.map_congr_left
        intro p _
        congr 1; funext _
        exact fenceRangeBloom_eq bloom tierAddresses hBloom recArr p.1 p.2
    rw [hEqPar, findSomeParArray_eq, hCont]

/-! ## Proof-Carrying Verified Record & Blob Caches -/

/-- A constant record that has passed `Address.admissionHash` authentication,
stored-depth scanning (`!scanFails`), canonical decoding (`Canonical.deConstant`),
and expanded-depth checking (`!expandedFails`) once. -/
structure VerifiedConst (limits : Limits) where
  addr : Address
  raw : ByteArray
  const : Ixon.Constant
  hAuth : addr = Address.admissionHash raw
  hScan : scanFails limits raw = false
  hDec : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok const
  hExp : expandedFails limits const = false

/-- A blob that has passed `Address.admissionHash` authentication once. -/
structure VerifiedBlob where
  addr : Address
  bytes : ByteArray
  hAuth : addr = Address.admissionHash bytes

/-- Pairwise verification witness linking raw `(Address × ByteArray)` records to
decoded `(Address × Ixon.Constant)` records in exact order. -/
inductive AllVerified (limits : Limits) :
    List (Address × ByteArray) → List (Address × Ixon.Constant) → Prop where
  | nil : AllVerified limits [] []
  | cons {a : Address} {b : ByteArray} {c : Ixon.Constant}
      {rest : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
      (hAuth : a = Address.admissionHash b)
      (hScan : scanFails limits b = false)
      (hDec : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes b = .ok c)
      (hExp : expandedFails limits c = false)
      (tail : AllVerified limits rest cs) :
      AllVerified limits ((a, b) :: rest) ((a, c) :: cs)

private theorem nodup_of_map_local {α β : Type} (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: rest, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hmem => h.1 (List.mem_map.mpr ⟨x, hmem, rfl⟩), nodup_of_map_local f h.2⟩

private theorem perm_of_nodup_subset_eq_length {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length = l₂.length → l₁.Perm l₂
  | [], [], _, _, _ => List.Perm.nil
  | [], _ :: _, _, _, hlen => by simp at hlen
  | a :: rest, l₂, hnd, hsub, hlen => by
    rw [List.nodup_cons] at hnd
    have haMem : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp haMem
    have hPerm2 : (p ++ a :: q).Perm (a :: (p ++ q)) := List.perm_middle
    have hSubRest : ∀ x ∈ rest, x ∈ p ++ q := by
      intro x hx
      have hIn := hPerm2.mem_iff.mp (hsub x (List.mem_cons_of_mem a hx))
      rcases List.mem_cons.mp hIn with rfl | hmem
      · exact absurd hx hnd.1
      · exact hmem
    have hLenRest : rest.length = (p ++ q).length := by
      have h1 := hPerm2.length_eq
      simp only [List.length_cons] at hlen h1
      omega
    have hIh := perm_of_nodup_subset_eq_length hnd.2 hSubRest hLenRest
    exact (List.Perm.cons a hIh).trans hPerm2.symm

private theorem payloadBytes_perm {l₁ l₂ : Records} (h : l₁.Perm l₂) :
    payloadBytes l₁ = payloadBytes l₂ := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp [payloadBytes, ih]
  | swap p q l => simp [payloadBytes]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem consume_ok_iff_local (resource : Resource) (count budget : Nat) (records : Records)
    (remaining : Nat) :
    consume resource count budget records = .ok remaining ↔
      records.length ≤ count ∧ payloadBytes records ≤ budget ∧
        remaining + payloadBytes records = budget := by
  induction records generalizing count budget remaining with
  | nil => simp [consume, payloadBytes, eq_comm]
  | cons pair rest ih =>
    rcases pair with ⟨address, bytes⟩
    cases count with
    | zero => simp [consume]
    | succ count =>
      by_cases fits : bytes.size ≤ budget
      · simp only [consume, fits, ↓reduceIte, ih, List.length_cons, payloadBytes]
        omega
      · simp only [consume, fits, ↓reduceIte]
        constructor
        · intro h; cases h
        · rintro ⟨_, hB, _⟩; simp only [payloadBytes] at hB; omega

private theorem preflight_perm (limits : Limits) {r₁ r₂ : Records} {blobs : Ingress.Blobs}
    (hPerm : r₁.Perm r₂) (hOk : preflight limits r₂ blobs = .ok ()) :
    preflight limits r₁ blobs = .ok () := by
  unfold preflight at hOk ⊢
  cases hc2 : consume .records limits.maxRecords limits.maxTotalBytes r₂ with
  | error e => simp [hc2, bind, Except.bind] at hOk
  | ok rem =>
    simp only [hc2, bind, Except.bind] at hOk
    obtain ⟨hLen, hBytes, hRem⟩ := (consume_ok_iff_local _ _ _ _ _).mp hc2
    have hc1 : consume .records limits.maxRecords limits.maxTotalBytes r₁ = .ok rem :=
      (consume_ok_iff_local _ _ _ _ _).mpr
        ⟨hPerm.length_eq ▸ hLen, payloadBytes_perm hPerm ▸ hBytes, payloadBytes_perm hPerm ▸ hRem⟩
    simp only [hc1, bind, Except.bind]
    exact hOk

private theorem firstDuplicate_none_of_nodup {α : Type} :
    ∀ (pos : Nat) (seen : Std.HashSet Address) (xs : List (Address × α)),
      (xs.map Prod.fst).Nodup →
      (∀ e ∈ xs, seen.contains e.1 = false) →
      firstDuplicate pos seen xs = none
  | _, _, [], _, _ => rfl
  | pos, seen, (a, v) :: rest, hnd, hseen => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ha := hseen (a, v) (List.mem_cons_self ..)
    unfold firstDuplicate
    simp only [ha, Bool.false_eq_true, ↓reduceIte]
    refine firstDuplicate_none_of_nodup (pos + 1) (seen.insert a) rest hnd.2 fun e he => ?_
    rw [Std.HashSet.contains_insert, hseen e (List.mem_cons_of_mem _ he), Bool.or_false]
    apply beq_false_of_ne
    intro hEq
    exact hnd.1 (hEq ▸ List.mem_map.mpr ⟨e, he, rfl⟩)

private theorem firstDuplicate_none_nodup {α : Type} :
    ∀ (pos : Nat) (seen : Std.HashSet Address) (xs : List (Address × α)),
      firstDuplicate pos seen xs = none →
      (xs.map Prod.fst).Nodup ∧ ∀ e ∈ xs, seen.contains e.1 = false
  | _, _, [], _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | pos, seen, (a, v) :: rest, h => by
    unfold firstDuplicate at h
    by_cases hc : seen.contains a = true
    · simp [hc] at h
    · have hcF : seen.contains a = false := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hnd, hall⟩ := firstDuplicate_none_nodup (pos + 1) (seen.insert a) rest h
      refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩, fun e he => ?_⟩
      · rcases List.mem_map.mp hmem with ⟨e, he, hEq⟩
        have heS := hall e he
        rw [Std.HashSet.contains_insert, hEq, beq_self_eq_true, Bool.true_or] at heS
        cases heS
      · rcases List.mem_cons.mp he with rfl | hr
        · exact hcF
        · have heS := hall e hr
          rw [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at heS
          exact heS.2

private theorem uniqueKeys_of_nodup_and_ok {r₁ r₂ : Records} {blobs : Ingress.Blobs}
    (hNd : (r₁.map Prod.fst).Nodup) (hOk : uniqueKeys r₂ blobs = .ok ()) :
    uniqueKeys r₁ blobs = .ok () := by
  unfold uniqueKeys at hOk ⊢
  rw [firstDuplicate_none_of_nodup 0 {} r₁ hNd (fun _ _ => by simp)]
  cases h2 : firstDuplicate 0 {} r₂ with
  | some _ => rw [h2] at hOk; cases hOk
  | none => rw [h2] at hOk; exact hOk

private theorem uniqueKeys_records_nodup {r : Records} {blobs : Ingress.Blobs}
    (hOk : uniqueKeys r blobs = .ok ()) : (r.map Prod.fst).Nodup := by
  unfold uniqueKeys at hOk
  cases h1 : firstDuplicate 0 {} r with
  | some _ => rw [h1] at hOk; cases hOk
  | none => exact (firstDuplicate_none_nodup 0 {} r h1).1

private theorem foldl_insert_getElem?_mem {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] :
    ∀ (xs : List (α × β)) (m : Std.HashMap α β) (a : α) (v : β),
      (xs.foldl (fun mp (k, w) => mp.insert k w) m)[a]? = some v →
      (a, v) ∈ xs ∨ m[a]? = some v
  | [], _, _, _, h => Or.inr h
  | (k, w) :: rest, m, a, v, h => by
    simp only [List.foldl_cons] at h
    rcases foldl_insert_getElem?_mem rest (m.insert k w) a v h with hIn | hM
    · exact Or.inl (List.mem_cons_of_mem _ hIn)
    · rw [Std.HashMap.getElem?_insert] at hM
      split at hM
      · next he => cases hM; rw [← eq_of_beq he]; exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr hM

private theorem AllVerified.append {limits : Limits}
    {r₁ r₂ : List (Address × ByteArray)} {c₁ c₂ : List (Address × Ixon.Constant)}
    (h₁ : AllVerified limits r₁ c₁) (h₂ : AllVerified limits r₂ c₂) :
    AllVerified limits (r₁ ++ r₂) (c₁ ++ c₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha hs hd he _ ih => exact .cons ha hs hd he ih

private theorem AllVerified.reverse {limits : Limits}
    {r : List (Address × ByteArray)} {c : List (Address × Ixon.Constant)}
    (h : AllVerified limits r c) :
    AllVerified limits r.reverse c.reverse := by
  induction h with
  | nil => exact .nil
  | cons ha hs hd he _ ih =>
    simp only [List.reverse_cons]
    exact ih.append (.cons ha hs hd he .nil)

theorem AllVerified.firstMismatch_none {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    ∀ pos, firstMismatch Address.admissionHash pos recs = none := by
  induction h with
  | nil => intro pos; rfl
  | @cons a b _ _ _ ha _ _ _ _ ih =>
    intro pos
    unfold firstMismatch
    have hbeq : (Address.admissionHash b == a) = true := by
      rw [ha]; exact beq_self_eq_true _
    simp only [hbeq, ↓reduceIte]
    exact ih (pos + 1)

theorem AllVerified.scanDepths_ok {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    scanDepths limits recs = .ok () := by
  induction h with
  | nil => rfl
  | cons _ hs _ _ _ ih =>
    unfold scanDepths
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    exact ih

theorem AllVerified.decodeLoop_ok {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    ∀ pos rev, decodeLoop limits pos recs rev = .ok (rev.reverse ++ cs) := by
  induction h with
  | nil =>
    intro pos rev
    simp [decodeLoop]
  | cons _ _ hd _ _ ih =>
    intro pos rev
    simp only [decodeLoop, hd, Except.mapError, bind, Except.bind]
    rw [ih (pos + 1) (_ :: rev)]
    simp [List.reverse_cons, List.append_assoc]

theorem AllVerified.decodeRecords_ok {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    decodeRecords limits recs = .ok cs := by
  simpa [decodeRecords] using h.decodeLoop_ok 0 []

theorem AllVerified.expandedDepths_ok {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    expandedDepths limits cs = .ok () := by
  induction h with
  | nil => rfl
  | cons _ _ _ he _ ih =>
    unfold expandedDepths
    simp only [he, Bool.false_eq_true, ↓reduceIte]
    exact ih

theorem AllVerified.decodeWithin_ok {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    decodeWithin limits recs = .ok cs := by
  unfold decodeWithin
  simp only [h.scanDepths_ok, h.decodeRecords_ok, h.expandedDepths_ok,
    bind, Except.bind, Except.mapError, pure, Except.pure]

theorem AllVerified.keys_eq {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    cs.map Prod.fst = recs.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [List.map_cons, ih]

theorem AllVerified.length_eq {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    cs.length = recs.length := by
  have := congrArg List.length h.keys_eq
  simpa using this

/-- Tail-recursive lookup against `vcMap`, matching every `(a, b)` in `recs` via
O(1) pointer equality and returning the exact decoded `constants` with erased
`AllVerified` and `vcMap`-membership proofs. -/
private def matchVerifiedGo (limits : Limits) (vcMap : Std.HashMap Address (VerifiedConst limits))
    (origRecs : List (Address × ByteArray)) :
    (seenRev rest : List (Address × ByteArray)) →
    (csRev : List (Address × Ixon.Constant)) →
    (hSplit : seenRev.reverse ++ rest = origRecs) →
    (hAcc : AllVerified limits seenRev csRev) →
    (hIn : ∀ e ∈ csRev, vcMap[e.1]?.map (·.const) = some e.2) →
    Option { cs : List (Address × Ixon.Constant) //
      AllVerified limits origRecs cs ∧ ∀ e ∈ cs, vcMap[e.1]?.map (·.const) = some e.2 }
  | seenRev, [], csRev, hSplit, hAcc, hIn =>
    have hEq : seenRev.reverse = origRecs := by simpa using hSplit
    some ⟨csRev.reverse, hEq ▸ hAcc.reverse, fun e he => hIn e (List.mem_reverse.mp he)⟩
  | seenRev, (a, b) :: rest, csRev, hSplit, hAcc, hIn =>
    match hget : vcMap[a]? with
    | none => none
    | some v =>
      if ha : a == v.addr then
        if hb : byteArrayEqPtr v.raw b then
          have hAddr : a = v.addr := eq_of_beq ha
          have hRaw : v.raw = b := byteArray_eq_of_eqPtr hb
          have hAuth' : a = Address.admissionHash b := hAddr ▸ hRaw ▸ v.hAuth
          have hScan' : scanFails limits b = false := hRaw ▸ v.hScan
          have hDec' : Ixon.Canonical.deConstant limits.maxRecordBytes
              limits.maxRecordUnivNodes b = .ok v.const := hRaw ▸ v.hDec
          have hSplit' : ((a, b) :: seenRev).reverse ++ rest = origRecs := by
            simpa [List.reverse_cons, List.append_assoc] using hSplit
          matchVerifiedGo limits vcMap origRecs ((a, b) :: seenRev) rest
            ((a, v.const) :: csRev) hSplit' (.cons hAuth' hScan' hDec' v.hExp hAcc)
            fun e he => by
              rcases List.mem_cons.mp he with rfl | hmem
              · simp [hget]
              · exact hIn e hmem
        else none
      else none

def matchVerified (limits : Limits) (vcMap : Std.HashMap Address (VerifiedConst limits))
    (recs : List (Address × ByteArray)) :
    Option { cs : List (Address × Ixon.Constant) //
      AllVerified limits recs cs ∧ ∀ e ∈ cs, vcMap[e.1]?.map (·.const) = some e.2 } :=
  matchVerifiedGo limits vcMap recs [] recs [] rfl .nil (fun _ h => nomatch h)

/-- Backward tail-recursive verified lookup on array slice `[lo, hi)`: avoids
`rawRecords.toList`, `seenRev`, and `csRev.reverse` allocations. -/
private def matchVerifiedRangeBack (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (arr : Array (Address × ByteArray)) (lo hi : Nat) :
    Nat → List (Address × Ixon.Constant) → Option (List (Address × Ixon.Constant))
  | k, acc =>
    if hlt : lo < k then
      let k' := k - 1
      if hk' : k' < arr.size then
        let (a, b) := arr[k']
        match vcMap[a]? with
        | none => none
        | some v =>
          if (a == v.addr) && byteArrayEqPtr v.raw b then
            matchVerifiedRangeBack limits vcMap arr lo hi k' ((a, v.const) :: acc)
          else none
      else none
    else some acc
termination_by k => k - lo

private theorem matchVerifiedRangeBack_sound (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (arr : Array (Address × ByteArray)) (lo hi : Nat) (hhi : hi ≤ arr.size) :
    ∀ (k : Nat), lo ≤ k → k ≤ hi →
      ∀ (acc cs : List (Address × Ixon.Constant)),
        AllVerified limits ((arr.toList.drop k).take (hi - k)) acc →
        (∀ e ∈ acc, ∃ v, vcMap[e.1]? = some v ∧ e.1 = v.addr ∧ v.const = e.2 ∧ (e.1, v.raw) ∈ arr.toList) →
        matchVerifiedRangeBack limits vcMap arr lo hi k acc = some cs →
        AllVerified limits ((arr.toList.drop lo).take (hi - lo)) cs ∧
          ∀ e ∈ cs, ∃ v, vcMap[e.1]? = some v ∧ e.1 = v.addr ∧ v.const = e.2 ∧ (e.1, v.raw) ∈ arr.toList
  | k, hlo, hk, acc, cs, hAcc, hIn, hOk => by
    unfold matchVerifiedRangeBack at hOk
    by_cases hlt : lo < k
    · simp only [hlt, ↓reduceDIte] at hOk
      have hk' : k - 1 < arr.size := by omega
      simp only [hk', ↓reduceDIte] at hOk
      cases hget : vcMap[arr[k - 1].1]? with
      | none => rw [hget] at hOk; cases hOk
      | some v =>
        rw [hget] at hOk
        by_cases hcond : ((arr[k - 1].1 == v.addr) && byteArrayEqPtr v.raw arr[k - 1].2) = true
        · simp only [hcond, ↓reduceIte] at hOk
          simp only [Bool.and_eq_true] at hcond
          have hAddr : arr[k - 1].1 = v.addr := eq_of_beq hcond.1
          have hRaw : v.raw = arr[k - 1].2 := byteArray_eq_of_eqPtr hcond.2
          have hSlice : (arr.toList.drop (k - 1)).take (hi - (k - 1)) =
              (arr[k - 1].1, arr[k - 1].2) :: (arr.toList.drop k).take (hi - k) := by
            have hlen : k - 1 < arr.toList.length := by simpa using hk'
            have hsub : hi - (k - 1) = (hi - k) + 1 := by omega
            have hk1 : k - 1 + 1 = k := by omega
            rw [List.drop_eq_getElem_cons hlen, hsub, List.take_succ_cons, hk1]
            rfl
          have hAcc' : AllVerified limits ((arr.toList.drop (k - 1)).take (hi - (k - 1)))
              ((arr[k - 1].1, v.const) :: acc) := by
            rw [hSlice]
            exact .cons (hAddr ▸ hRaw ▸ v.hAuth) (hRaw ▸ v.hScan) (hRaw ▸ v.hDec) v.hExp hAcc
          refine matchVerifiedRangeBack_sound limits vcMap arr lo hi hhi (k - 1)
            (by omega) (by omega) ((arr[k - 1].1, v.const) :: acc) cs hAcc' ?_ hOk
          intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · refine ⟨v, hget, hAddr, rfl, ?_⟩
            rw [hRaw]
            exact Array.getElem_mem_toList hk'
          · exact hIn e hmem
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hOk
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hOk
      subst hOk
      have heq : k = lo := by omega
      exact ⟨heq ▸ hAcc, hIn⟩
termination_by k => k - lo

private theorem rangesOf_bounds_wf (step hi : Nat) :
    ∀ lo, lo ≤ hi → ∀ p ∈ rangesOf step hi lo, p.1 ≤ p.2 ∧ p.2 ≤ hi := by
  intro lo hlo p hp
  unfold rangesOf at hp
  by_cases h : lo < hi
  · simp only [h, ↓reduceIte, List.mem_cons] at hp
    rcases hp with rfl | hrest
    · exact ⟨Nat.le_min.mpr ⟨Nat.le_of_lt h, by omega⟩, Nat.min_le_left _ _⟩
    · exact rangesOf_bounds_wf step hi (Nat.min hi (lo + step + 1)) (Nat.min_le_left _ _) p hrest
  · simp [h] at hp
termination_by lo => hi - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

private def joinMatchTasks :
    List (Task (Option (List (Address × Ixon.Constant)))) →
    Option (List (Address × Ixon.Constant))
  | [] => some []
  | t :: rest =>
    match t.get with
    | none => none
    | some c1 =>
      match joinMatchTasks rest with
      | none => none
      | some c2 => some (c1 ++ c2)

private theorem joinMatchTasks_sound (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (arr : Array (Address × ByteArray)) :
    ∀ (rs : List (Nat × Nat)),
      (∀ p ∈ rs, p.1 ≤ p.2 ∧ p.2 ≤ arr.size) →
      ∀ (cs : List (Address × Ixon.Constant)),
        joinMatchTasks (rs.map fun (lo, hi) =>
          Task.spawn fun _ => matchVerifiedRangeBack limits vcMap arr lo hi hi []) = some cs →
        AllVerified limits ((rs.map fun (lo, hi) => (arr.toList.drop lo).take (hi - lo)).flatten) cs ∧
          ∀ e ∈ cs, ∃ v, vcMap[e.1]? = some v ∧ e.1 = v.addr ∧ v.const = e.2 ∧ (e.1, v.raw) ∈ arr.toList
  | [], _, cs, hOk => by
    simp only [List.map_nil, joinMatchTasks, Option.some.injEq] at hOk
    subst hOk
    exact ⟨.nil, fun _ h => nomatch h⟩
  | (lo, hi) :: rest, hBnd, cs, hOk => by
    have ⟨hlo, hhi⟩ := hBnd (lo, hi) List.mem_cons_self
    simp only [List.map_cons, joinMatchTasks, spawn_get_eq] at hOk
    cases h1 : matchVerifiedRangeBack limits vcMap arr lo hi hi [] with
    | none => rw [h1] at hOk; cases hOk
    | some c1 =>
      rw [h1] at hOk
      cases h2 : joinMatchTasks (rest.map fun (lo, hi) =>
          Task.spawn fun _ => matchVerifiedRangeBack limits vcMap arr lo hi hi []) with
      | none => rw [h2] at hOk; cases hOk
      | some c2 =>
        rw [h2] at hOk
        simp only [Option.some.injEq] at hOk
        subst hOk
        have ⟨hv1, hi1⟩ := matchVerifiedRangeBack_sound limits vcMap arr lo hi hhi hi hlo (Nat.le_refl _)
          [] c1 (by simp; exact .nil) (fun _ h => nomatch h) h1
        have ⟨hv2, hi2⟩ := joinMatchTasks_sound limits vcMap arr rest
          (fun p hp => hBnd p (List.mem_cons_of_mem _ hp)) c2 h2
        refine ⟨?_, fun e he => ?_⟩
        · simpa [List.map_cons, List.flatten_cons] using hv1.append hv2
        · rcases List.mem_append.mp he with h | h
          · exact hi1 e h
          · exact hi2 e h

/-- Parallel `matchVerified` over `Array (Address × ByteArray)`: uses backward
chunk scans across `workers` tasks and joins right-to-left in `O(N)`. -/
private def matchVerifiedPar (workers : Nat) (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (arr : Array (Address × ByteArray)) :
    Option { cs : List (Address × Ixon.Constant) //
      AllVerified limits arr.toList cs ∧
      ∀ e ∈ cs, ∃ v, vcMap[e.1]? = some v ∧ e.1 = v.addr ∧ v.const = e.2 ∧ (e.1, v.raw) ∈ arr.toList } :=
  if workers ≤ 1 || arr.size ≤ 512 then
    match h : matchVerifiedRangeBack limits vcMap arr 0 arr.size arr.size [] with
    | none => none
    | some cs =>
      have ⟨hv, hi⟩ := matchVerifiedRangeBack_sound limits vcMap arr 0 arr.size (Nat.le_refl _)
        arr.size (Nat.zero_le _) (Nat.le_refl _) [] cs (by simp; exact .nil) (fun _ h => nomatch h) h
      have hv' : AllVerified limits arr.toList cs := by
        simpa [List.take_of_length_le (by simp : arr.toList.length ≤ arr.size)] using hv
      some ⟨cs, hv', hi⟩
  else
    let chunk := Nat.max 256 ((arr.size + workers - 1) / workers)
    let rs := rangesOf (chunk - 1) arr.size 0
    let tasks := rs.map fun (lo, hi) =>
      Task.spawn fun _ => matchVerifiedRangeBack limits vcMap arr lo hi hi []
    match h : joinMatchTasks tasks with
    | none => none
    | some cs =>
      have ⟨hv, hi⟩ := joinMatchTasks_sound limits vcMap arr rs
        (rangesOf_bounds_wf _ arr.size 0 (Nat.zero_le _)) cs h
      have hv' : AllVerified limits arr.toList cs := by
        rw [rangesOf_flatten, List.drop_zero, Nat.sub_zero,
          List.take_of_length_le (by simp)] at hv
        exact hv
      some ⟨cs, hv', hi⟩

/-- Tail-recursive blob authentication check against `vbMap` using O(1) pointer
equality, returning an erased proof of `firstMismatch Address.admissionHash 0 blobs = none`. -/
private def matchBlobsGo (vbMap : Std.HashMap Address VerifiedBlob)
    (origBlobs : List (Address × ByteArray)) :
    (seenRev rest : List (Address × ByteArray)) →
    (hSplit : seenRev.reverse ++ rest = origBlobs) →
    (hAcc : ∀ e ∈ seenRev, e.1 = Address.admissionHash e.2) →
    Option (PLift (∀ e ∈ origBlobs, e.1 = Address.admissionHash e.2))
  | seenRev, [], hSplit, hAcc =>
    some ⟨fun e he => by
      rw [← hSplit, List.append_nil, List.mem_reverse] at he
      exact hAcc e he⟩
  | seenRev, (a, b) :: rest, hSplit, hAcc =>
    match vbMap[a]? with
    | none => none
    | some v =>
      if ha : a == v.addr then
        if hb : byteArrayEqPtr v.bytes b then
          have hAddr : a = v.addr := eq_of_beq ha
          have hBytes : v.bytes = b := byteArray_eq_of_eqPtr hb
          have hAuth' : a = Address.admissionHash b := hAddr ▸ hBytes ▸ v.hAuth
          have hSplit' : ((a, b) :: seenRev).reverse ++ rest = origBlobs := by
            simpa [List.reverse_cons, List.append_assoc] using hSplit
          matchBlobsGo vbMap origBlobs ((a, b) :: seenRev) rest hSplit' fun e he => by
            rcases List.mem_cons.mp he with rfl | hmem
            · exact hAuth'
            · exact hAcc e hmem
        else none
      else none

private theorem firstMismatch_none_of_forall {hash : ByteArray → Address}
    {entries : List (Address × ByteArray)}
    (h : ∀ e ∈ entries, e.1 = hash e.2) :
    ∀ pos, firstMismatch hash pos entries = none := by
  induction entries with
  | nil => intro pos; rfl
  | cons e rest ih =>
    intro pos
    rcases e with ⟨a, b⟩
    unfold firstMismatch
    have ha : a = hash b := h (a, b) List.mem_cons_self
    have hbeq : (hash b == a) = true := by rw [ha]; exact beq_self_eq_true _
    simp only [hbeq, ↓reduceIte]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (pos + 1)

def matchBlobs (vbMap : Std.HashMap Address VerifiedBlob)
    (blobs : List (Address × ByteArray)) :
    Option (PLift (firstMismatch Address.admissionHash 0 blobs = none)) :=
  match matchBlobsGo vbMap blobs [] blobs rfl (fun _ h => nomatch h) with
  | none => none
  | some ⟨hAll⟩ => some ⟨firstMismatch_none_of_forall hAll 0⟩

theorem authenticate_ok_of_none {recs blobs : List (Address × ByteArray)}
    (hr : firstMismatch Address.admissionHash 0 recs = none)
    (hb : firstMismatch Address.admissionHash 0 blobs = none) :
    authenticate Address.admissionHash recs blobs = .ok () := by
  unfold authenticate
  simp [hr, hb]

/-- Verify one raw `(Address, ByteArray)` constant entry and construct a
`VerifiedConst limits` carrying its erased proofs. -/
def verifyOneConst (limits : Limits) (a : Address) (raw : ByteArray) :
    Option (VerifiedConst limits) :=
  if ha : Address.admissionHash raw == a then
    if hs : scanFails limits raw == false then
      match hd : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw with
      | .error _ => none
      | .ok c =>
        if he : expandedFails limits c == false then
          some {
            addr := a, raw, const := c
            hAuth := (eq_of_beq ha).symm
            hScan := eq_of_beq hs
            hDec := hd
            hExp := eq_of_beq he
          }
        else none
    else none
  else none

/-- Verify one raw `(Address, ByteArray)` blob entry and construct a `VerifiedBlob`. -/
def verifyOneBlob (a : Address) (bytes : ByteArray) : Option VerifiedBlob :=
  if ha : Address.admissionHash bytes == a then
    some { addr := a, bytes, hAuth := (eq_of_beq ha).symm }
  else none

/-- Build `vcMap` and `vbMap` in a single parallel pass over `rawRecords` and
`blobs` when the caller did not already supply pre-verified caches. -/
def buildVerifiedCaches (limits : Limits)
    (rawRecords : Array (Address × ByteArray)) (blobs : Array (Address × ByteArray))
    (workers : Nat) :
    Option (Std.HashMap Address (VerifiedConst limits) × Std.HashMap Address VerifiedBlob) := Id.run do
  let maxTasks := Nat.max 1 workers
  let vcPairs : Option (Array (Array (VerifiedConst limits))) :=
    if maxTasks == 1 || rawRecords.size ≤ 256 then
      Id.run do
        let mut out := Array.emptyWithCapacity rawRecords.size
        for (a, raw) in rawRecords do
          let some v := verifyOneConst limits a raw | return none
          out := out.push v
        return some #[out]
    else
      let chunkSize := Nat.max 256 ((rawRecords.size + maxTasks - 1) / maxTasks)
      let numChunks := (rawRecords.size + chunkSize - 1) / chunkSize
      let tasks := (Array.range numChunks).map fun c =>
        let lo := c * chunkSize
        let hi := Nat.min ((c + 1) * chunkSize) rawRecords.size
        Task.spawn fun _ => Id.run do
          let mut out := Array.emptyWithCapacity (hi - lo)
          for idx in [lo:hi] do
            let (a, raw) := rawRecords[idx]!
            let some v := verifyOneConst limits a raw | return none
            out := out.push v
          return some out
      Id.run do
        let mut all := Array.emptyWithCapacity numChunks
        for t in tasks do
          let some chunk := t.get | return none
          all := all.push chunk
        return some all
  let some vcChunks := vcPairs | return none
  let vbPairs : Option (Array (Array VerifiedBlob)) :=
    if maxTasks == 1 || blobs.size ≤ 256 then
      Id.run do
        let mut out := Array.emptyWithCapacity blobs.size
        for (a, bytes) in blobs do
          let some v := verifyOneBlob a bytes | return none
          out := out.push v
        return some #[out]
    else
      let chunkSize := Nat.max 256 ((blobs.size + maxTasks - 1) / maxTasks)
      let numChunks := (blobs.size + chunkSize - 1) / chunkSize
      let tasks := (Array.range numChunks).map fun c =>
        let lo := c * chunkSize
        let hi := Nat.min ((c + 1) * chunkSize) blobs.size
        Task.spawn fun _ => Id.run do
          let mut out := Array.emptyWithCapacity (hi - lo)
          for idx in [lo:hi] do
            let (a, bytes) := blobs[idx]!
            let some v := verifyOneBlob a bytes | return none
            out := out.push v
          return some out
      Id.run do
        let mut all := Array.emptyWithCapacity numChunks
        for t in tasks do
          let some chunk := t.get | return none
          all := all.push chunk
        return some all
  let some vbChunks := vbPairs | return none
  let mut vcMap : Std.HashMap Address (VerifiedConst limits) :=
    Std.HashMap.emptyWithCapacity rawRecords.size
  for chunk in vcChunks do
    for v in chunk do
      vcMap := vcMap.insert v.addr v
  let mut vbMap : Std.HashMap Address VerifiedBlob :=
    Std.HashMap.emptyWithCapacity blobs.size
  for chunk in vbChunks do
    for v in chunk do
      vbMap := vbMap.insert v.addr v
  return some (vcMap, vbMap)

/-! ## Soundness of `materializeOrder` against `vcMap` (Zero Constant Comparison) -/

private theorem foldl_insert_mem_prop {P : Address → Ixon.Constant → Prop} :
    ∀ (cs : List (Address × Ixon.Constant)) (m : RecordStore),
      (∀ a c, m[a]? = some c → P a c) →
      (∀ e ∈ cs, P e.1 e.2) →
      ∀ a c, (cs.foldl (fun (acc : RecordStore) (p : Address × Ixon.Constant) =>
        acc.insert p.1 p.2) m)[a]? = some c → P a c
  | [], m, hm, _, a, c, h => hm a c h
  | (k, v) :: rest, m, hm, hcs, a, c, h => by
    simp only [List.foldl_cons] at h
    refine foldl_insert_mem_prop rest (m.insert k v) ?_
      (fun e he => hcs e (List.mem_cons_of_mem _ he)) a c h
    intro a' c' ha'
    rw [Std.HashMap.getElem?_insert] at ha'
    by_cases heq : (k == a') = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at ha'
      have hka : k = a' := eq_of_beq heq
      subst hka ha'
      exact hcs (k, v) List.mem_cons_self
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at ha'
      exact hm a' c' ha'

private def materializeOrderBody (artifact : Ixon.Env) (store : RecordStore)
    (xs : List Address) (seen : Std.HashSet Address)
    (ord : Array (Address × ByteArray)) (dec : Array (Address × Ixon.Constant)) :
    Except Artifact.Error (Records × List (Address × Ixon.Constant)) := do
  let mut seen := seen
  let mut ordered := ord
  let mut decoded := dec
  for address in xs do
    if seen.contains address then throw (Artifact.Error.coverage s!"duplicate ordered record {address}")
    let some record := artifact.consts[address]? | throw (Artifact.Error.coverage s!"unknown ordered record {address}")
    let some constant := store[address]? | throw (Artifact.Error.coverage s!"unknown decoded record {address}")
    seen := seen.insert address
    ordered := ordered.push (address, record.rawBytes)
    decoded := decoded.push (address, constant)
  return (ordered.toList, decoded.toList)

private theorem materializeOrder_loop_sound (artifact : Ixon.Env) (store : RecordStore)
    {P : Address → Ixon.Constant → Prop}
    (hStore : ∀ a c, store[a]? = some c → P a c) :
    ∀ (xs : List Address) (seen : Std.HashSet Address)
      (ord : Array (Address × ByteArray)) (dec : Array (Address × Ixon.Constant))
      {ordered : Records} {decoded : List (Address × Ixon.Constant)},
      ord.size = dec.size →
      (∀ (i : Nat) (hi : i < ord.size) (hi' : i < dec.size),
        ord[i].1 = dec[i].1 ∧ P dec[i].1 dec[i].2 ∧
        artifact.consts[ord[i].1]?.map (·.rawBytes) = some ord[i].2) →
      (∀ (i : Nat) (hi : i < dec.size), seen.contains dec[i].1 = true) →
      (dec.toList.map Prod.fst).Nodup →
      materializeOrderBody artifact store xs seen ord dec = Except.ok (ordered, decoded) →
      ordered.length = decoded.length ∧
      (∀ (i : Nat) (hi : i < ordered.length) (hi' : i < decoded.length),
        ordered[i].1 = decoded[i].1 ∧ P decoded[i].1 decoded[i].2 ∧
        artifact.consts[ordered[i].1]?.map (·.rawBytes) = some ordered[i].2) ∧
      (decoded.map Prod.fst).Nodup
  | [], seen, ord, dec, ordered, decoded, hsz, hinv, _, hnd, h => by
    unfold materializeOrderBody at h
    simp only [List.forIn_nil, pure, Except.pure] at h
    injection h with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    refine ⟨by simpa using hsz, fun i hi hi' => ?_, hnd⟩
    simpa using hinv i (by simpa using hi) (by simpa using hi')
  | addr :: rest, seen, ord, dec, ordered, decoded, hsz, hinv, hseenInv, hnd, h => by
    unfold materializeOrderBody at h
    simp only [List.forIn_cons] at h
    by_cases hseen : seen.contains addr
    · simp [hseen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [hseen, Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : artifact.consts[addr]? with
      | none => simp [hrec, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | some record =>
        simp only [hrec] at h
        cases hcon : store[addr]? with
        | none => simp [hcon, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        | some constant =>
          simp only [hcon] at h
          have hNotMem : addr ∉ dec.toList.map Prod.fst := by
            intro hmem
            rw [List.mem_map] at hmem
            rcases hmem with ⟨p, hp, hpeq⟩
            rw [List.mem_iff_getElem] at hp
            rcases hp with ⟨i, hi, hpget⟩
            have hi' : i < dec.size := by simpa using hi
            have hdecEq : dec[i] = p := by simpa using hpget
            have hc := hseenInv i hi'
            rw [hdecEq, hpeq] at hc
            exact hseen hc
          refine materializeOrder_loop_sound artifact store hStore rest
            (seen.insert addr) (ord.push (addr, record.rawBytes)) (dec.push (addr, constant))
            (by simp [hsz]) ?_ ?_ ?_ h
          · intro i hi hi'
            by_cases hlt : i < ord.size
            · have hlt' : i < dec.size := hsz ▸ hlt
              simpa [Array.getElem_push_lt hlt, Array.getElem_push_lt hlt'] using hinv i hlt hlt'
            · have hi_eq : i = ord.size := by simp at hi; omega
              subst hi_eq
              have h1 : (ord.push (addr, record.rawBytes))[ord.size] = (addr, record.rawBytes) :=
                Array.getElem_push_eq
              have h2 : (dec.push (addr, constant))[ord.size]'hi' = (addr, constant) := by
                simp [Array.getElem_push, hsz]
              rw [h1, h2]
              exact ⟨rfl, hStore addr constant hcon, by simp [hrec]⟩
          · intro i hi
            by_cases hlt : i < dec.size
            · rw [Array.getElem_push_lt hlt, Std.HashSet.contains_insert, hseenInv i hlt, Bool.or_true]
            · have hi_eq : i = dec.size := by simp at hi; omega
              subst hi_eq
              rw [Array.getElem_push_eq, Std.HashSet.contains_insert]
              simp
          · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
            rw [List.nodup_append]
            refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
            rw [List.mem_singleton] at hb
            subst hb
            intro heq; subst heq; exact hNotMem ha

private theorem materializeOrder_sound (artifact : Ixon.Env) (store : RecordStore)
    (order : Array Address)
    {ordered : Records} {decoded : List (Address × Ixon.Constant)}
    (h : Artifact.materializeOrder artifact store order = .ok (ordered, decoded))
    {P : Address → Ixon.Constant → Prop}
    (hStore : ∀ a c, store[a]? = some c → P a c) :
    ordered.length = decoded.length ∧
    (∀ (i : Nat) (hi : i < ordered.length) (hi' : i < decoded.length),
      ordered[i].1 = decoded[i].1 ∧ P decoded[i].1 decoded[i].2 ∧
      artifact.consts[ordered[i].1]?.map (·.rawBytes) = some ordered[i].2) ∧
    (decoded.map Prod.fst).Nodup ∧
    (∀ (i : Nat) (hi : i < ordered.length), ordered[i].1 ∈ order.toList) := by
  have hBody : materializeOrderBody artifact store order.toList {} #[] #[] = .ok (ordered, decoded) := by
    unfold Artifact.materializeOrder at h
    unfold materializeOrderBody
    dsimp only at h ⊢
    rw [Array.forIn_toList]
    exact h
  have hCore := materializeOrder_loop_sound artifact store hStore order.toList {} #[] #[] rfl
    (fun i hi => nomatch hi) (fun i hi => nomatch hi) List.nodup_nil hBody
  have hMem : ∀ (xs : List Address) (seen : Std.HashSet Address)
      (ord : Array (Address × ByteArray)) (dec : Array (Address × Ixon.Constant))
      {ordered' : Records} {decoded' : List (Address × Ixon.Constant)},
      (∀ (i : Nat) (hi : i < ord.size), ord[i].1 ∈ order.toList) →
      (∀ a ∈ xs, a ∈ order.toList) →
      materializeOrderBody artifact store xs seen ord dec = Except.ok (ordered', decoded') →
      ∀ (i : Nat) (hi : i < ordered'.length), ordered'[i].1 ∈ order.toList := by
    intro xs
    induction xs with
    | nil =>
      intro seen ord dec ordered' decoded' hord _ hm
      unfold materializeOrderBody at hm
      simp only [List.forIn_nil, pure, Except.pure] at hm
      injection hm with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      intro i hi; exact hord i (by simpa using hi)
    | cons addr rest ih =>
      intro seen ord dec ordered' decoded' hord hxs hm
      unfold materializeOrderBody at hm
      simp only [List.forIn_cons] at hm
      by_cases hseen : seen.contains addr
      · simp [hseen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hm
      · simp only [hseen, Bool.false_eq_true, ↓reduceIte] at hm
        cases hrec : artifact.consts[addr]? with
        | none => simp [hrec, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hm
        | some record =>
          simp only [hrec] at hm
          cases hcon : store[addr]? with
          | none => simp [hcon, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hm
          | some constant =>
            simp only [hcon] at hm
            refine ih (seen.insert addr) (ord.push (addr, record.rawBytes)) (dec.push (addr, constant)) ?_
              (fun a ha => hxs a (List.mem_cons_of_mem _ ha)) hm
            intro i hi
            by_cases hlt : i < ord.size
            · simpa [Array.getElem_push_lt hlt] using hord i hlt
            · have hi_eq : i = ord.size := by simp at hi; omega
              subst hi_eq
              rw [Array.getElem_push_eq]
              exact hxs addr (List.mem_cons_self ..)
  exact ⟨hCore.1, hCore.2.1, hCore.2.2, hMem order.toList {} #[] #[] (fun i hi => nomatch hi) (fun _ h => h) hBody⟩

private theorem materializeOrder_keys_eq (artifact : Ixon.Env) (store : RecordStore)
    (order : Array Address) {ordered : Records} {decoded : List (Address × Ixon.Constant)}
    (h : Artifact.materializeOrder artifact store order = .ok (ordered, decoded)) :
    ordered.map Prod.fst = order.toList := by
  have hBody : materializeOrderBody artifact store order.toList {} #[] #[] = .ok (ordered, decoded) := by
    unfold Artifact.materializeOrder at h
    unfold materializeOrderBody
    dsimp only at h ⊢
    rw [Array.forIn_toList]
    exact h
  have hLoop : ∀ (xs : List Address) (seen : Std.HashSet Address)
      (ord : Array (Address × ByteArray)) (dec : Array (Address × Ixon.Constant))
      {ordered' : Records} {decoded' : List (Address × Ixon.Constant)},
      materializeOrderBody artifact store xs seen ord dec = .ok (ordered', decoded') →
      ordered'.map Prod.fst = ord.toList.map Prod.fst ++ xs := by
    intro xs
    induction xs with
    | nil =>
      intro seen ord dec ordered' decoded' hm
      unfold materializeOrderBody at hm
      simp only [List.forIn_nil, pure, Except.pure] at hm
      injection hm with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      simp
    | cons addr rest ih =>
      intro seen ord dec ordered' decoded' hm
      unfold materializeOrderBody at hm
      simp only [List.forIn_cons] at hm
      by_cases hseen : seen.contains addr
      · simp [hseen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hm
      · simp only [hseen, Bool.false_eq_true, ↓reduceIte] at hm
        cases hrec : artifact.consts[addr]? with
        | none => simp [hrec, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hm
        | some record =>
          simp only [hrec] at hm
          cases hcon : store[addr]? with
          | none => simp [hcon, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hm
          | some constant =>
            simp only [hcon] at hm
            have h1 := ih (seen.insert addr) (ord.push (addr, record.rawBytes)) (dec.push (addr, constant)) hm
            simpa [Array.toList_push, List.map_append, List.append_assoc] using h1
  simpa using hLoop order.toList {} #[] #[] hBody

private theorem allVerified_of_storeMatch {limits : Limits} {artifact : Ixon.Env}
    {vcMap : Std.HashMap Address (VerifiedConst limits)}
    {ordered : List (Address × ByteArray)} {decoded : List (Address × Ixon.Constant)}
    (hlen : ordered.length = decoded.length)
    (hmat : ∀ (i : Nat) (hi : i < ordered.length) (hi' : i < decoded.length),
      ordered[i].1 = decoded[i].1 ∧
      (∃ v, vcMap[decoded[i].1]? = some v ∧ decoded[i].1 = v.addr ∧ v.const = decoded[i].2 ∧
        artifact.consts[decoded[i].1]?.map (·.rawBytes) = some v.raw) ∧
      artifact.consts[ordered[i].1]?.map (·.rawBytes) = some ordered[i].2) :
    AllVerified limits ordered decoded := by
  induction ordered generalizing decoded with
  | nil =>
    cases decoded with
    | nil => exact .nil
    | cons _ _ => simp at hlen
  | cons p restO ih =>
    cases decoded with
    | nil => simp at hlen
    | cons q restD =>
      have h0 := hmat 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      dsimp only [List.getElem_cons_zero] at h0
      obtain ⟨hpq, ⟨v, _, hAddr, hConst, hRawArt⟩, hrawC⟩ := h0
      rcases p with ⟨a, b⟩; rcases q with ⟨a', c⟩
      dsimp only at hpq hAddr hConst hRawArt hrawC
      subst hpq; subst hConst
      have hRawEq : v.raw = b := Option.some.inj (hRawArt.symm.trans hrawC)
      refine .cons (hAddr ▸ hRawEq ▸ v.hAuth) (hRawEq ▸ v.hScan) (hRawEq ▸ v.hDec) v.hExp ?_
      exact ih (Nat.succ.inj hlen)
        (fun i hi hi' => hmat (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi'))

/-! ## Parallel `readRecordsParIO` Proved Equal to `Ix.Kernel.Reader.readRecords` -/

@[inline] private def hintHeightFast : Ix.Kernel.ReducibilityHint → Nat
  | .regular n => n
  | _ => 0

private theorem hintHeightFast_eq (h : Ix.Kernel.ReducibilityHint) :
    hintHeightFast h = Ix.Kernel.Frontend.InModel.hintHeight h := by
  cases h <;> rfl

def IsNoopIdDecl : CDecl .anon → Prop
  | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv | .quotDecl _ cv =>
    ∃ addr, cv.name = .id addr
  | _ => False

def IsDefnIdDecl (d : CDecl .anon) (name : CName .anon) (height : Nat) : Prop :=
  ∃ addr cv v h, d = .defnDecl cv v h ∧ cv.name = name ∧ name = .id addr ∧
    Ix.Kernel.Frontend.InModel.hintHeight h = height

/-- A pre-read record carrying an erased proof that `readRecord cx st a c = r`
for every reader state `st`, or a pre-decoded `.defn` awaiting only
state-dependent `lowerDefinition` (`st.heights` / `projRewrite`), or `.fallback`. -/
inductive PreReadEntry (cx : Ctx .anon) (a : Address) (c : Ixon.Constant) where
  | readyEmpty (hEq : ∀ st, readRecord cx st a c = .ok { decls := #[] })
  | readyNoop (d : CDecl .anon)
      (hEq : ∀ st, readRecord cx st a c = .ok { decls := #[d] })
      (hNoop : IsNoopIdDecl d)
  | readyDefnId (d : CDecl .anon) (name : CName .anon) (height : Nat)
      (hEq : ∀ st, readRecord cx st a c = .ok { decls := #[d] })
      (hDefn : IsDefnIdDecl d name height)
  | ready (r : Except ReadError (Read .anon)) (hEq : ∀ st, readRecord cx st a c = r)
  | defn (cv : CVal .anon) (value : CExpr .anon) (kind : Ix.DefKind) (safety : Ix.DefinitionSafety)
      (hEq : ∀ st, readRecord cx st a c =
        (do
          let (decl, rw) ← lowerDefinition (cx.hint (.member a 0)) st (st.heights.getD · 0)
            cv value kind safety
          pure { decls := #[decl], projRewrites := if rw then 1 else 0 }))
  | defnFast (cv : CVal .anon) (value : CExpr .anon) (constRefs : Array (CName .anon))
      (hEq : ∀ st, readRecord cx st a c =
        .ok { decls := #[Ix.Kernel.Declaration.defnDecl cv value
          (.regular (constRefs.foldl (fun acc n => Nat.max acc (st.heights.getD n 0)) 0 + 1))] })
  | fallback

private theorem projRewrite_empty (cv : CVal .anon) (val : CExpr .anon) :
    projRewrite ({} : State .anon) cv val = none := by
  unfold projRewrite
  cases Ix.Kernel.Frontend.lamBody val with
  | proj _ _ e =>
    cases e with
    | bvar i =>
      cases i with
      | zero => simp
      | succ _ => rfl
    | _ => rfl
  | _ => rfl

/-! ### Zero-`Except`-Allocation `.anon` Expression Converter (`convExprOpt` / `readRecordFastAnon`)

`Ix.Kernel.Reader.convExprFastGo` allocates an `Except.ok` box at every AST node
(~35M allocs+frees on Init+Std), every sharing entry (~5M), every `RefEntry`
(`~1.5M`), and every `Ctx.keyAt` call (`~1.5M`). Because `convExpr` never
produces an `.fvar` constructor, we use a static `.fvar 0 (.bvar 0)` sentinel
(`isErrExprSentinel` compiles to a single 1-byte tag check `lean_obj_tag(e) == 1`)
and convert `.defn`/`.axio`/`.quot` expressions directly into unwrapped
`CExpr .anon` values, falling back to `readRecordWith` only on sentinel/error
or non-singleton records. Proved bit-identical to `readRecord` (`readRecordFastAnon_eq`). -/

private def errExprSentinel : CExpr .anon := .fvar 0 (.bvar 0)

@[inline] private def isErrExprSentinel (e : @& CExpr .anon) : Bool :=
  match e with
  | .fvar _ _ => true
  | _ => false

private def letMetaDep : Ix.Kernel.LetMeta := { nonDep := false }
private def letMetaNonDep : Ix.Kernel.LetMeta := { nonDep := true }

private theorem internSort_anon_eq (l : CLevel) :
    internSort (md := .anon) l = .sort l := by
  cases l with
  | zero => rfl
  | param i =>
    simp only [internSort]
    split
    · simp [sortParamsAnon]
    · rfl
  | max _ _ | imax _ _ => rfl
  | succ u =>
    cases u with
    | zero => rfl
    | param i =>
      simp only [internSort]
      split
      · simp [sortSuccParamsAnon]
      · rfl
    | max _ _ | imax _ _ => rfl
    | succ v =>
      cases v with
      | zero => rfl
      | succ w => cases w <;> rfl
      | _ => rfl

private theorem internLevel1_eq_local (l : CLevel) : internLevel1 l = [l] := by
  cases l with
  | zero => rfl
  | param i =>
    simp only [internLevel1]
    split
    · simp [lvlListParams]
    · rfl
  | max _ _ | imax _ _ => rfl
  | succ u =>
    cases u with
    | zero => rfl
    | param i =>
      simp only [internLevel1]
      split
      · simp [lvlListSuccParams]
      · rfl
    | succ _ | max _ _ | imax _ _ => rfl

private theorem internLevel2_eq_local (l1 l2 : CLevel) : internLevel2 l1 l2 = [l1, l2] := by
  cases l1 with
  | param i =>
    cases l2 with
    | param j =>
      by_cases hi : i < 4
      · by_cases hj : j < 4
        · simp only [internLevel2, hi, hj, ↓reduceDIte, lvlListParamPairs, Array.getElem_map, Array.getElem_range]
          have hdiv : ∀ (a b : Nat), b < 4 → (a * 4 + b) / 4 = a := fun _ _ _ => by omega
          have hmod : ∀ (a b : Nat), b < 4 → (a * 4 + b) % 4 = b := fun _ _ _ => by omega
          rw [hdiv i j hj, hmod i j hj]
        · simp [internLevel2, hi, hj]
      · simp [internLevel2, hi]
    | zero | succ _ | max _ _ | imax _ _ => rfl
  | zero | succ _ | max _ _ | imax _ _ => rfl

private theorem internNullaryConst_anon_eq (k : CName .anon) :
    internNullaryConst k = .const k [] := by
  cases k with
  | id _ | aux _ _ => rfl
  | role r => cases r <;> rfl

private theorem internUnary0Role?_anon_sound (k : CName .anon) (e : CExpr .anon)
    (h : internUnary0Role? k = some e) : e = .const k [.param 0] := by
  cases k with
  | id _ | aux _ _ => cases h
  | role r => cases r <;> cases h <;> rfl

private theorem internUnaryZRole?_anon_sound (k : CName .anon) (e : CExpr .anon)
    (h : internUnaryZRole? k = some e) : e = .const k [.zero] := by
  cases k with
  | id _ | aux _ _ => cases h
  | role r => cases r <;> cases h <;> rfl

private theorem internLevelParams_eq_local (n : Nat) : internLevelParams n = List.range n := by
  simp only [internLevelParams]
  split
  · simp [lvlParamsRange]
  · rfl

private inductive RefEntryOpt where
  | idConst (k : CName .anon) (nullary : CExpr .anon)
  | roleConst (k : CName .anon) (nullary : CExpr .anon)
      (unary0 : Option (CExpr .anon)) (unaryZ : Option (CExpr .anon))
  | blob (natExpr : Option (CExpr .anon)) (strExpr : Option (CExpr .anon))

private def RefEntryOpt.Sound (cx : Ctx .anon) (a : Address) : RefEntryOpt → Prop
  | .idConst k nullary =>
      cx.keyAt a = .ok k ∧ nullary = .const k []
  | .roleConst k nullary u0 uZ =>
      cx.keyAt a = .ok k ∧ nullary = .const k [] ∧
      (∀ e, u0 = some e → e = .const k [.param 0]) ∧
      (∀ e, uZ = some e → e = .const k [.zero])
  | .blob natExpr strExpr =>
      (∀ e, natExpr = some e → ∃ n, natOfBlob cx.blob a = .ok n ∧ e = .lit (.natVal n)) ∧
      (∀ e, strExpr = some e → ∃ s, strOfBlob cx.blob a = .ok s ∧ e = .lit (.strVal s)) ∧
      (∀ k, cx.keyAt a ≠ .ok k)

@[inline] private def mkRefEntryOpt (cx : @& Ctx .anon) (lits : @& LitCache cx.blob)
    (a : Address) : RefEntryOpt :=
  match cx.keys.byAddress[a]? with
  | some k =>
    match k with
    | .id _ | .aux _ _ => .idConst k (.const k [])
    | .role _ => .roleConst k (internNullaryConst k) (internUnary0Role? k) (internUnaryZRole? k)
  | none =>
    match cx.keyAt a with
    | .ok k =>
      match k with
      | .id _ | .aux _ _ => .idConst k (.const k [])
      | .role _ => .roleConst k (internNullaryConst k) (internUnary0Role? k) (internUnaryZRole? k)
    | .error _ =>
      let natExpr : Option (CExpr .anon) :=
        if lits.nats.isEmpty then none
        else match lits.nats[a]? with
          | some (.ok n) => some (.lit (.natVal n))
          | _ => none
      let strExpr : Option (CExpr .anon) :=
        if lits.strs.isEmpty then none
        else match lits.strs[a]? with
          | some (.ok s) => some (.lit (.strVal s))
          | _ => none
      .blob natExpr strExpr

private theorem mkRefEntryOpt_sound (cx : Ctx .anon) (lits : LitCache cx.blob) (a : Address) :
    (mkRefEntryOpt cx lits a).Sound cx a := by
  unfold mkRefEntryOpt
  cases hby : cx.keys.byAddress[a]? with
  | some k =>
    have hKey : cx.keyAt a = .ok k := by unfold Ctx.keyAt; rw [hby]; rfl
    cases k with
    | id _ | aux _ _ => exact ⟨hKey, rfl⟩
    | role r =>
      exact ⟨hKey, internNullaryConst_anon_eq _, internUnary0Role?_anon_sound _,
        internUnaryZRole?_anon_sound _⟩
  | none =>
    cases hk : cx.keyAt a with
    | ok k =>
      cases k with
      | id _ | aux _ _ => exact ⟨hk, rfl⟩
      | role r =>
        exact ⟨hk, internNullaryConst_anon_eq _, internUnary0Role?_anon_sound _,
          internUnaryZRole?_anon_sound _⟩
    | error _ =>
      refine ⟨?_, ?_, fun k hk' => by rw [hk] at hk'; cases hk'⟩
      · intro e he
        split at he
        · cases he
        · cases hn : lits.nats[a]? with
          | none => rw [hn] at he; cases he
          | some rn =>
            rw [hn] at he
            cases rn with
            | error _ => cases he
            | ok n => cases he; exact ⟨n, (lits.nats_sound a (.ok n) hn).symm, rfl⟩
      · intro e he
        split at he
        · cases he
        · cases hs : lits.strs[a]? with
          | none => rw [hs] at he; cases he
          | some rs =>
            rw [hs] at he
            cases rs with
            | error _ => cases he
            | ok s => cases he; exact ⟨s, (lits.strs_sound a (.ok s) hs).symm, rfl⟩

@[inline] private def isSingletonInfo : Ixon.ConstantInfo → Bool
  | .defn _ | .recr _ | .axio _ | .quot _ => true
  | _ => false

/-- Proof-carrying 16 KiB bit-Bloom covering every key present in
`cx.keys.byAddress` AND every singleton address bound by `cx.roles.names`. -/
private structure NonTrivBloom (cx : Ctx .anon) where
  bloom : ByteArray
  hSound : ∀ a, (cx.keys.byAddress.contains a = true ∨
      cx.roles.names.contains (ConstRef.member a 0) = true) → bitBloomMayContain bloom a = true

@[inline] private def mkRefEntryOptFast (cx : @& Ctx .anon) (lits : @& LitCache cx.blob)
    (bl : @& ByteArray) (a : Address) : RefEntryOpt :=
  if bitBloomMayContain bl a then
    match cx.keys.byAddress[a]? with
    | some k =>
      match k with
      | .id _ | .aux _ _ => .idConst k (.const k [])
      | .role _ => .roleConst k (internNullaryConst k) (internUnary0Role? k) (internUnaryZRole? k)
    | none =>
      match cx.store a with
      | some c =>
        if isSingletonInfo c.info then
          match cx.roles.names[ConstRef.member a 0]? with
          | some k =>
            match k with
            | .id _ | .aux _ _ => .idConst k (.const k [])
            | .role _ => .roleConst k (internNullaryConst k) (internUnary0Role? k) (internUnaryZRole? k)
          | none =>
            let k : CName .anon := Key.id (md := .anon) a
            .idConst k (.const k [])
        else mkRefEntryOpt cx lits a
      | none =>
        let natExpr : Option (CExpr .anon) :=
          if lits.nats.isEmpty then none
          else match lits.nats[a]? with
            | some (.ok n) => some (.lit (.natVal n))
            | _ => none
        let strExpr : Option (CExpr .anon) :=
          if lits.strs.isEmpty then none
          else match lits.strs[a]? with
            | some (.ok s) => some (.lit (.strVal s))
            | _ => none
        .blob natExpr strExpr
  else
    match cx.store a with
    | some c =>
      if isSingletonInfo c.info then
        let k : CName .anon := Key.id (md := .anon) a
        .idConst k (.const k [])
      else mkRefEntryOpt cx lits a
    | none =>
      let natExpr : Option (CExpr .anon) :=
        if lits.nats.isEmpty then none
        else match lits.nats[a]? with
          | some (.ok n) => some (.lit (.natVal n))
          | _ => none
      let strExpr : Option (CExpr .anon) :=
        if lits.strs.isEmpty then none
        else match lits.strs[a]? with
          | some (.ok s) => some (.lit (.strVal s))
          | _ => none
      .blob natExpr strExpr

private theorem resolve_of_singleton {store : Store} {a : Address} {c : Ixon.Constant}
    (hs : store a = some c) (hSing : isSingletonInfo c.info = true) :
    resolve store a = some (.member a 0) := by
  unfold resolve; rw [hs]; dsimp only [bind, Option.bind]; unfold resolveSource
  cases hi : c.info <;> simp_all [isSingletonInfo]

private theorem mkRefEntryOptFast_sound (cx : Ctx .anon) (lits : LitCache cx.blob)
    (nt : NonTrivBloom cx) (a : Address) :
    (mkRefEntryOptFast cx lits nt.bloom a).Sound cx a := by
  have hBlobSound : ∀ (natE strE : Option (CExpr .anon)),
      natE = (if lits.nats.isEmpty then none else match lits.nats[a]? with | some (.ok n) => some (.lit (.natVal n)) | _ => none) →
      strE = (if lits.strs.isEmpty then none else match lits.strs[a]? with | some (.ok s) => some (.lit (.strVal s)) | _ => none) →
      (∀ k, cx.keyAt a ≠ .ok k) →
      (RefEntryOpt.blob natE strE).Sound cx a := by
    intro natE strE hnE hsE hNK
    subst hnE; subst hsE
    refine ⟨?_, ?_, hNK⟩
    · intro e he; split at he
      · cases he
      · cases hn : lits.nats[a]? with
        | none => rw [hn] at he; cases he
        | some rn =>
          rw [hn] at he; cases rn with
          | error _ => cases he
          | ok n => cases he; exact ⟨n, (lits.nats_sound a (.ok n) hn).symm, rfl⟩
    · intro e he; split at he
      · cases he
      · cases hs : lits.strs[a]? with
        | none => rw [hs] at he; cases he
        | some rs =>
          rw [hs] at he; cases rs with
          | error _ => cases he
          | ok s => cases he; exact ⟨s, (lits.strs_sound a (.ok s) hs).symm, rfl⟩
  unfold mkRefEntryOptFast
  by_cases hBl : bitBloomMayContain nt.bloom a = true
  · simp only [hBl, ↓reduceIte]
    cases hby : cx.keys.byAddress[a]? with
    | some k =>
      have hKey : cx.keyAt a = .ok k := by unfold Ctx.keyAt; rw [hby]; rfl
      cases k with
      | id _ | aux _ _ => exact ⟨hKey, rfl⟩
      | role _ => exact ⟨hKey, internNullaryConst_anon_eq _, internUnary0Role?_anon_sound _, internUnaryZRole?_anon_sound _⟩
    | none =>
      cases hst : cx.store a with
      | none =>
        exact hBlobSound _ _ rfl rfl fun k hk => by
          unfold Ctx.keyAt resolve at hk; rw [hby, hst] at hk; cases hk
      | some c =>
        by_cases hSing : isSingletonInfo c.info = true
        · simp only [hSing, ↓reduceIte]
          have hRes := resolve_of_singleton hst hSing
          cases hrn : cx.roles.names[ConstRef.member a 0]? with
          | some k =>
            have hKey : cx.keyAt a = .ok k := by unfold Ctx.keyAt; rw [hby, hRes]; dsimp only; rw [hrn]; rfl
            cases k with
            | id _ | aux _ _ => exact ⟨hKey, rfl⟩
            | role _ => exact ⟨hKey, internNullaryConst_anon_eq _, internUnary0Role?_anon_sound _, internUnaryZRole?_anon_sound _⟩
          | none =>
            have hKey : cx.keyAt a = .ok (Key.id (md := .anon) a) := by unfold Ctx.keyAt; rw [hby, hRes]; dsimp only; rw [hrn]; rfl
            exact ⟨hKey, rfl⟩
        · have hSingF : isSingletonInfo c.info = false := Bool.eq_false_iff.mpr hSing
          simp only [hSingF, Bool.false_eq_true, ↓reduceIte]
          exact mkRefEntryOpt_sound cx lits a
  · have hBlF : bitBloomMayContain nt.bloom a = false := Bool.eq_false_iff.mpr hBl
    simp only [hBlF, Bool.false_eq_true, ↓reduceIte]
    have hByNone : cx.keys.byAddress[a]? = none := by
      cases hc : cx.keys.byAddress.contains a with
      | true => exact absurd (nt.hSound a (Or.inl hc)) (by simp [hBlF])
      | false => exact Std.HashMap.getElem?_eq_none (by rw [← Std.HashMap.contains_iff_mem]; simp [hc])
    have hRoleNone : cx.roles.names[ConstRef.member a 0]? = none := by
      cases hc : cx.roles.names.contains (ConstRef.member a 0) with
      | true => exact absurd (nt.hSound a (Or.inr hc)) (by simp [hBlF])
      | false => exact Std.HashMap.getElem?_eq_none (by rw [← Std.HashMap.contains_iff_mem]; simp [hc])
    cases hst : cx.store a with
    | none =>
      exact hBlobSound _ _ rfl rfl fun k hk => by
        unfold Ctx.keyAt resolve at hk; rw [hByNone, hst] at hk; cases hk
    | some c =>
      by_cases hSing : isSingletonInfo c.info = true
      · simp only [hSing, ↓reduceIte]
        have hRes := resolve_of_singleton hst hSing
        have hKey : cx.keyAt a = .ok (Key.id (md := .anon) a) := by
          unfold Ctx.keyAt; rw [hByNone, hRes]; dsimp only; rw [hRoleNone]; rfl
        exact ⟨hKey, rfl⟩
      · have hSingF : isSingletonInfo c.info = false := Bool.eq_false_iff.mpr hSing
        simp only [hSingF, Bool.false_eq_true, ↓reduceIte]
        exact mkRefEntryOpt_sound cx lits a

@[inline] private def mapRefsOpt (cx : @& Ctx .anon) (lits : @& LitCache cx.blob)
    (bl? : @& Option (NonTrivBloom cx)) (rs : @& Array Address) : Array RefEntryOpt :=
  match bl? with
  | some nt => rs.map (mkRefEntryOptFast cx lits nt.bloom)
  | none => rs.map (mkRefEntryOpt cx lits)

private theorem mapRefsOpt_sound (cx : Ctx .anon) (lits : LitCache cx.blob)
    (bl? : Option (NonTrivBloom cx)) (rs : Array Address) :
    (mapRefsOpt cx lits bl? rs).size = rs.size ∧
    ∀ (i : Nat) (h1 : i < (mapRefsOpt cx lits bl? rs).size) (h2 : i < rs.size),
      (mapRefsOpt cx lits bl? rs)[i].Sound cx rs[i] := by
  unfold mapRefsOpt
  cases bl? with
  | none => exact ⟨by simp, fun i _ _ => by simp [mkRefEntryOpt_sound]⟩
  | some nt => exact ⟨by simp, fun i _ _ => by simp [mkRefEntryOptFast_sound]⟩

@[inline] private def mkRefEntryOptWith (cx : @& Ctx .anon) (lits : @& LitCache cx.blob)
    (bl? : @& Option (NonTrivBloom cx)) (a : Address) : RefEntryOpt :=
  match bl? with
  | some nt => mkRefEntryOptFast cx lits nt.bloom a
  | none => mkRefEntryOpt cx lits a

private theorem mkRefEntryOptWith_sound (cx : Ctx .anon) (lits : LitCache cx.blob)
    (bl? : Option (NonTrivBloom cx)) (a : Address) :
    (mkRefEntryOptWith cx lits bl? a).Sound cx a := by
  cases bl? with
  | none => exact mkRefEntryOpt_sound cx lits a
  | some nt => exact mkRefEntryOptFast_sound cx lits nt a

@[inline] private def arrLim64 {α : Type} (arr : @& Array α) : UInt64 :=
  arr.usize.toUInt64

private theorem lt_size_of_lt_arrLim64 {α : Type} (arr : Array α) (i : UInt64)
    (h : i < arrLim64 arr) : i.toNat < arr.size := by
  have h1 : i.toNat < arr.usize.toUInt64.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h2 : arr.usize.toUInt64.toNat = arr.usize.toNat := USize.toNat_toUInt64 _
  have h3 : arr.usize.toNat ≤ arr.size := by
    simp only [Array.usize, USize.toNat_ofNat']; exact Nat.mod_le _ _
  omega

private theorem toUSize_toNat_of_lt_arrLim64 {α : Type} (arr : Array α) (i : UInt64)
    (h : i < arrLim64 arr) : i.toUSize.toNat = i.toNat := by
  have h1 : i.toNat < arr.usize.toUInt64.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h2 : arr.usize.toUInt64.toNat = arr.usize.toNat := USize.toNat_toUInt64 _
  have h3 : arr.usize.toNat < USize.size := USize.toNat_lt_size _
  rw [UInt64.toNat_toUSize]
  exact Nat.mod_eq_of_lt (by rw [← USize.size]; omega)

@[inline] private def ugetU64 {α : Type} (arr : @& Array α) (i : UInt64)
    (h : i < arrLim64 arr) : α :=
  arr.uget i.toUSize (by
    rw [toUSize_toNat_of_lt_arrLim64 arr i h]
    exact lt_size_of_lt_arrLim64 arr i h)

private theorem ugetU64_eq {α : Type} (arr : Array α) (i : UInt64)
    (h : i < arrLim64 arr) :
    ugetU64 arr i h = arr[i.toNat]'(lt_size_of_lt_arrLim64 arr i h) := by
  simp [ugetU64, Array.uget, toUSize_toNat_of_lt_arrLim64 arr i h]

@[inline] private def mkBvarU64 (i : UInt64) : CExpr .anon :=
  if h : i < 4096 then
    Ix.Kernel.Expr.bvarPool.uget i.toUSize (by
      have hlt : i.toNat < 4096 := UInt64.lt_iff_toNat_lt.mp h
      have hsz : (Ix.Kernel.Expr.bvarPool (md := .anon)).size = 4096 := by
        simp [Ix.Kernel.Expr.bvarPool, Ix.Kernel.Expr.bvarPoolSize]
      have hus : i.toUSize.toNat = i.toNat := by
        rw [UInt64.toNat_toUSize]
        have hnb := System.Platform.numBits_eq
        exact Nat.mod_eq_of_lt (by rcases hnb with h | h <;> rw [h] <;> omega)
      omega)
  else .bvar i.toNat

private theorem mkBvarU64_eq (i : UInt64) : mkBvarU64 i = .bvar i.toNat := by
  unfold mkBvarU64
  split
  · next h =>
    have hlt : i.toNat < 4096 := UInt64.lt_iff_toNat_lt.mp h
    have hus : i.toUSize.toNat = i.toNat := by
      rw [UInt64.toNat_toUSize]
      have hnb := System.Platform.numBits_eq
      exact Nat.mod_eq_of_lt (by rcases hnb with h | h <;> rw [h] <;> omega)
    simp [Array.uget, Ix.Kernel.Expr.bvarPool, hus]
  · rfl

private def levelsArrOpt (univs : @& Array CLevel) (us : @& Array UInt64)
    (i : Nat) (acc : List CLevel) : Option (List CLevel) :=
  match i with
  | 0 => some acc
  | i' + 1 =>
    if h : i' < us.size then
      let ui := us[i']
      if hu : ui < arrLim64 univs then
        levelsArrOpt univs us i' (ugetU64 univs ui hu :: acc)
      else none
    else levelsArrOpt univs us i' acc

private theorem list_mapM_append_ok_local {α β ε : Type} {f : α → Except ε β}
    {xs ys : List α} {a b : List β}
    (h1 : xs.mapM f = .ok a) (h2 : ys.mapM f = .ok b) :
    (xs ++ ys).mapM f = .ok (a ++ b) := by
  induction xs generalizing a with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h1
    subst h1; exact h2
  | cons x rest ih =>
    simp only [List.mapM_cons, bind, Except.bind] at h1 ⊢
    cases hfx : f x with
    | error _ => rw [hfx] at h1; cases h1
    | ok vx =>
      rw [hfx] at h1
      cases hr : rest.mapM f with
      | error _ => rw [hr] at h1; cases h1
      | ok vr =>
        rw [hr] at h1
        simp only [pure, Except.pure, Except.ok.injEq] at h1
        subst h1
        simp only [List.cons_append, List.mapM_cons, bind, Except.bind, hfx, ih hr]; rfl

private theorem levelsArrOpt_sound (ecx : ECx .anon) (us : Array UInt64) :
    ∀ (i : Nat), i ≤ us.size → ∀ acc ls,
      levelsArrOpt ecx.univs us i acc = some ls →
      ∃ pfx, (us.toList.take i).mapM ecx.level = .ok pfx ∧ ls = pfx ++ acc := by
  intro i
  induction i with
  | zero =>
    intro _ acc ls h
    simp only [levelsArrOpt, Option.some.injEq] at h
    exact ⟨[], rfl, h.symm⟩
  | succ i' ih =>
    intro hi acc ls h
    have hlt : i' < us.size := Nat.lt_of_succ_le hi
    simp only [levelsArrOpt, hlt, ↓reduceDIte] at h
    split at h
    · next hu =>
      rw [ugetU64_eq] at h
      have huNat : us[i'].toNat < ecx.univs.size := lt_size_of_lt_arrLim64 ecx.univs us[i'] hu
      obtain ⟨pfx, hmap, hls⟩ := ih (Nat.le_of_lt hlt) _ ls h
      have htake : us.toList.take (i' + 1) = us.toList.take i' ++ [us[i']] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hlt)]; rfl
      have hLvl : ecx.level us[i'] = .ok ecx.univs[us[i'].toNat] := by
        unfold ECx.level; rw [Array.getElem?_eq_getElem huNat]; rfl
      have hOne : ([us[i']]).mapM ecx.level = .ok [ecx.univs[us[i'].toNat]] := by
        simp [List.mapM_cons, hLvl, pure, Except.pure, bind, Except.bind]
      refine ⟨pfx ++ [ecx.univs[us[i'].toNat]], ?_, by simpa [List.append_assoc] using hls⟩
      rw [htake]
      exact list_mapM_append_ok_local hmap hOne
    · cases h

private theorem levelsArrOpt_full_sound (ecx : ECx .anon) (us : Array UInt64) (ls : List CLevel)
    (h : levelsArrOpt ecx.univs us us.size [] = some ls) :
    ecx.levels us = .ok ls := by
  obtain ⟨pfx, hmap, hls⟩ := levelsArrOpt_sound ecx us us.size (Nat.le_refl _) [] ls h
  have htake : us.toList.take us.size = us.toList := List.take_of_length_le (by simp)
  rw [htake] at hmap
  rw [List.append_nil] at hls
  subst hls; exact hmap

private theorem ecx_levels_of_n0 (ecx : ECx .anon) (us : Array UInt64) (h0 : us.size = 0) :
    ecx.levels us = .ok [] := by
  have hnil : us.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
  unfold ECx.levels; rw [hnil]; rfl

private theorem ecx_levels_of_n1 (ecx : ECx .anon) (us : Array UInt64) (h1 : us.size = 1)
    {hu : (us[0]'(by omega)).toNat < ecx.univs.size} :
    ecx.levels us = .ok [ecx.univs[(us[0]'(by omega)).toNat]] := by
  have hl : us.toList = [us[0]'(by omega)] := by
    cases us with
    | mk l =>
      cases l with
      | nil => simp at h1
      | cons a l' =>
        cases l' with
        | nil => rfl
        | cons _ _ => simp at h1
  unfold ECx.levels ECx.level
  rw [hl, List.mapM_cons, List.mapM_nil, Array.getElem?_eq_getElem hu]; rfl

private theorem ecx_levels_of_n2 (ecx : ECx .anon) (us : Array UInt64) (h2 : us.size = 2)
    {hu1 : (us[0]'(by omega)).toNat < ecx.univs.size}
    {hu2 : (us[1]'(by omega)).toNat < ecx.univs.size} :
    ecx.levels us = .ok [ecx.univs[(us[0]'(by omega)).toNat], ecx.univs[(us[1]'(by omega)).toNat]] := by
  have hl : us.toList = [us[0]'(by omega), us[1]'(by omega)] := by
    cases us with
    | mk l =>
      cases l with
      | nil => simp at h2
      | cons a l' =>
        cases l' with
        | nil => simp at h2
        | cons b l'' =>
          cases l'' with
          | nil => rfl
          | cons _ _ => simp at h2
  unfold ECx.levels ECx.level
  rw [hl, List.mapM_cons, List.mapM_cons, List.mapM_nil,
      Array.getElem?_eq_getElem hu1, Array.getElem?_eq_getElem hu2]; rfl

/-- Cold path for `≥ 2` universe arguments on `.ref`/`.recur`, kept out-of-line
so `convExprOpt`'s hot switch stays compact in L1 instruction cache. -/
@[noinline] private def convConstLevelsSlow (univs : @& Array CLevel) (k : @& CName .anon)
    (us : @& Array UInt64) (n : Nat) : CExpr .anon :=
  if _h2 : n = 2 then
    if hsz : 1 < us.size then
      let ui1 := us.uget 0 (by simp; omega)
      if hu1 : ui1 < arrLim64 univs then
        let ui2 := us.uget 1 (by simp; omega)
        if hu2 : ui2 < arrLim64 univs then
          .const k (internLevel2 (ugetU64 univs ui1 hu1) (ugetU64 univs ui2 hu2))
        else errExprSentinel
      else errExprSentinel
    else errExprSentinel
  else
    match levelsArrOpt univs us n [] with
    | some ls => .const k ls
    | none => errExprSentinel

private theorem convConstLevelsSlow_sound (ecx : ECx .anon) (k : CName .anon) (us : Array UInt64)
    (hne : isErrExprSentinel (convConstLevelsSlow ecx.univs k us us.size) = false) :
    (do let ls ← ecx.levels us; pure (Ix.Kernel.Expr.const k ls)) =
      .ok (convConstLevelsSlow ecx.univs k us us.size) := by
  unfold convConstLevelsSlow at hne ⊢
  by_cases h2 : us.size = 2
  · simp only [h2, Nat.one_lt_two, ↓reduceDIte] at hne ⊢
    have h0eq : us.uget 0 (by simp; omega) = us[0]'(by omega) := by simp [Array.uget]
    have h1eq : us.uget 1 (by simp; omega) = us[1]'(by omega) := by simp [Array.uget]
    by_cases hu1 : us.uget 0 (by simp; omega) < arrLim64 ecx.univs
    · simp only [hu1, ↓reduceDIte] at hne ⊢
      by_cases hu2 : us.uget 1 (by simp; omega) < arrLim64 ecx.univs
      · simp only [hu2, ↓reduceDIte]
        rw [ugetU64_eq, ugetU64_eq, internLevel2_eq_local]
        have hu1' : (us[0]'(by omega)).toNat < ecx.univs.size := by
          rw [← h0eq]; exact lt_size_of_lt_arrLim64 ecx.univs _ hu1
        have hu2' : (us[1]'(by omega)).toNat < ecx.univs.size := by
          rw [← h1eq]; exact lt_size_of_lt_arrLim64 ecx.univs _ hu2
        simp only [bind, Except.bind, pure, Except.pure, ecx_levels_of_n2 ecx us h2 (hu1 := hu1') (hu2 := hu2'),
          h0eq, h1eq]
      · simp only [hu2, ↓reduceDIte] at hne; cases hne
    · simp only [hu1, ↓reduceDIte] at hne; cases hne
  · simp only [h2, ↓reduceDIte] at hne ⊢
    cases hls : levelsArrOpt ecx.univs us us.size [] with
    | none => rw [hls] at hne; cases hne
    | some ls =>
      simp only [bind, Except.bind, pure, Except.pure, levelsArrOpt_full_sound ecx us ls hls]

/-- Cold path for `.recur` nodes in `convExprOpt`. -/
@[noinline] private def convRecurOpt (univs : @& Array CLevel) (self0 : @& Option (CName .anon))
    (i : UInt64) (us : @& Array UInt64) : CExpr .anon :=
  if i == 0 then
    match self0 with
    | none => errExprSentinel
    | some k =>
      let n := us.size
      if _h0 : n = 0 then internNullaryConst k
      else if _h1 : n = 1 then
        let ui := us.uget 0 (by simp; omega)
        if hu : ui < arrLim64 univs then
          match ugetU64 univs ui hu with
          | .param 0 => match internUnary0Role? k with | some e => e | none => .const k lvlListParam0
          | .zero => match internUnaryZRole? k with | some e => e | none => .const k lvlListZero
          | l => .const k (internLevel1 l)
        else errExprSentinel
      else convConstLevelsSlow univs k us n
  else errExprSentinel

/-- Zero-`Except`-allocation `.anon` expression converter using `errExprSentinel`
(`.fvar 0 (.bvar 0)`) to report errors with a single 1-byte tag check and
unboxed `UInt64`/`USize` array indexing (`ugetU64`, `mkBvarU64`). -/
private def convExprOpt (univs : @& Array CLevel) (sorts : @& Array (CExpr .anon))
    (refs : @& Array RefEntryOpt) (self0 : @& Option (CName .anon))
    (tbl : @& Array (CExpr .anon)) : (@& Ixon.Expr) → CExpr .anon
  | .var i => mkBvarU64 i
  | .sort i =>
    if h : i < arrLim64 sorts then ugetU64 sorts i h else errExprSentinel
  | .ref i us =>
    if h : i < arrLim64 refs then
      match ugetU64 refs i h with
      | .idConst k nullary =>
        let n := us.size
        if _h0 : n = 0 then nullary
        else if _h1 : n = 1 then
          let ui := us.uget 0 (by simp; omega)
          if hu : ui < arrLim64 univs then .const k (internLevel1 (ugetU64 univs ui hu))
          else errExprSentinel
        else convConstLevelsSlow univs k us n
      | .roleConst k nullary u0 uZ =>
        let n := us.size
        if _h0 : n = 0 then nullary
        else if _h1 : n = 1 then
          let ui := us.uget 0 (by simp; omega)
          if hu : ui < arrLim64 univs then
            match ugetU64 univs ui hu with
            | .param 0 => match u0 with | some e => e | none => .const k lvlListParam0
            | .zero => match uZ with | some e => e | none => .const k lvlListZero
            | l => .const k (internLevel1 l)
          else errExprSentinel
        else convConstLevelsSlow univs k us n
      | .blob _ _ => errExprSentinel
    else errExprSentinel
  | .recur i us => convRecurOpt univs self0 i us
  | .prj i field v =>
    if h : i < arrLim64 refs then
      match ugetU64 refs i h with
      | .idConst k _ | .roleConst k _ _ _ =>
        let v' := convExprOpt univs sorts refs self0 tbl v
        if isErrExprSentinel v' then errExprSentinel else .proj k field.toNat v'
      | .blob _ _ => errExprSentinel
    else errExprSentinel
  | .str i =>
    if h : i < arrLim64 refs then
      match ugetU64 refs i h with
      | .blob _ (some e) => e
      | _ => errExprSentinel
    else errExprSentinel
  | .nat i =>
    if h : i < arrLim64 refs then
      match ugetU64 refs i h with
      | .blob (some e) _ => e
      | _ => errExprSentinel
    else errExprSentinel
  | .app f a =>
    let f' := convExprOpt univs sorts refs self0 tbl f
    if isErrExprSentinel f' then errExprSentinel
    else
      let a' := convExprOpt univs sorts refs self0 tbl a
      if isErrExprSentinel a' then errExprSentinel
      else .app f' a'
  | .lam t b =>
    let t' := convExprOpt univs sorts refs self0 tbl t
    if isErrExprSentinel t' then errExprSentinel
    else
      let b' := convExprOpt univs sorts refs self0 tbl b
      if isErrExprSentinel b' then errExprSentinel
      else .lam t' b' BinderMeta.leanNever
  | .all t b =>
    let t' := convExprOpt univs sorts refs self0 tbl t
    if isErrExprSentinel t' then errExprSentinel
    else
      let b' := convExprOpt univs sorts refs self0 tbl b
      if isErrExprSentinel b' then errExprSentinel
      else .forallE t' b' BinderMeta.leanNever
  | .letE nonDep _ t v b =>
    let t' := convExprOpt univs sorts refs self0 tbl t
    if isErrExprSentinel t' then errExprSentinel
    else
      let v' := convExprOpt univs sorts refs self0 tbl v
      if isErrExprSentinel v' then errExprSentinel
      else
        let b' := convExprOpt univs sorts refs self0 tbl b
        if isErrExprSentinel b' then errExprSentinel
        else .letE t' v' b' (if nonDep then letMetaNonDep else letMetaDep)
  | .share i =>
    if h : i < arrLim64 tbl then ugetU64 tbl i h else errExprSentinel

private def TblOptMatch (tblOpt : Array (CExpr .anon)) (tblSpec : Array (ReadM (CExpr .anon))) : Prop :=
  tblOpt.size = tblSpec.size ∧
  ∀ (i : Nat) (h1 : i < tblOpt.size) (h2 : i < tblSpec.size),
    isErrExprSentinel tblOpt[i] = false → tblSpec[i] = .ok tblOpt[i]

private theorem convExprOpt_sound (ecx : ECx .anon)
    (sorts : Array (CExpr .anon)) (refs : Array RefEntryOpt)
    (self0 : Option (CName .anon))
    (tblOpt : Array (CExpr .anon)) (tblSpec : Array (ReadM (CExpr .anon)))
    (hSorts : sorts.size = ecx.univs.size ∧
      ∀ (i : Nat) (h1 : i < sorts.size) (h2 : i < ecx.univs.size), sorts[i] = .sort ecx.univs[i])
    (hRefs : refs.size = ecx.src.refs.size ∧
      ∀ (i : Nat) (h1 : i < refs.size) (h2 : i < ecx.src.refs.size), refs[i].Sound ecx.cx ecx.src.refs[i])
    (hSelf0 : ∀ k, self0 = some k → ecx.self 0 = some (.ok k))
    (hTbl : TblOptMatch tblOpt tblSpec)
    (x : Ixon.Expr) :
    isErrExprSentinel (convExprOpt ecx.univs sorts refs self0 tblOpt x) = false →
    convExpr ecx tblSpec x = .ok (convExprOpt ecx.univs sorts refs self0 tblOpt x) := by
  induction x with
  | var i => intro _; simp [convExprOpt, convExpr, mkBvarU64_eq, pure, Except.pure]
  | sort i =>
    intro hne
    unfold convExprOpt at hne ⊢
    by_cases hi : i < arrLim64 sorts
    · simp only [hi, ↓reduceDIte] at hne ⊢
      rw [ugetU64_eq]
      have hiNat : i.toNat < sorts.size := lt_size_of_lt_arrLim64 sorts i hi
      have hu : i.toNat < ecx.univs.size := hSorts.1 ▸ hiNat
      rw [hSorts.2 i.toNat hiNat hu]
      unfold convExpr ECx.level
      rw [Array.getElem?_eq_getElem hu]; rfl
    · simp only [hi, ↓reduceDIte] at hne; cases hne
  | ref i us =>
    intro hne
    unfold convExprOpt at hne ⊢
    dsimp only at hne ⊢
    by_cases hi : i < arrLim64 refs
    · simp only [hi, ↓reduceDIte] at hne ⊢
      rw [ugetU64_eq] at hne ⊢
      have hiNat : i.toNat < refs.size := lt_size_of_lt_arrLim64 refs i hi
      have hr : i.toNat < ecx.src.refs.size := hRefs.1 ▸ hiNat
      have hSound := hRefs.2 i.toNat hiNat hr
      have hKeyAt : ∀ k, ecx.cx.keyAt ecx.src.refs[i.toNat] = .ok k → ecx.keyAt i = .ok k := fun k hk => by
        unfold ECx.keyAt; rw [Array.getElem?_eq_getElem hr]; exact hk
      cases hre : refs[i.toNat] with
      | blob _ _ => simp only [hre] at hne; cases hne
      | idConst k nullary =>
        rw [hre] at hSound
        simp only [hre] at hne ⊢
        rcases hSound with ⟨hK, rfl⟩
        unfold convExpr
        rw [hKeyAt k hK]; dsimp only [bind, Except.bind, pure, Except.pure]
        by_cases h0 : us.size = 0
        · simp only [h0, ↓reduceDIte]; rw [ecx_levels_of_n0 ecx us h0]
        · simp only [h0, ↓reduceDIte] at hne ⊢
          by_cases h1 : us.size = 1
          · simp only [h1, ↓reduceDIte] at hne ⊢
            have h0eq : us.uget 0 (by simp; omega) = us[0]'(by omega) := by simp [Array.uget]
            by_cases hu : us.uget 0 (by simp; omega) < arrLim64 ecx.univs
            · simp only [hu, ↓reduceDIte]
              rw [ugetU64_eq, internLevel1_eq_local]
              have huNat : (us[0]'(by omega)).toNat < ecx.univs.size := by
                rw [← h0eq]; exact lt_size_of_lt_arrLim64 ecx.univs _ hu
              rw [ecx_levels_of_n1 ecx us h1 (hu := huNat)]
              simp only [h0eq]
            · simp only [hu, ↓reduceDIte] at hne; cases hne
          · simp only [h1, ↓reduceDIte] at hne ⊢
            exact convConstLevelsSlow_sound ecx k us hne
      | roleConst k nullary u0 uZ =>
        rw [hre] at hSound
        simp only [hre] at hne ⊢
        rcases hSound with ⟨hK, rfl, hu0, huZ⟩
        unfold convExpr
        rw [hKeyAt k hK]; dsimp only [bind, Except.bind, pure, Except.pure]
        by_cases h0 : us.size = 0
        · simp only [h0, ↓reduceDIte]; rw [ecx_levels_of_n0 ecx us h0]
        · simp only [h0, ↓reduceDIte] at hne ⊢
          by_cases h1 : us.size = 1
          · simp only [h1, ↓reduceDIte] at hne ⊢
            have h0eq : us.uget 0 (by simp; omega) = us[0]'(by omega) := by simp [Array.uget]
            by_cases hu : us.uget 0 (by simp; omega) < arrLim64 ecx.univs
            · simp only [hu, ↓reduceDIte]
              rw [ugetU64_eq]
              have huNat : (us[0]'(by omega)).toNat < ecx.univs.size := by
                rw [← h0eq]; exact lt_size_of_lt_arrLim64 ecx.univs _ hu
              rw [ecx_levels_of_n1 ecx us h1 (hu := huNat)]
              simp only [h0eq]
              cases hl : ecx.univs[(us[0]'(by omega)).toNat] with
              | zero => cases hZ : uZ with
                | none => rfl
                | some e => rw [huZ e hZ]
              | param p =>
                cases p with
                | zero => cases hZ : u0 with
                  | none => rfl
                  | some e => rw [hu0 e hZ]; rfl
                | succ n => simp only [internLevel1_eq_local]
              | succ _ | max _ _ | imax _ _ => simp only [internLevel1_eq_local]
            · simp only [hu, ↓reduceDIte] at hne; cases hne
          · simp only [h1, ↓reduceDIte] at hne ⊢
            exact convConstLevelsSlow_sound ecx k us hne
    · simp only [hi, ↓reduceDIte] at hne; cases hne
  | recur i us =>
    intro hne
    unfold convExprOpt convRecurOpt at hne ⊢
    by_cases hi0 : (i == 0) = true
    · simp only [hi0, ↓reduceIte] at hne ⊢
      have hiNat : i.toNat = 0 := by have := eq_of_beq hi0; subst this; rfl
      cases hs0 : self0 with
      | none => rw [hs0] at hne; cases hne
      | some k =>
        simp only [hs0] at hne ⊢
        unfold convExpr
        rw [hiNat, hSelf0 k hs0]; dsimp only [bind, Except.bind, pure, Except.pure]
        by_cases h0 : us.size = 0
        · simp only [h0, ↓reduceDIte]; rw [ecx_levels_of_n0 ecx us h0, internNullaryConst_anon_eq]
        · simp only [h0, ↓reduceDIte] at hne ⊢
          by_cases h1 : us.size = 1
          · simp only [h1, ↓reduceDIte] at hne ⊢
            have h0eq : us.uget 0 (by simp; omega) = us[0]'(by omega) := by simp [Array.uget]
            by_cases hu : us.uget 0 (by simp; omega) < arrLim64 ecx.univs
            · simp only [hu, ↓reduceDIte]
              rw [ugetU64_eq]
              have huNat : (us[0]'(by omega)).toNat < ecx.univs.size := by
                rw [← h0eq]; exact lt_size_of_lt_arrLim64 ecx.univs _ hu
              rw [ecx_levels_of_n1 ecx us h1 (hu := huNat)]
              simp only [h0eq]
              cases hl : ecx.univs[(us[0]'(by omega)).toNat] with
              | zero => cases hZ : internUnaryZRole? k with
                | none => rfl
                | some e => rw [internUnaryZRole?_anon_sound k e hZ]
              | param p =>
                cases p with
                | zero => cases hZ : internUnary0Role? k with
                  | none => rfl
                  | some e => rw [internUnary0Role?_anon_sound k e hZ]; rfl
                | succ n => simp only [internLevel1_eq_local]
              | succ _ | max _ _ | imax _ _ => simp only [internLevel1_eq_local]
            · simp only [hu, ↓reduceDIte] at hne; cases hne
          · simp only [h1, ↓reduceDIte] at hne ⊢
            exact convConstLevelsSlow_sound ecx k us hne
    · have hi0F : (i == 0) = false := Bool.eq_false_iff.mpr hi0
      simp only [hi0F, Bool.false_eq_true, ↓reduceIte] at hne; cases hne
  | prj i field v ih =>
    intro hne
    unfold convExprOpt at hne ⊢
    dsimp only at hne ⊢
    by_cases hi : i < arrLim64 refs
    · simp only [hi, ↓reduceDIte] at hne ⊢
      rw [ugetU64_eq] at hne ⊢
      have hiNat : i.toNat < refs.size := lt_size_of_lt_arrLim64 refs i hi
      have hr : i.toNat < ecx.src.refs.size := hRefs.1 ▸ hiNat
      have hSound := hRefs.2 i.toNat hiNat hr
      cases hre : refs[i.toNat] with
      | blob _ _ => simp only [hre] at hne; cases hne
      | idConst k _ =>
        rw [hre] at hSound; simp only [hre] at hne ⊢
        cases hv : isErrExprSentinel (convExprOpt ecx.univs sorts refs self0 tblOpt v) with
        | true => simp only [hv, ↓reduceIte] at hne; cases hne
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold convExpr ECx.keyAt
          rw [Array.getElem?_eq_getElem hr]; dsimp only
          rw [hSound.1, ih hv]; rfl
      | roleConst k _ _ _ =>
        rw [hre] at hSound; simp only [hre] at hne ⊢
        cases hv : isErrExprSentinel (convExprOpt ecx.univs sorts refs self0 tblOpt v) with
        | true => simp only [hv, ↓reduceIte] at hne; cases hne
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold convExpr ECx.keyAt
          rw [Array.getElem?_eq_getElem hr]; dsimp only
          rw [hSound.1, ih hv]; rfl
    · simp only [hi, ↓reduceDIte] at hne; cases hne
  | str i =>
    intro hne
    unfold convExprOpt at hne ⊢
    by_cases hi : i < arrLim64 refs
    · simp only [hi, ↓reduceDIte] at hne ⊢
      rw [ugetU64_eq] at hne ⊢
      have hiNat : i.toNat < refs.size := lt_size_of_lt_arrLim64 refs i hi
      have hr : i.toNat < ecx.src.refs.size := hRefs.1 ▸ hiNat
      have hSound := hRefs.2 i.toNat hiNat hr
      cases hre : refs[i.toNat] with
      | idConst _ _ | roleConst _ _ _ _ => simp only [hre] at hne; cases hne
      | blob natE strE =>
        rw [hre] at hSound; simp only [hre] at hne ⊢
        cases strE with
        | none => cases hne
        | some e =>
          obtain ⟨s, hStr, rfl⟩ := hSound.2.1 e rfl
          unfold convExpr ECx.blobAt
          rw [Array.getElem?_eq_getElem hr]; dsimp only
          unfold strOfBlob at hStr
          cases hb : ecx.cx.blob ecx.src.refs[i.toNat] with
          | none => rw [hb] at hStr; cases hStr
          | some bytes =>
            rw [hb] at hStr; dsimp only at hStr ⊢
            cases hu8 : String.fromUTF8? bytes with
            | none => rw [hu8] at hStr; cases hStr
            | some s' =>
              rw [hu8] at hStr
              simp only [pure, Except.pure, Except.ok.injEq] at hStr
              subst hStr
              simp [bind, Except.bind, pure, Except.pure, hu8]
    · simp only [hi, ↓reduceDIte] at hne; cases hne
  | nat i =>
    intro hne
    unfold convExprOpt at hne ⊢
    by_cases hi : i < arrLim64 refs
    · simp only [hi, ↓reduceDIte] at hne ⊢
      rw [ugetU64_eq] at hne ⊢
      have hiNat : i.toNat < refs.size := lt_size_of_lt_arrLim64 refs i hi
      have hr : i.toNat < ecx.src.refs.size := hRefs.1 ▸ hiNat
      have hSound := hRefs.2 i.toNat hiNat hr
      cases hre : refs[i.toNat] with
      | idConst _ _ | roleConst _ _ _ _ => simp only [hre] at hne; cases hne
      | blob natE strE =>
        rw [hre] at hSound; simp only [hre] at hne ⊢
        cases natE with
        | none => cases hne
        | some e =>
          obtain ⟨n, hNat, rfl⟩ := hSound.1 e rfl
          unfold convExpr ECx.natAt ECx.blobAt
          rw [Array.getElem?_eq_getElem hr]; dsimp only
          unfold natOfBlob at hNat
          cases hb : ecx.cx.blob ecx.src.refs[i.toNat] with
          | none => rw [hb] at hNat; cases hNat
          | some bytes =>
            rw [hb] at hNat; dsimp only at hNat ⊢
            cases hc : canonicalNatural bytes with
            | false => rw [hc] at hNat; cases hNat
            | true =>
              rw [hc] at hNat
              simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at hNat
              subst hNat
              simp [bind, Except.bind, pure, Except.pure, hc]
    · simp only [hi, ↓reduceDIte] at hne; cases hne
  | app f a ihf iha =>
    intro hne
    unfold convExprOpt at hne ⊢
    dsimp only at hne ⊢
    cases hf : isErrExprSentinel (convExprOpt ecx.univs sorts refs self0 tblOpt f) with
    | true => simp only [hf, ↓reduceIte] at hne; cases hne
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      cases ha : isErrExprSentinel (convExprOpt ecx.univs sorts refs self0 tblOpt a) with
      | true => simp only [ha, ↓reduceIte] at hne; cases hne
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold convExpr; rw [ihf hf, iha ha]; rfl
  | lam t b iht ihb =>
    intro hne
    unfold convExprOpt at hne ⊢
    dsimp only at hne ⊢
    cases ht : isErrExprSentinel (convExprOpt ecx.univs sorts refs self0 tblOpt t) with
    | true => simp only [ht, ↓reduceIte] at hne; cases hne
    | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      cases hb : isErrExprSentinel (convExprOpt ecx.univs sorts refs self0 tblOpt b) with
      | true => simp only [hb, ↓reduceIte] at hne; cases hne
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold convExpr; rw [iht ht, ihb hb]; rfl
  | all t b iht ihb =>
    intro hne
    unfold convExprOpt at hne ⊢
    dsimp only at hne ⊢
    cases ht : isErrExprSentinel (convExprOpt ecx.univs sorts refs self0 tblOpt t) with
    | true => simp only [ht, ↓reduceIte] at hne; cases hne
    | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      cases hb : isErrExprSentinel (convExprOpt ecx.univs sorts refs self0 tblOpt b) with
      | true => simp only [hb, ↓reduceIte] at hne; cases hne
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold convExpr; rw [iht ht, ihb hb]; rfl
  | letE nonDep _ t v b iht ihv ihb =>
    intro hne
    unfold convExprOpt at hne ⊢
    dsimp only at hne ⊢
    cases ht : isErrExprSentinel (convExprOpt ecx.univs sorts refs self0 tblOpt t) with
    | true => simp only [ht, ↓reduceIte] at hne; cases hne
    | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      cases hv : isErrExprSentinel (convExprOpt ecx.univs sorts refs self0 tblOpt v) with
      | true => simp only [hv, ↓reduceIte] at hne; cases hne
      | false =>
        simp only [hv, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        cases hb : isErrExprSentinel (convExprOpt ecx.univs sorts refs self0 tblOpt b) with
        | true => simp only [hb, ↓reduceIte] at hne; cases hne
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold convExpr; rw [iht ht, ihv hv, ihb hb]
          cases nonDep <;> rfl
  | share i =>
    intro hne
    unfold convExprOpt at hne ⊢
    by_cases hi : i < arrLim64 tblOpt
    · simp only [hi, ↓reduceDIte] at hne ⊢
      rw [ugetU64_eq] at hne ⊢
      have hiNat : i.toNat < tblOpt.size := lt_size_of_lt_arrLim64 tblOpt i hi
      have hi2 : i.toNat < tblSpec.size := hTbl.1 ▸ hiNat
      unfold convExpr
      rw [Array.getElem?_eq_getElem hi2]
      exact hTbl.2 i.toNat hiNat hi2 hne
    · simp only [hi, ↓reduceDIte] at hne; cases hne

private def mkSharingTblOptGo (univs : @& Array CLevel) (sorts : @& Array (CExpr .anon))
    (refs : @& Array RefEntryOpt) (self0 : @& Option (CName .anon))
    (sharing : @& Array Ixon.Expr) (i : Nat) (tbl : Array (CExpr .anon)) : Array (CExpr .anon) :=
  if h : i < sharing.size then
    let e := convExprOpt univs sorts refs self0 tbl sharing[i]
    mkSharingTblOptGo univs sorts refs self0 sharing (i + 1) (tbl.push e)
  else tbl
termination_by sharing.size - i

private theorem mkSharingTblOptGo_sound (ecx : ECx .anon)
    (sorts : Array (CExpr .anon)) (refs : Array RefEntryOpt)
    (self0 : Option (CName .anon))
    (hSorts : sorts.size = ecx.univs.size ∧
      ∀ (i : Nat) (h1 : i < sorts.size) (h2 : i < ecx.univs.size), sorts[i] = .sort ecx.univs[i])
    (hRefs : refs.size = ecx.src.refs.size ∧
      ∀ (i : Nat) (h1 : i < refs.size) (h2 : i < ecx.src.refs.size), refs[i].Sound ecx.cx ecx.src.refs[i])
    (hSelf0 : ∀ k, self0 = some k → ecx.self 0 = some (.ok k))
    (i : Nat) (tblOpt : Array (CExpr .anon)) (tblSpec : Array (ReadM (CExpr .anon)))
    (hTbl : TblOptMatch tblOpt tblSpec) :
    TblOptMatch (mkSharingTblOptGo ecx.univs sorts refs self0 ecx.src.sharing i tblOpt)
      ((ecx.src.sharing.toList.drop i).foldl (fun t entry => t.push (convExpr ecx t entry)) tblSpec) := by
  unfold mkSharingTblOptGo
  by_cases hi : i < ecx.src.sharing.size
  · simp only [hi, ↓reduceDIte]
    have hdrop : ecx.src.sharing.toList.drop i =
        ecx.src.sharing[i] :: ecx.src.sharing.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]; rfl
    rw [hdrop, List.foldl_cons]
    refine mkSharingTblOptGo_sound ecx sorts refs self0 hSorts hRefs hSelf0 (i + 1) _ _ ?_
    refine ⟨by simp [hTbl.1], fun j hj1 hj2 hne => ?_⟩
    by_cases hlt : j < tblOpt.size
    · have hlt2 : j < tblSpec.size := hTbl.1 ▸ hlt
      rw [Array.getElem_push_lt hlt] at hne ⊢
      rw [Array.getElem_push_lt hlt2]
      exact hTbl.2 j hlt hlt2 hne
    · have hjEq1 : j = tblOpt.size := by simp at hj1; omega
      have hjEq2 : j = tblSpec.size := by rw [← hTbl.1]; exact hjEq1
      subst hjEq1
      rw [Array.getElem_push_eq] at hne ⊢
      have : (tblSpec.push (convExpr ecx tblSpec ecx.src.sharing[i]))[tblOpt.size]'hj2 =
          convExpr ecx tblSpec ecx.src.sharing[i] := by
        simp [hjEq2]
      rw [this]
      exact convExprOpt_sound ecx sorts refs self0 tblOpt tblSpec hSorts hRefs hSelf0 hTbl _ hne
  · simp only [hi, ↓reduceDIte]
    have hge : ecx.src.sharing.toList.length ≤ i := by simp; omega
    rw [List.drop_eq_nil_of_le hge, List.foldl_nil]
    exact hTbl
termination_by ecx.src.sharing.size - i

private theorem memberReader_mk'_tbl_foldl (cx : Ctx .anon) (src : Ixon.Constant)
    (param : Nat → LevelParam) (self : Nat → Option (ReadM (CName .anon))) :
    let ecx : ECx .anon := ⟨cx, src, src.univs.map (convUniv param), self⟩
    (MemberReader.mk' cx src param self).tbl =
      src.sharing.toList.foldl (fun t entry => t.push (convExpr ecx t entry)) #[] := by
  have hForIn : ∀ (xs : List Ixon.Expr) (f : Array (ReadM (CExpr .anon)) → Ixon.Expr → Array (ReadM (CExpr .anon)))
      (acc : Array (ReadM (CExpr .anon))),
      (forIn (m := Id) xs acc fun a b => ForInStep.yield (f b a)) = xs.foldl f acc := by
    intro xs f
    induction xs with
    | nil => intro _; rfl
    | cons x rest ih => intro acc; rw [List.forIn_cons, List.foldl_cons]; exact ih (f acc x)
  dsimp only [MemberReader.mk', Id.run, bind, pure]
  rw [← Array.forIn_toList, hForIn]
  rfl

/-- Zero-HashMap projection-rewrite guard: `projRewrite` only fires when
stripping leading lambdas leaves `.proj _ _ (.bvar 0)`. -/
private def mightProjRewrite {md : Ix.Kernel.Mode} : CExpr md → Bool
  | .lam _ b _ => mightProjRewrite b
  | .proj _ _ (.bvar 0) => true
  | _ => false

private theorem projRewrite_eq_none_of_might_false {md : Ix.Kernel.Mode}
    (st : State md) (cv : CVal md) (v : CExpr md) (h : mightProjRewrite v = false) :
    projRewrite st cv v = none := by
  unfold projRewrite
  have hBody : ∀ (e : CExpr md), mightProjRewrite e = false →
      match Ix.Kernel.Frontend.lamBody e with
      | .proj _ _ (.bvar 0) => False
      | _ => True := by
    intro e
    induction e with
    | lam _ b _ _ ih => intro hm; exact ih hm
    | proj _ _ inner _ =>
      intro hm
      cases inner with
      | bvar n =>
        cases n with
        | zero => simp [mightProjRewrite] at hm
        | succ _ => simp [Ix.Kernel.Frontend.lamBody]
      | _ => simp [Ix.Kernel.Frontend.lamBody]
    | _ => intro _; simp [Ix.Kernel.Frontend.lamBody]
  have hb := hBody v h
  cases hlb : Ix.Kernel.Frontend.lamBody v with
  | proj T i inner =>
    cases inner with
    | bvar n =>
      cases n with
      | zero => rw [hlb] at hb; exact hb.elim
      | succ _ => rfl
    | _ => rfl
  | _ => rfl

private def declOfNoProj (hint : Option Ix.Kernel.ReducibilityHint)
    (heights : CName .anon → Nat) (cv : CVal .anon) (val : CExpr .anon) :
    Ix.DefKind → CDecl .anon
  | .defn => Ix.Kernel.Declaration.defnDecl cv val (hint.getD (Ix.Kernel.Frontend.InModel.hintFor heights val))
  | .thm => Ix.Kernel.Declaration.thmDecl cv val
  | .opaq => Ix.Kernel.Declaration.opaqueDecl cv val

private theorem lowerDefinition_noProj (hint : Option Ix.Kernel.ReducibilityHint) (st : State .anon)
    (heights : CName .anon → Nat) (cv : CVal .anon) (val : CExpr .anon)
    (kind : Ix.DefKind) (safety : Ix.DefinitionSafety)
    (hNoProj : mightProjRewrite val = false)
    (hSafe : safetyDeclineOf kind safety = none) :
    lowerDefinition hint st heights cv val kind safety =
      .ok (declOfNoProj hint heights cv val kind, false) := by
  unfold lowerDefinition declOfNoProj
  rw [projRewrite_eq_none_of_might_false st cv val hNoProj, hSafe]
  cases kind <;> rfl

private def maxHeightP_local {md : Ix.Kernel.Mode} (heights : CName md → Nat) : CExpr md → Nat
  | .const n _ => heights n
  | .fvar _ ty => maxHeightP_local heights ty
  | .app f a => Nat.max (maxHeightP_local heights f) (maxHeightP_local heights a)
  | .lam t b _ | .forallE t b _ => Nat.max (maxHeightP_local heights t) (maxHeightP_local heights b)
  | .letE t v b _ => Nat.max (maxHeightP_local heights t)
      (Nat.max (maxHeightP_local heights v) (maxHeightP_local heights b))
  | .proj _ _ s => maxHeightP_local heights s
  | _ => 0

private def HeightMemoOk {md : Ix.Kernel.Mode} (heights : CName md → Nat)
    (m : Std.HashMap (CExpr md) Nat) : Prop :=
  ∀ e h, m[e]? = some h → h = maxHeightP_local heights e

private theorem maxHeightGo_spec_local {md : Ix.Kernel.Mode} (heights : CName md → Nat) :
    ∀ (e : CExpr md) (m : Std.HashMap (CExpr md) Nat), HeightMemoOk heights m →
      let r := Ix.Kernel.Frontend.InModel.maxHeightGo heights m e
      r.1 = maxHeightP_local heights e ∧ HeightMemoOk heights r.2 := by
  intro e
  induction e with
  | const n ls => intro m hm; exact ⟨rfl, hm⟩
  | bvar _ | sort _ | lit _ => intro m hm; exact ⟨rfl, hm⟩
  | fvar id ty iht =>
    intro m hm
    unfold Ix.Kernel.Frontend.InModel.maxHeightGo maxHeightP_local
    cases hget : m[Ix.Kernel.Expr.fvar id ty]? with
    | some h => dsimp only; exact ⟨hm (.fvar id ty) h hget, hm⟩
    | none =>
      dsimp only
      have ht := iht m hm
      rw [ht.1]
      refine ⟨rfl, fun e' h' he' => ?_⟩
      rw [Std.HashMap.getElem?_insert] at he'
      split at he'
      · next hbeq => cases he'; rw [← eq_of_beq hbeq]; rfl
      · exact ht.2 _ _ he'
  | app f a ihf iha =>
    intro m hm
    unfold Ix.Kernel.Frontend.InModel.maxHeightGo maxHeightP_local
    cases hget : m[Ix.Kernel.Expr.app f a]? with
    | some h => dsimp only; exact ⟨hm (.app f a) h hget, hm⟩
    | none =>
      dsimp only
      have hf := ihf m hm
      have ha := iha (Ix.Kernel.Frontend.InModel.maxHeightGo heights m f).2 hf.2
      rw [hf.1, ha.1]
      refine ⟨rfl, fun e' h' he' => ?_⟩
      rw [Std.HashMap.getElem?_insert] at he'
      split at he'
      · next hbeq => cases he'; rw [← eq_of_beq hbeq]; rfl
      · exact ha.2 _ _ he'
  | lam t b bi iht ihb =>
    intro m hm
    unfold Ix.Kernel.Frontend.InModel.maxHeightGo maxHeightP_local
    cases hget : m[Ix.Kernel.Expr.lam t b bi]? with
    | some h => dsimp only; exact ⟨hm (.lam t b bi) h hget, hm⟩
    | none =>
      dsimp only
      have ht := iht m hm
      have hb := ihb (Ix.Kernel.Frontend.InModel.maxHeightGo heights m t).2 ht.2
      rw [ht.1, hb.1]
      refine ⟨rfl, fun e' h' he' => ?_⟩
      rw [Std.HashMap.getElem?_insert] at he'
      split at he'
      · next hbeq => cases he'; rw [← eq_of_beq hbeq]; rfl
      · exact hb.2 _ _ he'
  | forallE t b bi iht ihb =>
    intro m hm
    unfold Ix.Kernel.Frontend.InModel.maxHeightGo maxHeightP_local
    cases hget : m[Ix.Kernel.Expr.forallE t b bi]? with
    | some h => dsimp only; exact ⟨hm (.forallE t b bi) h hget, hm⟩
    | none =>
      dsimp only
      have ht := iht m hm
      have hb := ihb (Ix.Kernel.Frontend.InModel.maxHeightGo heights m t).2 ht.2
      rw [ht.1, hb.1]
      refine ⟨rfl, fun e' h' he' => ?_⟩
      rw [Std.HashMap.getElem?_insert] at he'
      split at he'
      · next hbeq => cases he'; rw [← eq_of_beq hbeq]; rfl
      · exact hb.2 _ _ he'
  | letE t v b nd iht ihv ihb =>
    intro m hm
    unfold Ix.Kernel.Frontend.InModel.maxHeightGo maxHeightP_local
    cases hget : m[Ix.Kernel.Expr.letE t v b nd]? with
    | some h => dsimp only; exact ⟨hm (.letE t v b nd) h hget, hm⟩
    | none =>
      dsimp only
      have ht := iht m hm
      have hv := ihv (Ix.Kernel.Frontend.InModel.maxHeightGo heights m t).2 ht.2
      have hb := ihb (Ix.Kernel.Frontend.InModel.maxHeightGo heights
        (Ix.Kernel.Frontend.InModel.maxHeightGo heights m t).2 v).2 hv.2
      rw [ht.1, hv.1, hb.1]
      refine ⟨rfl, fun e' h' he' => ?_⟩
      rw [Std.HashMap.getElem?_insert] at he'
      split at he'
      · next hbeq => cases he'; rw [← eq_of_beq hbeq]; rfl
      · exact hb.2 _ _ he'
  | proj s i inner ihi =>
    intro m hm
    unfold Ix.Kernel.Frontend.InModel.maxHeightGo maxHeightP_local
    cases hget : m[Ix.Kernel.Expr.proj s i inner]? with
    | some h => dsimp only; exact ⟨hm (.proj s i inner) h hget, hm⟩
    | none =>
      dsimp only
      have hi := ihi m hm
      rw [hi.1]
      refine ⟨rfl, fun e' h' he' => ?_⟩
      rw [Std.HashMap.getElem?_insert] at he'
      split at he'
      · next hbeq => cases he'; rw [← eq_of_beq hbeq]; rfl
      · exact hi.2 _ _ he'

private theorem maxHeight_eq_local {md : Ix.Kernel.Mode} (heights : CName md → Nat) (e : CExpr md) :
    Ix.Kernel.Frontend.InModel.maxHeight heights e = maxHeightP_local heights e :=
  (maxHeightGo_spec_local heights e {} (fun _ _ h => by simp at h)).1

private def ExprHasConst {md : Ix.Kernel.Mode} : CExpr md → CName md → Prop
  | .const n _, k => k = n
  | .fvar _ ty, k => ExprHasConst ty k
  | .app f a, k => ExprHasConst f k ∨ ExprHasConst a k
  | .lam t b _, k | .forallE t b _, k => ExprHasConst t k ∨ ExprHasConst b k
  | .letE t v b _, k => ExprHasConst t k ∨ ExprHasConst v k ∨ ExprHasConst b k
  | .proj _ _ s, k => ExprHasConst s k
  | _, _ => False

private theorem heights_le_maxHeightP {md : Ix.Kernel.Mode} (heights : CName md → Nat) :
    ∀ (e : CExpr md) (n : CName md), ExprHasConst e n → heights n ≤ maxHeightP_local heights e
  | .const m _, n, h => by simp [ExprHasConst] at h; subst h; simp [maxHeightP_local]
  | .fvar _ ty, n, h => heights_le_maxHeightP heights ty n h
  | .app f a, n, h => by
    rcases h with hf | ha
    · exact Nat.le_trans (heights_le_maxHeightP heights f n hf) (Nat.le_max_left ..)
    · exact Nat.le_trans (heights_le_maxHeightP heights a n ha) (Nat.le_max_right ..)
  | .lam t b _, n, h | .forallE t b _, n, h => by
    rcases h with ht | hb
    · exact Nat.le_trans (heights_le_maxHeightP heights t n ht) (Nat.le_max_left ..)
    · exact Nat.le_trans (heights_le_maxHeightP heights b n hb) (Nat.le_max_right ..)
  | .letE t v b _, n, h => by
    rcases h with ht | hv | hb
    · exact Nat.le_trans (heights_le_maxHeightP heights t n ht) (Nat.le_max_left ..)
    · exact Nat.le_trans (heights_le_maxHeightP heights v n hv)
        (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
    · exact Nat.le_trans (heights_le_maxHeightP heights b n hb)
        (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  | .proj _ _ s, n, h => heights_le_maxHeightP heights s n h
  | .bvar _, _, h | .sort _, _, h | .lit _, _, h => nomatch h

private theorem maxHeightP_le_of_bound {md : Ix.Kernel.Mode} (heights : CName md → Nat) (M : Nat) :
    ∀ (e : CExpr md), (∀ n, ExprHasConst e n → heights n ≤ M) → maxHeightP_local heights e ≤ M
  | .const n _, h => h n rfl
  | .fvar _ ty, h => maxHeightP_le_of_bound heights M ty h
  | .app f a, h => Nat.max_le.mpr
    ⟨maxHeightP_le_of_bound heights M f (fun n hn => h n (Or.inl hn)),
     maxHeightP_le_of_bound heights M a (fun n hn => h n (Or.inr hn))⟩
  | .lam t b _, h | .forallE t b _, h => Nat.max_le.mpr
    ⟨maxHeightP_le_of_bound heights M t (fun n hn => h n (Or.inl hn)),
     maxHeightP_le_of_bound heights M b (fun n hn => h n (Or.inr hn))⟩
  | .letE t v b _, h => Nat.max_le.mpr
    ⟨maxHeightP_le_of_bound heights M t (fun n hn => h n (Or.inl hn)),
     Nat.max_le.mpr
      ⟨maxHeightP_le_of_bound heights M v (fun n hn => h n (Or.inr (Or.inl hn))),
       maxHeightP_le_of_bound heights M b (fun n hn => h n (Or.inr (Or.inr hn)))⟩⟩
  | .proj _ _ s, h => maxHeightP_le_of_bound heights M s h
  | .bvar _, _ | .sort _, _ | .lit _, _ => Nat.zero_le M

private theorem foldl_max_ge_init {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat), init ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init
  | [], _ => Nat.le_refl _
  | _ :: rest, _ => Nat.le_trans (Nat.le_max_left ..) (foldl_max_ge_init f rest _)

private theorem foldl_max_ge_mem {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat) (a : α), a ∈ xs →
      f a ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init
  | [], _, _, h => nomatch h
  | x :: rest, init, a, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hr
    · exact Nat.le_trans (Nat.le_max_right ..) (foldl_max_ge_init f rest _)
    · exact foldl_max_ge_mem f rest _ a hr

private theorem foldl_max_le {α : Type} (f : α → Nat) (M : Nat) :
    ∀ (xs : List α) (init : Nat), init ≤ M → (∀ a ∈ xs, f a ≤ M) →
      xs.foldl (fun acc x => Nat.max acc (f x)) init ≤ M
  | [], _, hinit, _ => hinit
  | x :: rest, init, hinit, hall => by
    simp only [List.foldl_cons]
    exact foldl_max_le f M rest _ (Nat.max_le.mpr ⟨hinit, hall x (List.mem_cons_self ..)⟩)
      (fun a ha => hall a (List.mem_cons_of_mem _ ha))

private theorem maxHeight_eq_foldl_of_iff {md : Ix.Kernel.Mode} (heights : CName md → Nat)
    (e : CExpr md) (refs : Array (CName md))
    (hIff : ∀ n, n ∈ refs.toList ↔ ExprHasConst e n) :
    Ix.Kernel.Frontend.InModel.maxHeight heights e =
      refs.foldl (fun acc n => Nat.max acc (heights n)) 0 := by
  rw [maxHeight_eq_local, ← Array.foldl_toList]
  apply Nat.le_antisymm
  · exact maxHeightP_le_of_bound heights _ e fun n hn =>
      foldl_max_ge_mem heights refs.toList 0 n ((hIff n).mpr hn)
  · exact foldl_max_le heights _ refs.toList 0 (Nat.zero_le _) fun n hn =>
      heights_le_maxHeightP heights e n ((hIff n).mp hn)

@[inline] private def refEntryKey? : RefEntryOpt → Option (CName .anon)
  | .idConst k _ | .roleConst k _ _ _ => some k
  | .blob _ _ => none

@[inline] private def refEntryHeight (heights : CName .anon → Nat) : RefEntryOpt → Nat
  | .idConst k _ | .roleConst k _ _ _ => heights k
  | .blob _ _ => 0

private theorem refEntryKey?_of_sound {cx : Ctx .anon} {a : Address} {re : RefEntryOpt}
    (hs : re.Sound cx a) {k : CName .anon} (hk : cx.keyAt a = .ok k) :
    refEntryKey? re = some k := by
  cases re with
  | idConst k' _ =>
    have heq : k' = k := Except.ok.inj (hs.1.symm.trans hk)
    subst heq; rfl
  | roleConst k' _ _ _ =>
    have heq : k' = k := Except.ok.inj (hs.1.symm.trans hk)
    subst heq; rfl
  | blob _ _ => exact absurd hk (hs.2.2 k)

private theorem refEntryHeight_of_sound {cx : Ctx .anon} {a : Address} {re : RefEntryOpt}
    (hs : re.Sound cx a) (heights : CName .anon → Nat) {k : CName .anon} (hk : cx.keyAt a = .ok k) :
    refEntryHeight heights re = heights k := by
  cases re with
  | idConst k' _ =>
    have heq : k' = k := Except.ok.inj (hs.1.symm.trans hk)
    subst heq; rfl
  | roleConst k' _ _ _ =>
    have heq : k' = k := Except.ok.inj (hs.1.symm.trans hk)
    subst heq; rfl
  | blob _ _ => exact absurd hk (hs.2.2 k)

/-- Zero-`HashSet` collector of distinct constant names referenced by an `Ixon.Expr`
DAG (`sharing` + `refs` + `self0`), using tiny linear `Array Bool` visited tables
so parallel 32T workers precompute the exact `CName` array needed for `hintFor`. -/
private def collectIxonConstsGo (refs : @& Array RefEntryOpt)
    (self0 : @& Option (CName .anon))
    (sharing : @& Array Ixon.Expr) (limit : Nat)
    (visShare : Array Bool) (visRef : Array Bool) (usedSelf : Bool) (acc : Array (CName .anon)) :
    (@& Ixon.Expr) → Array Bool × Array Bool × Bool × Array (CName .anon)
  | .var _ | .sort _ | .str _ | .nat _ => (visShare, visRef, usedSelf, acc)
  | .ref i _ =>
    let idx := i.toNat
    if h1 : idx < refs.size then
      if h2 : idx < visRef.size then
        if visRef[idx] then (visShare, visRef, usedSelf, acc)
        else
          let visRef := visRef.set idx true
          match refs[idx] with
          | .idConst k _ | .roleConst k _ _ _ => (visShare, visRef, usedSelf, acc.push k)
          | .blob _ _ => (visShare, visRef, usedSelf, acc)
      else (visShare, visRef, usedSelf, acc)
    else (visShare, visRef, usedSelf, acc)
  | .recur i _ =>
    if i == 0 && !usedSelf then
      match self0 with
      | some k => (visShare, visRef, true, acc.push k)
      | none => (visShare, visRef, usedSelf, acc)
    else (visShare, visRef, usedSelf, acc)
  | .prj _ _ v => collectIxonConstsGo refs self0 sharing limit visShare visRef usedSelf acc v
  | .app f a =>
    let (vs, vr, us, ac) := collectIxonConstsGo refs self0 sharing limit visShare visRef usedSelf acc f
    collectIxonConstsGo refs self0 sharing limit vs vr us ac a
  | .lam t b | .all t b =>
    let (vs, vr, us, ac) := collectIxonConstsGo refs self0 sharing limit visShare visRef usedSelf acc t
    collectIxonConstsGo refs self0 sharing limit vs vr us ac b
  | .letE _ _ t v b =>
    let (vs, vr, us, ac) := collectIxonConstsGo refs self0 sharing limit visShare visRef usedSelf acc t
    let (vs, vr, us, ac) := collectIxonConstsGo refs self0 sharing limit vs vr us ac v
    collectIxonConstsGo refs self0 sharing limit vs vr us ac b
  | .share i =>
    let idx := i.toNat
    if hlim : idx < limit then
      if hsh : idx < sharing.size then
        if hvs : idx < visShare.size then
          if visShare[idx] then (visShare, visRef, usedSelf, acc)
          else
            let (vs, vr, us, ac) := collectIxonConstsGo refs self0 sharing idx visShare visRef usedSelf acc sharing[idx]
            let vs := if hvs' : idx < vs.size then vs.set idx true else vs
            (vs, vr, us, ac)
        else (visShare, visRef, usedSelf, acc)
      else (visShare, visRef, usedSelf, acc)
    else (visShare, visRef, usedSelf, acc)
termination_by x => (limit, sizeOf x)

private structure IxonCollectInv (refs : Array RefEntryOpt)
    (self0 : Option (CName .anon)) (tblSpec : Array (ReadM (CExpr .anon)))
    (P : CName .anon → Prop)
    (st : Array Bool × Array Bool × Bool × Array (CName .anon)) : Prop where
  szShare : st.1.size = tblSpec.size
  szRef : st.2.1.size = refs.size
  hShare : ∀ (j : Nat) (hj : j < tblSpec.size), st.1[j]'(szShare ▸ hj) = true →
    ∀ e, tblSpec[j] = .ok e → ∀ n, ExprHasConst e n → n ∈ st.2.2.2.toList
  hRef : ∀ (j : Nat) (hj : j < refs.size), st.2.1[j]'(szRef ▸ hj) = true →
    ∀ k, refEntryKey? refs[j] = some k → k ∈ st.2.2.2.toList
  hSelf : st.2.2.1 = true → ∀ k, self0 = some k → k ∈ st.2.2.2.toList
  hSound : ∀ n ∈ st.2.2.2.toList, P n

private theorem collectIxonConstsGo_spec (ecx : ECx .anon)
    (refs : Array RefEntryOpt) (self0 : Option (CName .anon))
    (tblSpec : Array (ReadM (CExpr .anon)))
    (hRefLen : refs.size = ecx.src.refs.size)
    (hRefKey : ∀ (i : Nat) (h1 : i < refs.size) (h2 : i < ecx.src.refs.size) (k : CName .anon),
      ecx.cx.keyAt ecx.src.refs[i] = .ok k → refEntryKey? refs[i] = some k)
    (hSelf0 : ∀ j k, ecx.self j = some (.ok k) → j = 0 ∧ self0 = some k)
    (hTblSpecSz : tblSpec.size = ecx.src.sharing.size)
    (hTblOk : ∀ (j : Nat) (hj : j < ecx.src.sharing.size) (e : CExpr .anon),
      tblSpec[j]'(hTblSpecSz ▸ hj) = .ok e →
      convExpr ecx (tblSpec.take j) ecx.src.sharing[j] = .ok e)
    (P : CName .anon → Prop)
    (limit : Nat) (hLim : limit ≤ ecx.src.sharing.size) (x : Ixon.Expr) (e : CExpr .anon)
    (he : convExpr ecx (tblSpec.take limit) x = .ok e)
    (hP : ∀ n, ExprHasConst e n → P n)
    (st : Array Bool × Array Bool × Bool × Array (CName .anon))
    (hInv : IxonCollectInv refs self0 tblSpec P st) :
    let res := collectIxonConstsGo refs self0 ecx.src.sharing limit st.1 st.2.1 st.2.2.1 st.2.2.2 x
    IxonCollectInv refs self0 tblSpec P res ∧
    (∀ n, n ∈ st.2.2.2.toList → n ∈ res.2.2.2.toList) ∧
    (∀ n, ExprHasConst e n → n ∈ res.2.2.2.toList) := by
  cases x with
  | var i =>
    unfold convExpr at he; injection he with hEq; subst hEq
    unfold collectIxonConstsGo
    exact ⟨hInv, fun _ h => h, fun _ h => by simp [Ix.Kernel.Expr.mkBvar_eq, ExprHasConst] at h⟩
  | sort i =>
    unfold convExpr at he
    cases hl : ecx.level i with
    | error _ => rw [hl] at he; cases he
    | ok l =>
      rw [hl] at he; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at he
      subst he; unfold collectIxonConstsGo; exact ⟨hInv, fun _ h => h, fun _ h => nomatch h⟩
  | str i =>
    unfold convExpr at he
    cases hb : ecx.blobAt i with
    | error _ => rw [hb] at he; cases he
    | ok bytes =>
      rw [hb] at he; simp only [bind, Except.bind] at he
      cases hs : String.fromUTF8? bytes with
      | none => rw [hs] at he; cases he
      | some s =>
        rw [hs] at he; simp only [pure, Except.pure, Except.ok.injEq] at he
        subst he; unfold collectIxonConstsGo; exact ⟨hInv, fun _ h => h, fun _ h => nomatch h⟩
  | nat i =>
    unfold convExpr at he
    cases hn : ecx.natAt i with
    | error _ => rw [hn] at he; cases he
    | ok n =>
      rw [hn] at he; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at he
      subst he; unfold collectIxonConstsGo; exact ⟨hInv, fun _ h => h, fun _ h => nomatch h⟩
  | ref i us =>
    unfold convExpr at he
    cases hk : ecx.keyAt i with
    | error _ => rw [hk] at he; cases he
    | ok k =>
      rw [hk] at he; simp only [bind, Except.bind] at he
      cases hls : ecx.levels us with
      | error _ => rw [hls] at he; cases he
      | ok ls =>
        rw [hls] at he; simp only [pure, Except.pure, Except.ok.injEq] at he
        subst he
        unfold ECx.keyAt at hk
        by_cases hr : i.toNat < ecx.src.refs.size
        · rw [Array.getElem?_eq_getElem hr] at hk
          have h1 : i.toNat < refs.size := hRefLen ▸ hr
          have h2 : i.toNat < st.2.1.size := hInv.szRef ▸ h1
          have hRK := hRefKey i.toNat h1 hr k hk
          unfold collectIxonConstsGo
          simp only [h1, h2, ↓reduceDIte]
          cases hvis : st.2.1[i.toNat]'h2 with
          | true =>
            simp only [↓reduceIte]
            refine ⟨hInv, fun _ h => h, fun n hn => ?_⟩
            simp only [ExprHasConst] at hn; subst hn
            exact hInv.hRef i.toNat h1 hvis n hRK
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hPushInv : ∀ (k' : CName .anon), refEntryKey? refs[i.toNat] = some k' →
                IxonCollectInv refs self0 tblSpec P (st.1, st.2.1.set i.toNat true, st.2.2.1, st.2.2.2.push k') ∧
                (∀ n, n ∈ st.2.2.2.toList → n ∈ (st.2.2.2.push k').toList) ∧
                (∀ n, ExprHasConst (.const k ls) n → n ∈ (st.2.2.2.push k').toList) := by
              intro k' hk'
              have hEqK : k' = k := Option.some.inj (hk'.symm.trans hRK)
              subst hEqK
              refine ⟨{
                szShare := hInv.szShare
                szRef := by simp [hInv.szRef]
                hShare := fun j hj hv e' he' n hn => by
                  simp [Array.toList_push, hInv.hShare j hj hv e' he' n hn]
                hRef := fun j hj hv k2 hk2 => by
                  dsimp only at hv
                  by_cases hji : j = i.toNat
                  · subst hji; rw [hRK] at hk2; cases hk2; simp [Array.toList_push]
                  · have hne : i.toNat ≠ j := fun h => hji h.symm
                    rw [Array.getElem_set_ne (h := hne) (pj := hInv.szRef ▸ hj)] at hv
                    simp [Array.toList_push, hInv.hRef j hj hv k2 hk2]
                hSelf := fun hs k2 hk2 => by simp [Array.toList_push, hInv.hSelf hs k2 hk2]
                hSound := fun n hn => by
                  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hn
                  rcases hn with hOld | rfl
                  · exact hInv.hSound n hOld
                  · exact hP n rfl
              }, fun n hn => by simp [Array.toList_push, hn], fun n hn => by
                simp only [ExprHasConst] at hn; subst hn; simp [Array.toList_push]⟩
            cases hre : refs[i.toNat] with
            | idConst k' _ => exact hPushInv k' (by rw [hre]; rfl)
            | roleConst k' _ _ _ => exact hPushInv k' (by rw [hre]; rfl)
            | blob _ _ => rw [hre] at hRK; cases hRK
        · rw [Array.getElem?_eq_none (by omega)] at hk; cases hk
  | recur i us =>
    unfold convExpr at he
    cases hsf : ecx.self i.toNat with
    | none => rw [hsf] at he; cases he
    | some rk =>
      rw [hsf] at he
      cases rk with
      | error _ => simp [bind, Except.bind] at he
      | ok k =>
        simp only [bind, Except.bind] at he
        cases hls : ecx.levels us with
        | error _ => rw [hls] at he; cases he
        | ok ls =>
          rw [hls] at he; simp only [pure, Except.pure, Except.ok.injEq] at he
          subst he
          have ⟨hi0, hs0⟩ := hSelf0 i.toNat k hsf
          have hi0U : (i == 0) = true := by
            have : i = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hi0)
            rw [this]; rfl
          rcases st with ⟨vs0, vr0, us0, ac0⟩
          unfold collectIxonConstsGo
          simp only [hi0U, Bool.true_and]
          cases us0 with
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hInv, fun _ h => h, fun n hn => ?_⟩
            simp only [ExprHasConst] at hn; subst hn
            exact hInv.hSelf rfl n hs0
          | false =>
            simp only [Bool.not_false, ↓reduceIte, hs0]
            refine ⟨{
              szShare := hInv.szShare
              szRef := hInv.szRef
              hShare := fun j hj hv e' he' n hn => by
                simp [Array.toList_push, hInv.hShare j hj hv e' he' n hn]
              hRef := fun j hj hv k2 hk2 => by
                simp [Array.toList_push, hInv.hRef j hj hv k2 hk2]
              hSelf := fun _ k2 hk2 => by
                cases hk2; simp [Array.toList_push]
              hSound := fun n hn => by
                simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hn
                rcases hn with hOld | rfl
                · exact hInv.hSound n hOld
                · exact hP n rfl
            }, fun n hn => by simp [Array.toList_push, hn], fun n hn => by
              simp only [ExprHasConst] at hn; subst hn; simp [Array.toList_push]⟩
  | prj i field v =>
    unfold convExpr at he
    cases hk : ecx.keyAt i with
    | error _ => rw [hk] at he; cases he
    | ok k =>
      rw [hk] at he; simp only [bind, Except.bind] at he
      cases hv : convExpr ecx (tblSpec.take limit) v with
      | error _ => rw [hv] at he; cases he
      | ok v' =>
        rw [hv] at he; simp only [pure, Except.pure, Except.ok.injEq] at he; subst he
        unfold collectIxonConstsGo
        exact collectIxonConstsGo_spec ecx refs self0 tblSpec hRefLen hRefKey hSelf0
          hTblSpecSz hTblOk P limit hLim v v' hv (fun n hn => hP n hn) st hInv
  | app f a =>
    unfold convExpr at he
    cases hf : convExpr ecx (tblSpec.take limit) f with
    | error _ => rw [hf] at he; cases he
    | ok f' =>
      rw [hf] at he; simp only [bind, Except.bind] at he
      cases ha : convExpr ecx (tblSpec.take limit) a with
      | error _ => rw [ha] at he; cases he
      | ok a' =>
        rw [ha] at he; simp only [pure, Except.pure, Except.ok.injEq] at he; subst he
        unfold collectIxonConstsGo
        have rf := collectIxonConstsGo_spec ecx refs self0 tblSpec hRefLen hRefKey hSelf0
          hTblSpecSz hTblOk P limit hLim f f' hf (fun n hn => hP n (Or.inl hn)) st hInv
        have ra := collectIxonConstsGo_spec ecx refs self0 tblSpec hRefLen hRefKey hSelf0
          hTblSpecSz hTblOk P limit hLim a a' ha (fun n hn => hP n (Or.inr hn)) _ rf.1
        refine ⟨ra.1, fun n hn => ra.2.1 n (rf.2.1 n hn), fun n hn => ?_⟩
        rcases hn with hfn | han
        · exact ra.2.1 n (rf.2.2 n hfn)
        · exact ra.2.2 n han
  | lam t b =>
    unfold convExpr at he
    cases ht : convExpr ecx (tblSpec.take limit) t with
    | error _ => rw [ht] at he; cases he
    | ok t' =>
      rw [ht] at he; simp only [bind, Except.bind] at he
      cases hb : convExpr ecx (tblSpec.take limit) b with
      | error _ => rw [hb] at he; cases he
      | ok b' =>
        rw [hb] at he; simp only [pure, Except.pure, Except.ok.injEq] at he; subst he
        unfold collectIxonConstsGo
        have rt := collectIxonConstsGo_spec ecx refs self0 tblSpec hRefLen hRefKey hSelf0
          hTblSpecSz hTblOk P limit hLim t t' ht (fun n hn => hP n (Or.inl hn)) st hInv
        have rb := collectIxonConstsGo_spec ecx refs self0 tblSpec hRefLen hRefKey hSelf0
          hTblSpecSz hTblOk P limit hLim b b' hb (fun n hn => hP n (Or.inr hn)) _ rt.1
        refine ⟨rb.1, fun n hn => rb.2.1 n (rt.2.1 n hn), fun n hn => ?_⟩
        rcases hn with htn | hbn
        · exact rb.2.1 n (rt.2.2 n htn)
        · exact rb.2.2 n hbn
  | all t b =>
    unfold convExpr at he
    cases ht : convExpr ecx (tblSpec.take limit) t with
    | error _ => rw [ht] at he; cases he
    | ok t' =>
      rw [ht] at he; simp only [bind, Except.bind] at he
      cases hb : convExpr ecx (tblSpec.take limit) b with
      | error _ => rw [hb] at he; cases he
      | ok b' =>
        rw [hb] at he; simp only [pure, Except.pure, Except.ok.injEq] at he; subst he
        unfold collectIxonConstsGo
        have rt := collectIxonConstsGo_spec ecx refs self0 tblSpec hRefLen hRefKey hSelf0
          hTblSpecSz hTblOk P limit hLim t t' ht (fun n hn => hP n (Or.inl hn)) st hInv
        have rb := collectIxonConstsGo_spec ecx refs self0 tblSpec hRefLen hRefKey hSelf0
          hTblSpecSz hTblOk P limit hLim b b' hb (fun n hn => hP n (Or.inr hn)) _ rt.1
        refine ⟨rb.1, fun n hn => rb.2.1 n (rt.2.1 n hn), fun n hn => ?_⟩
        rcases hn with htn | hbn
        · exact rb.2.1 n (rt.2.2 n htn)
        · exact rb.2.2 n hbn
  | letE nonDep _ t v b =>
    unfold convExpr at he
    cases ht : convExpr ecx (tblSpec.take limit) t with
    | error _ => rw [ht] at he; cases he
    | ok t' =>
      rw [ht] at he; simp only [bind, Except.bind] at he
      cases hv : convExpr ecx (tblSpec.take limit) v with
      | error _ => rw [hv] at he; cases he
      | ok v' =>
        rw [hv] at he
        cases hb : convExpr ecx (tblSpec.take limit) b with
        | error _ => rw [hb] at he; cases he
        | ok b' =>
          rw [hb] at he; simp only [pure, Except.pure, Except.ok.injEq] at he; subst he
          unfold collectIxonConstsGo
          have rt := collectIxonConstsGo_spec ecx refs self0 tblSpec hRefLen hRefKey hSelf0
            hTblSpecSz hTblOk P limit hLim t t' ht (fun n hn => hP n (Or.inl hn)) st hInv
          have rv := collectIxonConstsGo_spec ecx refs self0 tblSpec hRefLen hRefKey hSelf0
            hTblSpecSz hTblOk P limit hLim v v' hv (fun n hn => hP n (Or.inr (Or.inl hn))) _ rt.1
          have rb := collectIxonConstsGo_spec ecx refs self0 tblSpec hRefLen hRefKey hSelf0
            hTblSpecSz hTblOk P limit hLim b b' hb (fun n hn => hP n (Or.inr (Or.inr hn))) _ rv.1
          refine ⟨rb.1, fun n hn => rb.2.1 n (rv.2.1 n (rt.2.1 n hn)), fun n hn => ?_⟩
          rcases hn with htn | hvn | hbn
          · exact rb.2.1 n (rv.2.1 n (rt.2.2 n htn))
          · exact rb.2.1 n (rv.2.2 n hvn)
          · exact rb.2.2 n hbn
  | share i =>
    unfold convExpr at he
    have hSzTake : (tblSpec.take limit).size = limit := by simp [hTblSpecSz, Nat.min_eq_left hLim]
    by_cases hlim : i.toNat < limit
    · have hget : (tblSpec.take limit)[i.toNat]? = some (tblSpec[i.toNat]'(by omega)) := by
        rw [Array.getElem?_eq_getElem (by omega)]
        simp [Array.getElem_extract]
      rw [hget] at he
      dsimp only at he
      have hsh : i.toNat < ecx.src.sharing.size := by omega
      have hvs : i.toNat < st.1.size := hInv.szShare ▸ (by omega)
      unfold collectIxonConstsGo
      simp only [hlim, hsh, hvs, ↓reduceDIte]
      cases hvis : st.1[i.toNat]'hvs with
      | true =>
        simp only [↓reduceIte]
        exact ⟨hInv, fun _ h => h, fun n hn => hInv.hShare i.toNat (by omega) hvis e he n hn⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hConvJ : convExpr ecx (tblSpec.take i.toNat) ecx.src.sharing[i.toNat] = .ok e :=
          hTblOk i.toNat hsh e he
        have rj := collectIxonConstsGo_spec ecx refs self0 tblSpec hRefLen hRefKey hSelf0
          hTblSpecSz hTblOk P i.toNat (Nat.le_of_lt hsh) ecx.src.sharing[i.toNat] e hConvJ hP st hInv
        have hvs' : i.toNat < (collectIxonConstsGo refs self0 ecx.src.sharing i.toNat st.1 st.2.1 st.2.2.1 st.2.2.2 ecx.src.sharing[i.toNat]).1.size :=
          rj.1.szShare ▸ (by omega)
        simp only [hvs', ↓reduceDIte]
        refine ⟨{
          szShare := by simp [rj.1.szShare]
          szRef := rj.1.szRef
          hShare := fun j hj hv e' he' n hn => by
            dsimp only at hv
            by_cases hji : j = i.toNat
            · subst hji
              rw [he] at he'; cases he'
              exact rj.2.2 n hn
            · have hne : i.toNat ≠ j := fun h => hji h.symm
              rw [Array.getElem_set_ne (h := hne) (pj := rj.1.szShare ▸ hj)] at hv
              exact rj.1.hShare j hj hv e' he' n hn
          hRef := rj.1.hRef
          hSelf := rj.1.hSelf
          hSound := rj.1.hSound
        }, rj.2.1, rj.2.2⟩
    · have hnone : (tblSpec.take limit)[i.toNat]? = none := Array.getElem?_eq_none (by omega)
      rw [hnone] at he; cases he
termination_by (limit, sizeOf x)

private theorem sharing_foldl_prefix (ecx : ECx .anon) :
    ∀ (xs : List Ixon.Expr) (acc : Array (ReadM (CExpr .anon))),
      let res := xs.foldl (fun t x => t.push (convExpr ecx t x)) acc
      res.size = acc.size + xs.length ∧
      (∀ (j : Nat), j < acc.size → res[j]? = acc[j]?) ∧
      (∀ (j : Nat) (hj : j < xs.length),
        res[acc.size + j]? = some (convExpr ecx (res.take (acc.size + j)) xs[j]))
  | [], acc => ⟨by simp, fun _ _ => rfl, fun _ hj => nomatch hj⟩
  | x :: rest, acc => by
    simp only [List.foldl_cons, List.length_cons]
    have ih := sharing_foldl_prefix ecx rest (acc.push (convExpr ecx acc x))
    dsimp only at ih ⊢
    have hSzAcc : (acc.push (convExpr ecx acc x)).size = acc.size + 1 := by simp
    refine ⟨by omega, fun j hj => ?_, fun j hj => ?_⟩
    · rw [ih.2.1 j (by omega), Array.getElem?_push_lt hj, Array.getElem?_eq_getElem hj]
    · cases j with
      | zero =>
        rw [Nat.add_zero, ih.2.1 acc.size (by omega), Array.getElem?_push_size]
        have hTake : (rest.foldl (fun t x => t.push (convExpr ecx t x)) (acc.push (convExpr ecx acc x))).take acc.size = acc := by
          apply Array.ext
          · simp [ih.1, Nat.min_eq_left (by omega : acc.size ≤ acc.size + 1 + rest.length)]
          · intro k hk1 hk2
            simp only [Array.getElem_extract, Nat.zero_add]
            have hg := ih.2.1 k (by omega)
            rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_push_lt hk2] at hg
            exact Option.some.inj hg
        rw [hTake]; rfl
      | succ j' =>
        have h1 := ih.2.2 j' (by omega)
        have hIdx : acc.size + (j' + 1) = (acc.push (convExpr ecx acc x)).size + j' := by omega
        simpa [hIdx] using h1

/-- Zero-`HashMap` `maxHeight` directly over an `Ixon.Expr` DAG (`refH` + `selfH` +
bottom-up `shareH : Array Nat`), eliminating 20k `Std.HashMap (CExpr .anon) Nat`
allocations and CExpr DAG walks on 1T `readStream`. -/
private def maxHeightIxon (refH : @& Array Nat) (selfH : Nat) (shareH : @& Array Nat) :
    (@& Ixon.Expr) → Nat
  | .ref i _ => refH.getD i.toNat 0
  | .recur i _ => if i == 0 then selfH else 0
  | .prj _ _ v => maxHeightIxon refH selfH shareH v
  | .app f a => Nat.max (maxHeightIxon refH selfH shareH f) (maxHeightIxon refH selfH shareH a)
  | .lam t b | .all t b => Nat.max (maxHeightIxon refH selfH shareH t) (maxHeightIxon refH selfH shareH b)
  | .letE _ _ t v b =>
      Nat.max (maxHeightIxon refH selfH shareH t)
        (Nat.max (maxHeightIxon refH selfH shareH v) (maxHeightIxon refH selfH shareH b))
  | .share i => shareH.getD i.toNat 0
  | _ => 0

private def mkShareHeightsGo (refH : @& Array Nat) (selfH : Nat)
    (sharing : @& Array Ixon.Expr) (i : Nat) (acc : Array Nat) : Array Nat :=
  if h : i < sharing.size then
    mkShareHeightsGo refH selfH sharing (i + 1) (acc.push (maxHeightIxon refH selfH acc sharing[i]))
  else acc
termination_by sharing.size - i

private theorem maxHeightIxon_of_convExpr (ecx : ECx .anon) (heights : CName .anon → Nat)
    (refH : Array Nat) (selfH : Nat) (shareH : Array Nat) (tblSpec : Array (ReadM (CExpr .anon)))
    (hRef : ∀ (i : Nat) (hi : i < ecx.src.refs.size) (k : CName .anon),
      ecx.cx.keyAt ecx.src.refs[i] = .ok k → refH.getD i 0 = heights k)
    (hSelf : ∀ j k, ecx.self j = some (.ok k) → j = 0 ∧ selfH = heights k)
    (hShare : ∀ (i : Nat) (e : CExpr .anon), tblSpec[i]? = some (.ok e) →
      shareH.getD i 0 = maxHeightP_local heights e)
    (x : Ixon.Expr) (e : CExpr .anon) (he : convExpr ecx tblSpec x = .ok e) :
    maxHeightIxon refH selfH shareH x = maxHeightP_local heights e := by
  induction x generalizing e with
  | var i =>
    unfold convExpr at he; injection he with hEq; subst hEq
    simp [maxHeightIxon, Ix.Kernel.Expr.mkBvar_eq, maxHeightP_local]
  | sort i =>
    unfold convExpr at he
    cases hl : ecx.level i with
    | error _ => rw [hl] at he; cases he
    | ok _ => rw [hl] at he; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at he; subst he; rfl
  | str i =>
    unfold convExpr at he
    cases hb : ecx.blobAt i with
    | error _ => rw [hb] at he; cases he
    | ok bytes =>
      rw [hb] at he; simp only [bind, Except.bind] at he
      cases hs : String.fromUTF8? bytes with
      | none => rw [hs] at he; cases he
      | some _ => rw [hs] at he; simp only [pure, Except.pure, Except.ok.injEq] at he; subst he; rfl
  | nat i =>
    unfold convExpr at he
    cases hn : ecx.natAt i with
    | error _ => rw [hn] at he; cases he
    | ok _ => rw [hn] at he; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at he; subst he; rfl
  | ref i us =>
    unfold convExpr at he
    cases hk : ecx.keyAt i with
    | error _ => rw [hk] at he; cases he
    | ok k =>
      rw [hk] at he; simp only [bind, Except.bind] at he
      cases hls : ecx.levels us with
      | error _ => rw [hls] at he; cases he
      | ok _ =>
        rw [hls] at he; simp only [pure, Except.pure, Except.ok.injEq] at he; subst he
        unfold ECx.keyAt at hk
        by_cases hr : i.toNat < ecx.src.refs.size
        · rw [Array.getElem?_eq_getElem hr] at hk
          exact hRef i.toNat hr k hk
        · rw [Array.getElem?_eq_none (by omega)] at hk; cases hk
  | recur i us =>
    unfold convExpr at he
    cases hsf : ecx.self i.toNat with
    | none => rw [hsf] at he; cases he
    | some rk =>
      rw [hsf] at he
      cases rk with
      | error _ => simp [bind, Except.bind] at he
      | ok k =>
        simp only [bind, Except.bind] at he
        cases hls : ecx.levels us with
        | error _ => rw [hls] at he; cases he
        | ok _ =>
          rw [hls] at he; simp only [pure, Except.pure, Except.ok.injEq] at he; subst he
          have ⟨hi0, hsH⟩ := hSelf i.toNat k hsf
          have hi0U : (i == 0) = true := by
            have : i = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hi0)
            rw [this]; rfl
          simp [maxHeightIxon, maxHeightP_local, hi0U, hsH]
  | prj i field v ihv =>
    unfold convExpr at he
    cases hk : ecx.keyAt i with
    | error _ => rw [hk] at he; cases he
    | ok _ =>
      rw [hk] at he; simp only [bind, Except.bind] at he
      cases hv : convExpr ecx tblSpec v with
      | error _ => rw [hv] at he; cases he
      | ok v' =>
        rw [hv] at he; simp only [pure, Except.pure, Except.ok.injEq] at he; subst he
        exact ihv v' hv
  | app f a ihf iha =>
    unfold convExpr at he
    cases hf : convExpr ecx tblSpec f with
    | error _ => rw [hf] at he; cases he
    | ok f' =>
      rw [hf] at he; simp only [bind, Except.bind] at he
      cases ha : convExpr ecx tblSpec a with
      | error _ => rw [ha] at he; cases he
      | ok a' =>
        rw [ha] at he; simp only [pure, Except.pure, Except.ok.injEq] at he; subst he
        simp [maxHeightIxon, maxHeightP_local, ihf f' hf, iha a' ha]
  | lam t b iht ihb =>
    unfold convExpr at he
    cases ht : convExpr ecx tblSpec t with
    | error _ => rw [ht] at he; cases he
    | ok t' =>
      rw [ht] at he; simp only [bind, Except.bind] at he
      cases hb : convExpr ecx tblSpec b with
      | error _ => rw [hb] at he; cases he
      | ok b' =>
        rw [hb] at he; simp only [pure, Except.pure, Except.ok.injEq] at he; subst he
        simp [maxHeightIxon, maxHeightP_local, iht t' ht, ihb b' hb]
  | all t b iht ihb =>
    unfold convExpr at he
    cases ht : convExpr ecx tblSpec t with
    | error _ => rw [ht] at he; cases he
    | ok t' =>
      rw [ht] at he; simp only [bind, Except.bind] at he
      cases hb : convExpr ecx tblSpec b with
      | error _ => rw [hb] at he; cases he
      | ok b' =>
        rw [hb] at he; simp only [pure, Except.pure, Except.ok.injEq] at he; subst he
        simp [maxHeightIxon, maxHeightP_local, iht t' ht, ihb b' hb]
  | letE _ _ t v b iht ihv ihb =>
    unfold convExpr at he
    cases ht : convExpr ecx tblSpec t with
    | error _ => rw [ht] at he; cases he
    | ok t' =>
      rw [ht] at he; simp only [bind, Except.bind] at he
      cases hv : convExpr ecx tblSpec v with
      | error _ => rw [hv] at he; cases he
      | ok v' =>
        rw [hv] at he
        cases hb : convExpr ecx tblSpec b with
        | error _ => rw [hb] at he; cases he
        | ok b' =>
          rw [hb] at he; simp only [pure, Except.pure, Except.ok.injEq] at he; subst he
          simp [maxHeightIxon, maxHeightP_local, iht t' ht, ihv v' hv, ihb b' hb]
  | share i =>
    unfold convExpr at he
    cases hg : tblSpec[i.toNat]? with
    | none => rw [hg] at he; cases he
    | some r =>
      rw [hg] at he; dsimp only at he
      exact hShare i.toNat e (he ▸ hg)

private theorem mkShareHeightsGo_spec (ecx : ECx .anon) (heights : CName .anon → Nat)
    (refH : Array Nat) (selfH : Nat)
    (hRef : ∀ (i : Nat) (hi : i < ecx.src.refs.size) (k : CName .anon),
      ecx.cx.keyAt ecx.src.refs[i] = .ok k → refH.getD i 0 = heights k)
    (hSelf : ∀ j k, ecx.self j = some (.ok k) → j = 0 ∧ selfH = heights k)
    (i : Nat) (accH : Array Nat) (accSpec : Array (ReadM (CExpr .anon)))
    (hSz : accH.size = accSpec.size)
    (hAcc : ∀ (j : Nat) (e : CExpr .anon), accSpec[j]? = some (.ok e) →
      accH.getD j 0 = maxHeightP_local heights e) :
    let resH := mkShareHeightsGo refH selfH ecx.src.sharing i accH
    let resSpec := (ecx.src.sharing.toList.drop i).foldl (fun t x => t.push (convExpr ecx t x)) accSpec
    resH.size = resSpec.size ∧
    ∀ (j : Nat) (e : CExpr .anon), resSpec[j]? = some (.ok e) →
      resH.getD j 0 = maxHeightP_local heights e := by
  unfold mkShareHeightsGo
  by_cases hi : i < ecx.src.sharing.size
  · simp only [hi, ↓reduceDIte]
    have hdrop : ecx.src.sharing.toList.drop i = ecx.src.sharing[i] :: ecx.src.sharing.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]; rfl
    rw [hdrop, List.foldl_cons]
    refine mkShareHeightsGo_spec ecx heights refH selfH hRef hSelf (i + 1) _ _ (by simp [hSz]) ?_
    intro j e hj
    by_cases hlt : j < accSpec.size
    · rw [Array.getElem?_push_lt hlt] at hj
      have hltH : j < accH.size := hSz ▸ hlt
      have hgd : (accH.push (maxHeightIxon refH selfH accH ecx.src.sharing[i])).getD j 0 = accH.getD j 0 := by
        simp [Array.getD, hltH, Nat.lt_succ_of_lt hltH, Array.getElem_push_lt hltH]
      rw [hgd]
      exact hAcc j e (by rw [Array.getElem?_eq_getElem hlt]; exact hj)
    · by_cases heq : j = accSpec.size
      · subst heq
        rw [Array.getElem?_push_size] at hj
        have hConv : convExpr ecx accSpec ecx.src.sharing[i] = .ok e := Option.some.inj hj
        have hgd : (accH.push (maxHeightIxon refH selfH accH ecx.src.sharing[i])).getD accSpec.size 0 =
            maxHeightIxon refH selfH accH ecx.src.sharing[i] := by
          rw [← hSz]
          simp [Array.getD]
        rw [hgd]
        exact maxHeightIxon_of_convExpr ecx heights refH selfH accH accSpec hRef hSelf hAcc _ _ hConv
      · rw [Array.getElem?_eq_none (by simp; omega)] at hj; cases hj
  · simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_nil_of_le (by simp; omega), List.foldl_nil]
    exact ⟨hSz, hAcc⟩
termination_by ecx.src.sharing.size - i

/-- Fast zero-`Except`-allocation `.anon` record reader for `.defn`/`.axio`/`.quot`,
with zero-`HashMap` `maxHeightIxon` and `mightProjRewrite` guard on `.defn`,
falling back to `readRecordWith` on error/sentinel or other record kinds. -/
private def readRecordFastAnon (cx : Ctx .anon) (lits : LitCache cx.blob)
    (ic : InternCache .anon) (st : State .anon) (owner : Address) (c : Ixon.Constant)
    (bl? : Option (NonTrivBloom cx) := none) :
    ReadM (Read .anon) :=
  match c.info with
  | .defn d =>
    match cx.memberKey (.member owner 0) with
    | .error e => .error e
    | .ok name =>
      let univs := c.univs.map (convUniv id)
      let sorts := univs.map (internSort (md := .anon))
      let refs := mapRefsOpt cx lits bl? c.refs
      let self0 := some name
      let tbl := mkSharingTblOptGo univs sorts refs self0 c.sharing 0 (Array.emptyWithCapacity c.sharing.size)
      let typ := convExprOpt univs sorts refs self0 tbl d.typ
      if isErrExprSentinel typ then
        readRecordWith cx lits ic st owner c
      else
        let val := convExprOpt univs sorts refs self0 tbl d.value
        if isErrExprSentinel val then
          readRecordWith cx lits ic st owner c
        else
          let cv : CVal .anon := ⟨name, internLevelParams d.lvls.toNat, typ⟩
          if mightProjRewrite val then
            match lowerDefinition (cx.hint (.member owner 0)) st (st.heights.getD · 0)
                cv val d.kind d.safety with
            | .ok (decl, rw) => .ok { decls := #[decl], projRewrites := if rw then 1 else 0 }
            | .error e => .error e
          else
            match safetyDeclineOf d.kind d.safety with
            | some why => declined why
            | none =>
              match d.kind with
              | .defn =>
                let hint := match cx.hint (.member owner 0) with
                  | some h => h
                  | none =>
                    let refH := refs.map (refEntryHeight (st.heights.getD · 0))
                    let selfH := st.heights.getD name 0
                    let shareH := mkShareHeightsGo refH selfH c.sharing 0 (Array.emptyWithCapacity c.sharing.size)
                    .regular (maxHeightIxon refH selfH shareH d.value + 1)
                .ok { decls := #[Ix.Kernel.Declaration.defnDecl cv val hint] }
              | .thm => .ok { decls := #[Ix.Kernel.Declaration.thmDecl cv val] }
              | .opaq => .ok { decls := #[Ix.Kernel.Declaration.opaqueDecl cv val] }
  | .axio a =>
    if a.isUnsafe then declined "unsafe axiom"
    else
      match cx.memberKey (.member owner 0) with
      | .error e => .error e
      | .ok name =>
        let univs := c.univs.map (convUniv id)
        let sorts := univs.map (internSort (md := .anon))
        let refs := mapRefsOpt cx lits bl? c.refs
        let tbl := mkSharingTblOptGo univs sorts refs none c.sharing 0 (Array.emptyWithCapacity c.sharing.size)
        let typ := convExprOpt univs sorts refs none tbl a.typ
        if isErrExprSentinel typ then
          readRecordWith cx lits ic st owner c
        else
          .ok { decls := #[Ix.Kernel.Declaration.axiomDecl ⟨name, internLevelParams a.lvls.toNat, typ⟩] }
  | .quot q =>
    match cx.memberKey (.member owner 0) with
    | .error e => .error e
    | .ok name =>
      let univs := c.univs.map (convUniv id)
      let sorts := univs.map (internSort (md := .anon))
      let refs := mapRefsOpt cx lits bl? c.refs
      let tbl := mkSharingTblOptGo univs sorts refs none c.sharing 0 (Array.emptyWithCapacity c.sharing.size)
      let typ := convExprOpt univs sorts refs none tbl q.typ
      if isErrExprSentinel typ then
        readRecordWith cx lits ic st owner c
      else
        let kind : Ix.Kernel.QuotKind := match q.kind with
          | .type => .type | .ctor => .ctor | .lift => .lift | .ind => .ind
        .ok { decls := #[Ix.Kernel.Declaration.quotDecl kind ⟨name, internLevelParams q.lvls.toNat, typ⟩] }
  | _ => readRecordWith cx lits ic st owner c

private theorem readRecordFastAnon_eq (cx : Ctx .anon) (lits : LitCache cx.blob)
    (ic : InternCache .anon) (st : State .anon) (owner : Address) (c : Ixon.Constant)
    (bl? : Option (NonTrivBloom cx) := none) :
    readRecordFastAnon cx lits ic st owner c bl? = readRecord cx st owner c := by
  unfold readRecordFastAnon
  cases hc : c.info with
  | dPrj _ | iPrj _ | rPrj _ | cPrj _ | recr _ | muts _ =>
    exact readRecordWith_eq cx lits ic st owner c
  | defn d =>
    dsimp only
    cases hkey : cx.memberKey (.member owner 0) with
    | error e =>
      unfold readRecord; rw [hc]; dsimp only
      unfold readDefinition; rw [hkey]; rfl
    | ok name =>
      dsimp only
      let selfSpec : Nat → Option (ReadM (CName .anon)) :=
        fun i => if i == 0 then some (cx.memberKey (.member owner 0)) else none
      let ecx : ECx .anon := ⟨cx, c, c.univs.map (convUniv id), selfSpec⟩
      have hSorts : (ecx.univs.map (internSort (md := .anon))).size = ecx.univs.size ∧
          ∀ (i : Nat) (h1 : i < (ecx.univs.map (internSort (md := .anon))).size) (h2 : i < ecx.univs.size),
            (ecx.univs.map (internSort (md := .anon)))[i] = .sort ecx.univs[i] :=
        ⟨by simp, fun i _ _ => by simp [internSort_anon_eq]⟩
      have hRefs := mapRefsOpt_sound cx lits bl? c.refs
      have hSelf0 : ∀ k, some name = some k → ecx.self 0 = some (.ok k) := by
        intro k hk; cases hk; dsimp only [ecx, selfSpec]; rw [hkey]; rfl
      have hEmptyTbl : TblOptMatch (Array.emptyWithCapacity c.sharing.size) #[] :=
        ⟨rfl, fun _ h1 _ => nomatch h1⟩
      have hTbl := mkSharingTblOptGo_sound ecx _ _ (some name) hSorts hRefs hSelf0 0
        (Array.emptyWithCapacity c.sharing.size) #[] hEmptyTbl
      rw [List.drop_zero, ← memberReader_mk'_tbl_foldl cx c id selfSpec] at hTbl
      cases hTypErr : isErrExprSentinel (convExprOpt (c.univs.map (convUniv id))
          ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
          (mapRefsOpt cx lits bl? c.refs) (some name)
          (mkSharingTblOptGo (c.univs.map (convUniv id))
            ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
            (mapRefsOpt cx lits bl? c.refs) (some name) c.sharing 0
            (Array.emptyWithCapacity c.sharing.size)) d.typ) with
      | true => simp only [↓reduceIte]; exact readRecordWith_eq cx lits ic st owner c
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hTypOk := convExprOpt_sound ecx _ _ (some name) _ _ hSorts hRefs hSelf0 hTbl d.typ hTypErr
        cases hValErr : isErrExprSentinel (convExprOpt (c.univs.map (convUniv id))
            ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
            (mapRefsOpt cx lits bl? c.refs) (some name)
            (mkSharingTblOptGo (c.univs.map (convUniv id))
              ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
              (mapRefsOpt cx lits bl? c.refs) (some name) c.sharing 0
              (Array.emptyWithCapacity c.sharing.size)) d.value) with
        | true => simp only [↓reduceIte]; exact readRecordWith_eq cx lits ic st owner c
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hValOk := convExprOpt_sound ecx _ _ (some name) _ _ hSorts hRefs hSelf0 hTbl d.value hValErr
          unfold readRecord; rw [hc]; dsimp only
          unfold readDefinition MemberReader.read
          have hEcxEq : (MemberReader.mk' cx c id selfSpec).ecx = ecx := rfl
          change _ = (do
            let __x ← (do
              let name_1 ← cx.memberKey (.member owner 0)
              let __do_lift ← convExpr (MemberReader.mk' cx c id selfSpec).ecx (MemberReader.mk' cx c id selfSpec).tbl d.typ
              let cv : CVal .anon := ⟨name_1, List.range d.lvls.toNat, __do_lift⟩
              let value ← convExpr (MemberReader.mk' cx c id selfSpec).ecx (MemberReader.mk' cx c id selfSpec).tbl d.value
              lowerDefinition (cx.hint (.member owner 0)) st (st.heights.getD · 0) cv value d.kind d.safety)
            pure ({ decls := #[__x.1], projRewrites := if __x.2 then 1 else 0 } : Read .anon))
          rw [hEcxEq, hTypOk, hValOk, hkey, internLevelParams_eq_local]
          dsimp only [bind, Except.bind, pure, Except.pure]
          by_cases hMP : mightProjRewrite (convExprOpt (c.univs.map (convUniv id))
              ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
              (mapRefsOpt cx lits bl? c.refs) (some name)
              (mkSharingTblOptGo (c.univs.map (convUniv id))
                ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
                (mapRefsOpt cx lits bl? c.refs) (some name) c.sharing 0
                (Array.emptyWithCapacity c.sharing.size)) d.value) = true
          · simp only [hMP, ↓reduceIte]
            cases lowerDefinition (cx.hint (.member owner 0)) st (st.heights.getD · 0)
                ⟨name, List.range d.lvls.toNat, _⟩ _ d.kind d.safety <;> rfl
          · have hMPF : mightProjRewrite _ = false := Bool.eq_false_iff.mpr hMP
            simp only [hMPF, Bool.false_eq_true, ↓reduceIte]
            cases hSafe : safetyDeclineOf d.kind d.safety with
            | some why =>
              unfold lowerDefinition
              rw [projRewrite_eq_none_of_might_false st _ _ hMPF, hSafe]
              rfl
            | none =>
              rw [lowerDefinition_noProj _ st _ _ _ d.kind d.safety hMPF hSafe]
              dsimp only [bind, Except.bind, pure, Except.pure]
              cases hknd : d.kind with
              | thm => rfl
              | opaq => rfl
              | defn =>
                dsimp only [declOfNoProj]
                cases hHint : cx.hint (.member owner 0) with
                | some h => rfl
                | none =>
                  dsimp only [Option.getD, Ix.Kernel.Frontend.InModel.hintFor]
                  have hRefH : ∀ (i : Nat) (hi : i < ecx.src.refs.size) (k : CName .anon),
                      ecx.cx.keyAt ecx.src.refs[i] = .ok k →
                      ((mapRefsOpt cx lits bl? c.refs).map (refEntryHeight (st.heights.getD · 0))).getD i 0 =
                        st.heights.getD k 0 := by
                    intro i hi k hk
                    have h1 : i < (mapRefsOpt cx lits bl? c.refs).size := hRefs.1.symm ▸ hi
                    simp [Array.getD, h1]
                    exact refEntryHeight_of_sound (hRefs.2 i h1 hi) (st.heights.getD · 0) hk
                  have hSelfH : ∀ j k, ecx.self j = some (.ok k) →
                      j = 0 ∧ st.heights.getD name 0 = st.heights.getD k 0 := by
                    intro j k hj
                    dsimp only [ecx, selfSpec] at hj
                    by_cases hj0 : (j == 0) = true
                    · simp only [hj0, ↓reduceIte, hkey, Option.some.injEq, Except.ok.injEq] at hj
                      exact ⟨eq_of_beq hj0, by rw [hj]⟩
                    · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hj; cases hj
                  have hShareH := mkShareHeightsGo_spec ecx (st.heights.getD · 0)
                    ((mapRefsOpt cx lits bl? c.refs).map (refEntryHeight (st.heights.getD · 0)))
                    (st.heights.getD name 0) hRefH hSelfH 0
                    (Array.emptyWithCapacity c.sharing.size) #[] rfl (fun _ _ h => by simp at h)
                  rw [List.drop_zero, ← memberReader_mk'_tbl_foldl cx c id selfSpec] at hShareH
                  have hMaxEq : maxHeightIxon
                      ((mapRefsOpt cx lits bl? c.refs).map (refEntryHeight (st.heights.getD · 0)))
                      (st.heights.getD name 0)
                      (mkShareHeightsGo ((mapRefsOpt cx lits bl? c.refs).map (refEntryHeight (st.heights.getD · 0)))
                        (st.heights.getD name 0) c.sharing 0 (Array.emptyWithCapacity c.sharing.size)) d.value =
                      maxHeightP_local (st.heights.getD · 0) _ :=
                    maxHeightIxon_of_convExpr ecx (st.heights.getD · 0) _ _ _ _
                      hRefH hSelfH hShareH.2 d.value _ (hEcxEq ▸ hValOk)
                  rw [maxHeight_eq_local, hMaxEq]
                  rfl
  | axio a =>
    dsimp only
    cases hu : a.isUnsafe with
    | true =>
      simp only [↓reduceIte]
      unfold readRecord; rw [hc]; simp [hu, bind, Except.bind, declined, throw, throwThe, MonadExceptOf.throw]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hkey : cx.memberKey (.member owner 0) with
      | error e =>
        unfold readRecord; rw [hc]; simp [hu, hkey, bind, Except.bind]
      | ok name =>
        dsimp only
        let ecx : ECx .anon := ⟨cx, c, c.univs.map (convUniv id), fun _ => none⟩
        have hSorts : (ecx.univs.map (internSort (md := .anon))).size = ecx.univs.size ∧
            ∀ (i : Nat) (h1 : i < (ecx.univs.map (internSort (md := .anon))).size) (h2 : i < ecx.univs.size),
              (ecx.univs.map (internSort (md := .anon)))[i] = .sort ecx.univs[i] :=
          ⟨by simp, fun i _ _ => by simp [internSort_anon_eq]⟩
        have hRefs := mapRefsOpt_sound cx lits bl? c.refs
        have hTbl := mkSharingTblOptGo_sound ecx _ _ none hSorts hRefs (fun _ h => nomatch h) 0
          (Array.emptyWithCapacity c.sharing.size) #[] ⟨rfl, fun _ h1 _ => nomatch h1⟩
        rw [List.drop_zero, ← memberReader_mk'_tbl_foldl cx c id (fun _ => none)] at hTbl
        cases hTypErr : isErrExprSentinel (convExprOpt (c.univs.map (convUniv id))
            ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
            (mapRefsOpt cx lits bl? c.refs) none
            (mkSharingTblOptGo (c.univs.map (convUniv id))
              ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
              (mapRefsOpt cx lits bl? c.refs) none c.sharing 0
              (Array.emptyWithCapacity c.sharing.size)) a.typ) with
        | true => simp only [↓reduceIte]; exact readRecordWith_eq cx lits ic st owner c
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hTypOk := convExprOpt_sound ecx _ _ none _ _ hSorts hRefs (fun _ h => nomatch h) hTbl a.typ hTypErr
          unfold readRecord; rw [hc]; dsimp only
          simp only [hu, Bool.false_eq_true, ↓reduceIte, hkey]
          unfold MemberReader.read
          have hEcxEq : (MemberReader.mk' cx c id (fun _ => none)).ecx = ecx := rfl
          rw [hEcxEq, hTypOk, internLevelParams_eq_local]; rfl
  | quot q =>
    dsimp only
    cases hkey : cx.memberKey (.member owner 0) with
    | error e =>
      unfold readRecord; rw [hc]; simp [hkey, bind, Except.bind]
    | ok name =>
      dsimp only
      let ecx : ECx .anon := ⟨cx, c, c.univs.map (convUniv id), fun _ => none⟩
      have hSorts : (ecx.univs.map (internSort (md := .anon))).size = ecx.univs.size ∧
          ∀ (i : Nat) (h1 : i < (ecx.univs.map (internSort (md := .anon))).size) (h2 : i < ecx.univs.size),
            (ecx.univs.map (internSort (md := .anon)))[i] = .sort ecx.univs[i] :=
        ⟨by simp, fun i _ _ => by simp [internSort_anon_eq]⟩
      have hRefs := mapRefsOpt_sound cx lits bl? c.refs
      have hTbl := mkSharingTblOptGo_sound ecx _ _ none hSorts hRefs (fun _ h => nomatch h) 0
        (Array.emptyWithCapacity c.sharing.size) #[] ⟨rfl, fun _ h1 _ => nomatch h1⟩
      rw [List.drop_zero, ← memberReader_mk'_tbl_foldl cx c id (fun _ => none)] at hTbl
      cases hTypErr : isErrExprSentinel (convExprOpt (c.univs.map (convUniv id))
          ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
          (mapRefsOpt cx lits bl? c.refs) none
          (mkSharingTblOptGo (c.univs.map (convUniv id))
            ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
            (mapRefsOpt cx lits bl? c.refs) none c.sharing 0
            (Array.emptyWithCapacity c.sharing.size)) q.typ) with
      | true => simp only [↓reduceIte]; exact readRecordWith_eq cx lits ic st owner c
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hTypOk := convExprOpt_sound ecx _ _ none _ _ hSorts hRefs (fun _ h => nomatch h) hTbl q.typ hTypErr
        unfold readRecord; rw [hc]; dsimp only
        rw [hkey]
        unfold MemberReader.read
        have hEcxEq : (MemberReader.mk' cx c id (fun _ => none)).ecx = ecx := rfl
        rw [hEcxEq, hTypOk, internLevelParams_eq_local]; rfl

/-- Monomorphic `.anon` record reader reusing a pre-built `LitCache` and
zero-`Except`-allocation expression converter (`readRecordFastAnon`). -/
@[noinline] private def readRecordWithAnon (cx : Ctx .anon) (lits : LitCache cx.blob)
    (ic : InternCache .anon) (st : State .anon) (a : Address) (c : Ixon.Constant)
    (bl? : Option (NonTrivBloom cx) := none) :
    ReadM (Read .anon) :=
  readRecordFastAnon cx lits ic st a c bl?

private theorem readRecordWithAnon_eq (cx : Ctx .anon) (lits : LitCache cx.blob)
    (ic : InternCache .anon) (st : State .anon) (a : Address) (c : Ixon.Constant)
    (bl? : Option (NonTrivBloom cx)) :
    readRecordWithAnon cx lits ic st a c bl? = readRecord cx st a c :=
  readRecordFastAnon_eq cx lits ic st a c bl?

private theorem bind_congr_ok {α β ε : Type} {x : Except ε α} {f₁ f₂ : α → Except ε β} {v : β}
    (h : (x >>= f₁) = .ok v) (hf : ∀ a, f₁ a = .ok v → f₂ a = .ok v) :
    (x >>= f₂) = .ok v := by
  cases x with
  | error _ => cases h
  | ok a => exact hf a h

private theorem jp_ite_ok {α ε : Type} {c : Prop} [Decidable c]
    {f₁ f₂ : Unit → Except ε α} {e : Except ε Unit} {v : α}
    (h : (if c then f₁ () else e >>= f₁) = .ok v)
    (he : ∀ u, e = .ok u → False)
    (hf : f₁ () = .ok v → f₂ () = .ok v) :
    (if c then f₂ () else e >>= f₂) = .ok v := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢; exact hf h
  · simp only [hc, ↓reduceIte] at h
    cases he' : e with
    | error _ => rw [he'] at h; cases h
    | ok u => exact absurd he' (he u)

private theorem jp_ite_ok_else {α ε : Type} {c : Prop} [Decidable c]
    {f₁ f₂ : Unit → Except ε α} {e : Except ε Unit} {v : α}
    (h : (if c then e >>= f₁ else f₁ ()) = .ok v)
    (he : ∀ u, e = .ok u → False)
    (hf : f₁ () = .ok v → f₂ () = .ok v) :
    (if c then e >>= f₂ else f₂ ()) = .ok v := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    cases he' : e with
    | error _ => rw [he'] at h; cases h
    | ok u => exact absurd he' (he u)
  · simp only [hc, ↓reduceIte] at h ⊢; exact hf h

private theorem ite_congr_both {α ε : Type} {c : Prop} [Decidable c] {a₁ a₂ b₁ b₂ : Except ε α} {v : α}
    (h : (if c then a₁ else b₁) = .ok v)
    (ha : c → a₁ = .ok v → a₂ = .ok v) (hb : ¬c → b₁ = .ok v → b₂ = .ok v) :
    (if c then a₂ else b₂) = .ok v := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢; exact ha hc h
  · simp only [hc, ↓reduceIte] at h ⊢; exact hb hc h

private theorem lowerInductiveDecls_of_wants_false (rb : BlockRead .anon)
    (st₁ st₂ : State .anon) (r : Read .anon)
    (h1 : lowerInductiveDecls st₁ rb = .ok r)
    (hBl : ∃ p rest, r.blocks = p :: rest ∧ Ix.Kernel.Frontend.InModel.wants p.2 = false) :
    lowerInductiveDecls st₂ rb = .ok r := by
  unfold lowerInductiveDecls at h1 ⊢
  rcases rb with ⟨nPd, types, ctors, ctorNames, recs⟩
  dsimp (config := { zeta := false, zetaHave := false }) only at h1 ⊢
  refine ite_congr_both h1 ?_ ?_ <;> (
    intro _ h
    refine bind_congr_ok h fun _ h => ?_
    dsimp only at h ⊢
    refine ite_congr_both h (fun hW h => ?_) (fun _ h => h)
    generalize Ix.Kernel.Frontend.InModel.generate _ _ = genRes at h
    cases genRes with
    | error why => simp [declined, throw, throwThe, MonadExceptOf.throw] at h
    | ok gen =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rcases hBl with ⟨q, rest, hEqBl, hWFalse⟩
      dsimp only at hEqBl
      have hMem := hEqBl.symm ▸ (List.mem_cons_self (a := q) (l := rest))
      rw [List.mem_map] at hMem
      rcases hMem with ⟨_, _, rfl⟩
      dsimp only at hWFalse
      rw [hWFalse] at hW
      cases hW)

private theorem lowerInductive_of_wants_false (rb : BlockRead .anon)
    (st₁ st₂ : State .anon) (r : Read .anon)
    (h1 : lowerInductive st₁ rb = .ok r)
    (hBl : ∃ p rest, r.blocks = p :: rest ∧ Ix.Kernel.Frontend.InModel.wants p.2 = false) :
    lowerInductive st₂ rb = .ok r := by
  unfold lowerInductive at h1 ⊢
  cases hD : lowerInductiveDecls st₁ rb with
  | error e => simp [hD, bind, Except.bind] at h1
  | ok rd =>
    simp only [hD, bind, Except.bind] at h1
    cases hRep : firstRepeatedKey (rd.decls.toList.flatMap (·.names)) with
    | some k => simp [hRep, declined, throw, throwThe, MonadExceptOf.throw] at h1
    | none =>
      simp only [hRep, pure, Except.pure, Except.ok.injEq] at h1
      subst h1
      rw [lowerInductiveDecls_of_wants_false rb st₁ st₂ rd hD hBl]
      simp [hRep, bind, Except.bind, pure, Except.pure]

private theorem finishInductiveRead_blocks (cx : Ctx .anon) (owner : Address)
    (ms : Array Ixon.MutConst) (rInd rOut : Read .anon)
    (h : finishInductiveRead cx owner ms rInd = .ok rOut) :
    rOut.blocks = rInd.blocks := by
  unfold finishInductiveRead at h
  by_cases hIdx : recordRecursorsIndexed cx.index owner ms = true
  · simp only [hIdx, ↓reduceIte] at h
    by_cases hTw : (recordTwins cx.index owner ms).isEmpty = true
    · simp only [hTw, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h; rfl
    · simp only [hTw] at h
      cases ht : lowerTwins cx (recordTwins cx.index owner ms) with
      | error e => simp [ht, bind, Except.bind] at h
      | ok rTwin =>
        simp only [ht, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte,
          Except.ok.injEq] at h
        subst h; rfl
  · simp [hIdx, declined, throw, throwThe, MonadExceptOf.throw] at h

private theorem readInductive_of_wants_false (cx : Ctx .anon) (owner : Address)
    (c : Ixon.Constant) (ms : Array Ixon.MutConst) (st₁ st₂ : State .anon) (r : Read .anon)
    (h1 : readInductive cx st₁ owner c ms = .ok r)
    (hBl : ∃ p rest, r.blocks = p :: rest ∧ Ix.Kernel.Frontend.InModel.wants p.2 = false) :
    readInductive cx st₂ owner c ms = .ok r := by
  unfold readInductive at h1 ⊢
  cases hsh : blockShapeOf cx.index owner ms with
  | none => rw [hsh] at h1; simp [declined, throw, throwThe, MonadExceptOf.throw] at h1
  | some shape =>
    rw [hsh] at h1
    dsimp (config := { zeta := false, zetaHave := false }) only at h1 ⊢
    refine jp_ite_ok h1 ?_ fun h1 => ?_
    · intro _ he; simp [malformed, throw, throwThe, MonadExceptOf.throw] at he
    · dsimp (config := { zeta := false, zetaHave := false }) only at h1 ⊢
      split at h1
      · next i0 first h0 =>
        refine jp_ite_ok_else h1 ?_ fun h1 => ?_
        · intro _ he; simp [declined, throw, throwThe, MonadExceptOf.throw] at he
        · dsimp (config := { zeta := false, zetaHave := false }) only at h1 ⊢
          refine jp_ite_ok h1 ?_ fun h1 => ?_
          · intro _ he; simp [declined, throw, throwThe, MonadExceptOf.throw] at he
          · dsimp (config := { zeta := false, zetaHave := false }) only at h1 ⊢
            refine bind_congr_ok h1 fun _ h1 => ?_
            refine bind_congr_ok h1 fun _ h1 => ?_
            refine bind_congr_ok h1 fun _ h1 => ?_
            exact lowerInductive_of_wants_false _ st₁ st₂ r h1 hBl
      · simp [malformed, throw, throwThe, MonadExceptOf.throw] at h1

private theorem readRecord_ind_wants_false (cx : Ctx .anon) (a : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) (hc : c.info = .muts ms)
    (hInd : ms.any (fun | .indc _ => true | _ => false) = true)
    (st₁ st₂ : State .anon) (rd : Read .anon)
    (h1 : readRecord cx st₁ a c = .ok rd)
    (hBl : ∃ p rest, rd.blocks = p :: rest ∧ Ix.Kernel.Frontend.InModel.wants p.2 = false) :
    readRecord cx st₂ a c = .ok rd := by
  unfold readRecord at h1 ⊢
  rw [hc] at h1 ⊢
  dsimp only at h1 ⊢
  split at h1
  · next hI =>
    simp only [hI, ↓reduceIte]
    split at h1
    · simp [malformed, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
    · next hD =>
      simp only [hD]
      cases hri : readInductive cx st₁ a c ms with
      | error e => simp [hri, bind, Except.bind] at h1
      | ok rInd =>
        simp only [hri, bind, Except.bind] at h1
        have hEqBl := finishInductiveRead_blocks cx a ms rInd rd h1
        have hBl' : ∃ p rest, rInd.blocks = p :: rest ∧ Ix.Kernel.Frontend.InModel.wants p.2 = false := by
          rw [← hEqBl]; exact hBl
        rw [readInductive_of_wants_false cx a c ms st₁ st₂ rInd hri hBl']
        simpa [bind, Except.bind] using h1
  · next hNot =>
    exfalso; apply hNot
    rw [Array.any_iff_exists] at hInd ⊢
    rcases hInd with ⟨i, hi, h0, hlt, hm⟩
    refine ⟨i, hi, h0, hlt, ?_⟩
    cases hms : ms[i] <;> simp_all

/-- Pre-convert literal blobs once into a persistent `LitCache` (bounding `.nat`
at `≤ 8` bytes and `.str` at `≤ 256` bytes so large blobs are never unnecessarily
converted up front; any uncached literal falls back to `natOfBlob`/`strOfBlob`). -/
private def buildLitCache (blob : Address → Option ByteArray)
    (blobs : List (Address × ByteArray)) : LitCache blob :=
  let n := blobs.length
  let init : LitCache blob := {
    nats := Std.HashMap.emptyWithCapacity n
    strs := Std.HashMap.emptyWithCapacity n
    nats_sound := fun _ _ h => by simp at h
    strs_sound := fun _ _ h => by simp at h
  }
  blobs.foldl (init := init) fun cache (a, bytes) =>
    let cache := if bytes.size ≤ 8 then cache.insertNat a else cache
    if bytes.size ≤ 256 then cache.insertStr a else cache

private def classifyReady {cx : Ctx .anon} {a : Address} {c : Ixon.Constant}
    (r : Except ReadError (Read .anon))
    (hEq : ∀ st, readRecord cx st a c = r) : PreReadEntry cx a c :=
  match r, hEq with
  | .error e, hEq => .ready (.error e) hEq
  | .ok rd, hEq =>
    if hEmpty : rd.decls.isEmpty && rd.owners.isEmpty && rd.blocks.isEmpty &&
        rd.generated == 0 && rd.projRewrites == 0 then
      .readyEmpty fun st => by
        have h0 := hEq st
        simp only [Bool.and_eq_true, Array.isEmpty_iff, List.isEmpty_iff, beq_iff_eq] at hEmpty
        obtain ⟨⟨⟨⟨hd, ho⟩, hb⟩, hg⟩, hp⟩ := hEmpty
        cases rd with
        | mk decls gen ow bl pr disp =>
          cases disp
          simp only at hd ho hb hg hp
          subst hd ho hb hg hp
          exact h0
    else if hOne : rd.decls.size == 1 && rd.owners.isEmpty && rd.blocks.isEmpty &&
        rd.generated == 0 && rd.projRewrites == 0 then
      have hSz : rd.decls.size = 1 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hOne
        exact hOne.1.1.1.1
      let d := rd.decls[0]'(by omega)
      have hRdEq : rd = { decls := #[d] } := by
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hOne
        obtain ⟨⟨⟨⟨_, ho⟩, hb⟩, hg⟩, hp⟩ := hOne
        cases rd with
        | mk decls gen ow bl pr disp =>
          cases disp
          simp only at ho hb hg hp hSz
          subst ho hb hg hp
          cases decls with
          | mk l =>
            cases l with
            | nil => simp at hSz
            | cons x xs =>
              cases xs with
              | nil => rfl
              | cons _ _ => simp at hSz
      match hd : d with
      | .thmDecl cv v =>
        match hn : cv.name with
        | .id addr => .readyNoop (.thmDecl cv v) (fun st => (hEq st).trans (congrArg Except.ok hRdEq))
            ⟨addr, hn⟩
        | _ => .ready (.ok rd) hEq
      | .opaqueDecl cv v =>
        match hn : cv.name with
        | .id addr => .readyNoop (.opaqueDecl cv v) (fun st => (hEq st).trans (congrArg Except.ok hRdEq))
            ⟨addr, hn⟩
        | _ => .ready (.ok rd) hEq
      | .axiomDecl cv =>
        match hn : cv.name with
        | .id addr => .readyNoop (.axiomDecl cv) (fun st => (hEq st).trans (congrArg Except.ok hRdEq))
            ⟨addr, hn⟩
        | _ => .ready (.ok rd) hEq
      | .quotDecl k cv =>
        match hn : cv.name with
        | .id addr => .readyNoop (.quotDecl k cv) (fun st => (hEq st).trans (congrArg Except.ok hRdEq))
            ⟨addr, hn⟩
        | _ => .ready (.ok rd) hEq
      | .defnDecl cv val hint =>
        match hn : cv.name with
        | .id addr => .readyDefnId (.defnDecl cv val hint) cv.name (hintHeightFast hint)
            (fun st => (hEq st).trans (congrArg Except.ok hRdEq))
            ⟨addr, cv, val, hint, rfl, rfl, hn, (hintHeightFast_eq hint).symm⟩
        | _ => .ready (.ok rd) hEq
      | _ => .ready (.ok rd) hEq
    else .ready (.ok rd) hEq

@[inline] private def isProjBvar0Body (v : CExpr .anon) : Bool :=
  match Ix.Kernel.Frontend.lamBody v with
  | .proj _ _ (.bvar 0) => true
  | _ => false

@[inline] private def declNotProjBvar0 : CDecl .anon → Bool
  | .defnDecl _ v _ => !isProjBvar0Body v
  | .thmDecl _ v => !isProjBvar0Body v
  | .opaqueDecl _ v => !isProjBvar0Body v
  | _ => true

private theorem projRewrite_none_of_not_isProjBvar0Body (st : State .anon) (cv : CVal .anon)
    (v : CExpr .anon) (h : isProjBvar0Body v = false) :
    Ix.Kernel.Reader.projRewrite st cv v = none := by
  unfold Ix.Kernel.Reader.projRewrite
  unfold isProjBvar0Body at h
  cases hlb : Ix.Kernel.Frontend.lamBody v <;> simp [hlb] at h ⊢
  rename_i T i b
  cases b <;> try rfl
  rename_i idx
  cases idx with
  | zero => simp at h
  | succ _ => rfl

private theorem lowerDefinition_indep_of_hint (hint : Option Ix.Kernel.ReducibilityHint)
    (st : State .anon) (hs₁ hs₂ : CName .anon → Nat)
    (cv : CVal .anon) (val : CExpr .anon) (kind : Ix.DefKind) (safety : Ix.DefinitionSafety)
    (hHint : (kind != .defn || hint.isSome) = true)
    (hNotProj : isProjBvar0Body val = false) :
    lowerDefinition hint st hs₁ cv val kind safety =
    lowerDefinition hint {} hs₂ cv val kind safety := by
  unfold lowerDefinition
  rw [projRewrite_none_of_not_isProjBvar0Body st cv val hNotProj, projRewrite_empty cv val]
  dsimp only
  cases kind with
  | thm | opaq => rfl
  | defn =>
    have hSome : hint.isSome = true := by
      have hne : (Ix.DefKind.defn != Ix.DefKind.defn) = false := by decide
      simp [hne] at hHint
      exact hHint
    cases hint with
    | none => simp at hSome
    | some _ => rfl

private theorem readRecord_defn_indep_of_hint (cx : Ctx .anon) (a : Address) (c : Ixon.Constant)
    (d : Ixon.Definition) (hc : c.info = .defn d)
    (hHint : (d.kind != .defn || (cx.hint (.member a 0)).isSome) = true)
    (rd : Read .anon)
    (hOk : readRecord cx {} a c = .ok rd)
    (hNoProj : rd.decls.all declNotProjBvar0 = true)
    (st : State .anon) :
    readRecord cx st a c = .ok rd := by
  unfold readRecord at hOk ⊢
  rw [hc] at hOk ⊢
  dsimp only at hOk ⊢
  unfold readDefinition at hOk ⊢
  simp only [bind, Except.bind] at hOk ⊢
  cases hK : cx.memberKey (.member a 0) with
  | error e => rw [hK] at hOk; cases hOk
  | ok name =>
    rw [hK] at hOk; dsimp only at hOk ⊢
    cases hT : (MemberReader.mk' cx c id fun i => if (i == 0) = true then some (Except.ok name) else none).read d.typ with
    | error e => rw [hT] at hOk; cases hOk
    | ok typ =>
      rw [hT] at hOk; dsimp only at hOk ⊢
      cases hV : (MemberReader.mk' cx c id fun i => if (i == 0) = true then some (Except.ok name) else none).read d.value with
      | error e => rw [hV] at hOk; cases hOk
      | ok val =>
        rw [hV] at hOk; dsimp only at hOk ⊢
        let cv : CVal .anon := ⟨name, List.range d.lvls.toNat, typ⟩
        cases hLD : lowerDefinition (cx.hint (.member a 0)) {} (fun x => (∅ : Std.HashMap (CName .anon) Nat).getD x 0) cv val d.kind d.safety with
        | error e => rw [hLD] at hOk; cases hOk
        | ok p =>
          rcases p with ⟨decl, rwFlag⟩
          dsimp only [cv, pure, Except.pure] at hOk ⊢
          rw [hLD] at hOk
          injection hOk with hRdEq
          have hDeclNotP : declNotProjBvar0 decl = true := by
            have h0 := Array.all_eq_true.mp hNoProj 0 (by rw [← hRdEq]; simp)
            simpa [← hRdEq] using h0
          have hNotProj : isProjBvar0Body val = false := by
            unfold lowerDefinition at hLD
            rw [projRewrite_empty] at hLD
            dsimp only at hLD
            cases hS : safetyDeclineOf d.kind d.safety with
            | some why =>
              rw [hS] at hLD
              dsimp only [declined, bind, Except.bind] at hLD
              cases hLD
            | none =>
              simp only [hS, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hLD
              rcases hLD with ⟨hD, _⟩
              cases hk : d.kind <;> rw [hk] at hD <;> subst hD <;> simpa [declNotProjBvar0] using hDeclNotP
          have hLDEq := lowerDefinition_indep_of_hint (cx.hint (.member a 0)) st (st.heights.getD · 0)
            (fun x => (∅ : Std.HashMap (CName .anon) Nat).getD x 0) cv val d.kind d.safety hHint hNotProj
          rw [hLDEq, hLD]
          exact congrArg Except.ok hRdEq

private theorem readRecord_mutDefn_indep (cx : Ctx .anon) (a : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) (hc : c.info = .muts ms)
    (hNotInd : ∀ i (hi : i < ms.size), match ms[i] with | .indc _ => False | _ => True)
    (hNotRec : ∃ i, ∃ (hi : i < ms.size), match ms[i] with | .recr _ => False | _ => True)
    (hDefns : ∀ i (hi : i < ms.size), match ms[i] with | .defn _ => True | _ => False)
    (order : Array Nat)
    (hOrdEq : defOrder ((ms.filterMap fun | .defn d => some d | _ => none).map (recurDeps c)) = some order)
    (hAllHint : order.all (fun i =>
      let d := (ms.filterMap fun | .defn d => some d | _ => none)[i]!
      d.kind != .defn || (cx.hint (.member a i)).isSome) = true)
    (rd : Read .anon)
    (hOk : readRecord cx {} a c = .ok rd)
    (hNoProj : rd.decls.all declNotProjBvar0 = true)
    (st : State .anon) :
    readRecord cx st a c = .ok rd := by
  have hNoIndB : ∀ f : Ixon.MutConst → Bool,
      (∀ x, f x = match x with | .indc _ => true | _ => false) →
      ms.any f = false := by
    intro f hf
    apply Array.any_eq_false.mpr; intro i hi
    have h := hNotInd i hi; rw [hf]; cases hms : ms[i] <;> rw [hms] at h <;> first | exact False.elim h | (intro hc'; cases hc')
  have hNoRecB : ∀ f : Ixon.MutConst → Bool,
      (∀ x, f x = match x with | .recr _ => true | _ => false) →
      ms.all f = false := by
    intro f hf
    rw [Bool.eq_false_iff]; intro hall
    rcases hNotRec with ⟨i, hi, h⟩
    have h1 := Array.all_eq_true.mp hall i hi
    rw [hf] at h1; cases hms : ms[i] <;> rw [hms] at h h1 <;> first | exact False.elim h | cases h1
  have hDefB : ∀ f : Ixon.MutConst → Bool,
      (∀ x, f x = match x with | .defn _ => true | _ => false) →
      ms.all f = true := by
    intro f hf
    apply Array.all_eq_true.mpr; intro i hi
    have h := hDefns i hi; rw [hf]; cases hms : ms[i] <;> rw [hms] at h <;> first | exact False.elim h | rfl
  unfold readRecord at hOk ⊢
  rw [hc] at hOk ⊢
  dsimp only at hOk ⊢
  rw [hNoIndB _ (fun x => by cases x <;> rfl),
      hNoRecB _ (fun x => by cases x <;> rfl),
      hDefB _ (fun x => by cases x <;> rfl)] at hOk ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
  let defs := ms.filterMap fun | .defn d => some d | _ => none
  have hDefs' : ∀ f : Ixon.MutConst → Option Ixon.Definition,
      (∀ x, f x = match x with | .defn d => some d | _ => none) →
      ms.filterMap f = defs := fun f hf => by dsimp only [defs]; congr 1; funext x; rw [hf]
  rw [hDefs' _ (fun x => by cases x <;> rfl)] at hOk ⊢
  cases hSafe : defs.findSome? safetyDecline with
  | some why =>
    rw [hSafe] at hOk; cases hOk
  | none =>
    rw [hSafe] at hOk
    dsimp only at hOk ⊢
    rw [hOrdEq] at hOk ⊢
    dsimp only [bind, Except.bind, pure, Except.pure] at hOk ⊢
    rw [← Array.forIn_toList] at hOk ⊢
    let self : Nat → Option (ReadM (CName .anon)) := fun i =>
      if i < ms.size then some (cx.memberKey (.member a i)) else none
    let mr := MemberReader.mk' cx c id self
    let nextState (r : Std.HashMap (CName .anon) Nat × Array (CDecl .anon) × Nat)
        (decl : CDecl .anon) (rwFlag : Bool) :
        Std.HashMap (CName .anon) Nat × Array (CDecl .anon) × Nat :=
      (match decl with
        | .defnDecl cv _ h => r.1.insert cv.name (Ix.Kernel.Frontend.InModel.hintHeight h)
        | _ => r.1,
       r.2.1.push decl,
       if rwFlag then r.2.2 + 1 else r.2.2)
    let stepFn (s : State .anon) (i : Nat)
        (r : Std.HashMap (CName .anon) Nat × Array (CDecl .anon) × Nat) :
        ReadM (ForInStep (Std.HashMap (CName .anon) Nat × Array (CDecl .anon) × Nat)) :=
      match readDefinition cx s (fun n => r.1.getD n (s.heights.getD n 0)) (.member a i)
          (List.range defs[i]!.lvls.toNat) mr defs[i]! with
      | .error err => .error err
      | .ok __x => .ok (ForInStep.yield (nextState r __x.1 __x.2))
    have hOutGrow : ∀ (ys : List Nat) (r1 r2 : Std.HashMap (CName .anon) Nat × Array (CDecl .anon) × Nat),
        forIn (m := ReadM) ys r1 (stepFn {}) = .ok r2 →
        ∀ d ∈ r1.2.1.toList, d ∈ r2.2.1.toList := by
      intro ys
      induction ys with
      | nil =>
        intro r1 r2 hg d hd
        simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hg
        subst hg; exact hd
      | cons j jt ihg =>
        intro r1 r2 hg d hd
        simp only [List.forIn_cons, stepFn, bind, Except.bind] at hg
        cases hrj : readDefinition cx {} (fun n => r1.1.getD n (({} : State .anon).heights.getD n 0))
            (.member a j) (List.range defs[j]!.lvls.toNat) mr defs[j]! with
        | error e => rw [hrj] at hg; cases hg
        | ok pair =>
          rw [hrj] at hg
          rcases pair with ⟨d0, rw0⟩
          dsimp only at hg
          exact ihg (nextState r1 d0 rw0) r2 hg d (by simp [nextState, hd])
    have hLoop : ∀ (xs : List Nat) (r rEnd : Std.HashMap (CName .anon) Nat × Array (CDecl .anon) × Nat),
        forIn (m := ReadM) xs r (stepFn {}) = .ok rEnd →
        (∀ i ∈ xs, ((defs[i]!).kind != .defn || (cx.hint (.member a i)).isSome) = true) →
        (∀ d ∈ rEnd.2.1.toList, declNotProjBvar0 d = true) →
        forIn (m := ReadM) xs r (stepFn st) = .ok rEnd := by
      intro xs
      induction xs with
      | nil => intro _ _ h0 _ _; simpa using h0
      | cons i rest ih =>
        intro r rEnd h0 hH hNP
        simp only [List.forIn_cons, stepFn, bind, Except.bind] at h0 ⊢
        have hiH := hH i (List.mem_cons_self ..)
        have hRestH : ∀ j ∈ rest, ((defs[j]!).kind != .defn || (cx.hint (.member a j)).isSome) = true :=
          fun j hj => hH j (List.mem_cons_of_mem i hj)
        cases hr0 : readDefinition cx {} (fun n => r.1.getD n (({} : State .anon).heights.getD n 0))
            (.member a i) (List.range defs[i]!.lvls.toNat) mr defs[i]! with
        | error e => rw [hr0] at h0; cases h0
        | ok pair =>
          rcases pair with ⟨decl, rwFlag⟩
          rw [hr0] at h0
          dsimp only at h0
          have hDeclMem : decl ∈ rEnd.2.1.toList :=
            hOutGrow rest (nextState r decl rwFlag) rEnd h0 decl (by simp [nextState])
          have hDeclNP : declNotProjBvar0 decl = true := hNP decl hDeclMem
          have hRdEq : readDefinition cx st (fun n => r.1.getD n (st.heights.getD n 0))
              (.member a i) (List.range defs[i]!.lvls.toNat) mr defs[i]! = .ok (decl, rwFlag) := by
            unfold readDefinition at hr0 ⊢
            dsimp only [bind, Except.bind] at hr0 ⊢
            cases hk : cx.memberKey (.member a i) with
            | error e => rw [hk] at hr0; cases hr0
            | ok name =>
              rw [hk] at hr0; dsimp only at hr0 ⊢
              cases ht : mr.read defs[i]!.typ with
              | error e => rw [ht] at hr0; cases hr0
              | ok typ =>
                rw [ht] at hr0; dsimp only at hr0 ⊢
                cases hv : mr.read defs[i]!.value with
                | error e => rw [hv] at hr0; cases hr0
                | ok val =>
                  rw [hv] at hr0; dsimp only at hr0 ⊢
                  have hNotP : isProjBvar0Body val = false := by
                    unfold lowerDefinition at hr0
                    rw [projRewrite_empty] at hr0
                    cases hSD : safetyDeclineOf defs[i]!.kind defs[i]!.safety with
                    | some why =>
                      simp [hSD, declined, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hr0
                    | none =>
                      simp only [hSD, Option.getD_none, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr0
                      rcases hr0 with ⟨hDeclEq, _⟩
                      cases hkd : defs[i]!.kind <;> rw [hkd] at hDeclEq <;> dsimp only at hDeclEq <;> rw [← hDeclEq] at hDeclNP <;> simpa [declNotProjBvar0] using hDeclNP
                  rw [lowerDefinition_indep_of_hint _ st _ _ _ _ _ _ hiH hNotP]
                  exact hr0
          rw [hRdEq]
          dsimp only
          exact ih (nextState r decl rwFlag) rEnd h0 hRestH hNP
    have hStepCon : ∀ (s : State .anon)
        (f : Nat → Std.HashMap (CName .anon) Nat × Array (CDecl .anon) × Nat →
          ReadM (ForInStep (Std.HashMap (CName .anon) Nat × Array (CDecl .anon) × Nat))),
        (∀ i r, f i r = stepFn s i r) →
        forIn (m := ReadM) order.toList (∅, #[], 0) f =
        forIn (m := ReadM) order.toList (∅, #[], 0) (stepFn s) := by
      intro s f hf; congr 1; funext i r; exact hf i r
    rw [hStepCon {} _ (fun i r => by
      dsimp only [stepFn]
      cases readDefinition cx {} (fun n => r.1.getD n (({} : State .anon).heights.getD n 0))
          (.member a i) (List.range defs[i]!.lvls.toNat) mr defs[i]! with
      | error _ => rfl
      | ok v => rcases v with ⟨d, rwF⟩; cases d <;> cases rwF <;> rfl)] at hOk
    rw [hStepCon st _ (fun i r => by
      dsimp only [stepFn]
      cases readDefinition cx st (fun n => r.1.getD n (st.heights.getD n 0))
          (.member a i) (List.range defs[i]!.lvls.toNat) mr defs[i]! with
      | error _ => rfl
      | ok v => rcases v with ⟨d, rwF⟩; cases d <;> cases rwF <;> rfl)]
    cases hFor : forIn (m := ReadM) order.toList (∅, #[], 0) (stepFn {}) with
    | error e => rw [hFor] at hOk; cases hOk
    | ok resTup =>
      rw [hFor] at hOk
      rcases resTup with ⟨bhEnd, outEnd, rewEnd⟩
      simp only [Except.ok.injEq] at hOk
      subst hOk
      have hNP : ∀ d ∈ outEnd.toList, declNotProjBvar0 d = true := by
        intro d hd
        exact Array.all_eq_true_iff_forall_mem.mp hNoProj d (Array.mem_def.mpr hd)
      have hHAll : ∀ i ∈ order.toList, ((defs[i]!).kind != .defn || (cx.hint (.member a i)).isSome) = true := by
        intro i hi
        exact Array.all_eq_true_iff_forall_mem.mp hAllHint i (Array.mem_def.mpr hi)
      have hForSt := hLoop order.toList (∅, #[], 0) (bhEnd, outEnd, rewEnd) hFor hHAll hNP
      rw [hForSt]

@[noinline] private def preReadDefnSlow (cx : Ctx .anon) (lits : LitCache cx.blob) (ic : InternCache .anon)
    (a : Address) (c : Ixon.Constant) (bl? : Option (NonTrivBloom cx))
    (d : Ixon.Definition) (hc : c.info = .defn d) : PreReadEntry cx a c :=
  if hHint : d.kind != .defn || (cx.hint (.member a 0)).isSome then
    match hres : readRecordWithAnon cx lits ic {} a c bl? with
    | .ok rd =>
      if hNoP : rd.decls.all declNotProjBvar0 then
        classifyReady (.ok rd) fun st => by
          rw [readRecordWithAnon_eq] at hres
          exact readRecord_defn_indep_of_hint cx a c d hc hHint rd hres hNoP st
      else .fallback
    | .error _ => .fallback
  else .fallback

/-- Pre-read one record in a worker thread against `cx`, `lits`, and `ic`,
returning a `PreReadEntry cx a c` with its erased state-independence proof. -/
private def preReadOneFast (cx : Ctx .anon) (lits : LitCache cx.blob) (ic : InternCache .anon)
    (a : Address) (c : Ixon.Constant) (bl? : Option (NonTrivBloom cx) := none) : PreReadEntry cx a c :=
  match hc : c.info with
  | .dPrj _ | .iPrj _ | .rPrj _ | .cPrj _ =>
    classifyReady (readRecordWithAnon cx lits ic {} a c bl?) fun st => by
      rw [readRecordWithAnon_eq]
      unfold readRecord
      rw [hc]
  | .axio _ =>
    classifyReady (readRecordWithAnon cx lits ic {} a c bl?) fun st => by
      rw [readRecordWithAnon_eq]
      unfold readRecord
      rw [hc]
  | .quot _ =>
    classifyReady (readRecordWithAnon cx lits ic {} a c bl?) fun st => by
      rw [readRecordWithAnon_eq]
      unfold readRecord
      rw [hc]
  | .recr _ =>
    classifyReady (readRecordWithAnon cx lits ic {} a c bl?) fun st => by
      rw [readRecordWithAnon_eq]
      unfold readRecord
      rw [hc]
  | .defn d =>
    match hkey : cx.memberKey (.member a 0) with
    | .error e =>
      .ready (.error e) fun st => by
        unfold readRecord; rw [hc]; dsimp only
        unfold readDefinition; rw [hkey]; rfl
    | .ok name =>
      let univs := c.univs.map (convUniv id)
      let sorts := univs.map (internSort (md := .anon))
      let refs := mapRefsOpt cx lits bl? c.refs
      let self0 := some name
      let tbl := mkSharingTblOptGo univs sorts refs self0 c.sharing 0 (Array.emptyWithCapacity c.sharing.size)
      let typ := convExprOpt univs sorts refs self0 tbl d.typ
      if hTypErr : isErrExprSentinel typ then
        preReadDefnSlow cx lits ic a c bl? d hc
      else
        let val := convExprOpt univs sorts refs self0 tbl d.value
        if hValErr : isErrExprSentinel val then
          preReadDefnSlow cx lits ic a c bl? d hc
        else
          have hTypValOk :
              let selfSpec : Nat → Option (ReadM (CName .anon)) :=
                fun i => if i == 0 then some (cx.memberKey (.member a 0)) else none
              let mr := MemberReader.mk' cx c id selfSpec
              mr.read d.typ = .ok typ ∧ mr.read d.value = .ok val := by
            let selfSpec : Nat → Option (ReadM (CName .anon)) :=
              fun i => if i == 0 then some (cx.memberKey (.member a 0)) else none
            let ecx : ECx .anon := ⟨cx, c, univs, selfSpec⟩
            have hSorts : sorts.size = ecx.univs.size ∧
                ∀ (i : Nat) (h1 : i < sorts.size) (h2 : i < ecx.univs.size),
                  sorts[i] = .sort ecx.univs[i] :=
              ⟨by simp [sorts, ecx], fun i _ _ => by simp [sorts, ecx, internSort_anon_eq]⟩
            have hRefs := mapRefsOpt_sound cx lits bl? c.refs
            have hSelf0 : ∀ k, self0 = some k → ecx.self 0 = some (.ok k) := by
              intro k hk; dsimp only [self0] at hk; cases hk; dsimp only [ecx, selfSpec]; rw [hkey]; rfl
            have hTbl := mkSharingTblOptGo_sound ecx sorts refs self0 hSorts hRefs hSelf0 0
              (Array.emptyWithCapacity c.sharing.size) #[] ⟨rfl, fun _ h1 _ => nomatch h1⟩
            rw [List.drop_zero, ← memberReader_mk'_tbl_foldl cx c id selfSpec] at hTbl
            have hT := convExprOpt_sound ecx sorts refs self0 tbl _ hSorts hRefs hSelf0 hTbl d.typ
              (Bool.eq_false_iff.mpr hTypErr)
            have hV := convExprOpt_sound ecx sorts refs self0 tbl _ hSorts hRefs hSelf0 hTbl d.value
              (Bool.eq_false_iff.mpr hValErr)
            exact ⟨hT, hV⟩
          let cv : CVal .anon := ⟨name, internLevelParams d.lvls.toNat, typ⟩
          have hReadEq : ∀ st, readRecord cx st a c =
              (do
                let (decl, rw) ← lowerDefinition (cx.hint (.member a 0)) st (st.heights.getD · 0)
                  cv val d.kind d.safety
                pure { decls := #[decl], projRewrites := if rw then 1 else 0 }) := by
            intro st
            unfold readRecord; rw [hc]; dsimp only
            unfold readDefinition
            rw [hTypValOk.1, hTypValOk.2, hkey]
            dsimp only [cv, bind, Except.bind, pure, Except.pure]
            rw [internLevelParams_eq_local]
          if hMP : mightProjRewrite val then
            .defn cv val d.kind d.safety hReadEq
          else
            have hMPF : mightProjRewrite val = false := Bool.eq_false_iff.mpr hMP
            match hSafe : safetyDeclineOf d.kind d.safety with
            | some why =>
              .ready (declined why) fun st => by
                rw [hReadEq st]
                unfold lowerDefinition
                rw [projRewrite_eq_none_of_might_false st cv val hMPF, hSafe]
                rfl
            | none =>
              match hknd : d.kind with
              | .thm =>
                let decl := Ix.Kernel.Declaration.thmDecl cv val
                have hEqD : ∀ st, readRecord cx st a c = .ok { decls := #[decl] } := fun st => by
                  rw [hReadEq st, lowerDefinition_noProj _ st _ cv val d.kind d.safety hMPF hSafe, hknd]
                  rfl
                match hn : name with
                | .id addr => .readyNoop decl hEqD ⟨addr, hn⟩
                | _ => .ready (.ok { decls := #[decl] }) hEqD
              | .opaq =>
                let decl := Ix.Kernel.Declaration.opaqueDecl cv val
                have hEqD : ∀ st, readRecord cx st a c = .ok { decls := #[decl] } := fun st => by
                  rw [hReadEq st, lowerDefinition_noProj _ st _ cv val d.kind d.safety hMPF hSafe, hknd]
                  rfl
                match hn : name with
                | .id addr => .readyNoop decl hEqD ⟨addr, hn⟩
                | _ => .ready (.ok { decls := #[decl] }) hEqD
              | .defn =>
                match hHint : cx.hint (.member a 0) with
                | some h =>
                  let decl := Ix.Kernel.Declaration.defnDecl cv val h
                  have hEqD : ∀ st, readRecord cx st a c = .ok { decls := #[decl] } := fun st => by
                    rw [hReadEq st, lowerDefinition_noProj _ st _ cv val d.kind d.safety hMPF hSafe, hknd, hHint]
                    rfl
                  match hn : name with
                  | .id addr => .readyDefnId decl name (hintHeightFast h) hEqD
                      ⟨addr, cv, val, h, rfl, rfl, hn, (hintHeightFast_eq h).symm⟩
                  | _ => .ready (.ok { decls := #[decl] }) hEqD
                | none =>
                  let constRefs := (collectIxonConstsGo refs self0 c.sharing c.sharing.size
                    (Array.replicate c.sharing.size false) (Array.replicate refs.size false)
                    false #[] d.value).2.2.2
                  .defnFast cv val constRefs fun st => by
                    rw [hReadEq st, lowerDefinition_noProj _ st _ cv val d.kind d.safety hMPF hSafe, hknd, hHint]
                    dsimp only [declOfNoProj, bind, Except.bind, pure, Except.pure, Option.getD,
                      Ix.Kernel.Frontend.InModel.hintFor]
                    let selfSpec : Nat → Option (ReadM (CName .anon)) :=
                      fun i => if i == 0 then some (cx.memberKey (.member a 0)) else none
                    let ecx : ECx .anon := ⟨cx, c, univs, selfSpec⟩
                    let tblSpec := (MemberReader.mk' cx c id selfSpec).tbl
                    have hPref := sharing_foldl_prefix ecx c.sharing.toList #[]
                    rw [← memberReader_mk'_tbl_foldl cx c id selfSpec] at hPref
                    have hTblSz : tblSpec.size = c.sharing.size := by simpa [tblSpec] using hPref.1
                    have hTblOk : ∀ (j : Nat) (hj : j < c.sharing.size) (e : CExpr .anon),
                        tblSpec[j]'(hTblSz ▸ hj) = .ok e →
                        convExpr ecx (tblSpec.take j) c.sharing[j] = .ok e := by
                      intro j hj e hget
                      have hp := hPref.2.2 j (by simpa using hj)
                      simp only [Array.size_empty, Nat.zero_add] at hp
                      rw [Array.getElem?_eq_getElem (hTblSz ▸ hj)] at hp
                      exact (Option.some.inj hp).symm.trans hget
                    have hRefs := mapRefsOpt_sound cx lits bl? c.refs
                    have hRefKey : ∀ (i : Nat) (h1 : i < refs.size) (h2 : i < c.refs.size) (k : CName .anon),
                        cx.keyAt c.refs[i] = .ok k → refEntryKey? refs[i] = some k :=
                      fun i h1 h2 k hk => refEntryKey?_of_sound (hRefs.2 i h1 h2) hk
                    have hSelfBack : ∀ j k, ecx.self j = some (.ok k) → j = 0 ∧ self0 = some k := by
                      intro j k hj
                      dsimp only [ecx, selfSpec] at hj
                      by_cases hj0 : (j == 0) = true
                      · simp only [hj0, ↓reduceIte, hkey, Option.some.injEq, Except.ok.injEq] at hj
                        exact ⟨eq_of_beq hj0, congrArg some hj⟩
                      · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hj; cases hj
                    have hTakeAll : tblSpec.take c.sharing.size = tblSpec := by
                      apply Array.ext
                      · simp [hTblSz]
                      · intro k _ _; simp [Array.getElem_extract]
                    have hValConv : convExpr ecx (tblSpec.take c.sharing.size) d.value = .ok val := by
                      rw [hTakeAll]; exact hTypValOk.2
                    have hInv0 : IxonCollectInv refs self0 tblSpec (ExprHasConst val)
                        (Array.replicate c.sharing.size false, Array.replicate refs.size false, false, #[]) :=
                      { szShare := by simp [hTblSz]
                        szRef := by simp
                        hShare := fun j hj hv => by simp at hv
                        hRef := fun j hj hv => by simp at hv
                        hSelf := fun hs => by cases hs
                        hSound := fun _ h => by simp at h }
                    have hCol := collectIxonConstsGo_spec ecx refs self0 tblSpec hRefs.1 hRefKey hSelfBack
                      hTblSz hTblOk (ExprHasConst val) c.sharing.size (Nat.le_refl _) d.value val
                      hValConv (fun _ h => h) _ hInv0
                    have hIff : ∀ n, n ∈ constRefs.toList ↔ ExprHasConst val n :=
                      fun n => ⟨hCol.1.hSound n, hCol.2.2 n⟩
                    rw [maxHeight_eq_foldl_of_iff (st.heights.getD · 0) val constRefs hIff]
                    rfl
  | .muts ms =>
    if hInd : ms.any (fun | .indc _ => true | _ => false) then
      match hres : readRecordWithAnon cx lits ic {} a c bl? with
      | .ok rd =>
        match hbl : rd.blocks with
        | (n, b) :: rest =>
          if hw : Ix.Kernel.Frontend.InModel.wants b == false then
            .ready (.ok rd) fun st => by
              rw [readRecordWithAnon_eq] at hres
              exact readRecord_ind_wants_false cx a c ms hc hInd {} st rd hres
                ⟨(n, b), rest, hbl, eq_of_beq hw⟩
          else .fallback
        | [] => .fallback
      | .error _ => .fallback
    else if hRec : ms.all (fun | .recr _ => true | _ => false) then
      .ready (readRecordWithAnon cx lits ic {} a c bl?) fun st => by
        rw [readRecordWithAnon_eq]
        unfold readRecord
        rw [hc]; dsimp only
        split
        · rename_i h1
          exfalso; apply hInd
          rw [Array.any_iff_exists] at h1 ⊢
          rcases h1 with ⟨i, hi, h0, hlt, hm⟩
          refine ⟨i, hi, h0, hlt, ?_⟩
          cases hms : ms[i] <;> simp_all
        · split
          · rfl
          · rename_i h2
            exfalso; apply h2
            rw [Array.all_iff_forall] at hRec ⊢
            intro i hi h0
            have hm := hRec i hi h0
            cases hms : ms[i] <;> simp_all
    else if hDefns : ms.all (fun | .defn _ => true | _ => false) then
      let defs := ms.filterMap fun | .defn d => some d | _ => none
      match hOrd : defOrder (defs.map (recurDeps c)) with
      | none => .fallback
      | some order =>
        if hAllH : order.all (fun i =>
            let d := defs[i]!
            d.kind != .defn || (cx.hint (.member a i)).isSome) then
          match hres : readRecordWithAnon cx lits ic {} a c bl? with
          | .ok rd =>
            if hNoP : rd.decls.all declNotProjBvar0 then
              .ready (.ok rd) fun st => by
                rw [readRecordWithAnon_eq] at hres
                have hNotInd : ∀ i (hi : i < ms.size), match ms[i] with | .indc _ => False | _ => True := by
                  intro i hi
                  have hf := Array.any_eq_false.mp (Bool.eq_false_iff.mpr hInd) i hi
                  generalize ms[i] = m at hf ⊢
                  cases m <;> first | trivial | simp at hf
                have hDefAll : ∀ i (hi : i < ms.size), match ms[i] with | .defn _ => True | _ => False := by
                  intro i hi
                  have ht := Array.all_eq_true.mp hDefns i hi
                  generalize ms[i] = m at ht ⊢
                  cases m <;> first | trivial | simp at ht
                have hNotRec : ∃ i, ∃ (hi : i < ms.size), match ms[i] with | .recr _ => False | _ => True := by
                  by_cases hPos : 0 < ms.size
                  · refine ⟨0, hPos, ?_⟩
                    have hd0 := hDefAll 0 hPos
                    generalize ms[0] = m at hd0 ⊢
                    cases m <;> first | trivial | exact False.elim hd0
                  · exfalso; apply hRec
                    apply Array.all_eq_true.mpr; intro i hi; omega
                exact readRecord_mutDefn_indep cx a c ms hc hNotInd hNotRec hDefAll order hOrd hAllH rd hres hNoP st
            else .fallback
          | .error _ => .fallback
        else .fallback
    else
      .fallback

/-- Pre-read one record in a worker thread against `cx`, `lits`, and `ic`,
returning a `PreReadEntry cx a c` with its erased state-independence proof. -/
def preReadOne (cx : Ctx .anon) (lits : LitCache cx.blob) (ic : InternCache .anon)
    (a : Address) (c : Ixon.Constant) : PreReadEntry cx a c :=
  preReadOneFast cx lits ic a c none

private inductive PreReadVal where
  | readyEmpty
  | readyNoop (d : CDecl .anon)
  | readyDefnId (d : CDecl .anon) (name : CName .anon) (height : Nat)
  | ready (r : Except ReadError (Read .anon))
  | defn (cv : CVal .anon) (value : CExpr .anon) (kind : Ix.DefKind) (safety : Ix.DefinitionSafety)
  | defnFast (cv : CVal .anon) (value : CExpr .anon) (constRefs : Array (CName .anon))
  | fallback

private def PreReadVal.Matches (cx : Ctx .anon) (a : Address) (c : Ixon.Constant) : PreReadVal → Prop
  | .readyEmpty => ∀ st, readRecord cx st a c = .ok { decls := #[] }
  | .readyNoop d => (∀ st, readRecord cx st a c = .ok { decls := #[d] }) ∧ IsNoopIdDecl d
  | .readyDefnId d name height =>
      (∀ st, readRecord cx st a c = .ok { decls := #[d] }) ∧ IsDefnIdDecl d name height
  | .ready r => ∀ st, readRecord cx st a c = r
  | .defn cv value kind safety => ∀ st, readRecord cx st a c =
      (do
        let (decl, rw) ← lowerDefinition (cx.hint (.member a 0)) st (st.heights.getD · 0)
          cv value kind safety
        pure { decls := #[decl], projRewrites := if rw then 1 else 0 })
  | .defnFast cv value constRefs => ∀ st, readRecord cx st a c =
      .ok { decls := #[Ix.Kernel.Declaration.defnDecl cv value
        (.regular (constRefs.foldl (fun acc n => Nat.max acc (st.heights.getD n 0)) 0 + 1))] }
  | .fallback => True

private structure PreReadSlice (cx : Ctx .anon) (records : Array (Address × Ixon.Constant)) where
  lo : Nat
  entries : Array PreReadVal
  hSound : ∀ (j : Nat) (hj : j < entries.size) (hidx : lo + j < records.size),
    entries[j].Matches cx records[lo + j].1 records[lo + j].2

private structure PreReadTable (cx : Ctx .anon) (records : Array (Address × Ixon.Constant)) where
  entries : Array PreReadVal
  hSound : ∀ (k : Nat) (hk : k < records.size),
    match entries[k]? with
    | some v => v.Matches cx records[k].1 records[k].2
    | none => True

private def preReadSliceLoopIO (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant)) (lo hi : Nat) :
    (k : Nat) → (hk : lo ≤ k) →
    (lits : LitCache cx.blob) →
    (acc : Array PreReadVal) →
    (hSize : acc.size = k - lo) →
    (hAcc : ∀ (j : Nat) (hj : j < acc.size) (hidx : lo + j < records.size),
      acc[j].Matches cx records[lo + j].1 records[lo + j].2) →
    IO (PreReadSlice cx records × LitCache cx.blob)
  | k, hk, lits, acc, hSize, hAcc => do
    if hlt : k < hi then
      if hrec : k < records.size then
        let lits := LitCache.addConst cx.blob records[k].2 lits
        match preReadOne cx lits ic records[k].1 records[k].2 with
        | .readyEmpty hEq =>
          preReadSliceLoopIO cx ic records lo hi (k + 1) (by omega) lits
            (acc.push .readyEmpty) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq; rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using hEq
        | .readyNoop d hEq hNoop =>
          preReadSliceLoopIO cx ic records lo hi (k + 1) (by omega) lits
            (acc.push (.readyNoop d)) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq; rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using And.intro hEq hNoop
        | .readyDefnId d name height hEq hDefn =>
          preReadSliceLoopIO cx ic records lo hi (k + 1) (by omega) lits
            (acc.push (.readyDefnId d name height)) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq; rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using And.intro hEq hDefn
        | .ready r hEq =>
          preReadSliceLoopIO cx ic records lo hi (k + 1) (by omega) lits
            (acc.push (.ready r)) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq
                rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using hEq
        | .defn cv v kind safety hEq =>
          preReadSliceLoopIO cx ic records lo hi (k + 1) (by omega) lits
            (acc.push (.defn cv v kind safety)) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq
                rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using hEq
        | .defnFast cv v constRefs hEq =>
          preReadSliceLoopIO cx ic records lo hi (k + 1) (by omega) lits
            (acc.push (.defnFast cv v constRefs)) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq
                rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using hEq
        | .fallback =>
          preReadSliceLoopIO cx ic records lo hi (k + 1) (by omega) lits
            (acc.push .fallback) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq
                rw [Array.getElem_push_eq]
                trivial
      else return (⟨lo, acc, hAcc⟩, lits)
    else return (⟨lo, acc, hAcc⟩, lits)
termination_by k => hi - k

private def PreReadTable.appendSlice {cx : Ctx .anon} {records : Array (Address × Ixon.Constant)}
    (t : PreReadTable cx records) (s : PreReadSlice cx records)
    (hLo : s.lo = t.entries.size) : PreReadTable cx records :=
  ⟨t.entries ++ s.entries, fun k hk => by
    by_cases hlt : k < t.entries.size
    · have hget : (t.entries ++ s.entries)[k]? = t.entries[k]? := by
        rw [Array.getElem?_append_left hlt]
      rw [hget]
      exact t.hSound k hk
    · have hge : t.entries.size ≤ k := Nat.le_of_not_lt hlt
      have hget : (t.entries ++ s.entries)[k]? = s.entries[k - t.entries.size]? := by
        rw [Array.getElem?_append_right hge]
      rw [hget]
      by_cases hj : k - t.entries.size < s.entries.size
      · rw [Array.getElem?_eq_getElem hj]
        have hidx : s.lo + (k - t.entries.size) = k := by omega
        have hidx_lt : s.lo + (k - t.entries.size) < records.size := by omega
        have hs := s.hSound (k - t.entries.size) hj hidx_lt
        simpa [hidx] using hs
      · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hj)]
        trivial⟩

@[inline] private def appendDecls (out ds : Array (CDecl .anon)) : Array (CDecl .anon) :=
  if h : ds.size = 1 then out.push ds[0] else out ++ ds

private theorem appendDecls_eq (out ds : Array (CDecl .anon)) :
    appendDecls out ds = out ++ ds := by
  unfold appendDecls
  split
  · rename_i h
    cases ds with
    | mk l =>
      cases l with
      | nil => simp at h
      | cons x xs =>
        cases xs with
        | nil => simp
        | cons _ _ => simp at h
  · rfl

@[inline] private def commitFast (st : State .anon) (rd : Read .anon) : State .anon :=
  if rd.owners.isEmpty && rd.blocks.isEmpty && rd.generated == 0 && rd.projRewrites == 0 then
    if h : rd.decls.size = 1 then st.note rd.decls[0] else st.commit rd
  else st.commit rd

private theorem commitFast_eq (st : State .anon) (rd : Read .anon) :
    commitFast st rd = st.commit rd := by
  unfold commitFast
  split
  · rename_i hAll
    split
    · rename_i hSz
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hAll
      obtain ⟨⟨⟨hOw, hBl⟩, hGen⟩, hPr⟩ := hAll
      cases rd with
      | mk decls gen ow bl pr disp =>
        dsimp only at hOw hBl hGen hPr hSz ⊢
        subst hOw; subst hBl; subst hGen; subst hPr
        cases decls with
        | mk l =>
          cases l with
          | nil => simp at hSz
          | cons d ds =>
            cases ds with
            | nil =>
              unfold State.commit
              simp [Array.zipIdx]
            | cons _ _ => simp at hSz
    · rfl
  · rfl

/-- Tail-recursive commit loop consuming pre-read entries and proving exact
equality with `Ix.Kernel.Reader.readRecords`. -/
private def readRecordsCommitLoop (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant))
    (pre : Array PreReadVal)
    (hPre : ∀ (k : Nat) (hk : k < records.size),
      match pre[k]? with
      | some v => v.Matches cx records[k].1 records[k].2
      | none => True)
    (i : Nat) (seen : Std.HashSet Address)
    (st : State .anon) (out : Array (CDecl .anon)) :
    Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) :=
  if hlt : i < records.size then
    let (a, c) := records[i]
    if seen.contains a then
      .error (.malformed s!"duplicate record address {a}", i)
    else
      let seen := seen.insert a
      match pre[i]? with
      | some .readyEmpty =>
        readRecordsCommitLoop cx ic records pre hPre (i + 1) seen st out
      | some (.readyNoop d) =>
        readRecordsCommitLoop cx ic records pre hPre (i + 1) seen (st.note d) (out.push d)
      | some (.readyDefnId d _ _) =>
        readRecordsCommitLoop cx ic records pre hPre (i + 1) seen (st.note d) (out.push d)
      | some (.ready r) =>
        match r with
        | .ok rd =>
          readRecordsCommitLoop cx ic records pre hPre (i + 1) seen (commitFast st rd) (appendDecls out rd.decls)
        | .error e => .error (e, i)
      | some (.defn cv v kind safety) =>
        match lowerDefinition (cx.hint (.member a 0)) st (st.heights.getD · 0) cv v kind safety with
        | .ok (decl, rw) =>
          let rd : Read .anon := { decls := #[decl], projRewrites := if rw then 1 else 0 }
          readRecordsCommitLoop cx ic records pre hPre (i + 1) seen (st.commit rd) (out.push decl)
        | .error e => .error (e, i)
      | some (.defnFast cv v constRefs) =>
        let h := constRefs.foldl (fun acc n => Nat.max acc (st.heights.getD n 0)) 0 + 1
        let decl := Ix.Kernel.Declaration.defnDecl cv v (.regular h)
        let rd : Read .anon := { decls := #[decl] }
        readRecordsCommitLoop cx ic records pre hPre (i + 1) seen (st.commit rd) (out.push decl)
      | _ =>
        match readRecordWithIntern cx ic st a c with
        | .ok rd =>
          readRecordsCommitLoop cx ic records pre hPre (i + 1) seen (commitFast st rd) (appendDecls out rd.decls)
        | .error e => .error (e, i)
  else
    .ok (st, out)
termination_by records.size - i

private theorem readRecordsCommitLoop_eq (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant))
    (pre : Array PreReadVal)
    (hPre : ∀ (k : Nat) (hk : k < records.size),
      match pre[k]? with
      | some v => v.Matches cx records[k].1 records[k].2
      | none => True)
    (i : Nat) (hi : i ≤ records.size)
    (seen seenSpec : Std.HashSet Address)
    (hSeen : ∀ a, seen.contains a = seenSpec.contains a)
    (st : State .anon) (out : Array (CDecl .anon)) :
    readRecordsCommitLoop cx ic records pre hPre i seen st out =
      (do
        let mut seen := seenSpec
        let mut st := st
        let mut out := out
        for ((a, c), idx) in (records.zipIdx.toList.drop i) do
          if seen.contains a then throw (.malformed s!"duplicate record address {a}", idx)
          seen := seen.insert a
          match readRecord cx st a c with
          | .ok r =>
            st := st.commit r
            out := out ++ r.decls
          | .error e => throw (e, idx)
        return (st, out)) := by
  unfold readRecordsCommitLoop
  by_cases hlt : i < records.size
  · simp only [hlt, ↓reduceDIte]
    have hdrop : records.zipIdx.toList.drop i =
        ((records[i].1, records[i].2), i) :: records.zipIdx.toList.drop (i + 1) := by
      have hlen : i < records.zipIdx.toList.length := by simp [hlt]
      rw [List.drop_eq_getElem_cons hlen]
      simp
    rw [hdrop, List.forIn_cons]
    have hSC : seen.contains records[i].1 = seenSpec.contains records[i].1 := hSeen records[i].1
    have hSeen' : ∀ a, (seen.insert records[i].1).contains a = (seenSpec.insert records[i].1).contains a := by
      intro a
      simp only [Std.HashSet.contains_insert, hSeen a]
    by_cases hseen : seenSpec.contains records[i].1
    · simp [hSC, hseen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · simp only [hSC, hseen, Bool.false_eq_true, ↓reduceIte]
      have hp := hPre i hlt
      cases hpi : pre[i]? with
      | none =>
        dsimp only
        rw [readRecordWithIntern_eq]
        cases hrr : readRecord cx st records[i].1 records[i].2 with
        | error e => rfl
        | ok rd =>
          dsimp only
          rw [commitFast_eq, appendDecls_eq]
          exact readRecordsCommitLoop_eq cx ic records pre hPre (i + 1) hlt
            (seen.insert records[i].1) (seenSpec.insert records[i].1) hSeen'
            (st.commit rd) (out ++ rd.decls)
      | some entry =>
        cases entry with
        | readyEmpty =>
          rw [hpi] at hp
          have hr : readRecord cx st records[i].1 records[i].2 = .ok { decls := #[] } := hp st
          rw [hr]; dsimp only
          have hSt : st.commit { decls := #[] } = st := by
            unfold State.commit; simp [Array.zipIdx]
          have hOut : out ++ #[] = out := Array.append_empty
          rw [hSt, hOut]
          exact readRecordsCommitLoop_eq cx ic records pre hPre (i + 1) hlt
            (seen.insert records[i].1) (seenSpec.insert records[i].1) hSeen' st out
        | readyNoop d =>
          rw [hpi] at hp
          have hr : readRecord cx st records[i].1 records[i].2 = .ok { decls := #[d] } := hp.1 st
          rw [hr]; dsimp only
          have hSt : st.commit { decls := #[d] } = st.note d := by
            unfold State.commit; simp [Array.zipIdx]
          have hpush : out.push d = out ++ #[d] := by simp
          rw [hSt, hpush]
          exact readRecordsCommitLoop_eq cx ic records pre hPre (i + 1) hlt
            (seen.insert records[i].1) (seenSpec.insert records[i].1) hSeen' (st.note d) (out ++ #[d])
        | readyDefnId d _ _ =>
          rw [hpi] at hp
          have hr : readRecord cx st records[i].1 records[i].2 = .ok { decls := #[d] } := hp.1 st
          rw [hr]; dsimp only
          have hSt : st.commit { decls := #[d] } = st.note d := by
            unfold State.commit; simp [Array.zipIdx]
          have hpush : out.push d = out ++ #[d] := by simp
          rw [hSt, hpush]
          exact readRecordsCommitLoop_eq cx ic records pre hPre (i + 1) hlt
            (seen.insert records[i].1) (seenSpec.insert records[i].1) hSeen' (st.note d) (out ++ #[d])
        | fallback =>
          dsimp only
          rw [readRecordWithIntern_eq]
          cases hrr : readRecord cx st records[i].1 records[i].2 with
          | error e => rfl
          | ok rd =>
            dsimp only
            rw [commitFast_eq, appendDecls_eq]
            exact readRecordsCommitLoop_eq cx ic records pre hPre (i + 1) hlt
              (seen.insert records[i].1) (seenSpec.insert records[i].1) hSeen'
              (st.commit rd) (out ++ rd.decls)
        | ready r =>
          rw [hpi] at hp
          have hr : r = readRecord cx st records[i].1 records[i].2 := (hp st).symm
          rw [hr]
          cases hrr : readRecord cx st records[i].1 records[i].2 with
          | error e => rfl
          | ok rd =>
            dsimp only
            rw [commitFast_eq, appendDecls_eq]
            exact readRecordsCommitLoop_eq cx ic records pre hPre (i + 1) hlt
              (seen.insert records[i].1) (seenSpec.insert records[i].1) hSeen'
              (st.commit rd) (out ++ rd.decls)
        | defn cv v kind safety =>
          rw [hpi] at hp
          have hr := hp st
          dsimp only [PreReadVal.Matches] at hr ⊢
          rw [hr]
          cases hld : lowerDefinition (cx.hint (.member records[i].1 0)) st (st.heights.getD · 0)
              cv v kind safety with
          | error e => rfl
          | ok dr =>
            rcases dr with ⟨decl, rwFlag⟩
            simp only [bind, Except.bind, pure, Except.pure]
            have hpush : out.push decl = out ++ #[decl] := by simp
            rw [hpush]
            exact readRecordsCommitLoop_eq cx ic records pre hPre (i + 1) hlt
              (seen.insert records[i].1) (seenSpec.insert records[i].1) hSeen'
              (st.commit { decls := #[decl], projRewrites := if rwFlag then 1 else 0 })
              (out ++ #[decl])
        | defnFast cv v constRefs =>
          rw [hpi] at hp
          have hr := hp st
          dsimp only [PreReadVal.Matches] at hr ⊢
          rw [hr]
          dsimp only
          have hpush : out.push (Ix.Kernel.Declaration.defnDecl cv v
              (.regular (constRefs.foldl (fun acc n => Nat.max acc (st.heights.getD n 0)) 0 + 1))) =
              out ++ #[Ix.Kernel.Declaration.defnDecl cv v
              (.regular (constRefs.foldl (fun acc n => Nat.max acc (st.heights.getD n 0)) 0 + 1))] := by simp
          rw [hpush]
          exact readRecordsCommitLoop_eq cx ic records pre hPre (i + 1) hlt
            (seen.insert records[i].1) (seenSpec.insert records[i].1) hSeen'
            (st.commit { decls := #[Ix.Kernel.Declaration.defnDecl cv v
              (.regular (constRefs.foldl (fun acc n => Nat.max acc (st.heights.getD n 0)) 0 + 1))] })
            (out ++ #[Ix.Kernel.Declaration.defnDecl cv v
              (.regular (constRefs.foldl (fun acc n => Nat.max acc (st.heights.getD n 0)) 0 + 1))])
  · simp only [hlt, ↓reduceDIte]
    have hdrop : records.zipIdx.toList.drop i = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop]
    rfl
termination_by records.size - i

private theorem readRecordsCommitLoop_zero_eq (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant))
    (pre : Array PreReadVal)
    (hPre : ∀ (k : Nat) (hk : k < records.size),
      match pre[k]? with
      | some v => v.Matches cx records[k].1 records[k].2
      | none => True)
    (st : State .anon) :
    readRecordsCommitLoop cx ic records pre hPre 0
      (Std.HashSet.emptyWithCapacity records.size) st (Array.emptyWithCapacity records.size) =
      readRecords cx st records := by
  have hSeen : ∀ a : Address, (Std.HashSet.emptyWithCapacity records.size).contains a =
      ({} : Std.HashSet Address).contains a := by
    intro a; simp
  have hOut : (Array.emptyWithCapacity records.size : Array (CDecl .anon)) = #[] := rfl
  rw [hOut, readRecordsCommitLoop_eq cx ic records pre hPre 0 (Nat.zero_le _)
    (Std.HashSet.emptyWithCapacity records.size) {} hSeen st #[]]
  unfold readRecords
  simp only [List.drop_zero, Array.forIn_toList]
  congr 1; congr 1; funext x __s
  by_cases hs : __s.1.contains x.1.1
  · simp [hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    cases readRecord cx __s.2.1 x.1.1 x.1.2 <;> rfl

/-- Zero-HashSet tail-recursive commit loop when `(records.toList.map Prod.fst).Nodup`
is already established (e.g. from `materializeOrder_sound` + `partitionTier_fst_nodup`),
eliminating 100k `Std.HashSet Address` lookups, inserts, and bucket allocations. -/
private def readRecordsCommitLoopNoSeen (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant))
    (pre : Array PreReadVal)
    (hPre : ∀ (k : Nat) (hk : k < records.size),
      match pre[k]? with
      | some v => v.Matches cx records[k].1 records[k].2
      | none => True)
    (i : Nat) (st : State .anon) (out : Array (CDecl .anon)) :
    Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) :=
  if hlt : i < records.size then
    let (a, c) := records[i]
    match pre[i]? with
    | some .readyEmpty =>
      readRecordsCommitLoopNoSeen cx ic records pre hPre (i + 1) st out
    | some (.readyNoop d) =>
      readRecordsCommitLoopNoSeen cx ic records pre hPre (i + 1) (st.note d) (out.push d)
    | some (.readyDefnId d _ _) =>
      readRecordsCommitLoopNoSeen cx ic records pre hPre (i + 1) (st.note d) (out.push d)
    | some (.ready r) =>
      match r with
      | .ok rd =>
        readRecordsCommitLoopNoSeen cx ic records pre hPre (i + 1) (commitFast st rd) (appendDecls out rd.decls)
      | .error e => .error (e, i)
    | some (.defn cv v kind safety) =>
      match lowerDefinition (cx.hint (.member a 0)) st (st.heights.getD · 0) cv v kind safety with
      | .ok (decl, rw) =>
        let rd : Read .anon := { decls := #[decl], projRewrites := if rw then 1 else 0 }
        readRecordsCommitLoopNoSeen cx ic records pre hPre (i + 1) (st.commit rd) (out.push decl)
      | .error e => .error (e, i)
    | some (.defnFast cv v constRefs) =>
      let h := constRefs.foldl (fun acc n => Nat.max acc (st.heights.getD n 0)) 0 + 1
      let decl := Ix.Kernel.Declaration.defnDecl cv v (.regular h)
      let rd : Read .anon := { decls := #[decl] }
      readRecordsCommitLoopNoSeen cx ic records pre hPre (i + 1) (st.commit rd) (out.push decl)
    | _ =>
      match readRecordWithIntern cx ic st a c with
      | .ok rd =>
        readRecordsCommitLoopNoSeen cx ic records pre hPre (i + 1) (commitFast st rd) (appendDecls out rd.decls)
      | .error e => .error (e, i)
  else
    .ok (st, out)
termination_by records.size - i

private theorem readRecordsCommitLoopNoSeen_eq (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant))
    (pre : Array PreReadVal)
    (hPre : ∀ (k : Nat) (hk : k < records.size),
      match pre[k]? with
      | some v => v.Matches cx records[k].1 records[k].2
      | none => True)
    (i : Nat) (hi : i ≤ records.size)
    (seenSpec : Std.HashSet Address)
    (hSeenSpec : ∀ (k : Nat) (hk : k < records.size), i ≤ k → seenSpec.contains records[k].1 = false)
    (hNodup : ((records.toList.drop i).map Prod.fst).Nodup)
    (st : State .anon) (out : Array (CDecl .anon)) :
    readRecordsCommitLoopNoSeen cx ic records pre hPre i st out =
      (do
        let mut seen := seenSpec
        let mut st := st
        let mut out := out
        for ((a, c), idx) in (records.zipIdx.toList.drop i) do
          if seen.contains a then throw (.malformed s!"duplicate record address {a}", idx)
          seen := seen.insert a
          match readRecord cx st a c with
          | .ok r =>
            st := st.commit r
            out := out ++ r.decls
          | .error e => throw (e, idx)
        return (st, out)) := by
  unfold readRecordsCommitLoopNoSeen
  by_cases hlt : i < records.size
  · simp only [hlt, ↓reduceDIte]
    have hdrop : records.zipIdx.toList.drop i =
        ((records[i].1, records[i].2), i) :: records.zipIdx.toList.drop (i + 1) := by
      have hlen : i < records.zipIdx.toList.length := by simp [hlt]
      rw [List.drop_eq_getElem_cons hlen]
      simp
    rw [hdrop, List.forIn_cons]
    have hseen : seenSpec.contains records[i].1 = false := hSeenSpec i hlt (Nat.le_refl _)
    simp only [hseen, Bool.false_eq_true, ↓reduceIte]
    have hdropRec : records.toList.drop i = records[i] :: records.toList.drop (i + 1) := by
      have hlen : i < records.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hlen]; rfl
    rw [hdropRec, List.map_cons, List.nodup_cons] at hNodup
    obtain ⟨hNotInTail, hNodup'⟩ := hNodup
    have hSeenSpec' : ∀ (k : Nat) (hk : k < records.size), i + 1 ≤ k →
        (seenSpec.insert records[i].1).contains records[k].1 = false := by
      intro k hk hik
      rw [Std.HashSet.contains_insert, hSeenSpec k hk (by omega), Bool.or_false]
      apply beq_false_of_ne
      intro heq
      apply hNotInTail
      rw [heq]
      have hmem : records[k] ∈ records.toList.drop (i + 1) := by
        have hk' : k - (i + 1) < (records.toList.drop (i + 1)).length := by simp; omega
        have hget : (records.toList.drop (i + 1))[k - (i + 1)] = records[k] := by
          simp only [List.getElem_drop]
          have hidx : i + 1 + (k - (i + 1)) = k := by omega
          simp [hidx]
        rw [← hget]
        exact List.getElem_mem hk'
      exact List.mem_map.mpr ⟨records[k], hmem, rfl⟩
    have hp := hPre i hlt
    cases hpi : pre[i]? with
    | none =>
      dsimp only
      rw [readRecordWithIntern_eq]
      cases hrr : readRecord cx st records[i].1 records[i].2 with
      | error e => rfl
      | ok rd =>
        dsimp only
        rw [commitFast_eq, appendDecls_eq]
        exact readRecordsCommitLoopNoSeen_eq cx ic records pre hPre (i + 1) hlt
          (seenSpec.insert records[i].1) hSeenSpec' hNodup' (st.commit rd) (out ++ rd.decls)
    | some entry =>
      cases entry with
      | readyEmpty =>
        rw [hpi] at hp
        have hr : readRecord cx st records[i].1 records[i].2 = .ok { decls := #[] } := hp st
        rw [hr]; dsimp only
        have hSt : st.commit { decls := #[] } = st := by
          unfold State.commit; simp [Array.zipIdx]
        have hOut : out ++ #[] = out := Array.append_empty
        rw [hSt, hOut]
        exact readRecordsCommitLoopNoSeen_eq cx ic records pre hPre (i + 1) hlt
          (seenSpec.insert records[i].1) hSeenSpec' hNodup' st out
      | readyNoop d =>
        rw [hpi] at hp
        have hr : readRecord cx st records[i].1 records[i].2 = .ok { decls := #[d] } := hp.1 st
        rw [hr]; dsimp only
        have hSt : st.commit { decls := #[d] } = st.note d := by
          unfold State.commit; simp [Array.zipIdx]
        have hpush : out.push d = out ++ #[d] := by simp
        rw [hSt, hpush]
        exact readRecordsCommitLoopNoSeen_eq cx ic records pre hPre (i + 1) hlt
          (seenSpec.insert records[i].1) hSeenSpec' hNodup' (st.note d) (out ++ #[d])
      | readyDefnId d _ _ =>
        rw [hpi] at hp
        have hr : readRecord cx st records[i].1 records[i].2 = .ok { decls := #[d] } := hp.1 st
        rw [hr]; dsimp only
        have hSt : st.commit { decls := #[d] } = st.note d := by
          unfold State.commit; simp [Array.zipIdx]
        have hpush : out.push d = out ++ #[d] := by simp
        rw [hSt, hpush]
        exact readRecordsCommitLoopNoSeen_eq cx ic records pre hPre (i + 1) hlt
          (seenSpec.insert records[i].1) hSeenSpec' hNodup' (st.note d) (out ++ #[d])
      | fallback =>
        dsimp only
        rw [readRecordWithIntern_eq]
        cases hrr : readRecord cx st records[i].1 records[i].2 with
        | error e => rfl
        | ok rd =>
          dsimp only
          rw [commitFast_eq, appendDecls_eq]
          exact readRecordsCommitLoopNoSeen_eq cx ic records pre hPre (i + 1) hlt
            (seenSpec.insert records[i].1) hSeenSpec' hNodup' (st.commit rd) (out ++ rd.decls)
      | ready r =>
        rw [hpi] at hp
        have hr : r = readRecord cx st records[i].1 records[i].2 := (hp st).symm
        rw [hr]
        cases hrr : readRecord cx st records[i].1 records[i].2 with
        | error e => rfl
        | ok rd =>
          dsimp only
          rw [commitFast_eq, appendDecls_eq]
          exact readRecordsCommitLoopNoSeen_eq cx ic records pre hPre (i + 1) hlt
            (seenSpec.insert records[i].1) hSeenSpec' hNodup' (st.commit rd) (out ++ rd.decls)
      | defn cv v kind safety =>
        rw [hpi] at hp
        have hr := hp st
        dsimp only [PreReadVal.Matches] at hr ⊢
        rw [hr]
        cases hld : lowerDefinition (cx.hint (.member records[i].1 0)) st (st.heights.getD · 0)
            cv v kind safety with
        | error e => rfl
        | ok dr =>
          rcases dr with ⟨decl, rwFlag⟩
          simp only [bind, Except.bind, pure, Except.pure]
          have hpush : out.push decl = out ++ #[decl] := by simp
          rw [hpush]
          exact readRecordsCommitLoopNoSeen_eq cx ic records pre hPre (i + 1) hlt
            (seenSpec.insert records[i].1) hSeenSpec' hNodup'
            (st.commit { decls := #[decl], projRewrites := if rwFlag then 1 else 0 })
            (out ++ #[decl])
      | defnFast cv v constRefs =>
        rw [hpi] at hp
        have hr := hp st
        dsimp only [PreReadVal.Matches] at hr ⊢
        rw [hr]
        dsimp only
        have hpush : out.push (Ix.Kernel.Declaration.defnDecl cv v
            (.regular (constRefs.foldl (fun acc n => Nat.max acc (st.heights.getD n 0)) 0 + 1))) =
            out ++ #[Ix.Kernel.Declaration.defnDecl cv v
            (.regular (constRefs.foldl (fun acc n => Nat.max acc (st.heights.getD n 0)) 0 + 1))] := by simp
        rw [hpush]
        exact readRecordsCommitLoopNoSeen_eq cx ic records pre hPre (i + 1) hlt
          (seenSpec.insert records[i].1) hSeenSpec' hNodup'
          (st.commit { decls := #[Ix.Kernel.Declaration.defnDecl cv v
            (.regular (constRefs.foldl (fun acc n => Nat.max acc (st.heights.getD n 0)) 0 + 1))] })
          (out ++ #[Ix.Kernel.Declaration.defnDecl cv v
            (.regular (constRefs.foldl (fun acc n => Nat.max acc (st.heights.getD n 0)) 0 + 1))])
  · simp only [hlt, ↓reduceDIte]
    have hdrop : records.zipIdx.toList.drop i = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop]
    rfl
termination_by records.size - i

private theorem readRecordsCommitLoopNoSeen_zero_eq (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant))
    (pre : Array PreReadVal)
    (hPre : ∀ (k : Nat) (hk : k < records.size),
      match pre[k]? with
      | some v => v.Matches cx records[k].1 records[k].2
      | none => True)
    (hNodup : (records.toList.map Prod.fst).Nodup)
    (st : State .anon) :
    readRecordsCommitLoopNoSeen cx ic records pre hPre 0 st (Array.emptyWithCapacity records.size) =
      readRecords cx st records := by
  have hOut : (Array.emptyWithCapacity records.size : Array (CDecl .anon)) = #[] := rfl
  rw [hOut, readRecordsCommitLoopNoSeen_eq cx ic records pre hPre 0 (Nat.zero_le _) {}
    (fun _ _ _ => by simp) (by simpa using hNodup) st #[]]
  unfold readRecords
  simp only [List.drop_zero, Array.forIn_toList]
  congr 1; congr 1; funext x __s
  by_cases hs : __s.1.contains x.1.1
  · simp [hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    cases readRecord cx __s.2.1 x.1.1 x.1.2 <;> rfl

private theorem partitionTier_sublist_loop (owners : Std.HashSet Address) :
    ∀ (xs : List ((Address × Ixon.Constant) × Nat))
      (log : Array (Address × Ixon.Constant)) (tier : Array (Nat × Address × Ixon.Constant)),
      ((forIn (m := Id) xs (log, tier) fun ((a, c), i) (logical, tier) =>
          let isTier := isTierInfo c.info || match c.info with
            | .dPrj p => owners.contains p.block
            | _ => false
          if isTier then ForInStep.yield (logical, tier.push (i, a, c))
          else ForInStep.yield (logical.push (a, c), tier)).1.toList).Sublist
        (log.toList ++ xs.map Prod.fst)
  | [], log, _ => by
    rw [List.forIn_nil]
    simp [pure]
  | ((a, c), i) :: rest, log, tier => by
    have hstep := partitionTier_sublist_loop owners rest
    rw [List.forIn_cons]
    dsimp only [bind, pure, Id.run]
    by_cases ht : (isTierInfo c.info || match c.info with | .dPrj p => owners.contains p.block | _ => false) = true
    · simp only [ht, ↓reduceIte]
      have hs := hstep log (tier.push (i, a, c))
      simp only [List.map_cons]
      exact hs.trans (List.Sublist.append_left (List.sublist_cons_self _ _) _)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have hs := hstep (log.push (a, c)) tier
      simpa [Array.toList_push, List.append_assoc] using hs

private theorem map_fst_zipIdx_aux {α : Type} :
    ∀ (xs : List α) (n : Nat), (xs.zipIdx n).map Prod.fst = xs
  | [], _ => rfl
  | _ :: rest, n => by simp [List.zipIdx, map_fst_zipIdx_aux rest (n + 1)]

private theorem partitionTier_perm_loop (owners : Std.HashSet Address) :
    ∀ (xs : List ((Address × Ixon.Constant) × Nat))
      (log : Array (Address × Ixon.Constant)) (tier : Array (Nat × Address × Ixon.Constant)),
      let res := forIn (m := Id) xs (log, tier) fun ((a, c), i) (logical, tier) =>
        let isTier := isTierInfo c.info || match c.info with
          | .dPrj p => owners.contains p.block
          | _ => false
        if isTier then ForInStep.yield (logical, tier.push (i, a, c))
        else ForInStep.yield (logical.push (a, c), tier)
      (res.1.toList ++ res.2.toList.map Prod.snd).Perm
        (log.toList ++ tier.toList.map Prod.snd ++ xs.map Prod.fst)
  | [], log, tier => by
    rw [List.forIn_nil]
    simp [pure]
  | ((a, c), i) :: rest, log, tier => by
    have hstep := partitionTier_perm_loop owners rest
    rw [List.forIn_cons]
    dsimp only [bind, pure, Id.run]
    by_cases ht : (isTierInfo c.info || match c.info with | .dPrj p => owners.contains p.block | _ => false) = true
    · simp only [ht, ↓reduceIte]
      have h1 := hstep log (tier.push (i, a, c))
      dsimp only at h1
      refine h1.trans ?_
      simp only [Array.toList_push, List.map_append, List.map_cons]
      simp [List.append_assoc]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have h1 := hstep (log.push (a, c)) tier
      dsimp only at h1
      refine h1.trans ?_
      simp only [Array.toList_push, List.map_cons]
      have h2 : ([(a, c)] ++ tier.toList.map Prod.snd).Perm (tier.toList.map Prod.snd ++ [(a, c)]) :=
        List.perm_append_comm
      have h3 := List.Perm.append_right (rest.map Prod.fst) (List.Perm.append_left log.toList h2)
      simpa [List.append_assoc] using h3

private theorem partitionTier_perm (xs : List (Address × Ixon.Constant)) :
    ((partitionTier xs).1 ++ (partitionTier xs).2.toList.map Prod.snd).Perm xs := by
  unfold partitionTier
  dsimp only [Id.run, bind, pure]
  generalize (forIn (m := Id) xs ({} : Std.HashSet Address) _) = owners
  have hp := partitionTier_perm_loop owners xs.zipIdx #[] #[]
  rw [Array.toList_empty, List.map_nil, List.nil_append, List.nil_append, map_fst_zipIdx_aux] at hp
  exact hp

private theorem partitionTier_fst_nodup {xs : List (Address × Ixon.Constant)}
    (h : (xs.map Prod.fst).Nodup) :
    ((partitionTier xs).1.map Prod.fst).Nodup := by
  have hSub : (partitionTier xs).1.Sublist xs := by
    unfold partitionTier
    dsimp only [Id.run, bind, pure]
    generalize (forIn (m := Id) xs ({} : Std.HashSet Address) _) = owners
    have hs := partitionTier_sublist_loop owners xs.zipIdx #[] #[]
    rw [Array.toList_empty, List.nil_append, map_fst_zipIdx_aux] at hs
    exact hs
  exact h.sublist (hSub.map Prod.fst)

private def preReadWorkerLoopIO (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant)) (chunkSize : Nat)
    (nextRef : IO.Ref Nat) (persist : Bool) :
    Nat → LitCache cx.blob → Array (PreReadSlice cx records) →
    IO (Array (PreReadSlice cx records))
  | 0, _, acc => pure acc
  | fuel + 1, lits, acc => do
    let total := records.size
    let (lo, hi) ← nextRef.modifyGet fun cur =>
      if cur ≥ total then ((total, total), total)
      else
        let hi := Nat.min total (cur + chunkSize)
        ((cur, hi), hi)
    if lo < hi then
      let (sl, lits') ← preReadSliceLoopIO cx ic records lo hi lo (Nat.le_refl _) lits
        (Array.emptyWithCapacity (hi - lo)) (by simp) (fun _ h => nomatch h)
      -- Every `CDecl` / `Read` / `Expr` in `sl` is freshly built on this worker
      -- thread (plus references to already-persistent `cx`/`ic`/`records` and
      -- thread-private `lits'`), so marking `sl` persistent here in parallel is
      -- data-race free, eliminates `lean_mark_mt` on task return, and eliminates
      -- serial `markPersistentAny ds` in Phase A!
      if persist then
        markPersistentAny sl
      preReadWorkerLoopIO cx ic records chunkSize nextRef persist fuel lits' (acc.push sl)
    else
      pure acc

/-- Parallel `readRecords`: pre-reads all stateless records across `workers`
dedicated work-stealing tasks (reusing warm per-worker `LitCache`s) with `cx`
and `ic` marked persistent single-threaded before spawning workers (zero
concurrent `markPersistent` calls inside worker threads), then commits in exact
record order, returning an erased proof of exact equality with
`Ix.Kernel.Reader.readRecords`. -/
def readRecordsParIO (cx : Ctx .anon) (st : State .anon)
    (records : Array (Address × Ixon.Constant)) (workers : Nat) (persist : Bool)
    (phaseLog : Bool := false)
    (hNodup? : Option (PLift (records.toList.map Prod.fst).Nodup) := none) :
    IO { res : Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) //
      res = readRecords cx st records } := do
  let maxTasks := Nat.max 1 workers
  if maxTasks == 1 || records.size ≤ 256 then
    let res := readRecords cx st records
    return ⟨res, rfl⟩
  let t0 ← IO.monoMsNow
  let ic := InternCache.seedRoles .anon
  if persist then
    markPersistentAny cx
    markPersistentAny records
    markPersistentAny ic
  let t1 ← IO.monoMsNow
  let nextRef ← IO.mkRef 0
  let targetChunks := maxTasks * 16
  let chunkSize := Nat.max 32 (Nat.min 64 ((records.size + targetChunks - 1) / targetChunks))
  let fuel := (records.size + chunkSize - 1) / chunkSize + 2
  let mut tasks := Array.emptyWithCapacity maxTasks
  for _ in [0:maxTasks] do
    let t ← IO.asTask (prio := .default) do
      let tw0 ← IO.monoMsNow
      let arr ← preReadWorkerLoopIO cx ic records chunkSize nextRef persist fuel {} #[]
      pure (arr, tw0, (← IO.monoMsNow) - tw0)
    tasks := tasks.push t
  let tSpawn ← IO.monoMsNow
  let mut slices : Array (PreReadSlice cx records) := Array.emptyWithCapacity (targetChunks + 4)
  let mut minW := 1000000000
  let mut maxW := 0
  let mut maxStartDelay := 0
  for t in tasks do
    let (arr, tw0, dur) ← IO.ofExcept (← IO.wait t)
    if dur < minW then minW := dur
    if dur > maxW then maxW := dur
    if tw0 > t1 then
      let d := tw0 - t1
      if d > maxStartDelay then maxStartDelay := d
    for s in arr do
      slices := slices.push s
  let tWait ← IO.monoMsNow
  slices := slices.qsort fun a b => a.lo < b.lo
  let mut tbl : PreReadTable cx records := ⟨Array.emptyWithCapacity records.size, fun _ _ => by simp⟩
  for s in slices do
    if hLo : s.lo = tbl.entries.size then
      tbl := tbl.appendSlice s hLo
  let t2 ← IO.monoMsNow
  let ⟨res, hRes⟩ : { r : Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) //
      r = readRecords cx st records } :=
    match hNodup? with
    | some ⟨hnd⟩ =>
      ⟨readRecordsCommitLoopNoSeen cx ic records tbl.entries tbl.hSound 0 st
         (Array.emptyWithCapacity records.size),
       readRecordsCommitLoopNoSeen_zero_eq cx ic records tbl.entries tbl.hSound hnd st⟩
    | none =>
      ⟨readRecordsCommitLoop cx ic records tbl.entries tbl.hSound 0
         (Std.HashSet.emptyWithCapacity records.size) st (Array.emptyWithCapacity records.size),
       readRecordsCommitLoop_zero_eq cx ic records tbl.entries tbl.hSound st⟩
  let t3 ← IO.monoMsNow
  if phaseLog then
    IO.eprintln s!"[whole-fast]   readRecords: markP={t1 - t0}ms spawn={tSpawn - t1}ms wait={tWait - tSpawn}ms(w={minW}..{maxW}ms startDelay={maxStartDelay}ms) merge={t2 - tWait}ms commit={t3 - t2}ms"
  return ⟨res, hRes⟩

/-- Split `keysOf` into two independent `HashMap` folds so `byAddress` and
`address` build concurrently while remaining bit-for-bit identical to `keysOf`. -/
private def keysByAddressFold (store : Store) (roles : Bindings .anon)
    (records : Array (Address × Ixon.Constant)) : Std.HashMap Address (CName .anon) :=
  records.foldl (init := {}) fun mp (a, _) =>
    match keyOfAddress store roles a with
    | some key => if mp.contains a then mp else mp.insert a key
    | none => mp

private def keysAddressFold (store : Store)
    (records : Array (Address × Ixon.Constant)) : Std.HashMap (ConstRef Address) Address :=
  records.foldl (init := {}) fun mp (a, _) =>
    match resolve store a with
    | some r => if mp.contains r then mp else mp.insert r a
    | none => mp

private def keysOfStep (store : Store) (roles : Bindings .anon)
    (k : Keys .anon store roles) (p : Address × Ixon.Constant) : Keys .anon store roles :=
  let (a, _) := p
  let k := match h : resolve store a with
    | some r => k.withAddress r a h
    | none => k
  match h : keyOfAddress store roles a with
  | some key => k.withKey a key h
  | none => k

private theorem withKey_byAddress (k : Keys .anon store roles) (a : Address) (key : CName .anon)
    (h : keyOfAddress store roles a = some key) :
    (k.withKey a key h).byAddress =
      if k.byAddress.contains a then k.byAddress else k.byAddress.insert a key := by
  unfold Keys.withKey; split <;> rfl

private theorem withKey_address (k : Keys .anon store roles) (a : Address) (key : CName .anon)
    (h : keyOfAddress store roles a = some key) :
    (k.withKey a key h).address = k.address := by
  unfold Keys.withKey; split <;> rfl

private theorem withAddress_byAddress (k : Keys .anon store roles) (r : ConstRef Address)
    (a : Address) (h : resolve store a = some r) :
    (k.withAddress r a h).byAddress = k.byAddress := by
  unfold Keys.withAddress; split <;> rfl

private theorem withAddress_address (k : Keys .anon store roles) (r : ConstRef Address)
    (a : Address) (h : resolve store a = some r) :
    (k.withAddress r a h).address =
      if k.address.contains r then k.address else k.address.insert r a := by
  unfold Keys.withAddress; split <;> rfl

private theorem keysOfStep_byAddress (store : Store) (roles : Bindings .anon)
    (k : Keys .anon store roles) (p : Address × Ixon.Constant) :
    (keysOfStep store roles k p).byAddress =
      match keyOfAddress store roles p.1 with
      | some key => if k.byAddress.contains p.1 then k.byAddress else k.byAddress.insert p.1 key
      | none => k.byAddress := by
  rcases p with ⟨a, _⟩
  unfold keysOfStep
  dsimp only
  have h1 :
      (match h : resolve store a with
       | some r => k.withAddress r a h
       | none => k).byAddress = k.byAddress := by
    split
    · exact withAddress_byAddress ..
    · rfl
  split
  · next key hk =>
    rw [withKey_byAddress, h1, hk]
  · next hk =>
    rw [h1, hk]

private theorem keysOfStep_address (store : Store) (roles : Bindings .anon)
    (k : Keys .anon store roles) (p : Address × Ixon.Constant) :
    (keysOfStep store roles k p).address =
      match resolve store p.1 with
      | some r => if k.address.contains r then k.address else k.address.insert r p.1
      | none => k.address := by
  rcases p with ⟨a, _⟩
  unfold keysOfStep
  dsimp only
  have h1 :
      (match h : resolve store a with
       | some r => k.withAddress r a h
       | none => k).address =
      match resolve store a with
      | some r => if k.address.contains r then k.address else k.address.insert r a
      | none => k.address := by
    split
    · next r hr => rw [withAddress_address, hr]
    · next hr => rw [hr]
  split
  · rw [withKey_address]; exact h1
  · exact h1

private theorem keysOf_fields_list (store : Store) (roles : Bindings .anon) :
    ∀ (xs : List (Address × Ixon.Constant)) (k : Keys .anon store roles)
      (byA : Std.HashMap Address (CName .anon))
      (addr : Std.HashMap (ConstRef Address) Address),
      k.byAddress = byA → k.address = addr →
      (xs.foldl (keysOfStep store roles) k).byAddress =
      xs.foldl (init := byA) (fun mp (a, _) =>
        match keyOfAddress store roles a with
        | some key => if mp.contains a then mp else mp.insert a key
        | none => mp) ∧
      (xs.foldl (keysOfStep store roles) k).address =
      xs.foldl (init := addr) (fun mp (a, _) =>
        match resolve store a with
        | some r => if mp.contains r then mp else mp.insert r a
        | none => mp)
  | [], _, _, _, h1, h2 => ⟨h1, h2⟩
  | (a, c) :: xs, k, byA, addr, h1, h2 => by
    dsimp only [List.foldl]
    exact keysOf_fields_list store roles xs (keysOfStep store roles k (a, c)) _ _
      (by rw [keysOfStep_byAddress, h1])
      (by rw [keysOfStep_address, h2])

private theorem keysOf_fields (store : Store) (roles : Bindings .anon)
    (records : Array (Address × Ixon.Constant)) :
    (keysOf store roles records).byAddress = keysByAddressFold store roles records ∧
    (keysOf store roles records).address = keysAddressFold store records := by
  have hStep : keysOf store roles records = records.foldl (keysOfStep store roles) {} := by
    unfold keysOf; congr 1; funext k ⟨a, c⟩
    have hExt : ∀ {k₁ k₂ : Keys .anon store roles},
        k₁.byAddress = k₂.byAddress → k₁.address = k₂.address → k₁ = k₂ := by
      intro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
    apply hExt
    · rw [keysOfStep_byAddress]; dsimp only
      split
      · next key hk =>
        rw [withKey_byAddress, hk]
        split <;> simp [withAddress_byAddress]
      · next hk =>
        rw [hk]; split <;> simp [withAddress_byAddress]
    · rw [keysOfStep_address]; dsimp only
      split
      · rw [withKey_address]
        split
        · next r hr => rw [withAddress_address, hr]
        · next hr => rw [hr]
      · split
        · next r hr => rw [withAddress_address, hr]
        · next hr => rw [hr]
  rw [hStep]
  unfold keysByAddressFold keysAddressFold
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList]
  exact keysOf_fields_list store roles records.toList {} {} {} rfl rfl

private def indexedRecordsWith (store : Store) (known : Std.HashSet Address)
    (records fallback : Array (Address × Ixon.Constant)) : Array (Address × Ixon.Constant) :=
  records.filter (fun (a, c) => inputIndexed store known fallback a c) ++
    fallback.filter fun (a, c) => !known.contains a && fallbackIndexed store known a c

/-! ## Context Equivalence, Pre-Sized `streamContextParCoreIO`, and Slim `readRecordsSlimParIO` -/

/-- Context equivalence ignoring `index` and `hint` (sufficient for `readTier`
and all expression/key reading). Relaxes `keys.address` to `addressOf` and
`keys.byAddress` to `memberKeyAt` so singletons need not be inserted into
either map (`singletonAt` and `byAddress_sound` resolve them in O(1)). -/
private structure TierCtxEquiv (cx₁ cx₂ : Ctx .anon) : Prop where
  store : cx₁.store = cx₂.store
  blob : cx₁.blob = cx₂.blob
  roles : cx₁.roles = cx₂.roles
  reconstruct : cx₁.reconstruct = cx₂.reconstruct
  memberKeyAt : ∀ (a : Address),
    cx₁.keys.byAddress[a]?.getD (Key.id a) = cx₂.keys.byAddress[a]?.getD (Key.id a)
  addressOf : ∀ (r : ConstRef Address), cx₁.addressOf r = cx₂.addressOf r

/-- Full reader-context equivalence allowing different `HashMap` bucket capacities,
non-trivial-only `keys.byAddress`, and projections-only `keys.address`. -/
private structure CtxEquiv (cx₁ cx₂ : Ctx .anon) : Prop extends TierCtxEquiv cx₁ cx₂ where
  index : cx₁.index = cx₂.index
  hint : cx₁.hint = cx₂.hint

private theorem CtxEquiv.refl (cx : Ctx .anon) : CtxEquiv cx cx :=
  { store := rfl, blob := rfl, roles := rfl, reconstruct := rfl,
    memberKeyAt := fun _ => rfl, addressOf := fun _ => rfl, index := rfl, hint := rfl }

private theorem TierCtxEquiv.keyAt {cx₁ cx₂ : Ctx .anon} (h : TierCtxEquiv cx₁ cx₂) (a : Address) :
    cx₁.keyAt a = cx₂.keyAt a := by
  have hOne : ∀ (cx : Ctx .anon),
      cx.keyAt a = match keyOfAddress cx.store cx.roles a with
        | some k => .ok k
        | none => malformed s!"reference {a} is missing or has invalid ownership" := by
    intro cx
    unfold Ctx.keyAt
    cases hby : cx.keys.byAddress[a]? with
    | some k =>
      have hk := cx.keys.byAddress_sound a k hby
      rw [hk]; rfl
    | none =>
      unfold keyOfAddress
      cases hres : resolve cx.store a with
      | none => rfl
      | some r =>
        dsimp only [bind, Option.bind]
        cases hrn : cx.roles.names[r]? with
        | some k => rfl
        | none => rfl
  rw [hOne cx₁, hOne cx₂, h.store, h.roles]

private theorem TierCtxEquiv.memberKey {cx₁ cx₂ : Ctx .anon} (h : TierCtxEquiv cx₁ cx₂)
    (r : ConstRef Address) : cx₁.memberKey r = cx₂.memberKey r := by
  unfold Ctx.memberKey
  have hR : cx₁.roles.names[r]? = cx₂.roles.names[r]? := by rw [h.roles]
  rw [hR, h.addressOf]
  cases cx₂.roles.names[r]? with
  | some _ => rfl
  | none =>
    simp only [bind, Except.bind]
    cases cx₂.addressOf r with
    | error _ => rfl
    | ok a =>
      have hma := h.memberKeyAt a
      cases h1 : cx₁.keys.byAddress[a]? <;> cases h2 : cx₂.keys.byAddress[a]? <;>
        simp_all [Mode.addressId?]

private theorem TierCtxEquiv.memberKey_fn {cx₁ cx₂ : Ctx .anon} (h : TierCtxEquiv cx₁ cx₂) :
    cx₁.memberKey = cx₂.memberKey :=
  funext h.memberKey

private theorem TierCtxEquiv.convExpr {cx₁ cx₂ : Ctx .anon} (h : TierCtxEquiv cx₁ cx₂)
    (src : Ixon.Constant) (univs : Array CLevel) (self : Nat → Option (ReadM (CName .anon)))
    (tbl : Array (ReadM (CExpr .anon))) (x : Ixon.Expr) :
    Ix.Kernel.Reader.convExpr ⟨cx₁, src, univs, self⟩ tbl x =
    Ix.Kernel.Reader.convExpr ⟨cx₂, src, univs, self⟩ tbl x := by
  induction x with
  | var _ | sort _ | recur _ _ | share _ => rfl
  | ref i us =>
    have hLev : ECx.levels ⟨cx₁, src, univs, self⟩ us = ECx.levels ⟨cx₂, src, univs, self⟩ us := rfl
    simp only [Ix.Kernel.Reader.convExpr, ECx.keyAt, h.keyAt, hLev]
  | prj i field v ih =>
    simp only [Ix.Kernel.Reader.convExpr, ECx.keyAt, h.keyAt, ih]
  | str i =>
    simp only [Ix.Kernel.Reader.convExpr, ECx.blobAt, h.blob]
  | nat i =>
    simp only [Ix.Kernel.Reader.convExpr, ECx.natAt, ECx.blobAt, h.blob]
  | app f a ihf iha =>
    simp only [Ix.Kernel.Reader.convExpr, ihf, iha]
  | lam t b iht ihb =>
    simp only [Ix.Kernel.Reader.convExpr, iht, ihb]
  | all t b iht ihb =>
    simp only [Ix.Kernel.Reader.convExpr, iht, ihb]
  | letE nonDep _ t v b iht ihv ihb =>
    simp only [Ix.Kernel.Reader.convExpr, iht, ihv, ihb]

private theorem TierCtxEquiv.memberReader_tbl_list {cx₁ cx₂ : Ctx .anon} (h : TierCtxEquiv cx₁ cx₂)
    (src : Ixon.Constant) (univs : Array CLevel) (self : Nat → Option (ReadM (CName .anon)))
    (xs : List Ixon.Expr) (tbl : Array (ReadM (CExpr .anon))) :
    xs.foldl (fun t entry => t.push (Ix.Kernel.Reader.convExpr ⟨cx₁, src, univs, self⟩ t entry)) tbl =
    xs.foldl (fun t entry => t.push (Ix.Kernel.Reader.convExpr ⟨cx₂, src, univs, self⟩ t entry)) tbl := by
  simp only [h.convExpr]

private theorem TierCtxEquiv.memberReader_read {cx₁ cx₂ : Ctx .anon} (h : TierCtxEquiv cx₁ cx₂)
    (src : Ixon.Constant) (param : Nat → LevelParam)
    {self₁ self₂ : Nat → Option (ReadM (CName .anon))} (hSelf : self₁ = self₂) (e : Ixon.Expr) :
    (MemberReader.mk' cx₁ src param self₁).read e =
    (MemberReader.mk' cx₂ src param self₂).read e := by
  subst hSelf
  have htbl : (MemberReader.mk' cx₁ src param self₁).tbl =
      (MemberReader.mk' cx₂ src param self₁).tbl := by
    have hfold : ∀ (c : Ctx .anon),
        (MemberReader.mk' c src param self₁).tbl =
          src.sharing.toList.foldl
            (fun t entry => t.push (Ix.Kernel.Reader.convExpr ⟨c, src, src.univs.map (convUniv param), self₁⟩ t entry))
            (Array.mkEmpty src.sharing.size) := by
      intro c
      unfold MemberReader.mk'
      dsimp only [Id.run, bind, pure]
      rw [← Array.forIn_toList]
      have hList : ∀ (l : List Ixon.Expr) (init : Array (ReadM (CExpr .anon))),
          (forIn (m := Id) l init fun entry tbl =>
            ForInStep.yield (tbl.push (Ix.Kernel.Reader.convExpr ⟨c, src, src.univs.map (convUniv param), self₁⟩ tbl entry))) =
          l.foldl (fun t entry => t.push (Ix.Kernel.Reader.convExpr ⟨c, src, src.univs.map (convUniv param), self₁⟩ t entry)) init := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro init
          simp only [List.forIn_cons, List.foldl_cons]
          exact ih _
      exact hList src.sharing.toList _
    rw [hfold cx₁, hfold cx₂]
    exact h.memberReader_tbl_list src (src.univs.map (convUniv param)) self₁ src.sharing.toList _
  unfold MemberReader.read
  rw [htbl]
  exact h.convExpr src (src.univs.map (convUniv param)) self₁ _ e

private theorem TierCtxEquiv.tierMember_congr {cx₁ cx₂ : Ctx .anon} (h : TierCtxEquiv cx₁ cx₂)
    {mr₁ mr₂ : MemberReader .anon} (hMR : ∀ e, mr₁.read e = mr₂.read e)
    (ref : ConstRef Address) (s : Ix.DefinitionSafety) (d : Ixon.Definition) :
    Ix.Kernel.Admission.tierMember cx₁ mr₁ ref s d =
    Ix.Kernel.Admission.tierMember cx₂ mr₂ ref s d := by
  unfold Ix.Kernel.Admission.tierMember
  simp only [h.memberKey_fn, hMR]

private theorem TierCtxEquiv.readTierRecord_congr {cx₁ cx₂ : Ctx .anon} (h : TierCtxEquiv cx₁ cx₂)
    (owner : Address) (c : Ixon.Constant) :
    Ix.Kernel.Admission.readTierRecord cx₁ owner c =
    Ix.Kernel.Admission.readTierRecord cx₂ owner c := by
  have hMK := h.memberKey_fn
  have hMR : ∀ src p s e, (MemberReader.mk' cx₁ src p s).read e = (MemberReader.mk' cx₂ src p s).read e :=
    fun src p s e => h.memberReader_read src p rfl e
  have hTM : ∀ s ref s' d',
      Ix.Kernel.Admission.tierMember cx₁ (MemberReader.mk' cx₁ c id s) ref s' d' =
      Ix.Kernel.Admission.tierMember cx₂ (MemberReader.mk' cx₂ c id s) ref s' d' :=
    fun s ref s' d' => h.tierMember_congr (hMR c id s) ref s' d'
  unfold Ix.Kernel.Admission.readTierRecord
  cases hc : c.info with
  | dPrj _ => simp only [h.store]
  | defn d => simp only [hMK, hMR, hTM]
  | axio a => simp only [hMK, hMR]
  | muts ms => simp only [hMK, hTM]
  | _ => rfl

private theorem TierCtxEquiv.readTier_congr {cx₁ cx₂ : Ctx .anon} (h : TierCtxEquiv cx₁ cx₂)
    (tier : Array (Nat × Address × Ixon.Constant)) :
    readTier cx₁ tier = readTier cx₂ tier := by
  unfold readTier
  simp only [h.readTierRecord_congr]

private theorem CtxEquiv.readDefinition_congr {cx₁ cx₂ : Ctx .anon} (h : CtxEquiv cx₁ cx₂)
    {mr₁ mr₂ : MemberReader .anon} (hMR : ∀ e, mr₁.read e = mr₂.read e)
    (st : State .anon) (hs : CName .anon → Nat) (ref : ConstRef Address)
    (lps : List LevelParam) (d : Ixon.Definition) :
    readDefinition cx₁ st hs ref lps mr₁ d = readDefinition cx₂ st hs ref lps mr₂ d := by
  unfold readDefinition
  simp only [h.toTierCtxEquiv.memberKey_fn, hMR, h.hint]

private theorem CtxEquiv.readRecursor_congr {cx₁ cx₂ : Ctx .anon} (h : CtxEquiv cx₁ cx₂)
    (blockLps : List LevelParam) (ref : ConstRef Address) (entry : RecEntry) :
    readRecursor cx₁ blockLps ref entry = readRecursor cx₂ blockLps ref entry := by
  have hMK := h.toTierCtxEquiv.memberKey_fn
  have hMR : ∀ src p s e, (MemberReader.mk' cx₁ src p s).read e = (MemberReader.mk' cx₂ src p s).read e :=
    fun src p s e => h.toTierCtxEquiv.memberReader_read src p rfl e
  unfold readRecursor
  simp only [h.store, hMK, hMR]

private theorem CtxEquiv.lowerTwin_congr {cx₁ cx₂ : Ctx .anon} (h : CtxEquiv cx₁ cx₂)
    (twins : Array (ConstRef Address × RecEntry)) :
    lowerTwin cx₁ twins = lowerTwin cx₂ twins := by
  have hMK := h.toTierCtxEquiv.memberKey_fn
  have hMR : ∀ src p s e, (MemberReader.mk' cx₁ src p s).read e = (MemberReader.mk' cx₂ src p s).read e :=
    fun src p s e => h.toTierCtxEquiv.memberReader_read src p rfl e
  have hRR : ∀ lps r e, readRecursor cx₁ lps r e = readRecursor cx₂ lps r e := h.readRecursor_congr
  unfold lowerTwin
  simp only [h.index, h.store, hMK, hMR, hRR]

private theorem CtxEquiv.lowerTwins_congr {cx₁ cx₂ : Ctx .anon} (h : CtxEquiv cx₁ cx₂)
    (twins : Array (ConstRef Address × RecEntry)) :
    lowerTwins cx₁ twins = lowerTwins cx₂ twins := by
  unfold lowerTwins
  simp only [h.lowerTwin_congr]

private theorem CtxEquiv.readInductive_congr {cx₁ cx₂ : Ctx .anon} (h : CtxEquiv cx₁ cx₂)
    (st : State .anon) (owner : Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst) :
    readInductive cx₁ st owner c ms = readInductive cx₂ st owner c ms := by
  have hMK := h.toTierCtxEquiv.memberKey_fn
  have hMR : ∀ src p s e, (MemberReader.mk' cx₁ src p s).read e = (MemberReader.mk' cx₂ src p s).read e :=
    fun src p s e => h.toTierCtxEquiv.memberReader_read src p rfl e
  have hRR : ∀ lps r e, readRecursor cx₁ lps r e = readRecursor cx₂ lps r e := h.readRecursor_congr
  unfold readInductive
  simp only [h.index, hMK, hMR, hRR]

private theorem CtxEquiv.finishInductiveRead_congr {cx₁ cx₂ : Ctx .anon} (h : CtxEquiv cx₁ cx₂)
    (owner : Address) (ms : Array Ixon.MutConst) (rInd : Read .anon) :
    finishInductiveRead cx₁ owner ms rInd = finishInductiveRead cx₂ owner ms rInd := by
  unfold finishInductiveRead
  simp only [h.index, h.lowerTwins_congr]

private theorem CtxEquiv.readRecord_congr {cx₁ cx₂ : Ctx .anon} (h : CtxEquiv cx₁ cx₂)
    (st : State .anon) (owner : Address) (c : Ixon.Constant) :
    readRecord cx₁ st owner c = readRecord cx₂ st owner c := by
  have hMK := h.toTierCtxEquiv.memberKey_fn
  have hMR : ∀ src p s e, (MemberReader.mk' cx₁ src p s).read e = (MemberReader.mk' cx₂ src p s).read e :=
    fun src p s e => h.toTierCtxEquiv.memberReader_read src p rfl e
  have hRD : ∀ st' hs ref lps src p s d,
      readDefinition cx₁ st' hs ref lps (MemberReader.mk' cx₁ src p s) d =
      readDefinition cx₂ st' hs ref lps (MemberReader.mk' cx₂ src p s) d :=
    fun st' hs ref lps src p s d => h.readDefinition_congr (hMR src p s) st' hs ref lps d
  unfold readRecord
  cases c.info with
  | dPrj _ | iPrj _ | rPrj _ | cPrj _ => simp only [h.store]
  | defn d => simp only [hMK, hRD]
  | recr _ => simp only [h.index, h.lowerTwin_congr]
  | axio a => simp only [hMK, hMR]
  | quot q => simp only [hMK, hMR]
  | muts ms =>
    simp only [h.index, hMK, hRD, h.readInductive_congr, h.finishInductiveRead_congr, h.lowerTwins_congr]

private theorem CtxEquiv.readRecords_congr {cx₁ cx₂ : Ctx .anon} (h : CtxEquiv cx₁ cx₂)
    (st : State .anon) (records : Array (Address × Ixon.Constant)) :
    readRecords cx₁ st records = readRecords cx₂ st records := by
  unfold readRecords
  simp only [h.readRecord_congr]

private theorem CtxEquiv.evidenceValue?_congr {cx₁ cx₂ : Ctx .anon} (h : CtxEquiv cx₁ cx₂)
    (st : State .anon) (a : Address) :
    evidenceValue? cx₁ st a = evidenceValue? cx₂ st a := by
  have hMK := h.toTierCtxEquiv.memberKey_fn
  have hMR : ∀ src p s e, (MemberReader.mk' cx₁ src p s).read e = (MemberReader.mk' cx₂ src p s).read e :=
    fun src p s e => h.toTierCtxEquiv.memberReader_read src p rfl e
  have hRD : ∀ st' hs ref lps src p s d,
      readDefinition cx₁ st' hs ref lps (MemberReader.mk' cx₁ src p s) d =
      readDefinition cx₂ st' hs ref lps (MemberReader.mk' cx₂ src p s) d :=
    fun st' hs ref lps src p s d => h.readDefinition_congr (hMR src p s) st' hs ref lps d
  unfold evidenceValue?
  simp only [h.store, hMK, hRD]

private theorem CtxEquiv.evidenceOf_congr {cx₁ cx₂ : Ctx .anon} (h : CtxEquiv cx₁ cx₂)
    (st : State .anon) (t : Ix.Kernel.RoleTable) :
    evidenceOf cx₁ st t = evidenceOf cx₂ st t := by
  unfold evidenceOf
  simp only [h.evidenceValue?_congr]

/-! ### Pre-sized HashMap/HashSet Builders for `streamContext` -/

private theorem foldl_firstWins_getElem? {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (xs : List (α × β)) (m₁ m₂ : Std.HashMap α β) (h : ∀ (k : α), m₁[k]? = m₂[k]?) :
    ∀ (k : α), (xs.foldl (fun m (a, v) => if m.contains a then m else m.insert a v) m₁)[k]? =
         (xs.foldl (fun m (a, v) => if m.contains a then m else m.insert a v) m₂)[k]? := by
  induction xs generalizing m₁ m₂ with
  | nil => exact h
  | cons p rest ih =>
    dsimp only [List.foldl]
    apply ih
    intro k
    have hc : m₁.contains p.1 = m₂.contains p.1 := by
      simp only [Std.HashMap.contains_eq_isSome_getElem?, h]
    rw [hc]
    split
    · exact h k
    · simp only [Std.HashMap.getElem?_insert, h k]

private theorem foldl_insert_nodup_eq_firstWins {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (xs : List (α × β)) (hNodup : (xs.map Prod.fst).Nodup)
    (m₁ m₂ : Std.HashMap α β) (h : ∀ (k : α), m₁[k]? = m₂[k]?)
    (hDisj : ∀ p ∈ xs, m₁[p.1]? = none) :
    ∀ (k : α), (xs.foldl (fun m (a, v) => m.insert a v) m₁)[k]? =
         (xs.foldl (fun m (a, v) => if m.contains a then m else m.insert a v) m₂)[k]? := by
  induction xs generalizing m₁ m₂ with
  | nil => exact h
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    have hpNone : m₁[p.1]? = none := hDisj p (List.mem_cons_self ..)
    have hc2 : m₂.contains p.1 = false := by
      rw [Std.HashMap.contains_eq_isSome_getElem?, ← h p.1, hpNone]; rfl
    simp only [List.foldl_cons, hc2, Bool.false_eq_true, ↓reduceIte]
    apply ih hNodup.2
    · intro k; simp only [Std.HashMap.getElem?_insert, h k]
    · intro q hq
      have hne : p.1 ≠ q.1 := fun heq => hNodup.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [Std.HashMap.getElem?_insert, beq_false_of_ne hne]
      exact hDisj q (List.mem_cons_of_mem p hq)

private theorem foldl_insert_getElem?_of_not_mem {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (xs : List (α × β)) (acc : Std.HashMap α β) (k : α) (hNot : k ∉ xs.map Prod.fst) :
    (xs.foldl (fun m (a, v) => m.insert a v) acc)[k]? = acc[k]? := by
  induction xs generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hNot
    simp only [List.foldl_cons]
    rw [ih (acc.insert p.1 p.2) hNot.2, Std.HashMap.getElem?_insert, beq_false_of_ne (Ne.symm hNot.1)]
    rfl

private theorem foldl_insert_getElem?_of_mem_nodup {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (xs : List (α × β)) (hNodup : (xs.map Prod.fst).Nodup) (acc : Std.HashMap α β)
    {k : α} {v : β} (hMem : (k, v) ∈ xs) :
    (xs.foldl (fun m (a, b) => m.insert a b) acc)[k]? = some v := by
  induction xs generalizing acc with
  | nil => cases hMem
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hMem with rfl | hIn
    · rw [foldl_insert_getElem?_of_not_mem rest (acc.insert k v) k hNodup.1,
          Std.HashMap.getElem?_insert_self]
    · exact ih hNodup.2 (acc.insert p.1 p.2) hIn

private def recordMapFast (records : Array (Address × Ixon.Constant)) :
    Std.HashMap Address Ixon.Constant :=
  records.foldl (init := Std.HashMap.emptyWithCapacity records.size) fun m (a, c) =>
    if m.contains a then m else m.insert a c

private theorem recordMapFast_getElem? (records : Array (Address × Ixon.Constant)) (a : Address) :
    (recordMapFast records)[a]? = (recordMap records)[a]? := by
  unfold recordMapFast recordMap
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact foldl_firstWins_getElem? records.toList _ {} (fun _ => by simp) a

private def recordMapFastNodup (records : Array (Address × Ixon.Constant)) :
    Std.HashMap Address Ixon.Constant :=
  records.foldl (init := Std.HashMap.emptyWithCapacity records.size) fun m (a, c) =>
    m.insert a c

private theorem recordMapFastNodup_getElem? (records : Array (Address × Ixon.Constant))
    (hNodup : (records.toList.map Prod.fst).Nodup) (a : Address) :
    (recordMapFastNodup records)[a]? = (recordMap records)[a]? := by
  unfold recordMapFastNodup recordMap
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact foldl_insert_nodup_eq_firstWins records.toList hNodup _ {} (fun _ => by simp)
    (fun _ _ => by simp) a

private theorem recordMapFastNodup_getElem?_of_mem (records : Array (Address × Ixon.Constant))
    (hNodup : (records.toList.map Prod.fst).Nodup) {a : Address} {c : Ixon.Constant}
    (hMem : (a, c) ∈ records.toList) :
    (recordMapFastNodup records)[a]? = some c := by
  unfold recordMapFastNodup
  rw [← Array.foldl_toList]
  exact foldl_insert_getElem?_of_mem_nodup records.toList hNodup _ hMem

private abbrev blobMapSpec (bs : List (Address × ByteArray)) : Std.HashMap Address ByteArray :=
  bs.foldl (fun mp (a, b) => if mp.contains a then mp else mp.insert a b) {}

private abbrev knownSpecOf (records : Array (Address × Ixon.Constant)) : Std.HashSet Address :=
  records.foldl (fun s (a, _) => s.insert a) {}

private def blobMapFast (bs : List (Address × ByteArray)) : Std.HashMap Address ByteArray :=
  bs.foldl (init := Std.HashMap.emptyWithCapacity bs.length) fun mp (a, b) =>
    if mp.contains a then mp else mp.insert a b

private theorem blobMapFast_getElem? (bs : List (Address × ByteArray)) (a : Address) :
    (blobMapFast bs)[a]? = (blobMapSpec bs)[a]? :=
  foldl_firstWins_getElem? bs _ {} (fun _ => by simp) a

private def knownFast (records : Array (Address × Ixon.Constant)) : Std.HashSet Address :=
  records.foldl (init := Std.HashSet.emptyWithCapacity records.size) fun s (a, _) => s.insert a

private theorem knownFast_contains (records : Array (Address × Ixon.Constant)) (a : Address) :
    (knownFast records).contains a = (knownSpecOf records).contains a := by
  unfold knownFast knownSpecOf
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have h : ∀ (xs : List (Address × Ixon.Constant)) (s₁ s₂ : Std.HashSet Address),
      (∀ x, s₁.contains x = s₂.contains x) →
      ∀ x, (xs.foldl (fun s (a, _) => s.insert a) s₁).contains x =
           (xs.foldl (fun s (a, _) => s.insert a) s₂).contains x := by
    intro xs
    induction xs with
    | nil => intro _ _ hs x; exact hs x
    | cons p rest ih =>
      intro s₁ s₂ hs x
      exact ih _ _ (fun y => by simp only [Std.HashSet.contains_insert, hs y]) x
  exact h records.toList _ {} (fun _ => by simp) a

private theorem indexedRecordsWith_congr_known (store : Store)
    {k₁ k₂ : Std.HashSet Address} (hk : ∀ a, k₁.contains a = k₂.contains a)
    (records fallback : Array (Address × Ixon.Constant)) :
    indexedRecordsWith store k₁ records fallback =
    indexedRecordsWith store k₂ records fallback := by
  have hkFn : k₁.contains = k₂.contains := funext hk
  have hIn : ∀ a c, inputIndexed store k₁ fallback a c = inputIndexed store k₂ fallback a c := by
    intro a c; unfold inputIndexed; simp only [hkFn]
  have hFb : ∀ a c, fallbackIndexed store k₁ a c = fallbackIndexed store k₂ a c := by
    intro a c; unfold fallbackIndexed; simp only [hkFn]
  unfold indexedRecordsWith
  simp only [hIn, hFb, hkFn]

@[inline] private def keyOfSource (store : Store) (roles : Bindings .anon)
    (a : Address) (c : Ixon.Constant) : Option (CName .anon) :=
  match resolveSource store a c with
  | none => none
  | some r =>
    match roles.names[r]? with
    | some k => some k
    | none => some (.id a)

private theorem keyOfSource_eq_keyOfAddress {store : Store} {roles : Bindings .anon}
    {a : Address} {c : Ixon.Constant} (hStore : store a = some c) :
    keyOfSource store roles a c = keyOfAddress store roles a := by
  unfold keyOfSource keyOfAddress resolve
  rw [hStore]
  dsimp only [bind, Option.bind]
  cases resolveSource store a c with
  | none => rfl
  | some r =>
    dsimp only
    cases roles.names[r]? <;> rfl

private theorem resolveSource_eq_resolve {store : Store} {a : Address} {c : Ixon.Constant}
    (hStore : store a = some c) :
    resolveSource store a c = resolve store a := by
  unfold resolve
  rw [hStore]
  rfl

private def keysByAddressFoldPre (store : Store) (roles : Bindings .anon)
    (records : Array (Address × Ixon.Constant)) : Std.HashMap Address (CName .anon) :=
  records.foldl (init := Std.HashMap.emptyWithCapacity records.size) fun mp (a, _) =>
    match keyOfAddress store roles a with
    | some key => if mp.contains a then mp else mp.insert a key
    | none => mp

private def keysAddressFoldPre (store : Store)
    (records : Array (Address × Ixon.Constant)) : Std.HashMap (ConstRef Address) Address :=
  records.foldl (init := Std.HashMap.emptyWithCapacity records.size) fun mp (a, _) =>
    match resolve store a with
    | some r => if mp.contains r then mp else mp.insert r a
    | none => mp

private theorem keysByAddressStep_congr (store : Store) (roles : Bindings .anon)
    (xs : List (Address × Ixon.Constant)) (m₁ m₂ : Std.HashMap Address (CName .anon))
    (h : ∀ (a : Address), m₁[a]? = m₂[a]?) :
    ∀ (a : Address), (xs.foldl (fun mp (x, _) => match keyOfAddress store roles x with
              | some key => if mp.contains x then mp else mp.insert x key
              | none => mp) m₁)[a]? =
         (xs.foldl (fun mp (x, _) => match keyOfAddress store roles x with
              | some key => if mp.contains x then mp else mp.insert x key
              | none => mp) m₂)[a]? := by
  induction xs generalizing m₁ m₂ with
  | nil => exact h
  | cons p rest ih =>
    dsimp only [List.foldl]
    apply ih
    intro a
    cases keyOfAddress store roles p.1 with
    | none => exact h a
    | some key =>
      dsimp only
      have hc : m₁.contains p.1 = m₂.contains p.1 := by
        simp only [Std.HashMap.contains_eq_isSome_getElem?, h]
      rw [hc]
      by_cases hc2 : m₂.contains p.1 = true
      · simp only [hc2, ↓reduceIte, h a]
      · have hc2' : m₂.contains p.1 = false := Bool.eq_false_iff.mpr hc2
        simp only [hc2', Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert, h a]

private theorem keysAddressStep_congr (store : Store)
    (xs : List (Address × Ixon.Constant)) (m₁ m₂ : Std.HashMap (ConstRef Address) Address)
    (h : ∀ (r : ConstRef Address), m₁[r]? = m₂[r]?) :
    ∀ (r : ConstRef Address), (xs.foldl (fun mp (x, _) => match resolve store x with
              | some ref => if mp.contains ref then mp else mp.insert ref x
              | none => mp) m₁)[r]? =
         (xs.foldl (fun mp (x, _) => match resolve store x with
              | some ref => if mp.contains ref then mp else mp.insert ref x
              | none => mp) m₂)[r]? := by
  induction xs generalizing m₁ m₂ with
  | nil => exact h
  | cons p rest ih =>
    dsimp only [List.foldl]
    apply ih
    intro r
    cases resolve store p.1 with
    | none => exact h r
    | some ref =>
      dsimp only
      have hc : m₁.contains ref = m₂.contains ref := by
        simp only [Std.HashMap.contains_eq_isSome_getElem?, h]
      rw [hc]
      by_cases hc2 : m₂.contains ref = true
      · simp only [hc2, ↓reduceIte, h r]
      · have hc2' : m₂.contains ref = false := Bool.eq_false_iff.mpr hc2
        simp only [hc2', Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert, h r]

private theorem keysByAddressFoldPre_getElem? (store : Store) (roles : Bindings .anon)
    (records : Array (Address × Ixon.Constant)) (a : Address) :
    (keysByAddressFoldPre store roles records)[a]? = (keysByAddressFold store roles records)[a]? := by
  unfold keysByAddressFoldPre keysByAddressFold
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact keysByAddressStep_congr store roles records.toList _ {} (fun _ => by simp) a

private theorem keysAddressFoldPre_getElem? (store : Store)
    (records : Array (Address × Ixon.Constant)) (r : ConstRef Address) :
    (keysAddressFoldPre store records)[r]? = (keysAddressFold store records)[r]? := by
  unfold keysAddressFoldPre keysAddressFold
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact keysAddressStep_congr store records.toList _ {} (fun _ => by simp) r

/-- Pre-sized `keysByAddress` exploiting `recArr` nodup and `store a = some c`:
zero `store a` lookups and zero `mp.contains a` probes across `recArr`. -/
private def keysByAddressFast (store : Store) (roles : Bindings .anon)
    (recArr fbExtra : Array (Address × Ixon.Constant)) : Std.HashMap Address (CName .anon) :=
  let cap := recArr.size + fbExtra.size
  let m1 := recArr.foldl (init := Std.HashMap.emptyWithCapacity cap) fun mp (a, c) =>
    match keyOfSource store roles a c with
    | some key => mp.insert a key
    | none => mp
  if fbExtra.isEmpty then m1
  else fbExtra.foldl (init := m1) fun mp (a, _) =>
    match keyOfAddress store roles a with
    | some key => if mp.contains a then mp else mp.insert a key
    | none => mp

private theorem keysByAddressFast_list (store : Store) (roles : Bindings .anon)
    (xs : List (Address × Ixon.Constant))
    (hNodup : (xs.map Prod.fst).Nodup)
    (hStore : ∀ p ∈ xs, store p.1 = some p.2)
    (m₁ m₂ : Std.HashMap Address (CName .anon))
    (h : ∀ (a : Address), m₁[a]? = m₂[a]?)
    (hDisj : ∀ p ∈ xs, m₁[p.1]? = none) :
    ∀ (a : Address), (xs.foldl (fun mp (x, c) => match keyOfSource store roles x c with
              | some key => mp.insert x key
              | none => mp) m₁)[a]? =
         (xs.foldl (fun mp (x, _) => match keyOfAddress store roles x with
              | some key => if mp.contains x then mp else mp.insert x key
              | none => mp) m₂)[a]? := by
  induction xs generalizing m₁ m₂ with
  | nil => exact h
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    have hpStore : store p.1 = some p.2 := hStore p (List.mem_cons_self ..)
    have hrestStore : ∀ q ∈ rest, store q.1 = some q.2 := fun q hq => hStore q (List.mem_cons_of_mem p hq)
    simp only [List.foldl_cons, keyOfSource_eq_keyOfAddress hpStore]
    cases keyOfAddress store roles p.1 with
    | none =>
      exact ih hNodup.2 hrestStore m₁ m₂ h (fun q hq => hDisj q (List.mem_cons_of_mem p hq))
    | some key =>
      have hpNone : m₁[p.1]? = none := hDisj p (List.mem_cons_self ..)
      have hc2 : m₂.contains p.1 = false := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, ← h p.1, hpNone]; rfl
      simp only [hc2, Bool.false_eq_true, ↓reduceIte]
      apply ih hNodup.2 hrestStore
      · intro a; simp only [Std.HashMap.getElem?_insert, h a]
      · intro q hq
        have hne : p.1 ≠ q.1 := fun heq => hNodup.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
        rw [Std.HashMap.getElem?_insert, beq_false_of_ne hne]
        exact hDisj q (List.mem_cons_of_mem p hq)

private theorem keysByAddressFast_getElem? (store : Store) (roles : Bindings .anon)
    (recArr fbExtra : Array (Address × Ixon.Constant))
    (hNodup : (recArr.toList.map Prod.fst).Nodup)
    (hStore : ∀ p ∈ recArr.toList, store p.1 = some p.2) (a : Address) :
    (keysByAddressFast store roles recArr fbExtra)[a]? =
      (keysByAddressFold store roles (recArr ++ fbExtra))[a]? := by
  have h1 : ∀ (k : Address),
      (recArr.foldl (init := Std.HashMap.emptyWithCapacity (recArr.size + fbExtra.size)) fun mp (x, c) =>
        match keyOfSource store roles x c with
        | some key => mp.insert x key
        | none => mp)[k]? =
      (recArr.foldl (init := ({} : Std.HashMap Address (CName .anon))) fun mp (x, _) =>
        match keyOfAddress store roles x with
        | some key => if mp.contains x then mp else mp.insert x key
        | none => mp)[k]? := by
    intro k
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact keysByAddressFast_list store roles recArr.toList hNodup hStore _ {}
      (fun _ => by simp) (fun _ _ => by simp) k
  unfold keysByAddressFast keysByAddressFold
  rw [← Array.foldl_toList (xs := recArr ++ fbExtra), Array.toList_append, List.foldl_append]
  dsimp only
  split
  · next hEmp =>
    have hNil : fbExtra.toList = [] := by
      rw [Array.isEmpty_iff.mp hEmp]
    rw [hNil, List.foldl_nil, Array.foldl_toList]
    exact h1 a
  · rw [← Array.foldl_toList]
    exact keysByAddressStep_congr store roles fbExtra.toList _ _
      (fun k => by rw [Array.foldl_toList]; exact h1 k) a

/-- Pre-sized `keysAddress` exploiting `store a = some c` across `recArr`
(zero `store a` lookups for non-projection records). -/
private def keysAddressFast (store : Store)
    (recArr fbExtra : Array (Address × Ixon.Constant)) : Std.HashMap (ConstRef Address) Address :=
  let cap := recArr.size + fbExtra.size
  let m1 := recArr.foldl (init := Std.HashMap.emptyWithCapacity cap) fun mp (a, c) =>
    match resolveSource store a c with
    | some r => if mp.contains r then mp else mp.insert r a
    | none => mp
  if fbExtra.isEmpty then m1
  else fbExtra.foldl (init := m1) fun mp (a, _) =>
    match resolve store a with
    | some r => if mp.contains r then mp else mp.insert r a
    | none => mp

private theorem keysAddressFast_list (store : Store)
    (xs : List (Address × Ixon.Constant))
    (hStore : ∀ p ∈ xs, store p.1 = some p.2)
    (m₁ m₂ : Std.HashMap (ConstRef Address) Address)
    (h : ∀ (r : ConstRef Address), m₁[r]? = m₂[r]?) :
    ∀ (r : ConstRef Address), (xs.foldl (fun mp (x, c) => match resolveSource store x c with
              | some ref => if mp.contains ref then mp else mp.insert ref x
              | none => mp) m₁)[r]? =
         (xs.foldl (fun mp (x, _) => match resolve store x with
              | some ref => if mp.contains ref then mp else mp.insert ref x
              | none => mp) m₂)[r]? := by
  induction xs generalizing m₁ m₂ with
  | nil => exact h
  | cons p rest ih =>
    have hpStore : store p.1 = some p.2 := hStore p (List.mem_cons_self ..)
    have hrestStore : ∀ q ∈ rest, store q.1 = some q.2 := fun q hq => hStore q (List.mem_cons_of_mem p hq)
    simp only [List.foldl_cons, resolveSource_eq_resolve hpStore]
    apply ih hrestStore
    intro r
    cases resolve store p.1 with
    | none => exact h r
    | some ref =>
      dsimp only
      have hc : m₁.contains ref = m₂.contains ref := by
        simp only [Std.HashMap.contains_eq_isSome_getElem?, h]
      rw [hc]
      by_cases hc2 : m₂.contains ref = true
      · simp only [hc2, ↓reduceIte, h r]
      · have hc2' : m₂.contains ref = false := Bool.eq_false_iff.mpr hc2
        simp only [hc2', Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert, h r]

private theorem keysAddressFast_getElem? (store : Store)
    (recArr fbExtra : Array (Address × Ixon.Constant))
    (hStore : ∀ p ∈ recArr.toList, store p.1 = some p.2) (r : ConstRef Address) :
    (keysAddressFast store recArr fbExtra)[r]? =
      (keysAddressFold store (recArr ++ fbExtra))[r]? := by
  have h1 : ∀ (k : ConstRef Address),
      (recArr.foldl (init := Std.HashMap.emptyWithCapacity (recArr.size + fbExtra.size)) fun mp (x, c) =>
        match resolveSource store x c with
        | some ref => if mp.contains ref then mp else mp.insert ref x
        | none => mp)[k]? =
      (recArr.foldl (init := ({} : Std.HashMap (ConstRef Address) Address)) fun mp (x, _) =>
        match resolve store x with
        | some ref => if mp.contains ref then mp else mp.insert ref x
        | none => mp)[k]? := by
    intro k
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact keysAddressFast_list store recArr.toList hStore _ {} (fun _ => by simp) k
  unfold keysAddressFast keysAddressFold
  rw [← Array.foldl_toList (xs := recArr ++ fbExtra), Array.toList_append, List.foldl_append]
  dsimp only
  split
  · next hEmp =>
    have hNil : fbExtra.toList = [] := by
      rw [Array.isEmpty_iff.mp hEmp]
    rw [hNil, List.foldl_nil, Array.foldl_toList]
    exact h1 r
  · rw [← Array.foldl_toList]
    exact keysAddressStep_congr store fbExtra.toList _ _
      (fun k => by rw [Array.foldl_toList]; exact h1 k) r

private structure FbStage1 (fallback : Array (Address × Ixon.Constant))
    (bs : List (Address × ByteArray)) where
  fm : Std.HashMap Address Ixon.Constant
  hfm : ∀ (a : Address), fm[a]? = (recordMap fallback)[a]?
  blobMap : Std.HashMap Address ByteArray
  hBlobMap : ∀ (a : Address), blobMap[a]? = (blobMapSpec bs)[a]?

/-- Pre-built stream context with pre-sized maps, pre-built persistent `LitCache`,
reusable `blobMap`, optional 16 KiB `NonTrivBloom`, and an erased `CtxEquiv` proof
against `streamContext`. -/
private structure StreamCxResult (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant)) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint) where
  cx : Ctx .anon
  lits : LitCache cx.blob
  blobMap : Std.HashMap Address ByteArray
  hBlobMap : ∀ (a : Address), blobMap[a]? = (blobMapSpec (blobs ++ pre.blobs))[a]?
  hCx : CtxEquiv cx (streamContext Address.admissionHash t pre constants blobs hint)
  nonTrivBloom? : Option (NonTrivBloom cx) := none

private theorem forIn_filter_noop {α β : Type} (p : α → Bool) (f : α → β → ForInStep β)
    (hNoop : ∀ a b, p a = false → f a b = ForInStep.yield b) :
    ∀ (xs : List α) (init : β),
      forIn (m := Id) (xs.filter p) init f = forIn (m := Id) xs init f
  | [], _ => rfl
  | x :: rest, init => by
    rw [List.filter_cons]
    cases hp : p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.forIn_cons, hNoop x init hp]
      exact forIn_filter_noop p f hNoop rest init
    | true =>
      simp only [↓reduceIte, List.forIn_cons]
      cases f x init with
      | done b => rfl
      | yield b => exact forIn_filter_noop p f hNoop rest b

private theorem buildIndex_filter_recs (store : Store) (xs : Array (Address × Ixon.Constant)) :
    buildIndex store (xs.filter fun p => !(recursorMembers p.2).isEmpty) = buildIndex store xs := by
  unfold buildIndex
  dsimp only [Id.run, bind, pure]
  rw [← Array.forIn_toList, Array.toList_filter, ← Array.forIn_toList]
  rw [forIn_filter_noop (fun p : Address × Ixon.Constant => !(recursorMembers p.2).isEmpty) _ (fun ⟨_, c⟩ _ h => by
    have he : (recursorMembers c).isEmpty = true := by simpa using h
    simp [he])]

/-- Filter ONLY recursor-bearing records for `buildIndex` without building a
separate 98k `known : Std.HashSet Address` or copying 98k non-recursor records! -/
private def inputIndexedFast (store : Store) (knownHas : Address → Bool)
    (fallback : Array (Address × Ixon.Constant)) (a : Address) (c : Ixon.Constant) : Bool :=
  let members := recursorMembers c
  if members.isEmpty then false else
  let table := Ix.Kernel.Reader.Shape.sharing c.sharing
  members.all (fun (_, r) =>
    match analyseRecursorPrepared store a c table r with
    | some (_, carriers, _) =>
      match carriers[0]? with
      | some (ConstRef.member b _) => knownHas b
      | _ => true
    | none => true) ||
  fallback.contains (a, c)

private def fallbackIndexedFast (store : Store) (knownHas : Address → Bool)
    (a : Address) (c : Ixon.Constant) : Bool :=
  let members := recursorMembers c
  if members.isEmpty then false else
  let table := Ix.Kernel.Reader.Shape.sharing c.sharing
  members.all fun (_, r) =>
    match analyseRecursorPrepared store a c table r with
    | some (_, carriers, _) =>
      match carriers[0]? with
      | some (ConstRef.member b _) => !knownHas b
      | _ => true
    | none => true

private def indexedRecsOnly (store : Store) (knownHas : Address → Bool)
    (recRecs fallback : Array (Address × Ixon.Constant)) : Array (Address × Ixon.Constant) :=
  recRecs.filter (fun (a, c) => inputIndexedFast store knownHas fallback a c) ++
    fallback.filter fun (a, c) => !knownHas a && fallbackIndexedFast store knownHas a c

private theorem indexedRecsOnly_eq_filter (store : Store) (known : Std.HashSet Address)
    {knownHas : Address → Bool} (hk : ∀ a, knownHas a = known.contains a)
    (records fallback : Array (Address × Ixon.Constant)) :
    indexedRecsOnly store knownHas (records.filter fun p => !(recursorMembers p.2).isEmpty) fallback =
      (indexedRecordsWith store known records fallback).filter fun p => !(recursorMembers p.2).isEmpty := by
  have hkFn : knownHas = known.contains := funext hk
  subst hkFn
  unfold indexedRecsOnly indexedRecordsWith
  apply Array.ext'
  simp only [Array.toList_append, Array.toList_filter, List.filter_append, List.filter_filter]
  congr 1
  · apply List.filter_congr
    intro ⟨a, c⟩ _
    unfold inputIndexedFast inputIndexed
    cases hemp : (recursorMembers c).isEmpty <;> simp [hemp] <;> rfl
  · apply List.filter_congr
    intro ⟨a, c⟩ _
    unfold fallbackIndexedFast fallbackIndexed
    cases hemp : (recursorMembers c).isEmpty <;> simp [hemp, Bool.and_comm] <;> rfl

private theorem recordMap_contains_eq_known (records : Array (Address × Ixon.Constant)) (a : Address) :
    (recordMap records).contains a = (knownSpecOf records).contains a := by
  rw [Std.HashMap.contains_eq_isSome_getElem?]
  have h : ∀ (xs : List (Address × Ixon.Constant)) (accM : Std.HashMap Address Ixon.Constant)
      (accS : Std.HashSet Address),
      (∀ (x : Address), accM[x]?.isSome = accS.contains x) →
      ∀ (x : Address), (xs.foldl (fun mp (k, v) => if mp.contains k then mp else mp.insert k v) accM)[x]?.isSome =
           (xs.foldl (fun s (k, _) => s.insert k) accS).contains x := by
    intro xs
    induction xs with
    | nil => intro _ _ h x; exact h x
    | cons p rest ih =>
      intro accM accS h x
      apply ih
      intro y
      by_cases hc : accM.contains p.1 = true
      · simp only [hc, ↓reduceIte, Std.HashSet.contains_insert]
        by_cases he : (p.1 == y) = true
        · rw [he, Bool.true_or]
          rw [← eq_of_beq he, ← Std.HashMap.contains_eq_isSome_getElem?]; exact hc
        · simp [he, h y]
      · have hcF : accM.contains p.1 = false := Bool.eq_false_iff.mpr hc
        simp only [hcF, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert,
          Std.HashSet.contains_insert]
        by_cases he : (p.1 == y) = true <;> simp [he, h y]
  unfold recordMap knownSpecOf
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact h records.toList {} {} (fun _ => by simp) a

@[inline] private def isProjInfo (info : Ixon.ConstantInfo) : Bool :=
  match info with
  | .dPrj _ | .iPrj _ | .rPrj _ | .cPrj _ => true
  | _ => false

@[inline] private def isMutsInfo (info : Ixon.ConstantInfo) : Bool :=
  match info with
  | .muts _ => true
  | _ => false

/-- Equivalence of `resolveSource` when `mutsStore` agrees with `store` on all
`.muts` records: `resolveSource` only queries `store p.block` for projections
and immediately matches `.muts ms`. -/
private theorem resolveSource_muts_congr {s₁ s₂ : Store}
    (hMuts : ∀ (a : Address),
      (match s₁ a with | some c => if isMutsInfo c.info then some c else none | none => none) =
      (match s₂ a with | some c => if isMutsInfo c.info then some c else none | none => none))
    (a : Address) (c : Ixon.Constant) :
    resolveSource s₁ a c = resolveSource s₂ a c := by
  have hMutsAt : ∀ (b : Address),
      (match s₁ b with | some c' => (match c'.info with | .muts ms => some ms | _ => none) | none => none) =
      (match s₂ b with | some c' => (match c'.info with | .muts ms => some ms | _ => none) | none => none) := by
    intro b
    have hb := hMuts b
    cases hs1 : s₁ b with
    | none =>
      cases hs2 : s₂ b with
      | none => rfl
      | some c2 =>
        rw [hs1, hs2] at hb
        cases hi2 : c2.info <;> simp [isMutsInfo, hi2] at hb ⊢
    | some c1 =>
      cases hs2 : s₂ b with
      | none =>
        rw [hs1, hs2] at hb
        cases hi1 : c1.info <;> simp [isMutsInfo, hi1] at hb ⊢
      | some c2 =>
        rw [hs1, hs2] at hb
        cases hi1 : c1.info with
        | muts ms1 =>
          simp only [isMutsInfo, hi1, ↓reduceIte] at hb
          cases hi2 : c2.info with
          | muts ms2 =>
            simp only [hi2, ↓reduceIte, Option.some.injEq] at hb
            subst hb; rfl
          | defn _ | recr _ | axio _ | quot _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ =>
            simp [hi2] at hb
        | defn _ | recr _ | axio _ | quot _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ =>
          simp only [isMutsInfo, hi1, Bool.false_eq_true, ↓reduceIte] at hb
          cases hi2 : c2.info with
          | muts ms2 => simp [hi2] at hb
          | defn _ | recr _ | axio _ | quot _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ => simp [hi1, hi2]
  unfold resolveSource
  cases c.info with
  | defn _ | recr _ | axio _ | quot _ | muts _ => rfl
  | dPrj p =>
    dsimp only [bind, Option.bind, guard, pure]
    cases emptyTables c with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      have hm := hMutsAt p.block
      cases hs1 : s₁ p.block with
      | none =>
        cases hs2 : s₂ p.block with
        | none => rfl
        | some c2 => rw [hs1, hs2] at hm; cases hi2 : c2.info <;> simp [hi2] at hm ⊢
      | some c1 =>
        cases hs2 : s₂ p.block with
        | none => rw [hs1, hs2] at hm; cases hi1 : c1.info <;> simp [hi1] at hm ⊢
        | some c2 =>
          rw [hs1, hs2] at hm
          cases hi1 : c1.info with
          | muts ms1 =>
            cases hi2 : c2.info with
            | muts ms2 => simp only [hi1, hi2, Option.some.injEq] at hm; subst hm; simp [hi1, hi2]
            | defn _ | recr _ | axio _ | quot _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ => simp [hi1, hi2] at hm
          | defn _ | recr _ | axio _ | quot _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ =>
            cases hi2 : c2.info with
            | muts ms2 => simp [hi1, hi2] at hm
            | defn _ | recr _ | axio _ | quot _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ => simp [hi1, hi2]
  | iPrj p =>
    dsimp only [bind, Option.bind, guard, pure]
    cases emptyTables c with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      have hm := hMutsAt p.block
      cases hs1 : s₁ p.block with
      | none =>
        cases hs2 : s₂ p.block with
        | none => rfl
        | some c2 => rw [hs1, hs2] at hm; cases hi2 : c2.info <;> simp [hi2] at hm ⊢
      | some c1 =>
        cases hs2 : s₂ p.block with
        | none => rw [hs1, hs2] at hm; cases hi1 : c1.info <;> simp [hi1] at hm ⊢
        | some c2 =>
          rw [hs1, hs2] at hm
          cases hi1 : c1.info with
          | muts ms1 =>
            cases hi2 : c2.info with
            | muts ms2 => simp only [hi1, hi2, Option.some.injEq] at hm; subst hm; simp [hi1, hi2]
            | defn _ | recr _ | axio _ | quot _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ => simp [hi1, hi2] at hm
          | defn _ | recr _ | axio _ | quot _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ =>
            cases hi2 : c2.info with
            | muts ms2 => simp [hi1, hi2] at hm
            | defn _ | recr _ | axio _ | quot _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ => simp [hi1, hi2]
  | rPrj p =>
    dsimp only [bind, Option.bind, guard, pure]
    cases emptyTables c with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      have hm := hMutsAt p.block
      cases hs1 : s₁ p.block with
      | none =>
        cases hs2 : s₂ p.block with
        | none => rfl
        | some c2 => rw [hs1, hs2] at hm; cases hi2 : c2.info <;> simp [hi2] at hm ⊢
      | some c1 =>
        cases hs2 : s₂ p.block with
        | none => rw [hs1, hs2] at hm; cases hi1 : c1.info <;> simp [hi1] at hm ⊢
        | some c2 =>
          rw [hs1, hs2] at hm
          cases hi1 : c1.info with
          | muts ms1 =>
            cases hi2 : c2.info with
            | muts ms2 => simp only [hi1, hi2, Option.some.injEq] at hm; subst hm; simp [hi1, hi2]
            | defn _ | recr _ | axio _ | quot _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ => simp [hi1, hi2] at hm
          | defn _ | recr _ | axio _ | quot _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ =>
            cases hi2 : c2.info with
            | muts ms2 => simp [hi1, hi2] at hm
            | defn _ | recr _ | axio _ | quot _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ => simp [hi1, hi2]
  | cPrj p =>
    dsimp only [bind, Option.bind, guard, pure]
    cases emptyTables c with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      have hm := hMutsAt p.block
      cases hs1 : s₁ p.block with
      | none =>
        cases hs2 : s₂ p.block with
        | none => rfl
        | some c2 => rw [hs1, hs2] at hm; cases hi2 : c2.info <;> simp [hi2] at hm ⊢
      | some c1 =>
        cases hs2 : s₂ p.block with
        | none => rw [hs1, hs2] at hm; cases hi1 : c1.info <;> simp [hi1] at hm ⊢
        | some c2 =>
          rw [hs1, hs2] at hm
          cases hi1 : c1.info with
          | muts ms1 =>
            cases hi2 : c2.info with
            | muts ms2 => simp only [hi1, hi2, Option.some.injEq] at hm; subst hm; simp [hi1, hi2]
            | defn _ | recr _ | axio _ | quot _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ => simp [hi1, hi2] at hm
          | defn _ | recr _ | axio _ | quot _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ =>
            cases hi2 : c2.info with
            | muts ms2 => simp [hi1, hi2] at hm
            | defn _ | recr _ | axio _ | quot _ | dPrj _ | iPrj _ | rPrj _ | cPrj _ => simp [hi1, hi2]

/-- Projections-only `keys.address` builder: inserts ONLY `.dPrj`/`.iPrj`/`.rPrj`/`.cPrj`
records from `recArr` (~15k entries instead of 98k, skipping all ~83k singletons!),
and resolves `fbExtra` (~0–20 fallback entries) via `fm` + `mutsStore`. -/
private def keysAddressProjFast (mutsStore : Store) (fm : Std.HashMap Address Ixon.Constant)
    (recArr fbExtra : Array (Address × Ixon.Constant)) : Std.HashMap (ConstRef Address) Address :=
  let m1 := recArr.foldl (init := Std.HashMap.emptyWithCapacity (recArr.size / 4 + 64)) fun mp (a, c) =>
    if isProjInfo c.info then
      match resolveSource mutsStore a c with
      | some r => if mp.contains r then mp else mp.insert r a
      | none => mp
    else mp
  if fbExtra.isEmpty then m1
  else fbExtra.foldl (init := m1) fun mp (a, _) =>
    match fm[a]? with
    | some c =>
      match resolveSource mutsStore a c with
      | some r => if mp.contains r then mp else mp.insert r a
      | none => mp
    | none => mp

/-- Explicit-capacity variant of `keysAddressProjFast` for folding over pre-filtered
non-trivial records (`nonTrivRecs`, ~15k instead of 98k). -/
private def keysAddressProjFastCap (mutsStore : Store) (fm : Std.HashMap Address Ixon.Constant)
    (recArr fbExtra : Array (Address × Ixon.Constant)) (cap : Nat) :
    Std.HashMap (ConstRef Address) Address :=
  let m1 := recArr.foldl (init := Std.HashMap.emptyWithCapacity cap) fun mp (a, c) =>
    if isProjInfo c.info then
      match resolveSource mutsStore a c with
      | some r => if mp.contains r then mp else mp.insert r a
      | none => mp
    else mp
  if fbExtra.isEmpty then m1
  else fbExtra.foldl (init := m1) fun mp (a, _) =>
    match fm[a]? with
    | some c =>
      match resolveSource mutsStore a c with
      | some r => if mp.contains r then mp else mp.insert r a
      | none => mp
    | none => mp

private theorem keysAddressProjFastCap_eq_filter (mutsStore : Store)
    (fm : Std.HashMap Address Ixon.Constant)
    (recArr filt fbExtra : Array (Address × Ixon.Constant)) (p : Address × Ixon.Constant → Bool)
    (hFilt : filt.toList = recArr.toList.filter p)
    (hKeepProj : ∀ x ∈ recArr.toList, isProjInfo x.2.info = true → p x = true) :
    keysAddressProjFastCap mutsStore fm filt fbExtra (recArr.size / 4 + 64) =
      keysAddressProjFast mutsStore fm recArr fbExtra := by
  unfold keysAddressProjFastCap keysAddressProjFast
  have hFold : ∀ (xs : List (Address × Ixon.Constant))
      (hxs : ∀ x ∈ xs, isProjInfo x.2.info = true → p x = true)
      (acc : Std.HashMap (ConstRef Address) Address),
      (xs.filter p).foldl (fun mp (a, c) =>
        if isProjInfo c.info then
          match resolveSource mutsStore a c with
          | some r => if mp.contains r then mp else mp.insert r a
          | none => mp
        else mp) acc =
      xs.foldl (fun mp (a, c) =>
        if isProjInfo c.info then
          match resolveSource mutsStore a c with
          | some r => if mp.contains r then mp else mp.insert r a
          | none => mp
        else mp) acc := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons x rest ih =>
      intro hxs acc
      have hRest : ∀ y ∈ rest, isProjInfo y.2.info = true → p y = true :=
        fun y hy => hxs y (List.mem_cons_of_mem x hy)
      rw [List.filter_cons, List.foldl_cons]
      cases hp : p x with
      | true =>
        simp only [↓reduceIte, List.foldl_cons]
        exact ih hRest _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hNotProj : isProjInfo x.2.info = false := by
          cases hpr : isProjInfo x.2.info with
          | false => rfl
          | true => have := hxs x (List.mem_cons_self ..) hpr; rw [hp] at this; cases this
        simp only [hNotProj, Bool.false_eq_true, ↓reduceIte]
        exact ih hRest acc
  have hm1 : filt.foldl (init := Std.HashMap.emptyWithCapacity (recArr.size / 4 + 64))
      (fun mp (a, c) =>
        if isProjInfo c.info then
          match resolveSource mutsStore a c with
          | some r => if mp.contains r then mp else mp.insert r a
          | none => mp
        else mp) =
      recArr.foldl (init := Std.HashMap.emptyWithCapacity (recArr.size / 4 + 64))
      (fun mp (a, c) =>
        if isProjInfo c.info then
          match resolveSource mutsStore a c with
          | some r => if mp.contains r then mp else mp.insert r a
          | none => mp
        else mp) := by
    rw [← Array.foldl_toList, ← Array.foldl_toList, hFilt]
    exact hFold recArr.toList hKeepProj _
  rw [hm1]

private theorem resolveSource_proj_not_singleton {store : Store} {a : Address} {c : Ixon.Constant}
    {r : ConstRef Address} (hProj : isProjInfo c.info = true)
    (hRes : resolveSource store a c = some r) :
    singletonAt store r = none := by
  unfold resolveSource at hRes
  cases hi : c.info with
  | defn _ | recr _ | axio _ | quot _ | muts _ => simp [isProjInfo, hi] at hProj
  | dPrj p =>
    simp only [hi, bind, Option.bind, guard, pure] at hRes
    cases he : emptyTables c with
    | false => simp [he] at hRes
    | true =>
      simp only [he, ↓reduceIte] at hRes
      cases hsb : store p.block with
      | none => simp [hsb] at hRes
      | some bc =>
        simp only [hsb] at hRes
        cases hbi : bc.info with
        | muts ms =>
          simp only [hbi] at hRes
          cases hm : ms[p.idx.toNat]? with
          | none => simp [hm] at hRes
          | some mc =>
            simp only [hm] at hRes
            cases mc with
            | defn _ => simp only [Option.some.injEq] at hRes; subst hRes; cases p.idx.toNat <;> simp [singletonAt, hsb, hbi]
            | _ => simp at hRes
        | _ => simp [hbi] at hRes
  | iPrj p =>
    simp only [hi, bind, Option.bind, guard, pure] at hRes
    cases he : emptyTables c with
    | false => simp [he] at hRes
    | true =>
      simp only [he, ↓reduceIte] at hRes
      cases hsb : store p.block with
      | none => simp [hsb] at hRes
      | some bc =>
        simp only [hsb] at hRes
        cases hbi : bc.info with
        | muts ms =>
          simp only [hbi] at hRes
          cases hm : ms[p.idx.toNat]? with
          | none => simp [hm] at hRes
          | some mc =>
            simp only [hm] at hRes
            cases mc with
            | indc _ => simp only [Option.some.injEq] at hRes; subst hRes; cases p.idx.toNat <;> simp [singletonAt, hsb, hbi]
            | _ => simp at hRes
        | _ => simp [hbi] at hRes
  | rPrj p =>
    simp only [hi, bind, Option.bind, guard, pure] at hRes
    cases he : emptyTables c with
    | false => simp [he] at hRes
    | true =>
      simp only [he, ↓reduceIte] at hRes
      cases hsb : store p.block with
      | none => simp [hsb] at hRes
      | some bc =>
        simp only [hsb] at hRes
        cases hbi : bc.info with
        | muts ms =>
          simp only [hbi] at hRes
          cases hm : ms[p.idx.toNat]? with
          | none => simp [hm] at hRes
          | some mc =>
            simp only [hm] at hRes
            cases mc with
            | recr _ => simp only [Option.some.injEq] at hRes; subst hRes; cases p.idx.toNat <;> simp [singletonAt, hsb, hbi]
            | _ => simp at hRes
        | _ => simp [hbi] at hRes
  | cPrj p =>
    simp only [hi, bind, Option.bind, guard, pure] at hRes
    cases he : emptyTables c with
    | false => simp [he] at hRes
    | true =>
      simp only [he, ↓reduceIte] at hRes
      cases hsb : store p.block with
      | none => simp [hsb] at hRes
      | some bc =>
        simp only [hsb] at hRes
        cases hbi : bc.info with
        | muts ms =>
          simp only [hbi] at hRes
          cases hm : ms[p.idx.toNat]? with
          | none => simp [hm] at hRes
          | some mc =>
            simp only [hm] at hRes
            cases mc with
            | indc ind =>
              simp only at hRes
              cases hct : ind.ctors[p.cidx.toNat]? with
              | none => simp [hct] at hRes
              | some ct =>
                simp only [hct] at hRes
                cases hci : (ct.cidx == p.cidx) with
                | false => simp [hci] at hRes
                | true => simp only [hci, ↓reduceIte, Option.some.injEq] at hRes; subst hRes; rfl
            | _ => simp at hRes
        | _ => simp [hbi] at hRes

private theorem keysAddressProj_step_sound {store : Store}
    (xs : List (Address × Ixon.Constant)) (hStore : ∀ p ∈ xs, store p.1 = some p.2)
    (m : Std.HashMap (ConstRef Address) Address)
    (hm : ∀ r a, m[r]? = some a → resolve store a = some r) :
    ∀ r a, (xs.foldl (fun mp (x, c) =>
      if isProjInfo c.info then
        match resolveSource store x c with
        | some ref => if mp.contains ref then mp else mp.insert ref x
        | none => mp
      else mp) m)[r]? = some a → resolve store a = some r := by
  induction xs generalizing m with
  | nil => exact hm
  | cons p rest ih =>
    have hp := hStore p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, store q.1 = some q.2 := fun q hq => hStore q (List.mem_cons_of_mem p hq)
    dsimp only [List.foldl]
    apply ih hrest
    intro r a ha
    by_cases hP : isProjInfo p.2.info = true
    · simp only [hP, ↓reduceIte] at ha
      cases hr : resolveSource store p.1 p.2 with
      | none => rw [hr] at ha; exact hm r a ha
      | some ref =>
        rw [hr] at ha
        by_cases hc : m.contains ref = true
        · simp only [hc, ↓reduceIte] at ha; exact hm r a ha
        · have hcF : m.contains ref = false := Bool.eq_false_iff.mpr hc
          simp only [hcF, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert] at ha
          by_cases heq : (ref == r) = true
          · simp only [heq, ↓reduceIte, Option.some.injEq] at ha
            subst ha; rw [← eq_of_beq heq]; unfold resolve; rw [hp]; exact hr
          · have hne : (ref == r) = false := Bool.eq_false_iff.mpr heq
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at ha
            exact hm r a ha
    · have hPF : isProjInfo p.2.info = false := Bool.eq_false_iff.mpr hP
      simp only [hPF, Bool.false_eq_true, ↓reduceIte] at ha
      exact hm r a ha

private theorem keysAddressProj_nonSingleton_eq {store : Store}
    (xs : List (Address × Ixon.Constant)) (hStore : ∀ p ∈ xs, store p.1 = some p.2)
    (r : ConstRef Address) (hNotSing : singletonAt store r = none)
    (m₁ m₂ : Std.HashMap (ConstRef Address) Address) (h : m₁[r]? = m₂[r]?) :
    (xs.foldl (fun mp (x, c) =>
      if isProjInfo c.info then
        match resolveSource store x c with
        | some ref => if mp.contains ref then mp else mp.insert ref x
        | none => mp
      else mp) m₁)[r]? =
    (xs.foldl (fun mp (x, _) =>
      match resolve store x with
      | some ref => if mp.contains ref then mp else mp.insert ref x
      | none => mp) m₂)[r]? := by
  induction xs generalizing m₁ m₂ with
  | nil => exact h
  | cons p rest ih =>
    have hp := hStore p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, store q.1 = some q.2 := fun q hq => hStore q (List.mem_cons_of_mem p hq)
    dsimp only [List.foldl]
    apply ih hrest
    by_cases hP : isProjInfo p.2.info = true
    · simp only [hP, ↓reduceIte]
      rw [← resolveSource_eq_resolve hp]
      cases hres : resolveSource store p.1 p.2 with
      | none => exact h
      | some ref =>
        by_cases heq : (ref == r) = true
        · have href : ref = r := eq_of_beq heq
          subst href
          have hc : m₁.contains ref = m₂.contains ref := by
            simp only [Std.HashMap.contains_eq_isSome_getElem?, h]
          dsimp only
          rw [hc]
          by_cases hc2 : m₂.contains ref = true
          · simp only [hc2, ↓reduceIte, h]
          · have hc2F : m₂.contains ref = false := Bool.eq_false_iff.mpr hc2
            simp only [hc2F, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert, heq]
        · have hne : (ref == r) = false := Bool.eq_false_iff.mpr heq
          by_cases hc1 : m₁.contains ref = true <;> by_cases hc2 : m₂.contains ref = true <;>
            simp [hc1, hc2, Std.HashMap.getElem?_insert, hne, h]
    · have hPF : isProjInfo p.2.info = false := Bool.eq_false_iff.mpr hP
      simp only [hPF, Bool.false_eq_true, ↓reduceIte]
      cases hi : p.2.info with
      | dPrj _ | iPrj _ | rPrj _ | cPrj _ => simp [isProjInfo, hi] at hPF
      | muts _ =>
        have hnone : resolve store p.1 = none := by
          unfold resolve; rw [hp]; dsimp only [bind, Option.bind]; unfold resolveSource; rw [hi]
        rw [hnone]; exact h
      | defn _ | recr _ | axio _ | quot _ =>
        have hres : resolve store p.1 = some (.member p.1 0) := by
          unfold resolve; rw [hp]; dsimp only [bind, Option.bind]; unfold resolveSource; rw [hi]
        rw [hres]
        have hne : ((ConstRef.member p.1 0) == r) = false := by
          apply beq_false_of_ne
          intro heq; subst heq
          unfold singletonAt at hNotSing
          simp [hp, hi] at hNotSing
        by_cases hc2 : m₂.contains (.member p.1 0) = true <;>
          simp [hc2, Std.HashMap.getElem?_insert, hne, h]

private theorem keysAddressProj_singleton_none {store : Store}
    (xs : List (Address × Ixon.Constant))
    (r : ConstRef Address) {b : Address} (hSing : singletonAt store r = some b)
    (m : Std.HashMap (ConstRef Address) Address) (hm : m[r]? = none) :
    (xs.foldl (fun mp (x, c) =>
      if isProjInfo c.info then
        match resolveSource store x c with
        | some ref => if mp.contains ref then mp else mp.insert ref x
        | none => mp
      else mp) m)[r]? = none := by
  induction xs generalizing m with
  | nil => exact hm
  | cons p rest ih =>
    dsimp only [List.foldl]
    apply ih
    by_cases hP : isProjInfo p.2.info = true
    · simp only [hP, ↓reduceIte]
      cases hres : resolveSource store p.1 p.2 with
      | none => exact hm
      | some ref =>
        have hne : (ref == r) = false := by
          apply beq_false_of_ne
          intro heq; subst heq
          have hns := resolveSource_proj_not_singleton hP hres
          rw [hSing] at hns; cases hns
        by_cases hc : m.contains ref = true <;> simp [hc, Std.HashMap.getElem?_insert, hne, hm]
    · simp [hP, hm]

private theorem resolve_eq_singleton_addr {store : Store} {r : ConstRef Address} {a b : Address}
    (hSing : singletonAt store r = some b) (hRes : resolve store a = some r) :
    a = b := by
  unfold singletonAt at hSing
  cases r with
  | ctor _ _ _ => cases hSing
  | member bk idx =>
    cases idx with
    | succ _ => cases hSing
    | zero =>
      dsimp only [bind, Option.bind] at hSing
      cases hsb : store bk with
      | none => simp [hsb] at hSing
      | some bc =>
        simp only [hsb] at hSing
        cases hbi : bc.info <;> simp only [hbi] at hSing
        all_goals try cases hSing
        all_goals
          unfold resolve at hRes
          dsimp only [bind, Option.bind] at hRes
          cases hsa : store a with
          | none => simp [hsa] at hRes
          | some ac =>
            simp only [hsa] at hRes
            by_cases hP : isProjInfo ac.info = true
            · have hns := resolveSource_proj_not_singleton hP hRes
              unfold singletonAt at hns
              simp [hsb, hbi] at hns
            · cases hai : ac.info with
              | dPrj _ | iPrj _ | rPrj _ | cPrj _ => simp [isProjInfo, hai] at hP
              | muts _ => unfold resolveSource at hRes; rw [hai] at hRes; cases hRes
              | defn _ | recr _ | axio _ | quot _ =>
                unfold resolveSource at hRes; rw [hai] at hRes
                cases hRes; rfl

private theorem keysAddressProjFast_sound_and_addressOf {store mutsStore : Store}
    {fm : Std.HashMap Address Ixon.Constant}
    (hMuts : ∀ (a : Address),
      (match mutsStore a with | some c => if isMutsInfo c.info then some c else none | none => none) =
      (match store a with | some c => if isMutsInfo c.info then some c else none | none => none))
    (recArr fbExtra : Array (Address × Ixon.Constant))
    (hRecStore : ∀ p ∈ recArr.toList, store p.1 = some p.2)
    (hFbStore : ∀ p ∈ fbExtra.toList, store p.1 = fm[p.1]?)
    (roles : Bindings .anon) (reconstruct : ConstRef Address → Option Address) :
    (∀ r a, (keysAddressProjFast mutsStore fm recArr fbExtra)[r]? = some a → resolve store a = some r) ∧
    (∀ (r : ConstRef Address),
      ((match (keysAddressProjFast mutsStore fm recArr fbExtra)[r]? with
        | some a => pure a
        | none => match singletonAt store r with
          | some a => pure a
          | none => match reconstruct r with
            | some a => pure a
            | none => declined s!"a member of block {r.block} has no projection record") : ReadM Address) =
      (match (keysAddressFold store (recArr ++ fbExtra))[r]? with
       | some a => pure a
       | none => match singletonAt store r with
         | some a => pure a
         | none => match reconstruct r with
           | some a => pure a
           | none => declined s!"a member of block {r.block} has no projection record")) := by
  have hResMuts : ∀ a c, resolveSource mutsStore a c = resolveSource store a c :=
    resolveSource_muts_congr hMuts
  have hEqFull : keysAddressProjFast mutsStore fm recArr fbExtra =
      let m1 := recArr.toList.foldl (init := Std.HashMap.emptyWithCapacity (recArr.size / 4 + 64)) fun mp (a, c) =>
        if isProjInfo c.info then
          match resolveSource store a c with
          | some r => if mp.contains r then mp else mp.insert r a
          | none => mp
        else mp
      fbExtra.toList.foldl (init := m1) fun mp (a, _) =>
        match resolve store a with
        | some r => if mp.contains r then mp else mp.insert r a
        | none => mp := by
    unfold keysAddressProjFast
    have hm1 : recArr.foldl (init := Std.HashMap.emptyWithCapacity (recArr.size / 4 + 64)) (fun mp (a, c) =>
        if isProjInfo c.info then
          match resolveSource mutsStore a c with
          | some r => if mp.contains r then mp else mp.insert r a
          | none => mp
        else mp) =
      recArr.toList.foldl (init := Std.HashMap.emptyWithCapacity (recArr.size / 4 + 64)) (fun mp (a, c) =>
        if isProjInfo c.info then
          match resolveSource store a c with
          | some r => if mp.contains r then mp else mp.insert r a
          | none => mp
        else mp) := by
      rw [← Array.foldl_toList]; simp only [hResMuts]
    rw [hm1]
    split
    · next hemp =>
      have hnil : fbExtra.toList = [] := by rw [Array.isEmpty_iff.mp hemp]
      rw [hnil, List.foldl_nil]
    · rw [← Array.foldl_toList (xs := fbExtra)]
      have hfb : ∀ (xs : List (Address × Ixon.Constant)) (hxs : ∀ p ∈ xs, store p.1 = fm[p.1]?)
          (acc : Std.HashMap (ConstRef Address) Address),
          xs.foldl (fun mp (a, _) => match fm[a]? with
            | some c => match resolveSource mutsStore a c with
              | some r => if mp.contains r then mp else mp.insert r a
              | none => mp
            | none => mp) acc =
          xs.foldl (fun mp (a, _) => match resolve store a with
            | some r => if mp.contains r then mp else mp.insert r a
            | none => mp) acc := by
        intro xs
        induction xs with
        | nil => intro _ _; rfl
        | cons p rest ih =>
          intro hxs acc
          have hp := hxs p (List.mem_cons_self ..)
          have hstep : (match fm[p.1]? with
            | some c => match resolveSource mutsStore p.1 c with
              | some r => if acc.contains r then acc else acc.insert r p.1
              | none => acc
            | none => acc) =
            (match resolve store p.1 with
            | some r => if acc.contains r then acc else acc.insert r p.1
            | none => acc) := by
            unfold resolve; rw [hp]; dsimp only [bind, Option.bind]
            cases fm[p.1]? with
            | none => rfl
            | some c => dsimp only; rw [hResMuts]
          simp only [List.foldl_cons, hstep]
          exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq)) _
      exact hfb fbExtra.toList hFbStore _
  have hSound : ∀ r a, (keysAddressProjFast mutsStore fm recArr fbExtra)[r]? = some a → resolve store a = some r := by
    rw [hEqFull]
    have hm1Sound := keysAddressProj_step_sound recArr.toList hRecStore
      (Std.HashMap.emptyWithCapacity (recArr.size / 4 + 64)) (fun _ _ h => by simp at h)
    have hFbSound : ∀ (xs : List (Address × Ixon.Constant)) (acc : Std.HashMap (ConstRef Address) Address),
        (∀ r a, acc[r]? = some a → resolve store a = some r) →
        ∀ r a, (xs.foldl (fun mp (x, _) => match resolve store x with
          | some ref => if mp.contains ref then mp else mp.insert ref x
          | none => mp) acc)[r]? = some a → resolve store a = some r := by
      intro xs
      induction xs with
      | nil => intro acc h; exact h
      | cons p rest ih =>
        intro acc h
        dsimp only [List.foldl]
        apply ih
        intro r a ha
        cases hres : resolve store p.1 with
        | none => rw [hres] at ha; exact h r a ha
        | some ref =>
          rw [hres] at ha
          by_cases hc : acc.contains ref = true
          · simp only [hc, ↓reduceIte] at ha; exact h r a ha
          · have hcF : acc.contains ref = false := Bool.eq_false_iff.mpr hc
            simp only [hcF, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert] at ha
            by_cases heq : (ref == r) = true
            · simp only [heq, ↓reduceIte, Option.some.injEq] at ha
              subst ha; rw [← eq_of_beq heq]; exact hres
            · have hne : (ref == r) = false := Bool.eq_false_iff.mpr heq
              simp only [hne, Bool.false_eq_true, ↓reduceIte] at ha
              exact h r a ha
    exact hFbSound fbExtra.toList _ hm1Sound
  refine ⟨hSound, fun r => ?_⟩
  cases hSing : singletonAt store r with
  | some b =>
    have hFullSound : ∀ a, (keysAddressFold store (recArr ++ fbExtra))[r]? = some a → resolve store a = some r := by
      intro a ha
      have hKf := keysOf_fields store roles (recArr ++ fbExtra)
      exact (keysOf store roles (recArr ++ fbExtra)).address_sound r a (by rw [hKf.2]; exact ha)
    cases h1 : (keysAddressProjFast mutsStore fm recArr fbExtra)[r]? <;>
    cases h2 : (keysAddressFold store (recArr ++ fbExtra))[r]?
    · rfl
    · next a2 =>
      have heq := resolve_eq_singleton_addr hSing (hFullSound a2 h2)
      subst heq; rfl
    · next a1 =>
      have heq := resolve_eq_singleton_addr hSing (hSound r a1 h1)
      subst heq; rfl
    · next a1 a2 =>
      have heq1 := resolve_eq_singleton_addr hSing (hSound r a1 h1)
      have heq2 := resolve_eq_singleton_addr hSing (hFullSound a2 h2)
      subst heq1; subst heq2; rfl
  | none =>
    have hMapEq : (keysAddressProjFast mutsStore fm recArr fbExtra)[r]? =
        (keysAddressFold store (recArr ++ fbExtra))[r]? := by
      rw [hEqFull]
      unfold keysAddressFold
      rw [← Array.foldl_toList, Array.toList_append, List.foldl_append]
      have hm1Eq := keysAddressProj_nonSingleton_eq recArr.toList hRecStore r hSing
        (Std.HashMap.emptyWithCapacity (recArr.size / 4 + 64)) {} (by simp)
      have hFbStep : ∀ (xs : List (Address × Ixon.Constant))
          (m₁ m₂ : Std.HashMap (ConstRef Address) Address),
          m₁[r]? = m₂[r]? →
          (xs.foldl (fun mp (x, _) => match resolve store x with
            | some ref => if mp.contains ref then mp else mp.insert ref x
            | none => mp) m₁)[r]? =
          (xs.foldl (fun mp (x, _) => match resolve store x with
            | some ref => if mp.contains ref then mp else mp.insert ref x
            | none => mp) m₂)[r]? := by
        intro xs
        induction xs with
        | nil => intro _ _ h; exact h
        | cons p rest ih =>
          intro m₁ m₂ h
          dsimp only [List.foldl]
          apply ih
          cases hres : resolve store p.1 with
          | none => exact h
          | some ref =>
            by_cases heq : (ref == r) = true
            · have href : ref = r := eq_of_beq heq
              subst href
              have hc : m₁.contains ref = m₂.contains ref := by
                simp only [Std.HashMap.contains_eq_isSome_getElem?, h]
              dsimp only
              rw [hc]
              by_cases hc2 : m₂.contains ref = true
              · simp only [hc2, ↓reduceIte, h]
              · have hc2F : m₂.contains ref = false := Bool.eq_false_iff.mpr hc2
                simp only [hc2F, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert, heq]
            · have hne : (ref == r) = false := Bool.eq_false_iff.mpr heq
              by_cases hc1 : m₁.contains ref = true <;> by_cases hc2 : m₂.contains ref = true <;>
                simp [hc1, hc2, Std.HashMap.getElem?_insert, hne, h]
      exact hFbStep fbExtra.toList _ _ hm1Eq
    rw [hMapEq]

/-- Pre-sized `keysByAddress` taking `mutsStore` + `fm` so it never reads `m`
and runs 100% concurrently with `recordMapFastNodup` in Stage 1! -/
private def keysByAddressFastMuts (mutsStore : Store) (roles : Bindings .anon)
    (fm : Std.HashMap Address Ixon.Constant)
    (recArr fbExtra : Array (Address × Ixon.Constant)) : Std.HashMap Address (CName .anon) :=
  let cap := recArr.size + fbExtra.size
  let m1 := recArr.foldl (init := Std.HashMap.emptyWithCapacity cap) fun mp (a, c) =>
    match keyOfSource mutsStore roles a c with
    | some key => mp.insert a key
    | none => mp
  if fbExtra.isEmpty then m1
  else fbExtra.foldl (init := m1) fun mp (a, _) =>
    match fm[a]? with
    | some c =>
      match keyOfSource mutsStore roles a c with
      | some key => if mp.contains a then mp else mp.insert a key
      | none => mp
    | none => mp

private theorem keysByAddressFastMuts_getElem? {store mutsStore : Store}
    (hMuts : ∀ (a : Address),
      (match mutsStore a with | some c => if isMutsInfo c.info then some c else none | none => none) =
      (match store a with | some c => if isMutsInfo c.info then some c else none | none => none))
    (roles : Bindings .anon) (fm : Std.HashMap Address Ixon.Constant)
    (recArr fbExtra : Array (Address × Ixon.Constant))
    (hNodup : (recArr.toList.map Prod.fst).Nodup)
    (hRecStore : ∀ p ∈ recArr.toList, store p.1 = some p.2)
    (hFbStore : ∀ p ∈ fbExtra.toList, store p.1 = fm[p.1]?) (a : Address) :
    (keysByAddressFastMuts mutsStore roles fm recArr fbExtra)[a]? =
      (keysByAddressFold store roles (recArr ++ fbExtra))[a]? := by
  have hResMuts : ∀ x c, resolveSource mutsStore x c = resolveSource store x c :=
    resolveSource_muts_congr hMuts
  have hKeyMuts : ∀ x c, keyOfSource mutsStore roles x c = keyOfSource store roles x c := by
    intro x c; unfold keyOfSource; rw [hResMuts]
  have hEq : keysByAddressFastMuts mutsStore roles fm recArr fbExtra =
      keysByAddressFast store roles recArr fbExtra := by
    unfold keysByAddressFastMuts keysByAddressFast
    simp only [hKeyMuts]
    split
    · rfl
    · rw [← Array.foldl_toList (xs := fbExtra), ← Array.foldl_toList (xs := fbExtra)]
      have hfb : ∀ (xs : List (Address × Ixon.Constant)) (hxs : ∀ p ∈ xs, store p.1 = fm[p.1]?)
          (acc : Std.HashMap Address (CName .anon)),
          xs.foldl (fun mp (x, _) => match fm[x]? with
            | some c => match keyOfSource store roles x c with
              | some key => if mp.contains x then mp else mp.insert x key
              | none => mp
            | none => mp) acc =
          xs.foldl (fun mp (x, _) => match keyOfAddress store roles x with
            | some key => if mp.contains x then mp else mp.insert x key
            | none => mp) acc := by
        intro xs
        induction xs with
        | nil => intro _ _; rfl
        | cons p rest ih =>
          intro hxs acc
          have hp := hxs p (List.mem_cons_self ..)
          have hstep : (match fm[p.1]? with
            | some c => match keyOfSource store roles p.1 c with
              | some key => if acc.contains p.1 then acc else acc.insert p.1 key
              | none => acc
            | none => acc) =
            (match keyOfAddress store roles p.1 with
            | some key => if acc.contains p.1 then acc else acc.insert p.1 key
            | none => acc) := by
            cases hfm : fm[p.1]? with
            | none =>
              have hnone : keyOfAddress store roles p.1 = none := by
                unfold keyOfAddress resolve; rw [hp, hfm]; rfl
              rw [hnone]
            | some c =>
              have hst : store p.1 = some c := hp.trans hfm
              dsimp only
              rw [keyOfSource_eq_keyOfAddress hst]
          simp only [List.foldl_cons, hstep]
          exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq)) _
      exact hfb fbExtra.toList hFbStore _
  rw [hEq]
  exact keysByAddressFast_getElem? store roles recArr fbExtra hNodup hRecStore a

/-- 6.5× smaller `keys.byAddress` (~15k projections + role-bound + `fbExtra`,
skipping ~83k plain singletons whose `memberKeyAt` defaults to `Key.id a`) built
simultaneously with a 16 KiB `bitBloom16k` covering every key in `byA` AND every
role-bound singleton block (`roles.names`). -/
private def keysByAddressNonTriv (mutsStore : Store) (roles : Bindings .anon)
    (fm : Std.HashMap Address Ixon.Constant)
    (recArr fbExtra : Array (Address × Ixon.Constant)) :
    Std.HashMap Address (CName .anon) × ByteArray :=
  let cap := recArr.size / 4 + 128
  let b0 : ByteArray :=
    roles.names.toList.foldl (init := bitBloomEmpty) fun b (r, _) => bitBloomInsert b r.block
  let (m1, b1) := recArr.foldl (init := (Std.HashMap.emptyWithCapacity cap, b0)) fun (mp, bl) (a, c) =>
    if isProjInfo c.info then
      match keyOfSource mutsStore roles a c with
      | some key => (mp.insert a key, bitBloomInsert bl a)
      | none => (mp, bl)
    else if isSingletonInfo c.info then
      match roles.names[ConstRef.member a 0]? with
      | some key => (mp.insert a key, bitBloomInsert bl a)
      | none => (mp, bl)
    else (mp, bl)
  if fbExtra.isEmpty then (m1, b1)
  else fbExtra.foldl (init := (m1, b1)) fun (mp, bl) (a, _) =>
    match fm[a]? with
    | some c =>
      match keyOfSource mutsStore roles a c with
      | some key =>
        if mp.contains a then (mp, bl) else (mp.insert a key, bitBloomInsert bl a)
      | none => (mp, bl)
    | none => (mp, bl)

/-- Explicit-capacity variant of `keysByAddressNonTriv` for folding over pre-filtered
non-trivial records (`nonTrivRecs`, ~15.1k instead of 98k — skipping ~83k `ConstRef.member`
allocations and `roles.names` probes!). -/
private def keysByAddressNonTrivCap (mutsStore : Store) (roles : Bindings .anon)
    (fm : Std.HashMap Address Ixon.Constant)
    (recArr fbExtra : Array (Address × Ixon.Constant)) (cap : Nat) :
    Std.HashMap Address (CName .anon) × ByteArray :=
  let b0 : ByteArray :=
    roles.names.toList.foldl (init := bitBloomEmpty) fun b (r, _) => bitBloomInsert b r.block
  let (m1, b1) := recArr.foldl (init := (Std.HashMap.emptyWithCapacity cap, b0)) fun (mp, bl) (a, c) =>
    if isProjInfo c.info then
      match keyOfSource mutsStore roles a c with
      | some key => (mp.insert a key, bitBloomInsert bl a)
      | none => (mp, bl)
    else if isSingletonInfo c.info then
      match roles.names[ConstRef.member a 0]? with
      | some key => (mp.insert a key, bitBloomInsert bl a)
      | none => (mp, bl)
    else (mp, bl)
  if fbExtra.isEmpty then (m1, b1)
  else fbExtra.foldl (init := (m1, b1)) fun (mp, bl) (a, _) =>
    match fm[a]? with
    | some c =>
      match keyOfSource mutsStore roles a c with
      | some key =>
        if mp.contains a then (mp, bl) else (mp.insert a key, bitBloomInsert bl a)
      | none => (mp, bl)
    | none => (mp, bl)

private theorem keysByAddressNonTrivCap_eq_filter (mutsStore : Store) (roles : Bindings .anon)
    (fm : Std.HashMap Address Ixon.Constant)
    (recArr filt fbExtra : Array (Address × Ixon.Constant)) (p : Address × Ixon.Constant → Bool)
    (hFilt : filt.toList = recArr.toList.filter p)
    (hKeep : ∀ x ∈ recArr.toList, p x = false →
      isProjInfo x.2.info = false ∧
      (isSingletonInfo x.2.info = true → roles.names[ConstRef.member x.1 0]? = none)) :
    keysByAddressNonTrivCap mutsStore roles fm filt fbExtra (recArr.size / 4 + 128) =
      keysByAddressNonTriv mutsStore roles fm recArr fbExtra := by
  unfold keysByAddressNonTrivCap keysByAddressNonTriv
  have hFold : ∀ (xs : List (Address × Ixon.Constant))
      (hxs : ∀ x ∈ xs, p x = false →
        isProjInfo x.2.info = false ∧
        (isSingletonInfo x.2.info = true → roles.names[ConstRef.member x.1 0]? = none))
      (acc : Std.HashMap Address (CName .anon) × ByteArray),
      (xs.filter p).foldl (fun (mp, bl) (a, c) =>
        if isProjInfo c.info then
          match keyOfSource mutsStore roles a c with
          | some key => (mp.insert a key, bitBloomInsert bl a)
          | none => (mp, bl)
        else if isSingletonInfo c.info then
          match roles.names[ConstRef.member a 0]? with
          | some key => (mp.insert a key, bitBloomInsert bl a)
          | none => (mp, bl)
        else (mp, bl)) acc =
      xs.foldl (fun (mp, bl) (a, c) =>
        if isProjInfo c.info then
          match keyOfSource mutsStore roles a c with
          | some key => (mp.insert a key, bitBloomInsert bl a)
          | none => (mp, bl)
        else if isSingletonInfo c.info then
          match roles.names[ConstRef.member a 0]? with
          | some key => (mp.insert a key, bitBloomInsert bl a)
          | none => (mp, bl)
        else (mp, bl)) acc := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons x rest ih =>
      intro hxs acc
      have hRest : ∀ y ∈ rest, p y = false →
          isProjInfo y.2.info = false ∧
          (isSingletonInfo y.2.info = true → roles.names[ConstRef.member y.1 0]? = none) :=
        fun y hy => hxs y (List.mem_cons_of_mem x hy)
      rw [List.filter_cons, List.foldl_cons]
      cases hp : p x with
      | true =>
        simp only [↓reduceIte, List.foldl_cons]
        exact ih hRest _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hNotP, hSingNone⟩ := hxs x (List.mem_cons_self ..) hp
        simp only [hNotP, Bool.false_eq_true, ↓reduceIte]
        cases hS : isSingletonInfo x.2.info with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih hRest acc
        | true =>
          simp only [↓reduceIte, hSingNone hS]
          exact ih hRest acc
  dsimp only
  have hm1 : filt.foldl (init := ((Std.HashMap.emptyWithCapacity (recArr.size / 4 + 128) : Std.HashMap Address (CName .anon)),
      roles.names.toList.foldl (init := bitBloomEmpty) fun b (r, _) => bitBloomInsert b r.block))
      (fun (mp, bl) (a, c) =>
        if isProjInfo c.info then
          match keyOfSource mutsStore roles a c with
          | some key => (mp.insert a key, bitBloomInsert bl a)
          | none => (mp, bl)
        else if isSingletonInfo c.info then
          match roles.names[ConstRef.member a 0]? with
          | some key => (mp.insert a key, bitBloomInsert bl a)
          | none => (mp, bl)
        else (mp, bl)) =
      recArr.foldl (init := ((Std.HashMap.emptyWithCapacity (recArr.size / 4 + 128) : Std.HashMap Address (CName .anon)),
      roles.names.toList.foldl (init := bitBloomEmpty) fun b (r, _) => bitBloomInsert b r.block))
      (fun (mp, bl) (a, c) =>
        if isProjInfo c.info then
          match keyOfSource mutsStore roles a c with
          | some key => (mp.insert a key, bitBloomInsert bl a)
          | none => (mp, bl)
        else if isSingletonInfo c.info then
          match roles.names[ConstRef.member a 0]? with
          | some key => (mp.insert a key, bitBloomInsert bl a)
          | none => (mp, bl)
        else (mp, bl)) := by
    rw [← Array.foldl_toList, ← Array.foldl_toList, hFilt]
    exact hFold recArr.toList hKeep _
  rw [hm1]

private theorem keysByAddressNonTriv_rec_spec {store : Store} (roles : Bindings .anon)
    (xs : List (Address × Ixon.Constant))
    (hNodup : (xs.map Prod.fst).Nodup)
    (hStore : ∀ p ∈ xs, store p.1 = some p.2)
    (m1 m2 : Std.HashMap Address (CName .anon)) (bl : ByteArray)
    (hBlSz : bl.size = bitBloomBytes)
    (hSound : ∀ a k, m1[a]? = some k → keyOfAddress store roles a = some k)
    (hBlIn : ∀ a, (m1.contains a = true ∨ roles.names.contains (ConstRef.member a 0) = true) →
      bitBloomMayContain bl a = true)
    (hNotIn1 : ∀ p ∈ xs, m1[p.1]? = none)
    (hNotIn2 : ∀ p ∈ xs, m2[p.1]? = none)
    (hAgree : ∀ a, m1[a]?.getD (Key.id (md := .anon) a) = m2[a]?.getD (Key.id (md := .anon) a)) :
    let res := xs.foldl (fun (mp, b) (a, c) =>
      if isProjInfo c.info then
        match keyOfSource store roles a c with
        | some key => (mp.insert a key, bitBloomInsert b a)
        | none => (mp, b)
      else if isSingletonInfo c.info then
        match roles.names[ConstRef.member a 0]? with
        | some key => (mp.insert a key, bitBloomInsert b a)
        | none => (mp, b)
      else (mp, b)) (m1, bl)
    let r2 := xs.foldl (fun mp (a, _) =>
      match keyOfAddress store roles a with
      | some key => if mp.contains a then mp else mp.insert a key
      | none => mp) m2
    res.2.size = bitBloomBytes ∧
    (∀ a k, res.1[a]? = some k → keyOfAddress store roles a = some k) ∧
    (∀ a, (res.1.contains a = true ∨ roles.names.contains (ConstRef.member a 0) = true) →
      bitBloomMayContain res.2 a = true) ∧
    (∀ a, res.1[a]?.getD (Key.id (md := .anon) a) = r2[a]?.getD (Key.id (md := .anon) a)) := by
  induction xs generalizing m1 m2 bl with
  | nil => exact ⟨hBlSz, hSound, hBlIn, hAgree⟩
  | cons p rest ih =>
    rcases p with ⟨a0, c0⟩
    rw [List.map_cons, List.nodup_cons] at hNodup
    have hpSt : store a0 = some c0 := hStore (a0, c0) (List.mem_cons_self ..)
    have hrestSt : ∀ q ∈ rest, store q.1 = some q.2 := fun q hq => hStore q (List.mem_cons_of_mem _ hq)
    have hNotIn1R : ∀ q ∈ rest, m1[q.1]? = none := fun q hq => hNotIn1 q (List.mem_cons_of_mem _ hq)
    have hNotIn2R : ∀ q ∈ rest, m2[q.1]? = none := fun q hq => hNotIn2 q (List.mem_cons_of_mem _ hq)
    have hm2a0 : m2.contains a0 = false := by
      rw [Std.HashMap.contains_eq_isSome_getElem?, hNotIn2 (a0, c0) (List.mem_cons_self ..)]; rfl
    have hNeq : ∀ q ∈ rest, (a0 == q.1) = false := fun q hq =>
      beq_false_of_ne fun heq => hNodup.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
    dsimp only
    rw [List.foldl_cons, List.foldl_cons]
    dsimp only
    by_cases hP : isProjInfo c0.info = true
    · simp only [hP, ↓reduceIte, keyOfSource_eq_keyOfAddress hpSt, hm2a0, Bool.false_eq_true]
      cases hk : keyOfAddress store roles a0 with
      | none => exact ih hNodup.2 hrestSt m1 m2 bl hBlSz hSound hBlIn hNotIn1R hNotIn2R hAgree
      | some key =>
        refine ih hNodup.2 hrestSt (m1.insert a0 key) (m2.insert a0 key) (bitBloomInsert bl a0)
          ((bitBloomInsert_size bl a0).trans hBlSz) ?_ ?_ ?_ ?_ ?_
        · intro a k ha
          rw [Std.HashMap.getElem?_insert] at ha
          split at ha
          · next he => cases ha; rw [← eq_of_beq he]; exact hk
          · exact hSound a k ha
        · intro a ha
          rcases ha with hIn | hRole
          · rw [Std.HashMap.contains_insert, Bool.or_eq_true] at hIn
            rcases hIn with hEq | hOld
            · rw [← eq_of_beq hEq]; exact bitBloomMayContain_self bl hBlSz a0
            · exact bitBloomMayContain_mono bl a0 a (hBlIn a (Or.inl hOld))
          · exact bitBloomMayContain_mono bl a0 a (hBlIn a (Or.inr hRole))
        · intro q hq; rw [Std.HashMap.getElem?_insert, hNeq q hq]; exact hNotIn1R q hq
        · intro q hq; rw [Std.HashMap.getElem?_insert, hNeq q hq]; exact hNotIn2R q hq
        · intro a; rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
          split
          · rfl
          · exact hAgree a
    · have hPF : isProjInfo c0.info = false := Bool.eq_false_iff.mpr hP
      simp only [hPF, Bool.false_eq_true, ↓reduceIte]
      by_cases hS : isSingletonInfo c0.info = true
      · simp only [hS, ↓reduceIte]
        have hRes0 : resolve store a0 = some (ConstRef.member a0 0) := resolve_of_singleton hpSt hS
        have hKey0 : keyOfAddress store roles a0 =
            match roles.names[ConstRef.member a0 0]? with
            | some k => some k
            | none => some (Key.id (md := .anon) a0) := by
          unfold keyOfAddress; rw [hRes0]; dsimp only [bind, Option.bind]
          cases roles.names[ConstRef.member a0 0]? <;> rfl
        rw [hKey0, hm2a0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hrn : roles.names[ConstRef.member a0 0]? with
        | some key =>
          refine ih hNodup.2 hrestSt (m1.insert a0 key) (m2.insert a0 key) (bitBloomInsert bl a0)
            ((bitBloomInsert_size bl a0).trans hBlSz) ?_ ?_ ?_ ?_ ?_
          · intro a k ha
            rw [Std.HashMap.getElem?_insert] at ha
            split at ha
            · next he => cases ha; rw [← eq_of_beq he, hKey0, hrn]
            · exact hSound a k ha
          · intro a ha
            rcases ha with hIn | hRole
            · rw [Std.HashMap.contains_insert, Bool.or_eq_true] at hIn
              rcases hIn with hEq | hOld
              · rw [← eq_of_beq hEq]; exact bitBloomMayContain_self bl hBlSz a0
              · exact bitBloomMayContain_mono bl a0 a (hBlIn a (Or.inl hOld))
            · exact bitBloomMayContain_mono bl a0 a (hBlIn a (Or.inr hRole))
          · intro q hq; rw [Std.HashMap.getElem?_insert, hNeq q hq]; exact hNotIn1R q hq
          · intro q hq; rw [Std.HashMap.getElem?_insert, hNeq q hq]; exact hNotIn2R q hq
          · intro a; rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
            split
            · rfl
            · exact hAgree a
        | none =>
          refine ih hNodup.2 hrestSt m1 (m2.insert a0 (Key.id (md := .anon) a0)) bl hBlSz hSound hBlIn hNotIn1R ?_ ?_
          · intro q hq; rw [Std.HashMap.getElem?_insert, hNeq q hq]; exact hNotIn2R q hq
          · intro a; rw [Std.HashMap.getElem?_insert]
            by_cases he : (a0 == a) = true
            · simp only [he, ↓reduceIte]
              have haeq : a0 = a := eq_of_beq he
              subst haeq
              rw [hNotIn1 (a0, c0) (List.mem_cons_self ..)]; rfl
            · have hne : (a0 == a) = false := Bool.eq_false_iff.mpr he
              simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hAgree a
      · have hSF : isSingletonInfo c0.info = false := Bool.eq_false_iff.mpr hS
        simp only [hSF, Bool.false_eq_true, ↓reduceIte]
        have hKeyNone : keyOfAddress store roles a0 = none := by
          unfold keyOfAddress resolve; rw [hpSt]; dsimp only [bind, Option.bind]; unfold resolveSource
          cases hi : c0.info <;> simp_all [isProjInfo, isSingletonInfo]
        rw [hKeyNone]
        exact ih hNodup.2 hrestSt m1 m2 bl hBlSz hSound hBlIn hNotIn1R hNotIn2R hAgree

private theorem keysByAddressNonTriv_fb_spec {store : Store} (roles : Bindings .anon)
    (fm : Std.HashMap Address Ixon.Constant)
    (xs : List (Address × Ixon.Constant))
    (hFbStore : ∀ p ∈ xs, store p.1 = fm[p.1]?)
    (m1 m2 : Std.HashMap Address (CName .anon)) (bl : ByteArray)
    (hBlSz : bl.size = bitBloomBytes)
    (hSound1 : ∀ a k, m1[a]? = some k → keyOfAddress store roles a = some k)
    (hSound2 : ∀ a k, m2[a]? = some k → keyOfAddress store roles a = some k)
    (hBlIn : ∀ a, (m1.contains a = true ∨ roles.names.contains (ConstRef.member a 0) = true) →
      bitBloomMayContain bl a = true)
    (hAgree : ∀ a, m1[a]?.getD (Key.id (md := .anon) a) = m2[a]?.getD (Key.id (md := .anon) a)) :
    let res := xs.foldl (fun (mp, b) (a, _) =>
      match fm[a]? with
      | some c =>
        match keyOfSource store roles a c with
        | some key => if mp.contains a then (mp, b) else (mp.insert a key, bitBloomInsert b a)
        | none => (mp, b)
      | none => (mp, b)) (m1, bl)
    let r2 := xs.foldl (fun mp (a, _) =>
      match keyOfAddress store roles a with
      | some key => if mp.contains a then mp else mp.insert a key
      | none => mp) m2
    (∀ a k, res.1[a]? = some k → keyOfAddress store roles a = some k) ∧
    (∀ a, (res.1.contains a = true ∨ roles.names.contains (ConstRef.member a 0) = true) →
      bitBloomMayContain res.2 a = true) ∧
    (∀ a, res.1[a]?.getD (Key.id (md := .anon) a) = r2[a]?.getD (Key.id (md := .anon) a)) := by
  induction xs generalizing m1 m2 bl with
  | nil => exact ⟨hSound1, hBlIn, hAgree⟩
  | cons p rest ih =>
    rcases p with ⟨a0, c0⟩
    have hpFb := hFbStore (a0, c0) (List.mem_cons_self ..)
    have hrestFb : ∀ q ∈ rest, store q.1 = fm[q.1]? := fun q hq => hFbStore q (List.mem_cons_of_mem _ hq)
    dsimp only
    rw [List.foldl_cons, List.foldl_cons]
    dsimp only
    cases hfm0 : fm[a0]? with
    | none =>
      have hKeyNone : keyOfAddress store roles a0 = none := by
        unfold keyOfAddress resolve; rw [hpFb, hfm0]; rfl
      rw [hKeyNone]
      exact ih hrestFb m1 m2 bl hBlSz hSound1 hSound2 hBlIn hAgree
    | some c =>
      have hSt0 : store a0 = some c := hpFb.trans hfm0
      dsimp only
      rw [keyOfSource_eq_keyOfAddress hSt0]
      cases hk : keyOfAddress store roles a0 with
      | none => exact ih hrestFb m1 m2 bl hBlSz hSound1 hSound2 hBlIn hAgree
      | some key =>
        by_cases hc1 : m1.contains a0 = true
        · simp only [hc1, ↓reduceIte]
          by_cases hc2 : m2.contains a0 = true
          · simp only [hc2, ↓reduceIte]
            exact ih hrestFb m1 m2 bl hBlSz hSound1 hSound2 hBlIn hAgree
          · have hc2F : m2.contains a0 = false := Bool.eq_false_iff.mpr hc2
            simp only [hc2F, Bool.false_eq_true, ↓reduceIte]
            refine ih hrestFb m1 (m2.insert a0 key) bl hBlSz hSound1 ?_ hBlIn ?_
            · intro a k ha
              rw [Std.HashMap.getElem?_insert] at ha
              split at ha
              · next he => cases ha; rw [← eq_of_beq he]; exact hk
              · exact hSound2 a k ha
            · intro a
              rw [Std.HashMap.getElem?_insert]
              by_cases he : (a0 == a) = true
              · simp only [he, ↓reduceIte]
                have haeq : a0 = a := eq_of_beq he
                subst haeq
                cases hm1 : m1[a0]? with
                | none => rw [Std.HashMap.contains_eq_isSome_getElem?, hm1] at hc1; cases hc1
                | some k1 =>
                  have hk1 := hSound1 a0 k1 hm1
                  rw [hk] at hk1; cases hk1; rfl
              · have hne : (a0 == a) = false := Bool.eq_false_iff.mpr he
                simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hAgree a
        · have hc1F : m1.contains a0 = false := Bool.eq_false_iff.mpr hc1
          simp only [hc1F, Bool.false_eq_true, ↓reduceIte]
          have hSound1' : ∀ a k, (m1.insert a0 key)[a]? = some k → keyOfAddress store roles a = some k := by
            intro a k ha
            rw [Std.HashMap.getElem?_insert] at ha
            split at ha
            · next he => cases ha; rw [← eq_of_beq he]; exact hk
            · exact hSound1 a k ha
          have hBlIn' : ∀ a, ((m1.insert a0 key).contains a = true ∨ roles.names.contains (ConstRef.member a 0) = true) →
              bitBloomMayContain (bitBloomInsert bl a0) a = true := by
            intro a ha
            rcases ha with hIn | hRole
            · rw [Std.HashMap.contains_insert, Bool.or_eq_true] at hIn
              rcases hIn with hEq | hOld
              · rw [← eq_of_beq hEq]; exact bitBloomMayContain_self bl hBlSz a0
              · exact bitBloomMayContain_mono bl a0 a (hBlIn a (Or.inl hOld))
            · exact bitBloomMayContain_mono bl a0 a (hBlIn a (Or.inr hRole))
          by_cases hc2 : m2.contains a0 = true
          · simp only [hc2, ↓reduceIte]
            refine ih hrestFb (m1.insert a0 key) m2 (bitBloomInsert bl a0)
              ((bitBloomInsert_size bl a0).trans hBlSz) hSound1' hSound2 hBlIn' ?_
            intro a
            rw [Std.HashMap.getElem?_insert]
            by_cases he : (a0 == a) = true
            · simp only [he, ↓reduceIte]
              have haeq : a0 = a := eq_of_beq he
              subst haeq
              cases hm2 : m2[a0]? with
              | none => rw [Std.HashMap.contains_eq_isSome_getElem?, hm2] at hc2; cases hc2
              | some k2 =>
                have hk2 := hSound2 a0 k2 hm2
                rw [hk] at hk2; cases hk2; rfl
            · have hne : (a0 == a) = false := Bool.eq_false_iff.mpr he
              simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hAgree a
          · have hc2F : m2.contains a0 = false := Bool.eq_false_iff.mpr hc2
            simp only [hc2F, Bool.false_eq_true, ↓reduceIte]
            refine ih hrestFb (m1.insert a0 key) (m2.insert a0 key) (bitBloomInsert bl a0)
              ((bitBloomInsert_size bl a0).trans hBlSz) hSound1' ?_ hBlIn' ?_
            · intro a k ha
              rw [Std.HashMap.getElem?_insert] at ha
              split at ha
              · next he => cases ha; rw [← eq_of_beq he]; exact hk
              · exact hSound2 a k ha
            · intro a; rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
              split
              · rfl
              · exact hAgree a

private theorem keysByAddressNonTriv_spec {store mutsStore : Store}
    (hMuts : ∀ (a : Address),
      (match mutsStore a with | some c => if isMutsInfo c.info then some c else none | none => none) =
      (match store a with | some c => if isMutsInfo c.info then some c else none | none => none))
    (roles : Bindings .anon) (fm : Std.HashMap Address Ixon.Constant)
    (recArr fbExtra : Array (Address × Ixon.Constant))
    (hNodup : (recArr.toList.map Prod.fst).Nodup)
    (hRecStore : ∀ p ∈ recArr.toList, store p.1 = some p.2)
    (hFbStore : ∀ p ∈ fbExtra.toList, store p.1 = fm[p.1]?) :
    let res := keysByAddressNonTriv mutsStore roles fm recArr fbExtra
    (∀ a k, res.1[a]? = some k → keyOfAddress store roles a = some k) ∧
    (∀ a, (res.1.contains a = true ∨ roles.names.contains (ConstRef.member a 0) = true) →
      bitBloomMayContain res.2 a = true) ∧
    (∀ a, res.1[a]?.getD (Key.id (md := .anon) a) =
      (keysByAddressFold store roles (recArr ++ fbExtra))[a]?.getD (Key.id (md := .anon) a)) := by
  have hResMuts : ∀ x c, resolveSource mutsStore x c = resolveSource store x c :=
    resolveSource_muts_congr hMuts
  have hKeyMuts : ∀ x c, keyOfSource mutsStore roles x c = keyOfSource store roles x c := by
    intro x c; unfold keyOfSource; rw [hResMuts]
  have hSeed : ∀ (xs : List (ConstRef Address × CName .anon)) (b : ByteArray),
      b.size = bitBloomBytes →
      let b' := xs.foldl (fun bl (r, _) => bitBloomInsert bl r.block) b
      b'.size = bitBloomBytes ∧
      (∀ x, bitBloomMayContain b x = true → bitBloomMayContain b' x = true) ∧
      (∀ p ∈ xs, bitBloomMayContain b' p.1.block = true) := by
    intro xs
    induction xs with
    | nil => intro b hsz; exact ⟨hsz, fun _ h => h, fun _ h => nomatch h⟩
    | cons q rest ih =>
      intro b hsz
      simp only [List.foldl_cons]
      have h1 := ih (bitBloomInsert b q.1.block) ((bitBloomInsert_size b q.1.block).trans hsz)
      refine ⟨h1.1, fun x hx => h1.2.1 x (bitBloomMayContain_mono b q.1.block x hx), fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with hpEq | hr
      · rw [hpEq]
        exact h1.2.1 q.1.block (bitBloomMayContain_self b hsz q.1.block)
      · exact h1.2.2 p hr
  have hB0 := hSeed roles.names.toList bitBloomEmpty bitBloomEmpty_size
  have hB0In : ∀ a, ((Std.HashMap.emptyWithCapacity (recArr.size / 4 + 128) : Std.HashMap Address (CName .anon)).contains a = true ∨
      roles.names.contains (ConstRef.member a 0) = true) →
      bitBloomMayContain (roles.names.toList.foldl (fun bl (r, _) => bitBloomInsert bl r.block) bitBloomEmpty) a = true := by
    intro a ha
    rcases ha with hE | hR
    · simp at hE
    · cases hm : roles.names[ConstRef.member a 0]? with
      | none => rw [Std.HashMap.contains_eq_isSome_getElem?, hm] at hR; cases hR
      | some k =>
        have hMem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hm
        exact hB0.2.2 (ConstRef.member a 0, k) hMem
  have hRec := keysByAddressNonTriv_rec_spec roles recArr.toList hNodup hRecStore
    (Std.HashMap.emptyWithCapacity (recArr.size / 4 + 128)) {} _ hB0.1
    (fun _ _ h => by simp at h) hB0In (fun _ _ => by simp) (fun _ _ => by simp) (fun _ => by simp)
  have hR2Sound : ∀ a k,
      (recArr.toList.foldl (fun (mp : Std.HashMap Address (CName .anon)) (a, _) =>
        match keyOfAddress store roles a with
        | some key => if mp.contains a then mp else mp.insert a key
        | none => mp) {})[a]? = some k → keyOfAddress store roles a = some k := by
    have hKf := keysOf_fields store roles recArr
    intro a k hk
    exact (keysOf store roles recArr).byAddress_sound a k
      (by rw [hKf.1]; unfold keysByAddressFold; rw [← Array.foldl_toList]; exact hk)
  unfold keysByAddressNonTriv keysByAddressFold
  simp only [hKeyMuts]
  rw [← Array.foldl_toList (xs := recArr ++ fbExtra), Array.toList_append, List.foldl_append,
      ← Array.foldl_toList (xs := recArr)]
  dsimp only at hRec ⊢
  split
  · next hEmp =>
    have hNil : fbExtra.toList = [] := by rw [Array.isEmpty_iff.mp hEmp]
    rw [hNil, List.foldl_nil]
    exact ⟨hRec.2.1, hRec.2.2.1, hRec.2.2.2⟩
  · rw [← Array.foldl_toList (xs := fbExtra)]
    exact keysByAddressNonTriv_fb_spec roles fm fbExtra.toList hFbStore
      _ _ _ hRec.1 hRec.2.1 hR2Sound hRec.2.2.1 hRec.2.2.2

/-- Pre-built record lookup backed by an already-persistent `RecordStore` (e.g.
`fp.store` minus the small `tierSet` with a 32 KiB L1d Bloom filter), avoiding
a 98k-entry `recordMapFastNodup` build + `markPersistent` in `streamContextParCoreIO`. -/
private structure PreBuiltMap (recArr : Array (Address × Ixon.Constant)) where
  lookup : Address → Option Ixon.Constant
  contains : Address → Bool
  hLookup : ∀ a, lookup a = (recordMap recArr)[a]?
  hContains : ∀ a, contains a = (knownSpecOf recArr).contains a

/-- Single-pass range scanner extracting `.muts` (~900), recursor-bearing (~900),
special (`t.bound ∪ fallback`, ≤ 130), and non-trivial `byA`/`addr` candidates
(`isProjInfo || (isSingletonInfo && special)`, ~15.1k) from `recArr` in `< 0.5 ms`! -/
private def scanAuxRange (bloom : @& ByteArray) (special : @& Std.HashSet Address)
    (recArr : @& Array (Address × Ixon.Constant)) (lo hi : Nat)
    (muts recs spec nonTriv : Array (Address × Ixon.Constant)) :
    Array (Address × Ixon.Constant) × Array (Address × Ixon.Constant) ×
      Array (Address × Ixon.Constant) × Array (Address × Ixon.Constant) :=
  if hlt : lo < hi then
    if h : lo < recArr.size then
      let p := recArr[lo]
      let muts := if isMutsInfo p.2.info then muts.push p else muts
      let recs := if !(recursorMembers p.2).isEmpty then recs.push p else recs
      let isSpec := bloomMayContain bloom p.1 && special.contains p.1
      let spec := if isSpec then spec.push p else spec
      let nonTriv := if isProjInfo p.2.info || (isSingletonInfo p.2.info && isSpec) then nonTriv.push p else nonTriv
      scanAuxRange bloom special recArr (lo + 1) hi muts recs spec nonTriv
    else (muts, recs, spec, nonTriv)
  else (muts, recs, spec, nonTriv)
termination_by hi - lo

private theorem scanAuxRange_toList (bloom : ByteArray) (special : Std.HashSet Address)
    (hBloom : ∀ a, special.contains a = true → bloomMayContain bloom a = true)
    (recArr : Array (Address × Ixon.Constant)) (lo hi : Nat)
    (muts recs spec nonTriv : Array (Address × Ixon.Constant)) :
    let res := scanAuxRange bloom special recArr lo hi muts recs spec nonTriv
    res.1.toList = muts.toList ++ ((recArr.toList.drop lo).take (hi - lo)).filter (fun p => isMutsInfo p.2.info) ∧
    res.2.1.toList = recs.toList ++ ((recArr.toList.drop lo).take (hi - lo)).filter (fun p => !(recursorMembers p.2).isEmpty) ∧
    res.2.2.1.toList = spec.toList ++ ((recArr.toList.drop lo).take (hi - lo)).filter (fun p => special.contains p.1) ∧
    res.2.2.2.toList = nonTriv.toList ++ ((recArr.toList.drop lo).take (hi - lo)).filter
      (fun p => isProjInfo p.2.info || (isSingletonInfo p.2.info && special.contains p.1)) := by
  unfold scanAuxRange
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceDIte]
    by_cases h : lo < recArr.size
    · simp only [h, ↓reduceDIte]
      have hdrop : recArr.toList.drop lo = recArr[lo] :: recArr.toList.drop (lo + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using h)]; rfl
      have hsub : hi - lo = (hi - (lo + 1)) + 1 := by omega
      have hcond : (bloomMayContain bloom recArr[lo].1 && special.contains recArr[lo].1) =
          special.contains recArr[lo].1 := by
        cases hc : special.contains recArr[lo].1 with
        | false => simp
        | true => simp [hBloom _ hc]
      have ih := scanAuxRange_toList bloom special hBloom recArr (lo + 1) hi
        (if isMutsInfo recArr[lo].2.info then muts.push recArr[lo] else muts)
        (if !(recursorMembers recArr[lo].2).isEmpty then recs.push recArr[lo] else recs)
        (if bloomMayContain bloom recArr[lo].1 && special.contains recArr[lo].1 then spec.push recArr[lo] else spec)
        (if isProjInfo recArr[lo].2.info ||
            (isSingletonInfo recArr[lo].2.info && (bloomMayContain bloom recArr[lo].1 && special.contains recArr[lo].1))
         then nonTriv.push recArr[lo] else nonTriv)
      dsimp only at ih ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ih.1, hdrop, hsub, List.take_succ_cons, List.filter_cons]
        cases isMutsInfo recArr[lo].2.info <;> simp [List.append_assoc]
      · rw [ih.2.1, hdrop, hsub, List.take_succ_cons, List.filter_cons]
        cases (recursorMembers recArr[lo].2).isEmpty <;> simp [List.append_assoc]
      · rw [ih.2.2.1, hcond, hdrop, hsub, List.take_succ_cons, List.filter_cons]
        cases special.contains recArr[lo].1 <;> simp [List.append_assoc]
      · rw [ih.2.2.2, hcond, hdrop, hsub, List.take_succ_cons, List.filter_cons]
        cases (isProjInfo recArr[lo].2.info || (isSingletonInfo recArr[lo].2.info && special.contains recArr[lo].1)) <;>
          simp [List.append_assoc]
    · simp only [h, ↓reduceDIte]
      have hge : recArr.toList.length ≤ lo := by simp; omega
      rw [List.drop_eq_nil_of_le hge, List.take_nil]; simp
  · simp only [hlt, ↓reduceDIte]
    have h0 : hi - lo = 0 := by omega
    rw [h0, List.take_zero]; simp
termination_by hi - lo

private def scanAuxPar (workers : Nat) (bloom : ByteArray) (special : Std.HashSet Address)
    (recArr : Array (Address × Ixon.Constant)) :
    Array (Address × Ixon.Constant) × Array (Address × Ixon.Constant) ×
      Array (Address × Ixon.Constant) × Array (Address × Ixon.Constant) :=
  if workers ≤ 1 || recArr.size ≤ 512 then
    scanAuxRange bloom special recArr 0 recArr.size (Array.emptyWithCapacity 1024)
      (Array.emptyWithCapacity 1024) (Array.emptyWithCapacity 160)
      (Array.emptyWithCapacity (recArr.size / 5 + 256))
  else
    let chunk := Nat.max 1024 ((recArr.size + workers - 1) / workers)
    let tasks := (rangesOf (chunk - 1) recArr.size 0).map fun (lo, hi) =>
      Task.spawn fun _ => scanAuxRange bloom special recArr lo hi #[] #[] #[] #[]
    tasks.foldl (init := (Array.emptyWithCapacity 1024, Array.emptyWithCapacity 1024,
        Array.emptyWithCapacity 160, Array.emptyWithCapacity (recArr.size / 5 + 256)))
      fun (am, ar, asp, ant) t =>
        let (m, r, sp, nt) := t.get
        (am ++ m, ar ++ r, asp ++ sp, ant ++ nt)

private theorem scanAuxPar_toList (workers : Nat) (bloom : ByteArray) (special : Std.HashSet Address)
    (hBloom : ∀ a, special.contains a = true → bloomMayContain bloom a = true)
    (recArr : Array (Address × Ixon.Constant)) :
    let res := scanAuxPar workers bloom special recArr
    res.1.toList = recArr.toList.filter (fun p => isMutsInfo p.2.info) ∧
    res.2.1.toList = recArr.toList.filter (fun p => !(recursorMembers p.2).isEmpty) ∧
    res.2.2.1.toList = recArr.toList.filter (fun p => special.contains p.1) ∧
    res.2.2.2.toList = recArr.toList.filter
      (fun p => isProjInfo p.2.info || (isSingletonInfo p.2.info && special.contains p.1)) := by
  unfold scanAuxPar
  split
  · have h := scanAuxRange_toList bloom special hBloom recArr 0 recArr.size
      (Array.emptyWithCapacity 1024) (Array.emptyWithCapacity 1024) (Array.emptyWithCapacity 160)
      (Array.emptyWithCapacity (recArr.size / 5 + 256))
    have hE1 : (Array.emptyWithCapacity 1024 : Array (Address × Ixon.Constant)).toList = [] := rfl
    have hE2 : (Array.emptyWithCapacity 160 : Array (Address × Ixon.Constant)).toList = [] := rfl
    have hE3 : (Array.emptyWithCapacity (recArr.size / 5 + 256) : Array (Address × Ixon.Constant)).toList = [] := rfl
    have hTake : (recArr.toList.drop 0).take (recArr.size - 0) = recArr.toList := by
      rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le (by simp)]
    dsimp only at h
    rw [hE1, hE2, hE3, List.nil_append, List.nil_append, List.nil_append, List.nil_append, hTake] at h
    exact h
  · dsimp only
    have hFold : ∀ (rs : List (Nat × Nat))
        (am ar asp ant : Array (Address × Ixon.Constant)),
        let res := (rs.map fun (lo, hi) => scanAuxRange bloom special recArr lo hi #[] #[] #[] #[]).foldl
          (init := (am, ar, asp, ant)) fun (a1, a2, a3, a4) (m, r, sp, nt) =>
            (a1 ++ m, a2 ++ r, a3 ++ sp, a4 ++ nt)
        res.1.toList = am.toList ++ (rs.map fun (lo, hi) => ((recArr.toList.drop lo).take (hi - lo)).filter (fun p => isMutsInfo p.2.info)).flatten ∧
        res.2.1.toList = ar.toList ++ (rs.map fun (lo, hi) => ((recArr.toList.drop lo).take (hi - lo)).filter (fun p => !(recursorMembers p.2).isEmpty)).flatten ∧
        res.2.2.1.toList = asp.toList ++ (rs.map fun (lo, hi) => ((recArr.toList.drop lo).take (hi - lo)).filter (fun p => special.contains p.1)).flatten ∧
        res.2.2.2.toList = ant.toList ++ (rs.map fun (lo, hi) => ((recArr.toList.drop lo).take (hi - lo)).filter
          (fun p => isProjInfo p.2.info || (isSingletonInfo p.2.info && special.contains p.1))).flatten := by
      intro rs
      induction rs with
      | nil => intro am ar asp ant; simp
      | cons p rest ih =>
        intro am ar asp ant
        rcases p with ⟨lo, hi⟩
        dsimp only
        simp only [List.map_cons, List.foldl_cons, List.flatten_cons]
        have hS := scanAuxRange_toList bloom special hBloom recArr lo hi #[] #[] #[] #[]
        have hI := ih (am ++ (scanAuxRange bloom special recArr lo hi #[] #[] #[] #[]).1)
          (ar ++ (scanAuxRange bloom special recArr lo hi #[] #[] #[] #[]).2.1)
          (asp ++ (scanAuxRange bloom special recArr lo hi #[] #[] #[] #[]).2.2.1)
          (ant ++ (scanAuxRange bloom special recArr lo hi #[] #[] #[] #[]).2.2.2)
        dsimp only at hS hI ⊢
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hI.1, Array.toList_append, hS.1]; simp [List.append_assoc]
        · rw [hI.2.1, Array.toList_append, hS.2.1]; simp [List.append_assoc]
        · rw [hI.2.2.1, Array.toList_append, hS.2.2.1]; simp [List.append_assoc]
        · rw [hI.2.2.2, Array.toList_append, hS.2.2.2]; simp [List.append_assoc]
    have hMapTasks : ∀ (rs : List (Nat × Nat))
        (acc : Array (Address × Ixon.Constant) × Array (Address × Ixon.Constant) ×
          Array (Address × Ixon.Constant) × Array (Address × Ixon.Constant)),
        (rs.map fun (lo, hi) => Task.spawn fun _ => scanAuxRange bloom special recArr lo hi #[] #[] #[] #[]).foldl
          (init := acc) (fun (a1, a2, a3, a4) t => let (m, r, sp, nt) := t.get; (a1 ++ m, a2 ++ r, a3 ++ sp, a4 ++ nt)) =
        (rs.map fun (lo, hi) => scanAuxRange bloom special recArr lo hi #[] #[] #[] #[]).foldl
          (init := acc) (fun (a1, a2, a3, a4) (m, r, sp, nt) => (a1 ++ m, a2 ++ r, a3 ++ sp, a4 ++ nt)) := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons p rest ih => intro acc; exact ih _
    have hF := hFold (rangesOf (Nat.max 1024 ((recArr.size + workers - 1) / workers) - 1) recArr.size 0)
      (Array.emptyWithCapacity 1024) (Array.emptyWithCapacity 1024) (Array.emptyWithCapacity 160)
      (Array.emptyWithCapacity (recArr.size / 5 + 256))
    rw [← hMapTasks] at hF
    dsimp only at hF
    have hFlatFilter : ∀ (p : Address × Ixon.Constant → Bool) (ls : List (List (Address × Ixon.Constant))),
        (ls.map (List.filter p)).flatten = ls.flatten.filter p := by
      intro p ls
      induction ls with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.flatten_cons, List.filter_append, ih]
    have hE1 : (Array.emptyWithCapacity 1024 : Array (Address × Ixon.Constant)).toList = [] := rfl
    have hE2 : (Array.emptyWithCapacity 160 : Array (Address × Ixon.Constant)).toList = [] := rfl
    have hE3 : (Array.emptyWithCapacity (recArr.size / 5 + 256) : Array (Address × Ixon.Constant)).toList = [] := rfl
    have hR := rangesOf_flatten recArr.toList (Nat.max 1024 ((recArr.size + workers - 1) / workers) - 1) recArr.size 0
    have hTake : (recArr.toList.drop 0).take (recArr.size - 0) = recArr.toList := by
      rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le (by simp)]
    rw [hTake] at hR
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hF.1, hE1, List.nil_append]
      have : ((rangesOf (Nat.max 1024 ((recArr.size + workers - 1) / workers) - 1) recArr.size 0).map
          fun (lo, hi) => ((recArr.toList.drop lo).take (hi - lo)).filter fun p => isMutsInfo p.2.info).flatten =
          (((rangesOf (Nat.max 1024 ((recArr.size + workers - 1) / workers) - 1) recArr.size 0).map
          fun (lo, hi) => (recArr.toList.drop lo).take (hi - lo)).map (List.filter fun p => isMutsInfo p.2.info)).flatten := by
        simp only [List.map_map]; rfl
      rw [this, hFlatFilter, hR]
    · rw [hF.2.1, hE1, List.nil_append]
      have : ((rangesOf (Nat.max 1024 ((recArr.size + workers - 1) / workers) - 1) recArr.size 0).map
          fun (lo, hi) => ((recArr.toList.drop lo).take (hi - lo)).filter fun p => !(recursorMembers p.2).isEmpty).flatten =
          (((rangesOf (Nat.max 1024 ((recArr.size + workers - 1) / workers) - 1) recArr.size 0).map
          fun (lo, hi) => (recArr.toList.drop lo).take (hi - lo)).map (List.filter fun p => !(recursorMembers p.2).isEmpty)).flatten := by
        simp only [List.map_map]; rfl
      rw [this, hFlatFilter, hR]
    · rw [hF.2.2.1, hE2, List.nil_append]
      have : ((rangesOf (Nat.max 1024 ((recArr.size + workers - 1) / workers) - 1) recArr.size 0).map
          fun (lo, hi) => ((recArr.toList.drop lo).take (hi - lo)).filter fun p => special.contains p.1).flatten =
          (((rangesOf (Nat.max 1024 ((recArr.size + workers - 1) / workers) - 1) recArr.size 0).map
          fun (lo, hi) => (recArr.toList.drop lo).take (hi - lo)).map (List.filter fun p => special.contains p.1)).flatten := by
        simp only [List.map_map]; rfl
      rw [this, hFlatFilter, hR]
    · rw [hF.2.2.2, hE3, List.nil_append]
      have : ((rangesOf (Nat.max 1024 ((recArr.size + workers - 1) / workers) - 1) recArr.size 0).map
          fun (lo, hi) => ((recArr.toList.drop lo).take (hi - lo)).filter
            fun p => isProjInfo p.2.info || (isSingletonInfo p.2.info && special.contains p.1)).flatten =
          (((rangesOf (Nat.max 1024 ((recArr.size + workers - 1) / workers) - 1) recArr.size 0).map
          fun (lo, hi) => (recArr.toList.drop lo).take (hi - lo)).map (List.filter
            fun p => isProjInfo p.2.info || (isSingletonInfo p.2.info && special.contains p.1))).flatten := by
        simp only [List.map_map]; rfl
      rw [this, hFlatFilter, hR]

private theorem nodup_filter_fst {α β : Type} {xs : List (α × β)} (p : α × β → Bool)
    (h : (xs.map Prod.fst).Nodup) : ((xs.filter p).map Prod.fst).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rw [List.filter_cons]
    cases p x with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    | true =>
      simp only [↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => h.1 ?_, ih h.2⟩
      rw [List.mem_map] at hmem ⊢
      rcases hmem with ⟨q, hq, hEq⟩
      exact ⟨q, (List.mem_filter.mp hq).1, hEq⟩

private theorem foldl_insert_filter_getElem? {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (xs : List (α × β)) (p : α × β → Bool) (hNodup : (xs.map Prod.fst).Nodup)
    (m : Std.HashMap α β) (hEmpty : ∀ (k : α), m[k]? = none) (a : α) :
    ((xs.filter p).foldl (fun mp (k, v) => mp.insert k v) m)[a]? =
      match (xs.foldl (fun mp (k, v) => mp.insert k v) m)[a]? with
      | some v => if p (a, v) then some v else none
      | none => none := by
  have hndF := nodup_filter_fst p hNodup
  by_cases hIn : a ∈ xs.map Prod.fst
  · rw [List.mem_map] at hIn
    rcases hIn with ⟨⟨a', v⟩, hmem, rfl⟩
    have hFull : (xs.foldl (fun mp (k, w) => mp.insert k w) m)[a']? = some v :=
      foldl_insert_getElem?_of_mem_nodup xs hNodup m hmem
    rw [hFull]
    dsimp only
    cases hp : p (a', v) with
    | true =>
      simp only [↓reduceIte]
      have hmemF : (a', v) ∈ xs.filter p := List.mem_filter.mpr ⟨hmem, hp⟩
      exact foldl_insert_getElem?_of_mem_nodup (xs.filter p) hndF m hmemF
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hNotF : a' ∉ (xs.filter p).map Prod.fst := by
        intro hfm
        rw [List.mem_map] at hfm
        rcases hfm with ⟨⟨a'', w⟩, hq, heq⟩
        dsimp only at heq; subst heq
        have ⟨hqMem, hqP⟩ := List.mem_filter.mp hq
        have hW : (xs.foldl (fun mp (k, u) => mp.insert k u) m)[a'']? = some w :=
          foldl_insert_getElem?_of_mem_nodup xs hNodup m hqMem
        rw [hFull] at hW; cases hW; rw [hp] at hqP; cases hqP
      rw [foldl_insert_getElem?_of_not_mem (xs.filter p) m a' hNotF, hEmpty a']
  · have hNotF : a ∉ (xs.filter p).map Prod.fst := by
      intro hfm; apply hIn
      rw [List.mem_map] at hfm ⊢
      rcases hfm with ⟨q, hq, rfl⟩
      exact ⟨q, (List.mem_filter.mp hq).1, rfl⟩
    rw [foldl_insert_getElem?_of_not_mem xs m a hIn,
        foldl_insert_getElem?_of_not_mem (xs.filter p) m a hNotF, hEmpty a]

private structure MIdxStage1 (recArr fallback : Array (Address × Ixon.Constant)) where
  lookup : Address → Option Ixon.Constant
  hLookup : ∀ (a : Address), lookup a = (recordMap recArr)[a]?
  index : RecIndex
  hIdx : index = buildIndex (fun a => lookup a <|> ((recordMap fallback)[a]? <|> none))
    (indexedRecords (fun a => lookup a <|> ((recordMap fallback)[a]? <|> none)) recArr fallback)

private structure BlobLitsStage1 (bs : List (Address × ByteArray)) where
  blobMap : Std.HashMap Address ByteArray
  hBlobMap : ∀ (a : Address), blobMap[a]? = (blobMapSpec bs)[a]?
  lits : LitCache (blobMap[·]?)

private structure PreScanStage1 (t : Ix.Kernel.RoleTable)
    (recArr fallback : Array (Address × Ixon.Constant)) where
  fm : Std.HashMap Address Ixon.Constant
  hfm : ∀ (a : Address), fm[a]? = (recordMap fallback)[a]?
  mutsMap : Std.HashMap Address Ixon.Constant
  mutsStore : Store
  roles : Bindings .anon
  recRecs : Array (Address × Ixon.Constant)
  nonTrivRecs : Array (Address × Ixon.Constant)
  fbExtra : Array (Address × Ixon.Constant)
  hRecRecsList : recRecs.toList = recArr.toList.filter (fun p => !(recursorMembers p.2).isEmpty)
  hNonTrivByA : keysByAddressNonTrivCap mutsStore roles fm nonTrivRecs fbExtra (recArr.size / 4 + 128) =
    keysByAddressNonTriv mutsStore roles fm recArr fbExtra
  hNonTrivAddr : keysAddressProjFastCap mutsStore fm nonTrivRecs fbExtra (recArr.size / 4 + 64) =
    keysAddressProjFast mutsStore fm recArr fbExtra
  hMutsAgree : ∀ (a : Address),
    (match mutsStore a with | some c => if isMutsInfo c.info then some c else none | none => none) =
    (match (recordMap recArr)[a]? <|> ((recordMap fallback)[a]? <|> none) with
     | some c => if isMutsInfo c.info then some c else none | none => none)
  hFbEq : fbExtra = fallback.filter (fun (a, _) => !(knownSpecOf recArr).contains a)
  hRolesEq : roles = bindingsOf (fun a => (recordMap recArr)[a]? <|> ((recordMap fallback)[a]? <|> none)) t
  hFbNotInRec : ∀ p ∈ fbExtra.toList, (recordMap recArr)[p.1]? = none

private def buildPreScanStage1 (workers : Nat) (t : Ix.Kernel.RoleTable)
    (recArr fallback : Array (Address × Ixon.Constant))
    (hnd : (recArr.toList.map Prod.fst).Nodup) : PreScanStage1 t recArr fallback :=
  let fm := recordMapFast fallback
  have hfm : ∀ (a : Address), fm[a]? = (recordMap fallback)[a]? := recordMapFast_getElem? fallback
  let specialAddrs : Std.HashSet Address :=
    let s1 := t.bound.foldl (init := Std.HashSet.emptyWithCapacity (t.bound.size + fallback.size + 8))
      fun s (_, a) => s.insert a
    fallback.foldl (init := s1) fun s (a, _) => s.insert a
  let specialBloom : ByteArray :=
    let b1 := t.bound.foldl (init := bloomEmpty) fun b (_, a) => bloomInsert b a
    fallback.foldl (init := b1) fun b (a, _) => bloomInsert b a
  have hSpecBloom : ∀ a, specialAddrs.contains a = true → bloomMayContain specialBloom a = true := by
    have hFoldB : ∀ {β : Type} (g : β → Address) (xs : List β)
        (s : Std.HashSet Address) (b : ByteArray),
        b.size = bloomSize →
        (∀ x, s.contains x = true → bloomMayContain b x = true) →
        (xs.foldl (fun b p => bloomInsert b (g p)) b).size = bloomSize ∧
        ∀ x, (xs.foldl (fun s p => s.insert (g p)) s).contains x = true →
             bloomMayContain (xs.foldl (fun b p => bloomInsert b (g p)) b) x = true := by
      intro β g xs
      induction xs with
      | nil => intro s b hbs h; exact ⟨hbs, h⟩
      | cons p rest ih =>
        intro s b hbs h
        simp only [List.foldl_cons]
        refine ih (s.insert (g p)) (bloomInsert b (g p)) ((bloomInsert_size b (g p)).trans hbs) ?_
        intro y hy
        rw [Std.HashSet.contains_insert, Bool.or_eq_true] at hy
        rcases hy with heq | hmem
        · rw [← eq_of_beq heq]; exact bloomMayContain_self b hbs (g p)
        · exact bloomMayContain_mono b (g p) y (h y hmem)
    have h1 := hFoldB (fun p : Ix.Kernel.Role × Address => p.2) t.bound.toList
      (Std.HashSet.emptyWithCapacity (t.bound.size + fallback.size + 8)) bloomEmpty bloomEmpty_size
      (fun _ h => by simp at h)
    have h2 := hFoldB (fun p : Address × Ixon.Constant => p.1) fallback.toList _ _ h1.1 h1.2
    dsimp only [specialAddrs, specialBloom]
    rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList]
    exact h2.2
  have hSpecBound : ∀ p ∈ t.bound.toList, specialAddrs.contains p.2 = true := by
    intro p hp
    have hMem1 : ∀ (xs : List (Ix.Kernel.Role × Address)) (s : Std.HashSet Address),
        ∀ q ∈ xs, (xs.foldl (fun s (_, a) => s.insert a) s).contains q.2 = true := by
      intro xs; induction xs with
      | nil => intro _ _ h; cases h
      | cons x rest ih =>
        intro s q hq
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hq with rfl | hr
        · have hPres : ∀ (ys : List (Ix.Kernel.Role × Address)) (st : Std.HashSet Address),
              st.contains q.2 = true → (ys.foldl (fun s (_, a) => s.insert a) st).contains q.2 = true := by
            intro ys; induction ys with
            | nil => intro _ h; exact h
            | cons _ r' ihr => intro st hst; exact ihr _ (by rw [Std.HashSet.contains_insert, hst, Bool.or_true])
          exact hPres rest _ (by simp)
        · exact ih _ q hr
    have hPres2 : ∀ (ys : List (Address × Ixon.Constant)) (st : Std.HashSet Address),
        st.contains p.2 = true → (ys.foldl (fun s (a, _) => s.insert a) st).contains p.2 = true := by
      intro ys; induction ys with
      | nil => intro _ h; exact h
      | cons _ r' ihr => intro st hst; exact ihr _ (by rw [Std.HashSet.contains_insert, hst, Bool.or_true])
    dsimp only [specialAddrs]
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact hPres2 fallback.toList _ (hMem1 t.bound.toList _ p hp)
  have hSpecFb : ∀ p ∈ fallback.toList, specialAddrs.contains p.1 = true := by
    intro p hp
    have hMem2 : ∀ (ys : List (Address × Ixon.Constant)) (st : Std.HashSet Address),
        ∀ q ∈ ys, (ys.foldl (fun s (a, _) => s.insert a) st).contains q.1 = true := by
      intro ys; induction ys with
      | nil => intro _ _ h; cases h
      | cons x rest ih =>
        intro st q hq
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hq with rfl | hr
        · have hPres : ∀ (zs : List (Address × Ixon.Constant)) (s' : Std.HashSet Address),
              s'.contains q.1 = true → (zs.foldl (fun s (a, _) => s.insert a) s').contains q.1 = true := by
            intro zs; induction zs with
            | nil => intro _ h; exact h
            | cons _ r' ihr => intro s' hs'; exact ihr _ (by rw [Std.HashSet.contains_insert, hs', Bool.or_true])
          exact hPres rest _ (by simp)
        · exact ih _ q hr
    dsimp only [specialAddrs]
    rw [← Array.foldl_toList]
    exact hMem2 fallback.toList _ p hp
  let scanRes := scanAuxPar workers specialBloom specialAddrs recArr
  let recMuts := scanRes.1
  let recRecs := scanRes.2.1
  let recSpec := scanRes.2.2.1
  let nonTrivRecs := scanRes.2.2.2
  have hScan := scanAuxPar_toList workers specialBloom specialAddrs hSpecBloom recArr
  have hRecMutsList : recMuts.toList = recArr.toList.filter (fun p => isMutsInfo p.2.info) := hScan.1
  have hRecRecsList : recRecs.toList = recArr.toList.filter (fun p => !(recursorMembers p.2).isEmpty) := hScan.2.1
  have hRecSpecList : recSpec.toList = recArr.toList.filter (fun p => specialAddrs.contains p.1) := hScan.2.2.1
  have hNonTrivList : nonTrivRecs.toList = recArr.toList.filter
      (fun p => isProjInfo p.2.info || (isSingletonInfo p.2.info && specialAddrs.contains p.1)) := hScan.2.2.2
  let recSpecMap : Std.HashMap Address Ixon.Constant :=
    recSpec.foldl (init := Std.HashMap.emptyWithCapacity (recSpec.size + 8)) fun mp (a, c) => mp.insert a c
  have hRecSpecGet : ∀ (a : Address),
      recSpecMap[a]? = if specialAddrs.contains a then (recordMap recArr)[a]? else none := by
    intro a
    have hEqM : (recordMap recArr)[a]? =
        (recArr.toList.foldl (fun mp (k, v) => mp.insert k v) (Std.HashMap.emptyWithCapacity (recSpec.size + 8)))[a]? := by
      rw [← recordMapFastNodup_getElem? recArr hnd a]
      unfold recordMapFastNodup; rw [← Array.foldl_toList]
      exact (foldl_insert_nodup_eq_firstWins recArr.toList hnd _ {} (fun _ => by simp) (fun _ _ => by simp) a).trans
        (foldl_insert_nodup_eq_firstWins recArr.toList hnd _ {} (fun _ => by simp) (fun _ _ => by simp) a).symm
    dsimp only [recSpecMap]
    rw [← Array.foldl_toList, hRecSpecList,
        foldl_insert_filter_getElem? recArr.toList (fun p => specialAddrs.contains p.1) hnd _ (fun _ => by simp) a,
        ← hEqM]
    cases (recordMap recArr)[a]? <;> cases hsp : specialAddrs.contains a <;> simp [hsp]
  let mutsMap : Std.HashMap Address Ixon.Constant :=
    let m0 := fallback.foldl (init := Std.HashMap.emptyWithCapacity (recMuts.size + 32)) fun mp (a, _) =>
      if recSpecMap.contains a then mp
      else match fm[a]? with
        | some c => if isMutsInfo c.info then mp.insert a c else mp
        | none => mp
    recMuts.foldl (init := m0) fun mp (a, c) => mp.insert a c
  let mutsStore : Store := fun a => mutsMap[a]?
  let specStore : Store := fun a => recSpecMap[a]? <|> (fm[a]? <|> mutsMap[a]?)
  have hMutsAgree : ∀ (a : Address),
      (match mutsStore a with | some c => if isMutsInfo c.info then some c else none | none => none) =
      (match (recordMap recArr)[a]? <|> ((recordMap fallback)[a]? <|> none) with
       | some c => if isMutsInfo c.info then some c else none | none => none) := by
    intro a
    have hM0Get : ∀ (x : Address),
        (fallback.foldl (init := Std.HashMap.emptyWithCapacity (recMuts.size + 32)) fun mp (k, _) =>
          if recSpecMap.contains k then mp
          else match fm[k]? with
            | some c => if isMutsInfo c.info then mp.insert k c else mp
            | none => mp)[x]? =
        if recSpecMap.contains x then none
        else match fm[x]? with
          | some c => if isMutsInfo c.info then some c else none
          | none => none := by
      intro x
      have hFmMem : ∀ (xs : List (Address × Ixon.Constant)) (acc : Std.HashMap Address Ixon.Constant),
          (∀ y, acc[y]? = none ∨ (recSpecMap.contains y = false ∧ acc[y]? = fm[y]? ∧ (fm[y]?.map (fun c => isMutsInfo c.info)) = some true)) →
          (∀ y, (xs.foldl (fun mp (k, _) =>
            if recSpecMap.contains k then mp
            else match fm[k]? with
              | some c => if isMutsInfo c.info then mp.insert k c else mp
              | none => mp) acc)[y]? =
            if y ∈ xs.map Prod.fst then
              if recSpecMap.contains y then acc[y]?
              else match fm[y]? with
                | some c => if isMutsInfo c.info then some c else acc[y]?
                | none => acc[y]?
            else acc[y]?) := by
        intro xs
        induction xs with
        | nil => intro acc _ y; simp
        | cons p rest ih =>
          intro acc hacc y
          dsimp only [List.foldl]
          have hacc' : ∀ z, (if recSpecMap.contains p.1 = true then acc
              else match fm[p.1]? with
                | some c => if isMutsInfo c.info = true then acc.insert p.1 c else acc
                | none => acc)[z]? = none ∨
              (recSpecMap.contains z = false ∧
               (if recSpecMap.contains p.1 = true then acc
                else match fm[p.1]? with
                  | some c => if isMutsInfo c.info = true then acc.insert p.1 c else acc
                  | none => acc)[z]? = fm[z]? ∧
               (fm[z]?.map (fun c => isMutsInfo c.info)) = some true) := by
            intro z
            by_cases hrc : recSpecMap.contains p.1 = true
            · simp only [hrc, ↓reduceIte]; exact hacc z
            · have hrcF : recSpecMap.contains p.1 = false := Bool.eq_false_iff.mpr hrc
              simp only [hrcF, Bool.false_eq_true, ↓reduceIte]
              cases hfp : fm[p.1]? with
              | none => exact hacc z
              | some c =>
                by_cases hm : isMutsInfo c.info = true
                · simp only [hm, ↓reduceIte, Std.HashMap.getElem?_insert]
                  by_cases heq : (p.1 == z) = true
                  · rw [heq]; simp only [↓reduceIte]; right
                    have hz : p.1 = z := eq_of_beq heq
                    subst hz
                    exact ⟨hrcF, hfp.symm, by simp [hfp, hm]⟩
                  · have hne : (p.1 == z) = false := Bool.eq_false_iff.mpr heq
                    simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hacc z
                · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact hacc z
          rw [ih _ hacc' y]
          simp only [List.map_cons, List.mem_cons]
          by_cases hyR : y ∈ rest.map Prod.fst
          · simp only [hyR, or_true, ↓reduceIte]
            by_cases hrc : recSpecMap.contains y = true
            · simp only [hrc, ↓reduceIte]
              by_cases heq : p.1 = y
              · subst heq; simp [hrc]
              · have hne : (p.1 == y) = false := beq_false_of_ne heq
                by_cases hrcp : recSpecMap.contains p.1 = true
                · simp [hrcp]
                · simp only [hrcp]
                  cases fm[p.1]? with
                  | none => rfl
                  | some c => by_cases hm : isMutsInfo c.info = true <;> simp [hm, Std.HashMap.getElem?_insert, hne]
            · have hrcF : recSpecMap.contains y = false := Bool.eq_false_iff.mpr hrc
              simp only [hrcF, Bool.false_eq_true, ↓reduceIte]
              cases hfy : fm[y]? with
              | none =>
                by_cases heq : p.1 = y
                · subst heq; simp [hrcF, hfy]
                · have hne : (p.1 == y) = false := beq_false_of_ne heq
                  by_cases hrcp : recSpecMap.contains p.1 = true
                  · simp [hrcp]
                  · simp only [hrcp]
                    cases fm[p.1]? with
                    | none => rfl
                    | some c => by_cases hm : isMutsInfo c.info = true <;> simp [hm, Std.HashMap.getElem?_insert, hne]
              | some cy =>
                by_cases hmy : isMutsInfo cy.info = true
                · simp [hmy]
                · simp only [hmy]
                  by_cases heq : p.1 = y
                  · subst heq; simp [hrcF, hfy, hmy]
                  · have hne : (p.1 == y) = false := beq_false_of_ne heq
                    by_cases hrcp : recSpecMap.contains p.1 = true
                    · simp [hrcp]
                    · simp only [hrcp]
                      cases fm[p.1]? with
                      | none => rfl
                      | some c => by_cases hm : isMutsInfo c.info = true <;> simp [hm, Std.HashMap.getElem?_insert, hne]
          · simp only [hyR, or_false, ↓reduceIte]
            by_cases heq : y = p.1
            · subst heq; simp only [↓reduceIte]
              by_cases hrc : recSpecMap.contains p.1 = true
              · simp [hrc]
              · have hrcF : recSpecMap.contains p.1 = false := Bool.eq_false_iff.mpr hrc
                simp only [hrcF, Bool.false_eq_true, ↓reduceIte]
                cases hfy : fm[p.1]? with
                | none => rfl
                | some cy => by_cases hmy : isMutsInfo cy.info = true <;> simp [hmy]
            · simp only [heq, ↓reduceIte]
              have hne : (p.1 == y) = false := beq_false_of_ne (Ne.symm heq)
              by_cases hrcp : recSpecMap.contains p.1 = true
              · simp [hrcp]
              · simp only [hrcp]
                cases fm[p.1]? with
                | none => rfl
                | some c => by_cases hm : isMutsInfo c.info = true <;> simp [hm, Std.HashMap.getElem?_insert, hne]
      rw [← Array.foldl_toList, hFmMem fallback.toList _ (fun _ => Or.inl (by simp)) x]
      by_cases hx : x ∈ fallback.toList.map Prod.fst
      · simp only [hx, ↓reduceIte]
        by_cases hrc : recSpecMap.contains x = true
        · simp [hrc]
        · simp only [hrc]
          cases fm[x]? with
          | none => simp
          | some c => by_cases hm : isMutsInfo c.info = true <;> simp [hm]
      · simp only [hx, ↓reduceIte]
        have hfmNone : fm[x]? = none := by
          rw [hfm x]
          have hkc := recordMap_contains_eq_known fallback x
          have hNotK : (knownSpecOf fallback).contains x = false := by
            unfold knownSpecOf; rw [← Array.foldl_toList]
            have hNotIn : ∀ (ys : List (Address × Ixon.Constant)) (s : Std.HashSet Address),
                s.contains x = false → x ∉ ys.map Prod.fst →
                (ys.foldl (fun s (k, _) => s.insert k) s).contains x = false := by
              intro ys; induction ys with
              | nil => intro _ hs _; exact hs
              | cons q rest ih =>
                intro s hs hnm
                simp only [List.map_cons, List.mem_cons, not_or] at hnm
                exact ih _ (by rw [Std.HashSet.contains_insert, hs, beq_false_of_ne (Ne.symm hnm.1)]; rfl) hnm.2
            exact hNotIn fallback.toList {} (by simp) hx
          rw [hNotK] at hkc
          exact Std.HashMap.getElem?_eq_none (by rw [← Std.HashMap.contains_iff_mem]; simp [hkc])
        by_cases hrc : recSpecMap.contains x = true <;> simp [hrc, hfmNone]
    have hMutsNd := nodup_filter_fst (fun p : Address × Ixon.Constant => isMutsInfo p.2.info) hnd
    dsimp only [mutsStore, mutsMap]
    rw [← Array.foldl_toList, hRecMutsList]
    by_cases hInRec : a ∈ recArr.toList.map Prod.fst
    · rw [List.mem_map] at hInRec
      rcases hInRec with ⟨⟨a', c⟩, hmem, rfl⟩
      have hRm : (recordMap recArr)[a']? = some c := by
        rw [← recordMapFastNodup_getElem? recArr hnd a']
        exact recordMapFastNodup_getElem?_of_mem recArr hnd hmem
      rw [hRm]
      by_cases hM : isMutsInfo c.info = true
      · have hmemM : (a', c) ∈ recArr.toList.filter (fun p => isMutsInfo p.2.info) :=
          List.mem_filter.mpr ⟨hmem, hM⟩
        rw [foldl_insert_getElem?_of_mem_nodup _ hMutsNd _ hmemM]
        simp [hM]
      · have hMF : isMutsInfo c.info = false := Bool.eq_false_iff.mpr hM
        have hNotM : a' ∉ (recArr.toList.filter (fun p => isMutsInfo p.2.info)).map Prod.fst := by
          intro hmF
          rw [List.mem_map] at hmF
          rcases hmF with ⟨⟨a'', c'⟩, hq, heq⟩; dsimp only at heq; subst heq
          have ⟨hqMem, hqM⟩ := List.mem_filter.mp hq
          have hRm2 : (recordMap recArr)[a'']? = some c' := by
            rw [← recordMapFastNodup_getElem? recArr hnd a'']
            exact recordMapFastNodup_getElem?_of_mem recArr hnd hqMem
          rw [hRm] at hRm2; cases hRm2; rw [hMF] at hqM; cases hqM
        rw [foldl_insert_getElem?_of_not_mem _ _ a' hNotM, hM0Get a']
        have hRhs : (match (some c <|> ((recordMap fallback)[a']? <|> none)) with
            | some c => if isMutsInfo c.info then some c else none | none => none) = none := by
          simp [hMF]
        rw [hRhs]
        by_cases hrc : recSpecMap.contains a' = true
        · simp [hrc]
        · have hrcF : recSpecMap.contains a' = false := Bool.eq_false_iff.mpr hrc
          simp only [hrcF, Bool.false_eq_true, ↓reduceIte]
          have hNotFb : a' ∉ fallback.toList.map Prod.fst := by
            intro hfbM
            rw [List.mem_map] at hfbM
            rcases hfbM with ⟨q, hq, hqEq⟩
            have hSp : specialAddrs.contains a' = true := hqEq ▸ hSpecFb q hq
            have hRc : recSpecMap.contains a' = true := by
              simp only [Std.HashMap.contains_eq_isSome_getElem?, hRecSpecGet a', hSp, ↓reduceIte, hRm]; rfl
            exact hrc hRc
          have hfmNone : fm[a']? = none := by
            rw [hfm a']
            have hkc := recordMap_contains_eq_known fallback a'
            have hNotK : (knownSpecOf fallback).contains a' = false := by
              unfold knownSpecOf; rw [← Array.foldl_toList]
              have hNotIn : ∀ (ys : List (Address × Ixon.Constant)) (s : Std.HashSet Address),
                  s.contains a' = false → a' ∉ ys.map Prod.fst →
                  (ys.foldl (fun s (k, _) => s.insert k) s).contains a' = false := by
                intro ys; induction ys with
                | nil => intro _ hs _; exact hs
                | cons q rest ih =>
                  intro s hs hnm
                  simp only [List.map_cons, List.mem_cons, not_or] at hnm
                  exact ih _ (by rw [Std.HashSet.contains_insert, hs, beq_false_of_ne (Ne.symm hnm.1)]; rfl) hnm.2
              exact hNotIn fallback.toList {} (by simp) hNotFb
            rw [hNotK] at hkc
            exact Std.HashMap.getElem?_eq_none (by rw [← Std.HashMap.contains_iff_mem]; simp [hkc])
          simp [hfmNone]
    · have hRmNone : (recordMap recArr)[a]? = none := by
        rw [← recordMapFastNodup_getElem? recArr hnd a]
        unfold recordMapFastNodup; rw [← Array.foldl_toList, foldl_insert_getElem?_of_not_mem _ _ a hInRec]
        simp
      have hNotM : a ∉ (recArr.toList.filter (fun p => isMutsInfo p.2.info)).map Prod.fst := by
        intro hmF; apply hInRec
        rw [List.mem_map] at hmF ⊢
        rcases hmF with ⟨q, hq, rfl⟩; exact ⟨q, (List.mem_filter.mp hq).1, rfl⟩
      have hRcNone : recSpecMap.contains a = false := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, hRecSpecGet a, hRmNone]
        cases specialAddrs.contains a <;> rfl
      rw [foldl_insert_getElem?_of_not_mem _ _ a hNotM, hM0Get a, hRcNone, hRmNone, ← hfm a]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hfa : fm[a]? with
      | none => rfl
      | some c => by_cases hm : isMutsInfo c.info = true <;> simp [hm]
  let fbExtra := fallback.filter (fun (a, _) => !recSpecMap.contains a)
  have hFbEq : fbExtra = fallback.filter (fun (a, _) => !(knownSpecOf recArr).contains a) := by
    dsimp only [fbExtra]
    apply Array.ext'
    simp only [Array.toList_filter]
    apply List.filter_congr
    intro p hp
    have hSp : specialAddrs.contains p.1 = true := hSpecFb p hp
    have hC : recSpecMap.contains p.1 = (knownSpecOf recArr).contains p.1 := by
      rw [Std.HashMap.contains_eq_isSome_getElem?, hRecSpecGet p.1]
      simp only [hSp, ↓reduceIte]
      rw [← Std.HashMap.contains_eq_isSome_getElem?, recordMap_contains_eq_known]
    rw [hC]
  have hFbNotInRec : ∀ p ∈ fbExtra.toList, (recordMap recArr)[p.1]? = none := by
    intro p hp
    dsimp only [fbExtra] at hp
    rw [Array.toList_filter, List.mem_filter] at hp
    have hSp : specialAddrs.contains p.1 = true := hSpecFb p hp.1
    have hRcF : recSpecMap.contains p.1 = false := by simpa using hp.2
    have hRcNone : recSpecMap[p.1]? = none :=
      Std.HashMap.getElem?_eq_none (by rw [← Std.HashMap.contains_iff_mem]; simp [hRcF])
    rw [hRecSpecGet p.1] at hRcNone
    simp only [hSp, ↓reduceIte] at hRcNone
    exact hRcNone
  let roles : Bindings .anon := bindingsOf specStore t
  let fullStoreSpec : Store := fun a => (recordMap recArr)[a]? <|> ((recordMap fallback)[a]? <|> none)
  have hSpecMuts : ∀ (a : Address),
      (match specStore a with | some c => if isMutsInfo c.info then some c else none | none => none) =
      (match fullStoreSpec a with | some c => if isMutsInfo c.info then some c else none | none => none) := by
    intro a
    dsimp only [specStore, fullStoreSpec]
    have hma := hMutsAgree a
    dsimp only [mutsStore] at hma
    rw [hRecSpecGet a, ← hfm a]
    by_cases hSp : specialAddrs.contains a = true
    · simp only [hSp, ↓reduceIte]
      cases hr : (recordMap recArr)[a]? with
      | some c => rfl
      | none =>
        cases hf : fm[a]? with
        | some c => rfl
        | none => rw [hr, ← hfm a, hf] at hma; exact hma
    · have hSpF : specialAddrs.contains a = false := Bool.eq_false_iff.mpr hSp
      simp only [hSpF, Bool.false_eq_true, ↓reduceIte]
      cases hf : fm[a]? with
      | none => rw [← hfm a, hf] at hma; exact hma
      | some c =>
        exfalso
        have hInFb : a ∈ fallback.toList.map Prod.fst :=
          Classical.byContradiction fun hNot => by
            have hkc := recordMap_contains_eq_known fallback a
            have hNotK : (knownSpecOf fallback).contains a = false := by
              unfold knownSpecOf; rw [← Array.foldl_toList]
              have hNotIn : ∀ (ys : List (Address × Ixon.Constant)) (s : Std.HashSet Address),
                  s.contains a = false → a ∉ ys.map Prod.fst →
                  (ys.foldl (fun s (k, _) => s.insert k) s).contains a = false := by
                intro ys; induction ys with
                | nil => intro _ hs _; exact hs
                | cons q rest ih =>
                  intro s hs hnm
                  simp only [List.map_cons, List.mem_cons, not_or] at hnm
                  exact ih _ (by rw [Std.HashSet.contains_insert, hs, beq_false_of_ne (Ne.symm hnm.1)]; rfl) hnm.2
              exact hNotIn fallback.toList {} (by simp) hNot
            rw [hNotK] at hkc
            have hNone : (recordMap fallback)[a]? = none :=
              Std.HashMap.getElem?_eq_none (by rw [← Std.HashMap.contains_iff_mem]; simp [hkc])
            rw [hfm a, hNone] at hf; cases hf
        rw [List.mem_map] at hInFb
        rcases hInFb with ⟨q, hq, hqEq⟩
        exact hSp (hqEq ▸ hSpecFb q hq)
  have hMutsOnly : ∀ (x : Address) (mc : Ixon.Constant), mutsMap[x]? = some mc → isMutsInfo mc.info = true := by
    have hM0Only : ∀ (xs : List (Address × Ixon.Constant)) (acc : Std.HashMap Address Ixon.Constant),
        (∀ (x : Address) (mc : Ixon.Constant), acc[x]? = some mc → isMutsInfo mc.info = true) →
        ∀ (x : Address) (mc : Ixon.Constant), (xs.foldl (fun mp (k, _) =>
          if recSpecMap.contains k then mp
          else match fm[k]? with
            | some c => if isMutsInfo c.info then mp.insert k c else mp
            | none => mp) acc)[x]? = some mc → isMutsInfo mc.info = true := by
      intro xs; induction xs with
      | nil => intro _ h; exact h
      | cons p rest ih =>
        intro acc hacc
        apply ih
        intro x mc hmc
        dsimp only at hmc
        by_cases hrc : recSpecMap.contains p.1 = true
        · simp only [hrc, ↓reduceIte] at hmc; exact hacc x mc hmc
        · have hrcF : recSpecMap.contains p.1 = false := Bool.eq_false_iff.mpr hrc
          simp only [hrcF, Bool.false_eq_true, ↓reduceIte] at hmc
          cases hfp : fm[p.1]? with
          | none => rw [hfp] at hmc; exact hacc x mc hmc
          | some c =>
            rw [hfp] at hmc
            dsimp only at hmc
            by_cases hm : isMutsInfo c.info = true
            · simp only [hm, ↓reduceIte, Std.HashMap.getElem?_insert] at hmc
              by_cases heq : (p.1 == x) = true
              · simp only [heq, ↓reduceIte, Option.some.injEq] at hmc; subst hmc; exact hm
              · have hne : (p.1 == x) = false := Bool.eq_false_iff.mpr heq
                simp only [hne, Bool.false_eq_true, ↓reduceIte] at hmc; exact hacc x mc hmc
            · have hmF : isMutsInfo c.info = false := Bool.eq_false_iff.mpr hm
              simp only [hmF, Bool.false_eq_true, ↓reduceIte] at hmc; exact hacc x mc hmc
    have hRecOnly : ∀ (xs : List (Address × Ixon.Constant)) (acc : Std.HashMap Address Ixon.Constant),
        (∀ p ∈ xs, isMutsInfo p.2.info = true) →
        (∀ (x : Address) (mc : Ixon.Constant), acc[x]? = some mc → isMutsInfo mc.info = true) →
        ∀ (x : Address) (mc : Ixon.Constant), (xs.foldl (fun mp (k, v) => mp.insert k v) acc)[x]? = some mc → isMutsInfo mc.info = true := by
      intro xs; induction xs with
      | nil => intro _ _ h; exact h
      | cons p rest ih =>
        intro acc hxs hacc
        apply ih _ (fun q hq => hxs q (List.mem_cons_of_mem p hq))
        intro x mc hmc
        rw [Std.HashMap.getElem?_insert] at hmc
        by_cases heq : (p.1 == x) = true
        · simp only [heq, ↓reduceIte, Option.some.injEq] at hmc; subst hmc
          exact hxs p (List.mem_cons_self ..)
        · simp only [heq] at hmc; exact hacc x mc hmc
    dsimp only [mutsMap]
    rw [← Array.foldl_toList, ← Array.foldl_toList, hRecMutsList]
    exact hRecOnly _ _ (fun q hq => (List.mem_filter.mp hq).2)
      (hM0Only fallback.toList _ (fun _ _ h => by simp at h))
  have hRolesEq : roles = bindingsOf fullStoreSpec t := by
    unfold roles bindingsOf
    congr 1
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    have hF : ∀ (xs : List (Ix.Kernel.Role × Address))
        (hxs : ∀ p ∈ xs, specialAddrs.contains p.2 = true)
        (acc : Std.HashMap (ConstRef Address) (CName .anon)),
        xs.foldl (fun m (r, a) => match resolve specStore a with
          | some ref => if m.contains ref then m else m.insert ref (Ix.Kernel.roleKey r)
          | none => m) acc =
        xs.foldl (fun m (r, a) => match resolve fullStoreSpec a with
          | some ref => if m.contains ref then m else m.insert ref (Ix.Kernel.roleKey r)
          | none => m) acc := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons p rest ih =>
        intro hxs acc
        have hpSp := hxs p (List.mem_cons_self ..)
        have hResP : resolve specStore p.2 = resolve fullStoreSpec p.2 := by
          unfold resolve
          have hAt : specStore p.2 = fullStoreSpec p.2 := by
            dsimp only [specStore, fullStoreSpec]
            rw [hRecSpecGet p.2]; simp only [hpSp, ↓reduceIte]; rw [← hfm p.2]
            cases hRm : (recordMap recArr)[p.2]? with
            | some _ => rfl
            | none =>
              cases hfa : fm[p.2]? with
              | some _ => rfl
              | none =>
                have hma := hMutsAgree p.2
                dsimp only [mutsStore] at hma
                rw [hRm, ← hfm p.2, hfa] at hma
                cases hmp : mutsMap[p.2]? with
                | none => rfl
                | some mc =>
                  have hIsM := hMutsOnly p.2 mc hmp
                  rw [hmp] at hma; dsimp only at hma; rw [hIsM] at hma
                  simp at hma
          rw [hAt]
          dsimp only [bind, Option.bind]
          cases fullStoreSpec p.2 with
          | none => rfl
          | some c => exact resolveSource_muts_congr hSpecMuts p.2 c
        simp only [List.foldl_cons, hResP]
        exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq)) _
    exact hF t.bound.toList hSpecBound {}
  have hNonTrivKeep : ∀ x ∈ recArr.toList,
      (isProjInfo x.2.info || (isSingletonInfo x.2.info && specialAddrs.contains x.1)) = false →
      isProjInfo x.2.info = false ∧
      (isSingletonInfo x.2.info = true → roles.names[ConstRef.member x.1 0]? = none) := by
    intro x hx hntF
    rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hntF
    refine ⟨hntF.1, fun hSing => ?_⟩
    have hSpF : specialAddrs.contains x.1 = false := by
      rcases hntF.2 with hS | hSp
      · rw [hSing] at hS; cases hS
      · exact hSp
    cases hRn : roles.names[ConstRef.member x.1 0]? with
    | none => rfl
    | some k =>
      exfalso
      rw [hRolesEq] at hRn
      have hFind : ∀ (xs : List (Ix.Kernel.Role × Address)) (acc : Std.HashMap (ConstRef Address) (CName .anon)),
          acc[ConstRef.member x.1 0]? = none →
          (xs.foldl (fun m (r, a) => match resolve fullStoreSpec a with
            | some ref => if m.contains ref then m else m.insert ref (Ix.Kernel.roleKey r)
            | none => m) acc)[ConstRef.member x.1 0]? = some k →
          ∃ p ∈ xs, resolve fullStoreSpec p.2 = some (ConstRef.member x.1 0) := by
        intro xs
        induction xs with
        | nil => intro acc hacc hk; simp only [List.foldl_nil] at hk; rw [hacc] at hk; cases hk
        | cons q rest ih =>
          intro acc hacc hk
          simp only [List.foldl_cons] at hk
          cases hRes : resolve fullStoreSpec q.2 with
          | none =>
            rw [hRes] at hk
            obtain ⟨p, hp, hpr⟩ := ih acc hacc hk
            exact ⟨p, List.mem_cons_of_mem q hp, hpr⟩
          | some ref =>
            rw [hRes] at hk
            dsimp only at hk
            by_cases hct : acc.contains ref = true
            · simp only [hct, ↓reduceIte] at hk
              obtain ⟨p, hp, hpr⟩ := ih acc hacc hk
              exact ⟨p, List.mem_cons_of_mem q hp, hpr⟩
            · have hctF : acc.contains ref = false := Bool.eq_false_iff.mpr hct
              simp only [hctF, Bool.false_eq_true, ↓reduceIte] at hk
              by_cases hEqRef : ref = ConstRef.member x.1 0
              · exact ⟨q, List.mem_cons_self .., hEqRef ▸ hRes⟩
              · have hneB : (ref == ConstRef.member x.1 0) = false := beq_false_of_ne hEqRef
                have hacc' : (acc.insert ref (Ix.Kernel.roleKey q.1))[ConstRef.member x.1 0]? = none := by
                  rw [Std.HashMap.getElem?_insert, hneB]; exact hacc
                obtain ⟨p, hp, hpr⟩ := ih _ hacc' hk
                exact ⟨p, List.mem_cons_of_mem q hp, hpr⟩
      unfold bindingsOf at hRn
      rw [← Array.foldl_toList] at hRn
      obtain ⟨q, hqMem, hqRes⟩ := hFind t.bound.toList {} (by simp) hRn
      have hqSpec : specialAddrs.contains q.2 = true := hSpecBound q hqMem
      have hxStore : fullStoreSpec x.1 = some x.2 := by
        dsimp only [fullStoreSpec]
        have hRm : (recordMap recArr)[x.1]? = some x.2 := by
          rw [← recordMapFastNodup_getElem? recArr hnd x.1]
          exact recordMapFastNodup_getElem?_of_mem recArr hnd hx
        rw [hRm]; rfl
      unfold resolve at hqRes
      cases hqSt : fullStoreSpec q.2 with
      | none => simp [hqSt] at hqRes
      | some qc =>
        simp only [hqSt, bind, Option.bind] at hqRes
        cases hqi : qc.info with
        | defn _ | recr _ | axio _ | quot _ =>
          unfold resolveSource at hqRes
          simp only [hqi, Option.some.injEq, ConstRef.member.injEq] at hqRes
          have hqx : q.2 = x.1 := hqRes.1
          rw [hqx, hSpF] at hqSpec; cases hqSpec
        | muts _ => unfold resolveSource at hqRes; simp [hqi] at hqRes
        | dPrj _ | iPrj _ | rPrj _ | cPrj _ =>
          have hProj : isProjInfo qc.info = true := by simp [isProjInfo, hqi]
          have hNone := resolveSource_proj_not_singleton hProj hqRes
          unfold singletonAt at hNone
          simp only [hxStore, bind, Option.bind] at hNone
          cases hxi : x.2.info <;> simp [isSingletonInfo, hxi] at hSing hNone
  have hNonTrivByA := keysByAddressNonTrivCap_eq_filter mutsStore roles fm recArr nonTrivRecs fbExtra
    (fun p => isProjInfo p.2.info || (isSingletonInfo p.2.info && specialAddrs.contains p.1))
    hNonTrivList hNonTrivKeep
  have hNonTrivAddr := keysAddressProjFastCap_eq_filter mutsStore fm recArr nonTrivRecs fbExtra
    (fun p => isProjInfo p.2.info || (isSingletonInfo p.2.info && specialAddrs.contains p.1))
    hNonTrivList (fun x _ hpr => by simp [hpr])
  ⟨fm, hfm, mutsMap, mutsStore, roles, recRecs, nonTrivRecs, fbExtra,
   hRecRecsList, hNonTrivByA, hNonTrivAddr, hMutsAgree, hFbEq, hRolesEq, hFbNotInRec⟩

/-- Pre-sized single-stage parallel `streamContext` builder:
- Drops `knownFast` completely (reusing `m.contains`).
- Uses projections-only `keys.address` (skipping ~83k singletons).
- Uses a `< 0.5 ms` parallel pre-scan (`scanAuxPar`) to extract `.muts` (~900),
  recursor-bearing (~900), and special (`t.bound ∪ fallback`, ≤ 130) records so
  `m+buildIndex`, `keysByAddressFastMuts`, `keysAddressProjFast`, `blobMap+lits`,
  and `onStage1` (`fenceOfPar`) ALL execute concurrently in ONE single stage! -/
private def streamContextParCoreIO {α : Type} (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant)) (recArr : Array (Address × Ixon.Constant))
    (hArr : recArr = constants.toArray)
    (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (workers : Nat) (persist : Bool) (phaseLog : Bool := false)
    (hNodup? : Option (PLift (recArr.toList.map Prod.fst).Nodup) := none)
    (onStage1 : Unit → α)
    (preM? : Option (PreBuiltMap recArr) := none) :
    IO (StreamCxResult t pre constants blobs hint × { x : α // x = onStage1 () }) := do
  let fallback := pre.records ++ pre.evidence
  let maxTasks := Nat.max 1 workers
  if maxTasks == 1 || recArr.size ≤ 256 then
    let extra := onStage1 ()
    let ⟨mLookup, mContains, hm, hKnown⟩ : PreBuiltMap recArr :=
      match preM? with
      | some pm => pm
      | none =>
        let ⟨m, hm⟩ : { x : Std.HashMap Address Ixon.Constant // ∀ (a : Address), x[a]? = (recordMap recArr)[a]? } :=
          match hNodup? with
          | some ⟨hnd⟩ => ⟨recordMapFastNodup recArr, recordMapFastNodup_getElem? recArr hnd⟩
          | none => ⟨recordMapFast recArr, recordMapFast_getElem? recArr⟩
        ⟨fun a => m[a]?, m.contains, hm, fun a => by
          rw [Std.HashMap.contains_eq_isSome_getElem?, hm a, ← Std.HashMap.contains_eq_isSome_getElem?,
              recordMap_contains_eq_known]⟩
    let fm := recordMapFast fallback
    have hfm : ∀ (a : Address), fm[a]? = (recordMap fallback)[a]? := recordMapFast_getElem? fallback
    let store : Store := fun a => mLookup a <|> (fm[a]? <|> none)
    have hStoreEq : store = fun a => (recordMap recArr)[a]? <|> ((recordMap fallback)[a]? <|> none) :=
      funext fun a => by dsimp only [store]; rw [hm a, hfm a]
    let blobMap := blobMapFast (blobs ++ pre.blobs)
    have hBlobMap : ∀ (a : Address), blobMap[a]? = (blobMapSpec (blobs ++ pre.blobs))[a]? :=
      blobMapFast_getElem? (blobs ++ pre.blobs)
    have hBlobEq : (fun a => blobMap[a]?) = (fun a => (blobMapSpec (blobs ++ pre.blobs))[a]?) :=
      funext hBlobMap
    let lits := buildLitCache (blobMap[·]?) (blobs ++ pre.blobs)
    let fbExtra := fallback.filter (fun (a, _) => !mContains a)
    let fbExtraSpec := fallback.filter (fun (a, _) => !(knownSpecOf recArr).contains a)
    have hFbEq : fbExtra = fbExtraSpec := by
      dsimp only [fbExtra, fbExtraSpec]; simp only [funext hKnown]
    let all := if fbExtra.isEmpty then recArr else recArr ++ fbExtra
    have hAllEq : all = recArr ++ fbExtra := by
      dsimp only [all]; split
      · next h => rw [Array.isEmpty_iff.mp h, Array.append_empty]
      · rfl
    let roles := bindingsOf store t
    let recRecs := recArr.filter (fun p => !(recursorMembers p.2).isEmpty)
    let index := buildIndex store (indexedRecsOnly store mContains recRecs fallback)
    have hIdxEq : index = buildIndex store (indexedRecords store recArr fallback) := by
      dsimp only [index, recRecs]
      rw [indexedRecsOnly_eq_filter store (knownSpecOf recArr) hKnown recArr fallback,
          buildIndex_filter_recs]
      rfl
    let ⟨byA, bl?, hbyASound, hbyAMem, hBlOpt⟩ :
        (x : Std.HashMap Address (CName .anon)) ×
        (bl : Option ByteArray) ×
        PLift (∀ a k, x[a]? = some k → keyOfAddress store roles a = some k) ×
        PLift (∀ a, x[a]?.getD (Key.id a) = (keysByAddressFold store roles (recArr ++ fbExtra))[a]?.getD (Key.id a)) ×
        PLift (∀ b, bl = some b → ∀ a, (x.contains a = true ∨ roles.names.contains (.member a 0) = true) → bitBloomMayContain b a = true) :=
      match hNodup? with
      | some ⟨hnd⟩ =>
        have hStMem : ∀ p ∈ recArr.toList, store p.1 = some p.2 := by
          intro p hp; dsimp only [store]
          have hmp : mLookup p.1 = some p.2 := by
            rw [hm p.1, ← recordMapFastNodup_getElem? recArr hnd p.1]
            exact recordMapFastNodup_getElem?_of_mem recArr hnd hp
          rw [hmp]; rfl
        have hFbSt : ∀ p ∈ fbExtra.toList, store p.1 = fm[p.1]? := by
          intro p hp
          dsimp only [fbExtra] at hp
          rw [Array.toList_filter, List.mem_filter] at hp
          have hc : (knownSpecOf recArr).contains p.1 = false := by
            rw [← hKnown p.1]; simpa using hp.2
          have hmNone : mLookup p.1 = none := by
            rw [hm p.1]
            have hkc := recordMap_contains_eq_known recArr p.1
            rw [hc] at hkc
            exact Std.HashMap.getElem?_eq_none (by rw [← Std.HashMap.contains_iff_mem]; simp [hkc])
          dsimp only [store]; rw [hmNone]; cases fm[p.1]? <;> rfl
        let res := keysByAddressNonTriv store roles fm recArr fbExtra
        have hSpec := keysByAddressNonTriv_spec (fun _ => rfl) roles fm recArr fbExtra hnd hStMem hFbSt
        ⟨res.1, some res.2, ⟨hSpec.1⟩, ⟨hSpec.2.2⟩, ⟨fun b hb => by cases hb; exact hSpec.2.1⟩⟩
      | none =>
        have hKf0 := keysOf_fields store roles (recArr ++ fbExtra)
        ⟨keysByAddressFoldPre store roles all, none,
         ⟨fun a k hk => (keysOf store roles (recArr ++ fbExtra)).byAddress_sound a k
            (by rw [hKf0.1, ← hAllEq, ← keysByAddressFoldPre_getElem? store roles all a]; exact hk)⟩,
         ⟨fun a => by rw [keysByAddressFoldPre_getElem?, hAllEq]⟩,
         ⟨fun _ h => nomatch h⟩⟩
    let reconstruct := projectionAddress Address.admissionHash store
    let ⟨addr, haddrSound, haddrOf⟩ :
        (x : Std.HashMap (ConstRef Address) Address) ×
        PLift (∀ r a, x[r]? = some a → resolve store a = some r) ×
        PLift (∀ (r : ConstRef Address), ((match x[r]? with
          | some a => pure a
          | none => match singletonAt store r with
            | some a => pure a
            | none => match reconstruct r with
              | some a => pure a
              | none => declined s!"a member of block {r.block} has no projection record") : ReadM Address) =
          (match (keysAddressFold store (recArr ++ fbExtra))[r]? with
          | some a => pure a
          | none => match singletonAt store r with
            | some a => pure a
            | none => match reconstruct r with
              | some a => pure a
              | none => declined s!"a member of block {r.block} has no projection record")) :=
      match hNodup? with
      | some ⟨hnd⟩ =>
        have hStMem : ∀ p ∈ recArr.toList, store p.1 = some p.2 := by
          intro p hp; dsimp only [store]
          have hmp : mLookup p.1 = some p.2 := by
            rw [hm p.1, ← recordMapFastNodup_getElem? recArr hnd p.1]
            exact recordMapFastNodup_getElem?_of_mem recArr hnd hp
          rw [hmp]; rfl
        have hFbSt : ∀ p ∈ fbExtra.toList, store p.1 = fm[p.1]? := by
          intro p hp
          dsimp only [fbExtra] at hp
          rw [Array.toList_filter, List.mem_filter] at hp
          have hc : (knownSpecOf recArr).contains p.1 = false := by
            rw [← hKnown p.1]; simpa using hp.2
          have hmNone : mLookup p.1 = none := by
            rw [hm p.1]
            have hkc := recordMap_contains_eq_known recArr p.1
            rw [hc] at hkc
            exact Std.HashMap.getElem?_eq_none (by rw [← Std.HashMap.contains_iff_mem]; simp [hkc])
          dsimp only [store]; rw [hmNone]; cases fm[p.1]? <;> rfl
        have ⟨hs, ha⟩ := keysAddressProjFast_sound_and_addressOf (fun _ => rfl) recArr fbExtra
          hStMem hFbSt roles reconstruct
        ⟨keysAddressProjFast store fm recArr fbExtra, ⟨hs⟩, ⟨ha⟩⟩
      | none =>
        have hKf0 := keysOf_fields store roles (recArr ++ fbExtra)
        ⟨keysAddressFoldPre store all,
         ⟨fun r a ha => (keysOf store roles (recArr ++ fbExtra)).address_sound r a
            (by rw [hKf0.2, ← hAllEq, ← keysAddressFoldPre_getElem? store all r]; exact ha)⟩,
         ⟨fun r => by rw [keysAddressFoldPre_getElem?, hAllEq]⟩⟩
    have hKf := keysOf_fields store roles (recArr ++ fbExtra)
    let keys : Keys .anon store roles := {
      byAddress := byA
      address := addr
      byAddress_sound := hbyASound.down
      address_sound := haddrSound.down
    }
    let cx : Ctx .anon := {
      store, blob := (blobMap[·]?), roles, index, hint, reconstruct, keys
    }
    let ntBloom? : Option (NonTrivBloom cx) :=
      match bl?, hBlOpt with
      | some b, ⟨hB⟩ => some ⟨b, hB b rfl⟩
      | none, _ => none
    have hCx : CtxEquiv cx (streamContext Address.admissionHash t pre constants blobs hint) := by
      subst hArr
      unfold streamContext contextOf contextWith
      exact {
        store := hStoreEq
        blob := hBlobEq
        roles := by dsimp only [cx, roles]; rw [hStoreEq]
        reconstruct := by dsimp only [cx, reconstruct]; rw [hStoreEq]
        index := by dsimp only [cx]; rw [hIdxEq, hStoreEq]
        hint := rfl
        memberKeyAt := fun a => by
          dsimp only [cx, keys]
          rw [hbyAMem.down a, ← hKf.1, hFbEq]
          dsimp only [roles, fbExtraSpec, fallback]
          rw [hStoreEq]
        addressOf := fun r => by
          unfold Ctx.addressOf
          dsimp only [cx, keys]
          refine (haddrOf.down r).trans ?_
          rw [← hKf.2, hFbEq]
          dsimp only [roles, fbExtraSpec, fallback, reconstruct]
          rw [hStoreEq]
          rfl
      }
    return (⟨cx, lits, blobMap, hBlobMap, hCx, ntBloom?⟩, ⟨extra, rfl⟩)
  else
    match hNodup? with
    | some ⟨hnd⟩ =>
      -- Fast single-stage parallel path (`hNodup` available):
      -- Reuses `preM?` (`fp.store` + `tierSet`) when available (ZERO 98k HashMap build!),
      -- builds 6.5× smaller non-trivial `byA` + 16 KiB bit-Bloom (`keysByAddressNonTriv`),
      -- and runs `m+buildIndex`, `byA+bloom`, proj-only `address`, `blobMap+lits`,
      -- and `onStage1` (`fenceOfParWith`) concurrently in ONE parallel wave!
      let ts0 ← IO.monoMsNow
      let ps := buildPreScanStage1 workers t recArr fallback hnd
      let fm := ps.fm
      have hfm := ps.hfm
      let mutsMap := ps.mutsMap
      let mutsStore := ps.mutsStore
      let roles := ps.roles
      let recRecs := ps.recRecs
      let nonTrivRecs := ps.nonTrivRecs
      let fbExtra := ps.fbExtra
      let fullStoreSpec : Store := fun a => (recordMap recArr)[a]? <|> ((recordMap fallback)[a]? <|> none)
      if persist then
        markPersistentAny fm
        markPersistentAny mutsMap
        markPersistentAny mutsStore
        markPersistentAny roles
        markPersistentAny nonTrivRecs
        if !fbExtra.isEmpty then markPersistentAny fbExtra
      let ts1 ← IO.monoMsNow
      let mIdxTask ← IO.asTask (prio := .default) do
        let ⟨mLookup, mContains, hm, hKnown⟩ : PreBuiltMap recArr ←
          match preM? with
          | some pm => pure pm
          | none =>
            let m := recordMapFastNodup recArr
            have hm0 : ∀ (a : Address), m[a]? = (recordMap recArr)[a]? := recordMapFastNodup_getElem? recArr hnd
            if persist then markPersistentAny m
            pure ⟨fun a => m[a]?, m.contains, hm0, fun a => by
              rw [Std.HashMap.contains_eq_isSome_getElem?, hm0 a, ← Std.HashMap.contains_eq_isSome_getElem?,
                  recordMap_contains_eq_known]⟩
        let store : Store := fun a => mLookup a <|> (fm[a]? <|> none)
        have hStSpec : store = fun a => mLookup a <|> ((recordMap fallback)[a]? <|> none) :=
          funext fun a => by dsimp only [store]; rw [hfm a]
        let index := buildIndex store (indexedRecsOnly store mContains recRecs fallback)
        if persist then markPersistentAny index
        have hIdx : index = buildIndex (fun a => mLookup a <|> ((recordMap fallback)[a]? <|> none))
            (indexedRecords (fun a => mLookup a <|> ((recordMap fallback)[a]? <|> none)) recArr fallback) := by
          have hRR : recRecs = recArr.filter (fun p => !(recursorMembers p.2).isEmpty) := by
            apply Array.ext'; rw [ps.hRecRecsList, Array.toList_filter]
          dsimp only [index]
          rw [hRR, indexedRecsOnly_eq_filter store (knownSpecOf recArr) hKnown recArr fallback,
              buildIndex_filter_recs, ← hStSpec]
          rfl
        pure (MIdxStage1.mk mLookup hm index hIdx)
      let blobLitsTask ← IO.asTask (prio := .default) do
        let blobMap := blobMapFast (blobs ++ pre.blobs)
        let lits := buildLitCache (blobMap[·]?) (blobs ++ pre.blobs)
        if persist then
          markPersistentAny blobMap
          markPersistentAny lits
        pure (BlobLitsStage1.mk blobMap (blobMapFast_getElem? (blobs ++ pre.blobs)) lits)
      let byATask ← IO.asTask (prio := .default) do
        let pair := keysByAddressNonTrivCap mutsStore roles fm nonTrivRecs fbExtra (recArr.size / 4 + 128)
        if persist then
          markPersistentAny pair.1
          markPersistentAny pair.2
        pure (⟨pair, ps.hNonTrivByA⟩ : { x : Std.HashMap Address (CName .anon) × ByteArray //
          x = keysByAddressNonTriv mutsStore roles fm recArr fbExtra })
      let addrTask ← IO.asTask (prio := .default) do
        let addr := keysAddressProjFastCap mutsStore fm nonTrivRecs fbExtra (recArr.size / 4 + 64)
        if persist then markPersistentAny addr
        pure (⟨addr, ps.hNonTrivAddr⟩ : { x : Std.HashMap (ConstRef Address) Address //
          x = keysAddressProjFast mutsStore fm recArr fbExtra })
      let extra := onStage1 ()
      let mIdx ← IO.ofExcept (← IO.wait mIdxTask)
      let blRes ← IO.ofExcept (← IO.wait blobLitsTask)
      let ⟨byAPair, hbyAPairEq⟩ ← IO.ofExcept (← IO.wait byATask)
      let ⟨addr, haddrEq⟩ ← IO.ofExcept (← IO.wait addrTask)
      let ts2 ← IO.monoMsNow
      if phaseLog then
        IO.eprintln s!"[whole-fast]   streamCxPar: scan={ts1 - ts0}ms par1={ts2 - ts1}ms"
      let mLookup := mIdx.lookup
      have hm := mIdx.hLookup
      let index := mIdx.index
      let blobMap := blRes.blobMap
      have hBlobMap := blRes.hBlobMap
      let lits := blRes.lits
      let byA := byAPair.1
      let ntBl := byAPair.2
      let store : Store := fun a => mLookup a <|> (fm[a]? <|> none)
      have hStoreEq : store = fullStoreSpec :=
        funext fun a => by dsimp only [store, fullStoreSpec, mLookup, fm]; rw [hm a, hfm a]
      have hBlobEq : (fun a => blobMap[a]?) = (fun a => (blobMapSpec (blobs ++ pre.blobs))[a]?) :=
        funext hBlobMap
      have hMutsSt : ∀ (a : Address),
          (match mutsStore a with | some c => if isMutsInfo c.info then some c else none | none => none) =
          (match store a with | some c => if isMutsInfo c.info then some c else none | none => none) := by
        rw [hStoreEq]; exact ps.hMutsAgree
      have hRecStore : ∀ p ∈ recArr.toList, store p.1 = some p.2 := by
        intro p hp; dsimp only [store]
        have hmp : mLookup p.1 = some p.2 := by
          dsimp only [mLookup]
          rw [hm p.1, ← recordMapFastNodup_getElem? recArr hnd p.1]
          exact recordMapFastNodup_getElem?_of_mem recArr hnd hp
        rw [hmp]; rfl
      have hFbStore : ∀ p ∈ fbExtra.toList, store p.1 = fm[p.1]? := by
        intro p hp
        have hmNone : mLookup p.1 = none := by
          dsimp only [mLookup]
          rw [hm p.1]; exact ps.hFbNotInRec p hp
        dsimp only [store]; rw [hmNone]; cases fm[p.1]? <;> rfl
      let reconstruct := projectionAddress Address.admissionHash store
      have hByASpec := keysByAddressNonTriv_spec hMutsSt roles fm recArr fbExtra hnd hRecStore hFbStore
      have hByASound : ∀ a k, byA[a]? = some k → keyOfAddress store roles a = some k := by
        dsimp only [byA]; rw [hbyAPairEq]; exact hByASpec.1
      have hBlSound : ∀ a, (byA.contains a = true ∨ roles.names.contains (ConstRef.member a 0) = true) →
          bitBloomMayContain ntBl a = true := by
        dsimp only [byA, ntBl]; rw [hbyAPairEq]; exact hByASpec.2.1
      have hByAMem : ∀ (a : Address), byA[a]?.getD (Key.id (md := .anon) a) =
          (keysByAddressFold store roles (recArr ++ fbExtra))[a]?.getD (Key.id (md := .anon) a) := by
        dsimp only [byA]; rw [hbyAPairEq]; exact hByASpec.2.2
      have ⟨haddrSound0, haddrOf0⟩ := keysAddressProjFast_sound_and_addressOf hMutsSt recArr fbExtra
        hRecStore hFbStore roles reconstruct
      have haddrSound : ∀ r a, addr[r]? = some a → resolve store a = some r := by
        rw [haddrEq]; exact haddrSound0
      have hKf := keysOf_fields store roles (recArr ++ fbExtra)
      let keys : Keys .anon store roles := {
        byAddress := byA
        address := addr
        byAddress_sound := hByASound
        address_sound := haddrSound
      }
      let cx : Ctx .anon := {
        store, blob := (blobMap[·]?), roles, index, hint, reconstruct, keys
      }
      have hIdxEq : index = buildIndex store (indexedRecords store recArr fallback) := by
        have hS1 : (fun a => mLookup a <|> ((recordMap fallback)[a]? <|> none)) = store :=
          funext fun a => by dsimp only [store]; rw [hfm a]
        dsimp only [index]
        rw [mIdx.hIdx, hS1]
      have hCx : CtxEquiv cx (streamContext Address.admissionHash t pre constants blobs hint) := by
        subst hArr
        unfold streamContext contextOf contextWith
        exact {
          store := hStoreEq
          blob := hBlobEq
          roles := by dsimp only [cx]; exact ps.hRolesEq
          reconstruct := by dsimp only [cx, reconstruct]; rw [hStoreEq]
          index := by dsimp only [cx]; rw [hIdxEq, hStoreEq]
          hint := rfl
          memberKeyAt := fun a => by
            dsimp only [cx, keys]
            rw [hByAMem a, ← hKf.1]
            dsimp only [fbExtra, roles, fallback]
            rw [ps.hFbEq, ps.hRolesEq, hStoreEq]
          addressOf := fun r => by
            unfold Ctx.addressOf
            dsimp only [cx, keys]
            rw [haddrEq]
            refine (haddrOf0 r).trans ?_
            rw [← hKf.2]
            dsimp only [fbExtra, roles, fallback, reconstruct]
            rw [ps.hFbEq, ps.hRolesEq, hStoreEq]
            rfl
        }
      if persist then
        markPersistentAny store
        markPersistentAny cx
      return (⟨cx, lits, blobMap, hBlobMap, hCx, some ⟨ntBl, hBlSound⟩⟩, ⟨extra, rfl⟩)
    | none =>
      let ts0 ← IO.monoMsNow
      let mTask ← IO.asTask (prio := .default) do
        let m := recordMapFast recArr
        if persist then markPersistentAny m
        pure (⟨m, recordMapFast_getElem? recArr⟩ :
          { x : Std.HashMap Address Ixon.Constant // ∀ (a : Address), x[a]? = (recordMap recArr)[a]? })
      let fbTask ← IO.asTask (prio := .default) do
        let fm := recordMapFast fallback
        let blobMap := blobMapFast (blobs ++ pre.blobs)
        if persist then
          markPersistentAny fm
          markPersistentAny blobMap
        pure (FbStage1.mk fm (recordMapFast_getElem? fallback) blobMap
          (blobMapFast_getElem? (blobs ++ pre.blobs)))
      let extra := onStage1 ()
      let ⟨m, hm⟩ ← IO.ofExcept (← IO.wait mTask)
      let fbRes ← IO.ofExcept (← IO.wait fbTask)
      let fm := fbRes.fm
      have hfm := fbRes.hfm
      let blobMap := fbRes.blobMap
      have hBlobMap := fbRes.hBlobMap
      let ts1 ← IO.monoMsNow
      let store : Store := fun a => m[a]? <|> (fm[a]? <|> none)
      have hStoreEq : store = fun a => (recordMap recArr)[a]? <|> ((recordMap fallback)[a]? <|> none) :=
        funext fun a => by dsimp only [store]; rw [hm a, hfm a]
      have hBlobEq : (fun a => blobMap[a]?) = (fun a => (blobMapSpec (blobs ++ pre.blobs))[a]?) :=
        funext hBlobMap
      have hKnown : ∀ a, m.contains a = (knownSpecOf recArr).contains a := fun a => by
        rw [Std.HashMap.contains_eq_isSome_getElem?, hm a, ← Std.HashMap.contains_eq_isSome_getElem?,
            recordMap_contains_eq_known]
      let fbExtra := fallback.filter (fun (a, _) => !m.contains a)
      let fbExtraSpec := fallback.filter (fun (a, _) => !(knownSpecOf recArr).contains a)
      have hFbEq : fbExtra = fbExtraSpec := by
        dsimp only [fbExtra, fbExtraSpec]; simp only [funext hKnown]
      let all := if fbExtra.isEmpty then recArr else recArr ++ fbExtra
      have hAllEq : all = recArr ++ fbExtra := by
        dsimp only [all]; split
        · next h => rw [Array.isEmpty_iff.mp h, Array.append_empty]
        · rfl
      let roles := bindingsOf store t
      if persist then
        markPersistentAny store
        if !fbExtra.isEmpty then markPersistentAny all
        markPersistentAny roles
      let ts2 ← IO.monoMsNow
      let idxTask ← IO.asTask (prio := .default) do
        let recRecs := recArr.filter (fun p => !(recursorMembers p.2).isEmpty)
        let index := buildIndex store (indexedRecsOnly store m.contains recRecs fallback)
        if persist then markPersistentAny index
        pure (⟨index, rfl⟩ : { x // x = buildIndex store (indexedRecsOnly store m.contains recRecs fallback) })
      let litsTask ← IO.asTask (prio := .default) do
        let lits := buildLitCache (blobMap[·]?) (blobs ++ pre.blobs)
        if persist then markPersistentAny lits
        pure lits
      let byATask ← IO.asTask (prio := .default) do
        let res : { x : Std.HashMap Address (CName .anon) //
            ∀ (a : Address), x[a]? = (keysByAddressFold store roles (recArr ++ fbExtra))[a]? } :=
          ⟨keysByAddressFoldPre store roles all,
           fun a => by rw [keysByAddressFoldPre_getElem?, hAllEq]⟩
        if persist then markPersistentAny res.1
        pure res
      let addrTask ← IO.asTask (prio := .default) do
        let res : { x : Std.HashMap (ConstRef Address) Address //
            ∀ (r : ConstRef Address), x[r]? = (keysAddressFold store (recArr ++ fbExtra))[r]? } :=
          ⟨keysAddressFoldPre store all,
           fun r => by rw [keysAddressFoldPre_getElem?, hAllEq]⟩
        if persist then markPersistentAny res.1
        pure res
      let ⟨index, hidx⟩ ← IO.ofExcept (← IO.wait idxTask)
      let lits ← IO.ofExcept (← IO.wait litsTask)
      let ⟨byA, hbyA⟩ ← IO.ofExcept (← IO.wait byATask)
      let ⟨addr, haddr⟩ ← IO.ofExcept (← IO.wait addrTask)
      let ts3 ← IO.monoMsNow
      if phaseLog then
        IO.eprintln s!"[whole-fast]   streamCxPar: s1+fence={ts1 - ts0}ms mid={ts2 - ts1}ms s2={ts3 - ts2}ms"
      have hIdxEq : index = buildIndex store (indexedRecords store recArr fallback) := by
        rw [hidx, indexedRecsOnly_eq_filter store (knownSpecOf recArr) hKnown recArr fallback,
            buildIndex_filter_recs]
        rfl
      have hKf := keysOf_fields store roles (recArr ++ fbExtra)
      let keys : Keys .anon store roles := {
        byAddress := byA
        address := addr
        byAddress_sound := fun a k hk =>
          (keysOf store roles (recArr ++ fbExtra)).byAddress_sound a k
            (by rw [hKf.1, ← hbyA a]; exact hk)
        address_sound := fun r a ha =>
          (keysOf store roles (recArr ++ fbExtra)).address_sound r a
            (by rw [hKf.2, ← haddr r]; exact ha)
      }
      let cx : Ctx .anon := {
        store, blob := (blobMap[·]?), roles, index, hint,
        reconstruct := projectionAddress Address.admissionHash store, keys
      }
      have hCx : CtxEquiv cx (streamContext Address.admissionHash t pre constants blobs hint) := by
        subst hArr
        unfold streamContext contextOf contextWith
        exact {
          store := hStoreEq
          blob := hBlobEq
          roles := by dsimp only [cx, roles]; rw [hStoreEq]
          reconstruct := by dsimp only [cx]; rw [hStoreEq]
          index := by dsimp only [cx]; rw [hIdxEq, hStoreEq]
          hint := rfl
          memberKeyAt := fun a => by
            dsimp only [cx, keys]
            rw [hbyA a, ← hKf.1, hFbEq]
            dsimp only [roles, fbExtraSpec, fallback]
            rw [hStoreEq]
          addressOf := fun r => by
            unfold Ctx.addressOf
            dsimp only [cx, keys]
            rw [haddr r, ← hKf.2, hFbEq]
            dsimp only [roles, fbExtraSpec, fallback]
            rw [hStoreEq]
        }
      if persist then
        markPersistentAny cx
      return (⟨cx, lits, blobMap, hBlobMap, hCx, none⟩, ⟨extra, rfl⟩)

/-- Fast context builder for `readTier`: skips `buildIndex` (unused by `readTier`),
reuses the already-built persistent `allStore` (`fp.store`) and `blobMap`, and
uses 6.5× smaller non-trivial `keys.byAddress` + projections-only `keys.address`. -/
private def buildTierCtxFast (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant))
    (hNodup : (constants.map Prod.fst).Nodup)
    (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (blobMap : Std.HashMap Address ByteArray)
    (hBlobMap : ∀ (a : Address), blobMap[a]? = (blobMapSpec (blobs ++ pre.blobs))[a]?)
    (allStore : RecordStore)
    (hAllStore : ∀ (a : Address), allStore[a]? = (recordMap constants.toArray)[a]?) :
    { cx : Ctx .anon //
      TierCtxEquiv cx (streamContext Address.admissionHash t pre constants blobs hint) } :=
  let recArr := constants.toArray
  have hnd : (recArr.toList.map Prod.fst).Nodup := by simpa [recArr] using hNodup
  let fallback := pre.records ++ pre.evidence
  let m := allStore
  have hm : ∀ (a : Address), m[a]? = (recordMap recArr)[a]? := hAllStore
  let fm := recordMapFast fallback
  have hfm : ∀ (a : Address), fm[a]? = (recordMap fallback)[a]? := recordMapFast_getElem? fallback
  let store : Store := fun a => m[a]? <|> (fm[a]? <|> none)
  have hStoreEq : store = fun a => (recordMap recArr)[a]? <|> ((recordMap fallback)[a]? <|> none) :=
    funext fun a => by dsimp only [store]; rw [hm a, hfm a]
  have hBlobEq : (fun a => blobMap[a]?) = (fun a => (blobMapSpec (blobs ++ pre.blobs))[a]?) :=
    funext hBlobMap
  let fbExtra := fallback.filter (fun (a, _) => !m.contains a)
  let knownSpec : Std.HashSet Address := knownSpecOf recArr
  have hContainsEq : ∀ (a : Address), m.contains a = knownSpec.contains a := fun a => by
    rw [Std.HashMap.contains_eq_isSome_getElem?, hm a, ← Std.HashMap.contains_eq_isSome_getElem?,
        recordMap_contains_eq_known]
  have hFbEq : fbExtra = fallback.filter (fun (a, _) => !knownSpec.contains a) := by
    dsimp only [fbExtra]; simp only [funext hContainsEq]
  let roles := bindingsOf store t
  have hStMem : ∀ p ∈ recArr.toList, store p.1 = some p.2 := by
    intro p hp; dsimp only [store]
    have hmp : m[p.1]? = some p.2 := by
      rw [hm p.1, ← recordMapFastNodup_getElem? recArr hnd p.1]
      exact recordMapFastNodup_getElem?_of_mem recArr hnd hp
    rw [hmp]; rfl
  have hFbSt : ∀ p ∈ fbExtra.toList, store p.1 = fm[p.1]? := by
    intro p hp
    dsimp only [fbExtra] at hp
    rw [Array.toList_filter, List.mem_filter] at hp
    have hmNone : m[p.1]? = none := by
      have hc : m.contains p.1 = false := by simpa using hp.2
      exact Std.HashMap.getElem?_eq_none (by rw [← Std.HashMap.contains_iff_mem]; simp [hc])
    dsimp only [store]; rw [hmNone]; cases fm[p.1]? <;> rfl
  let reconstruct := projectionAddress Address.admissionHash store
  let byAPair := keysByAddressNonTriv store roles fm recArr fbExtra
  let byA := byAPair.1
  let addr := keysAddressProjFast store fm recArr fbExtra
  have hByASpec := keysByAddressNonTriv_spec (fun _ => rfl) roles fm recArr fbExtra hnd hStMem hFbSt
  have ⟨haddrSound, haddrOf⟩ := keysAddressProjFast_sound_and_addressOf (fun _ => rfl) recArr fbExtra
    hStMem hFbSt roles reconstruct
  have hKf := keysOf_fields store roles (recArr ++ fbExtra)
  let keys : Keys .anon store roles := {
    byAddress := byA
    address := addr
    byAddress_sound := hByASpec.1
    address_sound := haddrSound
  }
  let cx : Ctx .anon := {
    store, blob := (blobMap[·]?), roles, index := {}, hint, reconstruct, keys
  }
  ⟨cx, by
    unfold streamContext contextOf contextWith
    exact {
      store := hStoreEq
      blob := hBlobEq
      roles := by dsimp only [cx, roles]; rw [hStoreEq]
      reconstruct := by dsimp only [cx, reconstruct]; rw [hStoreEq]
      memberKeyAt := fun a => by
        dsimp only [cx, keys, byA]
        rw [hByASpec.2.2 a, ← hKf.1, hFbEq]
        dsimp only [roles, knownSpec, knownSpecOf, fallback]
        rw [hStoreEq]
      addressOf := fun r => by
        unfold Ctx.addressOf
        dsimp only [cx, keys]
        refine (haddrOf r).trans ?_
        rw [← hKf.2, hFbEq]
        dsimp only [roles, knownSpec, knownSpecOf, fallback, reconstruct]
        rw [hStoreEq]
        rfl
    }⟩

/-! ### Slim Reader `State` (`SlimStateRel`) and Zero-Copy Slice-Walking Commit -/

private def rehashMap {α β : Type} [BEq α] [Hashable α] (m : Std.HashMap α β) (cap : Nat) :
    Std.HashMap α β :=
  m.toList.foldl (init := Std.HashMap.emptyWithCapacity cap) fun acc (k, v) => acc.insert k v

private theorem foldl_insert_agree {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (m : Std.HashMap α β) (xs : List (α × β)) (acc : Std.HashMap α β)
    (hxs : ∀ p ∈ xs, m[p.1]? = some p.2)
    (hacc : ∀ (a : α) (v : β), acc[a]? = some v → m[a]? = some v) :
    (∀ (a : α) (v : β), (xs.foldl (fun mp (k, w) => mp.insert k w) acc)[a]? = some v → m[a]? = some v) ∧
    (∀ (a : α) (v : β), (acc[a]? = some v ∨ (a, v) ∈ xs) →
      (xs.foldl (fun mp (k, w) => mp.insert k w) acc)[a]? = some v) := by
  induction xs generalizing acc with
  | nil => exact ⟨hacc, fun _ _ h => h.elim id (fun hm => nomatch hm)⟩
  | cons p rest ih =>
    have hp : m[p.1]? = some p.2 := hxs p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, m[q.1]? = some q.2 := fun q hq => hxs q (List.mem_cons_of_mem p hq)
    have hacc' : ∀ (a : α) (v : β), (acc.insert p.1 p.2)[a]? = some v → m[a]? = some v := by
      intro a v hv
      rw [Std.HashMap.getElem?_insert] at hv
      split at hv
      · next he => cases hv; rw [← beq_iff_eq.mp he]; exact hp
      · exact hacc a v hv
    obtain ⟨h1, h2⟩ := ih (acc.insert p.1 p.2) hrest hacc'
    refine ⟨h1, fun a v hav => h2 a v ?_⟩
    rcases hav with ha | hm
    · by_cases heq : (p.1 == a) = true
      · have hpeq : p.1 = a := beq_iff_eq.mp heq
        subst hpeq
        have hveq : p.2 = v := Option.some.inj (hp.symm.trans (hacc p.1 v ha))
        subst hveq
        exact Or.inl (by simp)
      · have hne : (p.1 == a) = false := Bool.eq_false_iff.mpr heq
        exact Or.inl (by rw [Std.HashMap.getElem?_insert, hne]; exact ha)
    · rcases List.mem_cons.mp hm with rfl | hIn
      · exact Or.inl (by simp)
      · exact Or.inr hIn

private theorem rehashMap_getElem? {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (m : Std.HashMap α β) (cap : Nat) (k : α) :
    (rehashMap m cap)[k]? = m[k]? := by
  have ⟨h1, h2⟩ := foldl_insert_agree m m.toList (Std.HashMap.emptyWithCapacity cap)
    (fun p hp => Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp)
    (fun _ _ hv => by simp at hv)
  cases hm : m[k]? with
  | none =>
    cases hr : (rehashMap m cap)[k]? with
    | none => rfl
    | some v => exact absurd (h1 k v hr) (by rw [hm]; simp)
  | some v =>
    exact h2 k v (Or.inr (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hm))

/-- Relation between a slim reader `State` (which skips inserting non-prelude
entries into `constTypes` and `defValues`, syncing them lazily from `out` only
if a mutual/nested inductive block requires `InModel.generate`) and the full `State`. -/
private structure SlimStateRel (preKeys : Std.HashSet (CName .anon))
    (slim full : State .anon) : Prop where
  constTypes : ∀ (k : CName .anon), preKeys.contains k = true → slim.constTypes[k]? = full.constTypes[k]?
  indBlocks : ∀ (k : CName .anon), slim.indBlocks[k]? = full.indBlocks[k]?
  heights : ∀ (k : CName .anon), slim.heights[k]? = full.heights[k]?
  projOwners : ∀ (k : CName .anon), slim.projOwners[k]? = full.projOwners[k]?
  projLevels : ∀ (k : CName .anon), slim.projLevels[k]? = full.projLevels[k]?

private theorem SlimStateRel.refl (preKeys : Std.HashSet (CName .anon)) (st : State .anon) :
    SlimStateRel preKeys st st :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem SlimStateRel.keepsPrelude {preKeys : Std.HashSet (CName .anon)}
    {pre slim full : State .anon}
    (hPK : ∀ k ∈ pre.keys, preKeys.contains k = true)
    (h : SlimStateRel preKeys slim full) :
    State.keepsPrelude pre slim = State.keepsPrelude pre full := by
  unfold State.keepsPrelude
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor <;> intro hall k hk <;> have hpk := hPK k hk <;> have hk' := hall k hk
  · rw [decide_eq_true_eq] at hk' ⊢
    unfold State.SameAt at hk' ⊢
    rwa [← h.constTypes k hpk, ← h.heights k, ← h.indBlocks k, ← h.projOwners k, ← h.projLevels k]
  · rw [decide_eq_true_eq] at hk' ⊢
    unfold State.SameAt at hk' ⊢
    rwa [h.constTypes k hpk, h.heights k, h.indBlocks k, h.projOwners k, h.projLevels k]

private theorem SlimStateRel.heights_getD {preKeys : Std.HashSet (CName .anon)}
    {slim full : State .anon} (h : SlimStateRel preKeys slim full) :
    (fun k => slim.heights.getD k 0) = (fun k => full.heights.getD k 0) := by
  funext k
  rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getD_eq_getD_getElem?, h.heights k]

private theorem SlimStateRel.projRewrite_congr {preKeys : Std.HashSet (CName .anon)}
    {slim full : State .anon} (h : SlimStateRel preKeys slim full)
    (cv : CVal .anon) (v : CExpr .anon) :
    Ix.Kernel.Reader.projRewrite slim cv v = Ix.Kernel.Reader.projRewrite full cv v := by
  unfold Ix.Kernel.Reader.projRewrite
  cases Ix.Kernel.Frontend.lamBody v <;> try rfl
  rename_i T i e
  cases e <;> try rfl
  rename_i idx
  cases idx with
  | zero => simp only [h.projOwners, h.projLevels]
  | succ _ => rfl

private theorem SlimStateRel.lowerDefinition_congr {preKeys : Std.HashSet (CName .anon)}
    {slim full : State .anon} (h : SlimStateRel preKeys slim full)
    (hint : Option Ix.Kernel.ReducibilityHint) (hs : CName .anon → Nat)
    (cv : CVal .anon) (v : CExpr .anon) (kind : Ix.DefKind) (safety : Ix.DefinitionSafety) :
    lowerDefinition hint slim hs cv v kind safety =
    lowerDefinition hint full hs cv v kind safety := by
  unfold lowerDefinition
  rw [h.projRewrite_congr]

private theorem SlimStateRel.readDefinition_congr {preKeys : Std.HashSet (CName .anon)}
    {slim full : State .anon} (h : SlimStateRel preKeys slim full)
    (cx : Ctx .anon) (hs : CName .anon → Nat) (ref : ConstRef Address)
    (lps : List LevelParam) (mr : MemberReader .anon) (d : Ixon.Definition) :
    readDefinition cx slim hs ref lps mr d = readDefinition cx full hs ref lps mr d := by
  unfold readDefinition
  simp only [h.lowerDefinition_congr]

private theorem SlimStateRel.evidenceValue?_congr {preKeys : Std.HashSet (CName .anon)}
    {slim full : State .anon} (h : SlimStateRel preKeys slim full)
    (cx : Ctx .anon) (a : Address) :
    evidenceValue? cx slim a = evidenceValue? cx full a := by
  unfold evidenceValue?
  simp only [h.heights_getD, h.readDefinition_congr]

private theorem SlimStateRel.evidenceOf_congr {preKeys : Std.HashSet (CName .anon)}
    {slim full : State .anon} (h : SlimStateRel preKeys slim full)
    (cx : Ctx .anon) (t : Ix.Kernel.RoleTable) :
    evidenceOf cx slim t = evidenceOf cx full t := by
  unfold evidenceOf
  simp only [h.evidenceValue?_congr]

/-- Tail reader-state relation used once no remaining record consults
`State.heights`: identical to `SlimStateRel`, except `heights` is tracked only
for prelude keys (`preKeys`), allowing `.readyDefnId` and hinted `.defn`
records in the tail to skip all non-prelude `slim.heights.insert` calls while
still preserving `State.keepsPrelude` and `evidenceOf` (since `evidenceValue?`
only reads `.thm` definitions, which ignore `heights`). -/
private structure SlimStateRelTail (preKeys : Std.HashSet (CName .anon))
    (slim full : State .anon) : Prop where
  constTypes : ∀ (k : CName .anon), preKeys.contains k = true → slim.constTypes[k]? = full.constTypes[k]?
  indBlocks : ∀ (k : CName .anon), slim.indBlocks[k]? = full.indBlocks[k]?
  heights : ∀ (k : CName .anon), preKeys.contains k = true → slim.heights[k]? = full.heights[k]?
  projOwners : ∀ (k : CName .anon), slim.projOwners[k]? = full.projOwners[k]?
  projLevels : ∀ (k : CName .anon), slim.projLevels[k]? = full.projLevels[k]?

private theorem SlimStateRel.toTail {preKeys : Std.HashSet (CName .anon)}
    {slim full : State .anon} (h : SlimStateRel preKeys slim full) :
    SlimStateRelTail preKeys slim full :=
  ⟨h.constTypes, h.indBlocks, fun k _ => h.heights k, h.projOwners, h.projLevels⟩

private theorem SlimStateRelTail.keepsPrelude {preKeys : Std.HashSet (CName .anon)}
    {pre slim full : State .anon}
    (hPK : ∀ k ∈ pre.keys, preKeys.contains k = true)
    (h : SlimStateRelTail preKeys slim full) :
    State.keepsPrelude pre slim = State.keepsPrelude pre full := by
  unfold State.keepsPrelude
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor <;> intro hall k hk <;> have hpk := hPK k hk <;> have hk' := hall k hk
  · rw [decide_eq_true_eq] at hk' ⊢
    unfold State.SameAt at hk' ⊢
    rwa [← h.constTypes k hpk, ← h.heights k hpk, ← h.indBlocks k, ← h.projOwners k, ← h.projLevels k]
  · rw [decide_eq_true_eq] at hk' ⊢
    unfold State.SameAt at hk' ⊢
    rwa [h.constTypes k hpk, h.heights k hpk, h.indBlocks k, h.projOwners k, h.projLevels k]

private theorem SlimStateRelTail.projRewrite_congr {preKeys : Std.HashSet (CName .anon)}
    {slim full : State .anon} (h : SlimStateRelTail preKeys slim full)
    (cv : CVal .anon) (v : CExpr .anon) :
    Ix.Kernel.Reader.projRewrite slim cv v = Ix.Kernel.Reader.projRewrite full cv v := by
  unfold Ix.Kernel.Reader.projRewrite
  cases Ix.Kernel.Frontend.lamBody v <;> try rfl
  rename_i T i e
  cases e <;> try rfl
  rename_i idx
  cases idx with
  | zero => simp only [h.projOwners, h.projLevels]
  | succ _ => rfl

private theorem SlimStateRelTail.lowerDefinition_noHeight_congr {preKeys : Std.HashSet (CName .anon)}
    {slim full : State .anon} (h : SlimStateRelTail preKeys slim full)
    (hint : Option Ix.Kernel.ReducibilityHint) (hs₁ hs₂ : CName .anon → Nat)
    (cv : CVal .anon) (v : CExpr .anon) (kind : Ix.DefKind) (safety : Ix.DefinitionSafety)
    (hNoH : kind ≠ .defn ∨ hint.isSome = true) :
    lowerDefinition hint slim hs₁ cv v kind safety =
    lowerDefinition hint full hs₂ cv v kind safety := by
  unfold lowerDefinition
  rw [h.projRewrite_congr]
  cases kind with
  | thm | opaq => rfl
  | defn =>
    rcases hNoH with hne | hsome
    · exact absurd rfl hne
    · cases hint with
      | none => simp at hsome
      | some _ => rfl

private theorem SlimStateRelTail.evidenceValue?_congr {preKeys : Std.HashSet (CName .anon)}
    {slim full : State .anon} (h : SlimStateRelTail preKeys slim full)
    (cx : Ctx .anon) (a : Address) :
    evidenceValue? cx slim a = evidenceValue? cx full a := by
  have hReadThm : ∀ (ref : ConstRef Address) (lps : List LevelParam) (mr : MemberReader .anon)
      (d : Ixon.Definition), (d.kind == .thm) = true →
      readDefinition cx slim (slim.heights.getD · 0) ref lps mr d =
      readDefinition cx full (full.heights.getD · 0) ref lps mr d := by
    intro ref lps mr d hk
    have hThm : d.kind = .thm := by
      cases hdk : d.kind
      · rw [hdk] at hk; exact absurd hk (by decide)
      · rw [hdk] at hk; exact absurd hk (by decide)
      · rfl
    unfold readDefinition
    cases cx.memberKey ref with
    | error _ => rfl
    | ok name =>
      dsimp only [bind, Except.bind]
      cases mr.read d.typ with
      | error _ => rfl
      | ok typ =>
        dsimp only [bind, Except.bind]
        cases mr.read d.value with
        | error _ => rfl
        | ok val =>
          dsimp only [bind, Except.bind]
          exact h.lowerDefinition_noHeight_congr _ _ _ _ _ _ _ (Or.inl (by simp [hThm]))
  unfold evidenceValue?
  dsimp only [bind, Option.bind]
  cases resolve cx.store a with
  | none => rfl
  | some ref =>
    dsimp only
    cases ref with
    | ctor _ _ _ => rfl
    | member owner i =>
      dsimp only
      cases cx.store owner with
      | none => rfl
      | some c =>
        dsimp only
        cases c.info with
        | defn d =>
          dsimp only
          by_cases hk : (d.kind == .thm) = true
          · rw [hReadThm _ _ _ d hk]
          · have hkF : (d.kind == .thm) = false := Bool.eq_false_iff.mpr hk
            simp only [hkF, Bool.false_eq_true, ↓reduceIte]
        | muts ms =>
          dsimp only
          cases ms[i]? with
          | none => rfl
          | some mc =>
            cases mc with
            | defn d =>
              dsimp only
              by_cases hk : (d.kind == .thm) = true
              · rw [hReadThm _ _ _ d hk]
              · have hkF : (d.kind == .thm) = false := Bool.eq_false_iff.mpr hk
                simp only [hkF, Bool.false_eq_true, ↓reduceIte]
            | _ => rfl
        | _ => rfl

private theorem SlimStateRelTail.evidenceOf_congr {preKeys : Std.HashSet (CName .anon)}
    {slim full : State .anon} (h : SlimStateRelTail preKeys slim full)
    (cx : Ctx .anon) (t : Ix.Kernel.RoleTable) :
    evidenceOf cx slim t = evidenceOf cx full t := by
  unfold evidenceOf
  simp only [h.evidenceValue?_congr]

@[inline] private def isIndBlock (c : Ixon.Constant) : Bool :=
  match c.info with
  | .muts ms => ms.any (fun | .indc _ => true | _ => false)
  | _ => false

private theorem SlimStateRel.readRecord_nonInd {preKeys : Std.HashSet (CName .anon)}
    {slim full : State .anon} (h : SlimStateRel preKeys slim full)
    (cx : Ctx .anon) (a : Address) (c : Ixon.Constant) (hNotInd : isIndBlock c = false) :
    readRecord cx slim a c = readRecord cx full a c := by
  unfold readRecord
  cases hc : c.info with
  | dPrj _ | iPrj _ | rPrj _ | cPrj _ | recr _ | axio _ | quot _ => rfl
  | defn d =>
    simp only [h.heights_getD, h.readDefinition_congr]
  | muts ms =>
    simp only [isIndBlock, hc] at hNotInd
    have hH : ∀ n, slim.heights.getD n 0 = full.heights.getD n 0 := fun n => congrFun h.heights_getD n
    dsimp only
    split
    · rename_i hT
      exfalso
      rw [Array.any_iff_exists] at hT
      rcases hT with ⟨i, hi, h0, hlt, hm⟩
      have hT' : (ms.any (fun | .indc _ => true | _ => false)) = true := by
        rw [Array.any_iff_exists]
        refine ⟨i, hi, h0, hlt, ?_⟩
        cases hms : ms[i] <;> simp_all
      rw [hNotInd] at hT'; cases hT'
    · simp only [hH, h.readDefinition_congr]

private def preKeysOf (pre : State .anon) : Std.HashSet (CName .anon) :=
  pre.keys.foldl (init := Std.HashSet.emptyWithCapacity pre.keys.length) fun s k => s.insert k

private theorem foldl_hashSet_insert_mem {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (xs : List α) (s : Std.HashSet α) (k : α) :
    (xs.foldl (fun acc x => acc.insert x) s).contains k =
      (s.contains k || xs.any (· == k)) := by
  induction xs generalizing s with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Std.HashSet.contains_insert]
    by_cases h1 : (x == k) = true <;> by_cases h2 : s.contains k = true <;> simp [h1, h2]

private theorem preKeysOf_mem (pre : State .anon) {k : CName .anon} (hk : k ∈ pre.keys) :
    (preKeysOf pre).contains k = true := by
  unfold preKeysOf
  rw [foldl_hashSet_insert_mem]
  have hAny : pre.keys.any (· == k) = true := List.any_eq_true.mpr ⟨k, hk, beq_self_eq_true k⟩
  simp [hAny]

private def preHasIdOf (pre : State .anon) : Bool :=
  pre.keys.any fun | .id _ => true | _ => false

private theorem preKeysOf_id_false (pre : State .anon) (hNo : preHasIdOf pre = false)
    (a : Address) : (preKeysOf pre).contains (.id a) = false := by
  unfold preKeysOf
  rw [foldl_hashSet_insert_mem]
  simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_or]
  rw [Bool.eq_false_iff]
  intro hAny
  rcases List.any_eq_true.mp hAny with ⟨k, hk, hEq⟩
  have hkeq : k = .id a := beq_iff_eq.mp hEq
  subst hkeq
  have hT : preHasIdOf pre = true := List.any_eq_true.mpr ⟨.id a, hk, rfl⟩
  rw [hNo] at hT; cases hT

@[inline] private def inPreKeys (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (k : CName .anon) : Bool :=
  match k with
  | .id _ => if preHasId then preKeys.contains k else false
  | _ => preKeys.contains k

private theorem inPreKeys_eq (pre : State .anon) (k : CName .anon) :
    inPreKeys (preKeysOf pre) (preHasIdOf pre) k = (preKeysOf pre).contains k := by
  cases k with
  | id a =>
    unfold inPreKeys
    cases h : preHasIdOf pre with
    | true => rfl
    | false => exact (preKeysOf_id_false pre h a).symm
  | role _ => rfl
  | aux _ _ => rfl

@[inline] private def slimNoteConst (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (st : State .anon) (n : CName .anon) (lps : List LevelParam) (ty : CExpr .anon) : State .anon :=
  if inPreKeys preKeys preHasId n then
    { st with constTypes := st.constTypes.insert n (lps, ty) }
  else st

@[inline] private def slimNote (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (st : State .anon) (d : CDecl .anon) : State .anon :=
  match d with
  | .thmDecl cv _ => slimNoteConst preKeys preHasId st cv.name cv.levelParams cv.type
  | .defnDecl cv _ h =>
    let hv := hintHeightFast h
    if inPreKeys preKeys preHasId cv.name then
      { st with
        heights := st.heights.insert cv.name hv
        constTypes := st.constTypes.insert cv.name (cv.levelParams, cv.type) }
    else
      { st with heights := st.heights.insert cv.name hv }
  | .axiomDecl cv => slimNoteConst preKeys preHasId st cv.name cv.levelParams cv.type
  | .opaqueDecl cv _ => slimNoteConst preKeys preHasId st cv.name cv.levelParams cv.type
  | .quotDecl _ cv => slimNoteConst preKeys preHasId st cv.name cv.levelParams cv.type
  | .basisDecl k =>
    k.decls.foldl (fun st ci =>
      let cv := ci.toConstantVal
      slimNoteConst preKeys preHasId st cv.name cv.levelParams cv.type) st
  | .indDecl block _ =>
    block.foldl (fun st ci =>
      let cv := ci.toConstantVal
      slimNoteConst preKeys preHasId st cv.name cv.levelParams cv.type) st

private theorem slimNote_defn_eq (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (st : State .anon) (cv : CVal .anon) (v : CExpr .anon) (h : Ix.Kernel.ReducibilityHint) :
    slimNote preKeys preHasId st (.defnDecl cv v h) =
      slimNoteConst preKeys preHasId
        { st with heights := st.heights.insert cv.name (Ix.Kernel.Frontend.InModel.hintHeight h) }
        cv.name cv.levelParams cv.type := by
  dsimp only [slimNote, slimNoteConst]
  rw [hintHeightFast_eq]

private theorem slimNote_of_isNoopIdDecl (preKeys : Std.HashSet (CName .anon)) (st : State .anon)
    {d : CDecl .anon} (h : IsNoopIdDecl d) :
    slimNote preKeys false st d = st := by
  cases d with
  | thmDecl cv _ | opaqueDecl cv _ | axiomDecl cv | quotDecl _ cv =>
    rcases h with ⟨addr, hn⟩
    simp [slimNote, slimNoteConst, inPreKeys, hn]
  | defnDecl _ _ _ | basisDecl _ | indDecl _ _ => exact False.elim h

private theorem slimNote_of_isDefnIdDecl (preKeys : Std.HashSet (CName .anon)) (st : State .anon)
    {d : CDecl .anon} {name : CName .anon} {height : Nat} (h : IsDefnIdDecl d name height) :
    slimNote preKeys false st d = { st with heights := st.heights.insert name height } := by
  rcases h with ⟨addr, cv, v, hint, rfl, hName, hId, hH⟩
  simp [slimNote, inPreKeys, hName, hId, hintHeightFast_eq, hH]

@[inline] private def slimNoteTail (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (st : State .anon) (d : CDecl .anon) : State .anon :=
  match d with
  | .defnDecl cv _ h =>
    if inPreKeys preKeys preHasId cv.name then
      { st with
        heights := st.heights.insert cv.name (hintHeightFast h)
        constTypes := st.constTypes.insert cv.name (cv.levelParams, cv.type) }
    else st
  | _ => slimNote preKeys preHasId st d

@[inline] private def slimNoteGeneratedTail (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (st : State .anon) (d : CDecl .anon) : State .anon :=
  match d with
  | .thmDecl cv val =>
    let st :=
      if cv.name.isProjIota then
        match Ix.Kernel.Frontend.projIotaLevel cv.type with
        | some l => { st with projLevels := st.projLevels.insert cv.name l }
        | none => st
      else st
    slimNoteTail preKeys preHasId st (.thmDecl cv val)
  | _ => slimNoteTail preKeys preHasId st d

private def slimCommitDeclsTail (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (decls : Array (CDecl .anon)) (generated i : Nat) (st : State .anon) : State .anon :=
  if h : i < decls.size then
    let d := decls[i]
    let st := if i < generated then slimNoteGeneratedTail preKeys preHasId st d
              else slimNoteTail preKeys preHasId st d
    slimCommitDeclsTail preKeys preHasId decls generated (i + 1) st
  else st
termination_by decls.size - i

@[inline] private def slimCommitTail (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (st : State .anon) (r : Read .anon) : State .anon :=
  if r.owners.isEmpty && r.blocks.isEmpty && r.generated == 0 then
    if h : r.decls.size = 1 then
      slimNoteTail preKeys preHasId st r.decls[0]
    else
      r.decls.foldl (slimNoteTail preKeys preHasId) st
  else
    let st := r.owners.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) st
    let st := r.blocks.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b }) st
    slimCommitDeclsTail preKeys preHasId r.decls r.generated 0 st

private theorem slimNoteTail_of_isNoopIdDecl (preKeys : Std.HashSet (CName .anon)) (st : State .anon)
    {d : CDecl .anon} (h : IsNoopIdDecl d) :
    slimNoteTail preKeys false st d = st := by
  cases d with
  | thmDecl cv _ | opaqueDecl cv _ | axiomDecl cv | quotDecl _ cv =>
    exact slimNote_of_isNoopIdDecl preKeys st h
  | defnDecl _ _ _ | basisDecl _ | indDecl _ _ => exact False.elim h

private theorem slimNoteTail_of_isDefnIdDecl (preKeys : Std.HashSet (CName .anon)) (st : State .anon)
    {d : CDecl .anon} {name : CName .anon} {height : Nat} (h : IsDefnIdDecl d name height) :
    slimNoteTail preKeys false st d = st := by
  rcases h with ⟨addr, cv, v, hint, rfl, hName, hId, _⟩
  simp [slimNoteTail, inPreKeys, hName, hId]

private theorem SlimStateRelTail.noteConst {pre : State .anon} {slim full : State .anon}
    (h : SlimStateRelTail (preKeysOf pre) slim full)
    (n : CName .anon) (lps : List LevelParam) (ty : CExpr .anon) :
    SlimStateRelTail (preKeysOf pre)
      (slimNoteConst (preKeysOf pre) (preHasIdOf pre) slim n lps ty)
      { full with constTypes := full.constTypes.insert n (lps, ty) } := by
  unfold slimNoteConst
  rw [inPreKeys_eq]
  by_cases hn : (preKeysOf pre).contains n = true
  · simp only [hn, ↓reduceIte]
    exact {
      constTypes := fun k hk => by
        simp only [Std.HashMap.getElem?_insert]
        split
        · rfl
        · exact h.constTypes k hk
      indBlocks := h.indBlocks
      heights := h.heights
      projOwners := h.projOwners
      projLevels := h.projLevels }
  · have hnF : (preKeysOf pre).contains n = false := Bool.eq_false_iff.mpr hn
    simp only [hnF, Bool.false_eq_true, ↓reduceIte]
    exact {
      constTypes := fun k hk => by
        rw [Std.HashMap.getElem?_insert]
        split
        · next hEq =>
          have heq : n = k := beq_iff_eq.mp hEq
          subst heq; rw [hk] at hnF; cases hnF
        · exact h.constTypes k hk
      indBlocks := h.indBlocks
      heights := h.heights
      projOwners := h.projOwners
      projLevels := h.projLevels }

private theorem SlimStateRelTail.noteInfoList {pre : State .anon} (l : List (CInfo .anon))
    (slim full : State .anon) (h : SlimStateRelTail (preKeysOf pre) slim full) :
    SlimStateRelTail (preKeysOf pre)
      (l.foldl (fun st ci => slimNoteConst (preKeysOf pre) (preHasIdOf pre) st
        ci.toConstantVal.name ci.toConstantVal.levelParams ci.toConstantVal.type) slim)
      ((l.map fun ci => (ci.toConstantVal.name, ci.toConstantVal.levelParams, ci.toConstantVal.type, (none : Option Nat))).foldl
        (fun st (n, lps, ty, h) =>
          { st with
            constTypes := st.constTypes.insert n (lps, ty)
            heights := match h with | some h => st.heights.insert n h | none => st.heights }) full) := by
  induction l generalizing slim full with
  | nil => exact h
  | cons ci rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih _ _ (h.noteConst ci.toConstantVal.name ci.toConstantVal.levelParams ci.toConstantVal.type)

private theorem SlimStateRelTail.noteTail {pre : State .anon} {slim full : State .anon}
    (h : SlimStateRelTail (preKeysOf pre) slim full) (d : CDecl .anon) :
    SlimStateRelTail (preKeysOf pre)
      (slimNoteTail (preKeysOf pre) (preHasIdOf pre) slim d)
      (full.note d) := by
  unfold State.note
  cases d with
  | axiomDecl cv | thmDecl cv _ | opaqueDecl cv _ | quotDecl _ cv =>
    unfold slimNoteTail slimNote
    simpa [List.foldl] using h.noteConst cv.name cv.levelParams cv.type
  | defnDecl cv v hint =>
    dsimp only [slimNoteTail, List.foldl]
    rw [inPreKeys_eq, hintHeightFast_eq]
    by_cases hn : (preKeysOf pre).contains cv.name = true
    · simp only [hn, ↓reduceIte]
      exact {
        constTypes := fun k hk => by
          simp only [Std.HashMap.getElem?_insert]
          split
          · rfl
          · exact h.constTypes k hk
        indBlocks := h.indBlocks
        heights := fun k hk => by
          simp only [Std.HashMap.getElem?_insert]
          split
          · rfl
          · exact h.heights k hk
        projOwners := h.projOwners
        projLevels := h.projLevels }
    · have hnF : (preKeysOf pre).contains cv.name = false := Bool.eq_false_iff.mpr hn
      simp only [hnF, Bool.false_eq_true, ↓reduceIte]
      exact {
        constTypes := fun k hk => by
          rw [Std.HashMap.getElem?_insert]; split
          · next hEq => have heq : cv.name = k := beq_iff_eq.mp hEq; subst heq; rw [hk] at hnF; cases hnF
          · exact h.constTypes k hk
        indBlocks := h.indBlocks
        heights := fun k hk => by
          rw [Std.HashMap.getElem?_insert]; split
          · next hEq => have heq : cv.name = k := beq_iff_eq.mp hEq; subst heq; rw [hk] at hnF; cases hnF
          · exact h.heights k hk
        projOwners := h.projOwners
        projLevels := h.projLevels }
  | basisDecl k =>
    unfold slimNoteTail slimNote
    exact SlimStateRelTail.noteInfoList k.decls slim full h
  | indDecl block _ =>
    unfold slimNoteTail slimNote
    exact SlimStateRelTail.noteInfoList block slim full h

private theorem SlimStateRelTail.noteGeneratedTail {pre : State .anon} {slim full : State .anon}
    (h : SlimStateRelTail (preKeysOf pre) slim full) (d : CDecl .anon) :
    SlimStateRelTail (preKeysOf pre)
      (slimNoteGeneratedTail (preKeysOf pre) (preHasIdOf pre) slim d)
      (full.noteGenerated d) := by
  have hLift : ∀ {s₁ s₂ : State .anon} {g : Nat},
      SlimStateRelTail (preKeysOf pre) s₁ s₂ →
      SlimStateRelTail (preKeysOf pre) s₁ { s₂ with generated := g } :=
    fun hr => ⟨hr.constTypes, hr.indBlocks, hr.heights, hr.projOwners, hr.projLevels⟩
  unfold slimNoteGeneratedTail State.noteGenerated
  cases d with
  | thmDecl cv val =>
    dsimp only
    by_cases hpi : cv.name.isProjIota = true
    · simp only [hpi, ↓reduceIte]
      cases hlv : Ix.Kernel.Frontend.projIotaLevel cv.type with
      | none => exact hLift (h.noteTail (.thmDecl cv val))
      | some l =>
        have h1 : SlimStateRelTail (preKeysOf pre)
            { slim with projLevels := slim.projLevels.insert cv.name l }
            { full with projLevels := full.projLevels.insert cv.name l } :=
          ⟨h.constTypes, h.indBlocks, h.heights, h.projOwners,
           fun k => by simp only [Std.HashMap.getElem?_insert, h.projLevels k]⟩
        exact hLift (h1.noteTail (.thmDecl cv val))
    · have hpiF : cv.name.isProjIota = false := Bool.eq_false_iff.mpr hpi
      simp only [hpiF, Bool.false_eq_true, ↓reduceIte]
      exact hLift (h.noteTail (.thmDecl cv val))
  | axiomDecl _ | defnDecl _ _ _ | opaqueDecl _ _ | quotDecl _ _ | basisDecl _ | indDecl _ _ =>
    exact hLift (h.noteTail _)

private theorem SlimStateRelTail.commitDeclsTail {pre : State .anon}
    (decls : Array (CDecl .anon)) (generated i : Nat) (hi : i ≤ decls.size)
    (slim full : State .anon) (h : SlimStateRelTail (preKeysOf pre) slim full) :
    SlimStateRelTail (preKeysOf pre)
      (slimCommitDeclsTail (preKeysOf pre) (preHasIdOf pre) decls generated i slim)
      ((decls.zipIdx.toList.drop i).foldl (fun st (d, idx) =>
        if idx < generated then st.noteGenerated d else st.note d) full) := by
  unfold slimCommitDeclsTail
  by_cases hlt : i < decls.size
  · simp only [hlt, ↓reduceDIte]
    have hdrop : decls.zipIdx.toList.drop i = (decls[i], i) :: decls.zipIdx.toList.drop (i + 1) := by
      have hlen : i < decls.zipIdx.toList.length := by simp [hlt]
      rw [List.drop_eq_getElem_cons hlen]; simp
    rw [hdrop, List.foldl_cons]
    have hStep : SlimStateRelTail (preKeysOf pre)
        (if i < generated then slimNoteGeneratedTail (preKeysOf pre) (preHasIdOf pre) slim decls[i]
         else slimNoteTail (preKeysOf pre) (preHasIdOf pre) slim decls[i])
        (if i < generated then full.noteGenerated decls[i] else full.note decls[i]) := by
      split
      · exact h.noteGeneratedTail decls[i]
      · exact h.noteTail decls[i]
    exact SlimStateRelTail.commitDeclsTail decls generated (i + 1) hlt _ _ hStep
  · simp only [hlt, ↓reduceDIte]
    have hdrop : decls.zipIdx.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop, List.foldl_nil]
    exact h
termination_by decls.size - i

private theorem slimCommitDeclsTail_zero (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (decls : Array (CDecl .anon)) (i : Nat) (hi : i ≤ decls.size) (s : State .anon) :
    slimCommitDeclsTail preKeys preHasId decls 0 i s =
      (decls.toList.drop i).foldl (slimNoteTail preKeys preHasId) s := by
  unfold slimCommitDeclsTail
  by_cases hlt : i < decls.size
  · simp only [hlt, ↓reduceDIte, Nat.not_lt_zero, ↓reduceIte]
    have hdrop : decls.toList.drop i = decls[i] :: decls.toList.drop (i + 1) := by
      have hlen : i < decls.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hlen]; rfl
    rw [hdrop, List.foldl_cons]
    exact slimCommitDeclsTail_zero preKeys preHasId decls (i + 1) hlt _
  · simp only [hlt, ↓reduceDIte]
    have hdrop : decls.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop, List.foldl_nil]
termination_by decls.size - i

@[inline] private def slimNoteGenerated (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (st : State .anon) (d : CDecl .anon) : State .anon :=
  let st := match d with
    | .thmDecl cv _ =>
      if cv.name.isProjIota then
        match Ix.Kernel.Frontend.projIotaLevel cv.type with
        | some l => { st with projLevels := st.projLevels.insert cv.name l }
        | none => st
      else st
    | _ => st
  slimNote preKeys preHasId st d

private def slimCommitDecls (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (decls : Array (CDecl .anon)) (generated i : Nat) (st : State .anon) : State .anon :=
  if hlt : i < decls.size then
    let d := decls[i]
    let st := if i < generated then slimNoteGenerated preKeys preHasId st d
              else slimNote preKeys preHasId st d
    slimCommitDecls preKeys preHasId decls generated (i + 1) st
  else st
termination_by decls.size - i

@[inline] private def slimCommit (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (st : State .anon) (r : Read .anon) : State .anon :=
  if r.owners.isEmpty && r.blocks.isEmpty && r.generated == 0 then
    if h : r.decls.size = 1 then slimNote preKeys preHasId st r.decls[0]
    else r.decls.foldl (slimNote preKeys preHasId) st
  else
    let st := r.owners.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) st
    let st := r.blocks.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b }) st
    slimCommitDecls preKeys preHasId r.decls r.generated 0 st

private theorem SlimStateRel.noteConst {pre : State .anon} {slim full : State .anon}
    (h : SlimStateRel (preKeysOf pre) slim full)
    (n : CName .anon) (lps : List LevelParam) (ty : CExpr .anon) :
    SlimStateRel (preKeysOf pre)
      (slimNoteConst (preKeysOf pre) (preHasIdOf pre) slim n lps ty)
      { full with constTypes := full.constTypes.insert n (lps, ty) } := by
  unfold slimNoteConst
  rw [inPreKeys_eq]
  split
  · next hIn =>
    exact {
      constTypes := fun k hk => by
        simp only [Std.HashMap.getElem?_insert, h.constTypes k hk]
      indBlocks := h.indBlocks
      heights := h.heights
      projOwners := h.projOwners
      projLevels := h.projLevels
    }
  · next hNotIn =>
    exact {
      constTypes := fun k hk => by
        have hne : n ≠ k := fun heq => hNotIn (heq ▸ hk)
        rw [Std.HashMap.getElem?_insert, beq_false_of_ne hne]
        exact h.constTypes k hk
      indBlocks := h.indBlocks
      heights := h.heights
      projOwners := h.projOwners
      projLevels := h.projLevels
    }

private theorem SlimStateRel.noteInfoList {pre : State .anon} :
    ∀ (l : List (CInfo .anon)) (slim full : State .anon),
      SlimStateRel (preKeysOf pre) slim full →
      SlimStateRel (preKeysOf pre)
        (l.foldl (fun st ci =>
          let cv := ci.toConstantVal
          slimNoteConst (preKeysOf pre) (preHasIdOf pre) st cv.name cv.levelParams cv.type) slim)
        ((l.map fun ci => (ci.toConstantVal.name, ci.toConstantVal.levelParams, ci.toConstantVal.type, (none : Option Nat))).foldl
          (fun st (n, lps, ty, h) =>
            { st with
              constTypes := st.constTypes.insert n (lps, ty)
              heights := match h with | some h => st.heights.insert n h | none => st.heights }) full)
  | [], _, _, h => h
  | ci :: rest, slim, full, h => by
    simp only [List.map_cons, List.foldl_cons]
    exact SlimStateRel.noteInfoList rest _ _ (h.noteConst ci.toConstantVal.name ci.toConstantVal.levelParams ci.toConstantVal.type)

private theorem SlimStateRel.note {pre : State .anon} {slim full : State .anon}
    (h : SlimStateRel (preKeysOf pre) slim full) (d : CDecl .anon) :
    SlimStateRel (preKeysOf pre)
      (slimNote (preKeysOf pre) (preHasIdOf pre) slim d)
      (full.note d) := by
  unfold State.note
  cases d with
  | axiomDecl cv | thmDecl cv _ | opaqueDecl cv _ | quotDecl _ cv =>
    unfold slimNote
    simpa [List.foldl] using h.noteConst cv.name cv.levelParams cv.type
  | defnDecl cv v hint =>
    rw [slimNote_defn_eq]
    dsimp only [List.foldl]
    have hH : SlimStateRel (preKeysOf pre)
        { slim with heights := slim.heights.insert cv.name (Ix.Kernel.Frontend.InModel.hintHeight hint) }
        { full with
          defValues := full.defValues.insert cv.name (cv.levelParams, v)
          heights := full.heights.insert cv.name (Ix.Kernel.Frontend.InModel.hintHeight hint) } :=
      { constTypes := h.constTypes
        indBlocks := h.indBlocks
        heights := fun k => by simp only [Std.HashMap.getElem?_insert, h.heights k]
        projOwners := h.projOwners
        projLevels := h.projLevels }
    exact hH.noteConst cv.name cv.levelParams cv.type
  | basisDecl k =>
    unfold slimNote
    exact SlimStateRel.noteInfoList k.decls slim full h
  | indDecl block _ =>
    unfold slimNote
    exact SlimStateRel.noteInfoList block slim full h

private theorem SlimStateRel.noteGenerated {pre : State .anon} {slim full : State .anon}
    (h : SlimStateRel (preKeysOf pre) slim full) (d : CDecl .anon) :
    SlimStateRel (preKeysOf pre)
      (slimNoteGenerated (preKeysOf pre) (preHasIdOf pre) slim d)
      (full.noteGenerated d) := by
  unfold slimNoteGenerated State.noteGenerated
  cases d with
  | thmDecl cv val =>
    dsimp only
    by_cases hpi : cv.name.isProjIota = true
    · simp only [hpi, ↓reduceIte]
      cases hlv : Ix.Kernel.Frontend.projIotaLevel cv.type with
      | none =>
        have h2 := h.note (.thmDecl cv val)
        exact ⟨h2.constTypes, h2.indBlocks, h2.heights, h2.projOwners, h2.projLevels⟩
      | some l =>
        have h1 : SlimStateRel (preKeysOf pre)
            { slim with projLevels := slim.projLevels.insert cv.name l }
            { full with projLevels := full.projLevels.insert cv.name l } :=
          { constTypes := h.constTypes
            indBlocks := h.indBlocks
            heights := h.heights
            projOwners := h.projOwners
            projLevels := fun k => by simp only [Std.HashMap.getElem?_insert, h.projLevels k] }
        have h2 := h1.note (.thmDecl cv val)
        exact ⟨h2.constTypes, h2.indBlocks, h2.heights, h2.projOwners, h2.projLevels⟩
    · have hpiF : cv.name.isProjIota = false := Bool.eq_false_iff.mpr hpi
      simp only [hpiF, Bool.false_eq_true, ↓reduceIte]
      have h2 := h.note (.thmDecl cv val)
      exact ⟨h2.constTypes, h2.indBlocks, h2.heights, h2.projOwners, h2.projLevels⟩
  | axiomDecl cv =>
    have h2 := h.note (.axiomDecl cv)
    exact ⟨h2.constTypes, h2.indBlocks, h2.heights, h2.projOwners, h2.projLevels⟩
  | defnDecl cv v hint =>
    have h2 := h.note (.defnDecl cv v hint)
    exact ⟨h2.constTypes, h2.indBlocks, h2.heights, h2.projOwners, h2.projLevels⟩
  | opaqueDecl cv v =>
    have h2 := h.note (.opaqueDecl cv v)
    exact ⟨h2.constTypes, h2.indBlocks, h2.heights, h2.projOwners, h2.projLevels⟩
  | quotDecl k cv =>
    have h2 := h.note (.quotDecl k cv)
    exact ⟨h2.constTypes, h2.indBlocks, h2.heights, h2.projOwners, h2.projLevels⟩
  | basisDecl k =>
    have h2 := h.note (.basisDecl k)
    exact ⟨h2.constTypes, h2.indBlocks, h2.heights, h2.projOwners, h2.projLevels⟩
  | indDecl b n =>
    have h2 := h.note (.indDecl b n)
    exact ⟨h2.constTypes, h2.indBlocks, h2.heights, h2.projOwners, h2.projLevels⟩

private theorem SlimStateRel.commitDecls {pre : State .anon}
    (decls : Array (CDecl .anon)) (generated i : Nat) (hi : i ≤ decls.size)
    (slim full : State .anon) (h : SlimStateRel (preKeysOf pre) slim full) :
    SlimStateRel (preKeysOf pre)
      (slimCommitDecls (preKeysOf pre) (preHasIdOf pre) decls generated i slim)
      ((decls.zipIdx.toList.drop i).foldl (fun st (d, idx) =>
        if idx < generated then st.noteGenerated d else st.note d) full) := by
  unfold slimCommitDecls
  by_cases hlt : i < decls.size
  · simp only [hlt, ↓reduceDIte]
    have hdrop : decls.zipIdx.toList.drop i = (decls[i], i) :: decls.zipIdx.toList.drop (i + 1) := by
      have hlen : i < decls.zipIdx.toList.length := by simp [hlt]
      rw [List.drop_eq_getElem_cons hlen]; simp
    rw [hdrop, List.foldl_cons]
    have hStep : SlimStateRel (preKeysOf pre)
        (if i < generated then slimNoteGenerated (preKeysOf pre) (preHasIdOf pre) slim decls[i]
         else slimNote (preKeysOf pre) (preHasIdOf pre) slim decls[i])
        (if i < generated then full.noteGenerated decls[i] else full.note decls[i]) := by
      split
      · exact h.noteGenerated decls[i]
      · exact h.note decls[i]
    exact SlimStateRel.commitDecls decls generated (i + 1) hlt _ _ hStep
  · simp only [hlt, ↓reduceDIte]
    have hdrop : decls.zipIdx.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop, List.foldl_nil]
    exact h
termination_by decls.size - i

private theorem list_forIn_id_yield_foldl {α β : Type} (xs : List α) (f : β → α → β) :
    ∀ init, (forIn (m := Id) xs init fun a b => ForInStep.yield (f b a)) = xs.foldl f init := by
  induction xs with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro init
    simp only [List.forIn_cons, List.foldl_cons]
    exact ih (f init x)

private theorem slimCommitDecls_zero (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (decls : Array (CDecl .anon)) (i : Nat) (hi : i ≤ decls.size) (s : State .anon) :
    slimCommitDecls preKeys preHasId decls 0 i s =
      (decls.toList.drop i).foldl (slimNote preKeys preHasId) s := by
  unfold slimCommitDecls
  by_cases hlt : i < decls.size
  · simp only [hlt, ↓reduceDIte, Nat.not_lt_zero, ↓reduceIte]
    have hdrop : decls.toList.drop i = decls[i] :: decls.toList.drop (i + 1) := by
      have hlen : i < decls.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hlen]; rfl
    rw [hdrop, List.foldl_cons]
    exact slimCommitDecls_zero preKeys preHasId decls (i + 1) hlt _
  · simp only [hlt, ↓reduceDIte]
    have hdrop : decls.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop, List.foldl_nil]
termination_by decls.size - i

private theorem SlimStateRel.commit {pre : State .anon} {slim full : State .anon}
    (h : SlimStateRel (preKeysOf pre) slim full) (r : Read .anon) :
    SlimStateRel (preKeysOf pre)
      (slimCommit (preKeysOf pre) (preHasIdOf pre) slim r)
      (full.commit r) := by
  have hFullCommit : full.commit r =
      let s1 := r.owners.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) full
      let s2 := r.blocks.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b }) s1
      let s3 := r.decls.zipIdx.toList.foldl (fun st (d, idx) =>
        if idx < r.generated then st.noteGenerated d else st.note d) s2
      { s3 with projRewrites := s3.projRewrites + r.projRewrites } := by
    unfold State.commit
    dsimp only [Id.run, bind, pure]
    rw [list_forIn_id_yield_foldl, list_forIn_id_yield_foldl, ← Array.forIn_toList, list_forIn_id_yield_foldl]
  have hOwners : ∀ (os : List (Ix.Kernel.Frontend.ProjRecOwner .anon)) (s₁ s₂ : State .anon),
      SlimStateRel (preKeysOf pre) s₁ s₂ →
      SlimStateRel (preKeysOf pre)
        (os.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) s₁)
        (os.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) s₂) := by
    intro os
    induction os with
    | nil => intro _ _ hs; exact hs
    | cons o rest ih =>
      intro s₁ s₂ hs
      exact ih _ _ {
        constTypes := hs.constTypes
        indBlocks := hs.indBlocks
        heights := hs.heights
        projOwners := fun k => by simp only [Std.HashMap.getElem?_insert, hs.projOwners k]
        projLevels := hs.projLevels
      }
  have hBlocks : ∀ (bs : List (CName .anon × Ix.Kernel.Frontend.InModel.BlockRec .anon))
      (s₁ s₂ : State .anon),
      SlimStateRel (preKeysOf pre) s₁ s₂ →
      SlimStateRel (preKeysOf pre)
        (bs.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b }) s₁)
        (bs.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b }) s₂) := by
    intro bs
    induction bs with
    | nil => intro _ _ hs; exact hs
    | cons nb rest ih =>
      intro s₁ s₂ hs
      exact ih _ _ {
        constTypes := hs.constTypes
        indBlocks := fun k => by simp only [Std.HashMap.getElem?_insert, hs.indBlocks k]
        heights := hs.heights
        projOwners := hs.projOwners
        projLevels := hs.projLevels
      }
  have hGeneral : SlimStateRel (preKeysOf pre)
      (let st := r.owners.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) slim
       let st := r.blocks.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b }) st
       slimCommitDecls (preKeysOf pre) (preHasIdOf pre) r.decls r.generated 0 st)
      (full.commit r) := by
    rw [hFullCommit]
    have h1 := hOwners r.owners slim full h
    have h2 := hBlocks r.blocks _ _ h1
    have h3 := SlimStateRel.commitDecls r.decls r.generated 0 (Nat.zero_le _) _ _ h2
    rw [List.drop_zero] at h3
    exact {
      constTypes := h3.constTypes
      indBlocks := h3.indBlocks
      heights := h3.heights
      projOwners := h3.projOwners
      projLevels := h3.projLevels
    }
  unfold slimCommit
  split
  · next hFast =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hFast
    obtain ⟨⟨hOw, hBl⟩, hGen⟩ := hFast
    have hEqZero : slimCommitDecls (preKeysOf pre) (preHasIdOf pre) r.decls 0 0 slim =
        r.decls.foldl (slimNote (preKeysOf pre) (preHasIdOf pre)) slim := by
      rw [slimCommitDecls_zero _ _ r.decls 0 (Nat.zero_le _) slim, List.drop_zero, Array.foldl_toList]
    have hGen' : SlimStateRel (preKeysOf pre)
        (r.decls.foldl (slimNote (preKeysOf pre) (preHasIdOf pre)) slim) (full.commit r) := by
      dsimp only at hGeneral
      rw [hOw, hBl, hGen, List.foldl_nil, List.foldl_nil, hEqZero] at hGeneral
      exact hGeneral
    split
    · next hSz =>
      have hSingle : ∀ (ds : Array (CDecl .anon)) (hds : ds.size = 1),
          ds.foldl (slimNote (preKeysOf pre) (preHasIdOf pre)) slim =
            slimNote (preKeysOf pre) (preHasIdOf pre) slim ds[0] := by
        intro ds hds
        cases ds with
        | mk l =>
          cases l with
          | nil => simp at hds
          | cons d rest =>
            cases rest with
            | nil => simp
            | cons _ _ => simp at hds
      rw [← hSingle r.decls hSz]; exact hGen'
    · exact hGen'
  · exact hGeneral

private def slimInitState (pre : State .anon) (cap : Nat) : State .anon :=
  { constTypes := pre.constTypes
    heights := rehashMap pre.heights (cap / 2 + pre.heights.size + 16)
    indBlocks := rehashMap pre.indBlocks (Nat.max 2048 (pre.indBlocks.size * 2))
    projOwners := rehashMap pre.projOwners (Nat.max 2048 (pre.projOwners.size * 2))
    projLevels := pre.projLevels
    defValues := pre.defValues }

private theorem slimInitState_rel (pre : State .anon) (cap : Nat) :
    SlimStateRel (preKeysOf pre) (slimInitState pre cap) pre :=
  { constTypes := fun _ _ => rfl
    indBlocks := fun k => rehashMap_getElem? pre.indBlocks _ k
    heights := fun k => rehashMap_getElem? pre.heights _ k
    projOwners := fun k => rehashMap_getElem? pre.projOwners _ k
    projLevels := fun _ => rfl }

/-- Slim initial state when NO record in the entire stream needs `State.heights`:
skips allocating the 50k-bucket `heights` `HashMap` completely. -/
private def slimInitStateNoHeights (pre : State .anon) : State .anon :=
  { constTypes := pre.constTypes
    heights := pre.heights
    indBlocks := rehashMap pre.indBlocks (Nat.max 2048 (pre.indBlocks.size * 2))
    projOwners := rehashMap pre.projOwners (Nat.max 2048 (pre.projOwners.size * 2))
    projLevels := pre.projLevels
    defValues := pre.defValues }

private theorem slimInitStateNoHeights_rel (pre : State .anon) :
    SlimStateRelTail (preKeysOf pre) (slimInitStateNoHeights pre) pre :=
  { constTypes := fun _ _ => rfl
    indBlocks := fun k => rehashMap_getElem? pre.indBlocks _ k
    heights := fun _ _ => rfl
    projOwners := fun k => rehashMap_getElem? pre.projOwners _ k
    projLevels := fun _ => rfl }

private theorem SlimStateRelTail.commitTail {pre : State .anon} {slim full : State .anon}
    (h : SlimStateRelTail (preKeysOf pre) slim full) (r : Read .anon) :
    SlimStateRelTail (preKeysOf pre)
      (slimCommitTail (preKeysOf pre) (preHasIdOf pre) slim r)
      (full.commit r) := by
  have hFullCommit : full.commit r =
      let s1 := r.owners.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) full
      let s2 := r.blocks.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b }) s1
      let s3 := r.decls.zipIdx.toList.foldl (fun st (d, idx) =>
        if idx < r.generated then st.noteGenerated d else st.note d) s2
      { s3 with projRewrites := s3.projRewrites + r.projRewrites } := by
    unfold State.commit
    dsimp only [Id.run, bind, pure]
    rw [list_forIn_id_yield_foldl, list_forIn_id_yield_foldl, ← Array.forIn_toList, list_forIn_id_yield_foldl]
  have hOwners : ∀ (os : List (Ix.Kernel.Frontend.ProjRecOwner .anon)) (s₁ s₂ : State .anon),
      SlimStateRelTail (preKeysOf pre) s₁ s₂ →
      SlimStateRelTail (preKeysOf pre)
        (os.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) s₁)
        (os.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) s₂) := by
    intro os; induction os with
    | nil => intro _ _ hs; exact hs
    | cons _ rest ih =>
      intro s₁ s₂ hs
      exact ih _ _ ⟨hs.constTypes, hs.indBlocks, hs.heights,
        fun k => by simp only [Std.HashMap.getElem?_insert, hs.projOwners k],
        hs.projLevels⟩
  have hBlocks : ∀ (bs : List (CName .anon × Ix.Kernel.Frontend.InModel.BlockRec .anon)) (s₁ s₂ : State .anon),
      SlimStateRelTail (preKeysOf pre) s₁ s₂ →
      SlimStateRelTail (preKeysOf pre)
        (bs.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b }) s₁)
        (bs.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b }) s₂) := by
    intro bs; induction bs with
    | nil => intro _ _ hs; exact hs
    | cons _ rest ih =>
      intro s₁ s₂ hs
      exact ih _ _ ⟨hs.constTypes,
        fun k => by simp only [Std.HashMap.getElem?_insert, hs.indBlocks k],
        hs.heights, hs.projOwners, hs.projLevels⟩
  have hGeneral : SlimStateRelTail (preKeysOf pre)
      (let st := r.owners.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) slim
       let st := r.blocks.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b }) st
       slimCommitDeclsTail (preKeysOf pre) (preHasIdOf pre) r.decls r.generated 0 st)
      (full.commit r) := by
    rw [hFullCommit]
    have h1 := hOwners r.owners slim full h
    have h2 := hBlocks r.blocks _ _ h1
    have h3 := SlimStateRelTail.commitDeclsTail r.decls r.generated 0 (Nat.zero_le _) _ _ h2
    rw [List.drop_zero] at h3
    exact ⟨h3.constTypes, h3.indBlocks, h3.heights, h3.projOwners, h3.projLevels⟩
  unfold slimCommitTail
  split
  · next hFast =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hFast
    obtain ⟨⟨hOw, hBl⟩, hGen⟩ := hFast
    have hEqZero : slimCommitDeclsTail (preKeysOf pre) (preHasIdOf pre) r.decls 0 0 slim =
        r.decls.foldl (slimNoteTail (preKeysOf pre) (preHasIdOf pre)) slim := by
      rw [slimCommitDeclsTail_zero _ _ r.decls 0 (Nat.zero_le _) slim, List.drop_zero, Array.foldl_toList]
    have hGen' : SlimStateRelTail (preKeysOf pre)
        (r.decls.foldl (slimNoteTail (preKeysOf pre) (preHasIdOf pre)) slim) (full.commit r) := by
      dsimp only at hGeneral
      rw [hOw, hBl, hGen, List.foldl_nil, List.foldl_nil, hEqZero] at hGeneral
      exact hGeneral
    split
    · next hSz =>
      have hSingle : ∀ (ds : Array (CDecl .anon)) (hds : ds.size = 1),
          ds.foldl (slimNoteTail (preKeysOf pre) (preHasIdOf pre)) slim =
            slimNoteTail (preKeysOf pre) (preHasIdOf pre) slim ds[0] := by
        intro ds hds
        cases ds with
        | mk l => cases l with | nil => simp at hds | cons d rest => cases rest with | nil => simp | cons _ _ => simp at hds
      rwa [hSingle r.decls hSz] at hGen'
    · exact hGen'
  · exact hGeneral

/-- Full lookup equivalence on all 6 maps of `State .anon` (sufficient for
`readRecord` on EVERY record, including `InModel.wants b = true` inductive blocks). -/
private structure FullStateRel (s₁ s₂ : State .anon) : Prop where
  constTypes : ∀ (k : CName .anon), s₁.constTypes[k]? = s₂.constTypes[k]?
  defValues : ∀ (k : CName .anon), s₁.defValues[k]? = s₂.defValues[k]?
  indBlocks : ∀ (k : CName .anon), s₁.indBlocks[k]? = s₂.indBlocks[k]?
  heights : ∀ (k : CName .anon), s₁.heights[k]? = s₂.heights[k]?
  projOwners : ∀ (k : CName .anon), s₁.projOwners[k]? = s₂.projOwners[k]?
  projLevels : ∀ (k : CName .anon), s₁.projLevels[k]? = s₂.projLevels[k]?

private theorem FullStateRel.toSlim {preKeys : Std.HashSet (CName .anon)} {s₁ s₂ : State .anon}
    (h : FullStateRel s₁ s₂) : SlimStateRel preKeys s₁ s₂ :=
  ⟨fun k _ => h.constTypes k, h.indBlocks, h.heights, h.projOwners, h.projLevels⟩

private theorem FullStateRel.lowerInductiveDecls_congr {s₁ s₂ : State .anon}
    (h : FullStateRel s₁ s₂) (rb : BlockRead .anon) :
    lowerInductiveDecls s₁ rb = lowerInductiveDecls s₂ rb := by
  have hCT : (fun (n : CName .anon) => s₁.constTypes[n]?) = (fun n => s₂.constTypes[n]?) :=
    funext h.constTypes
  have hH : (fun (n : CName .anon) => s₁.heights.getD n 0) = (fun n => s₂.heights.getD n 0) :=
    (h.toSlim (preKeys := {})).heights_getD
  have hDV : (fun (n : CName .anon) => s₁.defValues[n]?) = (fun n => s₂.defValues[n]?) :=
    funext h.defValues
  have hIB : ∀ (n : CName .anon), s₁.indBlocks[n]? = s₂.indBlocks[n]? := h.indBlocks
  unfold lowerInductiveDecls
  simp (config := { zeta := false, zetaHave := false }) only [hCT, hH, hDV, hIB]
  rfl

private theorem FullStateRel.lowerInductive_congr {s₁ s₂ : State .anon}
    (h : FullStateRel s₁ s₂) (rb : BlockRead .anon) :
    lowerInductive s₁ rb = lowerInductive s₂ rb := by
  unfold lowerInductive
  rw [h.lowerInductiveDecls_congr]

private theorem FullStateRel.readInductive_congr {s₁ s₂ : State .anon}
    (h : FullStateRel s₁ s₂) (cx : Ctx .anon) (owner : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) :
    readInductive cx s₁ owner c ms = readInductive cx s₂ owner c ms := by
  unfold readInductive
  simp (config := { zeta := false, zetaHave := false }) only [h.lowerInductive_congr]

private theorem FullStateRel.readRecord_congr {s₁ s₂ : State .anon}
    (h : FullStateRel s₁ s₂) (cx : Ctx .anon) (a : Address) (c : Ixon.Constant) :
    readRecord cx s₁ a c = readRecord cx s₂ a c := by
  by_cases hInd : isIndBlock c = true
  · unfold readRecord
    cases hc : c.info with
    | muts ms =>
      dsimp only
      split
      · simp only [h.readInductive_congr]
      · rename_i hNot
        exfalso
        simp only [isIndBlock, hc] at hInd
        apply hNot
        rw [Array.any_iff_exists] at hInd ⊢
        rcases hInd with ⟨i, hi, h0, hlt, hm⟩
        refine ⟨i, hi, h0, hlt, ?_⟩
        cases hms : ms[i] <;> simp_all
    | _ => simp [isIndBlock, hc] at hInd
  · exact (h.toSlim (preKeys := {})).readRecord_nonInd cx a c (Bool.eq_false_iff.mpr hInd)

/-- Replay a single already-emitted declaration into `constTypes` and `defValues`
(used lazily ONLY when an un-pre-read `InModel.wants b = true` inductive block
is encountered during commit). -/
@[inline] private def syncDeclToState (st : State .anon) (d : CDecl .anon) : State .anon :=
  match d with
  | .thmDecl cv _ => { st with constTypes := st.constTypes.insert cv.name (cv.levelParams, cv.type) }
  | .defnDecl cv v _ =>
    { st with
      constTypes := st.constTypes.insert cv.name (cv.levelParams, cv.type)
      defValues := st.defValues.insert cv.name (cv.levelParams, v) }
  | .axiomDecl cv => { st with constTypes := st.constTypes.insert cv.name (cv.levelParams, cv.type) }
  | .opaqueDecl cv _ => { st with constTypes := st.constTypes.insert cv.name (cv.levelParams, cv.type) }
  | .quotDecl _ cv => { st with constTypes := st.constTypes.insert cv.name (cv.levelParams, cv.type) }
  | .basisDecl k =>
    k.decls.foldl (fun st ci =>
      let cv := ci.toConstantVal
      { st with constTypes := st.constTypes.insert cv.name (cv.levelParams, cv.type) }) st
  | .indDecl block _ =>
    block.foldl (fun st ci =>
      let cv := ci.toConstantVal
      { st with constTypes := st.constTypes.insert cv.name (cv.levelParams, cv.type) }) st

private def syncOutLoop (out : Array (CDecl .anon)) (i : Nat) (st : State .anon) : State .anon :=
  if hlt : i < out.size then
    syncOutLoop out (i + 1) (syncDeclToState st out[i])
  else st
termination_by out.size - i

private def syncOutToState (st : State .anon) (out : Array (CDecl .anon))
    (synced cap : Nat) : State .anon :=
  let st :=
    if st.constTypes.size * 2 < out.size && out.size > 256 then
      let target := Nat.min cap (out.size * 2)
      { st with
        constTypes := rehashMap st.constTypes (target + st.constTypes.size + 64)
        defValues := rehashMap st.defValues (target / 3 + st.defValues.size + 64) }
    else st
  syncOutLoop out synced st

private theorem syncOutLoop_eq_foldl (out : Array (CDecl .anon)) (i : Nat) (hi : i ≤ out.size)
    (st : State .anon) :
    syncOutLoop out i st = (out.toList.drop i).foldl syncDeclToState st := by
  unfold syncOutLoop
  by_cases hlt : i < out.size
  · simp only [hlt, ↓reduceDIte]
    have hdrop : out.toList.drop i = out[i] :: out.toList.drop (i + 1) := by
      have hlen : i < out.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hlen]; rfl
    rw [hdrop, List.foldl_cons]
    exact syncOutLoop_eq_foldl out (i + 1) hlt _
  · simp only [hlt, ↓reduceDIte]
    have hdrop : out.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop, List.foldl_nil]
termination_by out.size - i

private theorem syncDeclToState_preserves (st : State .anon) (d : CDecl .anon) :
    (syncDeclToState st d).indBlocks = st.indBlocks ∧
    (syncDeclToState st d).heights = st.heights ∧
    (syncDeclToState st d).projOwners = st.projOwners ∧
    (syncDeclToState st d).projLevels = st.projLevels := by
  have hInfo : ∀ (l : List (CInfo .anon)) (s : State .anon),
      (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) s).indBlocks = s.indBlocks ∧
      (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) s).heights = s.heights ∧
      (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) s).projOwners = s.projOwners ∧
      (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) s).projLevels = s.projLevels := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, rfl, rfl, rfl⟩
    | cons _ rest ih => intro s; exact ih _
  cases d with
  | thmDecl _ _ | defnDecl _ _ _ | axiomDecl _ | opaqueDecl _ _ | quotDecl _ _ =>
    exact ⟨rfl, rfl, rfl, rfl⟩
  | basisDecl k => exact hInfo k.decls st
  | indDecl b _ => exact hInfo b st

private theorem foldl_syncDecl_preserves (xs : List (CDecl .anon)) (st : State .anon) :
    (xs.foldl syncDeclToState st).indBlocks = st.indBlocks ∧
    (xs.foldl syncDeclToState st).heights = st.heights ∧
    (xs.foldl syncDeclToState st).projOwners = st.projOwners ∧
    (xs.foldl syncDeclToState st).projLevels = st.projLevels := by
  induction xs generalizing st with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons d rest ih =>
    have h1 := syncDeclToState_preserves st d
    have h2 := ih (syncDeclToState st d)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private theorem syncDeclToState_constTypes_congr {s₁ s₂ : State .anon} (d : CDecl .anon)
    (k : CName .anon) (h : s₁.constTypes[k]? = s₂.constTypes[k]?) :
    (syncDeclToState s₁ d).constTypes[k]? = (syncDeclToState s₂ d).constTypes[k]? := by
  have hInfo : ∀ (l : List (CInfo .anon)) (a b : State .anon),
      a.constTypes[k]? = b.constTypes[k]? →
      (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) a).constTypes[k]? =
      (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) b).constTypes[k]? := by
    intro l
    induction l with
    | nil => intro _ _ hab; exact hab
    | cons ci rest ih =>
      intro a b hab
      exact ih _ _ (by simp only [Std.HashMap.getElem?_insert, hab])
  cases d with
  | thmDecl cv _ | defnDecl cv _ _ | axiomDecl cv | opaqueDecl cv _ | quotDecl _ cv =>
    simp only [syncDeclToState, Std.HashMap.getElem?_insert, h]
  | basisDecl bk => exact hInfo bk.decls s₁ s₂ h
  | indDecl b _ => exact hInfo b s₁ s₂ h

private theorem syncDeclToState_defValues_congr {s₁ s₂ : State .anon} (d : CDecl .anon)
    (k : CName .anon) (h : s₁.defValues[k]? = s₂.defValues[k]?) :
    (syncDeclToState s₁ d).defValues[k]? = (syncDeclToState s₂ d).defValues[k]? := by
  have hInfo : ∀ (l : List (CInfo .anon)) (a : State .anon),
      (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) a).defValues = a.defValues := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons _ rest ih => intro a; exact ih _
  cases d with
  | defnDecl cv v _ => simp only [syncDeclToState, Std.HashMap.getElem?_insert, h]
  | thmDecl _ _ | axiomDecl _ | opaqueDecl _ _ | quotDecl _ _ => exact h
  | basisDecl bk => simp only [syncDeclToState, hInfo]; exact h
  | indDecl b _ => simp only [syncDeclToState, hInfo]; exact h

private theorem foldl_syncDecl_constTypes_congr (xs : List (CDecl .anon)) {s₁ s₂ : State .anon}
    (k : CName .anon) (h : s₁.constTypes[k]? = s₂.constTypes[k]?) :
    (xs.foldl syncDeclToState s₁).constTypes[k]? = (xs.foldl syncDeclToState s₂).constTypes[k]? := by
  induction xs generalizing s₁ s₂ with
  | nil => exact h
  | cons d rest ih => exact ih (syncDeclToState_constTypes_congr d k h)

private theorem foldl_syncDecl_defValues_congr (xs : List (CDecl .anon)) {s₁ s₂ : State .anon}
    (k : CName .anon) (h : s₁.defValues[k]? = s₂.defValues[k]?) :
    (xs.foldl syncDeclToState s₁).defValues[k]? = (xs.foldl syncDeclToState s₂).defValues[k]? := by
  induction xs generalizing s₁ s₂ with
  | nil => exact h
  | cons d rest ih => exact ih (syncDeclToState_defValues_congr d k h)

private theorem syncDeclToState_constTypes_step (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (d : CDecl .anon) (k : CName .anon) :
    (∀ s₁ s₂ : State .anon, (syncDeclToState s₁ d).constTypes[k]? = (syncDeclToState s₂ d).constTypes[k]?) ∨
    (∀ s : State .anon, (syncDeclToState s d).constTypes[k]? = s.constTypes[k]? ∧
      (slimNote preKeys preHasId s d).constTypes[k]? = s.constTypes[k]?) := by
  have hInfo : ∀ (l : List (CInfo .anon)),
      (∀ s₁ s₂ : State .anon,
        (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) s₁).constTypes[k]? =
        (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) s₂).constTypes[k]?) ∨
      (∀ s : State .anon,
        (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) s).constTypes[k]? = s.constTypes[k]? ∧
        (l.foldl (fun st ci => slimNoteConst preKeys preHasId st ci.toConstantVal.name ci.toConstantVal.levelParams ci.toConstantVal.type) s).constTypes[k]? = s.constTypes[k]?) := by
    intro l
    induction l with
    | nil => exact Or.inr fun _ => ⟨rfl, rfl⟩
    | cons ci rest ih =>
      rcases ih with hWrite | hPass
      · exact Or.inl fun s₁ s₂ => hWrite _ _
      · by_cases heq : (ci.toConstantVal.name == k) = true
        · refine Or.inl fun s₁ s₂ => ?_
          dsimp only [List.foldl]
          rw [(hPass _).1, (hPass _).1]
          simp only [Std.HashMap.getElem?_insert, heq, ↓reduceIte]
        · have hne : (ci.toConstantVal.name == k) = false := Bool.eq_false_iff.mpr heq
          refine Or.inr fun s => ?_
          dsimp only [List.foldl]
          constructor
          · rw [(hPass _).1]
            simp only [Std.HashMap.getElem?_insert, hne, Bool.false_eq_true, ↓reduceIte]
          · rw [(hPass _).2]
            dsimp only [slimNoteConst]
            split
            · simp only [Std.HashMap.getElem?_insert, hne, Bool.false_eq_true, ↓reduceIte]
            · rfl
  cases d with
  | thmDecl cv _ | axiomDecl cv | opaqueDecl cv _ | quotDecl _ cv =>
    by_cases heq : (cv.name == k) = true
    · exact Or.inl fun s₁ s₂ => by
        simp only [syncDeclToState, Std.HashMap.getElem?_insert, heq, ↓reduceIte]
    · have hne : (cv.name == k) = false := Bool.eq_false_iff.mpr heq
      refine Or.inr fun s =>
        ⟨by simp only [syncDeclToState, Std.HashMap.getElem?_insert, hne, Bool.false_eq_true, ↓reduceIte], ?_⟩
      dsimp only [slimNote, slimNoteConst]
      split
      · simp only [Std.HashMap.getElem?_insert, hne, Bool.false_eq_true, ↓reduceIte]
      · rfl
  | defnDecl cv _ _ =>
    by_cases heq : (cv.name == k) = true
    · exact Or.inl fun s₁ s₂ => by
        simp only [syncDeclToState, Std.HashMap.getElem?_insert, heq, ↓reduceIte]
    · have hne : (cv.name == k) = false := Bool.eq_false_iff.mpr heq
      refine Or.inr fun s =>
        ⟨by simp only [syncDeclToState, Std.HashMap.getElem?_insert, hne, Bool.false_eq_true, ↓reduceIte], ?_⟩
      dsimp only [slimNote, slimNoteConst]
      split
      · simp only [Std.HashMap.getElem?_insert, hne, Bool.false_eq_true, ↓reduceIte]
      · rfl
  | basisDecl bk => exact hInfo bk.decls
  | indDecl b _ => exact hInfo b

private theorem slimNote_defValues (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (st : State .anon) (d : CDecl .anon) :
    (slimNote preKeys preHasId st d).defValues = st.defValues := by
  have hInfo : ∀ (l : List (CInfo .anon)) (s : State .anon),
      (l.foldl (fun st ci => slimNoteConst preKeys preHasId st ci.toConstantVal.name ci.toConstantVal.levelParams ci.toConstantVal.type) s).defValues = s.defValues := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons _ rest ih =>
      intro s
      dsimp only [List.foldl]
      rw [ih]
      dsimp only [slimNoteConst]; split <;> rfl
  cases d with
  | thmDecl _ _ | axiomDecl _ | opaqueDecl _ _ | quotDecl _ _ | defnDecl _ _ _ =>
    dsimp only [slimNote, slimNoteConst]; split <;> rfl
  | basisDecl bk => exact hInfo bk.decls st
  | indDecl b _ => exact hInfo b st

private theorem slimNoteGenerated_constTypes (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (st : State .anon) (d : CDecl .anon) :
    (slimNoteGenerated preKeys preHasId st d).constTypes = (slimNote preKeys preHasId st d).constTypes ∧
    (slimNoteGenerated preKeys preHasId st d).defValues = st.defValues := by
  have hConstEq : ∀ {s₁ s₂ : State .anon}, s₁.constTypes = s₂.constTypes →
      (slimNote preKeys preHasId s₁ d).constTypes = (slimNote preKeys preHasId s₂ d).constTypes := by
    intro s₁ s₂ hct
    have hInfo : ∀ (l : List (CInfo .anon)) (a b : State .anon), a.constTypes = b.constTypes →
        (l.foldl (fun st ci => slimNoteConst preKeys preHasId st ci.toConstantVal.name ci.toConstantVal.levelParams ci.toConstantVal.type) a).constTypes =
        (l.foldl (fun st ci => slimNoteConst preKeys preHasId st ci.toConstantVal.name ci.toConstantVal.levelParams ci.toConstantVal.type) b).constTypes := by
      intro l
      induction l with
      | nil => intro _ _ hab; exact hab
      | cons ci rest ih =>
        intro a b hab
        apply ih
        dsimp only [slimNoteConst]
        cases inPreKeys preKeys preHasId ci.toConstantVal.name <;> simp only [Bool.false_eq_true, ↓reduceIte, hab]
    cases d with
    | thmDecl cv _ | defnDecl cv _ _ | axiomDecl cv | opaqueDecl cv _ | quotDecl _ cv =>
      dsimp only [slimNote, slimNoteConst]
      cases inPreKeys preKeys preHasId cv.name <;> simp only [Bool.false_eq_true, ↓reduceIte, hct]
    | basisDecl bk => exact hInfo bk.decls s₁ s₂ hct
    | indDecl b _ => exact hInfo b s₁ s₂ hct
  unfold slimNoteGenerated
  cases d with
  | thmDecl cv val =>
    dsimp only
    by_cases hpi : cv.name.isProjIota = true
    · simp only [hpi, ↓reduceIte]
      cases Ix.Kernel.Frontend.projIotaLevel cv.type with
      | none => exact ⟨rfl, slimNote_defValues ..⟩
      | some l => exact ⟨hConstEq rfl, (slimNote_defValues ..).trans rfl⟩
    · have hpiF : cv.name.isProjIota = false := Bool.eq_false_iff.mpr hpi
      rw [hpiF]
      exact ⟨rfl, slimNote_defValues ..⟩
  | axiomDecl _ | defnDecl _ _ _ | opaqueDecl _ _ | quotDecl _ _ | basisDecl _ | indDecl _ _ =>
    exact ⟨rfl, slimNote_defValues ..⟩

private theorem state_note_constTypes_defValues (st : State .anon) (d : CDecl .anon) :
    (st.note d).constTypes = (syncDeclToState st d).constTypes ∧
    (st.note d).defValues = (syncDeclToState st d).defValues := by
  have hInfo : ∀ (l : List (CInfo .anon)) (s₁ s₂ : State .anon),
      s₁.constTypes = s₂.constTypes → s₁.defValues = s₂.defValues →
      ((l.map fun ci => (ci.toConstantVal.name, ci.toConstantVal.levelParams, ci.toConstantVal.type, (none : Option Nat))).foldl
        (fun st (n, lps, ty, h) =>
          { st with
            constTypes := st.constTypes.insert n (lps, ty)
            heights := match h with | some h => st.heights.insert n h | none => st.heights }) s₁).constTypes =
      (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) s₂).constTypes ∧
      ((l.map fun ci => (ci.toConstantVal.name, ci.toConstantVal.levelParams, ci.toConstantVal.type, (none : Option Nat))).foldl
        (fun st (n, lps, ty, h) =>
          { st with
            constTypes := st.constTypes.insert n (lps, ty)
            heights := match h with | some h => st.heights.insert n h | none => st.heights }) s₁).defValues =
      (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) s₂).defValues := by
    intro l
    induction l with
    | nil => intro _ _ h1 h2; exact ⟨h1, h2⟩
    | cons ci rest ih =>
      intro s₁ s₂ h1 h2
      simp only [List.map_cons, List.foldl_cons]
      exact ih _ _ (by simp [h1]) h2
  cases d with
  | axiomDecl _ | thmDecl _ _ | opaqueDecl _ _ | quotDecl _ _ | defnDecl _ _ _ =>
    exact ⟨rfl, rfl⟩
  | basisDecl bk => exact hInfo bk.decls st st rfl rfl
  | indDecl b _ => exact hInfo b st st rfl rfl

private theorem state_noteGenerated_constTypes_defValues (st : State .anon) (d : CDecl .anon) :
    (st.noteGenerated d).constTypes = (syncDeclToState st d).constTypes ∧
    (st.noteGenerated d).defValues = (syncDeclToState st d).defValues := by
  unfold State.noteGenerated
  cases d with
  | thmDecl cv val =>
    dsimp only
    by_cases hpi : cv.name.isProjIota = true
    · simp only [hpi, ↓reduceIte]
      cases Ix.Kernel.Frontend.projIotaLevel cv.type with
      | none => exact state_note_constTypes_defValues st (.thmDecl cv val)
      | some l => exact state_note_constTypes_defValues { st with projLevels := st.projLevels.insert cv.name l } (.thmDecl cv val)
    · have hpiF : cv.name.isProjIota = false := Bool.eq_false_iff.mpr hpi
      simp only [hpiF, Bool.false_eq_true, ↓reduceIte]
      exact state_note_constTypes_defValues st (.thmDecl cv val)
  | axiomDecl _ | defnDecl _ _ _ | opaqueDecl _ _ | quotDecl _ _ | basisDecl _ | indDecl _ _ =>
    exact state_note_constTypes_defValues st _

private theorem state_commit_constTypes_defValues (full : State .anon) (r : Read .anon) :
    (full.commit r).constTypes = (r.decls.toList.foldl syncDeclToState full).constTypes ∧
    (full.commit r).defValues = (r.decls.toList.foldl syncDeclToState full).defValues := by
  have hFullCommit : full.commit r =
      let s1 := r.owners.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) full
      let s2 := r.blocks.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b }) s1
      let s3 := r.decls.zipIdx.toList.foldl (fun st (d, idx) =>
        if idx < r.generated then st.noteGenerated d else st.note d) s2
      { s3 with projRewrites := s3.projRewrites + r.projRewrites } := by
    unfold State.commit
    dsimp only [Id.run, bind, pure]
    rw [list_forIn_id_yield_foldl, list_forIn_id_yield_foldl, ← Array.forIn_toList, list_forIn_id_yield_foldl]
  have hOwners : ∀ (os : List (Ix.Kernel.Frontend.ProjRecOwner .anon)) (s : State .anon),
      (os.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) s).constTypes = s.constTypes ∧
      (os.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) s).defValues = s.defValues := by
    intro os; induction os with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons _ rest ih => intro s; exact ih _
  have hBlocks : ∀ (bs : List (CName .anon × Ix.Kernel.Frontend.InModel.BlockRec .anon)) (s : State .anon),
      (bs.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b }) s).constTypes = s.constTypes ∧
      (bs.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b }) s).defValues = s.defValues := by
    intro bs; induction bs with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons _ rest ih => intro s; exact ih _
  have hDecls : ∀ (xs : List (CDecl .anon)) (base : Nat) (s₁ s₂ : State .anon),
      s₁.constTypes = s₂.constTypes → s₁.defValues = s₂.defValues →
      ((xs.zipIdx base).foldl (fun st (d, idx) =>
        if idx < r.generated then st.noteGenerated d else st.note d) s₁).constTypes =
      (xs.foldl syncDeclToState s₂).constTypes ∧
      ((xs.zipIdx base).foldl (fun st (d, idx) =>
        if idx < r.generated then st.noteGenerated d else st.note d) s₁).defValues =
      (xs.foldl syncDeclToState s₂).defValues := by
    intro xs
    induction xs with
    | nil => intro _ _ _ h1 h2; exact ⟨h1, h2⟩
    | cons d rest ih =>
      intro base s₁ s₂ h1 h2
      simp only [List.zipIdx, List.foldl_cons]
      have hStep :
          (if base < r.generated then s₁.noteGenerated d else s₁.note d).constTypes =
            (syncDeclToState s₂ d).constTypes ∧
          (if base < r.generated then s₁.noteGenerated d else s₁.note d).defValues =
            (syncDeclToState s₂ d).defValues := by
        have hSyncEq : (syncDeclToState s₁ d).constTypes = (syncDeclToState s₂ d).constTypes ∧
            (syncDeclToState s₁ d).defValues = (syncDeclToState s₂ d).defValues := by
          have hInfo : ∀ (l : List (CInfo .anon)) (a b : State .anon),
              a.constTypes = b.constTypes → a.defValues = b.defValues →
              (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) a).constTypes =
              (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) b).constTypes ∧
              (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) a).defValues =
              (l.foldl (fun st ci => { st with constTypes := st.constTypes.insert ci.toConstantVal.name (ci.toConstantVal.levelParams, ci.toConstantVal.type) }) b).defValues := by
            intro l; induction l with
            | nil => intro _ _ ha hb; exact ⟨ha, hb⟩
            | cons _ r' ihr => intro a b ha hb; exact ihr _ _ (by simp [ha]) hb
          cases d with
          | thmDecl _ _ | axiomDecl _ | opaqueDecl _ _ | quotDecl _ _ => exact ⟨by simp [syncDeclToState, h1], h2⟩
          | defnDecl _ _ _ => exact ⟨by simp [syncDeclToState, h1], by simp [syncDeclToState, h2]⟩
          | basisDecl bk => exact hInfo bk.decls s₁ s₂ h1 h2
          | indDecl b _ => exact hInfo b s₁ s₂ h1 h2
        split
        · have hng := state_noteGenerated_constTypes_defValues s₁ d
          exact ⟨hng.1.trans hSyncEq.1, hng.2.trans hSyncEq.2⟩
        · have hn := state_note_constTypes_defValues s₁ d
          exact ⟨hn.1.trans hSyncEq.1, hn.2.trans hSyncEq.2⟩
      exact ih (base + 1) _ _ hStep.1 hStep.2
  rw [hFullCommit]
  dsimp only
  have h1 := hOwners r.owners full
  have h2 := hBlocks r.blocks (r.owners.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) full)
  have hZip : r.decls.zipIdx.toList = r.decls.toList.zipIdx 0 := Array.toList_zipIdx
  rw [hZip]
  exact hDecls r.decls.toList 0 _ full (h2.1.trans h1.1) (h2.2.trans h1.2)

private theorem slimCommitDecls_defValues_constTypes_pass (preKeys : Std.HashSet (CName .anon))
    (preHasId : Bool) (decls : Array (CDecl .anon)) (generated i : Nat) (hi : i ≤ decls.size)
    (s : State .anon) :
    (slimCommitDecls preKeys preHasId decls generated i s).defValues = s.defValues ∧
    ∀ (k : CName .anon),
      (∀ s₁ s₂ : State .anon,
        ((decls.toList.drop i).foldl syncDeclToState s₁).constTypes[k]? =
        ((decls.toList.drop i).foldl syncDeclToState s₂).constTypes[k]?) ∨
      ((slimCommitDecls preKeys preHasId decls generated i s).constTypes[k]? = s.constTypes[k]? ∧
       ∀ s' : State .anon, ((decls.toList.drop i).foldl syncDeclToState s').constTypes[k]? = s'.constTypes[k]?) := by
  unfold slimCommitDecls
  by_cases hlt : i < decls.size
  · simp only [hlt, ↓reduceDIte]
    have hdrop : decls.toList.drop i = decls[i] :: decls.toList.drop (i + 1) := by
      have hlen : i < decls.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hlen]; rfl
    rw [hdrop]
    let sNext := if i < generated then slimNoteGenerated preKeys preHasId s decls[i]
                 else slimNote preKeys preHasId s decls[i]
    have hNextDV : sNext.defValues = s.defValues := by
      dsimp only [sNext]; split
      · exact (slimNoteGenerated_constTypes ..).2
      · exact slimNote_defValues ..
    have hNextCT : sNext.constTypes = (slimNote preKeys preHasId s decls[i]).constTypes := by
      dsimp only [sNext]; split
      · exact (slimNoteGenerated_constTypes ..).1
      · rfl
    have ih := slimCommitDecls_defValues_constTypes_pass preKeys preHasId decls generated (i + 1) hlt sNext
    refine ⟨ih.1.trans hNextDV, fun k => ?_⟩
    rcases ih.2 k with hTailWrite | ⟨hTailSlimPass, hTailSyncPass⟩
    · exact Or.inl fun s₁ s₂ => by simp only [List.foldl_cons]; exact hTailWrite _ _
    · rcases syncDeclToState_constTypes_step preKeys preHasId decls[i] k with hHeadWrite | hHeadPass
      · refine Or.inl fun s₁ s₂ => ?_
        simp only [List.foldl_cons, hTailSyncPass]
        exact hHeadWrite s₁ s₂
      · refine Or.inr ⟨?_, fun s' => ?_⟩
        · rw [hTailSlimPass, hNextCT]; exact (hHeadPass s).2
        · simp only [List.foldl_cons, hTailSyncPass]; exact (hHeadPass s').1
  · have hdrop : decls.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp only [hlt, ↓reduceDIte, hdrop, List.foldl_nil]
    exact ⟨trivial, fun _ => Or.inr ⟨trivial, fun _ => trivial⟩⟩
termination_by decls.size - i

private theorem slimCommit_defValues_constTypes_pass (preKeys : Std.HashSet (CName .anon))
    (preHasId : Bool) (slim : State .anon) (r : Read .anon) :
    (slimCommit preKeys preHasId slim r).defValues = slim.defValues ∧
    ∀ (k : CName .anon),
      (∀ s₁ s₂ : State .anon,
        (r.decls.toList.foldl syncDeclToState s₁).constTypes[k]? =
        (r.decls.toList.foldl syncDeclToState s₂).constTypes[k]?) ∨
      ((r.decls.toList.foldl syncDeclToState slim).constTypes[k]? = slim.constTypes[k]? ∧
       (slimCommit preKeys preHasId slim r).constTypes[k]? = slim.constTypes[k]? ∧
       ∀ s : State .anon, (r.decls.toList.foldl syncDeclToState s).constTypes[k]? = s.constTypes[k]?) := by
  have hGenEq : ∀ (s : State .anon),
      (slimCommit preKeys preHasId s r).constTypes =
        (slimCommitDecls preKeys preHasId r.decls r.generated 0
          (r.blocks.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b })
            (r.owners.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) s))).constTypes ∧
      (slimCommit preKeys preHasId s r).defValues =
        (slimCommitDecls preKeys preHasId r.decls r.generated 0
          (r.blocks.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b })
            (r.owners.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) s))).defValues := by
    intro s
    unfold slimCommit
    split
    · next hFast =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hFast
      obtain ⟨⟨hOw, hBl⟩, hGen⟩ := hFast
      rw [hOw, hBl, hGen, List.foldl_nil, List.foldl_nil,
          slimCommitDecls_zero _ _ r.decls 0 (Nat.zero_le _) s, List.drop_zero, Array.foldl_toList]
      split
      · next hSz =>
        have hSingle : ∀ (ds : Array (CDecl .anon)) (hds : ds.size = 1),
            ds.foldl (slimNote preKeys preHasId) s = slimNote preKeys preHasId s ds[0] := by
          intro ds hds
          cases ds with
          | mk l =>
            cases l with
            | nil => simp at hds
            | cons d rest => cases rest with | nil => simp | cons _ _ => simp at hds
        rw [hSingle r.decls hSz]; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hOwners : ∀ (os : List (Ix.Kernel.Frontend.ProjRecOwner .anon)) (s : State .anon),
      (os.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) s).constTypes = s.constTypes ∧
      (os.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) s).defValues = s.defValues := by
    intro os; induction os with | nil => intro _; exact ⟨rfl, rfl⟩ | cons _ _ ih => intro _; exact ih _
  have hBlocks : ∀ (bs : List (CName .anon × Ix.Kernel.Frontend.InModel.BlockRec .anon)) (s : State .anon),
      (bs.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b }) s).constTypes = s.constTypes ∧
      (bs.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b }) s).defValues = s.defValues := by
    intro bs; induction bs with | nil => intro _; exact ⟨rfl, rfl⟩ | cons _ _ ih => intro _; exact ih _
  let s0 := r.blocks.foldl (fun st (n, b) => { st with indBlocks := st.indBlocks.insert n b })
    (r.owners.foldl (fun st o => { st with projOwners := st.projOwners.insert o.T o }) slim)
  have hs0CT : s0.constTypes = slim.constTypes := (hBlocks r.blocks _).1.trans (hOwners r.owners slim).1
  have hs0DV : s0.defValues = slim.defValues := (hBlocks r.blocks _).2.trans (hOwners r.owners slim).2
  have hL := slimCommitDecls_defValues_constTypes_pass preKeys preHasId r.decls r.generated 0 (Nat.zero_le _) s0
  rw [List.drop_zero] at hL
  refine ⟨(hGenEq slim).2.trans (hL.1.trans hs0DV), fun k => ?_⟩
  rcases hL.2 k with hW | ⟨hSP, hSyncP⟩
  · exact Or.inl hW
  · exact Or.inr ⟨hSyncP slim, by rw [(hGenEq slim).1, hSP, hs0CT], hSyncP⟩

/-- Lazy reader-state invariant: `slim` matches `full` on `SlimStateRel` (all
`heights`, `projOwners`, `projLevels`, `indBlocks`, and prelude `constTypes`),
and syncing the unsynced suffix `out[synced..out.size)` into `slim` recovers
`FullStateRel` on all 6 maps (`constTypes` and `defValues` included). -/
private structure LazyStateRel (preKeys : Std.HashSet (CName .anon))
    (out : Array (CDecl .anon)) (synced : Nat) (slim full : State .anon) : Prop where
  hLe : synced ≤ out.size
  slimRel : SlimStateRel preKeys slim full
  syncedEq : FullStateRel (syncOutLoop out synced slim) full

private theorem LazyStateRel.init (pre : State .anon) (cap : Nat) :
    LazyStateRel (preKeysOf pre) #[] 0 (slimInitState pre cap) pre := by
  have hRel := slimInitState_rel pre cap
  exact {
    hLe := Nat.zero_le _
    slimRel := hRel
    syncedEq := by
      have h0 : syncOutLoop #[] 0 (slimInitState pre cap) = slimInitState pre cap := by
        unfold syncOutLoop; simp
      rw [h0]
      exact {
        constTypes := fun _ => rfl
        defValues := fun _ => rfl
        indBlocks := hRel.indBlocks
        heights := hRel.heights
        projOwners := hRel.projOwners
        projLevels := hRel.projLevels
      }
  }

private theorem LazyStateRel.sync {pre : State .anon} {out : Array (CDecl .anon)}
    {synced : Nat} {slim full : State .anon}
    (h : LazyStateRel (preKeysOf pre) out synced slim full) (cap : Nat) :
    FullStateRel (syncOutToState slim out synced cap) full ∧
    LazyStateRel (preKeysOf pre) out out.size (syncOutToState slim out synced cap) full := by
  let st0 :=
    if slim.constTypes.size * 2 < out.size && out.size > 256 then
      let target := Nat.min cap (out.size * 2)
      { slim with
        constTypes := rehashMap slim.constTypes (target + slim.constTypes.size + 64)
        defValues := rehashMap slim.defValues (target / 3 + slim.defValues.size + 64) }
    else slim
  have hSt0 : FullStateRel st0 slim := by
    dsimp only [st0]; split
    · exact {
        constTypes := fun k => rehashMap_getElem? slim.constTypes _ k
        defValues := fun k => rehashMap_getElem? slim.defValues _ k
        indBlocks := fun _ => rfl
        heights := fun _ => rfl
        projOwners := fun _ => rfl
        projLevels := fun _ => rfl
      }
    · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hFull : FullStateRel (syncOutToState slim out synced cap) full := by
    unfold syncOutToState
    change FullStateRel (syncOutLoop out synced st0) full
    rw [syncOutLoop_eq_foldl out synced h.hLe st0]
    have hEq := h.syncedEq
    rw [syncOutLoop_eq_foldl out synced h.hLe slim] at hEq
    have hp0 := foldl_syncDecl_preserves (out.toList.drop synced) st0
    have hp1 := foldl_syncDecl_preserves (out.toList.drop synced) slim
    exact {
      constTypes := fun k => (foldl_syncDecl_constTypes_congr _ k (hSt0.constTypes k)).trans (hEq.constTypes k)
      defValues := fun k => (foldl_syncDecl_defValues_congr _ k (hSt0.defValues k)).trans (hEq.defValues k)
      indBlocks := fun k => by have h1 := hEq.indBlocks k; rw [hp1.1] at h1; rw [hp0.1]; exact (hSt0.indBlocks k).trans h1
      heights := fun k => by have h1 := hEq.heights k; rw [hp1.2.1] at h1; rw [hp0.2.1]; exact (hSt0.heights k).trans h1
      projOwners := fun k => by have h1 := hEq.projOwners k; rw [hp1.2.2.1] at h1; rw [hp0.2.2.1]; exact (hSt0.projOwners k).trans h1
      projLevels := fun k => by have h1 := hEq.projLevels k; rw [hp1.2.2.2] at h1; rw [hp0.2.2.2]; exact (hSt0.projLevels k).trans h1
    }
  refine ⟨hFull, {
    hLe := Nat.le_refl _
    slimRel := hFull.toSlim
    syncedEq := by
      have hDone : syncOutLoop out out.size (syncOutToState slim out synced cap) =
          syncOutToState slim out synced cap := by
        unfold syncOutLoop; simp
      rw [hDone]
      exact hFull
  }⟩

private theorem LazyStateRel.commit {pre : State .anon} {out : Array (CDecl .anon)}
    {synced : Nat} {slim full : State .anon}
    (h : LazyStateRel (preKeysOf pre) out synced slim full) (r : Read .anon) :
    LazyStateRel (preKeysOf pre) (out ++ r.decls) synced
      (slimCommit (preKeysOf pre) (preHasIdOf pre) slim r) (full.commit r) := by
  have hLe' : synced ≤ (out ++ r.decls).size := by have := h.hLe; simp; omega
  have hSlim' := h.slimRel.commit r
  have hDrop : (out ++ r.decls).toList.drop synced = out.toList.drop synced ++ r.decls.toList := by
    rw [Array.toList_append, List.drop_append_of_le_length (by simpa using h.hLe)]
  have hSpec := state_commit_constTypes_defValues full r
  have hPass := slimCommit_defValues_constTypes_pass (preKeysOf pre) (preHasIdOf pre) slim r
  have hOld := h.syncedEq
  rw [syncOutLoop_eq_foldl out synced h.hLe slim] at hOld
  refine ⟨hLe', hSlim', ?_⟩
  rw [syncOutLoop_eq_foldl (out ++ r.decls) synced hLe' _, hDrop, List.foldl_append]
  have hpA := foldl_syncDecl_preserves r.decls.toList
    ((out.toList.drop synced).foldl syncDeclToState (slimCommit (preKeysOf pre) (preHasIdOf pre) slim r))
  have hpB := foldl_syncDecl_preserves (out.toList.drop synced)
    (slimCommit (preKeysOf pre) (preHasIdOf pre) slim r)
  exact {
    constTypes := fun k => by
      rw [hSpec.1]
      rcases hPass.2 k with hW | ⟨_, hSlimSame, hSyncPass⟩
      · exact hW _ _
      · rw [hSyncPass, hSyncPass]
        exact (foldl_syncDecl_constTypes_congr (out.toList.drop synced) k hSlimSame).trans (hOld.constTypes k)
    defValues := fun k => by
      rw [hSpec.2]
      apply foldl_syncDecl_defValues_congr r.decls.toList k
      exact (foldl_syncDecl_defValues_congr (out.toList.drop synced) k (by rw [hPass.1])).trans (hOld.defValues k)
    indBlocks := fun k => by rw [hpA.1, hpB.1]; exact hSlim'.indBlocks k
    heights := fun k => by rw [hpA.2.1, hpB.2.1]; exact hSlim'.heights k
    projOwners := fun k => by rw [hpA.2.2.1, hpB.2.2.1]; exact hSlim'.projOwners k
    projLevels := fun k => by rw [hpA.2.2.2, hpB.2.2.2]; exact hSlim'.projLevels k
  }

/-- Pre-read slice loop using a pre-built persistent read-only `LitCache`:
zero per-record `LitCache.addConst` traversals and zero worker-local map mutations. -/
private def preReadSliceLoopFastIO (cx : Ctx .anon) (lits : LitCache cx.blob)
    (bl? : Option (NonTrivBloom cx))
    (ic : InternCache .anon) (records : Array (Address × Ixon.Constant)) (lo hi : Nat) :
    (k : Nat) → (hk : lo ≤ k) →
    (acc : Array PreReadVal) →
    (hSize : acc.size = k - lo) →
    (hAcc : ∀ (j : Nat) (hj : j < acc.size) (hidx : lo + j < records.size),
      acc[j].Matches cx records[lo + j].1 records[lo + j].2) →
    IO (PreReadSlice cx records)
  | k, hk, acc, hSize, hAcc => do
    if hlt : k < hi then
      if hrec : k < records.size then
        match preReadOneFast cx lits ic records[k].1 records[k].2 bl? with
        | .readyEmpty hEq =>
          preReadSliceLoopFastIO cx lits bl? ic records lo hi (k + 1) (by omega)
            (acc.push .readyEmpty) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq; rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using hEq
        | .readyNoop d hEq hNoop =>
          preReadSliceLoopFastIO cx lits bl? ic records lo hi (k + 1) (by omega)
            (acc.push (.readyNoop d)) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq; rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using And.intro hEq hNoop
        | .readyDefnId d name height hEq hDefn =>
          preReadSliceLoopFastIO cx lits bl? ic records lo hi (k + 1) (by omega)
            (acc.push (.readyDefnId d name height)) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq; rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using And.intro hEq hDefn
        | .ready r hEq =>
          preReadSliceLoopFastIO cx lits bl? ic records lo hi (k + 1) (by omega)
            (acc.push (.ready r)) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq
                rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using hEq
        | .defn cv v kind safety hEq =>
          preReadSliceLoopFastIO cx lits bl? ic records lo hi (k + 1) (by omega)
            (acc.push (.defn cv v kind safety)) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq
                rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using hEq
        | .defnFast cv v constRefs hEq =>
          preReadSliceLoopFastIO cx lits bl? ic records lo hi (k + 1) (by omega)
            (acc.push (.defnFast cv v constRefs)) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq
                rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using hEq
        | .fallback =>
          preReadSliceLoopFastIO cx lits bl? ic records lo hi (k + 1) (by omega)
            (acc.push .fallback) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq
                rw [Array.getElem_push_eq]
                trivial
      else return ⟨lo, acc, hAcc⟩
    else return ⟨lo, acc, hAcc⟩
termination_by k => hi - k

private def preReadWorkerLoopFastIO (cx : Ctx .anon) (lits : LitCache cx.blob)
    (bl? : Option (NonTrivBloom cx))
    (ic : InternCache .anon) (records : Array (Address × Ixon.Constant)) (chunkSize : Nat)
    (nextRef : IO.Ref Nat) (persist : Bool) :
    Nat → Array (PreReadSlice cx records) → IO (Array (PreReadSlice cx records))
  | 0, acc => pure acc
  | fuel + 1, acc => do
    let total := records.size
    let (lo, hi) ← nextRef.modifyGet fun cur =>
      if cur ≥ total then ((total, total), total)
      else
        let hi := Nat.min total (cur + chunkSize)
        ((cur, hi), hi)
    if lo < hi then
      let sl ← preReadSliceLoopFastIO cx lits bl? ic records lo hi lo (Nat.le_refl _)
        (Array.emptyWithCapacity (hi - lo)) (by simp) (fun _ h => nomatch h)
      if persist then
        markPersistentAny sl
      preReadWorkerLoopFastIO cx lits bl? ic records chunkSize nextRef persist fuel (acc.push sl)
    else
      pure acc

private def advanceSlice {cx : Ctx .anon} {records : Array (Address × Ixon.Constant)}
    (slices : Array (PreReadSlice cx records)) (i si : Nat) : Nat :=
  if h : si < slices.size then
    if slices[si].lo + slices[si].entries.size ≤ i then
      advanceSlice slices i (si + 1)
    else si
  else si
termination_by slices.size - si

private def SlimReadResult (preKeys : Std.HashSet (CName .anon))
    (spec : Except (ReadError × Nat) (State .anon × Array (CDecl .anon))) :
    Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) → Prop
  | .error e => spec = .error e
  | .ok (slimSt, decls) =>
    ∃ fullSt, spec = .ok (fullSt, decls) ∧ SlimStateRelTail preKeys slimSt fullSt

private def readSpecFrom (cx : Ctx .anon) (records : Array (Address × Ixon.Constant))
    (i stop : Nat) (seenSpec : Std.HashSet Address) (full : State .anon) (out : Array (CDecl .anon)) :
    Except (ReadError × Nat) (Std.HashSet Address × State .anon × Array (CDecl .anon)) :=
  if _ : i < stop then
    if hlt : i < records.size then
      let (a, c) := records[i]
      if seenSpec.contains a then .error (.malformed s!"duplicate record address {a}", i)
      else
        match readRecord cx full a c with
        | .ok rd =>
          readSpecFrom cx records (i + 1) stop (seenSpec.insert a) (full.commit rd) (out ++ rd.decls)
        | .error e => .error (e, i)
    else .ok (seenSpec, full, out)
  else .ok (seenSpec, full, out)
termination_by stop - i

private theorem readSpecFrom_split (cx : Ctx .anon) (records : Array (Address × Ixon.Constant))
    (i mid stop : Nat) (h1 : i ≤ mid) (h2 : mid ≤ stop)
    (seenSpec : Std.HashSet Address) (full : State .anon) (out : Array (CDecl .anon)) :
    readSpecFrom cx records i stop seenSpec full out =
      match readSpecFrom cx records i mid seenSpec full out with
      | .error e => .error e
      | .ok (seen', full', out') => readSpecFrom cx records mid stop seen' full' out' := by
  by_cases him : i < mid
  · have his : i < stop := by omega
    by_cases hlt : i < records.size
    · conv => lhs; unfold readSpecFrom
      have hMid : readSpecFrom cx records i mid seenSpec full out =
          let (a, c) := records[i]
          if seenSpec.contains a then .error (.malformed s!"duplicate record address {a}", i)
          else
            match readRecord cx full a c with
            | .ok rd => readSpecFrom cx records (i + 1) mid (seenSpec.insert a) (full.commit rd) (out ++ rd.decls)
            | .error e => .error (e, i) := by
        conv => lhs; unfold readSpecFrom
        simp only [him, hlt, ↓reduceDIte]
      rw [hMid]
      simp only [his, hlt, ↓reduceDIte]
      by_cases hs : seenSpec.contains records[i].1
      · simp only [hs, ↓reduceIte]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        cases readRecord cx full records[i].1 records[i].2 with
        | error e => rfl
        | ok rd =>
          exact readSpecFrom_split cx records (i + 1) mid stop him h2 _ _ _
    · conv => lhs; unfold readSpecFrom
      have hMid : readSpecFrom cx records i mid seenSpec full out = .ok (seenSpec, full, out) := by
        unfold readSpecFrom; simp only [him, hlt, ↓reduceDIte]
      rw [hMid]
      simp only [his, hlt, ↓reduceDIte]
      have hge : ¬ (mid < records.size) := by omega
      conv => rhs; unfold readSpecFrom
      by_cases hms : mid < stop
      · simp only [hms, hge, ↓reduceDIte]
      · simp only [hms, ↓reduceDIte]
  · have hEq : i = mid := by omega
    subst hEq
    have hMid : readSpecFrom cx records i i seenSpec full out = .ok (seenSpec, full, out) := by
      unfold readSpecFrom; simp
    rw [hMid]
termination_by mid - i

private theorem readSpecFrom_eq_forIn (cx : Ctx .anon) (records : Array (Address × Ixon.Constant))
    (i : Nat) (hi : i ≤ records.size)
    (seenSpec : Std.HashSet Address) (full : State .anon) (out : Array (CDecl .anon)) :
    (readSpecFrom cx records i records.size seenSpec full out).map (·.2) =
      (do
        let mut seen := seenSpec
        let mut st := full
        let mut out := out
        for ((a, c), idx) in (records.zipIdx.toList.drop i) do
          if seen.contains a then throw (.malformed s!"duplicate record address {a}", idx)
          seen := seen.insert a
          match readRecord cx st a c with
          | .ok r =>
            st := st.commit r
            out := out ++ r.decls
          | .error e => throw (e, idx)
        return (st, out)) := by
  unfold readSpecFrom
  by_cases hlt : i < records.size
  · simp only [hlt, ↓reduceDIte]
    have hdrop : records.zipIdx.toList.drop i =
        ((records[i].1, records[i].2), i) :: records.zipIdx.toList.drop (i + 1) := by
      have hlen : i < records.zipIdx.toList.length := by simp [hlt]
      rw [List.drop_eq_getElem_cons hlen]; simp
    rw [hdrop, List.forIn_cons]
    by_cases hs : seenSpec.contains records[i].1
    · simp [hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.map]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases readRecord cx full records[i].1 records[i].2 with
      | error e => rfl
      | ok rd =>
        exact readSpecFrom_eq_forIn cx records (i + 1) hlt _ _ _
  · simp only [hlt, ↓reduceDIte]
    have hdrop : records.zipIdx.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop]; rfl
termination_by records.size - i

private def SliceCommitRel (preKeys : Std.HashSet (CName .anon))
    (records : Array (Address × Ixon.Constant)) (stop : Nat)
    (spec : Except (ReadError × Nat) (Std.HashSet Address × State .anon × Array (CDecl .anon))) :
    Except (ReadError × Nat) (Nat × State .anon × Array (CDecl .anon)) → Prop
  | .error e => spec = .error e
  | .ok (synced', slim', out') =>
    ∃ seen' full', spec = .ok (seen', full', out') ∧
      (∀ (k : Nat) (hk : k < records.size), stop ≤ k → seen'.contains records[k].1 = false) ∧
      ((records.toList.drop stop).map Prod.fst).Nodup ∧
      LazyStateRel preKeys out' synced' slim' full'

/-- Tight inner slice-walking commit loop: iterates directly over `entries[0..n)`
without per-record `advanceSlice`, `slices[si]` unpack, or `records[i]` unpack
(and zero `d`/`cv`/`hint` dereferences on `.readyEmpty`/`.readyNoop`/`.readyDefnId`
when `preHasId = false`). -/
private def commitSliceEntries (cx : Ctx .anon) (lits : LitCache cx.blob)
    (bl? : Option (NonTrivBloom cx))
    (ic : InternCache .anon) (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (records : Array (Address × Ixon.Constant))
    (lo : Nat) (entries : Array PreReadVal) (n : Nat)
    (hn1 : n ≤ entries.size) (hn2 : lo + n ≤ records.size)
    (j synced : Nat) (slim : State .anon) (out : Array (CDecl .anon)) :
    Except (ReadError × Nat) (Nat × State .anon × Array (CDecl .anon)) :=
  if hj : j < n then
    match entries[j]'(by omega) with
    | .readyEmpty =>
      commitSliceEntries cx lits bl? ic preKeys preHasId records lo entries n hn1 hn2
        (j + 1) synced slim out
    | .readyNoop d =>
      let slim := if preHasId then slimNote preKeys true slim d else slim
      commitSliceEntries cx lits bl? ic preKeys preHasId records lo entries n hn1 hn2
        (j + 1) synced slim (out.push d)
    | .readyDefnId d name height =>
      let slim :=
        if preHasId then slimNote preKeys true slim d
        else { slim with heights := slim.heights.insert name height }
      commitSliceEntries cx lits bl? ic preKeys preHasId records lo entries n hn1 hn2
        (j + 1) synced slim (out.push d)
    | .defnFast cv v constRefs =>
      let h := constRefs.foldl (fun acc nm => Nat.max acc (slim.heights.getD nm 0)) 0 + 1
      let decl := Ix.Kernel.Declaration.defnDecl cv v (.regular h)
      let slim :=
        if inPreKeys preKeys preHasId cv.name then
          { slim with
            heights := slim.heights.insert cv.name h
            constTypes := slim.constTypes.insert cv.name (cv.levelParams, cv.type) }
        else
          { slim with heights := slim.heights.insert cv.name h }
      commitSliceEntries cx lits bl? ic preKeys preHasId records lo entries n hn1 hn2
        (j + 1) synced slim (out.push decl)
    | .ready (.ok rd) =>
      commitSliceEntries cx lits bl? ic preKeys preHasId records lo entries n hn1 hn2
        (j + 1) synced (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
    | .ready (.error e) => .error (e, lo + j)
    | .defn cv v kind safety =>
      let a := (records[lo + j]'(by omega)).1
      match lowerDefinition (cx.hint (.member a 0)) slim (slim.heights.getD · 0) cv v kind safety with
      | .ok (decl, _) =>
        commitSliceEntries cx lits bl? ic preKeys preHasId records lo entries n hn1 hn2
          (j + 1) synced (slimNote preKeys preHasId slim decl) (out.push decl)
      | .error e => .error (e, lo + j)
    | .fallback =>
      let (a, c) := records[lo + j]'(by omega)
      if isIndBlock c then
        let slim := syncOutToState slim out synced records.size
        let synced := out.size
        match readRecordWithAnon cx lits ic slim a c bl? with
        | .ok rd =>
          commitSliceEntries cx lits bl? ic preKeys preHasId records lo entries n hn1 hn2
            (j + 1) synced (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
        | .error e => .error (e, lo + j)
      else
        match readRecordWithAnon cx lits ic slim a c bl? with
        | .ok rd =>
          commitSliceEntries cx lits bl? ic preKeys preHasId records lo entries n hn1 hn2
            (j + 1) synced (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
        | .error e => .error (e, lo + j)
  else
    .ok (synced, slim, out)
termination_by n - j

private theorem commitSliceEntries_sound (cx : Ctx .anon) (lits : LitCache cx.blob)
    (bl? : Option (NonTrivBloom cx))
    (ic : InternCache .anon) (pre : State .anon)
    (records : Array (Address × Ixon.Constant))
    (lo : Nat) (entries : Array PreReadVal) (n : Nat)
    (hn1 : n ≤ entries.size) (hn2 : lo + n ≤ records.size)
    (hSound : ∀ (j : Nat) (hj : j < entries.size) (hidx : lo + j < records.size),
      entries[j].Matches cx records[lo + j].1 records[lo + j].2)
    (j synced : Nat) (hjLe : j ≤ n)
    (seenSpec : Std.HashSet Address)
    (hSeenSpec : ∀ (k : Nat) (hk : k < records.size), lo + j ≤ k → seenSpec.contains records[k].1 = false)
    (hNodup : ((records.toList.drop (lo + j)).map Prod.fst).Nodup)
    (slim full : State .anon) (out : Array (CDecl .anon))
    (hLazy : LazyStateRel (preKeysOf pre) out synced slim full) :
    SliceCommitRel (preKeysOf pre) records (lo + n)
      (readSpecFrom cx records (lo + j) (lo + n) seenSpec full out)
      (commitSliceEntries cx lits bl? ic (preKeysOf pre) (preHasIdOf pre) records lo entries n hn1 hn2
        j synced slim out) := by
  unfold commitSliceEntries
  by_cases hj : j < n
  · simp only [hj, ↓reduceDIte]
    have hidx : lo + j < records.size := by omega
    have hltStop : lo + j < lo + n := by omega
    unfold readSpecFrom
    simp only [hltStop, hidx, ↓reduceDIte]
    have hseen : seenSpec.contains records[lo + j].1 = false := hSeenSpec (lo + j) hidx (Nat.le_refl _)
    simp only [hseen, Bool.false_eq_true, ↓reduceIte]
    have hdropRec : records.toList.drop (lo + j) = records[lo + j] :: records.toList.drop (lo + j + 1) := by
      have hlen : lo + j < records.toList.length := by simpa using hidx
      rw [List.drop_eq_getElem_cons hlen]; rfl
    rw [hdropRec, List.map_cons, List.nodup_cons] at hNodup
    obtain ⟨hNotInTail, hNodup'⟩ := hNodup
    have hAdd1 : lo + (j + 1) = lo + j + 1 := by omega
    have hNodupNext : ((records.toList.drop (lo + (j + 1))).map Prod.fst).Nodup := by
      simpa [hAdd1] using hNodup'
    have hSeenSpec' : ∀ (k : Nat) (hk : k < records.size), lo + (j + 1) ≤ k →
        (seenSpec.insert records[lo + j].1).contains records[k].1 = false := by
      intro k hk hik
      rw [Std.HashSet.contains_insert, hSeenSpec k hk (by omega), Bool.or_false]
      apply beq_false_of_ne
      intro heq
      apply hNotInTail
      rw [heq]
      have hmem : records[k] ∈ records.toList.drop (lo + j + 1) := by
        have hk' : k - (lo + j + 1) < (records.toList.drop (lo + j + 1)).length := by simp; omega
        have hget : (records.toList.drop (lo + j + 1))[k - (lo + j + 1)] = records[k] := by
          simp only [List.getElem_drop]
          have hix : lo + j + 1 + (k - (lo + j + 1)) = k := by omega
          simp [hix]
        rw [← hget]
        exact List.getElem_mem hk'
      exact List.mem_map.mpr ⟨records[k], hmem, rfl⟩
    have hRel := hLazy.slimRel
    have hMatch := hSound j (by omega) hidx
    cases hv : entries[j]'(by omega) with
    | readyEmpty =>
      rw [hv] at hMatch
      have hrr : readRecord cx full records[lo + j].1 records[lo + j].2 = .ok { decls := #[] } := hMatch full
      rw [hrr]; dsimp only
      have hOutEmpty : out ++ #[] = out := Array.append_empty
      have hLazy' : LazyStateRel (preKeysOf pre) (out ++ #[]) synced slim (full.commit { decls := #[] }) := by
        have hC := hLazy.commit { decls := #[] }
        have hSlimEmpty : slimCommit (preKeysOf pre) (preHasIdOf pre) slim { decls := #[] } = slim := by
          unfold slimCommit; simp
        simpa [hSlimEmpty] using hC
      rw [hOutEmpty] at hLazy' ⊢
      have ih := commitSliceEntries_sound cx lits bl? ic pre records lo entries n hn1 hn2 hSound
        (j + 1) synced hj (seenSpec.insert records[lo + j].1) hSeenSpec' hNodupNext slim
        (full.commit { decls := #[] }) out hLazy'
      simpa [hAdd1] using ih
    | readyNoop d =>
      rw [hv] at hMatch
      have hrr : readRecord cx full records[lo + j].1 records[lo + j].2 = .ok { decls := #[d] } := hMatch.1 full
      rw [hrr]; dsimp only
      have hSlimEq : (if preHasIdOf pre = true then slimNote (preKeysOf pre) true slim d else slim) =
          slimNote (preKeysOf pre) (preHasIdOf pre) slim d := by
        cases hphi : preHasIdOf pre with
        | true => rfl
        | false => exact (slimNote_of_isNoopIdDecl (preKeysOf pre) slim hMatch.2).symm
      rw [hSlimEq]
      have hpush : out.push d = out ++ #[d] := by simp
      rw [hpush]
      have hLazy' : LazyStateRel (preKeysOf pre) (out ++ #[d]) synced
          (slimNote (preKeysOf pre) (preHasIdOf pre) slim d) (full.commit { decls := #[d] }) := by
        have hC := hLazy.commit { decls := #[d] }
        simpa [slimCommit] using hC
      have ih := commitSliceEntries_sound cx lits bl? ic pre records lo entries n hn1 hn2 hSound
        (j + 1) synced hj (seenSpec.insert records[lo + j].1) hSeenSpec' hNodupNext _ _ (out ++ #[d]) hLazy'
      simpa [hAdd1] using ih
    | readyDefnId d name height =>
      rw [hv] at hMatch
      have hrr : readRecord cx full records[lo + j].1 records[lo + j].2 = .ok { decls := #[d] } := hMatch.1 full
      rw [hrr]; dsimp only
      have hSlimEq : (if preHasIdOf pre = true then slimNote (preKeysOf pre) true slim d
            else { slim with heights := slim.heights.insert name height }) =
          slimNote (preKeysOf pre) (preHasIdOf pre) slim d := by
        cases hphi : preHasIdOf pre with
        | true => rfl
        | false => exact (slimNote_of_isDefnIdDecl (preKeysOf pre) slim hMatch.2).symm
      rw [hSlimEq]
      have hpush : out.push d = out ++ #[d] := by simp
      rw [hpush]
      have hLazy' : LazyStateRel (preKeysOf pre) (out ++ #[d]) synced
          (slimNote (preKeysOf pre) (preHasIdOf pre) slim d) (full.commit { decls := #[d] }) := by
        have hC := hLazy.commit { decls := #[d] }
        simpa [slimCommit] using hC
      have ih := commitSliceEntries_sound cx lits bl? ic pre records lo entries n hn1 hn2 hSound
        (j + 1) synced hj (seenSpec.insert records[lo + j].1) hSeenSpec' hNodupNext _ _ (out ++ #[d]) hLazy'
      simpa [hAdd1] using ih
    | defnFast cv v constRefs =>
      rw [hv] at hMatch
      have hrr := hMatch full
      rw [hrr]; dsimp only
      have hH : ∀ nm, slim.heights.getD nm 0 = full.heights.getD nm 0 :=
        fun nm => congrFun hRel.heights_getD nm
      simp only [hH]
      let h := constRefs.foldl (fun acc nm => Nat.max acc (full.heights.getD nm 0)) 0 + 1
      let decl := Ix.Kernel.Declaration.defnDecl cv v (.regular h)
      have hSlimEq : (if inPreKeys (preKeysOf pre) (preHasIdOf pre) cv.name then
            { slim with
              heights := slim.heights.insert cv.name h
              constTypes := slim.constTypes.insert cv.name (cv.levelParams, cv.type) }
          else { slim with heights := slim.heights.insert cv.name h }) =
          slimNote (preKeysOf pre) (preHasIdOf pre) slim decl := by
        rfl
      rw [hSlimEq]
      have hpush : out.push decl = out ++ #[decl] := by simp
      rw [hpush]
      have hLazy' : LazyStateRel (preKeysOf pre) (out ++ #[decl]) synced
          (slimNote (preKeysOf pre) (preHasIdOf pre) slim decl) (full.commit { decls := #[decl] }) := by
        have hC := hLazy.commit { decls := #[decl] }
        simpa [slimCommit] using hC
      have ih := commitSliceEntries_sound cx lits bl? ic pre records lo entries n hn1 hn2 hSound
        (j + 1) synced hj (seenSpec.insert records[lo + j].1) hSeenSpec' hNodupNext _ _ (out ++ #[decl]) hLazy'
      simpa [hAdd1] using ih
    | ready r =>
      rw [hv] at hMatch
      have hrr : readRecord cx full records[lo + j].1 records[lo + j].2 = r := hMatch full
      rw [hrr]
      cases r with
      | error e => rfl
      | ok rd =>
        dsimp only
        rw [appendDecls_eq]
        have ih := commitSliceEntries_sound cx lits bl? ic pre records lo entries n hn1 hn2 hSound
          (j + 1) synced hj (seenSpec.insert records[lo + j].1) hSeenSpec' hNodupNext _ _
          (out ++ rd.decls) (hLazy.commit rd)
        simpa [hAdd1] using ih
    | defn cv v kind safety =>
      rw [hv] at hMatch
      have hrr := hMatch full
      rw [hrr]
      have hLD : lowerDefinition (cx.hint (.member records[lo + j].1 0)) slim (slim.heights.getD · 0) cv v kind safety =
          lowerDefinition (cx.hint (.member records[lo + j].1 0)) full (full.heights.getD · 0) cv v kind safety := by
        rw [hRel.heights_getD, hRel.lowerDefinition_congr]
      dsimp only
      rw [hLD]
      cases hld : lowerDefinition (cx.hint (.member records[lo + j].1 0)) full (full.heights.getD · 0) cv v kind safety with
      | error e => rfl
      | ok dr =>
        rcases dr with ⟨decl, rwFlag⟩
        simp only [bind, Except.bind, pure, Except.pure]
        have hpush : out.push decl = out ++ #[decl] := by simp
        rw [hpush]
        have hLazy' : LazyStateRel (preKeysOf pre) (out ++ #[decl]) synced
            (slimNote (preKeysOf pre) (preHasIdOf pre) slim decl)
            (full.commit { decls := #[decl], projRewrites := if rwFlag then 1 else 0 }) := by
          have hC := hLazy.commit { decls := #[decl], projRewrites := if rwFlag then 1 else 0 }
          simpa [slimCommit] using hC
        have ih := commitSliceEntries_sound cx lits bl? ic pre records lo entries n hn1 hn2 hSound
          (j + 1) synced hj (seenSpec.insert records[lo + j].1) hSeenSpec' hNodupNext _ _ (out ++ #[decl]) hLazy'
        simpa [hAdd1] using ih
    | fallback =>
      dsimp only
      by_cases hInd : isIndBlock records[lo + j].2 = true
      · simp only [hInd, ↓reduceIte]
        have ⟨hFullSync, hLazySync⟩ := hLazy.sync records.size
        rw [readRecordWithAnon_eq (bl? := bl?), hFullSync.readRecord_congr cx records[lo + j].1 records[lo + j].2]
        cases hrr : readRecord cx full records[lo + j].1 records[lo + j].2 with
        | error e => rfl
        | ok rd =>
          dsimp only
          rw [appendDecls_eq]
          have ih := commitSliceEntries_sound cx lits bl? ic pre records lo entries n hn1 hn2 hSound
            (j + 1) out.size hj (seenSpec.insert records[lo + j].1) hSeenSpec' hNodupNext _ _
            (out ++ rd.decls) (hLazySync.commit rd)
          simpa [hAdd1] using ih
      · have hNotInd : isIndBlock records[lo + j].2 = false := Bool.eq_false_iff.mpr hInd
        simp only [hNotInd, Bool.false_eq_true, ↓reduceIte]
        rw [readRecordWithAnon_eq (bl? := bl?), hRel.readRecord_nonInd cx records[lo + j].1 records[lo + j].2 hNotInd]
        cases hrr : readRecord cx full records[lo + j].1 records[lo + j].2 with
        | error e => rfl
        | ok rd =>
          dsimp only
          rw [appendDecls_eq]
          have ih := commitSliceEntries_sound cx lits bl? ic pre records lo entries n hn1 hn2 hSound
            (j + 1) synced hj (seenSpec.insert records[lo + j].1) hSeenSpec' hNodupNext _ _
            (out ++ rd.decls) (hLazy.commit rd)
          simpa [hAdd1] using ih
  · have hjEq : j = n := by omega
    subst hjEq
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    unfold readSpecFrom
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨seenSpec, full, rfl, hSeenSpec, hNodup, hLazy⟩
termination_by n - j

/-- Does a pre-read entry guarantee it never consults `State.heights` during commit?
True for all `.ready*` entries and hinted (or non-`.defn`) `.defn` entries;
false only for `.defnFast` (unhinted defn) and `.fallback`. -/
@[inline] private def entryNoHeights (cx : Ctx .anon)
    (records : Array (Address × Ixon.Constant)) (lo j : Nat) : PreReadVal → Bool
  | .readyEmpty | .readyNoop _ | .readyDefnId _ _ _ | .ready _ => true
  | .defn _ _ kind _ =>
    match kind with
    | .defn =>
      if h : lo + j < records.size then (cx.hint (.member records[lo + j].1 0)).isSome
      else false
    | .thm | .opaq => true
  | .defnFast .. | .fallback => false

private def sliceNoHeightsGo (cx : Ctx .anon) (records : Array (Address × Ixon.Constant))
    (lo : Nat) (entries : Array PreReadVal) (j : Nat) : Bool :=
  if h : j < entries.size then
    if entryNoHeights cx records lo j entries[j] then
      sliceNoHeightsGo cx records lo entries (j + 1)
    else false
  else true
termination_by entries.size - j

private theorem sliceNoHeightsGo_sound (cx : Ctx .anon) (records : Array (Address × Ixon.Constant))
    (lo : Nat) (entries : Array PreReadVal) (j : Nat)
    (h : sliceNoHeightsGo cx records lo entries j = true) :
    ∀ (k : Nat) (hk : k < entries.size), j ≤ k → entryNoHeights cx records lo k entries[k] = true := by
  unfold sliceNoHeightsGo at h
  split at h
  · next hj =>
    split at h
    · next hCur =>
      have ih := sliceNoHeightsGo_sound cx records lo entries (j + 1) h
      intro k hk hjk
      by_cases hkj : k = j
      · subst hkj; exact hCur
      · exact ih k hk (by omega)
    · cases h
  · intro k hk hjk; omega
termination_by entries.size - j

private def SliceTailOk (cx : Ctx .anon) (records : Array (Address × Ixon.Constant))
    (slices : Array (PreReadSlice cx records)) (tailSi : Nat) : Prop :=
  ∀ (k : Nat) (hk : k < slices.size), tailSi ≤ k →
    slices[k].lo + slices[k].entries.size ≤ records.size ∧
    (∀ (j : Nat) (hj : j < slices[k].entries.size),
      entryNoHeights cx records slices[k].lo j slices[k].entries[j] = true) ∧
    (if hNext : k + 1 < slices.size then
       slices[k].lo + slices[k].entries.size = slices[k + 1].lo
     else
       slices[k].lo + slices[k].entries.size = records.size)

private def findNoHeightsTailSi (cx : Ctx .anon) (records : Array (Address × Ixon.Constant))
    (slices : Array (PreReadSlice cx records)) (si coveredLo : Nat) : Nat :=
  match si with
  | 0 => 0
  | si' + 1 =>
    if h : si' < slices.size then
      let s := slices[si']
      if s.lo + s.entries.size == coveredLo && sliceNoHeightsGo cx records s.lo s.entries 0 then
        findNoHeightsTailSi cx records slices si' s.lo
      else si' + 1
    else si' + 1

private theorem findNoHeightsTailSi_spec (cx : Ctx .anon) (records : Array (Address × Ixon.Constant))
    (slices : Array (PreReadSlice cx records)) (si coveredLo : Nat)
    (hSiLe : si ≤ slices.size) (hCovLe : coveredLo ≤ records.size)
    (hTail : SliceTailOk cx records slices si)
    (hCov : if h : si < slices.size then slices[si].lo = coveredLo else coveredLo = records.size) :
    let res := findNoHeightsTailSi cx records slices si coveredLo
    res ≤ slices.size ∧
    SliceTailOk cx records slices res ∧
    (res = 0 → (if h : 0 < slices.size then slices[0].lo = 0 else records.size = 0) → True) := by
  induction si generalizing coveredLo with
  | zero => exact ⟨Nat.zero_le _, hTail, fun _ _ => trivial⟩
  | succ si' ih =>
    unfold findNoHeightsTailSi
    have hlt : si' < slices.size := by omega
    simp only [hlt, ↓reduceDIte]
    by_cases hCond : (slices[si'].lo + slices[si'].entries.size == coveredLo &&
        sliceNoHeightsGo cx records slices[si'].lo slices[si'].entries 0) = true
    · simp only [hCond, ↓reduceIte]
      rw [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨hEnd, hNoH⟩
      have hTail' : SliceTailOk cx records slices si' := by
        intro k hk hge
        by_cases hEq : k = si'
        · subst hEq
          refine ⟨by omega, fun j hj => sliceNoHeightsGo_sound cx records _ _ 0 hNoH j hj (Nat.zero_le _), ?_⟩
          by_cases hNext : k + 1 < slices.size
          · simp only [hNext, ↓reduceDIte] at hCov ⊢
            omega
          · simp only [hNext, ↓reduceDIte] at hCov ⊢
            omega
        · exact hTail k hk (by omega)
      exact ih slices[si'].lo (by omega) (by omega) hTail' (by simp [hlt])
    · have hCondF : (slices[si'].lo + slices[si'].entries.size == coveredLo &&
          sliceNoHeightsGo cx records slices[si'].lo slices[si'].entries 0) = false :=
        Bool.eq_false_iff.mpr hCond
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hSiLe, hTail, fun h0 _ => by omega⟩

private def SliceCommitTailRel (preKeys : Std.HashSet (CName .anon))
    (records : Array (Address × Ixon.Constant)) (stop : Nat)
    (spec : Except (ReadError × Nat) (Std.HashSet Address × State .anon × Array (CDecl .anon))) :
    Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) → Prop
  | .error e => spec = .error e
  | .ok (slim', out') =>
    ∃ seen' full', spec = .ok (seen', full', out') ∧
      (∀ (k : Nat) (hk : k < records.size), stop ≤ k → seen'.contains records[k].1 = false) ∧
      ((records.toList.drop stop).map Prod.fst).Nodup ∧
      SlimStateRelTail preKeys slim' full'

/-- Height-free tail inner loop: skips ALL non-prelude `slim.heights.insert` calls
on `.readyDefnId`, `.ready`, and hinted `.defn` records past the last record that
reads `State.heights`. -/
private def commitSliceEntriesTail (cx : Ctx .anon)
    (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (records : Array (Address × Ixon.Constant))
    (lo : Nat) (entries : Array PreReadVal) (n : Nat)
    (hn1 : n ≤ entries.size) (hn2 : lo + n ≤ records.size)
    (j : Nat) (slim : State .anon) (out : Array (CDecl .anon)) :
    Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) :=
  if hj : j < n then
    match entries[j]'(by omega) with
    | .readyEmpty =>
      commitSliceEntriesTail cx preKeys preHasId records lo entries n hn1 hn2 (j + 1) slim out
    | .readyNoop d =>
      let slim := if preHasId then slimNoteTail preKeys true slim d else slim
      commitSliceEntriesTail cx preKeys preHasId records lo entries n hn1 hn2 (j + 1) slim (out.push d)
    | .readyDefnId d _ _ =>
      let slim := if preHasId then slimNoteTail preKeys true slim d else slim
      commitSliceEntriesTail cx preKeys preHasId records lo entries n hn1 hn2 (j + 1) slim (out.push d)
    | .ready (.ok rd) =>
      commitSliceEntriesTail cx preKeys preHasId records lo entries n hn1 hn2 (j + 1)
        (slimCommitTail preKeys preHasId slim rd) (appendDecls out rd.decls)
    | .ready (.error e) => .error (e, lo + j)
    | .defn cv v kind safety =>
      let a := (records[lo + j]'(by omega)).1
      match lowerDefinition (cx.hint (.member a 0)) slim (slim.heights.getD · 0) cv v kind safety with
      | .ok (decl, _) =>
        commitSliceEntriesTail cx preKeys preHasId records lo entries n hn1 hn2 (j + 1)
          (slimNoteTail preKeys preHasId slim decl) (out.push decl)
      | .error e => .error (e, lo + j)
    | .defnFast .. | .fallback => .error (.malformed "unreachable in height-free tail", lo + j)
  else .ok (slim, out)
termination_by n - j

private theorem commitSliceEntriesTail_sound (cx : Ctx .anon) (pre : State .anon)
    (records : Array (Address × Ixon.Constant))
    (lo : Nat) (entries : Array PreReadVal) (n : Nat)
    (hn1 : n ≤ entries.size) (hn2 : lo + n ≤ records.size)
    (hSound : ∀ (j : Nat) (hj : j < entries.size) (hidx : lo + j < records.size),
      entries[j].Matches cx records[lo + j].1 records[lo + j].2)
    (hNoH : ∀ (j : Nat) (hj : j < entries.size), entryNoHeights cx records lo j entries[j] = true)
    (j : Nat) (hjLe : j ≤ n)
    (seenSpec : Std.HashSet Address)
    (hSeenSpec : ∀ (k : Nat) (hk : k < records.size), lo + j ≤ k → seenSpec.contains records[k].1 = false)
    (hNodup : ((records.toList.drop (lo + j)).map Prod.fst).Nodup)
    (slim full : State .anon) (out : Array (CDecl .anon))
    (hRel : SlimStateRelTail (preKeysOf pre) slim full) :
    SliceCommitTailRel (preKeysOf pre) records (lo + n)
      (readSpecFrom cx records (lo + j) (lo + n) seenSpec full out)
      (commitSliceEntriesTail cx (preKeysOf pre) (preHasIdOf pre) records lo entries n hn1 hn2 j slim out) := by
  unfold commitSliceEntriesTail
  by_cases hj : j < n
  · simp only [hj, ↓reduceDIte]
    have hjEnt : j < entries.size := by omega
    have hidx : lo + j < records.size := by omega
    have hltStop : lo + j < lo + n := by omega
    unfold readSpecFrom
    simp only [hltStop, hidx, ↓reduceDIte]
    have hseen : seenSpec.contains records[lo + j].1 = false := hSeenSpec (lo + j) hidx (Nat.le_refl _)
    simp only [hseen, Bool.false_eq_true, ↓reduceIte]
    have hdropRec : records.toList.drop (lo + j) = records[lo + j] :: records.toList.drop (lo + j + 1) := by
      have hlen : lo + j < records.toList.length := by simpa using hidx
      rw [List.drop_eq_getElem_cons hlen]; rfl
    rw [hdropRec, List.map_cons, List.nodup_cons] at hNodup
    obtain ⟨hNotInTail, hNodup'⟩ := hNodup
    have hSeenSpec' : ∀ (k : Nat) (hk : k < records.size), lo + (j + 1) ≤ k →
        (seenSpec.insert records[lo + j].1).contains records[k].1 = false := by
      intro k hk hik
      rw [Std.HashSet.contains_insert, hSeenSpec k hk (by omega), Bool.or_false]
      apply beq_false_of_ne
      intro heq
      apply hNotInTail
      rw [heq]
      have hmem : records[k] ∈ records.toList.drop (lo + j + 1) := by
        have hk' : k - (lo + j + 1) < (records.toList.drop (lo + j + 1)).length := by simp; omega
        have hget : (records.toList.drop (lo + j + 1))[k - (lo + j + 1)] = records[k] := by
          simp only [List.getElem_drop]
          have hix : lo + j + 1 + (k - (lo + j + 1)) = k := by omega
          simp [hix]
        rw [← hget]
        exact List.getElem_mem hk'
      exact List.mem_map.mpr ⟨records[k], hmem, rfl⟩
    have hAdd1 : lo + j + 1 = lo + (j + 1) := by omega
    have hNodupNext : ((records.toList.drop (lo + (j + 1))).map Prod.fst).Nodup := hAdd1 ▸ hNodup'
    have hM := hSound j hjEnt hidx
    have hNH := hNoH j hjEnt
    cases hEnt : entries[j] with
    | readyEmpty =>
      rw [hEnt] at hM; dsimp only [PreReadVal.Matches] at hM
      rw [hM full]; dsimp only
      have hCommitEmpty : full.commit ({ decls := #[] } : Read .anon) = full := by
        unfold State.commit; simp
      have hAppEmpty : out ++ #[] = out := by simp
      rw [hCommitEmpty, hAppEmpty]
      have ih := commitSliceEntriesTail_sound cx pre records lo entries n hn1 hn2 hSound hNoH
        (j + 1) hj (seenSpec.insert records[lo + j].1) hSeenSpec' hNodupNext slim full out hRel
      simpa [hAdd1] using ih
    | readyNoop d =>
      rw [hEnt] at hM; dsimp only [PreReadVal.Matches] at hM
      rcases hM with ⟨hRd, hNoop⟩
      rw [hRd full]; dsimp only
      have hCommitEq : slimCommitTail (preKeysOf pre) (preHasIdOf pre) slim { decls := #[d] } =
          if preHasIdOf pre then slimNoteTail (preKeysOf pre) true slim d else slim := by
        unfold slimCommitTail
        simp only [List.isEmpty_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte, Array.size_singleton,
          ↓reduceDIte, Array.getElem_singleton]
        cases hPH : preHasIdOf pre with
        | true => rfl
        | false => exact slimNoteTail_of_isNoopIdDecl (preKeysOf pre) slim hNoop
      have hRel' : SlimStateRelTail (preKeysOf pre)
          (if preHasIdOf pre then slimNoteTail (preKeysOf pre) true slim d else slim)
          (full.commit { decls := #[d] }) := by
        rw [← hCommitEq]; exact hRel.commitTail { decls := #[d] }
      have hPushEq : out ++ #[d] = out.push d := by apply Array.ext'; simp
      rw [hPushEq]
      have ih := commitSliceEntriesTail_sound cx pre records lo entries n hn1 hn2 hSound hNoH
        (j + 1) hj (seenSpec.insert records[lo + j].1) hSeenSpec' hNodupNext _ _ (out.push d) hRel'
      simpa [hAdd1] using ih
    | readyDefnId d name height =>
      rw [hEnt] at hM; dsimp only [PreReadVal.Matches] at hM
      rcases hM with ⟨hRd, hDefn⟩
      rw [hRd full]; dsimp only
      have hCommitEq : slimCommitTail (preKeysOf pre) (preHasIdOf pre) slim { decls := #[d] } =
          if preHasIdOf pre then slimNoteTail (preKeysOf pre) true slim d else slim := by
        unfold slimCommitTail
        simp only [List.isEmpty_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte, Array.size_singleton,
          ↓reduceDIte, Array.getElem_singleton]
        cases hPH : preHasIdOf pre with
        | true => rfl
        | false => exact slimNoteTail_of_isDefnIdDecl (preKeysOf pre) slim hDefn
      have hRel' : SlimStateRelTail (preKeysOf pre)
          (if preHasIdOf pre then slimNoteTail (preKeysOf pre) true slim d else slim)
          (full.commit { decls := #[d] }) := by
        rw [← hCommitEq]; exact hRel.commitTail { decls := #[d] }
      have hPushEq : out ++ #[d] = out.push d := by apply Array.ext'; simp
      rw [hPushEq]
      have ih := commitSliceEntriesTail_sound cx pre records lo entries n hn1 hn2 hSound hNoH
        (j + 1) hj (seenSpec.insert records[lo + j].1) hSeenSpec' hNodupNext _ _ (out.push d) hRel'
      simpa [hAdd1] using ih
    | ready r =>
      rw [hEnt] at hM; dsimp only [PreReadVal.Matches] at hM
      rw [hM full]
      cases r with
      | error e => rfl
      | ok rd =>
        dsimp only
        rw [appendDecls_eq]
        have ih := commitSliceEntriesTail_sound cx pre records lo entries n hn1 hn2 hSound hNoH
          (j + 1) hj (seenSpec.insert records[lo + j].1) hSeenSpec' hNodupNext _ _
          (out ++ rd.decls) (hRel.commitTail rd)
        simpa [hAdd1] using ih
    | defn cv v kind safety =>
      rw [hEnt] at hM hNH; dsimp only [PreReadVal.Matches] at hM
      rw [hM full]
      have hNoHCond : kind ≠ .defn ∨ (cx.hint (.member records[lo + j].1 0)).isSome = true := by
        cases kind with
        | thm | opaq => exact Or.inl (by simp)
        | defn =>
          simp only [entryNoHeights, hidx, ↓reduceDIte] at hNH
          exact Or.inr hNH
      have hLowerEq := hRel.lowerDefinition_noHeight_congr (cx.hint (.member records[lo + j].1 0))
        (slim.heights.getD · 0) (full.heights.getD · 0) cv v kind safety hNoHCond
      rw [← hLowerEq]
      dsimp only [bind, Except.bind, pure, Except.pure]
      cases lowerDefinition (cx.hint (.member records[lo + j].1 0)) slim (slim.heights.getD · 0) cv v kind safety with
      | error e => rfl
      | ok pair =>
        rcases pair with ⟨decl, rwFlag⟩
        dsimp only
        have hCommitEq : slimCommitTail (preKeysOf pre) (preHasIdOf pre) slim
            { decls := #[decl], projRewrites := if rwFlag then 1 else 0 } =
            slimNoteTail (preKeysOf pre) (preHasIdOf pre) slim decl := by
          unfold slimCommitTail
          simp only [List.isEmpty_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte, Array.size_singleton,
            ↓reduceDIte, Array.getElem_singleton]
        have hRel' : SlimStateRelTail (preKeysOf pre)
            (slimNoteTail (preKeysOf pre) (preHasIdOf pre) slim decl)
            (full.commit { decls := #[decl], projRewrites := if rwFlag then 1 else 0 }) := by
          rw [← hCommitEq]; exact hRel.commitTail _
        have hPushEq : out ++ #[decl] = out.push decl := by apply Array.ext'; simp
        rw [hPushEq]
        have ih := commitSliceEntriesTail_sound cx pre records lo entries n hn1 hn2 hSound hNoH
          (j + 1) hj (seenSpec.insert records[lo + j].1) hSeenSpec' hNodupNext _ _ (out.push decl) hRel'
        simpa [hAdd1] using ih
    | defnFast _ _ _ => rw [hEnt] at hNH; simp [entryNoHeights] at hNH
    | fallback => rw [hEnt] at hNH; simp [entryNoHeights] at hNH
  · have hjEq : j = n := by omega
    subst hjEq
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    unfold readSpecFrom
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨seenSpec, full, rfl, hSeenSpec, hNodup, hRel⟩
termination_by n - j

private def commitSlicesTail (cx : Ctx .anon)
    (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (records : Array (Address × Ixon.Constant))
    (slices : Array (PreReadSlice cx records))
    (tailSi : Nat) (hTail : SliceTailOk cx records slices tailSi)
    (si : Nat) (hGe : tailSi ≤ si) (slim : State .anon) (out : Array (CDecl .anon)) :
    Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) :=
  if hsi : si < slices.size then
    let s := slices[si]
    have hBd : s.lo + s.entries.size ≤ records.size := (hTail si hsi hGe).1
    match commitSliceEntriesTail cx preKeys preHasId records s.lo s.entries s.entries.size
        (Nat.le_refl _) hBd 0 slim out with
    | .error e => .error e
    | .ok (slim', out') =>
      commitSlicesTail cx preKeys preHasId records slices tailSi hTail (si + 1) (by omega) slim' out'
  else .ok (slim, out)
termination_by slices.size - si

private theorem commitSlicesTail_sound (cx : Ctx .anon) (pre : State .anon)
    (records : Array (Address × Ixon.Constant))
    (slices : Array (PreReadSlice cx records))
    (tailSi : Nat) (hTail : SliceTailOk cx records slices tailSi)
    (si i : Nat) (hGe : tailSi ≤ si) (hi : i ≤ records.size)
    (hStart : if h : si < slices.size then slices[si].lo = i else i = records.size)
    (seenSpec : Std.HashSet Address)
    (hSeenSpec : ∀ (k : Nat) (hk : k < records.size), i ≤ k → seenSpec.contains records[k].1 = false)
    (hNodup : ((records.toList.drop i).map Prod.fst).Nodup)
    (slim full : State .anon) (out : Array (CDecl .anon))
    (hRel : SlimStateRelTail (preKeysOf pre) slim full) :
    SlimReadResult (preKeysOf pre)
      ((readSpecFrom cx records i records.size seenSpec full out).map (·.2))
      (commitSlicesTail cx (preKeysOf pre) (preHasIdOf pre) records slices tailSi hTail si hGe slim out) := by
  unfold commitSlicesTail
  by_cases hsi : si < slices.size
  · simp only [hsi, ↓reduceDIte] at hStart ⊢
    subst hStart
    let s := slices[si]
    have ⟨hBd, hNoH, hNext⟩ := hTail si hsi hGe
    have hSplit := readSpecFrom_split cx records s.lo (s.lo + s.entries.size) records.size
      (Nat.le_add_right _ _) hBd seenSpec full out
    have hSlice := commitSliceEntriesTail_sound cx pre records s.lo s.entries s.entries.size
      (Nat.le_refl _) hBd s.hSound hNoH 0 (Nat.zero_le _) seenSpec
      hSeenSpec hNodup slim full out hRel
    rw [Nat.add_zero] at hSlice
    cases hRun : commitSliceEntriesTail cx (preKeysOf pre) (preHasIdOf pre) records s.lo s.entries
        s.entries.size (Nat.le_refl _) hBd 0 slim out with
    | error e =>
      rw [hRun] at hSlice
      dsimp only [SliceCommitTailRel] at hSlice
      rw [hSplit, hSlice]; rfl
    | ok pair =>
      rcases pair with ⟨slim', out'⟩
      rw [hRun] at hSlice
      rcases hSlice with ⟨seen', full', hSpecOk, hSeen', hNodup', hRel'⟩
      rw [hSplit, hSpecOk]
      have hNext' : if h : si + 1 < slices.size then slices[si + 1].lo = s.lo + s.entries.size
          else s.lo + s.entries.size = records.size := by
        by_cases hn : si + 1 < slices.size
        · simp only [hn, ↓reduceDIte] at hNext ⊢; exact hNext.symm
        · simp only [hn, ↓reduceDIte] at hNext ⊢; exact hNext
      exact commitSlicesTail_sound cx pre records slices tailSi hTail (si + 1) (s.lo + s.entries.size)
        (by omega) hBd hNext' seen' hSeen' hNodup' slim' full' out' hRel'
  · simp only [hsi, ↓reduceDIte] at hStart ⊢
    subst hStart
    unfold readSpecFrom
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨full, rfl, hRel⟩
termination_by slices.size - si

/-- Zero-copy slice-walking slim commit loop (when record addresses are `Nodup`):
processes each sorted `PreReadSlice` in a tight inner loop (`commitSliceEntries`)
without per-record `advanceSlice`, `slices[si]` unpack, or `records[i]` unpack,
skips `constTypes`/`defValues` inserts for normal records, lazily syncs
`out[synced..out.size)` ONLY on `InModel.wants b = true` inductive blocks,
and switches to the height-free tail loop (`commitSlicesTail`) once `si ≥ tailSi`,
skipping all remaining non-prelude `slim.heights.insert` calls! -/
private def commitSlicesSlimNoSeen (cx : Ctx .anon) (lits : LitCache cx.blob)
    (bl? : Option (NonTrivBloom cx))
    (ic : InternCache .anon) (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (records : Array (Address × Ixon.Constant))
    (slices : Array (PreReadSlice cx records))
    (tailSi : Nat) (hTail : SliceTailOk cx records slices tailSi)
    (i si synced : Nat) (slim : State .anon) (out : Array (CDecl .anon)) :
    Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) :=
  if hlt : i < records.size then
    let si := advanceSlice slices i si
    if hsi : si < slices.size then
      let s := slices[si]
      if hlo : s.lo = i then
        if hge : tailSi ≤ si then
          commitSlicesTail cx preKeys preHasId records slices tailSi hTail si hge slim out
        else
        let n := Nat.min s.entries.size (records.size - i)
        if hnPos : 0 < n then
          have hn2 : s.lo + n ≤ records.size := by
            have hle : n ≤ records.size - i := Nat.min_le_right _ _
            omega
          match commitSliceEntries cx lits bl? ic preKeys preHasId records s.lo s.entries n
              (Nat.min_le_left _ _) hn2 0 synced slim out with
          | .error e => .error e
          | .ok (synced', slim', out') =>
            have _ : records.size - (i + n) < records.size - i := by omega
            commitSlicesSlimNoSeen cx lits bl? ic preKeys preHasId records slices tailSi hTail
              (i + n) (si + 1) synced' slim' out'
        else
          let (a, c) := records[i]
          if isIndBlock c then
            let slim := syncOutToState slim out synced records.size
            let synced := out.size
            match readRecordWithAnon cx lits ic slim a c bl? with
            | .ok rd =>
              commitSlicesSlimNoSeen cx lits bl? ic preKeys preHasId records slices tailSi hTail (i + 1) si synced
                (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
            | .error e => .error (e, i)
          else
            match readRecordWithAnon cx lits ic slim a c bl? with
            | .ok rd =>
              commitSlicesSlimNoSeen cx lits bl? ic preKeys preHasId records slices tailSi hTail (i + 1) si synced
                (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
            | .error e => .error (e, i)
      else
        let (a, c) := records[i]
        if isIndBlock c then
          let slim := syncOutToState slim out synced records.size
          let synced := out.size
          match readRecordWithAnon cx lits ic slim a c bl? with
          | .ok rd =>
            commitSlicesSlimNoSeen cx lits bl? ic preKeys preHasId records slices tailSi hTail (i + 1) si synced
              (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
          | .error e => .error (e, i)
        else
          match readRecordWithAnon cx lits ic slim a c bl? with
          | .ok rd =>
            commitSlicesSlimNoSeen cx lits bl? ic preKeys preHasId records slices tailSi hTail (i + 1) si synced
              (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
          | .error e => .error (e, i)
    else
      let (a, c) := records[i]
      if isIndBlock c then
        let slim := syncOutToState slim out synced records.size
        let synced := out.size
        match readRecordWithAnon cx lits ic slim a c bl? with
        | .ok rd =>
          commitSlicesSlimNoSeen cx lits bl? ic preKeys preHasId records slices tailSi hTail (i + 1) si synced
            (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
        | .error e => .error (e, i)
      else
        match readRecordWithAnon cx lits ic slim a c bl? with
        | .ok rd =>
          commitSlicesSlimNoSeen cx lits bl? ic preKeys preHasId records slices tailSi hTail (i + 1) si synced
            (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
        | .error e => .error (e, i)
  else
    .ok (slim, out)
termination_by records.size - i

private theorem commitSlicesSlimNoSeen_sound (cx : Ctx .anon) (lits : LitCache cx.blob)
    (bl? : Option (NonTrivBloom cx))
    (ic : InternCache .anon) (pre : State .anon)
    (records : Array (Address × Ixon.Constant))
    (slices : Array (PreReadSlice cx records))
    (tailSi : Nat) (hTail : SliceTailOk cx records slices tailSi)
    (i si synced : Nat) (_hi : i ≤ records.size)
    (seenSpec : Std.HashSet Address)
    (hSeenSpec : ∀ (k : Nat) (hk : k < records.size), i ≤ k → seenSpec.contains records[k].1 = false)
    (hNodup : ((records.toList.drop i).map Prod.fst).Nodup)
    (slim full : State .anon) (out : Array (CDecl .anon))
    (hLazy : LazyStateRel (preKeysOf pre) out synced slim full) :
    SlimReadResult (preKeysOf pre)
      ((readSpecFrom cx records i records.size seenSpec full out).map (·.2))
      (commitSlicesSlimNoSeen cx lits bl? ic (preKeysOf pre) (preHasIdOf pre) records slices tailSi hTail i si synced slim out) := by
  unfold commitSlicesSlimNoSeen
  by_cases hlt : i < records.size
  · simp only [hlt, ↓reduceDIte]
    have hSingle : ∀ (siNext : Nat),
        SlimReadResult (preKeysOf pre)
          ((readSpecFrom cx records i records.size seenSpec full out).map (·.2))
          (if isIndBlock records[i].2 then
            match readRecordWithAnon cx lits ic (syncOutToState slim out synced records.size) records[i].1 records[i].2 bl? with
            | .ok rd =>
              commitSlicesSlimNoSeen cx lits bl? ic (preKeysOf pre) (preHasIdOf pre) records slices tailSi hTail (i + 1) siNext out.size
                (slimCommit (preKeysOf pre) (preHasIdOf pre) (syncOutToState slim out synced records.size) rd) (appendDecls out rd.decls)
            | .error e => .error (e, i)
          else
            match readRecordWithAnon cx lits ic slim records[i].1 records[i].2 bl? with
            | .ok rd =>
              commitSlicesSlimNoSeen cx lits bl? ic (preKeysOf pre) (preHasIdOf pre) records slices tailSi hTail (i + 1) siNext synced
                (slimCommit (preKeysOf pre) (preHasIdOf pre) slim rd) (appendDecls out rd.decls)
            | .error e => .error (e, i)) := by
      intro siNext
      unfold readSpecFrom
      simp only [hlt, ↓reduceDIte]
      have hseen : seenSpec.contains records[i].1 = false := hSeenSpec i hlt (Nat.le_refl _)
      simp only [hseen, Bool.false_eq_true, ↓reduceIte]
      have hdropRec : records.toList.drop i = records[i] :: records.toList.drop (i + 1) := by
        have hlen : i < records.toList.length := by simpa using hlt
        rw [List.drop_eq_getElem_cons hlen]; rfl
      rw [hdropRec, List.map_cons, List.nodup_cons] at hNodup
      obtain ⟨hNotInTail, hNodup'⟩ := hNodup
      have hSeenSpec' : ∀ (k : Nat) (hk : k < records.size), i + 1 ≤ k →
          (seenSpec.insert records[i].1).contains records[k].1 = false := by
        intro k hk hik
        rw [Std.HashSet.contains_insert, hSeenSpec k hk (by omega), Bool.or_false]
        apply beq_false_of_ne
        intro heq
        apply hNotInTail
        rw [heq]
        have hmem : records[k] ∈ records.toList.drop (i + 1) := by
          have hk' : k - (i + 1) < (records.toList.drop (i + 1)).length := by simp; omega
          have hget : (records.toList.drop (i + 1))[k - (i + 1)] = records[k] := by
            simp only [List.getElem_drop]
            have hix : i + 1 + (k - (i + 1)) = k := by omega
            simp [hix]
          rw [← hget]
          exact List.getElem_mem hk'
        exact List.mem_map.mpr ⟨records[k], hmem, rfl⟩
      by_cases hInd : isIndBlock records[i].2 = true
      · simp only [hInd, ↓reduceIte]
        have ⟨hFullSync, hLazySync⟩ := hLazy.sync records.size
        rw [readRecordWithAnon_eq (bl? := bl?), hFullSync.readRecord_congr cx records[i].1 records[i].2]
        cases hrr : readRecord cx full records[i].1 records[i].2 with
        | error e => rfl
        | ok rd =>
          dsimp only
          rw [appendDecls_eq]
          exact commitSlicesSlimNoSeen_sound cx lits bl? ic pre records slices tailSi hTail (i + 1) siNext out.size hlt
            (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd.decls) (hLazySync.commit rd)
      · have hNotInd : isIndBlock records[i].2 = false := Bool.eq_false_iff.mpr hInd
        simp only [hNotInd, Bool.false_eq_true, ↓reduceIte]
        rw [readRecordWithAnon_eq (bl? := bl?), hLazy.slimRel.readRecord_nonInd cx records[i].1 records[i].2 hNotInd]
        cases hrr : readRecord cx full records[i].1 records[i].2 with
        | error e => rfl
        | ok rd =>
          dsimp only
          rw [appendDecls_eq]
          exact commitSlicesSlimNoSeen_sound cx lits bl? ic pre records slices tailSi hTail (i + 1) siNext synced hlt
            (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd.decls) (hLazy.commit rd)
    let si' := advanceSlice slices i si
    by_cases hsi : si' < slices.size
    · have hsi0 : advanceSlice slices i si < slices.size := hsi
      simp only [hsi0, ↓reduceDIte]
      let s := slices[si']
      by_cases hlo : s.lo = i
      · have hlo0 : (slices[advanceSlice slices i si]'hsi0).lo = i := hlo
        simp only [hlo0, ↓reduceDIte]
        by_cases hge : tailSi ≤ si'
        · have hge0 : tailSi ≤ advanceSlice slices i si := hge
          simp only [hge0, ↓reduceDIte]
          exact commitSlicesTail_sound cx pre records slices tailSi hTail si' i hge (by omega)
            (by simp only [hsi, ↓reduceDIte]; exact hlo) seenSpec hSeenSpec hNodup slim full out hLazy.slimRel.toTail
        · have hge0 : ¬ (tailSi ≤ advanceSlice slices i si) := hge
          simp only [hge0, ↓reduceDIte]
          let n := Nat.min s.entries.size (records.size - i)
          by_cases hnPos : 0 < n
          · have hnPos0 : 0 < Nat.min (slices[advanceSlice slices i si]'hsi0).entries.size (records.size - i) := hnPos
            simp only [hnPos0, ↓reduceDIte]
            have hle : n ≤ records.size - i := Nat.min_le_right _ _
            have hn2 : i + n ≤ records.size := by omega
            have hSoundI : ∀ (j : Nat) (hj : j < s.entries.size) (hk : i + j < records.size),
                s.entries[j].Matches cx records[i + j].1 records[i + j].2 := by
              simpa [hlo] using s.hSound
            have hSplit := readSpecFrom_split cx records i (i + n) records.size (by omega) (by omega) seenSpec full out
            have hSlice := commitSliceEntries_sound cx lits bl? ic pre records i s.entries n
              (Nat.min_le_left _ _) hn2 hSoundI 0 synced (Nat.zero_le _) seenSpec
              hSeenSpec hNodup slim full out hLazy
            rw [Nat.add_zero] at hSlice
            cases hRun : commitSliceEntries cx lits bl? ic (preKeysOf pre) (preHasIdOf pre) records i s.entries n
                (Nat.min_le_left _ _) hn2 0 synced slim out with
            | error e =>
              rw [hRun] at hSlice
              dsimp only [SliceCommitRel] at hSlice
              rw [hSplit, hSlice]; rfl
            | ok tup =>
              rcases tup with ⟨synced', slim', out'⟩
              rw [hRun] at hSlice
              rcases hSlice with ⟨seen', full', hSpecOk, hSeen', hNodup', hLazy'⟩
              rw [hSplit, hSpecOk]
              exact commitSlicesSlimNoSeen_sound cx lits bl? ic pre records slices tailSi hTail (i + n) (si' + 1) synced'
                (by omega) seen' hSeen' hNodup' slim' full' out' hLazy'
          · have hnPos0 : ¬ (0 < Nat.min (slices[advanceSlice slices i si]'hsi0).entries.size (records.size - i)) := hnPos
            simp only [hnPos0, ↓reduceDIte]
            exact hSingle si'
      · have hlo0 : ¬ ((slices[advanceSlice slices i si]'hsi0).lo = i) := hlo
        simp only [hlo0, ↓reduceDIte]
        exact hSingle si'
    · have hsi0 : ¬ (advanceSlice slices i si < slices.size) := hsi
      simp only [hsi0, ↓reduceDIte]
      exact hSingle si'
  · simp only [hlt, ↓reduceDIte]
    unfold readSpecFrom
    simp only [hlt, ↓reduceDIte]
    exact ⟨full, rfl, hLazy.slimRel.toTail⟩
termination_by records.size - i

private theorem commitSlicesSlimNoSeen_zero_sound (cx : Ctx .anon) (lits : LitCache cx.blob)
    (bl? : Option (NonTrivBloom cx))
    (ic : InternCache .anon) (pre : State .anon)
    (records : Array (Address × Ixon.Constant))
    (slices : Array (PreReadSlice cx records))
    (tailSi : Nat) (hTail : SliceTailOk cx records slices tailSi)
    (hNodup : (records.toList.map Prod.fst).Nodup) :
    SlimReadResult (preKeysOf pre) (readRecords cx pre records)
      (commitSlicesSlimNoSeen cx lits bl? ic (preKeysOf pre) (preHasIdOf pre) records slices tailSi hTail 0 0 0
        (slimInitState pre records.size) (Array.emptyWithCapacity (records.size + records.size / 4 + 64))) := by
  have hOut : (Array.emptyWithCapacity (records.size + records.size / 4 + 64) : Array (CDecl .anon)) = #[] := rfl
  rw [hOut]
  have h := commitSlicesSlimNoSeen_sound cx lits bl? ic pre records slices tailSi hTail 0 0 0 (Nat.zero_le _) {}
    (fun _ _ _ => by simp) (by simpa using hNodup) (slimInitState pre records.size) pre #[]
    (LazyStateRel.init pre records.size)
  rw [readSpecFrom_eq_forIn cx records 0 (Nat.zero_le _) {} pre #[]] at h
  have hSpec :
      (do
        let mut seen := ({} : Std.HashSet Address)
        let mut st := pre
        let mut out := (#[] : Array (CDecl .anon))
        for ((a, c), idx) in (records.zipIdx.toList.drop 0) do
          if seen.contains a then throw (.malformed s!"duplicate record address {a}", idx)
          seen := seen.insert a
          match readRecord cx st a c with
          | .ok r =>
            st := st.commit r
            out := out ++ r.decls
          | .error e => throw (e, idx)
        return (st, out)) = readRecords cx pre records := by
    unfold readRecords
    simp only [List.drop_zero, Array.forIn_toList]
    congr 1; congr 1; funext x __s
    by_cases hs : __s.1.contains x.1.1
    · simp [hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases readRecord cx __s.2.1 x.1.1 x.1.2 <;> rfl
  rw [hSpec] at h
  exact h

private theorem commitSlicesTail_zero_sound (cx : Ctx .anon) (pre : State .anon)
    (records : Array (Address × Ixon.Constant))
    (slices : Array (PreReadSlice cx records))
    (hTail : SliceTailOk cx records slices 0)
    (hStart : if h : 0 < slices.size then slices[0].lo = 0 else records.size = 0)
    (hNodup : (records.toList.map Prod.fst).Nodup) :
    SlimReadResult (preKeysOf pre) (readRecords cx pre records)
      (commitSlicesTail cx (preKeysOf pre) (preHasIdOf pre) records slices 0 hTail 0 (Nat.le_refl _)
        (slimInitStateNoHeights pre) (Array.emptyWithCapacity (records.size + records.size / 4 + 64))) := by
  have hOut : (Array.emptyWithCapacity (records.size + records.size / 4 + 64) : Array (CDecl .anon)) = #[] := rfl
  rw [hOut]
  have hStart' : if h : 0 < slices.size then slices[0].lo = 0 else 0 = records.size := by
    by_cases h0 : 0 < slices.size
    · simp only [h0, ↓reduceDIte] at hStart ⊢; exact hStart
    · simp only [h0, ↓reduceDIte] at hStart ⊢; exact hStart.symm
  have h := commitSlicesTail_sound cx pre records slices 0 hTail 0 0 (Nat.le_refl _) (Nat.zero_le _)
    hStart' {} (fun _ _ _ => by simp) (by simpa using hNodup)
    (slimInitStateNoHeights pre) pre #[] (slimInitStateNoHeights_rel pre)
  rw [readSpecFrom_eq_forIn cx records 0 (Nat.zero_le _) {} pre #[]] at h
  have hSpec :
      (do
        let mut seen := ({} : Std.HashSet Address)
        let mut st := pre
        let mut out := (#[] : Array (CDecl .anon))
        for ((a, c), idx) in (records.zipIdx.toList.drop 0) do
          if seen.contains a then throw (.malformed s!"duplicate record address {a}", idx)
          seen := seen.insert a
          match readRecord cx st a c with
          | .ok r =>
            st := st.commit r
            out := out ++ r.decls
          | .error e => throw (e, idx)
        return (st, out)) = readRecords cx pre records := by
    unfold readRecords
    simp only [List.drop_zero, Array.forIn_toList]
    congr 1; congr 1; funext x __s
    by_cases hs : __s.1.contains x.1.1
    · simp [hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases readRecord cx __s.2.1 x.1.1 x.1.2 <;> rfl
  rw [hSpec] at h
  exact h

/-- 1T sequential slim reader (with pre-built `LitCache`, `InternCache`, zero
`seen` HashSet, `slimCommit`, and lazy `syncOutToState` for `InModel.wants b = true`
blocks): zero fallback to uncached `readRecords`. -/
private def readRecordsSlimSeqNoSeen (cx : Ctx .anon) (lits : LitCache cx.blob)
    (bl? : Option (NonTrivBloom cx))
    (ic : InternCache .anon) (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (records : Array (Address × Ixon.Constant))
    (i synced : Nat) (slim : State .anon) (out : Array (CDecl .anon)) :
    Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) :=
  if hlt : i < records.size then
    let (a, c) := records[i]
    if isIndBlock c then
      match readRecordWithAnon cx lits ic {} a c bl? with
      | .ok rd =>
        match rd.blocks with
        | (_, b) :: _ =>
          if Ix.Kernel.Frontend.InModel.wants b == false then
            readRecordsSlimSeqNoSeen cx lits bl? ic preKeys preHasId records (i + 1) synced
              (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
          else
            let slim := syncOutToState slim out synced records.size
            let synced := out.size
            match readRecordWithAnon cx lits ic slim a c bl? with
            | .ok rd =>
              readRecordsSlimSeqNoSeen cx lits bl? ic preKeys preHasId records (i + 1) synced
                (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
            | .error e => .error (e, i)
        | [] =>
          let slim := syncOutToState slim out synced records.size
          let synced := out.size
          match readRecordWithAnon cx lits ic slim a c bl? with
          | .ok rd =>
            readRecordsSlimSeqNoSeen cx lits bl? ic preKeys preHasId records (i + 1) synced
              (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
          | .error e => .error (e, i)
      | .error _ =>
        let slim := syncOutToState slim out synced records.size
        let synced := out.size
        match readRecordWithAnon cx lits ic slim a c bl? with
        | .ok rd =>
          readRecordsSlimSeqNoSeen cx lits bl? ic preKeys preHasId records (i + 1) synced
            (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
        | .error e => .error (e, i)
    else
      match readRecordWithAnon cx lits ic slim a c bl? with
      | .ok rd =>
        readRecordsSlimSeqNoSeen cx lits bl? ic preKeys preHasId records (i + 1) synced
          (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
      | .error e => .error (e, i)
  else
    .ok (slim, out)
termination_by records.size - i

private theorem readRecordsSlimSeqNoSeen_sound (cx : Ctx .anon) (lits : LitCache cx.blob)
    (bl? : Option (NonTrivBloom cx))
    (ic : InternCache .anon) (pre : State .anon)
    (records : Array (Address × Ixon.Constant))
    (i synced : Nat) (hi : i ≤ records.size)
    (seenSpec : Std.HashSet Address)
    (hSeenSpec : ∀ (k : Nat) (hk : k < records.size), i ≤ k → seenSpec.contains records[k].1 = false)
    (hNodup : ((records.toList.drop i).map Prod.fst).Nodup)
    (slim full : State .anon) (out : Array (CDecl .anon))
    (hLazy : LazyStateRel (preKeysOf pre) out synced slim full) :
    SlimReadResult (preKeysOf pre)
      (do
        let mut seen := seenSpec
        let mut st := full
        let mut out := out
        for ((a, c), idx) in (records.zipIdx.toList.drop i) do
          if seen.contains a then throw (.malformed s!"duplicate record address {a}", idx)
          seen := seen.insert a
          match readRecord cx st a c with
          | .ok r =>
            st := st.commit r
            out := out ++ r.decls
          | .error e => throw (e, idx)
        return (st, out))
      (readRecordsSlimSeqNoSeen cx lits bl? ic (preKeysOf pre) (preHasIdOf pre) records i synced slim out) := by
  unfold readRecordsSlimSeqNoSeen
  by_cases hlt : i < records.size
  · simp only [hlt, ↓reduceDIte]
    have hdrop : records.zipIdx.toList.drop i =
        ((records[i].1, records[i].2), i) :: records.zipIdx.toList.drop (i + 1) := by
      have hlen : i < records.zipIdx.toList.length := by simp [hlt]
      rw [List.drop_eq_getElem_cons hlen]; simp
    rw [hdrop, List.forIn_cons]
    have hseen : seenSpec.contains records[i].1 = false := hSeenSpec i hlt (Nat.le_refl _)
    simp only [hseen, Bool.false_eq_true, ↓reduceIte]
    have hdropRec : records.toList.drop i = records[i] :: records.toList.drop (i + 1) := by
      have hlen : i < records.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hlen]; rfl
    rw [hdropRec, List.map_cons, List.nodup_cons] at hNodup
    obtain ⟨hNotInTail, hNodup'⟩ := hNodup
    have hSeenSpec' : ∀ (k : Nat) (hk : k < records.size), i + 1 ≤ k →
        (seenSpec.insert records[i].1).contains records[k].1 = false := by
      intro k hk hik
      rw [Std.HashSet.contains_insert, hSeenSpec k hk (by omega), Bool.or_false]
      apply beq_false_of_ne
      intro heq
      apply hNotInTail
      rw [heq]
      have hmem : records[k] ∈ records.toList.drop (i + 1) := by
        have hk' : k - (i + 1) < (records.toList.drop (i + 1)).length := by simp; omega
        have hget : (records.toList.drop (i + 1))[k - (i + 1)] = records[k] := by
          simp only [List.getElem_drop]
          have hidx : i + 1 + (k - (i + 1)) = k := by omega
          simp [hidx]
        rw [← hget]
        exact List.getElem_mem hk'
      exact List.mem_map.mpr ⟨records[k], hmem, rfl⟩
    have hRel := hLazy.slimRel
    have ⟨hFullSync, hLazySync⟩ := hLazy.sync records.size
    have hSyncRead :
        readRecordWithAnon cx lits ic (syncOutToState slim out synced records.size)
          records[i].1 records[i].2 bl? = readRecord cx full records[i].1 records[i].2 := by
      rw [readRecordWithAnon_eq (bl? := bl?), hFullSync.readRecord_congr]
    by_cases hInd : isIndBlock records[i].2 = true
    · simp only [hInd, ↓reduceIte]
      cases hres : readRecordWithAnon cx lits ic {} records[i].1 records[i].2 bl? with
      | error _ =>
        dsimp only
        rw [hSyncRead]
        cases readRecord cx full records[i].1 records[i].2 with
        | error _ => rfl
        | ok rd =>
          dsimp only; rw [appendDecls_eq]
          exact readRecordsSlimSeqNoSeen_sound cx lits bl? ic pre records (i + 1) out.size hlt
            (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd.decls) (hLazySync.commit rd)
      | ok rd =>
        dsimp only
        cases hbl : rd.blocks with
        | nil =>
          dsimp only
          rw [hSyncRead]
          cases readRecord cx full records[i].1 records[i].2 with
          | error _ => rfl
          | ok rd' =>
            dsimp only; rw [appendDecls_eq]
            exact readRecordsSlimSeqNoSeen_sound cx lits bl? ic pre records (i + 1) out.size hlt
              (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd'.decls) (hLazySync.commit rd')
        | cons nb rest =>
          rcases nb with ⟨n, b⟩
          dsimp only
          by_cases hw : (Ix.Kernel.Frontend.InModel.wants b == false) = true
          · simp only [hw, ↓reduceIte]
            rw [readRecordWithAnon_eq (bl? := bl?)] at hres
            have hcInfo : ∃ ms, records[i].2.info = .muts ms ∧ ms.any (fun | .indc _ => true | _ => false) = true := by
              unfold isIndBlock at hInd
              cases hc : records[i].2.info <;> simp only [hc] at hInd
              · cases hInd
              · cases hInd
              · cases hInd
              · cases hInd
              · cases hInd
              · cases hInd
              · cases hInd
              · cases hInd
              · rename_i ms
                exact ⟨ms, rfl, hInd⟩
            rcases hcInfo with ⟨ms, hc, hmsInd⟩
            have hFullRead : readRecord cx full records[i].1 records[i].2 = .ok rd :=
              readRecord_ind_wants_false cx records[i].1 records[i].2 ms hc hmsInd {} full rd hres
                ⟨(n, b), rest, hbl, eq_of_beq hw⟩
            rw [hFullRead, appendDecls_eq]
            exact readRecordsSlimSeqNoSeen_sound cx lits bl? ic pre records (i + 1) synced hlt
              (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd.decls) (hLazy.commit rd)
          · have hwF : (Ix.Kernel.Frontend.InModel.wants b == false) = false := Bool.eq_false_iff.mpr hw
            simp only [hwF, Bool.false_eq_true, ↓reduceIte]
            rw [hSyncRead]
            cases readRecord cx full records[i].1 records[i].2 with
            | error _ => rfl
            | ok rd' =>
              dsimp only; rw [appendDecls_eq]
              exact readRecordsSlimSeqNoSeen_sound cx lits bl? ic pre records (i + 1) out.size hlt
                (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd'.decls) (hLazySync.commit rd')
    · have hNotInd : isIndBlock records[i].2 = false := Bool.eq_false_iff.mpr hInd
      simp only [hNotInd, Bool.false_eq_true, ↓reduceIte]
      rw [readRecordWithAnon_eq (bl? := bl?), hRel.readRecord_nonInd cx records[i].1 records[i].2 hNotInd]
      cases hrr : readRecord cx full records[i].1 records[i].2 with
      | error e => rfl
      | ok rd =>
        dsimp only
        rw [appendDecls_eq]
        exact readRecordsSlimSeqNoSeen_sound cx lits bl? ic pre records (i + 1) synced hlt
          (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd.decls) (hLazy.commit rd)
  · simp only [hlt, ↓reduceDIte]
    have hdrop : records.zipIdx.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop]
    exact ⟨full, rfl, hLazy.slimRel.toTail⟩
termination_by records.size - i

private theorem readRecordsSlimSeqNoSeen_zero_sound (cx : Ctx .anon) (lits : LitCache cx.blob)
    (bl? : Option (NonTrivBloom cx))
    (ic : InternCache .anon) (pre : State .anon)
    (records : Array (Address × Ixon.Constant))
    (hNodup : (records.toList.map Prod.fst).Nodup) :
    SlimReadResult (preKeysOf pre) (readRecords cx pre records)
      (readRecordsSlimSeqNoSeen cx lits bl? ic (preKeysOf pre) (preHasIdOf pre) records 0 0
        (slimInitState pre records.size) (Array.emptyWithCapacity (records.size + records.size / 4 + 64))) := by
  have hOut : (Array.emptyWithCapacity (records.size + records.size / 4 + 64) : Array (CDecl .anon)) = #[] := rfl
  rw [hOut]
  have h := readRecordsSlimSeqNoSeen_sound cx lits bl? ic pre records 0 0 (Nat.zero_le _) {}
    (fun _ _ _ => by simp) (by simpa using hNodup) (slimInitState pre records.size) pre #[]
    (LazyStateRel.init pre records.size)
  have hSpec :
      (do
        let mut seen := ({} : Std.HashSet Address)
        let mut st := pre
        let mut out := (#[] : Array (CDecl .anon))
        for ((a, c), idx) in (records.zipIdx.toList.drop 0) do
          if seen.contains a then throw (.malformed s!"duplicate record address {a}", idx)
          seen := seen.insert a
          match readRecord cx st a c with
          | .ok r =>
            st := st.commit r
            out := out ++ r.decls
          | .error e => throw (e, idx)
        return (st, out)) = readRecords cx pre records := by
    unfold readRecords
    simp only [List.drop_zero, Array.forIn_toList]
    congr 1; congr 1; funext x __s
    by_cases hs : __s.1.contains x.1.1
    · simp [hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases readRecord cx __s.2.1 x.1.1 x.1.2 <;> rfl
  rw [hSpec] at h
  exact h

private def mkFullSlimRes (pre : State .anon)
    (res : Except (ReadError × Nat) (State .anon × Array (CDecl .anon))) :
    { r : Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) //
      SlimReadResult (preKeysOf pre) res r } :=
  ⟨res, by cases res with | error _ => rfl | ok p => exact ⟨p.1, rfl, (SlimStateRel.refl _ p.1).toTail⟩⟩

private def tailBlockerKind (cx : Ctx .anon) (records : Array (Address × Ixon.Constant))
    (slices : Array (PreReadSlice cx records)) (tailSi : Nat) : String :=
  if tailSi == 0 then "none"
  else if h : tailSi - 1 < slices.size then
    let s := slices[tailSi - 1]
    let expectedEnd := if hN : tailSi < slices.size then slices[tailSi].lo else records.size
    if s.lo + s.entries.size != expectedEnd then
      s!"gap({s.lo}+{s.entries.size}!={expectedEnd})"
    else
      Id.run do
        let mut kind := "other"
        for j in [0:s.entries.size] do
          if hj : j < s.entries.size then
            let e := s.entries[j]
            if !entryNoHeights cx records s.lo j e then
              let idx := s.lo + j
              kind := match e with
                | .fallback =>
                  if hR : idx < records.size then
                    if isIndBlock records[idx].2 then s!"indFallback@{idx}"
                    else
                      match records[idx].2.info with
                      | .muts _ => s!"mutFallback@{idx}"
                      | _ => s!"fallback@{idx}"
                  else s!"fallback@{idx}"
                | .defnFast .. => s!"defnFast@{idx}"
                | .defn .. => s!"unhintedDefn@{idx}"
                | _ => s!"other@{idx}"
        return kind
  else "oob"

private def countSliceFallbacks (cx : Ctx .anon) (records : Array (Address × Ixon.Constant))
    (slices : Array (PreReadSlice cx records)) : Nat × Nat := Id.run do
  let mut nInd := 0
  let mut nOther := 0
  for s in slices do
    for j in [0:s.entries.size] do
      if hj : j < s.entries.size then
        match s.entries[j] with
        | .fallback =>
          let idx := s.lo + j
          if hR : idx < records.size then
            if isIndBlock records[idx].2 then nInd := nInd + 1
            else nOther := nOther + 1
          else nOther := nOther + 1
        | _ => pure ()
  return (nInd, nOther)

/-- Parallel/1T slim `readRecords` using a pre-built persistent `LitCache`,
zero-copy slice-walking commit, and lazy `syncOutToState` (zero fallback to
serial `readRecords`, even when `InModel.wants b = true` inductive blocks occur). -/
private def readRecordsSlimParIO (cx : Ctx .anon) (lits : LitCache cx.blob) (pre : State .anon)
    (records : Array (Address × Ixon.Constant)) (workers : Nat) (persist : Bool)
    (phaseLog : Bool := false)
    (hNodup? : Option (PLift (records.toList.map Prod.fst).Nodup) := none)
    (bl? : Option (NonTrivBloom cx) := none)
    (alreadyPersistent : Bool := false) :
    IO ({ res : Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) //
      SlimReadResult (preKeysOf pre) (readRecords cx pre records) res } × Array KeepItem) := do
  let maxTasks := Nat.max 1 workers
  let ic := InternCache.seedRoles .anon
  if maxTasks == 1 || records.size ≤ 256 then
    match hNodup? with
    | some ⟨hnd⟩ =>
      let preKeys := preKeysOf pre
      let preHasId := preHasIdOf pre
      let slimInit := slimInitState pre records.size
      let res := readRecordsSlimSeqNoSeen cx lits bl? ic preKeys preHasId records 0 0
        slimInit (Array.emptyWithCapacity (records.size + records.size / 4 + 64))
      let keep : Array KeepItem :=
        if records.size > 4096 then
          match res with
          | .ok (slimSt, _) => #[.state slimSt]
          | .error _ => #[]
        else #[]
      return (⟨res, readRecordsSlimSeqNoSeen_zero_sound cx lits bl? ic pre records hnd⟩, keep)
    | none =>
      return (mkFullSlimRes pre (readRecords cx pre records), #[])
  let t0 ← IO.monoMsNow
  if persist then
    if !alreadyPersistent then
      markPersistentAny cx
      markPersistentAny lits
      markPersistentAny records
    markPersistentAny bl?
    markPersistentAny ic
  let t1 ← IO.monoMsNow
  let nextRef ← IO.mkRef 0
  let targetChunks := maxTasks * 16
  let chunkSize := Nat.max 32 (Nat.min 64 ((records.size + targetChunks - 1) / targetChunks))
  let fuel := (records.size + chunkSize - 1) / chunkSize + 2
  let mut tasks := Array.emptyWithCapacity maxTasks
  for _ in [0:maxTasks] do
    let t ← IO.asTask (prio := .default) do
      let tw0 ← IO.monoMsNow
      let arr ← preReadWorkerLoopFastIO cx lits bl? ic records chunkSize nextRef persist fuel #[]
      pure (arr, tw0, (← IO.monoMsNow) - tw0)
    tasks := tasks.push t
  let tSpawn ← IO.monoMsNow
  let mut slices : Array (PreReadSlice cx records) := Array.emptyWithCapacity (targetChunks + 4)
  let mut minW := 1000000000
  let mut maxW := 0
  let mut maxStartDelay := 0
  for t in tasks do
    let (arr, tw0, dur) ← IO.ofExcept (← IO.wait t)
    if dur < minW then minW := dur
    if dur > maxW then maxW := dur
    if tw0 > t1 then
      let d := tw0 - t1
      if d > maxStartDelay then maxStartDelay := d
    for s in arr do
      slices := slices.push s
  let tWait ← IO.monoMsNow
  slices := slices.qsort fun a b => a.lo < b.lo
  let t2 ← IO.monoMsNow
  let (⟨res, hRes⟩, tailSi, usedNoSeen) : { r : Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) //
      SlimReadResult (preKeysOf pre) (readRecords cx pre records) r } × Nat × Bool ←
    match hNodup? with
    | some ⟨hnd⟩ =>
      let preKeys := preKeysOf pre
      let preHasId := preHasIdOf pre
      let tailSi := findNoHeightsTailSi cx records slices slices.size records.size
      have hTailSpec := findNoHeightsTailSi_spec cx records slices slices.size records.size
        (Nat.le_refl _) (Nat.le_refl _) (fun _ hk hge => by omega) (by simp)
      have hTailOk : SliceTailOk cx records slices tailSi := hTailSpec.2.1
      if hZero : tailSi = 0 then
        if hStart : (if h : 0 < slices.size then slices[0].lo = 0 else records.size = 0) then
          let slimInit := slimInitStateNoHeights pre
          let r := commitSlicesTail cx preKeys preHasId records slices 0 (hZero ▸ hTailOk) 0 (Nat.le_refl _)
            slimInit (Array.emptyWithCapacity (records.size + records.size / 4 + 64))
          pure (⟨r, commitSlicesTail_zero_sound cx pre records slices (hZero ▸ hTailOk) hStart hnd⟩, tailSi, true)
        else
          let slimInit := slimInitState pre records.size
          let r := commitSlicesSlimNoSeen cx lits bl? ic preKeys preHasId records slices tailSi hTailOk 0 0 0
            slimInit (Array.emptyWithCapacity (records.size + records.size / 4 + 64))
          pure (⟨r, commitSlicesSlimNoSeen_zero_sound cx lits bl? ic pre records slices tailSi hTailOk hnd⟩, tailSi, true)
      else
        let slimInit := slimInitState pre records.size
        let r := commitSlicesSlimNoSeen cx lits bl? ic preKeys preHasId records slices tailSi hTailOk 0 0 0
          slimInit (Array.emptyWithCapacity (records.size + records.size / 4 + 64))
        pure (⟨r, commitSlicesSlimNoSeen_zero_sound cx lits bl? ic pre records slices tailSi hTailOk hnd⟩, tailSi, true)
    | none =>
      let mut tbl : PreReadTable cx records := ⟨Array.emptyWithCapacity records.size, fun _ _ => by simp⟩
      for s in slices do
        if hLo : s.lo = tbl.entries.size then
          tbl := tbl.appendSlice s hLo
      let r := readRecordsCommitLoop cx ic records tbl.entries tbl.hSound 0
        (Std.HashSet.emptyWithCapacity records.size) pre (Array.emptyWithCapacity records.size)
      have hr : r = readRecords cx pre records :=
        readRecordsCommitLoop_zero_eq cx ic records tbl.entries tbl.hSound pre
      pure (⟨r, by
        cases hrr : r with
        | error e => exact (hrr ▸ hr).symm
        | ok p => exact ⟨p.1, (hrr ▸ hr).symm, (SlimStateRel.refl _ p.1).toTail⟩⟩, slices.size, false)
  let t3 ← IO.monoMsNow
  let keep : Array KeepItem :=
    if records.size > 4096 then
      match res with
      | .ok (slimSt, _) => #[.state slimSt]
      | .error _ => #[]
    else #[]
  if phaseLog then
    let tailStr :=
      if usedNoSeen then
        let (nIndFb, nOtherFb) := countSliceFallbacks cx records slices
        s!"{tailSi}/{slices.size}({tailBlockerKind cx records slices tailSi},fb={nIndFb}/{nOtherFb})"
      else s!"none/{slices.size}"
    IO.eprintln s!"[whole-fast]   readRecords: markP={t1 - t0}ms spawn={tSpawn - t1}ms wait={tWait - tSpawn}ms(w={minW}..{maxW}ms startDelay={maxStartDelay}ms) sort={t2 - tWait}ms commit={t3 - t2}ms tailSi={tailStr}"
  return (⟨res, hRes⟩, keep)

/-- Core parallel/1T `readStream` using `StreamCxResult` and `readRecordsSlimParIO`,
proved bit-for-bit equal to `Ix.Kernel.Admission.readStream`. -/
private def readStreamParCoreIO (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant)) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (workers : Nat) (persist : Bool) (phaseLog : Bool := false)
    (cxPre? : Option (StreamCxResult t pre constants blobs hint ×
      { a : Array (Address × Ixon.Constant) // a = constants.toArray }) := none)
    (hNodup? : Option (PLift (constants.map Prod.fst).Nodup) := none)
    (preStore? : Option { s : RecordStore // ∀ (a : Address), s[a]? = (recordMap constants.toArray)[a]? } := none) :
    IO ({ res : Except Admission.Error (Ix.Kernel.Evidences .anon × Array (Ix.Kernel.Declaration .anon)) //
      res = readStream Address.admissionHash t pre constants blobs hint } × Array KeepItem) := do
  let t0 ← IO.monoMsNow
  let ((cxRes, ⟨recArr, hArr⟩), alreadyP) ←
    match cxPre? with
    | some pair => pure (pair, true)
    | none =>
      let recArr := constants.toArray
      if persist && workers > 1 then markPersistentAny recArr
      let hNdArr? : Option (PLift (recArr.toList.map Prod.fst).Nodup) :=
        hNodup?.map fun ⟨hnd⟩ => ⟨by simpa [recArr] using hnd⟩
      let preM? : Option (PreBuiltMap recArr) :=
        preStore?.map fun ⟨s, hs⟩ =>
          ⟨fun a => s[a]?, s.contains, hs, fun a => by
            rw [Std.HashMap.contains_eq_isSome_getElem?, hs a, ← Std.HashMap.contains_eq_isSome_getElem?,
                recordMap_contains_eq_known]⟩
      let (cxR, _) ← streamContextParCoreIO t pre constants recArr rfl blobs hint workers persist phaseLog hNdArr? (fun _ => ()) preM?
      pure ((cxR, ⟨recArr, rfl⟩), persist && workers > 1)
  let t1 ← IO.monoMsNow
  if phaseLog then
    IO.eprintln s!"[whole-fast]   streamContext={t1 - t0}ms"
  let hNodupArr? : Option (PLift (recArr.toList.map Prod.fst).Nodup) :=
    hNodup?.map fun ⟨hnd⟩ => ⟨by simpa [hArr] using hnd⟩
  let (⟨r, hr⟩, keep) ← readRecordsSlimParIO cxRes.cx cxRes.lits pre.state recArr workers persist phaseLog hNodupArr? cxRes.nonTrivBloom? alreadyP
  match hrr : r with
  | .error (e, i) =>
    have hEq : (Except.error (.read i e) : Except Admission.Error _) =
        readStream Address.admissionHash t pre constants blobs hint := by
      rw [hrr] at hr
      unfold SlimReadResult at hr
      unfold readStream; dsimp only
      rw [← hArr, ← cxRes.hCx.readRecords_congr, hr]
      rfl
    return (⟨.error (.read i e), hEq⟩, keep)
  | .ok (slimSt, decls) =>
    have hRelEx : ∃ fullSt, readRecords cxRes.cx pre.state recArr = .ok (fullSt, decls) ∧
        SlimStateRelTail (preKeysOf pre.state) slimSt fullSt := by
      rw [hrr] at hr; exact hr
    let keepP := State.keepsPrelude pre.state slimSt
    if hKeep : keepP = true then
      let ev := evidenceOf cxRes.cx slimSt t
      have hEq : (Except.ok (ev, decls) : Except Admission.Error _) =
          readStream Address.admissionHash t pre constants blobs hint := by
        rcases hRelEx with ⟨fullSt, hFull, hRel⟩
        have hKP : State.keepsPrelude pre.state fullSt = true :=
          (hRel.keepsPrelude (fun k hk => preKeysOf_mem pre.state hk)).symm.trans hKeep
        have hEv : ev = evidenceOf (streamContext Address.admissionHash t pre constants blobs hint) fullSt t :=
          (hRel.evidenceOf_congr cxRes.cx t).trans (cxRes.hCx.evidenceOf_congr fullSt t)
        unfold readStream; dsimp only
        rw [← hArr, ← cxRes.hCx.readRecords_congr, hFull]
        simp only [hKP, ↓reduceIte, hEv, pure, Except.pure]
      return (⟨.ok (ev, decls), hEq⟩, keep)
    else
      have hKeepF : keepP = false := Bool.eq_false_iff.mpr hKeep
      have hEq : (Except.error .preludeCopy : Except Admission.Error _) =
          readStream Address.admissionHash t pre constants blobs hint := by
        rcases hRelEx with ⟨fullSt, hFull, hRel⟩
        have hKP : State.keepsPrelude pre.state fullSt = false :=
          (hRel.keepsPrelude (fun k hk => preKeysOf_mem pre.state hk)).symm.trans hKeepF
        unfold readStream; dsimp only
        rw [← hArr, ← cxRes.hCx.readRecords_congr, hFull]
        simp only [hKP, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
      return (⟨.error .preludeCopy, hEq⟩, keep)

/-- Parallel `readStream` proved equal to `Ix.Kernel.Admission.readStream`. -/
def readStreamParIO (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant)) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (workers : Nat) (persist : Bool) (phaseLog : Bool := false)
    (cxPre? : Option ({ cx : Ctx .anon //
      cx = streamContext Address.admissionHash t pre constants blobs hint } ×
      { a : Array (Address × Ixon.Constant) // a = constants.toArray }) := none)
    (hNodup? : Option (PLift (constants.map Prod.fst).Nodup) := none) :
    IO { res : Except Admission.Error (Ix.Kernel.Evidences .anon × Array (Ix.Kernel.Declaration .anon)) //
      res = readStream Address.admissionHash t pre constants blobs hint } := do
  match cxPre? with
  | none =>
    let (res, _) ← readStreamParCoreIO t pre constants blobs hint workers persist phaseLog none hNodup?
    return res
  | some (⟨cx, hCx⟩, ⟨recArr, hArr⟩) =>
    let lits := buildLitCache cx.blob (blobs ++ pre.blobs)
    let hNodupArr? : Option (PLift (recArr.toList.map Prod.fst).Nodup) :=
      hNodup?.map fun ⟨hnd⟩ => ⟨by simpa [hArr] using hnd⟩
    let (⟨r, hr⟩, _) ← readRecordsSlimParIO cx lits pre.state recArr workers persist phaseLog hNodupArr?
    match hrr : r with
    | .error (e, i) =>
      have hEq : (Except.error (.read i e) : Except Admission.Error _) =
          readStream Address.admissionHash t pre constants blobs hint := by
        rw [hrr] at hr; unfold SlimReadResult at hr
        unfold readStream; dsimp only; rw [← hArr, ← hCx, hr]; rfl
      return ⟨.error (.read i e), hEq⟩
    | .ok (slimSt, decls) =>
      have hRelEx : ∃ fullSt, readRecords cx pre.state recArr = .ok (fullSt, decls) ∧
          SlimStateRelTail (preKeysOf pre.state) slimSt fullSt := by
        rw [hrr] at hr; exact hr
      if hKeep : State.keepsPrelude pre.state slimSt = true then
        let ev := evidenceOf cx slimSt t
        have hEq : (Except.ok (ev, decls) : Except Admission.Error _) =
            readStream Address.admissionHash t pre constants blobs hint := by
          rcases hRelEx with ⟨fullSt, hFull, hRel⟩
          have hKP : State.keepsPrelude pre.state fullSt = true :=
            (hRel.keepsPrelude (fun k hk => preKeysOf_mem pre.state hk)).symm.trans hKeep
          have hEv : ev = evidenceOf cx fullSt t := hRel.evidenceOf_congr cx t
          unfold readStream; dsimp only
          rw [← hArr, ← hCx, hFull]
          simp only [hKP, ↓reduceIte, hEv, pure, Except.pure]
        return ⟨.ok (ev, decls), hEq⟩
      else
        have hKeepF : State.keepsPrelude pre.state slimSt = false := Bool.eq_false_iff.mpr hKeep
        have hEq : (Except.error .preludeCopy : Except Admission.Error _) =
            readStream Address.admissionHash t pre constants blobs hint := by
          rcases hRelEx with ⟨fullSt, hFull, hRel⟩
          have hKP : State.keepsPrelude pre.state fullSt = false :=
            (hRel.keepsPrelude (fun k hk => preKeysOf_mem pre.state hk)).symm.trans hKeepF
          unfold readStream; dsimp only
          rw [← hArr, ← hCx, hFull]
          simp only [hKP, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
        return ⟨.error .preludeCopy, hEq⟩

/-! ## Certified `checkDeclsIO` (Wave-Parallel Phase A + `markPersistent` + Reverse-Guided Phase B) -/

/-- Monomorphic Phase-B single-check entrypoint for `.anon` so Lean specializes
`mode := .verified` and `md := .anon` directly into `checkPendingFast`/`CoreC`. -/
@[noinline] def checkPendingAnon (fe : FEnv .anon)
    (pc : Ix.Kernel.Cached.PendingCheck .anon) (core : Ix.Kernel.Cached.CoreConfig) :
    Except (CheckError .anon) (Unit × Ix.Kernel.Cached.CState .anon) :=
  Ix.Kernel.Cached.checkPending .verified (md := .anon) fe pc { core }

/-- Monomorphic Phase-B single-record checker returning proof-carrying `RecordResult`. -/
@[inline] def checkRecordResultAnon {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {core : Ix.Kernel.Cached.CoreConfig}
    (e : Ix.Kernel.Cached.InstalledEnv .verified ev ds core)
    (k : Nat) (hk : k < e.pend.size) : Ix.Kernel.Cached.RecordResult .verified e :=
  match h : checkPendingAnon e.fe e.pend[k] core with
  | .ok ((), _) =>
    .ok ⟨k, Ix.Kernel.Cached.groupChecked_of_run .verified e hk h⟩
  | .error err => .error (err, e.pend[k].pos)

private theorem annotValC_congr_view {fe₁ fe₂ : FEnv .anon} (hfe : fe₁.find? = fe₂.find?)
    (cvA : Ix.Kernel.ConstantVal .anon) (v : Ix.Kernel.Expr .anon) :
    Ix.Kernel.Cached.annotValC .verified fe₁ cvA v =
    Ix.Kernel.Cached.annotValC .verified fe₂ cvA v := by
  funext s
  unfold Ix.Kernel.Cached.annotValC
  rw [Ix.Kernel.Cached.coreKnotI_congr hfe, Ix.Kernel.Cached.constsResolveFC_congr hfe]

private theorem checkPending_congr_view {fe₁ fe₂ : FEnv .anon} (hidx : fe₁.idx = fe₂.idx)
    (hov : fe₁.overlay = fe₂.overlay)
    (pc : Ix.Kernel.Cached.PendingCheck .anon) (core : Ix.Kernel.Cached.CoreConfig) :
    Ix.Kernel.Cached.checkPending .verified fe₁ pc { core } =
    Ix.Kernel.Cached.checkPending .verified fe₂ pc { core } := by
  have hfe : (fe₁.restrictTo pc.vis).find? = (fe₂.restrictTo pc.vis).find? := by
    funext n
    simp only [FEnv.find?, FEnv.restrictTo, hidx, hov]
    rfl
  have hstep : ∀ (f1 f2 : FEnv .anon) (v : Nat),
      (f1.restrictTo v).find? = (f2.restrictTo v).find? →
      ∀ (k1 k2 : Ix.Kernel.Cached.CoreFnsI .anon), k1 = k2 →
      (Ix.Kernel.Cached.flushC >>= fun _ => do
        let jsty ← k1.infer 0 pc.vg.cvA.type
        let u ← Ix.Kernel.Cached.opSIxC .verified (f1.restrictTo v) 0 jsty
        let jv ← if pc.vg.kind = .thm then do
            unless Level.isZero u do
              throw (CheckError.invalid (Msg.withTerms msg!"type of theorem {pc.vg.cvA.name} is not a proposition"
                [("type", pc.vg.cvA.type)]))
            Ix.Kernel.Cached.annotValC .verified (f1.restrictTo v) pc.vg.cvA pc.vg.jv
          else pure pc.vg.jv
        let jvt ← k1.infer 0 jv
        unless ← k1.defeq 0 jvt pc.vg.cvA.type do
          throw (CheckError.invalid (Msg.withTerms msg!"type mismatch in {pc.vg.kind.word} {pc.vg.cvA.name}"
            [("has type", jvt), ("but is expected to have type", pc.vg.cvA.type)]))) { core } =
      (Ix.Kernel.Cached.flushC >>= fun _ => do
        let jsty ← k2.infer 0 pc.vg.cvA.type
        let u ← Ix.Kernel.Cached.opSIxC .verified (f2.restrictTo v) 0 jsty
        let jv ← if pc.vg.kind = .thm then do
            unless Level.isZero u do
              throw (CheckError.invalid (Msg.withTerms msg!"type of theorem {pc.vg.cvA.name} is not a proposition"
                [("type", pc.vg.cvA.type)]))
            Ix.Kernel.Cached.annotValC .verified (f2.restrictTo v) pc.vg.cvA pc.vg.jv
          else pure pc.vg.jv
        let jvt ← k2.infer 0 jv
        unless ← k2.defeq 0 jvt pc.vg.cvA.type do
          throw (CheckError.invalid (Msg.withTerms msg!"type mismatch in {pc.vg.kind.word} {pc.vg.cvA.name}"
            [("has type", jvt), ("but is expected to have type", pc.vg.cvA.type)]))) { core } := by
    intro f1 f2 v hf k1 k2 hk
    subst hk
    simp only [Ix.Kernel.Cached.opSIxC_congr hf, annotValC_congr_view hf]
  exact hstep fe₁ fe₂ pc.vis hfe _ _ (Ix.Kernel.Cached.coreKnotI_congr hfe Ix.Kernel.checkFuel)

private abbrev PhaseBViewResult (feView : FEnv .anon)
    (pend : Array (Ix.Kernel.Cached.PendingCheck .anon))
    (core : Ix.Kernel.Cached.CoreConfig) :=
  Except (CheckError .anon × Nat)
    { k : Nat // ∃ hk : k < pend.size, ∃ s',
      Ix.Kernel.Cached.checkPending .verified feView pend[k] { core } = .ok ((), s') }

@[inline] private def checkRecordResultView (feView : FEnv .anon)
    (pend : Array (Ix.Kernel.Cached.PendingCheck .anon))
    (core : Ix.Kernel.Cached.CoreConfig)
    (k : Nat) (hk : k < pend.size) : PhaseBViewResult feView pend core :=
  match h : checkPendingAnon feView pend[k] core with
  | .ok ((), s') => .ok ⟨k, hk, s', h⟩
  | .error err => .error (err, pend[k].pos)

/-- Extract the primary `Address` key of a `.id`-named declaration (used for
O(1) two-pointer alignment of serialized `.ixe` byte sizes to `ds`). -/
@[inline] private def declPrimaryAddr? : Declaration .anon → Option Address
  | .thmDecl cv _ | .defnDecl cv _ _ | .opaqueDecl cv _ | .axiomDecl cv | .quotDecl _ cv =>
    match cv.name with
    | .id a => some a
    | _ => none
  | .indDecl (ci :: _) _ =>
    match ci.toConstantVal.name with
    | .id a => some a
    | _ => none
  | .basisDecl _ | .indDecl [] _ => none

/-- Collect serialized `.ixe` byte sizes for logical (non-tier) records in one
linear lockstep scan over `prepared.records` and `constants` (`< 0.5ms`). -/
private def collectLogicalRawSizes (rawRecs : List (Address × ByteArray))
    (consts : List (Address × Ixon.Constant)) (cap : Nat) : Array UInt32 :=
  go rawRecs consts (Array.emptyWithCapacity cap)
where
  go : List (Address × ByteArray) → List (Address × Ixon.Constant) → Array UInt32 → Array UInt32
    | (_, bs) :: rs, (_, c) :: cs, acc =>
      if isTierInfo c.info then go rs cs acc
      else go rs cs (acc.push bs.size.toUInt32)
    | _, _, acc => acc

/-- Collect serialized `.ixe` byte sizes for all records in one linear scan (`< 0.5ms`). -/
private def collectAllRawSizes (rawRecs : List (Address × ByteArray)) (cap : Nat) : Array UInt32 :=
  go rawRecs (Array.emptyWithCapacity cap)
where
  go : List (Address × ByteArray) → Array UInt32 → Array UInt32
    | (_, bs) :: rs, acc => go rs (acc.push bs.size.toUInt32)
    | [], acc => acc

/-- Linear two-pointer alignment mapping each `ds[pos]` to its serialized `.ixe`
DAG byte size from `recArr` + `recSizes` (ZERO `HashMap`, ZERO `Expr` traversal,
`< 1ms` across ~100k decls). Mutual/nested block declarations inherit their
owning `.muts` record's byte size without corrupting `lastBlockSz` on failed lookahead. -/
private def alignDeclSizes (recArr : Array (Address × Ixon.Constant))
    (recSizes : Array UInt32) (ds : Array (Declaration .anon)) : Array UInt32 := Id.run do
  let nRec := recArr.size
  let mut out : Array UInt32 := Array.emptyWithCapacity ds.size
  let mut ri : Nat := 0
  let mut lastBlockSz : UInt32 := 0
  for d in ds do
    match declPrimaryAddr? d with
    | some a =>
      let lim := Nat.min nRec (ri + 256)
      let mut found := false
      let mut j := ri
      while j < lim do
        if hj : j < nRec then
          if recArr[j].1 == a then
            out := out.push (recSizes.getD j 0)
            ri := j + 1
            lastBlockSz := 0
            found := true
            break
        j := j + 1
      if !found then
        if hri : ri < nRec then
          match recArr[ri].2.info with
          | .muts _ =>
            let sz := recSizes.getD ri 0
            lastBlockSz := sz
            out := out.push sz
          | _ => out := out.push lastBlockSz
        else
          out := out.push lastBlockSz
    | none =>
      if hri : ri < nRec then
        match recArr[ri].2.info with
        | .muts _ =>
          let sz := recSizes.getD ri 0
          lastBlockSz := sz
          out := out.push sz
        | _ => out := out.push lastBlockSz
      else
        out := out.push lastBlockSz
  return out

private structure PhaseBBuckets where
  b0 : Array Nat
  b1 : Array Nat
  b2 : Array Nat
  b3 : Array Nat
  b4 : Array Nat
  b5 : Array Nat
  b6 : Array Nat
  b7 : Array Nat

private def buildPhaseBBucketsFromSizesGo
    (pend : @& Array (Ix.Kernel.Cached.PendingCheck .anon))
    (declSizes : @& Array UInt32)
    (i : Nat) (hHi : i ≤ pend.size)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Array Nat) : PhaseBBuckets :=
  match i with
  | 0 => ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  | k + 1 =>
    let pc := pend[k]'(by omega)
    let sz := declSizes.getD pc.pos 0
    if sz ≥ 4096 then
      if sz ≥ 16384 then
        if sz ≥ 32768 then buildPhaseBBucketsFromSizesGo pend declSizes k (by omega) (b0.push k) b1 b2 b3 b4 b5 b6 b7
        else buildPhaseBBucketsFromSizesGo pend declSizes k (by omega) b0 (b1.push k) b2 b3 b4 b5 b6 b7
      else
        if sz ≥ 8192 then buildPhaseBBucketsFromSizesGo pend declSizes k (by omega) b0 b1 (b2.push k) b3 b4 b5 b6 b7
        else buildPhaseBBucketsFromSizesGo pend declSizes k (by omega) b0 b1 b2 (b3.push k) b4 b5 b6 b7
    else
      if sz ≥ 1024 then
        if sz ≥ 2048 then buildPhaseBBucketsFromSizesGo pend declSizes k (by omega) b0 b1 b2 b3 (b4.push k) b5 b6 b7
        else buildPhaseBBucketsFromSizesGo pend declSizes k (by omega) b0 b1 b2 b3 b4 (b5.push k) b6 b7
      else
        if sz ≥ 512 then buildPhaseBBucketsFromSizesGo pend declSizes k (by omega) b0 b1 b2 b3 b4 b5 (b6.push k) b7
        else buildPhaseBBucketsFromSizesGo pend declSizes k (by omega) b0 b1 b2 b3 b4 b5 b6 (b7.push k)

private def buildPhaseBBucketsReverseGo (i : Nat) (acc : Array Nat) : Array Nat :=
  match i with
  | 0 => acc
  | k + 1 => buildPhaseBBucketsReverseGo k (acc.push k)

/-- O(1)-per-decl single-threaded 8-bucket log2 descending Phase-B bucketing
using serialized `.ixe` DAG byte sizes (`< 1ms` across 100k decls; ZERO `Expr`
traversal, ZERO thread spawn, balanced binary split tree = 3 comparisons/decl):
- `b0`: `sz ≥ 32768` (chunk 1)
- `b1`: `16384 ≤ sz < 32768` (chunk 1)
- `b2`: `8192 ≤ sz < 16384` (chunk 1)
- `b3`: `4096 ≤ sz < 8192` (chunk 1)
- `b4`: `2048 ≤ sz < 4096` (chunk 2)
- `b5`: `1024 ≤ sz < 2048` (chunk 4)
- `b6`: `512 ≤ sz < 1024` (chunk 8)
- `b7`: `sz < 512` (chunk 16) -/
private def buildPhaseBBucketsFromSizes
    (pend : @& Array (Ix.Kernel.Cached.PendingCheck .anon))
    (declSizes : @& Array UInt32) : PhaseBBuckets :=
  let n := pend.size
  if declSizes.isEmpty then
    ⟨#[], #[], #[], #[], #[], #[], buildPhaseBBucketsReverseGo n (Array.emptyWithCapacity n), #[]⟩
  else
    buildPhaseBBucketsFromSizesGo pend declSizes n (Nat.le_refl _)
      (Array.emptyWithCapacity (n / 128 + 16))
      (Array.emptyWithCapacity (n / 64 + 16))
      (Array.emptyWithCapacity (n / 32 + 16))
      (Array.emptyWithCapacity (n / 16 + 16))
      (Array.emptyWithCapacity (n / 8 + 16))
      (Array.emptyWithCapacity (n / 4 + 16))
      (Array.emptyWithCapacity (n / 4 + 16))
      (Array.emptyWithCapacity (n / 4 + 16))

private def phaseBRunChunk (feView : FEnv .anon)
    (pend : Array (Ix.Kernel.Cached.PendingCheck .anon))
    (core : Ix.Kernel.Cached.CoreConfig)
    (bucket : Array Nat) (stop : Nat) (hStop : stop ≤ bucket.size)
    (phaseLog : Bool)
    (pos : Nat) (acc : Array (Nat × PhaseBViewResult feView pend core))
    (maxMs maxIdx : Nat) :
    IO (Array (Nat × PhaseBViewResult feView pend core) × Nat × Nat) := do
  if hlt : pos < stop then
    let k := bucket[pos]'(by omega)
    if hk : k < pend.size then
      if phaseLog then
        let td0 ← IO.monoMsNow
        match checkRecordResultView feView pend core k hk with
        | .ok okVal =>
          let dt := (← IO.monoMsNow) - td0
          let (maxMs', maxIdx') := if dt > maxMs then (dt, k) else (maxMs, maxIdx)
          phaseBRunChunk feView pend core bucket stop hStop phaseLog (pos + 1)
            (acc.push (k, .ok okVal)) maxMs' maxIdx'
        | .error errVal =>
          let dt := (← IO.monoMsNow) - td0
          let (maxMs', maxIdx') := if dt > maxMs then (dt, k) else (maxMs, maxIdx)
          phaseBRunChunk feView pend core bucket stop hStop phaseLog (pos + 1)
            (acc.push (k, .error errVal)) maxMs' maxIdx'
      else
        let r := checkRecordResultView feView pend core k hk
        phaseBRunChunk feView pend core bucket stop hStop phaseLog (pos + 1)
          (acc.push (k, r)) maxMs maxIdx
    else
      phaseBRunChunk feView pend core bucket stop hStop phaseLog (pos + 1) acc maxMs maxIdx
  else
    pure (acc, maxMs, maxIdx)
termination_by stop - pos

private def phaseBDrainBucket (feView : FEnv .anon)
    (pend : Array (Ix.Kernel.Cached.PendingCheck .anon))
    (core : Ix.Kernel.Cached.CoreConfig)
    (bucket : Array Nat) (ref : IO.Ref Nat) (chunk : Nat) (phaseLog : Bool) :
    Nat → Array (Nat × PhaseBViewResult feView pend core) → Nat → Nat →
    IO (Array (Nat × PhaseBViewResult feView pend core) × Nat × Nat)
  | 0, acc, maxMs, maxIdx => pure (acc, maxMs, maxIdx)
  | fuel + 1, acc, maxMs, maxIdx => do
    let start ← ref.modifyGet fun cur =>
      if cur < bucket.size then (cur, cur + chunk)
      else (cur, cur)
    if start ≥ bucket.size then
      pure (acc, maxMs, maxIdx)
    else
      let stop := Nat.min (start + chunk) bucket.size
      let (acc, maxMs, maxIdx) ← phaseBRunChunk feView pend core bucket stop
        (Nat.min_le_right _ _) phaseLog start acc maxMs maxIdx
      phaseBDrainBucket feView pend core bucket ref chunk phaseLog fuel acc maxMs maxIdx

/-- Output of `checkDeclsIO`, carrying the canonical `FEnv` (reused directly by
`checkTierParIO` with zero `mkFEnv` rebuild!) plus `NodupNames` and the
kernel-verified `checkDecls` equality proof. -/
structure CheckDeclsResult (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (cfg : Ix.Kernel.Cached.FoldConfig) where
  fe : FEnv .anon
  hCanon : fe = mkFEnv fe.env
  hNodup : (fe.env.consts.map (·.name)).Nodup
  hDecls : Ix.Kernel.Cached.checkDecls .verified ev ds cfg = .ok fe.env
  keepItems : Array KeepItem := #[]

/-- Certified `checkDecls` in IO: Wave-Parallel Phase A (`PhaseAPar.installParIO`),
fast `markPersistent` on `feView`/`pend` (never touching `eRes.fe.env`),
8-bucket log2 descending atomic work-stealing Phase B, and
`fullyChecked_checkDecls` assembling the kernel-checked equality proof. -/
def checkDeclsIO (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (cfg : Ix.Kernel.Cached.FoldConfig) (workers : Nat) (persist : Bool)
    (phaseLog : Bool := false) (onPhaseBStart : IO Unit := pure ())
    (waveEnds : Array Nat := #[]) (declSizes : Array UInt32 := #[]) :
    IO (Except (CheckError .anon × Nat) (CheckDeclsResult ev ds cfg)) := do
  let maxTasks := Nat.max 1 workers
  let parRes ← match ← Ix.KernelCheck.PhaseAPar.installParIO ev ds cfg.core maxTasks persist phaseLog waveEnds with
    | .error err => return .error err
    | .ok r => pure r
  let eRes := parRes.installed
  -- Frozen SoA open-addressed view with empty `env` so Phase-B workers (and 1T!)
  -- hit the direct 128-slot `Role` array + SoA hash table and never capture
  -- the 98k-cons `eRes.fe.env` list (eliminates `lean_mark_mt` + `findBucketAnon`!).
  let feView : FEnv .anon := ({ eRes.fe with env := Env.empty }).freezeAnon
  let pend := eRes.pend
  -- Mark `feView`/`pend`/`cfg.core` persistent only on multi-worker runs
  -- (`maxTasks > 1`); on 1T, keeping `m_rc > 0` preserves Lean's inline ST
  -- refcount fast path and avoids the single-threaded mark walk (~900 ms).
  let markedP := persist && maxTasks > 1 && pend.size > 64
  let tMP0 ← IO.monoMsNow
  if markedP then
    markPersistentAny feView
    markPersistentAny pend
    markPersistentAny cfg.core
  let tMP := (← IO.monoMsNow) - tMP0
  onPhaseBStart
  -- Overlap `checkUnits ds` with Phase B (preserving exact error precedence:
  -- `collectChecks` error still takes priority over `checkUnits` error).
  let unitsTask := runPar maxTasks fun _ => Ix.Kernel.checkUnits ds
  let wrapRes (r : PhaseBViewResult feView pend cfg.core) :
      Ix.Kernel.Cached.RecordResult .verified eRes :=
    match r with
    | .error err => .error err
    | .ok ⟨j, hP⟩ =>
      .ok ⟨j, by
        rcases hP with ⟨hj, s', hrun⟩
        have hrun' : Ix.Kernel.Cached.checkPending .verified eRes.fe eRes.pend[j] { core := cfg.core } = .ok ((), s') := by
          rw [← checkPending_congr_view (fe₁ := feView) (fe₂ := eRes.fe)
            (FEnv.freezeAnon_idx _) (FEnv.freezeAnon_overlay _) eRes.pend[j] cfg.core]
          exact hrun
        exact Ix.Kernel.Cached.groupChecked_of_run .verified eRes hj hrun'⟩
  let tB0 ← IO.monoMsNow
  let (tab, minW, maxW, tSched, bucketStr, maxDeclMs, maxDeclIdx) ←
    if maxTasks == 1 || pend.size ≤ 64 then do
      let mut tab : Array (Option (Ix.Kernel.Cached.RecordResult .verified eRes)) :=
        Array.emptyWithCapacity pend.size
      for k in [0:pend.size] do
        if hk : k < pend.size then
          tab := tab.push (some (wrapRes (checkRecordResultView feView pend cfg.core k hk)))
      pure (tab, 0, 0, 0, "seq", 0, 0)
    else do
      let tSched0 ← IO.monoMsNow
      let bs := buildPhaseBBucketsFromSizes pend declSizes
      let tSched := (← IO.monoMsNow) - tSched0
      let r0 ← IO.mkRef 0
      let r1 ← IO.mkRef 0
      let r2 ← IO.mkRef 0
      let r3 ← IO.mkRef 0
      let r4 ← IO.mkRef 0
      let r5 ← IO.mkRef 0
      let r6 ← IO.mkRef 0
      let r7 ← IO.mkRef 0
      let initCap := pend.size / maxTasks + 64
      let mut tasks := Array.emptyWithCapacity maxTasks
      for _ in [0:maxTasks] do
        tasks := tasks.push (← IO.asTask (prio := .default) do
          let tw0 ← IO.monoMsNow
          let acc0 := Array.emptyWithCapacity initCap
          let (acc, m0, i0) ←
            if bs.b0.isEmpty then pure (acc0, 0, 0)
            else phaseBDrainBucket feView pend cfg.core bs.b0 r0 1 phaseLog (bs.b0.size + 1) acc0 0 0
          let (acc, m1, i1) ←
            if bs.b1.isEmpty then pure (acc, m0, i0)
            else phaseBDrainBucket feView pend cfg.core bs.b1 r1 1 phaseLog (bs.b1.size + 1) acc m0 i0
          let (acc, m2, i2) ←
            if bs.b2.isEmpty then pure (acc, m1, i1)
            else phaseBDrainBucket feView pend cfg.core bs.b2 r2 1 phaseLog (bs.b2.size + 1) acc m1 i1
          let (acc, m3, i3) ←
            if bs.b3.isEmpty then pure (acc, m2, i2)
            else phaseBDrainBucket feView pend cfg.core bs.b3 r3 1 phaseLog (bs.b3.size + 1) acc m2 i2
          let (acc, m4, i4) ←
            if bs.b4.isEmpty then pure (acc, m3, i3)
            else phaseBDrainBucket feView pend cfg.core bs.b4 r4 2 phaseLog (bs.b4.size + 1) acc m3 i3
          let (acc, m5, i5) ←
            if bs.b5.isEmpty then pure (acc, m4, i4)
            else phaseBDrainBucket feView pend cfg.core bs.b5 r5 8 phaseLog (bs.b5.size + 1) acc m4 i4
          let (acc, m6, i6) ←
            if bs.b6.isEmpty then pure (acc, m5, i5)
            else phaseBDrainBucket feView pend cfg.core bs.b6 r6 16 phaseLog (bs.b6.size + 1) acc m5 i5
          let (acc, m7, i7) ←
            if bs.b7.isEmpty then pure (acc, m6, i6)
            else phaseBDrainBucket feView pend cfg.core bs.b7 r7 32 phaseLog (bs.b7.size + 1) acc m6 i6
          pure (acc, (← IO.monoMsNow) - tw0, m7, i7))
      let mut tab : Array (Option (Ix.Kernel.Cached.RecordResult .verified eRes)) :=
        Array.replicate pend.size none
      let mut minW := 1000000000
      let mut maxW := 0
      let mut maxDeclMs := 0
      let mut maxDeclIdx := 0
      for t in tasks do
        let (arr, dur, dm, di) ← IO.ofExcept (← IO.wait t)
        if dur < minW then minW := dur
        if dur > maxW then maxW := dur
        if dm > maxDeclMs then
          maxDeclMs := dm
          maxDeclIdx := di
        for (k, r) in arr do
          tab := tab.set! k (some (wrapRes r))
      let bStr :=
        if phaseLog then
          s!"{bs.b0.size}/{bs.b1.size}/{bs.b2.size}/{bs.b3.size}/{bs.b4.size}/{bs.b5.size}/{bs.b6.size}/{bs.b7.size}"
        else ""
      pure (tab, minW, maxW, tSched, bStr, maxDeclMs, maxDeclIdx)
  let tB := (← IO.monoMsNow) - tB0
  let tC0 ← IO.monoMsNow
  match Ix.Kernel.Cached.collectChecks .verified eRes tab 0 (fun _ h => nomatch h) with
  | .error err =>
    let _ := unitsTask.get
    return .error err
  | .ok ⟨hAll⟩ =>
    match huT : unitsTask.get with
    | .error err => return .error err
    | .ok () =>
      have hu : Ix.Kernel.checkUnits ds = .ok () :=
        (runPar_get maxTasks _).symm.trans huT
      let tC := (← IO.monoMsNow) - tC0
      if phaseLog then
        let maxDeclInfo :=
          if hIdx : maxDeclIdx < pend.size then
            let pc := pend[maxDeclIdx]
            let sz := declSizes.getD pc.pos 0
            s!"{maxDeclMs}ms@{maxDeclIdx}(pos={pc.pos},sz={sz})"
          else s!"{maxDeclMs}ms@{maxDeclIdx}"
        IO.eprintln s!"[whole-fast] markP {tMP}ms; phase B {tB}ms (sched={tSched}ms buckets={bucketStr} maxDecl={maxDeclInfo} collect+units {tC}ms, {maxTasks}w, worker min={minW}ms max={maxW}ms)"
      let keepItems : Array KeepItem :=
        if !markedP && pend.size > 4096 then #[.pend pend] else #[]
      let fc := Ix.Kernel.Cached.FullyChecked.assemble .verified eRes hAll
      have hDecls : Ix.Kernel.Cached.checkDecls .verified ev ds cfg = .ok eRes.fe.env := by
        cases cfg with
        | mk w c =>
          exact Ix.Kernel.Cached.fullyChecked_checkDecls .verified fc hu w
      return .ok ⟨eRes.fe, parRes.hCanon, parRes.hNodup, hDecls, keepItems⟩

/-! ## Proved Fast `Array.qsort` Equivalence & Parallel 256-Bucket MSD Radix Sort -/

private local instance instLawfulBEqOrderingLocal : LawfulBEq Ordering where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by cases a <;> decide

@[inline] private def addrLt (a b : @& Address) : Bool :=
  Ixon.CheckOrder.addrLtFrom 0 a b

private theorem addrLt_eq_cmpBytes [instB : BEq Ordering] [instL : LawfulBEq Ordering]
    (a b : Address) :
    addrLt a b = (a.cmpBytes b == .lt) := by
  unfold addrLt Ixon.CheckOrder.addrLtFrom Address.cmpBytes
  dsimp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hSz : ([:min a.hash.size b.hash.size] : Std.Legacy.Range).size = min a.hash.size b.hash.size := by
    simp [Std.Legacy.Range.size]
  have hStart : ([:min a.hash.size b.hash.size] : Std.Legacy.Range).start = 0 := rfl
  have hStep : ([:min a.hash.size b.hash.size] : Std.Legacy.Range).step = 1 := rfl
  rw [hStart, hSz, hStep]
  have hMin : a.hash.size.min b.hash.size = min a.hash.size b.hash.size := by
    simp [Nat.min_def, min]
  rw [hMin]
  unfold Break.runK.match_1
  suffices hGen : ∀ (k i : Nat), i + k ≤ min a.hash.size b.hash.size →
      Ixon.CheckOrder.addrLtFrom.go a.hash b.hash i (i + k) =
      ((Option.casesOn (motive := fun _ => Ordering)
        (forIn (m := Id) (List.range' i k 1) ((none : Option Ordering), ()) fun i_1 (__s : Option Ordering × Unit) =>
          if a.hash[i_1]! < b.hash[i_1]! then ForInStep.done (some Ordering.lt, ())
          else if b.hash[i_1]! < a.hash[i_1]! then ForInStep.done (some Ordering.gt, ())
          else ForInStep.yield (none, ())).1
        (compare a.hash.size b.hash.size) (fun val => val)) == .lt) by
    simpa [Nat.zero_add] using hGen (min a.hash.size b.hash.size) 0 (by omega)
  intro k
  induction k with
  | zero =>
    intro i _
    unfold Ixon.CheckOrder.addrLtFrom.go
    have hnot : ¬ (i < i) := Nat.lt_irrefl i
    simp only [Nat.add_zero, hnot, ↓reduceDIte, List.range'_zero, List.forIn_nil]
    unfold compare instOrdNat compareOfLessAndEq
    dsimp only [Id.run, pure]
    by_cases h1 : a.hash.size < b.hash.size
    · simp only [h1, ↓reduceIte, decide_true]; exact (beq_self_eq_true Ordering.lt).symm
    · simp only [h1, ↓reduceIte, decide_false]
      by_cases h2 : a.hash.size = b.hash.size
      · simp only [h2, ↓reduceIte]; exact (beq_false_of_ne (by decide)).symm
      · simp only [h2, ↓reduceIte]; exact (beq_false_of_ne (by decide)).symm
  | succ k ih =>
    intro i hik
    rw [List.range'_succ, List.forIn_cons]
    unfold Ixon.CheckOrder.addrLtFrom.go
    have hlt : i < i + (k + 1) := by omega
    simp only [hlt, ↓reduceDIte]
    dsimp only [bind, pure, Id.run]
    by_cases h1 : a.hash[i]! < b.hash[i]!
    · simp only [h1, ↓reduceIte]; exact (beq_self_eq_true Ordering.lt).symm
    · simp only [h1, ↓reduceIte]
      by_cases h2 : b.hash[i]! < a.hash[i]!
      · simp only [h2, ↓reduceIte]; exact (beq_false_of_ne (by decide)).symm
      · simp only [h2, ↓reduceIte]
        have hstep : i + 1 + k = i + (k + 1) := by omega
        rw [← hstep]
        exact ih (i + 1) (by omega)

private theorem uint8_not_lt_self (u : UInt8) : ¬ (u < u) :=
  Nat.lt_irrefl u.toNat

private theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  rw [← UInt8.ofNat_toNat (x := a), ← UInt8.ofNat_toNat (x := b), h]

private theorem exists_min_nat (P : Nat → Prop) :
    ∀ n, P n → ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : ∃ k < n, P k
    · rcases hlt with ⟨k, hkn, hk⟩
      exact ih k hkn hk
    · exact ⟨n, hn, fun k hkn hk => hlt ⟨k, hkn, hk⟩⟩

private theorem addrLtFrom_go_irrefl (x : ByteArray) (i n : Nat) :
    Ixon.CheckOrder.addrLtFrom.go x x i n = false := by
  unfold Ixon.CheckOrder.addrLtFrom.go
  by_cases h : i < n
  · simp only [h, ↓reduceDIte, uint8_not_lt_self, ↓reduceIte]
    exact addrLtFrom_go_irrefl x (i + 1) n
  · simp [h]
termination_by n - i

private theorem addrLt_irrefl (a : Address) : addrLt a a = false :=
  addrLtFrom_go_irrefl a.hash 0 (min a.hash.size a.hash.size)

private theorem addrLtFrom_go_spec (x y : ByteArray) (i n : Nat) :
    Ixon.CheckOrder.addrLtFrom.go x y i n = true ↔
      (∃ j, i ≤ j ∧ j < n ∧ (∀ k, i ≤ k → k < j → x[k]! = y[k]!) ∧ x[j]! < y[j]!) ∨
      ((∀ k, i ≤ k → k < n → x[k]! = y[k]!) ∧ x.size < y.size) := by
  unfold Ixon.CheckOrder.addrLtFrom.go
  by_cases h : i < n
  · simp only [h, ↓reduceDIte]
    by_cases h1 : x[i]! < y[i]!
    · simp only [h1, ↓reduceIte, true_iff]
      exact Or.inl ⟨i, Nat.le_refl _, h, fun k hk1 hk2 => by omega, h1⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : y[i]! < x[i]!
      · simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro (⟨j, hij, _, heq, hlt⟩ | ⟨heq, _⟩)
        · by_cases hji : i = j
          · subst hji; exact h1 hlt
          · have hxy := heq i (Nat.le_refl _) (by omega)
            rw [hxy] at h2; exact uint8_not_lt_self _ h2
        · have hxy := heq i (Nat.le_refl _) h
          rw [hxy] at h2; exact uint8_not_lt_self _ h2
      · simp only [h2, ↓reduceIte]
        have hEqI : x[i]! = y[i]! := by
          apply uint8_eq_of_toNat_eq
          have h1' : ¬ (x[i]!.toNat < y[i]!.toNat) := h1
          have h2' : ¬ (y[i]!.toNat < x[i]!.toNat) := h2
          omega
        rw [addrLtFrom_go_spec x y (i + 1) n]
        constructor
        · rintro (⟨j, hij, hjn, heq, hlt⟩ | ⟨heq, hsz⟩)
          · refine Or.inl ⟨j, by omega, hjn, fun k hk1 hk2 => ?_, hlt⟩
            by_cases hki : k = i
            · subst hki; exact hEqI
            · exact heq k (by omega) hk2
          · refine Or.inr ⟨fun k hk1 hk2 => ?_, hsz⟩
            by_cases hki : k = i
            · subst hki; exact hEqI
            · exact heq k (by omega) hk2
        · rintro (⟨j, hij, hjn, heq, hlt⟩ | ⟨heq, hsz⟩)
          · have hji : i ≠ j := by intro he; subst he; exact h1 hlt
            exact Or.inl ⟨j, by omega, hjn, fun k hk1 hk2 => heq k (by omega) hk2, hlt⟩
          · exact Or.inr ⟨fun k hk1 hk2 => heq k (by omega) hk2, hsz⟩
  · simp only [h, ↓reduceDIte, decide_eq_true_eq]
    constructor
    · intro hsz; exact Or.inr ⟨fun k hk1 hk2 => by omega, hsz⟩
    · rintro (⟨j, hij, hjn, _, _⟩ | ⟨_, hsz⟩)
      · omega
      · exact hsz
termination_by n - i

private theorem addrLtFrom_spec (start : Nat) (a b : Address) :
    Ixon.CheckOrder.addrLtFrom start a b = true ↔
      (∃ j, start ≤ j ∧ j < min a.hash.size b.hash.size ∧
        (∀ k, start ≤ k → k < j → a.hash[k]! = b.hash[k]!) ∧ a.hash[j]! < b.hash[j]!) ∨
      ((∀ k, start ≤ k → k < min a.hash.size b.hash.size → a.hash[k]! = b.hash[k]!) ∧
        a.hash.size < b.hash.size) :=
  addrLtFrom_go_spec a.hash b.hash start (min a.hash.size b.hash.size)

private theorem addrLtFrom_irrefl (start : Nat) (a : Address) :
    Ixon.CheckOrder.addrLtFrom start a a = false :=
  addrLtFrom_go_irrefl a.hash start (min a.hash.size a.hash.size)

private theorem addrLtFrom_trans (start : Nat) {a b c : Address}
    (hab : Ixon.CheckOrder.addrLtFrom start a b = true)
    (hbc : Ixon.CheckOrder.addrLtFrom start b c = true) :
    Ixon.CheckOrder.addrLtFrom start a c = true := by
  rw [addrLtFrom_spec] at hab hbc ⊢
  rcases hab with ⟨j₁, hs1, hj1, heq1, hlt1⟩ | ⟨heq1, hsz1⟩
  · rcases hbc with ⟨j₂, hs2, hj2, heq2, hlt2⟩ | ⟨heq2, hsz2⟩
    · by_cases h12 : j₁ < j₂
      · refine Or.inl ⟨j₁, hs1, by omega, fun k hk1 hk2 => (heq1 k hk1 hk2).trans (heq2 k hk1 (by omega)), ?_⟩
        rw [← heq2 j₁ hs1 h12]; exact hlt1
      · by_cases h21 : j₂ < j₁
        · refine Or.inl ⟨j₂, hs2, by omega, fun k hk1 hk2 => (heq1 k hk1 (by omega)).trans (heq2 k hk1 hk2), ?_⟩
          rw [heq1 j₂ hs2 h21]; exact hlt2
        · have hjEq : j₁ = j₂ := by omega
          subst hjEq
          refine Or.inl ⟨j₁, hs1, by omega, fun k hk1 hk2 => (heq1 k hk1 hk2).trans (heq2 k hk1 hk2), ?_⟩
          exact Nat.lt_trans hlt1 hlt2
    · refine Or.inl ⟨j₁, hs1, by omega, fun k hk1 hk2 => (heq1 k hk1 hk2).trans (heq2 k hk1 (by omega)), ?_⟩
      rw [← heq2 j₁ hs1 (by omega)]; exact hlt1
  · rcases hbc with ⟨j₂, hs2, hj2, heq2, hlt2⟩ | ⟨heq2, hsz2⟩
    · by_cases hlt : j₂ < a.hash.size
      · refine Or.inl ⟨j₂, hs2, by omega, fun k hk1 hk2 => (heq1 k hk1 (by omega)).trans (heq2 k hk1 hk2), ?_⟩
        rw [heq1 j₂ hs2 (by omega)]; exact hlt2
      · refine Or.inr ⟨fun k hk1 hk2 => (heq1 k hk1 (by omega)).trans (heq2 k hk1 (by omega)), by omega⟩
    · refine Or.inr ⟨fun k hk1 hk2 => (heq1 k hk1 (by omega)).trans (heq2 k hk1 (by omega)), by omega⟩

private theorem addrLtFrom_neg_trans (start : Nat) {a b c : Address}
    (hab : Ixon.CheckOrder.addrLtFrom start a b = false)
    (hbc : Ixon.CheckOrder.addrLtFrom start b c = false) :
    Ixon.CheckOrder.addrLtFrom start a c = false := by
  cases hac : Ixon.CheckOrder.addrLtFrom start a c with
  | false => rfl
  | true =>
    exfalso
    have hTri : ∀ (x y : Address), Ixon.CheckOrder.addrLtFrom start x y = false →
        Ixon.CheckOrder.addrLtFrom start y x = false →
        (∀ k, start ≤ k → k < min x.hash.size y.hash.size → x.hash[k]! = y.hash[k]!) ∧
        x.hash.size = y.hash.size := by
      intro x y hxy hyx
      have hEqAll : ∀ k, start ≤ k → k < min x.hash.size y.hash.size → x.hash[k]! = y.hash[k]! := by
        intro k hk1 hk2
        apply Classical.byContradiction
        intro hneq
        rcases exists_min_nat (fun j => start ≤ j ∧ j < min x.hash.size y.hash.size ∧ x.hash[j]! ≠ y.hash[j]!)
            k ⟨hk1, hk2, hneq⟩ with ⟨j, hjSpec, hjMin⟩
        have hjPrev : ∀ m, start ≤ m → m < j → x.hash[m]! = y.hash[m]! := fun m hm1 hm2 =>
          Classical.byContradiction fun hmNe => hjMin m hm2 ⟨hm1, by omega, hmNe⟩
        have hNeNat : x.hash[j]!.toNat ≠ y.hash[j]!.toNat := fun h => hjSpec.2.2 (uint8_eq_of_toNat_eq h)
        rcases Nat.lt_or_gt_of_ne hNeNat with hlt | hgt
        · have hT : Ixon.CheckOrder.addrLtFrom start x y = true :=
            (addrLtFrom_spec start x y).mpr (Or.inl ⟨j, hjSpec.1, hjSpec.2.1, hjPrev, hlt⟩)
          rw [hxy] at hT; cases hT
        · have hT : Ixon.CheckOrder.addrLtFrom start y x = true :=
            (addrLtFrom_spec start y x).mpr (Or.inl ⟨j, hjSpec.1, by omega, fun m hm1 hm2 => (hjPrev m hm1 hm2).symm, hgt⟩)
          rw [hyx] at hT; cases hT
      refine ⟨hEqAll, ?_⟩
      apply Classical.byContradiction
      intro hszNe
      rcases Nat.lt_or_gt_of_ne hszNe with hlt | hgt
      · have hT : Ixon.CheckOrder.addrLtFrom start x y = true :=
          (addrLtFrom_spec start x y).mpr (Or.inr ⟨hEqAll, hlt⟩)
        rw [hxy] at hT; cases hT
      · have hT : Ixon.CheckOrder.addrLtFrom start y x = true :=
          (addrLtFrom_spec start y x).mpr (Or.inr ⟨fun m hm1 hm2 => (hEqAll m hm1 (by omega)).symm, hgt⟩)
        rw [hyx] at hT; cases hT
    cases hba : Ixon.CheckOrder.addrLtFrom start b a with
    | true =>
      have hbcT := addrLtFrom_trans start hba hac
      rw [hbc] at hbcT; cases hbcT
    | false =>
      obtain ⟨heqAB, hszAB⟩ := hTri a b hab hba
      cases hcb : Ixon.CheckOrder.addrLtFrom start c b with
      | true =>
        have habT := addrLtFrom_trans start hac hcb
        rw [hab] at habT; cases habT
      | false =>
        obtain ⟨heqBC, hszBC⟩ := hTri b c hbc hcb
        rw [addrLtFrom_spec] at hac
        rcases hac with ⟨j, hs, hj, _, hlt⟩ | ⟨_, hsz⟩
        · have h1 := heqAB j hs (by omega)
          have h2 := heqBC j hs (by omega)
          rw [h1, h2] at hlt; exact uint8_not_lt_self _ hlt
        · omega

private theorem addrLt_trichotomy {a b : Address} (hne : a ≠ b) :
    addrLt a b = true ∨ addrLt b a = true := by
  apply Classical.byContradiction
  intro hneither
  have hab : addrLt a b = false := Bool.eq_false_iff.mpr fun h => hneither (Or.inl h)
  have hba : addrLt b a = false := Bool.eq_false_iff.mpr fun h => hneither (Or.inr h)
  have hEqAll : ∀ k, k < min a.hash.size b.hash.size → a.hash[k]! = b.hash[k]! := by
    intro k hk
    apply Classical.byContradiction
    intro hneq
    rcases exists_min_nat (fun j => j < min a.hash.size b.hash.size ∧ a.hash[j]! ≠ b.hash[j]!)
        k ⟨hk, hneq⟩ with ⟨j, hjSpec, hjMin⟩
    have hjPrev : ∀ m, 0 ≤ m → m < j → a.hash[m]! = b.hash[m]! := fun m _ hm2 =>
      Classical.byContradiction fun hmNe => hjMin m hm2 ⟨by omega, hmNe⟩
    have hNeNat : a.hash[j]!.toNat ≠ b.hash[j]!.toNat := fun h => hjSpec.2 (uint8_eq_of_toNat_eq h)
    rcases Nat.lt_or_gt_of_ne hNeNat with hlt | hgt
    · have hT : addrLt a b = true := (addrLtFrom_spec 0 a b).mpr (Or.inl ⟨j, Nat.zero_le _, hjSpec.1, hjPrev, hlt⟩)
      rw [hab] at hT; cases hT
    · have hT : addrLt b a = true :=
        (addrLtFrom_spec 0 b a).mpr (Or.inl ⟨j, Nat.zero_le _, by omega, fun m hm1 hm2 => (hjPrev m hm1 hm2).symm, hgt⟩)
      rw [hba] at hT; cases hT
  have hsz : a.hash.size = b.hash.size := by
    apply Classical.byContradiction
    intro hszNe
    rcases Nat.lt_or_gt_of_ne hszNe with hlt | hgt
    · have hT : addrLt a b = true := (addrLtFrom_spec 0 a b).mpr (Or.inr ⟨fun k _ hk => hEqAll k hk, hlt⟩)
      rw [hab] at hT; cases hT
    · have hT : addrLt b a = true :=
        (addrLtFrom_spec 0 b a).mpr (Or.inr ⟨fun k _ hk => (hEqAll k (by omega)).symm, hgt⟩)
      rw [hba] at hT; cases hT
  apply hne
  rcases a with ⟨⟨da⟩⟩; rcases b with ⟨⟨db⟩⟩
  congr 1; congr 1
  have hlen : da.size = db.size := hsz
  refine Array.ext' (List.ext_getElem hlen fun i hi1 hi2 => ?_)
  have hi1' : i < da.size := by simpa using hi1
  have hi2' : i < db.size := by simpa using hi2
  have hi : i < min (ByteArray.mk da).size (ByteArray.mk db).size := by
    change i < min da.size db.size; omega
  have h1 := hEqAll i hi
  have hg1 : (ByteArray.mk da)[i]! = da[i] := by
    rw [getElem!_pos _ i hi1']; rfl
  have hg2 : (ByteArray.mk db)[i]! = db[i] := by
    rw [getElem!_pos _ i hi2']; rfl
  rw [hg1, hg2] at h1
  exact h1

private theorem addrLtFrom_1_eq {a b : Address} (ha : 0 < a.hash.size) (hb : 0 < b.hash.size)
    (h0 : a.hash[0]! = b.hash[0]!) :
    Ixon.CheckOrder.addrLtFrom 1 a b = addrLt a b := by
  unfold addrLt Ixon.CheckOrder.addrLtFrom
  conv => rhs; unfold Ixon.CheckOrder.addrLtFrom.go
  have hpos : 0 < min a.hash.size b.hash.size := by omega
  simp only [hpos, ↓reduceDIte, h0, uint8_not_lt_self, ↓reduceIte, Nat.zero_add]

private theorem vector_swap_perm {α : Type} {n : Nat} (as : Vector α n)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    (as.swap i j hi hj).toList.Perm as.toList := by
  have h : Array.Perm (as.swap i j hi hj).toArray as.toArray := by
    rw [Vector.toArray_swap]
    exact Array.swap_perm (by simpa using hi) (by simpa using hj)
  exact Array.perm_iff_toList_perm.mp h

private theorem mem_subrange_of_perm_eq_outside {α : Type} {n : Nat} (a b : Nat)
    (as bs : Vector α n) (ha : a ≤ b) (hb : b < n)
    (hPerm : bs.toList.Perm as.toList)
    (hOut : ∀ t (ht : t < n), (t < a ∨ b < t) → bs[t] = as[t]) :
    ∀ k (hk : k < n), a ≤ k → k ≤ b → ∃ k', ∃ (_ : k' < n), a ≤ k' ∧ k' ≤ b ∧ bs[k] = as[k'] := by
  have hSplit : ∀ (v : Vector α n),
      v.toList = v.toList.take a ++ ((v.toList.drop a).take (b + 1 - a) ++ v.toList.drop (b + 1)) := by
    intro v
    have h1 : (v.toList.drop a).take (b + 1 - a) ++ v.toList.drop (b + 1) = v.toList.drop a := by
      have hd : v.toList.drop (b + 1) = (v.toList.drop a).drop (b + 1 - a) := by
        rw [List.drop_drop]; congr 1; omega
      rw [hd, List.take_append_drop]
    rw [h1, List.take_append_drop]
  have hTakeEq : bs.toList.take a = as.toList.take a := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < a := by simp at h1; omega
    have hin : i < n := by omega
    simp only [List.getElem_take]
    exact hOut i hin (Or.inl hi)
  have hDropEq : bs.toList.drop (b + 1) = as.toList.drop (b + 1) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hin : b + 1 + i < n := by simp at h1; omega
    simp only [List.getElem_drop]
    exact hOut (b + 1 + i) hin (Or.inr (by omega))
  have hMidPerm : ((bs.toList.drop a).take (b + 1 - a)).Perm ((as.toList.drop a).take (b + 1 - a)) := by
    rw [hSplit bs, hSplit as, hTakeEq, hDropEq] at hPerm
    exact (List.perm_append_right_iff _).mp ((List.perm_append_left_iff _).mp hPerm)
  intro k hk hak hkb
  have hMemB : bs[k] ∈ (bs.toList.drop a).take (b + 1 - a) := by
    rw [List.mem_iff_getElem]
    refine ⟨k - a, by simp; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop]
    have hidx : a + (k - a) = k := by omega
    simp [hidx]
  have hMemA : bs[k] ∈ (as.toList.drop a).take (b + 1 - a) := hMidPerm.mem_iff.mp hMemB
  rw [List.mem_iff_getElem] at hMemA
  rcases hMemA with ⟨d, hd, hEq⟩
  have hd' : d < b + 1 - a := by simp at hd; omega
  have hkn : a + d < n := by omega
  refine ⟨a + d, hkn, by omega, by omega, ?_⟩
  simp only [List.getElem_take, List.getElem_drop] at hEq
  exact hEq.symm

private def SliceSorted {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (as : Vector α n) : Prop :=
  ∀ p q (hp : p < n) (hq : q < n), lo ≤ p → p < q → q ≤ hi → lt as[q] as[p] = false

private theorem qpartition_loop_spec {α : Type} {n : Nat} (lt : α → α → Bool)
    (lo hi : Nat) (hlo : lo < n) (hhi : hi < n) (pivot : α)
    (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi)
    (hPiv : as[hi] = pivot)
    (hLt : ∀ t (ht : t < n), lo ≤ t → t < i → lt as[t] pivot = true)
    (hGe : ∀ t (ht : t < n), i ≤ t → t < k → lt as[t] pivot = false)
    (hWit : i < k ∨ ∃ m, ∃ (hm : m < n), k ≤ m ∧ m < hi ∧ lt as[m] pivot = false) :
    (@Array.qpartition.loop α n lt lo hi hhi pivot as i k ilo ik w).1.1 < hi ∧
    (@Array.qpartition.loop α n lt lo hi hhi pivot as i k ilo ik w).2.toList.Perm as.toList ∧
    (∀ t (ht : t < n), (t < lo ∨ hi < t) →
      (@Array.qpartition.loop α n lt lo hi hhi pivot as i k ilo ik w).2[t] = as[t]) ∧
    (@Array.qpartition.loop α n lt lo hi hhi pivot as i k ilo ik w).2[(@Array.qpartition.loop α n lt lo hi hhi pivot as i k ilo ik w).1.1]'(Nat.lt_of_le_of_lt (@Array.qpartition.loop α n lt lo hi hhi pivot as i k ilo ik w).1.2.2 hhi) = pivot ∧
    (∀ t (ht : t < n), lo ≤ t → t < (@Array.qpartition.loop α n lt lo hi hhi pivot as i k ilo ik w).1.1 →
      lt (@Array.qpartition.loop α n lt lo hi hhi pivot as i k ilo ik w).2[t] pivot = true) ∧
    (∀ t (ht : t < n), (@Array.qpartition.loop α n lt lo hi hhi pivot as i k ilo ik w).1.1 < t → t ≤ hi →
      lt (@Array.qpartition.loop α n lt lo hi hhi pivot as i k ilo ik w).2[t] pivot = false) := by
    unfold Array.qpartition.loop
    by_cases h : k < hi
    · simp only [h, ↓reduceDIte]
      by_cases hlk : lt as[k] pivot = true
      · simp only [hlk, ↓reduceIte]
        have hPiv' : (as.swap i k)[hi] = pivot := by
          rw [Vector.getElem_swap_of_ne (by omega) (by omega)]; exact hPiv
        have hLt' : ∀ t (ht : t < n), lo ≤ t → t < i + 1 → lt (as.swap i k)[t] pivot = true := by
          intro t ht h1 h2
          by_cases hti : t = i
          · subst hti; rw [Vector.getElem_swap_left]; exact hlk
          · rw [Vector.getElem_swap_of_ne (by omega) (by omega)]; exact hLt t ht h1 (by omega)
        have hGe' : ∀ t (ht : t < n), i + 1 ≤ t → t < k + 1 → lt (as.swap i k)[t] pivot = false := by
          intro t ht h1 h2
          by_cases htk : t = k
          · subst htk; rw [Vector.getElem_swap_right]; exact hGe i (by omega) (Nat.le_refl _) (by omega)
          · rw [Vector.getElem_swap_of_ne (by omega) (by omega)]; exact hGe t ht (by omega) (by omega)
        have hWit' : i + 1 < k + 1 ∨ ∃ m, ∃ (hm : m < n), k + 1 ≤ m ∧ m < hi ∧ lt (as.swap i k)[m] pivot = false := by
          rcases hWit with hlt | ⟨m, hm, hkm, hmhi, hmGe⟩
          · exact Or.inl (by omega)
          · have hmk : k < m := by
              apply Classical.byContradiction
              intro hle; have hEq : m = k := by omega
              subst hEq; rw [hlk] at hmGe; cases hmGe
            refine Or.inr ⟨m, hm, by omega, hmhi, ?_⟩
            rw [Vector.getElem_swap_of_ne (by omega) (by omega)]; exact hmGe
        have ih := qpartition_loop_spec lt lo hi hlo hhi pivot (as.swap i k) (i + 1) (k + 1)
          (by omega) (by omega) (by omega) hPiv' hLt' hGe' hWit'
        refine ⟨ih.1, ih.2.1.trans (vector_swap_perm as i k (by omega) (by omega)), ?_, ih.2.2.2⟩
        intro t ht hout
        rw [ih.2.2.1 t ht hout, Vector.getElem_swap_of_ne (by omega) (by omega)]
      · have hlkF : lt as[k] pivot = false := Bool.eq_false_iff.mpr hlk
        simp only [hlkF, Bool.false_eq_true, ↓reduceIte]
        have hGe' : ∀ t (ht : t < n), i ≤ t → t < k + 1 → lt as[t] pivot = false := by
          intro t ht h1 h2
          by_cases htk : t = k
          · subst htk; exact hlkF
          · exact hGe t ht h1 (by omega)
        exact qpartition_loop_spec lt lo hi hlo hhi pivot as i (k + 1) ilo (by omega) (by omega)
          hPiv hLt hGe' (Or.inl (by omega))
    · simp only [h, ↓reduceDIte]
      have hkeq : k = hi := by omega
      subst k
      have hiLt : i < hi := by
        rcases hWit with hlt | ⟨m, _, h1, h2, _⟩
        · exact hlt
        · omega
      refine ⟨hiLt, vector_swap_perm as i hi (by omega) hhi, ?_, ?_, ?_, ?_⟩
      · intro t ht hout; exact Vector.getElem_swap_of_ne (by omega) (by omega)
      · rw [Vector.getElem_swap_left]; exact hPiv
      · intro t ht h1 h2
        rw [Vector.getElem_swap_of_ne (by omega) (by omega)]; exact hLt t ht h1 h2
      · intro t ht h1 h2
        by_cases hthi : t = hi
        · subst hthi; rw [Vector.getElem_swap_right]; exact hGe i (by omega) (Nat.le_refl _) hiLt
        · rw [Vector.getElem_swap_of_ne (by omega) (by omega)]; exact hGe t ht (by omega) (by omega)
termination_by hi - k

private theorem qpartition_spec {α : Type} {n : Nat} (lt : α → α → Bool)
    (hirr : ∀ x, lt x x = false)
    (htrans : ∀ x y z, lt x y = true → lt y z = true → lt x z = true)
    (as : Vector α n) (lo hi : Nat) (hloHi : lo < hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition as lt lo hi (Nat.le_of_lt hloHi) hlo hhi).1.1 < hi ∧
    (Array.qpartition as lt lo hi (Nat.le_of_lt hloHi) hlo hhi).2.toList.Perm as.toList ∧
    (∀ t (ht : t < n), (t < lo ∨ hi < t) →
      (Array.qpartition as lt lo hi (Nat.le_of_lt hloHi) hlo hhi).2[t] = as[t]) ∧
    (∀ t (ht : t < n), lo ≤ t → t < (Array.qpartition as lt lo hi (Nat.le_of_lt hloHi) hlo hhi).1.1 →
      lt (Array.qpartition as lt lo hi (Nat.le_of_lt hloHi) hlo hhi).2[t]
        ((Array.qpartition as lt lo hi (Nat.le_of_lt hloHi) hlo hhi).2[(Array.qpartition as lt lo hi (Nat.le_of_lt hloHi) hlo hhi).1.1]'(Nat.lt_of_le_of_lt (Array.qpartition as lt lo hi (Nat.le_of_lt hloHi) hlo hhi).1.2.2 hhi)) = true) ∧
    (∀ t (ht : t < n), (Array.qpartition as lt lo hi (Nat.le_of_lt hloHi) hlo hhi).1.1 < t → t ≤ hi →
      lt (Array.qpartition as lt lo hi (Nat.le_of_lt hloHi) hlo hhi).2[t]
        ((Array.qpartition as lt lo hi (Nat.le_of_lt hloHi) hlo hhi).2[(Array.qpartition as lt lo hi (Nat.le_of_lt hloHi) hlo hhi).1.1]'(Nat.lt_of_le_of_lt (Array.qpartition as lt lo hi (Nat.le_of_lt hloHi) hlo hhi).1.2.2 hhi)) = false) := by
  have hasym : ∀ x y, lt x y = true → lt y x = false := by
    intro x y hxy
    cases hyx : lt y x with
    | false => rfl
    | true => have hxx := htrans x y x hxy hyx; rw [hirr] at hxx; cases hxx
  unfold Array.qpartition
  dsimp only
  let mid := (lo + hi) / 2
  have hMidLo : lo ≤ mid := by omega
  have hMidHi : mid < hi := by omega
  let as1 := if lt as[mid] as[lo] then as.swap lo mid else as
  have h1Perm : as1.toList.Perm as.toList := by
    dsimp only [as1]; split
    · exact vector_swap_perm as lo mid hlo (by omega)
    · exact List.Perm.refl _
  have h1Out : ∀ t (ht : t < n), (t < lo ∨ hi < t) → as1[t] = as[t] := by
    intro t ht hout; dsimp only [as1]; split
    · exact Vector.getElem_swap_of_ne (by omega) (by omega)
    · rfl
  let as2 := if lt as1[hi] as1[lo] then as1.swap lo hi else as1
  have h2Perm : as2.toList.Perm as1.toList := by
    dsimp only [as2]; split
    · exact vector_swap_perm as1 lo hi hlo hhi
    · exact List.Perm.refl _
  have h2Out : ∀ t (ht : t < n), (t < lo ∨ hi < t) → as2[t] = as1[t] := by
    intro t ht hout; dsimp only [as2]; split
    · exact Vector.getElem_swap_of_ne (by omega) (by omega)
    · rfl
  let as3 := if lt as2[mid] as2[hi] then as2.swap mid hi else as2
  have h3Perm : as3.toList.Perm as2.toList := by
    dsimp only [as3]; split
    · exact vector_swap_perm as2 mid hi (by omega) hhi
    · exact List.Perm.refl _
  have h3Out : ∀ t (ht : t < n), (t < lo ∨ hi < t) → as3[t] = as2[t] := by
    intro t ht hout; dsimp only [as3]; split
    · exact Vector.getElem_swap_of_ne (by omega) (by omega)
    · rfl
  have hMidGe : lt as3[mid] as3[hi] = false := by
    dsimp only [as3]
    split
    · rename_i hlt
      rw [Vector.getElem_swap_left, Vector.getElem_swap_right]
      exact hasym _ _ hlt
    · rename_i hnot
      exact Bool.eq_false_iff.mpr hnot
  have hLoop := qpartition_loop_spec lt lo hi hlo hhi as3[hi] as3 lo lo (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_of_lt hloHi) rfl (fun _ _ h1 h2 => by omega) (fun _ _ h1 h2 => by omega)
    (Or.inr ⟨mid, by omega, hMidLo, hMidHi, hMidGe⟩)
  refine ⟨hLoop.1, hLoop.2.1.trans (h3Perm.trans (h2Perm.trans h1Perm)), ?_, ?_, ?_⟩
  · intro t ht hout
    rw [hLoop.2.2.1 t ht hout, h3Out t ht hout, h2Out t ht hout, h1Out t ht hout]
  · intro t ht h1 h2
    rw [hLoop.2.2.2.1]; exact hLoop.2.2.2.2.1 t ht h1 h2
  · intro t ht h1 h2
    rw [hLoop.2.2.2.1]; exact hLoop.2.2.2.2.2 t ht h1 h2

private theorem qsort_sort_spec {α : Type} {n : Nat} (lt : α → α → Bool)
    (hirr : ∀ x, lt x x = false)
    (htrans : ∀ x y z, lt x y = true → lt y z = true → lt x z = true)
    (hweak : ∀ x y z, lt x y = false → lt y z = false → lt x z = false)
    (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qsort.sort lt as lo hi w hlo hhi).toList.Perm as.toList ∧
    (∀ t (ht : t < n), (t < lo ∨ hi < t) → (Array.qsort.sort lt as lo hi w hlo hhi)[t] = as[t]) ∧
    SliceSorted lt lo hi (Array.qsort.sort lt as lo hi w hlo hhi) := by
    have hasym : ∀ x y, lt x y = true → lt y x = false := by
      intro x y hxy
      cases hyx : lt y x with
      | false => rfl
      | true => have hxx := htrans x y x hxy hyx; rw [hirr] at hxx; cases hxx
    unfold Array.qsort.sort
    by_cases h1 : lo < hi
    · simp only [h1, ↓reduceDIte]
      have hPart := qpartition_spec lt hirr htrans as lo hi h1 hlo hhi
      let partRes := Array.qpartition as lt lo hi w hlo hhi
      have hPart' : partRes.1.1 < hi ∧
          partRes.2.toList.Perm as.toList ∧
          (∀ t (ht : t < n), (t < lo ∨ hi < t) → partRes.2[t] = as[t]) ∧
          (∀ t (ht : t < n), lo ≤ t → t < partRes.1.1 →
            lt partRes.2[t] (partRes.2[partRes.1.1]'(Nat.lt_of_le_of_lt partRes.1.2.2 hhi)) = true) ∧
          (∀ t (ht : t < n), partRes.1.1 < t → t ≤ hi →
            lt partRes.2[t] (partRes.2[partRes.1.1]'(Nat.lt_of_le_of_lt partRes.1.2.2 hhi)) = false) := hPart
      let mid := partRes.1.1
      let as1 := partRes.2
      have hmidLo : lo ≤ mid := partRes.1.2.1
      have hmidHi : mid ≤ hi := partRes.1.2.2
      have hmidLt : mid < hi := hPart'.1
      have hNotGe : ¬ (mid ≥ hi) := by omega
      change (if h₂ : mid ≥ hi then as1
              else Array.qsort.sort lt (Array.qsort.sort lt as1 lo mid hmidLo hlo (by omega)) (mid + 1) hi (by omega) (by omega) hhi).toList.Perm as.toList ∧
             (∀ t (ht : t < n), (t < lo ∨ hi < t) →
              (if h₂ : mid ≥ hi then as1
               else Array.qsort.sort lt (Array.qsort.sort lt as1 lo mid hmidLo hlo (by omega)) (mid + 1) hi (by omega) (by omega) hhi)[t] = as[t]) ∧
             SliceSorted lt lo hi
              (if h₂ : mid ≥ hi then as1
               else Array.qsort.sort lt (Array.qsort.sort lt as1 lo mid hmidLo hlo (by omega)) (mid + 1) hi (by omega) (by omega) hhi)
      simp only [hNotGe, ↓reduceDIte]
      have hLeft := qsort_sort_spec lt hirr htrans hweak as1 lo mid hmidLo hlo (by omega)
      let as2 := Array.qsort.sort lt as1 lo mid hmidLo hlo (by omega)
      have hRight := qsort_sort_spec lt hirr htrans hweak as2 (mid + 1) hi (by omega) (by omega) hhi
      let as3 := Array.qsort.sort lt as2 (mid + 1) hi (by omega) (by omega) hhi
      refine ⟨hRight.1.trans (hLeft.1.trans hPart'.2.1), ?_, ?_⟩
      · intro t ht hout
        rw [hRight.2.1 t ht (by omega), hLeft.2.1 t ht (by omega), hPart'.2.2.1 t ht hout]
      · intro p q hp hq hloP hpq hqHi
        by_cases hqMid : q ≤ mid
        · rw [hRight.2.1 p hp (Or.inl (by omega)), hRight.2.1 q hq (Or.inl (by omega))]
          exact hLeft.2.2 p q hp hq hloP hpq hqMid
        · by_cases hpMid : mid + 1 ≤ p
          · exact hRight.2.2 p q hp hq hpMid hpq hqHi
          · have hpLe : p ≤ mid := by omega
            have hqGe : mid + 1 ≤ q := by omega
            have hpEq : as3[p] = as2[p] := hRight.2.1 p hp (Or.inl (by omega))
            obtain ⟨p', hp'n, hp'1, hp'2, hp'Eq⟩ :=
              mem_subrange_of_perm_eq_outside lo mid as1 as2 hmidLo (by omega) hLeft.1 hLeft.2.1 p hp hloP hpLe
            obtain ⟨q', hq'n, hq'1, hq'2, hq'Eq⟩ :=
              mem_subrange_of_perm_eq_outside (mid + 1) hi as2 as3 (by omega) hhi hRight.1 hRight.2.1 q hq hqGe hqHi
            have hq'As1 : as2[q'] = as1[q'] := hLeft.2.1 q' hq'n (Or.inr (by omega))
            have hPivLeP : lt (as1[mid]'(by omega)) as3[p] = false := by
              rw [hpEq, hp'Eq]
              by_cases hpe : p' = mid
              · subst hpe; exact hirr _
              · exact hasym _ _ (hPart'.2.2.2.1 p' hp'n hp'1 (by omega))
            have hQGePiv : lt as3[q] (as1[mid]'(by omega)) = false := by
              rw [hq'Eq, hq'As1]
              exact hPart'.2.2.2.2 q' hq'n (by omega) hq'2
            exact hweak _ _ _ hQGePiv hPivLeP
    · simp only [h1, ↓reduceDIte]
      exact ⟨List.Perm.refl _, fun _ _ _ => trivial, fun _ _ _ _ _ _ _ => by omega⟩
termination_by hi - lo
decreasing_by
  all_goals
    dsimp only [mid, partRes] at hmidLo hmidLt
    omega

private theorem qsort_perm_and_pairwise {α : Type} (lt : α → α → Bool)
    (hirr : ∀ x, lt x x = false)
    (htrans : ∀ x y z, lt x y = true → lt y z = true → lt x z = true)
    (hweak : ∀ x y z, lt x y = false → lt y z = false → lt x z = false)
    (as : Array α) :
    (as.qsort lt).toList.Perm as.toList ∧
    (as.qsort lt).toList.Pairwise (fun x y => lt y x = false) := by
  unfold Array.qsort
  by_cases h0 : as.size = 0
  · simp only [h0, ↓reduceDIte]
    have hnil : as.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
    rw [hnil]; exact ⟨List.Perm.refl _, List.Pairwise.nil⟩
  · simp only [h0, ↓reduceDIte]
    have hPos : 0 < as.size := Nat.pos_of_ne_zero h0
    have hSpec := qsort_sort_spec lt hirr htrans hweak as.toVector
      (min 0 (as.size - 1)) (max (min 0 (as.size - 1)) (min (as.size - 1) (as.size - 1)))
      (by omega) (by omega) (by omega)
    refine ⟨by simpa [Vector.toList] using hSpec.1, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < as.size := by simpa using hi
    have hj' : j < as.size := by simpa using hj
    have hs := hSpec.2.2 i j hi' hj' (by omega) hij (by omega)
    simpa [Vector.toList] using hs

private theorem perm_pairwise_eq_of_key {α : Type} (key : α → Address) :
    ∀ {l₁ l₂ : List α},
      l₁.Perm l₂ →
      l₁.Pairwise (fun x y => addrLt (key y) (key x) = false) →
      l₂.Pairwise (fun x y => addrLt (key y) (key x) = false) →
      ((l₁.map key).Nodup ∨ Function.Injective key) →
      l₁ = l₂
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hP, _, _, _ => by cases hP.length_eq
  | _ :: _, [], hP, _, _, _ => by cases hP.length_eq
  | a :: r₁, b :: r₂, hP, hp1, hp2, hUniq => by
    rw [List.pairwise_cons] at hp1 hp2
    have haIn : a ∈ b :: r₂ := hP.mem_iff.mp (List.mem_cons_self ..)
    have hbIn : b ∈ a :: r₁ := hP.symm.mem_iff.mp (List.mem_cons_self ..)
    have hKeyEq : key a = key b := by
      apply Classical.byContradiction
      intro hne
      rcases List.mem_cons.mp haIn with rfl | haR2
      · exact hne rfl
      · rcases List.mem_cons.mp hbIn with rfl | hbR1
        · exact hne rfl
        · have h1 := hp2.1 a haR2
          have h2 := hp1.1 b hbR1
          rcases addrLt_trichotomy hne with hlt | hgt
          · rw [hlt] at h1; cases h1
          · rw [hgt] at h2; cases h2
    have hab : a = b := by
      rcases hUniq with hNd | hInj
      · rcases List.mem_cons.mp hbIn with hEq | hbR1
        · exact hEq.symm
        · exfalso
          rw [List.map_cons, List.nodup_cons] at hNd
          exact hNd.1 (hKeyEq ▸ List.mem_map.mpr ⟨b, hbR1, rfl⟩)
      · exact hInj hKeyEq
    subst hab
    have hP' : r₁.Perm r₂ := (List.perm_cons a).mp hP
    have hUniq' : (r₁.map key).Nodup ∨ Function.Injective key := by
      rcases hUniq with hNd | hInj
      · exact Or.inl (List.nodup_cons.mp (by simpa using hNd)).2
      · exact Or.inr hInj
    exact congrArg (a :: ·) (perm_pairwise_eq_of_key key hP' hp1.2 hp2.2 hUniq')

private def mapRangeChunksLocal {α : Type} (workers : Nat) (minChunk : Nat) (n : Nat) (f : Nat → α) :
    Array α :=
  if workers ≤ 1 || n ≤ minChunk then
    Ixon.CheckOrder.mapRangeAcc f 0 n (Array.emptyWithCapacity n)
  else
    let chunk := Nat.max minChunk ((n + workers - 1) / workers)
    let tasks := (Ixon.CheckOrder.rangesOf (chunk - 1) n 0).map fun (lo, hi) =>
      Task.spawn fun _ => Ixon.CheckOrder.mapRangeAcc f lo hi (Array.emptyWithCapacity (hi - lo))
    tasks.foldl (fun acc t => acc ++ t.get) (Array.emptyWithCapacity n)

private theorem mapRangeAcc_toList_local {α : Type} (f : Nat → α) (lo hi : Nat) (acc : Array α) :
    (Ixon.CheckOrder.mapRangeAcc f lo hi acc).toList =
      acc.toList ++ ((List.range (hi - lo)).map fun d => f (lo + d)) := by
  unfold Ixon.CheckOrder.mapRangeAcc
  by_cases h : lo < hi
  · simp only [h, ↓reduceIte]
    rw [mapRangeAcc_toList_local f (lo + 1) hi (acc.push (f lo))]
    have hsub : hi - lo = (hi - (lo + 1)) + 1 := by omega
    rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Array.toList_push, List.append_assoc, List.singleton_append, Function.comp_def,
      Nat.add_zero]
    congr 2
    apply List.map_congr_left
    intro d _
    congr 1; omega
  · simp only [h, ↓reduceIte]
    have h0 : hi - lo = 0 := by omega
    simp [h0]
termination_by hi - lo

private theorem rangesOf_flatten_local {α : Type} (l : List α) (step hi lo : Nat) :
    ((Ixon.CheckOrder.rangesOf step hi lo).map fun (a, b) => (l.drop a).take (b - a)).flatten =
      (l.drop lo).take (hi - lo) := by
  unfold Ixon.CheckOrder.rangesOf
  by_cases h : lo < hi
  · simp only [h, ↓reduceIte, List.map_cons, List.flatten_cons]
    have hMinLo : lo ≤ Nat.min hi (lo + step + 1) := Nat.le_min.mpr ⟨Nat.le_of_lt h, by omega⟩
    have hMinHi : Nat.min hi (lo + step + 1) ≤ hi := Nat.min_le_left _ _
    rw [rangesOf_flatten_local l step hi (Nat.min hi (lo + step + 1))]
    have hmid : l.drop (Nat.min hi (lo + step + 1)) =
        (l.drop lo).drop (Nat.min hi (lo + step + 1) - lo) := by
      rw [List.drop_drop]; congr 1; omega
    rw [hmid]
    have hadd : hi - lo = (Nat.min hi (lo + step + 1) - lo) + (hi - Nat.min hi (lo + step + 1)) := by omega
    rw [hadd, List.take_add]
  · simp only [h, ↓reduceIte, List.map_nil, List.flatten_nil]
    have h0 : hi - lo = 0 := by omega
    rw [h0, List.take_zero]
termination_by hi - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

private theorem rangesOf_hi_le_local (step m lo : Nat) (_hlo : lo ≤ m) :
    ∀ p ∈ Ixon.CheckOrder.rangesOf step m lo, p.2 ≤ m := by
  intro p hp
  unfold Ixon.CheckOrder.rangesOf at hp
  by_cases h : lo < m
  · simp only [h, ↓reduceIte, List.mem_cons] at hp
    rcases hp with rfl | hrest
    · exact Nat.min_le_left _ _
    · exact rangesOf_hi_le_local step m (Nat.min m (lo + step + 1)) (Nat.min_le_left _ _) p hrest
  · simp [h] at hp
termination_by m - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

private theorem mapRangeChunksLocal_toList {α : Type} (workers minChunk n : Nat) (f : Nat → α) :
    (mapRangeChunksLocal workers minChunk n f).toList = (List.range n).map f := by
  have hFoldApp : ∀ (ts : List (Task (Array α))) (acc : Array α),
      (ts.foldl (fun a t => a ++ t.get) acc).toList = acc.toList ++ (ts.map fun t => t.get.toList).flatten := by
    intro ts
    induction ts with
    | nil => intro _; simp
    | cons t rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
      rw [ih (acc ++ t.get), Array.toList_append, List.append_assoc]
  unfold mapRangeChunksLocal
  split
  · rw [mapRangeAcc_toList_local]
    simp
  · rw [hFoldApp]
    have hE : (Array.emptyWithCapacity n : Array α).toList = [] := rfl
    rw [hE, List.nil_append, List.map_map]
    have hSlice : ((Ixon.CheckOrder.rangesOf (Nat.max minChunk ((n + workers - 1) / workers) - 1) n 0).map
        (fun x => (Task.spawn fun _ => Ixon.CheckOrder.mapRangeAcc f x.1 x.2 (Array.emptyWithCapacity (x.2 - x.1))).get.toList)) =
        ((Ixon.CheckOrder.rangesOf (Nat.max minChunk ((n + workers - 1) / workers) - 1) n 0).map
        (fun x => (((List.range n).map f).drop x.1).take (x.2 - x.1))) := by
      apply List.map_congr_left
      intro p hp
      have hle := rangesOf_hi_le_local _ n 0 (Nat.zero_le _) p hp
      rw [spawn_get_eq, mapRangeAcc_toList_local]
      have hE2 : (Array.emptyWithCapacity (p.2 - p.1) : Array α).toList = [] := rfl
      rw [hE2, List.nil_append]
      refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
      simp
    have hComp : (fun (t : Task (Array α)) => t.get.toList) ∘
        (fun (x : Nat × Nat) => Task.spawn fun _ => Ixon.CheckOrder.mapRangeAcc f x.1 x.2 (Array.emptyWithCapacity (x.2 - x.1))) =
        fun x => (Task.spawn fun _ => Ixon.CheckOrder.mapRangeAcc f x.1 x.2 (Array.emptyWithCapacity (x.2 - x.1))).get.toList := rfl
    rw [hComp, hSlice, rangesOf_flatten_local]
    simp only [List.drop_zero, Nat.sub_zero]
    rw [List.take_of_length_le (by simp)]

private theorem addrLtFrom_step_eq (d : Nat) {a b : Address} (ha : d < a.hash.size) (hb : d < b.hash.size)
    (hd : a.hash[d]! = b.hash[d]!) :
    Ixon.CheckOrder.addrLtFrom (d + 1) a b = Ixon.CheckOrder.addrLtFrom d a b := by
  unfold Ixon.CheckOrder.addrLtFrom
  conv => rhs; unfold Ixon.CheckOrder.addrLtFrom.go
  have hpos : d < min a.hash.size b.hash.size := by omega
  simp only [hpos, ↓reduceDIte, hd, uint8_not_lt_self, ↓reduceIte]

private theorem byteArray_getElemBang_eq_getBang (ba : ByteArray) (d : Nat) :
    ba[d]! = ba.get! d := by
  by_cases h : d < ba.size
  · rw [getElem!_pos ba d h]; simp [ByteArray.get!, h]; rfl
  · rw [getElem!_neg ba d h]; simp [ByteArray.get!, h]

/-- Allocate 256 distinct empty buckets via a `for`-style loop with `(cap + (i &&& 1))`
so Lean/LLVM never shares or CSE-hoists a single array across buckets (zero COW!). -/
private def initBuckets256 {α : Type} (cap : Nat) : Array (Array α) :=
  go 0 (Array.emptyWithCapacity 256)
where
  go (i : Nat) (acc : Array (Array α)) : Array (Array α) :=
    if i < 256 then go (i + 1) (acc.push (Array.emptyWithCapacity (cap + (i &&& 1)))) else acc
  termination_by 256 - i

private theorem initBuckets256_go_spec {α : Type} (cap : Nat) :
    ∀ (i : Nat) (_hi : i ≤ 256) (acc : Array (Array α)),
      acc.size = i → (∀ j (hj : j < acc.size), acc[j] = #[]) →
      (initBuckets256.go cap i acc).size = 256 ∧
      (∀ j (hj : j < (initBuckets256.go cap i acc).size), (initBuckets256.go cap i acc)[j] = #[]) := by
  intro i _hi acc hsz hEmpty
  unfold initBuckets256.go
  by_cases hlt : i < 256
  · simp only [hlt, ↓reduceIte]
    refine initBuckets256_go_spec cap (i + 1) hlt _ (by simp [hsz]) fun j hj => ?_
    by_cases hjlt : j < acc.size
    · rw [Array.getElem_push_lt hjlt]; exact hEmpty j hjlt
    · have hjeq : j = acc.size := by simp at hj; omega
      subst hjeq; rw [Array.getElem_push_eq]; rfl
  · simp only [hlt, ↓reduceIte]
    exact ⟨by omega, hEmpty⟩
termination_by i => 256 - i

private theorem initBuckets256_size {α : Type} (cap : Nat) :
    (initBuckets256 (α := α) cap).size = 256 :=
  (initBuckets256_go_spec cap 0 (Nat.zero_le _) (Array.emptyWithCapacity 256) rfl (fun _ h => nomatch h)).1

private theorem initBuckets256_get {α : Type} (cap : Nat) (j : Nat) (hj : j < 256) :
    (initBuckets256 (α := α) cap)[j]'(by rw [initBuckets256_size]; exact hj) = #[] :=
  (initBuckets256_go_spec cap 0 (Nat.zero_le _) (Array.emptyWithCapacity 256) rfl (fun _ h => nomatch h)).2 j
    (by
      have hsz : (initBuckets256.go (α := α) cap 0 (Array.emptyWithCapacity 256)).size = 256 :=
        initBuckets256_size (α := α) cap
      omega)

private theorem initBuckets256_flatten {α : Type} (cap : Nat) :
    ((initBuckets256 (α := α) cap).toList.map Array.toList).flatten = [] := by
  rw [List.flatten_eq_nil_iff]
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  rw [List.mem_iff_getElem] at hy
  rcases hy with ⟨i, hi, rfl⟩
  have hsz := initBuckets256_size (α := α) cap
  have hi2 : i < 256 := by simpa [hsz] using hi
  have hAt : (initBuckets256 (α := α) cap).toList[i]'hi = (initBuckets256 (α := α) cap)[i]'(by rw [hsz]; exact hi2) := rfl
  rw [hAt, initBuckets256_get cap i hi2]

private def splitDisjoint256_takeOne {α : Type} (bkts : Array (Array α)) (hsz : bkts.size = 256)
    (i hi : Nat) (acc : Array (Array α)) :
    Array (Array α) × { a : Array (Array α) // a.size = 256 } :=
  if _ : i < hi then
    if hi256 : i < 256 then
      let b := bkts[i]'(by omega)
      let bkts' := bkts.set i #[] (by omega)
      splitDisjoint256_takeOne bkts' (by simp [bkts', hsz]) (i + 1) hi (acc.push b)
    else (acc, ⟨bkts, hsz⟩)
  else (acc, ⟨bkts, hsz⟩)
termination_by hi - i

private def splitDisjoint256_go {α : Type} (step : Nat) (hStep : 0 < step) (lo : Nat)
    (bkts : Array (Array α)) (hsz : bkts.size = 256)
    (acc : Array (Array (Array α))) : Array (Array (Array α)) :=
  if _ : lo < 256 then
    let hi := Nat.min 256 (lo + step)
    let (sl, ⟨bkts', hsz'⟩) := splitDisjoint256_takeOne bkts hsz lo hi (Array.emptyWithCapacity (hi - lo))
    splitDisjoint256_go step hStep hi bkts' hsz' (acc.push sl)
  else acc
termination_by 256 - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

/-- Split 256 buckets into `≤ min numChunks 8` DISJOINT sub-arrays by moving each
bucket out (`set i #[]`), so each worker task captures ONLY its own ~32 buckets
(eliminating cross-task `lean_mark_mt` across the whole `buckets` array). -/
private def splitDisjoint256 {α : Type} (numChunks : Nat) (bkts : Array (Array α))
    (hsz : bkts.size = 256) : Array (Array (Array α)) :=
  let nc := Nat.max 1 (Nat.min numChunks 8)
  let step := (256 + nc - 1) / nc
  have hStepPos : 0 < step := by
    have hnc1 : 1 ≤ nc := Nat.le_max_left _ _
    exact Nat.div_pos (by omega) (by omega)
  splitDisjoint256_go step hStepPos 0 bkts hsz (Array.emptyWithCapacity nc)

private theorem splitDisjoint256_takeOne_spec {α : Type}
    (bkts : Array (Array α)) (hsz : bkts.size = 256) (i hi : Nat) (hhi : hi ≤ 256)
    (acc : Array (Array α)) :
    let res := splitDisjoint256_takeOne bkts hsz i hi acc
    res.1.toList = acc.toList ++ (bkts.toList.drop i).take (hi - i) ∧
    (∀ k (hk : k < 256), hi ≤ k → res.2.1[k]'(by rw [res.2.2]; exact hk) = bkts[k]'(by omega)) := by
  unfold splitDisjoint256_takeOne
  by_cases h : i < hi
  · have hi256 : i < 256 := by omega
    simp only [h, hi256, ↓reduceDIte]
    let b := bkts[i]'(by omega)
    let bkts' := bkts.set i #[] (by omega)
    have hsz' : bkts'.size = 256 := by simp [bkts', hsz]
    have ih := splitDisjoint256_takeOne_spec bkts' hsz' (i + 1) hi hhi (acc.push b)
    have hDropEq : (bkts'.toList.drop (i + 1)).take (hi - (i + 1)) =
        (bkts.toList.drop (i + 1)).take (hi - (i + 1)) := by
      refine List.ext_getElem (by simp [hsz, hsz']) fun j h1 h2 => ?_
      have hj : i + 1 + j < 256 := by simp [hsz'] at h1; omega
      simp only [List.getElem_take, List.getElem_drop]
      change bkts'[i + 1 + j]'(by omega) = bkts[i + 1 + j]'(by omega)
      dsimp only [bkts']
      exact Array.getElem_set_ne _ _ (by omega)
    have hDropHead : (bkts.toList.drop i).take (hi - i) = b :: (bkts.toList.drop (i + 1)).take (hi - (i + 1)) := by
      have hlen : i < bkts.toList.length := by simp [hsz]; omega
      rw [List.drop_eq_getElem_cons hlen]
      have hSub : hi - i = (hi - (i + 1)) + 1 := by omega
      rw [hSub, List.take_succ_cons]; rfl
    refine ⟨?_, ?_⟩
    · rw [ih.1, Array.toList_push, List.append_assoc, List.singleton_append, hDropEq, hDropHead]
    · intro k hk hge
      rw [ih.2 k hk hge]
      dsimp only [bkts']
      exact Array.getElem_set_ne _ _ (by omega)
  · simp only [h, ↓reduceDIte]
    have h0 : hi - i = 0 := by omega
    exact ⟨by simp [h0], fun _ _ _ => trivial⟩
termination_by hi - i

private theorem splitDisjoint256_go_spec {α : Type} (step : Nat) (hStep : 0 < step) :
    ∀ (lo : Nat) (bkts : Array (Array α)) (hsz : bkts.size = 256) (acc : Array (Array (Array α))),
      ((splitDisjoint256_go step hStep lo bkts hsz acc).toList.map Array.toList).flatten =
      (acc.toList.map Array.toList).flatten ++ bkts.toList.drop lo := by
  intro lo bkts hsz acc
  unfold splitDisjoint256_go
  by_cases hlo : lo < 256
  · simp only [hlo, ↓reduceDIte]
    let hi := Nat.min 256 (lo + step)
    have hhi : hi ≤ 256 := Nat.min_le_left _ _
    have hT := splitDisjoint256_takeOne_spec bkts hsz lo hi hhi (Array.emptyWithCapacity (hi - lo))
    generalize hRes : splitDisjoint256_takeOne bkts hsz lo hi (Array.emptyWithCapacity (hi - lo)) = res at hT ⊢
    rcases res with ⟨sl, ⟨bkts', hsz'⟩⟩
    dsimp only at hT ⊢
    rw [splitDisjoint256_go_spec step hStep hi bkts' hsz' (acc.push sl)]
    have hDropRest : bkts'.toList.drop hi = bkts.toList.drop hi := by
      refine List.ext_getElem (by simp [hsz, hsz']) fun j h1 h2 => ?_
      have hj : hi + j < 256 := by simp [hsz'] at h1; omega
      simp only [List.getElem_drop]
      exact hT.2 (hi + j) hj (by omega)
    have hE : (Array.emptyWithCapacity (hi - lo) : Array (Array α)).toList = [] := rfl
    rw [Array.toList_push, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton,
        hT.1, hE, List.nil_append, hDropRest, List.append_assoc]
    have hMid : bkts.toList.drop hi = (bkts.toList.drop lo).drop (hi - lo) := by
      rw [List.drop_drop]; congr 1; simp only [hi, Nat.min_def]; split <;> omega
    rw [hMid, List.take_append_drop]
  · simp only [hlo, ↓reduceDIte]
    have hNil : bkts.toList.drop lo = [] := List.drop_eq_nil_of_le (by simp [hsz]; omega)
    rw [hNil, List.append_nil]
termination_by lo => 256 - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

private theorem splitDisjoint256_flatten {α : Type} (numChunks : Nat) (bkts : Array (Array α))
    (hsz : bkts.size = 256) :
    ((splitDisjoint256 numChunks bkts hsz).toList.map Array.toList).flatten = bkts.toList := by
  unfold splitDisjoint256
  dsimp only
  rw [splitDisjoint256_go_spec]
  have hE : (Array.emptyWithCapacity (Nat.max 1 (Nat.min numChunks 8)) : Array (Array (Array α))).toList = [] := rfl
  simp only [hE, List.map_nil, List.flatten_nil, List.nil_append, List.drop_zero]

/-- Proof-only insertion-sort invariant: prefix `[0..bound]` is sorted except element `j`
is moving left from `bound` (all elements strictly right of `j` are `≥ xs[j]`). -/
private def InsHoleInv {α : Type} (lt : α → α → Bool) (bound j : Nat) (xs : Array α) : Prop :=
  (∀ p q (hp : p < xs.size) (hq : q < xs.size), p < q → q ≤ bound → p ≠ j → q ≠ j → lt xs[q] xs[p] = false) ∧
  (∀ q (hq : q < xs.size) (hj : j < xs.size), j < q → q ≤ bound → lt xs[q] xs[j] = false)

private theorem insInsert_step_swap {α : Type} {lt : α → α → Bool}
    (hasym : ∀ x y, lt x y = true → lt y x = false)
    {xs : Array α} {bound j : Nat} (hj : j < xs.size) (hpos : 0 < j) (hjb : j ≤ bound)
    (hInv : InsHoleInv lt bound j xs)
    (hLt : lt xs[j] (xs[j - 1]'(by omega)) = true) :
    InsHoleInv lt bound (j - 1) (xs.swap (j - 1) j (by omega) hj) := by
  let xs' := xs.swap (j - 1) j (by omega) hj
  have hSz : xs'.size = xs.size := Array.size_swap
  have hGet : ∀ k (hk : k < xs'.size),
      xs'[k] = if k = j - 1 then xs[j] else if k = j then xs[j - 1]'(by omega) else xs[k]'(by omega) := by
    intro k hk
    by_cases hk1 : k = j - 1
    · subst hk1; simp [xs']
    · by_cases hk2 : k = j
      · subst hk2; simp [xs', hk1]
      · simp [xs', hk1, hk2]
  refine ⟨fun p q hp hq hpq hqb hpne hqne => ?_, fun q hq hj' hlt hqb => ?_⟩
  · have hp0 : p < xs.size := by rw [← hSz]; exact hp
    have hq0 : q < xs.size := by rw [← hSz]; exact hq
    rw [hGet q hq, hGet p hp]
    simp only [hpne, hqne, ↓reduceIte]
    by_cases hqj : q = j
    · subst q
      have hpne2 : p ≠ j := by omega
      simp only [↓reduceIte, hpne2]
      exact hInv.1 p (j - 1) hp0 (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hpj : p = j
      · subst p
        simp only [hqj, ↓reduceIte]
        exact hInv.1 (j - 1) q (by omega) hq0 (by omega) hqb (by omega) hqj
      · simp only [hqj, hpj, ↓reduceIte]
        exact hInv.1 p q hp0 hq0 hpq hqb hpj hqj
  · have hq0 : q < xs.size := by rw [← hSz]; exact hq
    rw [hGet q hq, hGet (j - 1) hj']
    have hqne1 : q ≠ j - 1 := by omega
    simp only [hqne1, ↓reduceIte]
    by_cases hqj : q = j
    · subst q; simp only [↓reduceIte]; exact hasym _ _ hLt
    · simp only [hqj, ↓reduceIte]
      exact hInv.2 q hq0 hj (by omega) hqb

private theorem insInsert_done {α : Type} {lt : α → α → Bool}
    (hweak : ∀ x y z, lt x y = false → lt y z = false → lt x z = false)
    {xs : Array α} {bound j : Nat} (hj : j < xs.size) (hjb : j ≤ bound)
    (hInv : InsHoleInv lt bound j xs)
    (hStop : j = 0 ∨ (∃ hpos : 0 < j, lt xs[j] (xs[j - 1]'(by omega)) = false)) :
    ∀ p q (hp : p < xs.size) (hq : q < xs.size), p < q → q ≤ bound → lt xs[q] xs[p] = false := by
  intro p q hp hq hpq hqb
  by_cases hpj : p = j
  · subst p; exact hInv.2 q hq hj hpq hqb
  · by_cases hqj : q = j
    · subst q
      rcases hStop with rfl | ⟨hpos, hF⟩
      · omega
      · by_cases hp1 : p = j - 1
        · subst p; exact hF
        · have hPrev := hInv.1 p (j - 1) hp (by omega) (by omega) (by omega) (by omega) (by omega)
          exact hweak _ _ _ hF hPrev
    · exact hInv.1 p q hp hq hpq hqb hpj hqj

/-- Monomorphic in-place insertion step for `Address × ByteArray` (ZERO `lean_apply_2`!). -/
private def insInsertPairFrom (d : Nat) (xs : Array (Address × ByteArray)) (j : Nat)
    (hj : j < xs.size) : Array (Address × ByteArray) :=
  if hpos : 0 < j then
    let prev := xs[j - 1]'(by omega)
    let cur := xs[j]'hj
    if Ixon.CheckOrder.addrLtFrom d cur.1 prev.1 then
      let xs' := xs.swap (j - 1) j (by omega) hj
      insInsertPairFrom d xs' (j - 1) (by rw [Array.size_swap]; omega)
    else xs
  else xs
termination_by j

private theorem insInsertPairFrom_size (d : Nat) :
    ∀ (j : Nat) (xs : Array (Address × ByteArray)) (hj : j < xs.size),
      (insInsertPairFrom d xs j hj).size = xs.size := by
  intro j xs hj
  unfold insInsertPairFrom
  by_cases hpos : 0 < j
  · simp only [hpos, ↓reduceDIte]
    by_cases hlt : Ixon.CheckOrder.addrLtFrom d (xs[j]'hj).1 (xs[j - 1]'(by omega)).1 = true
    · simp only [hlt, ↓reduceIte]
      exact (insInsertPairFrom_size d (j - 1) _ _).trans Array.size_swap
    · simp [hlt]
  · simp only [hpos, ↓reduceDIte]
termination_by j => j

private theorem insInsertPairFrom_spec (d : Nat) (bound : Nat) :
    ∀ (j : Nat) (xs : Array (Address × ByteArray)) (hj : j < xs.size),
      j ≤ bound →
      InsHoleInv (fun a b : Address × ByteArray => Ixon.CheckOrder.addrLtFrom d a.1 b.1) bound j xs →
      let res := insInsertPairFrom d xs j hj
      res.size = xs.size ∧ res.toList.Perm xs.toList ∧
      (∀ t (ht : t < xs.size), bound < t → res.toList[t]? = some xs[t]) ∧
      (∀ p q (hp : p < res.size) (hq : q < res.size), p < q → q ≤ bound →
        Ixon.CheckOrder.addrLtFrom d res[q].1 res[p].1 = false) := by
  intro j xs hj hjb hInv
  have hasym : ∀ a b : Address × ByteArray,
      Ixon.CheckOrder.addrLtFrom d a.1 b.1 = true → Ixon.CheckOrder.addrLtFrom d b.1 a.1 = false := by
    intro a b hab
    cases hba : Ixon.CheckOrder.addrLtFrom d b.1 a.1 with
    | false => rfl
    | true => have hxx := addrLtFrom_trans d hab hba; rw [addrLtFrom_irrefl] at hxx; cases hxx
  dsimp only
  unfold insInsertPairFrom
  by_cases hpos : 0 < j
  · simp only [hpos, ↓reduceDIte]
    by_cases hlt : Ixon.CheckOrder.addrLtFrom d (xs[j]'hj).1 (xs[j - 1]'(by omega)).1 = true
    · simp only [hlt, ↓reduceIte]
      let xs' := xs.swap (j - 1) j (by omega) hj
      have hInv' := insInsert_step_swap hasym hj hpos hjb hInv hlt
      have ih := insInsertPairFrom_spec d bound (j - 1) xs' (by rw [Array.size_swap]; omega) (by omega) hInv'
      refine ⟨ih.1.trans Array.size_swap,
        ih.2.1.trans (Array.perm_iff_toList_perm.mp (Array.swap_perm (by omega) hj)), ?_, ih.2.2.2⟩
      intro t ht hbt
      have ht' : t < xs'.size := by rw [Array.size_swap]; exact ht
      rw [ih.2.2.1 t ht' hbt]
      congr 1
      have hne1 : t ≠ j - 1 := by omega
      have hne2 : t ≠ j := by omega
      simp [xs', hne1, hne2]
    · have hltF : Ixon.CheckOrder.addrLtFrom d (xs[j]'hj).1 (xs[j - 1]'(by omega)).1 = false :=
        Bool.eq_false_iff.mpr hlt
      simp only [hltF, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, List.Perm.refl _, fun t ht _ => by
        rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact ht)]; rfl,
        @insInsert_done _ (fun a b : Address × ByteArray => Ixon.CheckOrder.addrLtFrom d a.1 b.1)
          (fun _ _ _ h1 h2 => addrLtFrom_neg_trans d h1 h2) xs bound j hj hjb hInv (Or.inr ⟨hpos, hltF⟩)⟩
  · simp only [hpos, ↓reduceDIte]
    exact ⟨trivial, List.Perm.refl _, fun t ht _ => by
      rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact ht)]; rfl,
      @insInsert_done _ (fun a b : Address × ByteArray => Ixon.CheckOrder.addrLtFrom d a.1 b.1)
        (fun _ _ _ h1 h2 => addrLtFrom_neg_trans d h1 h2) xs bound j hj hjb hInv (Or.inl (by omega))⟩
termination_by j => j

private def insSortPairsFromGo (d : Nat) (xs : Array (Address × ByteArray)) (i : Nat) :
    Array (Address × ByteArray) :=
  if hlt : i < xs.size then
    have _ : (insInsertPairFrom d xs i hlt).size = xs.size := insInsertPairFrom_size d i xs hlt
    insSortPairsFromGo d (insInsertPairFrom d xs i hlt) (i + 1)
  else xs
termination_by xs.size - i

private def insSortPairsFrom (d : Nat) (xs : Array (Address × ByteArray)) :
    Array (Address × ByteArray) :=
  insSortPairsFromGo d xs 1

private theorem insSortPairsFromGo_spec (d : Nat) :
    ∀ (k i : Nat) (xs : Array (Address × ByteArray)),
      xs.size - i = k →
      (∀ p q (hp : p < xs.size) (hq : q < xs.size), p < q → q < i →
        Ixon.CheckOrder.addrLtFrom d xs[q].1 xs[p].1 = false) →
      (insSortPairsFromGo d xs i).toList.Perm xs.toList ∧
      (insSortPairsFromGo d xs i).toList.Pairwise
        (fun x y => Ixon.CheckOrder.addrLtFrom d y.1 x.1 = false) := by
  intro k
  induction k with
  | zero =>
    intro i xs hk hSorted
    unfold insSortPairsFromGo
    have hGe : ¬ (i < xs.size) := by omega
    simp only [hGe, ↓reduceDIte]
    refine ⟨List.Perm.refl _, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    exact hSorted p q (by simpa using hp) (by simpa using hq) hpq (by simp at hq; omega)
  | succ k ih =>
    intro i xs hk hSorted
    unfold insSortPairsFromGo
    have hlt : i < xs.size := by omega
    simp only [hlt, ↓reduceDIte]
    have hInv : InsHoleInv (fun a b : Address × ByteArray => Ixon.CheckOrder.addrLtFrom d a.1 b.1) i i xs :=
      ⟨fun p q hp hq hpq hqb _ hqne => hSorted p q hp hq hpq (by omega),
       fun _ _ _ h1 h2 => by omega⟩
    have hIns := insInsertPairFrom_spec d i i xs hlt (Nat.le_refl _) hInv
    have hNext := ih (i + 1) (insInsertPairFrom d xs i hlt) (by rw [hIns.1]; omega)
      (fun p q hp hq hpq hqi => hIns.2.2.2 p q hp hq hpq (by omega))
    exact ⟨hNext.1.trans hIns.2.1, hNext.2⟩

private theorem insSortPairsFrom_spec (d : Nat) (xs : Array (Address × ByteArray)) :
    (insSortPairsFrom d xs).toList.Perm xs.toList ∧
    (insSortPairsFrom d xs).toList.Pairwise
      (fun x y => Ixon.CheckOrder.addrLtFrom d y.1 x.1 = false) :=
  insSortPairsFromGo_spec d (xs.size - 1) 1 xs rfl (fun _ _ _ _ hpq hq1 => by omega)

/-- Monomorphic in-place insertion step for `Address` (ZERO `lean_apply_2`!). -/
private def insInsertAddrFrom (d : Nat) (xs : Array Address) (j : Nat)
    (hj : j < xs.size) : Array Address :=
  if hpos : 0 < j then
    let prev := xs[j - 1]'(by omega)
    let cur := xs[j]'hj
    if Ixon.CheckOrder.addrLtFrom d cur prev then
      let xs' := xs.swap (j - 1) j (by omega) hj
      insInsertAddrFrom d xs' (j - 1) (by rw [Array.size_swap]; omega)
    else xs
  else xs
termination_by j

private theorem insInsertAddrFrom_size (d : Nat) :
    ∀ (j : Nat) (xs : Array Address) (hj : j < xs.size),
      (insInsertAddrFrom d xs j hj).size = xs.size := by
  intro j xs hj
  unfold insInsertAddrFrom
  by_cases hpos : 0 < j
  · simp only [hpos, ↓reduceDIte]
    by_cases hlt : Ixon.CheckOrder.addrLtFrom d (xs[j]'hj) (xs[j - 1]'(by omega)) = true
    · simp only [hlt, ↓reduceIte]
      exact (insInsertAddrFrom_size d (j - 1) _ _).trans Array.size_swap
    · simp [hlt]
  · simp only [hpos, ↓reduceDIte]
termination_by j => j

private theorem insInsertAddrFrom_spec (d : Nat) (bound : Nat) :
    ∀ (j : Nat) (xs : Array Address) (hj : j < xs.size),
      j ≤ bound →
      InsHoleInv (Ixon.CheckOrder.addrLtFrom d) bound j xs →
      let res := insInsertAddrFrom d xs j hj
      res.size = xs.size ∧ res.toList.Perm xs.toList ∧
      (∀ t (ht : t < xs.size), bound < t → res.toList[t]? = some xs[t]) ∧
      (∀ p q (hp : p < res.size) (hq : q < res.size), p < q → q ≤ bound →
        Ixon.CheckOrder.addrLtFrom d res[q] res[p] = false) := by
  intro j xs hj hjb hInv
  have hasym : ∀ a b : Address,
      Ixon.CheckOrder.addrLtFrom d a b = true → Ixon.CheckOrder.addrLtFrom d b a = false := by
    intro a b hab
    cases hba : Ixon.CheckOrder.addrLtFrom d b a with
    | false => rfl
    | true => have hxx := addrLtFrom_trans d hab hba; rw [addrLtFrom_irrefl] at hxx; cases hxx
  dsimp only
  unfold insInsertAddrFrom
  by_cases hpos : 0 < j
  · simp only [hpos, ↓reduceDIte]
    by_cases hlt : Ixon.CheckOrder.addrLtFrom d (xs[j]'hj) (xs[j - 1]'(by omega)) = true
    · simp only [hlt, ↓reduceIte]
      let xs' := xs.swap (j - 1) j (by omega) hj
      have hInv' := insInsert_step_swap hasym hj hpos hjb hInv hlt
      have ih := insInsertAddrFrom_spec d bound (j - 1) xs' (by rw [Array.size_swap]; omega) (by omega) hInv'
      refine ⟨ih.1.trans Array.size_swap,
        ih.2.1.trans (Array.perm_iff_toList_perm.mp (Array.swap_perm (by omega) hj)), ?_, ih.2.2.2⟩
      intro t ht hbt
      have ht' : t < xs'.size := by rw [Array.size_swap]; exact ht
      rw [ih.2.2.1 t ht' hbt]
      congr 1
      have hne1 : t ≠ j - 1 := by omega
      have hne2 : t ≠ j := by omega
      simp [xs', hne1, hne2]
    · have hltF : Ixon.CheckOrder.addrLtFrom d (xs[j]'hj) (xs[j - 1]'(by omega)) = false :=
        Bool.eq_false_iff.mpr hlt
      simp only [hltF, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, List.Perm.refl _, fun t ht _ => by
        rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact ht)]; rfl,
        @insInsert_done _ (Ixon.CheckOrder.addrLtFrom d)
          (fun _ _ _ h1 h2 => addrLtFrom_neg_trans d h1 h2) xs bound j hj hjb hInv (Or.inr ⟨hpos, hltF⟩)⟩
  · simp only [hpos, ↓reduceDIte]
    exact ⟨trivial, List.Perm.refl _, fun t ht _ => by
      rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact ht)]; rfl,
      @insInsert_done _ (Ixon.CheckOrder.addrLtFrom d)
        (fun _ _ _ h1 h2 => addrLtFrom_neg_trans d h1 h2) xs bound j hj hjb hInv (Or.inl (by omega))⟩
termination_by j => j

private def insSortAddrsFromGo (d : Nat) (xs : Array Address) (i : Nat) : Array Address :=
  if hlt : i < xs.size then
    have _ : (insInsertAddrFrom d xs i hlt).size = xs.size := insInsertAddrFrom_size d i xs hlt
    insSortAddrsFromGo d (insInsertAddrFrom d xs i hlt) (i + 1)
  else xs
termination_by xs.size - i

private def insSortAddrsFrom (d : Nat) (xs : Array Address) : Array Address :=
  insSortAddrsFromGo d xs 1

private theorem insSortAddrsFromGo_spec (d : Nat) :
    ∀ (k i : Nat) (xs : Array Address),
      xs.size - i = k →
      (∀ p q (hp : p < xs.size) (hq : q < xs.size), p < q → q < i →
        Ixon.CheckOrder.addrLtFrom d xs[q] xs[p] = false) →
      (insSortAddrsFromGo d xs i).toList.Perm xs.toList ∧
      (insSortAddrsFromGo d xs i).toList.Pairwise
        (fun x y => Ixon.CheckOrder.addrLtFrom d y x = false) := by
  intro k
  induction k with
  | zero =>
    intro i xs hk hSorted
    unfold insSortAddrsFromGo
    have hGe : ¬ (i < xs.size) := by omega
    simp only [hGe, ↓reduceDIte]
    refine ⟨List.Perm.refl _, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    exact hSorted p q (by simpa using hp) (by simpa using hq) hpq (by simp at hq; omega)
  | succ k ih =>
    intro i xs hk hSorted
    unfold insSortAddrsFromGo
    have hlt : i < xs.size := by omega
    simp only [hlt, ↓reduceDIte]
    have hInv : InsHoleInv (Ixon.CheckOrder.addrLtFrom d) i i xs :=
      ⟨fun p q hp hq hpq hqb _ hqne => hSorted p q hp hq hpq (by omega),
       fun _ _ _ h1 h2 => by omega⟩
    have hIns := insInsertAddrFrom_spec d i i xs hlt (Nat.le_refl _) hInv
    have hNext := ih (i + 1) (insInsertAddrFrom d xs i hlt) (by rw [hIns.1]; omega)
      (fun p q hp hq hpq hqi => hIns.2.2.2 p q hp hq hpq (by omega))
    exact ⟨hNext.1.trans hIns.2.1, hNext.2⟩

private theorem insSortAddrsFrom_spec (d : Nat) (xs : Array Address) :
    (insSortAddrsFrom d xs).toList.Perm xs.toList ∧
    (insSortAddrsFrom d xs).toList.Pairwise
      (fun x y => Ixon.CheckOrder.addrLtFrom d y x = false) :=
  insSortAddrsFromGo_spec d (xs.size - 1) 1 xs rfl (fun _ _ _ _ hpq hq1 => by omega)

/-- Shared proof helper for moving bucket `b` out, pushing `p`, and writing it back. -/
private theorem bucket_set_push_perm {α : Type} (bkts : Array (Array α)) (hsz : bkts.size = 256)
    (b : Nat) (hb : b < 256) (p : α) :
    let arr := bkts[b]'(by omega)
    let bkts1 := bkts.set b #[] (by omega)
    let bkts2 := bkts1.set b (arr.push p) (by simp [bkts1, hsz]; omega)
    (bkts2.toList.map Array.toList).flatten.Perm (p :: (bkts.toList.map Array.toList).flatten) ∧
    (∀ j (hj : j < 256), bkts2[j]'(by simp [bkts2, bkts1, hsz]; omega) =
      if j = b then (bkts[b]'(by omega)).push p else bkts[j]'(by omega)) := by
  intro arr bkts1 bkts2
  have hsz2 : bkts2.size = 256 := by simp [bkts2, bkts1, hsz]
  have hGet : ∀ j (hj : j < 256), bkts2[j]'(by omega) =
      if j = b then (bkts[b]'(by omega)).push p else bkts[j]'(by omega) := by
    intro j hj
    by_cases hjb : j = b
    · subst hjb; simp [bkts2, arr]
    · simp only [hjb, ↓reduceIte, bkts2, bkts1]
      rw [Array.getElem_set_ne (h := Ne.symm hjb), Array.getElem_set_ne (h := Ne.symm hjb)]
      simp [hsz]; omega
  refine ⟨?_, hGet⟩
  have hFlatSplit : ∀ (a : Array (Array α)) (idx : Nat) (hidx : idx < a.size),
      (a.toList.map Array.toList).flatten =
      ((a.toList.take idx).map Array.toList).flatten ++ a[idx].toList ++
      ((a.toList.drop (idx + 1)).map Array.toList).flatten := by
    intro a idx hidx
    have hDrop : a.toList.drop idx = a[idx] :: a.toList.drop (idx + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hidx)]; rfl
    conv => lhs; rw [← List.take_append_drop idx a.toList, hDrop]
    simp [List.append_assoc]
  have hTakeEq : bkts2.toList.take b = bkts.toList.take b := by
    refine List.ext_getElem (by simp [hsz, hsz2]) fun j h1 h2 => ?_
    have hj : j < b := by simp at h1; omega
    simp only [List.getElem_take]
    change bkts2[j]'(by omega) = bkts[j]'(by omega)
    rw [hGet j (by omega)]; simp [Nat.ne_of_lt hj]
  have hDropEq : bkts2.toList.drop (b + 1) = bkts.toList.drop (b + 1) := by
    refine List.ext_getElem (by simp [hsz, hsz2]) fun j h1 h2 => ?_
    have hj : b + 1 + j < 256 := by simp [hsz2] at h1; omega
    simp only [List.getElem_drop]
    change bkts2[b + 1 + j]'(by omega) = bkts[b + 1 + j]'(by omega)
    rw [hGet (b + 1 + j) hj]; simp [show b + 1 + j ≠ b by omega]
  rw [hFlatSplit bkts2 b (by omega), hFlatSplit bkts b (by omega), hTakeEq, hDropEq]
  have hAtB : bkts2[b]'(by omega) = (bkts[b]'(by omega)).push p := by rw [hGet b hb]; simp
  rw [hAtB, Array.toList_push]
  have hP1 : ((bkts[b]'(by omega)).toList ++ [p]).Perm (p :: (bkts[b]'(by omega)).toList) := by simp
  let pfx := ((bkts.toList.take b).map Array.toList).flatten
  let sfx := ((bkts.toList.drop (b + 1)).map Array.toList).flatten
  have hP2 : (pfx ++ ((bkts[b]'(by omega)).toList ++ [p]) ++ sfx).Perm
      (pfx ++ (p :: (bkts[b]'(by omega)).toList) ++ sfx) :=
    List.Perm.append_right sfx (List.Perm.append_left pfx hP1)
  have hMid' : (pfx ++ (p :: (bkts[b]'(by omega)).toList) ++ sfx).Perm
      (p :: (pfx ++ (bkts[b]'(by omega)).toList ++ sfx)) := by
    simp [List.append_assoc, List.perm_middle]
  exact hP2.trans hMid'

/-- Shared proof helper: combining `short` (`size = d`) and 256 sorted buckets
(sorted by `addrLtFrom (d + 1)`) yields `Perm` and `Pairwise (addrLtFrom d ... = false)`. -/
private theorem radix_combine_spec {α : Type} (d : Nat) (key : α → Address)
    (xs short : Array α) (bkts : Array (Array α)) (hsz : bkts.size = 256)
    (f : Array α → Array α)
    (hPerm : (short.toList ++ (bkts.toList.map Array.toList).flatten).Perm xs.toList)
    (hShort : ∀ a ∈ short.toList, (key a).hash.size = d)
    (hBkts : ∀ b (hb : b < 256), ∀ a ∈ (bkts[b]'(by omega)).toList,
      d < (key a).hash.size ∧ ((key a).hash.get! d).toNat = b)
    (hF : ∀ b (hb : b < 256),
      (f (bkts[b]'(by omega))).toList.Perm (bkts[b]'(by omega)).toList ∧
      (f (bkts[b]'(by omega))).toList.Pairwise
        (fun x y => Ixon.CheckOrder.addrLtFrom (d + 1) (key y) (key x) = false)) :
    let out := short.toList ++ (bkts.toList.map fun bk => (f bk).toList).flatten
    out.Perm xs.toList ∧
    out.Pairwise (fun x y => Ixon.CheckOrder.addrLtFrom d (key y) (key x) = false) := by
  intro out
  have hBkMap : bkts.toList.map (fun bk => (f bk).toList) =
      (List.range 256).map fun b => if hb : b < 256 then (f (bkts[b]'(by omega))).toList else [] := by
    refine List.ext_getElem (by simp [hsz]) fun i h1 h2 => ?_
    have hi : i < 256 := by simp [hsz] at h1; omega
    simp only [List.getElem_map, List.getElem_range, hi, ↓reduceDIte]; rfl
  have hBkRaw : bkts.toList.map Array.toList =
      (List.range 256).map fun b => if hb : b < 256 then (bkts[b]'(by omega)).toList else [] := by
    refine List.ext_getElem (by simp [hsz]) fun i h1 h2 => ?_
    have hi : i < 256 := by simp [hsz] at h1; omega
    simp only [List.getElem_map, List.getElem_range, hi, ↓reduceDIte]; rfl
  have hFlatPerm : ((bkts.toList.map fun bk => (f bk).toList).flatten).Perm
      (bkts.toList.map Array.toList).flatten := by
    rw [hBkMap, hBkRaw]
    have hGen : ∀ (ks : List Nat) (hks : ∀ k ∈ ks, k < 256),
        ((ks.map fun b => if hb : b < 256 then (f (bkts[b]'(by omega))).toList else []).flatten).Perm
        ((ks.map fun b => if hb : b < 256 then (bkts[b]'(by omega)).toList else []).flatten) := by
      intro ks
      induction ks with
      | nil => intro _; exact List.Perm.refl _
      | cons k rest ih =>
        intro hks
        have hk := hks k (List.mem_cons_self ..)
        simp only [List.map_cons, List.flatten_cons, hk, ↓reduceDIte]
        exact (hF k hk).1.append (ih fun j hj => hks j (List.mem_cons_of_mem _ hj))
    exact hGen (List.range 256) (fun k hk => List.mem_range.mp hk)
  have hOutPerm : out.Perm xs.toList :=
    (List.Perm.append_left short.toList hFlatPerm).trans hPerm
  have hShortPw : short.toList.Pairwise (fun x y => Ixon.CheckOrder.addrLtFrom d (key y) (key x) = false) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    have h1 := hShort _ (List.getElem_mem hi)
    have h2 := hShort _ (List.getElem_mem hj)
    unfold Ixon.CheckOrder.addrLtFrom Ixon.CheckOrder.addrLtFrom.go
    have hNotLt : ¬ (d < min (key short.toList[j]).hash.size (key short.toList[i]).hash.size) := by omega
    have hNotSz : ¬ ((key short.toList[j]).hash.size < (key short.toList[i]).hash.size) := by omega
    simp only [hNotLt, ↓reduceDIte, hNotSz, decide_false]
  have hBucketSpec : ∀ b (hb : b < 256),
      (f (bkts[b]'(by omega))).toList.Pairwise (fun x y => Ixon.CheckOrder.addrLtFrom d (key y) (key x) = false) ∧
      (∀ a ∈ (f (bkts[b]'(by omega))).toList, d < (key a).hash.size ∧ ((key a).hash.get! d).toNat = b) := by
    intro b hb
    have hMem : ∀ a ∈ (f (bkts[b]'(by omega))).toList, d < (key a).hash.size ∧ ((key a).hash.get! d).toNat = b :=
      fun a ha => hBkts b hb a ((hF b hb).1.mem_iff.mp ha)
    refine ⟨?_, hMem⟩
    have hPw1 := (hF b hb).2
    rw [List.pairwise_iff_getElem] at hPw1 ⊢
    intro i j hi hj hij
    have hxi := hMem _ (List.getElem_mem hi)
    have hxj := hMem _ (List.getElem_mem hj)
    have hbd : (key (f (bkts[b]'(by omega))).toList[j]).hash[d]! =
        (key (f (bkts[b]'(by omega))).toList[i]).hash[d]! := by
      rw [byteArray_getElemBang_eq_getBang, byteArray_getElemBang_eq_getBang]
      apply uint8_eq_of_toNat_eq; rw [hxj.2, hxi.2]
    rw [← addrLtFrom_step_eq d hxj.1 hxi.1 hbd]
    exact hPw1 i j hi hj hij
  have hBucketsPw : ∀ (start len : Nat), start + len ≤ 256 →
      (((List.range' start len 1).map fun b =>
          if hb : b < 256 then (f (bkts[b]'(by omega))).toList else []).flatten).Pairwise
        (fun x y => Ixon.CheckOrder.addrLtFrom d (key y) (key x) = false) := by
    intro start len
    induction len generalizing start with
    | zero => intro _; simp
    | succ len ih =>
      intro hle
      have hs : start < 256 := by omega
      rw [List.range'_succ, List.map_cons, List.flatten_cons, List.pairwise_append]
      simp only [hs, ↓reduceDIte]
      refine ⟨(hBucketSpec start hs).1, ih (start + 1) (by omega), ?_⟩
      intro x hx y hy
      rw [List.mem_flatten] at hy
      rcases hy with ⟨l, hl, hyl⟩
      rw [List.mem_map] at hl
      rcases hl with ⟨b2, hb2Mem, rfl⟩
      rw [List.mem_range'] at hb2Mem
      rcases hb2Mem with ⟨k, hk, rfl⟩
      have hb2Lt : start + 1 + 1 * k < 256 := by omega
      simp only [hb2Lt, ↓reduceDIte] at hyl
      have hxSpec := (hBucketSpec start hs).2 x hx
      have hySpec := (hBucketSpec _ hb2Lt).2 y hyl
      have hLtB : (key x).hash[d]! < (key y).hash[d]! := by
        rw [byteArray_getElemBang_eq_getBang, byteArray_getElemBang_eq_getBang]
        show ((key x).hash.get! d).toNat < ((key y).hash.get! d).toNat
        rw [hxSpec.2, hySpec.2]; omega
      unfold Ixon.CheckOrder.addrLtFrom Ixon.CheckOrder.addrLtFrom.go
      have hPosMin : d < min (key y).hash.size (key x).hash.size := by omega
      have hNotLt : ¬ ((key y).hash[d]! < (key x).hash[d]!) := Nat.not_lt.mpr (Nat.le_of_lt hLtB)
      simp only [hPosMin, ↓reduceDIte, hNotLt, ↓reduceIte, hLtB]
  have hOutPw : out.Pairwise (fun x y => Ixon.CheckOrder.addrLtFrom d (key y) (key x) = false) := by
    dsimp only [out]
    rw [List.pairwise_append, hBkMap, List.range_eq_range']
    refine ⟨hShortPw, hBucketsPw 0 256 (Nat.le_refl _), ?_⟩
    intro x hx y hy
    rw [List.mem_flatten] at hy
    rcases hy with ⟨l, hl, hyl⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨b2, hb2Mem, rfl⟩
    rw [List.mem_range'] at hb2Mem
    rcases hb2Mem with ⟨k, hk, rfl⟩
    have hb2Lt : 0 + 1 * k < 256 := by omega
    simp only [hb2Lt, ↓reduceDIte] at hyl
    have hxD := hShort x hx
    have hyPos := ((hBucketSpec _ hb2Lt).2 y hyl).1
    unfold Ixon.CheckOrder.addrLtFrom Ixon.CheckOrder.addrLtFrom.go
    have hNotLt : ¬ (d < min (key y).hash.size (key x).hash.size) := by omega
    have hNotSz : ¬ ((key y).hash.size < (key x).hash.size) := by omega
    simp only [hNotLt, ↓reduceDIte, hNotSz, decide_false]
  exact ⟨hOutPerm, hOutPw⟩

private theorem foldl_append_toList {α : Type} :
    ∀ (bs : List (Array α)) (acc : Array α),
      (bs.foldl (fun a b => a ++ b) acc).toList = acc.toList ++ (bs.map Array.toList).flatten
  | [], _ => by simp
  | b :: rest, acc => by
    simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
    rw [foldl_append_toList rest (acc ++ b), Array.toList_append, List.append_assoc]

/-- Monomorphic byte-`d` scatter for `Array (Address × ByteArray)` (ZERO `Array.modify` closure!). -/
private def scatterPairsByByte (d : Nat) (xs : Array (Address × ByteArray)) (cap : Nat) :
    Array (Address × ByteArray) × { b : Array (Array (Address × ByteArray)) // b.size = 256 } :=
  go 0 #[] (initBuckets256 cap) (initBuckets256_size cap)
where
  go (i : Nat) (short : Array (Address × ByteArray))
      (bkts : Array (Array (Address × ByteArray))) (hsz : bkts.size = 256) :
      Array (Address × ByteArray) × { b : Array (Array (Address × ByteArray)) // b.size = 256 } :=
    if hlt : i < xs.size then
      let p := xs[i]
      let h := p.1.hash
      if h.size ≤ d then
        go (i + 1) (short.push p) bkts hsz
      else
        let b := (h.get! d).toNat
        have hb : b < 256 := UInt8.toNat_lt _
        let arr := bkts[b]'(by omega)
        let bkts1 := bkts.set b #[] (by omega)
        let bkts2 := bkts1.set b (arr.push p) (by simp [bkts1, hsz]; omega)
        go (i + 1) short bkts2 (by simp [bkts2, bkts1, hsz])
    else (short, ⟨bkts, hsz⟩)
  termination_by xs.size - i

private theorem scatterPairsByByte_go_spec (d : Nat) (xs : Array (Address × ByteArray)) :
    ∀ (i : Nat) (short : Array (Address × ByteArray))
      (bkts : Array (Array (Address × ByteArray))) (hsz : bkts.size = 256),
      (∀ a ∈ short.toList, a.1.hash.size ≤ d) →
      (∀ b (hb : b < 256), ∀ a ∈ (bkts[b]'(by omega)).toList, d < a.1.hash.size ∧ (a.1.hash.get! d).toNat = b) →
      let res := scatterPairsByByte.go d xs i short bkts hsz
      (res.1.toList ++ (res.2.1.toList.map Array.toList).flatten).Perm
        (xs.toList.drop i ++ short.toList ++ (bkts.toList.map Array.toList).flatten) ∧
      (∀ a ∈ res.1.toList, a.1.hash.size ≤ d) ∧
      (∀ b (hb : b < 256), ∀ a ∈ (res.2.1[b]'(by rw [res.2.2]; exact hb)).toList,
        d < a.1.hash.size ∧ (a.1.hash.get! d).toNat = b) := by
  intro i short bkts hsz hShort hBkts
  unfold scatterPairsByByte.go
  by_cases hlt : i < xs.size
  · simp only [hlt, ↓reduceDIte]
    have hDrop : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]; rfl
    rw [hDrop]
    by_cases hle : xs[i].1.hash.size ≤ d
    · simp only [hle, ↓reduceIte]
      have ih := scatterPairsByByte_go_spec d xs (i + 1) (short.push xs[i]) bkts hsz
        (fun a ha => by
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at ha
          rcases ha with ha | rfl
          · exact hShort a ha
          · exact hle) hBkts
      refine ⟨ih.1.trans ?_, ih.2.1, ih.2.2⟩
      simp only [Array.toList_push, List.append_assoc]
      have hMid : (short.toList ++ (xs[i] :: (bkts.toList.map Array.toList).flatten)).Perm
          (xs[i] :: (short.toList ++ (bkts.toList.map Array.toList).flatten)) := List.perm_middle
      simpa [List.append_assoc] using (List.Perm.append_left (xs.toList.drop (i + 1)) hMid).trans List.perm_middle
    · simp only [hle, ↓reduceIte]
      let b := (xs[i].1.hash.get! d).toNat
      have hb : b < 256 := UInt8.toNat_lt _
      let bkts1 := bkts.set b #[] (by omega)
      let bkts2 := bkts1.set b ((bkts[b]'(by omega)).push xs[i]) (by simp [bkts1, hsz]; omega)
      have hStep := bucket_set_push_perm bkts hsz b hb xs[i]
      have ih := scatterPairsByByte_go_spec d xs (i + 1) short bkts2 (by simp [bkts2, bkts1, hsz]) hShort
        (fun j hj a ha => by
          rw [hStep.2 j hj] at ha
          by_cases hjb : j = b
          · subst hjb
            simp only [↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at ha
            rcases ha with ha | rfl
            · exact hBkts b hb a ha
            · exact ⟨by omega, rfl⟩
          · simp only [hjb, ↓reduceIte] at ha; exact hBkts j hj a ha)
      refine ⟨ih.1.trans ?_, ih.2.1, ih.2.2⟩
      have hp1 := List.Perm.append_left (xs.toList.drop (i + 1) ++ short.toList) hStep.1
      have hp2 : (xs.toList.drop (i + 1) ++ short.toList ++ xs[i] :: (bkts.toList.map Array.toList).flatten).Perm
          (xs[i] :: (xs.toList.drop (i + 1) ++ short.toList ++ (bkts.toList.map Array.toList).flatten)) :=
        List.perm_middle
      have hp3 : (xs.toList.drop (i + 1) ++ short.toList ++ (bkts2.toList.map Array.toList).flatten).Perm
          (xs[i] :: (xs.toList.drop (i + 1) ++ short.toList ++ (bkts.toList.map Array.toList).flatten)) :=
        hp1.trans hp2
      simpa only [List.append_assoc, List.cons_append] using hp3
  · simp only [hlt, ↓reduceDIte]
    have hNil : xs.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hNil, List.nil_append]
    exact ⟨List.Perm.refl _, hShort, hBkts⟩
termination_by i => xs.size - i

private def sortPairSubBucket2 (sb : Array (Address × ByteArray)) : Array (Address × ByteArray) :=
  if sb.size ≤ 1 then sb
  else if h2 : sb.size = 2 then
    let a := sb[0]'(by omega)
    let b := sb[1]'(by omega)
    if Ixon.CheckOrder.addrLtFrom 2 b.1 a.1 then #[b, a] else sb
  else if sb.size ≤ 32 then insSortPairsFrom 2 sb
  else sb.qsort fun a b => Ixon.CheckOrder.addrLtFrom 2 a.1 b.1

private theorem sortPairSubBucket2_spec (sb : Array (Address × ByteArray)) :
    (sortPairSubBucket2 sb).toList.Perm sb.toList ∧
    (sortPairSubBucket2 sb).toList.Pairwise
      (fun x y => Ixon.CheckOrder.addrLtFrom 2 y.1 x.1 = false) := by
  unfold sortPairSubBucket2
  by_cases h1 : sb.size ≤ 1
  · simp only [h1, ↓reduceIte]
    refine ⟨List.Perm.refl _, ?_⟩
    rw [List.pairwise_iff_getElem]; intro p q hp hq hpq; simp at hq; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : sb.size = 2
    · simp only [h2, ↓reduceDIte]
      have hList : sb.toList = [sb[0]'(by omega), sb[1]'(by omega)] := by
        cases sb with
        | mk l =>
          cases l with
          | nil => simp at h2
          | cons a r =>
            cases r with
            | nil => simp at h2
            | cons b r2 =>
              cases r2 with
              | nil => rfl
              | cons _ _ => simp at h2
      by_cases hlt : Ixon.CheckOrder.addrLtFrom 2 (sb[1]'(by omega)).1 (sb[0]'(by omega)).1 = true
      · simp only [hlt, ↓reduceIte, hList]
        have hAsym : Ixon.CheckOrder.addrLtFrom 2 (sb[0]'(by omega)).1 (sb[1]'(by omega)).1 = false := by
          cases hrev : Ixon.CheckOrder.addrLtFrom 2 (sb[0]'(by omega)).1 (sb[1]'(by omega)).1 with
          | false => rfl
          | true => have hx := addrLtFrom_trans 2 hlt hrev; rw [addrLtFrom_irrefl] at hx; cases hx
        exact ⟨List.Perm.swap _ _ [], by simp [hAsym]⟩
      · have hltF : Ixon.CheckOrder.addrLtFrom 2 (sb[1]'(by omega)).1 (sb[0]'(by omega)).1 = false :=
          Bool.eq_false_iff.mpr hlt
        simp only [hltF, Bool.false_eq_true, ↓reduceIte, hList]
        exact ⟨List.Perm.refl _, by simp [hltF]⟩
    · simp only [h2, ↓reduceDIte]
      by_cases h32 : sb.size ≤ 32
      · simp only [h32, ↓reduceIte]; exact insSortPairsFrom_spec 2 sb
      · simp only [h32, ↓reduceIte]
        exact qsort_perm_and_pairwise (fun a b : Address × ByteArray => Ixon.CheckOrder.addrLtFrom 2 a.1 b.1)
          (fun x => addrLtFrom_irrefl 2 x.1)
          (fun _ _ _ h1 h2 => addrLtFrom_trans 2 h1 h2)
          (fun _ _ _ h1 h2 => addrLtFrom_neg_trans 2 h1 h2) sb

/-- Monomorphic byte-1 radix + insertion sort for one byte-0 bucket of `Address × ByteArray`. -/
private def sortPairBucket1 (bk : Array (Address × ByteArray)) : Array (Address × ByteArray) :=
  if bk.size ≤ 32 then insSortPairsFrom 1 bk
  else
    let (short, ⟨subs, _⟩) := scatterPairsByByte 1 bk 4
    subs.foldl (fun acc sb =>
      if sb.size == 0 then acc
      else if h1 : sb.size == 1 then acc.push (sb[0]'(by have := eq_of_beq h1; omega))
      else acc ++ sortPairSubBucket2 sb) (Array.emptyWithCapacity bk.size ++ short)

private theorem sortPairBucket1_spec (bk : Array (Address × ByteArray))
    (hPos : ∀ a ∈ bk.toList, 0 < a.1.hash.size) :
    (sortPairBucket1 bk).toList.Perm bk.toList ∧
    (sortPairBucket1 bk).toList.Pairwise
      (fun x y => Ixon.CheckOrder.addrLtFrom 1 y.1 x.1 = false) := by
  unfold sortPairBucket1
  by_cases h32 : bk.size ≤ 32
  · simp only [h32, ↓reduceIte]; exact insSortPairsFrom_spec 1 bk
  · simp only [h32, ↓reduceIte]
    have hSc := scatterPairsByByte_go_spec 1 bk 0 #[] (initBuckets256 4) (initBuckets256_size 4)
      (fun _ h => nomatch h) (fun b hb a ha => by rw [initBuckets256_get 4 b hb] at ha; simp at ha)
    generalize hRes : scatterPairsByByte 1 bk 4 = res
    change scatterPairsByByte.go 1 bk 0 #[] (initBuckets256 4) (initBuckets256_size 4) = res at hRes
    rw [hRes] at hSc
    rcases res with ⟨short, ⟨subs, hSubSz⟩⟩
    dsimp only at hSc ⊢
    simp only [List.drop_zero, List.append_nil, initBuckets256_flatten] at hSc
    have hShort1 : ∀ a ∈ short.toList, a.1.hash.size = 1 := by
      intro a ha
      have hle := hSc.2.1 a ha
      have hmem : a ∈ bk.toList := hSc.1.mem_iff.mp (List.mem_append_left _ ha)
      have hgt := hPos a hmem
      omega
    have hStepEq : ∀ (sbs : List (Array (Address × ByteArray))) (acc : Array (Address × ByteArray)),
        (sbs.foldl (fun acc sb =>
          if sb.size == 0 then acc
          else if h1 : sb.size == 1 then acc.push (sb[0]'(by have := eq_of_beq h1; omega))
          else acc ++ sortPairSubBucket2 sb) acc).toList =
        acc.toList ++ (sbs.map fun sb => (sortPairSubBucket2 sb).toList).flatten := by
      intro sbs
      induction sbs with
      | nil => intro _; simp
      | cons sb rest ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
        rw [ih]
        by_cases h0 : (sb.size == 0) = true
        · simp only [h0, ↓reduceIte]
          have hsz0 : sb.size = 0 := eq_of_beq h0
          have hNil : (sortPairSubBucket2 sb).toList = [] := by
            have hp := (sortPairSubBucket2_spec sb).1
            exact List.eq_nil_of_length_eq_zero (by rw [hp.length_eq]; simpa using hsz0)
          simp [hNil]
        · have h0F : (sb.size == 0) = false := Bool.eq_false_iff.mpr h0
          simp only [h0F, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : (sb.size == 1) = true
          · simp only [h1, ↓reduceDIte, Array.toList_push, List.append_assoc, List.singleton_append]
            have hsz1 : sb.size = 1 := eq_of_beq h1
            have hSing : (sortPairSubBucket2 sb).toList = [sb[0]'(by omega)] := by
              unfold sortPairSubBucket2
              have hle1 : sb.size ≤ 1 := by omega
              simp only [hle1, ↓reduceIte]
              cases sb with
              | mk l =>
                cases l with
                | nil => simp at hsz1
                | cons a r => cases r with | nil => rfl | cons _ _ => simp at hsz1
            rw [hSing]; simp
          · have h1F : (sb.size == 1) = false := Bool.eq_false_iff.mpr h1
            simp only [h1F, Bool.false_eq_true, ↓reduceDIte, Array.toList_append, List.append_assoc]
    rw [← Array.foldl_toList, hStepEq]
    have hE : (Array.emptyWithCapacity bk.size : Array (Address × ByteArray)).toList = [] := rfl
    simp only [Array.toList_append, hE, List.nil_append]
    exact radix_combine_spec 1 Prod.fst bk short subs hSubSz sortPairSubBucket2
      hSc.1 hShort1 hSc.2.2 (fun b hb => sortPairSubBucket2_spec _)

/-- Monomorphic parallel 2-level MSD radix + insertion sort for `Array (Address × ByteArray)`:
ZERO `lean_apply_2`, ZERO `Array.replicate` COW, ≤ `min workers 8` disjoint bucket chunks
(ZERO whole-`buckets` `lean_mark_mt`!), and zero `Task.spawn` when `workers ≤ 1`. -/
private def sortPairsByAddr (workers : Nat) (xs : Array (Address × ByteArray)) :
    Array (Address × ByteArray) :=
  if xs.size ≤ 32 then insSortPairsFrom 0 xs
  else
    let cap := xs.size / 220 + 8
    let (short, ⟨bkts, hsz⟩) := scatterPairsByByte 0 xs cap
    if workers ≤ 1 || xs.size ≤ 2048 then
      bkts.foldl (fun acc bk => acc ++ sortPairBucket1 bk) (Array.emptyWithCapacity xs.size ++ short)
    else
      let chunks := splitDisjoint256 workers bkts hsz
      let chunkCap := xs.size / Nat.max 1 chunks.size + 256
      let tasks := chunks.map fun ch =>
        Task.spawn fun _ => ch.foldl (fun acc bk => acc ++ sortPairBucket1 bk) (Array.emptyWithCapacity chunkCap)
      tasks.foldl (fun acc t => acc ++ t.get) (Array.emptyWithCapacity xs.size ++ short)

private theorem sortPairsByAddr_eq_qsort [BEq Ordering] [LawfulBEq Ordering]
    (workers : Nat) (xs : Array (Address × ByteArray))
    (hUniq : (xs.toList.map Prod.fst).Nodup) :
    sortPairsByAddr workers xs =
      xs.qsort fun a b => a.1.cmpBytes b.1 == .lt := by
  have hLtEq : (fun a b : Address × ByteArray => a.1.cmpBytes b.1 == .lt) =
      (fun a b => addrLt a.1 b.1) :=
    funext fun a => funext fun b => (addrLt_eq_cmpBytes a.1 b.1).symm
  rw [hLtEq]
  have hQSpec := qsort_perm_and_pairwise (fun a b : Address × ByteArray => addrLt a.1 b.1)
    (fun x => addrLt_irrefl x.1)
    (fun _ _ _ h1 h2 => addrLtFrom_trans 0 h1 h2)
    (fun _ _ _ h1 h2 => addrLtFrom_neg_trans 0 h1 h2) xs
  have hSpec : (sortPairsByAddr workers xs).toList.Perm xs.toList ∧
      (sortPairsByAddr workers xs).toList.Pairwise (fun x y => addrLt y.1 x.1 = false) := by
    unfold sortPairsByAddr
    by_cases h32 : xs.size ≤ 32
    · simp only [h32, ↓reduceIte]; exact insSortPairsFrom_spec 0 xs
    · simp only [h32, ↓reduceIte]
      have hSc := scatterPairsByByte_go_spec 0 xs 0 #[] (initBuckets256 (xs.size / 220 + 8))
        (initBuckets256_size (xs.size / 220 + 8))
        (fun _ h => nomatch h) (fun b hb a ha => by rw [initBuckets256_get _ b hb] at ha; simp at ha)
      generalize hRes : scatterPairsByByte 0 xs (xs.size / 220 + 8) = res
      change scatterPairsByByte.go 0 xs 0 #[] (initBuckets256 (xs.size / 220 + 8))
        (initBuckets256_size (xs.size / 220 + 8)) = res at hRes
      rw [hRes] at hSc
      rcases res with ⟨short, ⟨bkts, hsz⟩⟩
      dsimp only at hSc ⊢
      simp only [List.drop_zero, List.append_nil, initBuckets256_flatten] at hSc
      have hShort0 : ∀ a ∈ short.toList, a.1.hash.size = 0 := fun a ha => Nat.eq_zero_of_le_zero (hSc.2.1 a ha)
      have hBase := radix_combine_spec 0 Prod.fst xs short bkts hsz sortPairBucket1
        hSc.1 hShort0 hSc.2.2 (fun b hb => sortPairBucket1_spec _ (fun a ha => (hSc.2.2 b hb a ha).1))
      have hFoldMap : ∀ (bs : List (Array (Address × ByteArray))) (acc : Array (Address × ByteArray)),
          (bs.foldl (fun a bk => a ++ sortPairBucket1 bk) acc).toList =
          acc.toList ++ (bs.map fun bk => (sortPairBucket1 bk).toList).flatten := by
        intro bs; induction bs with
        | nil => intro _; simp
        | cons bk rest ih =>
          intro acc; simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
          rw [ih, Array.toList_append, List.append_assoc]
      by_cases hPar : (workers ≤ 1 || xs.size ≤ 2048) = true
      · simp only [hPar, ↓reduceIte]
        have hOut : (bkts.foldl (fun acc bk => acc ++ sortPairBucket1 bk)
            (Array.emptyWithCapacity xs.size ++ short)).toList =
            short.toList ++ (bkts.toList.map fun bk => (sortPairBucket1 bk).toList).flatten := by
          rw [← Array.foldl_toList, hFoldMap]
          simp
        rw [hOut]; exact hBase
      · have hParF : (workers ≤ 1 || xs.size ≤ 2048) = false := Bool.eq_false_iff.mpr hPar
        simp only [hParF, Bool.false_eq_true, ↓reduceIte]
        have hTaskFold : ∀ (ts : List (Task (Array (Address × ByteArray)))) (acc : Array (Address × ByteArray)),
            (ts.foldl (fun a t => a ++ t.get) acc).toList =
            acc.toList ++ (ts.map fun t => t.get.toList).flatten := by
          intro ts; induction ts with
          | nil => intro _; simp
          | cons t rest ih =>
            intro acc; simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
            rw [ih, Array.toList_append, List.append_assoc]
        have hOut : (((splitDisjoint256 workers bkts hsz).map fun (ch : Array (Array (Address × ByteArray))) =>
            Task.spawn fun _ => ch.foldl (fun acc bk => acc ++ sortPairBucket1 bk)
              (Array.emptyWithCapacity (xs.size / Nat.max 1 (splitDisjoint256 workers bkts hsz).size + 256))).foldl
            (fun acc (t : Task (Array (Address × ByteArray))) => acc ++ t.get)
            (Array.emptyWithCapacity xs.size ++ short)).toList =
            short.toList ++ (bkts.toList.map fun bk => (sortPairBucket1 bk).toList).flatten := by
          rw [← Array.foldl_toList, hTaskFold, Array.toList_map, List.map_map]
          have hE : (Array.emptyWithCapacity xs.size : Array (Address × ByteArray)).toList = [] := rfl
          simp only [Array.toList_append, hE, List.nil_append, Function.comp_def, spawn_get_eq]
          congr 1
          have hEach : ((splitDisjoint256 workers bkts hsz).toList.map fun (ch : Array (Array (Address × ByteArray))) =>
              (ch.foldl (fun acc bk => acc ++ sortPairBucket1 bk)
                (Array.emptyWithCapacity (xs.size / Nat.max 1 (splitDisjoint256 workers bkts hsz).size + 256))).toList) =
              ((splitDisjoint256 workers bkts hsz).toList.map fun (ch : Array (Array (Address × ByteArray))) =>
                (ch.toList.map fun bk => (sortPairBucket1 bk).toList).flatten) := by
            apply List.map_congr_left; intro ch _
            rw [← Array.foldl_toList, hFoldMap]
            simp
          rw [hEach]
          have hFlatMap : ∀ (xss : List (List (Array (Address × ByteArray)))),
              (xss.map fun ch => (ch.map fun bk => (sortPairBucket1 bk).toList).flatten).flatten =
              (xss.flatten.map fun bk => (sortPairBucket1 bk).toList).flatten := by
            intro xss; induction xss with
            | nil => rfl
            | cons x rest ih => simp [ih]
          have h1 := hFlatMap ((splitDisjoint256 workers bkts hsz).toList.map Array.toList)
          simp only [List.map_map, Function.comp_def] at h1
          rw [h1, splitDisjoint256_flatten]
        rw [hOut]; exact hBase
  have hUniqOut : ((sortPairsByAddr workers xs).toList.map Prod.fst).Nodup ∨ Function.Injective (Prod.fst : Address × ByteArray → Address) :=
    Or.inl ((hSpec.1.map Prod.fst).nodup_iff.mpr hUniq)
  exact Array.ext' (perm_pairwise_eq_of_key Prod.fst (hSpec.1.trans hQSpec.1.symm) hSpec.2 hQSpec.2 hUniqOut)

/-- Monomorphic byte-`d` scatter for `Array Address` (ZERO `Array.modify` closure!). -/
private def scatterAddrsByByte (d : Nat) (xs : Array Address) (cap : Nat) :
    Array Address × { b : Array (Array Address) // b.size = 256 } :=
  go 0 #[] (initBuckets256 cap) (initBuckets256_size cap)
where
  go (i : Nat) (short : Array Address)
      (bkts : Array (Array Address)) (hsz : bkts.size = 256) :
      Array Address × { b : Array (Array Address) // b.size = 256 } :=
    if hlt : i < xs.size then
      let a := xs[i]
      let h := a.hash
      if h.size ≤ d then
        go (i + 1) (short.push a) bkts hsz
      else
        let b := (h.get! d).toNat
        have hb : b < 256 := UInt8.toNat_lt _
        let arr := bkts[b]'(by omega)
        let bkts1 := bkts.set b #[] (by omega)
        let bkts2 := bkts1.set b (arr.push a) (by simp [bkts1, hsz]; omega)
        go (i + 1) short bkts2 (by simp [bkts2, bkts1, hsz])
    else (short, ⟨bkts, hsz⟩)
  termination_by xs.size - i

private theorem scatterAddrsByByte_go_spec (d : Nat) (xs : Array Address) :
    ∀ (i : Nat) (short : Array Address)
      (bkts : Array (Array Address)) (hsz : bkts.size = 256),
      (∀ a ∈ short.toList, a.hash.size ≤ d) →
      (∀ b (hb : b < 256), ∀ a ∈ (bkts[b]'(by omega)).toList, d < a.hash.size ∧ (a.hash.get! d).toNat = b) →
      let res := scatterAddrsByByte.go d xs i short bkts hsz
      (res.1.toList ++ (res.2.1.toList.map Array.toList).flatten).Perm
        (xs.toList.drop i ++ short.toList ++ (bkts.toList.map Array.toList).flatten) ∧
      (∀ a ∈ res.1.toList, a.hash.size ≤ d) ∧
      (∀ b (hb : b < 256), ∀ a ∈ (res.2.1[b]'(by rw [res.2.2]; exact hb)).toList,
        d < a.hash.size ∧ (a.hash.get! d).toNat = b) := by
  intro i short bkts hsz hShort hBkts
  unfold scatterAddrsByByte.go
  by_cases hlt : i < xs.size
  · simp only [hlt, ↓reduceDIte]
    have hDrop : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]; rfl
    rw [hDrop]
    by_cases hle : xs[i].hash.size ≤ d
    · simp only [hle, ↓reduceIte]
      have ih := scatterAddrsByByte_go_spec d xs (i + 1) (short.push xs[i]) bkts hsz
        (fun a ha => by
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at ha
          rcases ha with ha | rfl
          · exact hShort a ha
          · exact hle) hBkts
      refine ⟨ih.1.trans ?_, ih.2.1, ih.2.2⟩
      simp only [Array.toList_push, List.append_assoc]
      have hMid : (short.toList ++ (xs[i] :: (bkts.toList.map Array.toList).flatten)).Perm
          (xs[i] :: (short.toList ++ (bkts.toList.map Array.toList).flatten)) := List.perm_middle
      simpa [List.append_assoc] using (List.Perm.append_left (xs.toList.drop (i + 1)) hMid).trans List.perm_middle
    · simp only [hle, ↓reduceIte]
      let b := (xs[i].hash.get! d).toNat
      have hb : b < 256 := UInt8.toNat_lt _
      let bkts1 := bkts.set b #[] (by omega)
      let bkts2 := bkts1.set b ((bkts[b]'(by omega)).push xs[i]) (by simp [bkts1, hsz]; omega)
      have hStep := bucket_set_push_perm bkts hsz b hb xs[i]
      have ih := scatterAddrsByByte_go_spec d xs (i + 1) short bkts2 (by simp [bkts2, bkts1, hsz]) hShort
        (fun j hj a ha => by
          rw [hStep.2 j hj] at ha
          by_cases hjb : j = b
          · subst hjb
            simp only [↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at ha
            rcases ha with ha | rfl
            · exact hBkts b hb a ha
            · exact ⟨by omega, rfl⟩
          · simp only [hjb, ↓reduceIte] at ha; exact hBkts j hj a ha)
      refine ⟨ih.1.trans ?_, ih.2.1, ih.2.2⟩
      have hp1 := List.Perm.append_left (xs.toList.drop (i + 1) ++ short.toList) hStep.1
      have hp2 : (xs.toList.drop (i + 1) ++ short.toList ++ xs[i] :: (bkts.toList.map Array.toList).flatten).Perm
          (xs[i] :: (xs.toList.drop (i + 1) ++ short.toList ++ (bkts.toList.map Array.toList).flatten)) :=
        List.perm_middle
      have hp3 : (xs.toList.drop (i + 1) ++ short.toList ++ (bkts2.toList.map Array.toList).flatten).Perm
          (xs[i] :: (xs.toList.drop (i + 1) ++ short.toList ++ (bkts.toList.map Array.toList).flatten)) :=
        hp1.trans hp2
      simpa only [List.append_assoc, List.cons_append] using hp3
  · simp only [hlt, ↓reduceDIte]
    have hNil : xs.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hNil, List.nil_append]
    exact ⟨List.Perm.refl _, hShort, hBkts⟩
termination_by i => xs.size - i

private def sortAddrSubBucket2 (sb : Array Address) : Array Address :=
  if sb.size ≤ 1 then sb
  else if h2 : sb.size = 2 then
    let a := sb[0]'(by omega)
    let b := sb[1]'(by omega)
    if Ixon.CheckOrder.addrLtFrom 2 b a then #[b, a] else sb
  else if sb.size ≤ 32 then insSortAddrsFrom 2 sb
  else sb.qsort (Ixon.CheckOrder.addrLtFrom 2)

private theorem sortAddrSubBucket2_spec (sb : Array Address) :
    (sortAddrSubBucket2 sb).toList.Perm sb.toList ∧
    (sortAddrSubBucket2 sb).toList.Pairwise
      (fun x y => Ixon.CheckOrder.addrLtFrom 2 y x = false) := by
  unfold sortAddrSubBucket2
  by_cases h1 : sb.size ≤ 1
  · simp only [h1, ↓reduceIte]
    refine ⟨List.Perm.refl _, ?_⟩
    rw [List.pairwise_iff_getElem]; intro p q hp hq hpq; simp at hq; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : sb.size = 2
    · simp only [h2, ↓reduceDIte]
      have hList : sb.toList = [sb[0]'(by omega), sb[1]'(by omega)] := by
        cases sb with
        | mk l =>
          cases l with
          | nil => simp at h2
          | cons a r =>
            cases r with
            | nil => simp at h2
            | cons b r2 =>
              cases r2 with
              | nil => rfl
              | cons _ _ => simp at h2
      by_cases hlt : Ixon.CheckOrder.addrLtFrom 2 (sb[1]'(by omega)) (sb[0]'(by omega)) = true
      · simp only [hlt, ↓reduceIte, hList]
        have hAsym : Ixon.CheckOrder.addrLtFrom 2 (sb[0]'(by omega)) (sb[1]'(by omega)) = false := by
          cases hrev : Ixon.CheckOrder.addrLtFrom 2 (sb[0]'(by omega)) (sb[1]'(by omega)) with
          | false => rfl
          | true => have hx := addrLtFrom_trans 2 hlt hrev; rw [addrLtFrom_irrefl] at hx; cases hx
        exact ⟨List.Perm.swap _ _ [], by simp [hAsym]⟩
      · have hltF : Ixon.CheckOrder.addrLtFrom 2 (sb[1]'(by omega)) (sb[0]'(by omega)) = false :=
          Bool.eq_false_iff.mpr hlt
        simp only [hltF, Bool.false_eq_true, ↓reduceIte, hList]
        exact ⟨List.Perm.refl _, by simp [hltF]⟩
    · simp only [h2, ↓reduceDIte]
      by_cases h32 : sb.size ≤ 32
      · simp only [h32, ↓reduceIte]; exact insSortAddrsFrom_spec 2 sb
      · simp only [h32, ↓reduceIte]
        exact qsort_perm_and_pairwise (Ixon.CheckOrder.addrLtFrom 2)
          (addrLtFrom_irrefl 2)
          (fun _ _ _ h1 h2 => addrLtFrom_trans 2 h1 h2)
          (fun _ _ _ h1 h2 => addrLtFrom_neg_trans 2 h1 h2) sb

/-- Monomorphic byte-1 radix + insertion sort for one byte-0 bucket of `Address`. -/
private def sortAddrBucket1 (bk : Array Address) : Array Address :=
  if bk.size ≤ 32 then insSortAddrsFrom 1 bk
  else
    let (short, ⟨subs, _⟩) := scatterAddrsByByte 1 bk 4
    subs.foldl (fun acc sb =>
      if sb.size == 0 then acc
      else if h1 : sb.size == 1 then acc.push (sb[0]'(by have := eq_of_beq h1; omega))
      else acc ++ sortAddrSubBucket2 sb) (Array.emptyWithCapacity bk.size ++ short)

private theorem sortAddrBucket1_spec (bk : Array Address)
    (hPos : ∀ a ∈ bk.toList, 0 < a.hash.size) :
    (sortAddrBucket1 bk).toList.Perm bk.toList ∧
    (sortAddrBucket1 bk).toList.Pairwise
      (fun x y => Ixon.CheckOrder.addrLtFrom 1 y x = false) := by
  unfold sortAddrBucket1
  by_cases h32 : bk.size ≤ 32
  · simp only [h32, ↓reduceIte]; exact insSortAddrsFrom_spec 1 bk
  · simp only [h32, ↓reduceIte]
    have hSc := scatterAddrsByByte_go_spec 1 bk 0 #[] (initBuckets256 4) (initBuckets256_size 4)
      (fun _ h => nomatch h) (fun b hb a ha => by rw [initBuckets256_get 4 b hb] at ha; simp at ha)
    generalize hRes : scatterAddrsByByte 1 bk 4 = res
    change scatterAddrsByByte.go 1 bk 0 #[] (initBuckets256 4) (initBuckets256_size 4) = res at hRes
    rw [hRes] at hSc
    rcases res with ⟨short, ⟨subs, hSubSz⟩⟩
    dsimp only at hSc ⊢
    simp only [List.drop_zero, List.append_nil, initBuckets256_flatten] at hSc
    have hShort1 : ∀ a ∈ short.toList, a.hash.size = 1 := by
      intro a ha
      have hle := hSc.2.1 a ha
      have hmem : a ∈ bk.toList := hSc.1.mem_iff.mp (List.mem_append_left _ ha)
      have hgt := hPos a hmem
      omega
    have hStepEq : ∀ (sbs : List (Array Address)) (acc : Array Address),
        (sbs.foldl (fun acc sb =>
          if sb.size == 0 then acc
          else if h1 : sb.size == 1 then acc.push (sb[0]'(by have := eq_of_beq h1; omega))
          else acc ++ sortAddrSubBucket2 sb) acc).toList =
        acc.toList ++ (sbs.map fun sb => (sortAddrSubBucket2 sb).toList).flatten := by
      intro sbs
      induction sbs with
      | nil => intro _; simp
      | cons sb rest ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
        rw [ih]
        by_cases h0 : (sb.size == 0) = true
        · simp only [h0, ↓reduceIte]
          have hsz0 : sb.size = 0 := eq_of_beq h0
          have hNil : (sortAddrSubBucket2 sb).toList = [] := by
            have hp := (sortAddrSubBucket2_spec sb).1
            exact List.eq_nil_of_length_eq_zero (by rw [hp.length_eq]; simpa using hsz0)
          simp [hNil]
        · have h0F : (sb.size == 0) = false := Bool.eq_false_iff.mpr h0
          simp only [h0F, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : (sb.size == 1) = true
          · simp only [h1, ↓reduceDIte, Array.toList_push, List.append_assoc, List.singleton_append]
            have hsz1 : sb.size = 1 := eq_of_beq h1
            have hSing : (sortAddrSubBucket2 sb).toList = [sb[0]'(by omega)] := by
              unfold sortAddrSubBucket2
              have hle1 : sb.size ≤ 1 := by omega
              simp only [hle1, ↓reduceIte]
              cases sb with
              | mk l =>
                cases l with
                | nil => simp at hsz1
                | cons a r => cases r with | nil => rfl | cons _ _ => simp at hsz1
            rw [hSing]; simp
          · have h1F : (sb.size == 1) = false := Bool.eq_false_iff.mpr h1
            simp only [h1F, Bool.false_eq_true, ↓reduceDIte, Array.toList_append, List.append_assoc]
    rw [← Array.foldl_toList, hStepEq]
    have hE : (Array.emptyWithCapacity bk.size : Array Address).toList = [] := rfl
    simp only [Array.toList_append, hE, List.nil_append]
    exact radix_combine_spec 1 id bk short subs hSubSz sortAddrSubBucket2
      hSc.1 hShort1 hSc.2.2 (fun b hb => sortAddrSubBucket2_spec _)

/-- Monomorphic parallel 2-level MSD radix + insertion sort for `Array Address`:
ZERO `lean_apply_2`, ZERO `Array.replicate` COW, ≤ `min workers 8` disjoint bucket chunks. -/
private def sortAddrs (workers : Nat) (xs : Array Address) : Array Address :=
  if xs.size ≤ 32 then insSortAddrsFrom 0 xs
  else
    let cap := xs.size / 220 + 8
    let (short, ⟨bkts, hsz⟩) := scatterAddrsByByte 0 xs cap
    if workers ≤ 1 || xs.size ≤ 2048 then
      bkts.foldl (fun acc bk => acc ++ sortAddrBucket1 bk) (Array.emptyWithCapacity xs.size ++ short)
    else
      let chunks := splitDisjoint256 workers bkts hsz
      let chunkCap := xs.size / Nat.max 1 chunks.size + 256
      let tasks := chunks.map fun ch =>
        Task.spawn fun _ => ch.foldl (fun acc bk => acc ++ sortAddrBucket1 bk) (Array.emptyWithCapacity chunkCap)
      tasks.foldl (fun acc t => acc ++ t.get) (Array.emptyWithCapacity xs.size ++ short)

private theorem sortAddrs_eq_qsort [BEq Ordering] [LawfulBEq Ordering]
    (workers : Nat) (xs : Array Address) :
    sortAddrs workers xs =
      xs.qsort fun a b => a.cmpBytes b == .lt := by
  have hLtEq : (fun a b : Address => a.cmpBytes b == .lt) = addrLt :=
    funext fun a => funext fun b => (addrLt_eq_cmpBytes a b).symm
  rw [hLtEq]
  have hQSpec := qsort_perm_and_pairwise addrLt addrLt_irrefl
    (fun _ _ _ h1 h2 => addrLtFrom_trans 0 h1 h2)
    (fun _ _ _ h1 h2 => addrLtFrom_neg_trans 0 h1 h2) xs
  have hSpec : (sortAddrs workers xs).toList.Perm xs.toList ∧
      (sortAddrs workers xs).toList.Pairwise (fun x y => addrLt y x = false) := by
    unfold sortAddrs
    by_cases h32 : xs.size ≤ 32
    · simp only [h32, ↓reduceIte]; exact insSortAddrsFrom_spec 0 xs
    · simp only [h32, ↓reduceIte]
      have hSc := scatterAddrsByByte_go_spec 0 xs 0 #[] (initBuckets256 (xs.size / 220 + 8))
        (initBuckets256_size (xs.size / 220 + 8))
        (fun _ h => nomatch h) (fun b hb a ha => by rw [initBuckets256_get _ b hb] at ha; simp at ha)
      generalize hRes : scatterAddrsByByte 0 xs (xs.size / 220 + 8) = res
      change scatterAddrsByByte.go 0 xs 0 #[] (initBuckets256 (xs.size / 220 + 8))
        (initBuckets256_size (xs.size / 220 + 8)) = res at hRes
      rw [hRes] at hSc
      rcases res with ⟨short, ⟨bkts, hsz⟩⟩
      dsimp only at hSc ⊢
      simp only [List.drop_zero, List.append_nil, initBuckets256_flatten] at hSc
      have hShort0 : ∀ a ∈ short.toList, a.hash.size = 0 := fun a ha => Nat.eq_zero_of_le_zero (hSc.2.1 a ha)
      have hBase := radix_combine_spec 0 id xs short bkts hsz sortAddrBucket1
        hSc.1 hShort0 hSc.2.2 (fun b hb => sortAddrBucket1_spec _ (fun a ha => (hSc.2.2 b hb a ha).1))
      have hFoldMap : ∀ (bs : List (Array Address)) (acc : Array Address),
          (bs.foldl (fun a bk => a ++ sortAddrBucket1 bk) acc).toList =
          acc.toList ++ (bs.map fun bk => (sortAddrBucket1 bk).toList).flatten := by
        intro bs; induction bs with
        | nil => intro _; simp
        | cons bk rest ih =>
          intro acc; simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
          rw [ih, Array.toList_append, List.append_assoc]
      by_cases hPar : (workers ≤ 1 || xs.size ≤ 2048) = true
      · simp only [hPar, ↓reduceIte]
        have hOut : (bkts.foldl (fun acc bk => acc ++ sortAddrBucket1 bk)
            (Array.emptyWithCapacity xs.size ++ short)).toList =
            short.toList ++ (bkts.toList.map fun bk => (sortAddrBucket1 bk).toList).flatten := by
          rw [← Array.foldl_toList, hFoldMap]
          simp
        rw [hOut]; exact hBase
      · have hParF : (workers ≤ 1 || xs.size ≤ 2048) = false := Bool.eq_false_iff.mpr hPar
        simp only [hParF, Bool.false_eq_true, ↓reduceIte]
        have hTaskFold : ∀ (ts : List (Task (Array Address))) (acc : Array Address),
            (ts.foldl (fun a t => a ++ t.get) acc).toList =
            acc.toList ++ (ts.map fun t => t.get.toList).flatten := by
          intro ts; induction ts with
          | nil => intro _; simp
          | cons t rest ih =>
            intro acc; simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
            rw [ih, Array.toList_append, List.append_assoc]
        have hOut : (((splitDisjoint256 workers bkts hsz).map fun (ch : Array (Array Address)) =>
            Task.spawn fun _ => ch.foldl (fun acc bk => acc ++ sortAddrBucket1 bk)
              (Array.emptyWithCapacity (xs.size / Nat.max 1 (splitDisjoint256 workers bkts hsz).size + 256))).foldl
            (fun acc (t : Task (Array Address)) => acc ++ t.get)
            (Array.emptyWithCapacity xs.size ++ short)).toList =
            short.toList ++ (bkts.toList.map fun bk => (sortAddrBucket1 bk).toList).flatten := by
          rw [← Array.foldl_toList, hTaskFold, Array.toList_map, List.map_map]
          have hE : (Array.emptyWithCapacity xs.size : Array Address).toList = [] := rfl
          simp only [Array.toList_append, hE, List.nil_append, Function.comp_def, spawn_get_eq]
          congr 1
          have hEach : ((splitDisjoint256 workers bkts hsz).toList.map fun (ch : Array (Array Address)) =>
              (ch.foldl (fun acc bk => acc ++ sortAddrBucket1 bk)
                (Array.emptyWithCapacity (xs.size / Nat.max 1 (splitDisjoint256 workers bkts hsz).size + 256))).toList) =
              ((splitDisjoint256 workers bkts hsz).toList.map fun (ch : Array (Array Address)) =>
                (ch.toList.map fun bk => (sortAddrBucket1 bk).toList).flatten) := by
            apply List.map_congr_left; intro ch _
            rw [← Array.foldl_toList, hFoldMap]
            simp
          rw [hEach]
          have hFlatMap : ∀ (xss : List (List (Array Address))),
              (xss.map fun ch => (ch.map fun bk => (sortAddrBucket1 bk).toList).flatten).flatten =
              (xss.flatten.map fun bk => (sortAddrBucket1 bk).toList).flatten := by
            intro xss; induction xss with
            | nil => rfl
            | cons x rest ih => simp [ih]
          have h1 := hFlatMap ((splitDisjoint256 workers bkts hsz).toList.map Array.toList)
          simp only [List.map_map, Function.comp_def] at h1
          rw [h1, splitDisjoint256_flatten]
        rw [hOut]; exact hBase
  exact Array.ext' (perm_pairwise_eq_of_key id (hSpec.1.trans hQSpec.1.symm) hSpec.2 hQSpec.2 (Or.inr fun _ _ h => h))

private theorem hashMap_toArray_keys_nodup {β : Type} (m : Std.HashMap Address β) :
    (m.toArray.toList.map Prod.fst).Nodup := by
  rw [Std.HashMap.toList_toArray, List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (Std.HashMap.distinct_keys_toList (m := m)).imp fun {a b} hne heq => by
    simp [heq] at hne

private theorem hashMap_consts_raw_nodup (artifact : Ixon.Env) :
    (((artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).toList).map Prod.fst).Nodup := by
  have hEq : ((artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).toList).map Prod.fst =
      artifact.consts.toArray.toList.map Prod.fst := by
    simp [Array.toList_map, List.map_map, Function.comp_def]
  rw [hEq]
  exact hashMap_toArray_keys_nodup artifact.consts

/-! ## Single-Pass Certified `prepareRecordsFastIO` -/

/-- Pre-spawned sorted raw records & blobs for `prepareRecordsFastCore`, allowing
`FastLoad.loadVerifiedSplit` to overlap parallel 256-bucket MSD radix sort with
§4/§5 skip and prefix checks while preserving exact propositional equality with
`Array.qsort`. -/
structure PreSortedEnv (artifact : Ixon.Env) where
  rawTask : Task (Array (Address × ByteArray))
  hRaw : rawTask.get = (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
    fun x y => x.1.cmpBytes y.1 == .lt
  blobsTask : Task (List (Address × ByteArray))
  hBlobs : blobsTask.get = (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList

def spawnPreSortedEnv (artifact : Ixon.Env) (workers : Nat) : PreSortedEnv artifact :=
  { rawTask := runPar workers fun _ =>
      sortPairsByAddr workers (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes))
    hRaw := (runPar_get workers _).trans
      (sortPairsByAddr_eq_qsort workers _ (hashMap_consts_raw_nodup artifact))
    blobsTask := runPar workers fun _ =>
      (sortPairsByAddr workers artifact.blobs.toArray).toList
    hBlobs := (runPar_get workers _).trans
      (congrArg Array.toList
        (sortPairsByAddr_eq_qsort workers _ (hashMap_toArray_keys_nodup artifact.blobs))) }

private theorem array_filter_bne_of_not_arrayHasEq_local (xs : Array Address) (a : Address)
    (i : Nat) (h : Ix.Kernel.Reader.arrayHasEq xs a i = false) :
    (xs.toList.drop i).filter (· != a) = xs.toList.drop i := by
  unfold Ix.Kernel.Reader.arrayHasEq at h
  by_cases hi : i < xs.size
  · simp only [hi, ↓reduceDIte] at h
    have hdrop : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]; rfl
    rw [hdrop, List.filter_cons]
    cases heq : (xs[i] == a) with
    | true => rw [heq] at h; simp at h
    | false =>
      rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hbne : (xs[i] != a) = true := by simp [bne, heq]
      simp only [hbne, ↓reduceIte]
      exact congrArg (xs[i] :: ·) (array_filter_bne_of_not_arrayHasEq_local xs a (i + 1) h)
  · have hge : xs.toList.length ≤ i := by simp; omega
    rw [List.drop_eq_nil_of_le hge, List.filter_nil]
termination_by xs.size - i

/-- Sequential zero-spawn `literalEdges` for `workers ≤ 1`: avoids
`literalEdgesFast`'s unconditional 32× `Task.spawn` (which triggers
`lean_mark_mt` across all 100k `Ixon.Constant`s, ~900 ms wasted on 1T!),
while still using `@[csimp]`'d `literalKinds` (`literalKindsFast`) and
skipping `raw.filter` allocations via `arrayHasEq`. -/
private def literalEdgesSeq (roles : Std.HashMap (ConstRef Address) (CName .anon))
    (records : Array (Address × Ixon.Constant)) : Std.HashMap Address (Array Address) :=
  let byName : Std.HashMap (CName .anon) Address := roles.fold (fun m r n => m.insert n r.block) {}
  let targets (names : List (CName .anon)) : Array Address :=
    names.foldl (fun acc n => match byName[n]? with
      | some a => if acc.contains a then acc else acc.push a
      | none => acc) #[]
  let natTargets := targets Ix.Kernel.Reader.natLitSupportNames
  let strTargets := targets Ix.Kernel.Reader.strLitSupportNames
  if natTargets.isEmpty && strTargets.isEmpty then {}
  else
    records.foldl (init := {}) fun out (a, c) =>
      let (nat, str) := Ix.Kernel.Reader.literalKinds c
      if !nat && !str then out
      else
        let raw := if str then strTargets else natTargets
        let ts := if Ix.Kernel.Reader.arrayHasEq raw a 0 then raw.filter (· != a) else raw
        if ts.isEmpty then out else out.insert a ts

private theorem literalEdgesSeq_fold_eq (natT strT : Array Address)
    (xs : List (Address × Ixon.Constant)) :
    (if natT.isEmpty && strT.isEmpty then ({} : Std.HashMap Address (Array Address))
     else xs.foldl (init := {}) fun out (a, c) =>
       let (nat, str) := Ix.Kernel.Reader.literalKinds c
       if !nat && !str then out
       else
         let raw := if str then strT else natT
         let ts := if Ix.Kernel.Reader.arrayHasEq raw a 0 then raw.filter (· != a) else raw
         if ts.isEmpty then out else out.insert a ts) =
    xs.foldl (init := {}) fun out (a, c) =>
      let (nat, str) := Ix.Kernel.Reader.literalKinds c
      let ts := (if str then strT else if nat then natT else #[]).filter (· != a)
      if ts.isEmpty then out else out.insert a ts := by
  have hRaw : ∀ (raw : Array Address) (a : Address),
      (if Ix.Kernel.Reader.arrayHasEq raw a 0 = true then raw.filter (· != a) else raw) =
        raw.filter (· != a) := by
    intro raw a
    cases h : Ix.Kernel.Reader.arrayHasEq raw a 0 with
    | true => rfl
    | false =>
      apply Array.ext'
      rw [Array.toList_filter]
      have h0 := array_filter_bne_of_not_arrayHasEq_local raw a 0 h
      simpa using h0.symm
  by_cases hEmp : (natT.isEmpty && strT.isEmpty) = true
  · simp only [hEmp, ↓reduceIte]
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hEmp
    rcases hEmp with ⟨rfl, rfl⟩
    have hNil : ∀ (ys : List (Address × Ixon.Constant)) (acc : Std.HashMap Address (Array Address)),
        ys.foldl (fun out (a, c) =>
          let (nat, str) := Ix.Kernel.Reader.literalKinds c
          let ts := (if str then #[] else if nat then #[] else #[]).filter (· != a)
          if ts.isEmpty then out else out.insert a ts) acc = acc := by
      intro ys; induction ys with
      | nil => intro _; rfl
      | cons p rest ih =>
        intro acc; simp only [List.foldl_cons]
        cases (Ix.Kernel.Reader.literalKinds p.2).2 <;> cases (Ix.Kernel.Reader.literalKinds p.2).1 <;>
          exact ih acc
    exact (hNil xs {}).symm
  · simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext out ⟨a, c⟩
    cases (Ix.Kernel.Reader.literalKinds c).1 <;> cases (Ix.Kernel.Reader.literalKinds c).2 <;>
      simp [hRaw]

private theorem literalEdgesSeq_eq (roles : Std.HashMap (ConstRef Address) (CName .anon))
    (records : Array (Address × Ixon.Constant)) :
    literalEdgesSeq roles records = literalEdges roles records := by
  unfold literalEdgesSeq literalEdges
  dsimp only [Id.run, bind, pure]
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  have hForIn : ∀ (natT strT : Array Address) (xs : List (Address × Ixon.Constant))
      (acc : Std.HashMap Address (Array Address)),
      (forIn (m := Id) xs acc fun (a, c) out =>
        let (nat, str) := Ix.Kernel.Reader.literalKinds c
        let ts := (if str then strT else if nat then natT else #[]).filter (· != a)
        if ts.isEmpty = true then ForInStep.yield out else ForInStep.yield (out.insert a ts)) =
      xs.foldl (fun out (a, c) =>
        let (nat, str) := Ix.Kernel.Reader.literalKinds c
        let ts := (if str then strT else if nat then natT else #[]).filter (· != a)
        if ts.isEmpty = true then out else out.insert a ts) acc := by
    intro natT strT xs
    induction xs with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro acc
      rw [List.forIn_cons, List.foldl_cons]
      dsimp only [bind, pure]
      by_cases hE : ((if (literalKinds p.2).2 then strT else if (literalKinds p.2).1 then natT else #[]).filter (· != p.1)).isEmpty = true
      · simp only [hE, ↓reduceIte]; exact ih acc
      · have hEF : ((if (literalKinds p.2).2 then strT else if (literalKinds p.2).1 then natT else #[]).filter (· != p.1)).isEmpty = false :=
          Bool.eq_false_iff.mpr hE
        simp only [hEF, Bool.false_eq_true, ↓reduceIte]; exact ih _
  rw [hForIn]
  exact literalEdgesSeq_fold_eq _ _ records.toList

private def literalEdgesWith (workers : Nat)
    (roles : Std.HashMap (ConstRef Address) (CName .anon))
    (records : Array (Address × Ixon.Constant)) : Std.HashMap Address (Array Address) :=
  if workers ≤ 1 then literalEdgesSeq roles records
  else literalEdges roles records

private theorem literalEdgesWith_eq (workers : Nat)
    (roles : Std.HashMap (ConstRef Address) (CName .anon))
    (records : Array (Address × Ixon.Constant)) :
    literalEdgesWith workers roles records = literalEdges roles records := by
  unfold literalEdgesWith
  split
  · exact literalEdgesSeq_eq roles records
  · rfl

/-- Proof-carrying literal-kind mask table (matching `FastLoad.VerifiedLitMasks`),
allowing `wholeEnvParIO` to skip `Ix.Kernel.Reader.literalKinds` re-scans. -/
structure PreLitMasks (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits)) where
  addrs : Array Address
  masks : Array UInt8
  hSz : masks.size = addrs.size
  hSound : ∀ (i : Nat) (hi : i < masks.size) (vc : VerifiedConst limits),
    vcMap[addrs[i]'(hSz ▸ hi)]? = some vc →
    Ix.Kernel.Reader.literalKinds vc.const =
      ((masks[i]'hi &&& 1) != 0, (masks[i]'hi &&& 2) != 0)

/-- Build a 65537-entry 2-byte prefix index (`256 KiB` L2-resident `Array UInt32`)
over sorted `addrs` in one linear pass (~0.8ms) for O(1) (~1.3-probe) mask lookup. -/
private def buildPrefix2Index (addrs : Array Address) : Array UInt32 := Id.run do
  let n := addrs.size
  let n32 := n.toUInt32
  let mut starts : Array UInt32 := Array.replicate 65537 n32
  let mut curSlot := 0
  for i in [0:n] do
    let h := addrs[i]!.hash
    if h.size ≥ 2 then
      let slot := ((h.get! 0).toNat <<< 8) ||| (h.get! 1).toNat
      let i32 := i.toUInt32
      while curSlot ≤ slot do
        starts := starts.set! curSlot i32
        curSlot := curSlot + 1
  return starts

private def findLitMaskLoop (addrs : Array Address) (a : Address) (k hi : Nat) :
    Option { p : Fin addrs.size // addrs[p] = a } :=
  if _ : k < hi then
    if hsz : k < addrs.size then
      if heq : addrs[k] == a then some ⟨⟨k, hsz⟩, eq_of_beq heq⟩
      else findLitMaskLoop addrs a (k + 1) hi
    else none
  else none
termination_by hi - k

@[inline] private def findLitMask (starts : Array UInt32) (addrs : Array Address) (a : Address) :
    Option { p : Fin addrs.size // addrs[p] = a } :=
  let h := a.hash
  if h.size ≥ 2 && starts.size == 65537 then
    let slot := ((h.get! 0).toNat <<< 8) ||| (h.get! 1).toNat
    let lo := (starts[slot]!).toNat
    let hi := (starts[slot + 1]!).toNat
    findLitMaskLoop addrs a lo hi
  else none

@[inline] private def litKindsLookup (input : RecordStore) (addedPre : Bool)
    (starts : Array UInt32) (addrs : Array Address) (masks : Array UInt8)
    (hSz : masks.size = addrs.size) (a : Address) (c : Ixon.Constant) : Bool × Bool :=
  if !addedPre || input.contains a then
    match findLitMask starts addrs a with
    | some ⟨p, _⟩ =>
      let m := masks[p.val]'(by rw [hSz]; exact p.isLt)
      ((m &&& 1) != 0, (m &&& 2) != 0)
    | none => Ix.Kernel.Reader.literalKinds c
  else Ix.Kernel.Reader.literalKinds c

private def literalEdgesFromMasksLoop
    (natTargets strTargets : Array Address)
    (records : Array (Address × Ixon.Constant))
    (input : RecordStore) (addedPre : Bool)
    (starts : Array UInt32) (addrs : Array Address) (masks : Array UInt8)
    (hSz : masks.size = addrs.size)
    (i : Nat) (out : Std.HashMap Address (Array Address)) :
    Std.HashMap Address (Array Address) :=
  if hlt : i < records.size then
    let (a, c) := records[i]
    let (nat, str) := litKindsLookup input addedPre starts addrs masks hSz a c
    let out' :=
      if !nat && !str then out
      else
        let raw := if str then strTargets else natTargets
        let ts := if Ix.Kernel.Reader.arrayHasEq raw a 0 then raw.filter (· != a) else raw
        if ts.isEmpty then out else out.insert a ts
    literalEdgesFromMasksLoop natTargets strTargets records input addedPre starts addrs masks hSz (i + 1) out'
  else out
termination_by records.size - i

private theorem literalEdgesFromMasksLoop_eq {limits : Limits}
    (natTargets strTargets : Array Address)
    (records : Array (Address × Ixon.Constant))
    (input : RecordStore) (addedPre : Bool)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (lm : PreLitMasks limits vcMap)
    (starts : Array UInt32)
    (hRecIn : ∀ (k : Nat) (hk : k < records.size),
      (!addedPre || input.contains records[k].1) = true → input[records[k].1]? = some records[k].2)
    (hStoreVc : ∀ (a : Address) (c : Ixon.Constant), input[a]? = some c → vcMap[a]?.map (VerifiedConst.const) = some c)
    (i : Nat) (out : Std.HashMap Address (Array Address)) :
    literalEdgesFromMasksLoop natTargets strTargets records input addedPre starts lm.addrs lm.masks lm.hSz i out =
      (records.toList.drop i).foldl (init := out) fun out (a, c) =>
        let (nat, str) := Ix.Kernel.Reader.literalKinds c
        if !nat && !str then out
        else
          let raw := if str then strTargets else natTargets
          let ts := if Ix.Kernel.Reader.arrayHasEq raw a 0 then raw.filter (· != a) else raw
          if ts.isEmpty then out else out.insert a ts := by
  unfold literalEdgesFromMasksLoop
  by_cases hlt : i < records.size
  · simp only [hlt, ↓reduceDIte]
    have hDrop : records.toList.drop i = records[i] :: records.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]; rfl
    rw [hDrop, List.foldl_cons]
    have hKinds : litKindsLookup input addedPre starts lm.addrs lm.masks lm.hSz records[i].1 records[i].2 =
        Ix.Kernel.Reader.literalKinds records[i].2 := by
      unfold litKindsLookup
      by_cases hIn : (!addedPre || input.contains records[i].1) = true
      · simp only [hIn, ↓reduceIte]
        cases hF : findLitMask starts lm.addrs records[i].1 with
        | none => rfl
        | some entry =>
          rcases entry with ⟨p, hAddrEq⟩
          have hInp := hRecIn i hlt hIn
          have hVc := hStoreVc records[i].1 records[i].2 hInp
          cases hGet : vcMap[records[i].1]? with
          | none => rw [hGet] at hVc; cases hVc
          | some vc =>
            rw [hGet] at hVc
            have hCEq : vc.const = records[i].2 := Option.some.inj hVc
            have hPm : p.val < lm.masks.size := by rw [lm.hSz]; exact p.isLt
            have hGetIdx : vcMap[lm.addrs[p.val]'p.isLt]? = some vc := by
              have hEqA : lm.addrs[p.val]'p.isLt = records[i].1 := hAddrEq
              rw [hEqA]; exact hGet
            have hS := lm.hSound p.val hPm vc hGetIdx
            rw [hCEq] at hS
            exact hS.symm
      · simp [hIn]
    rw [hKinds]
    exact literalEdgesFromMasksLoop_eq natTargets strTargets records input addedPre vcMap lm starts
      hRecIn hStoreVc (i + 1) _
  · simp only [hlt, ↓reduceDIte]
    have hNil : records.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hNil]; rfl
termination_by records.size - i

private def literalEdgesFromMasks {limits : Limits} (workers : Nat)
    (roles : Std.HashMap (ConstRef Address) (CName .anon))
    (records : Array (Address × Ixon.Constant))
    (input : RecordStore) (addedPre : Bool)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (lm : PreLitMasks limits vcMap) : Std.HashMap Address (Array Address) :=
  if lm.addrs.isEmpty then literalEdgesWith workers roles records
  else
    let byName : Std.HashMap (CName .anon) Address := roles.fold (fun m r n => m.insert n r.block) {}
    let targets (names : List (CName .anon)) : Array Address :=
      names.foldl (fun acc n => match byName[n]? with
        | some a => if acc.contains a then acc else acc.push a
        | none => acc) #[]
    let natTargets := targets Ix.Kernel.Reader.natLitSupportNames
    let strTargets := targets Ix.Kernel.Reader.strLitSupportNames
    if natTargets.isEmpty && strTargets.isEmpty then {}
    else
      let starts := buildPrefix2Index lm.addrs
      literalEdgesFromMasksLoop natTargets strTargets records input addedPre starts lm.addrs lm.masks lm.hSz 0 {}

private theorem literalEdgesFromMasks_eq {limits : Limits} (workers : Nat)
    (roles : Std.HashMap (ConstRef Address) (CName .anon))
    (records : Array (Address × Ixon.Constant))
    (input : RecordStore) (addedPre : Bool)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (lm : PreLitMasks limits vcMap)
    (hRecIn : ∀ (k : Nat) (hk : k < records.size),
      (!addedPre || input.contains records[k].1) = true → input[records[k].1]? = some records[k].2)
    (hStoreVc : ∀ (a : Address) (c : Ixon.Constant), input[a]? = some c → vcMap[a]?.map (VerifiedConst.const) = some c) :
    literalEdgesFromMasks workers roles records input addedPre vcMap lm = literalEdges roles records := by
  unfold literalEdgesFromMasks
  split
  · exact literalEdgesWith_eq workers roles records
  · rw [← literalEdgesSeq_eq roles records]
    unfold literalEdgesSeq
    dsimp only
    split
    · rfl
    · rw [literalEdgesFromMasksLoop_eq _ _ records input addedPre vcMap lm _ hRecIn hStoreVc 0 {}]
      rw [List.drop_zero, ← Array.foldl_toList]

private theorem mergePreRecords_spec (preRecs : List (Address × Ixon.Constant))
    (m : RecordStore) (added : Bool) :
    let res := preRecs.foldl (fun (st, ad) (a, c) =>
      if st.contains a then (st, ad) else (st.insert a c, true)) (m, added)
    res.1 = preRecs.foldl (fun st (a, c) => if st.contains a then st else st.insert a c) m ∧
    (res.2 = false → res.1 = m) ∧
    (∀ a, m.contains a = true → res.1[a]? = m[a]?) := by
  induction preRecs generalizing m added with
  | nil => exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  | cons p rest ih =>
    rcases p with ⟨a, c⟩
    simp only [List.foldl_cons]
    by_cases hc : m.contains a = true
    · simp only [hc, ↓reduceIte]
      exact ih m added
    · have hcF : m.contains a = false := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.false_eq_true, ↓reduceIte]
      have hNext := ih (m.insert a c) true
      have hAlwaysTrue : ∀ (l : List (Address × Ixon.Constant)) (s : RecordStore),
          (l.foldl (fun (st, ad) (x, y) => if st.contains x then (st, ad) else (st.insert x y, true)) (s, true)).2 = true := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons q r ihr =>
          rcases q with ⟨x, y⟩
          intro s; simp only [List.foldl_cons]; split <;> exact ihr _
      refine ⟨hNext.1, fun hFalse => Bool.noConfusion ((hAlwaysTrue rest (m.insert a c)).symm.trans hFalse), fun k hk => ?_⟩
      have hMemIns : (m.insert a c).contains k = true := by
        rw [Std.HashMap.contains_insert, hk, Bool.or_true]
      rw [hNext.2.2 k hMemIns]
      have hne : a ≠ k := fun heq => by rw [heq, hk] at hcF; cases hcF
      rw [Std.HashMap.getElem?_insert, beq_false_of_ne hne]; rfl

private def arrayAllRange (p : Address → Bool) (xs : Array Address) (lo hi : Nat) : Bool :=
  if hlt : lo < hi then
    if hsz : lo < xs.size then
      if p xs[lo] then arrayAllRange p xs (lo + 1) hi else false
    else true
  else true
termination_by hi - lo

private theorem arrayAllRange_sound (p : Address → Bool) (xs : Array Address) (lo hi : Nat)
    (h : arrayAllRange p xs lo hi = true) :
    ∀ (k : Nat) (hk : k < xs.size), lo ≤ k → k < hi → p xs[k] = true := by
  unfold arrayAllRange at h
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceDIte] at h
    by_cases hsz : lo < xs.size
    · simp only [hsz, ↓reduceDIte] at h
      cases hp : p xs[lo] with
      | false => simp [hp] at h
      | true =>
        simp only [hp, ↓reduceIte] at h
        have ih := arrayAllRange_sound p xs (lo + 1) hi h
        intro k hk hlo khi
        by_cases hkeq : k = lo
        · subst hkeq; exact hp
        · exact ih k hk (by omega) khi
    · intro k hk hlo _; omega
  · intro k _ hlo khi; omega
termination_by hi - lo

private def arrayAllParSpawn (p : Address → Bool) (xs : Array Address) (nTasks chunk i : Nat)
    (acc : List (Task Bool)) : List (Task Bool) :=
  if i ≥ nTasks then acc
  else
    let lo := i * chunk
    let hi := Nat.min xs.size (lo + chunk)
    let t := Task.spawn fun _ => arrayAllRange p xs lo hi
    arrayAllParSpawn p xs nTasks chunk (i + 1) (t :: acc)
termination_by nTasks - i

private theorem arrayAllParSpawn_mem_acc (p : Address → Bool) (xs : Array Address) (nTasks chunk i : Nat)
    (acc : List (Task Bool)) (t : Task Bool) (ht : t ∈ acc) :
    t ∈ arrayAllParSpawn p xs nTasks chunk i acc := by
  unfold arrayAllParSpawn
  split
  · exact ht
  · exact arrayAllParSpawn_mem_acc p xs nTasks chunk (i + 1) _ t (List.mem_cons_of_mem _ ht)
termination_by nTasks - i

private theorem arrayAllParSpawn_sound (p : Address → Bool) (xs : Array Address) (nTasks chunk i : Nat)
    (acc : List (Task Bool))
    (h : (arrayAllParSpawn p xs nTasks chunk i acc).all Task.get = true) :
    ∀ (j : Nat), i ≤ j → j < nTasks →
      arrayAllRange p xs (j * chunk) (Nat.min xs.size (j * chunk + chunk)) = true := by
  unfold arrayAllParSpawn at h
  by_cases hge : i ≥ nTasks
  · intro j h1 h2; omega
  · simp only [hge, ↓reduceIte] at h
    have hCurMem : (Task.spawn fun _ => arrayAllRange p xs (i * chunk) (Nat.min xs.size (i * chunk + chunk))) ∈
        arrayAllParSpawn p xs nTasks chunk (i + 1)
          ((Task.spawn fun _ => arrayAllRange p xs (i * chunk) (Nat.min xs.size (i * chunk + chunk))) :: acc) :=
      arrayAllParSpawn_mem_acc p xs nTasks chunk (i + 1) _ _ (List.mem_cons_self ..)
    have hCurOk : arrayAllRange p xs (i * chunk) (Nat.min xs.size (i * chunk + chunk)) = true :=
      List.all_eq_true.mp h _ hCurMem
    have ih := arrayAllParSpawn_sound p xs nTasks chunk (i + 1) _ h
    intro j hj1 hj2
    by_cases hjeq : j = i
    · subst hjeq; exact hCurOk
    · exact ih j (by omega) hj2
termination_by nTasks - i

/-- Parallel fast-path `xs.filter p`: checks `all p` across up to 16 threads in
`< 0.7ms` and returns `xs` directly by pointer (zero 122k allocation/copy) when
every element matches, falling back to `xs.filter p` otherwise. -/
private def arrayFilterParWith (workers : Nat) (p : Address → Bool) (xs : Array Address) : Array Address :=
  if workers ≤ 1 || xs.size < 4096 then
    xs.filter p
  else
    let nTasks := Nat.min workers 16
    let chunk := (xs.size + nTasks - 1) / nTasks
    if (arrayAllParSpawn p xs nTasks chunk 0 []).all Task.get then xs
    else xs.filter p

private theorem arrayFilterParWith_eq (workers : Nat) (p : Address → Bool) (xs : Array Address) :
    arrayFilterParWith workers p xs = xs.filter p := by
  unfold arrayFilterParWith
  split
  · rfl
  · next hNotSmall =>
    dsimp only
    split
    · next hAll =>
      have hBoth : ¬ (workers ≤ 1) ∧ ¬ (xs.size < 4096) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hNotSmall
        exact hNotSmall
      let nTasks := Nat.min workers 16
      have hnPos : 0 < nTasks := Nat.lt_min.mpr ⟨by omega, by omega⟩
      let chunk := (xs.size + nTasks - 1) / nTasks
      have hChunkPos : 0 < chunk := Nat.div_pos (by omega) hnPos
      have hMulGe : xs.size ≤ nTasks * chunk := by
        dsimp only [chunk]
        have hdm := Nat.div_add_mod (xs.size + nTasks - 1) nTasks
        have hmlt := Nat.mod_lt (xs.size + nTasks - 1) hnPos
        omega
      have hSp := arrayAllParSpawn_sound p xs nTasks chunk 0 [] hAll
      apply Array.ext'
      symm
      rw [Array.toList_filter, List.filter_eq_self]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hx)
      let j := k / chunk
      have hjLt : j < nTasks := (Nat.div_lt_iff_lt_mul hChunkPos).mpr (by omega)
      have hjLo : j * chunk ≤ k := by
        have h := Nat.mul_div_le k chunk
        dsimp only [j]; rw [Nat.mul_comm] at h; exact h
      have hjHi : k < Nat.min xs.size (j * chunk + chunk) := by
        have h1 : k < j * chunk + chunk := by
          dsimp only [j]
          have hdm := Nat.div_add_mod k chunk
          have hmlt := Nat.mod_lt k hChunkPos
          rw [Nat.mul_comm] at hdm; omega
        exact Nat.lt_min.mpr ⟨hk, h1⟩
      exact arrayAllRange_sound p xs (j * chunk) (Nat.min xs.size (j * chunk + chunk))
        (hSp j (Nat.zero_le _) hjLt) k hk hjLo hjHi
    · rfl

private theorem mapRangeAcc_toList_eq {α : Type} (f : Nat → α) (lo hi : Nat) (acc : Array α) :
    (Ixon.CheckOrder.mapRangeAcc f lo hi acc).toList =
      acc.toList ++ (List.range (hi - lo)).map (fun k => f (lo + k)) := by
  unfold Ixon.CheckOrder.mapRangeAcc
  by_cases h : lo < hi
  · simp only [h, ↓reduceIte]
    rw [mapRangeAcc_toList_eq f (lo + 1) hi (acc.push (f lo))]
    have hSub : hi - lo = (hi - (lo + 1)) + 1 := by omega
    rw [hSub, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Array.toList_push, List.append_assoc, List.singleton_append, Nat.add_zero]
    congr 1; congr 1
    apply List.map_congr_left; intro k _; congr 1; omega
  · simp only [h, ↓reduceIte]
    have h0 : hi - lo = 0 := by omega
    simp [h0]
termination_by hi - lo

private theorem array_init_buckets_loop (cap : Nat) :
    (forIn (m := Id) ([:256] : Std.Legacy.Range) (Array.replicate 256 (#[] : Array Address))
      fun i buckets => ForInStep.yield (buckets.set! i (Array.emptyWithCapacity cap))) =
    Array.replicate 256 (#[] : Array Address) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hGen : ∀ (xs : List Nat) (b : Array (Array Address)),
      b = Array.replicate 256 #[] →
      (forIn (m := Id) xs b fun i buckets =>
        ForInStep.yield (buckets.set! i (Array.emptyWithCapacity cap))) =
      Array.replicate 256 #[] := by
    intro xs
    induction xs with
    | nil => intro b hb; exact hb
    | cons i rest ih =>
      intro b hb
      rw [List.forIn_cons]
      apply ih
      subst hb
      have hE : (Array.emptyWithCapacity cap : Array Address) = #[] := rfl
      rw [hE]
      apply Array.ext
      · simp
      · intro j hj1 hj2
        by_cases hji : j = i
        · subst hji; simp [Array.set!_eq_setIfInBounds]
        · simp [Array.set!_eq_setIfInBounds]
  exact hGen _ _ rfl

private theorem array_modify_bucket_perm (bkts : Array (Array Address)) (hsz : bkts.size = 256)
    (b : Nat) (hb : b < 256) (a : Address) :
    ((bkts.modify b (·.push a)).toList.map Array.toList).flatten.Perm
      (a :: (bkts.toList.map Array.toList).flatten) ∧
    (bkts.modify b (·.push a)).size = 256 ∧
    ∀ (j : Nat) (hj : j < 256),
      ((bkts.modify b (·.push a))[j]'(by simp [hsz]; omega)).toList =
        if j = b then (bkts[b]'(by omega)).toList ++ [a] else (bkts[j]'(by omega)).toList := by
  have hModEq : bkts.modify b (·.push a) = bkts.set b ((bkts[b]'(by omega)).push a) (by omega) := by
    apply Array.ext
    · simp [hsz]
    · intro j hj1 hj2
      by_cases hjb : j = b
      · subst hjb; simp [Array.getElem_modify_self]
      · rw [Array.getElem_modify_of_ne (Ne.symm hjb), Array.getElem_set_ne (by omega) (h := Ne.symm hjb)]
  refine ⟨?_, by simp [hsz], fun j hj => ?_⟩
  · rw [hModEq]
    have hFlat : ∀ (l : List (Array Address)) (idx : Nat) (hidx : idx < l.length) (x : Address),
        ((l.set idx (l[idx].push x)).map Array.toList).flatten.Perm
          (x :: (l.map Array.toList).flatten) := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        intro idx hidx x
        cases idx with
        | zero =>
          simp only [List.set_cons_zero, List.map_cons, List.flatten_cons, List.getElem_cons_zero,
            Array.toList_push, List.append_assoc]
          exact List.perm_middle
        | succ k =>
          simp only [List.set_cons_succ, List.map_cons, List.flatten_cons, List.getElem_cons_succ]
          have hRec := ih k (Nat.lt_of_succ_lt_succ hidx) x
          exact (List.Perm.append_left hd.toList hRec).trans List.perm_middle
    have hSet : (bkts.set b ((bkts[b]'(by omega)).push a) (by omega)).toList =
        bkts.toList.set b ((bkts.toList[b]'(by simpa [hsz] using hb)).push a) := by
      simp [Array.toList_set]
    rw [hSet]
    exact hFlat bkts.toList b (by simpa [hsz] using hb) a
  · by_cases hjb : j = b
    · subst hjb; simp [Array.getElem_modify_self]
    · simp [Array.getElem_modify_of_ne (Ne.symm hjb), hjb]

private theorem sortAddresses_spec (xs : Array Address) :
    (Ixon.CheckOrder.sortAddresses xs).toList.Perm xs.toList ∧
    (Ixon.CheckOrder.sortAddresses xs).toList.Pairwise (fun x y => addrLt y x = false) := by
  rw [← Ixon.CheckOrder.sortAddressesWith_eq 1 xs]
  unfold Ixon.CheckOrder.sortAddressesWith
  by_cases h512 : xs.size ≤ 512
  · simp only [h512, ↓reduceIte]
    exact qsort_perm_and_pairwise addrLt addrLt_irrefl
      (fun _ _ _ h1 h2 => addrLtFrom_trans 0 h1 h2)
      (fun _ _ _ h1 h2 => addrLtFrom_neg_trans 0 h1 h2) xs
  · simp only [h512, ↓reduceIte]
    dsimp only [Id.run, bind, pure]
    rw [array_init_buckets_loop]
    have hForXs :
        (forIn (m := Id) xs (#[], Array.replicate 256 #[]) fun a r =>
          if (a.hash.size == 0) = true then ForInStep.yield (r.1.push a, r.2)
          else ForInStep.yield (r.1, r.2.modify (a.hash.get! 0).toNat (·.push a))) =
        (forIn (m := Id) xs.toList (#[], Array.replicate 256 #[]) fun a r =>
          if (a.hash.size == 0) = true then ForInStep.yield (r.1.push a, r.2)
          else ForInStep.yield (r.1, r.2.modify (a.hash.get! 0).toNat (·.push a))) :=
      (Array.forIn_toList ..).symm
    rw [hForXs]
    have hSc : ∀ (l : List Address) (emp : Array Address) (bkts : Array (Array Address))
        (hsz : bkts.size = 256),
        (∀ a ∈ emp.toList, a.hash.size = 0) →
        (∀ b (hb : b < bkts.size), ∀ a ∈ bkts[b].toList, 0 < a.hash.size ∧ (a.hash.get! 0).toNat = b) →
        let res := forIn (m := Id) l (emp, bkts) fun a r =>
          if (a.hash.size == 0) = true then ForInStep.yield (r.1.push a, r.2)
          else ForInStep.yield (r.1, r.2.modify (a.hash.get! 0).toNat (·.push a))
        res.2.size = 256 ∧
        (res.1.toList ++ (res.2.toList.map Array.toList).flatten).Perm
          (l ++ emp.toList ++ (bkts.toList.map Array.toList).flatten) ∧
        (∀ a ∈ res.1.toList, a.hash.size = 0) ∧
        (∀ b (hb : b < res.2.size), ∀ a ∈ res.2[b].toList, 0 < a.hash.size ∧ (a.hash.get! 0).toNat = b) := by
      intro l
      induction l with
      | nil =>
        intro emp bkts hsz hEmp hBkts
        exact ⟨hsz, by simp [pure], hEmp, hBkts⟩
      | cons a rest ih =>
        intro emp bkts hsz hEmp hBkts
        dsimp only
        rw [List.forIn_cons]
        by_cases h0 : (a.hash.size == 0) = true
        · simp only [h0, ↓reduceIte]
          have hA0 : a.hash.size = 0 := eq_of_beq h0
          have hRec := ih (emp.push a) bkts hsz
            (fun x hx => by
              rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact hEmp x hx
              · exact hA0) hBkts
          refine ⟨hRec.1, hRec.2.1.trans ?_, hRec.2.2.1, hRec.2.2.2⟩
          simp only [Array.toList_push, List.append_assoc, List.cons_append]
          have hMid : (emp.toList ++ (a :: (bkts.toList.map Array.toList).flatten)).Perm
              (a :: (emp.toList ++ (bkts.toList.map Array.toList).flatten)) := List.perm_middle
          simpa [List.append_assoc] using (List.Perm.append_left rest hMid).trans List.perm_middle
        · have h0F : (a.hash.size == 0) = false := Bool.eq_false_iff.mpr h0
          simp only [h0F, Bool.false_eq_true, ↓reduceIte]
          have hPos : 0 < a.hash.size := by
            cases hszA : a.hash.size with
            | zero => simp [hszA] at h0F
            | succ _ => omega
          let b := (a.hash.get! 0).toNat
          have hb : b < 256 := UInt8.toNat_lt _
          have hMod := array_modify_bucket_perm bkts hsz b hb a
          have hRec := ih emp (bkts.modify b (·.push a)) hMod.2.1 hEmp
            (fun j hj x hx => by
              have hj256 : j < 256 := by rw [hMod.2.1] at hj; exact hj
              rw [hMod.2.2 j hj256] at hx
              by_cases hjb : j = b
              · subst hjb
                simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hx
                rcases hx with hx | rfl
                · exact hBkts b (by omega) x hx
                · exact ⟨hPos, rfl⟩
              · simp only [hjb, ↓reduceIte] at hx; exact hBkts j (by omega) x hx)
          refine ⟨hRec.1, hRec.2.1.trans ?_, hRec.2.2.1, hRec.2.2.2⟩
          have hp1 := List.Perm.append_left (rest ++ emp.toList) hMod.1
          simpa [List.append_assoc] using hp1.trans List.perm_middle
    have hReplFlat : ((Array.replicate 256 (#[] : Array Address)).toList.map Array.toList).flatten = [] := by
      have hGen : ∀ n, ((List.replicate n (#[] : Array Address)).map Array.toList).flatten = [] := by
        intro n; induction n with
        | zero => rfl
        | succ k ih => rw [List.replicate_succ, List.map_cons, List.flatten_cons, Array.toList_empty, List.nil_append, ih]
      rw [Array.toList_replicate]; exact hGen 256
    have hSc0 := hSc xs.toList #[] (Array.replicate 256 #[]) (by simp)
      (fun _ h => nomatch h) (fun b hb _ ha => by simp at ha)
    generalize hPair : (forIn (m := Id) xs.toList (#[], Array.replicate 256 #[]) fun a r =>
      if (a.hash.size == 0) = true then ForInStep.yield (r.1.push a, r.2)
      else ForInStep.yield (r.1, r.2.modify (a.hash.get! 0).toNat (·.push a))) = scPair
    rw [hPair] at hSc0
    rcases scPair with ⟨emp, bkts⟩
    dsimp only at hSc0 ⊢
    simp only [List.append_nil, hReplFlat] at hSc0
    have hMap1 : Ixon.CheckOrder.mapRangeChunks 1 4 256
        (fun b => (bkts[b]!).qsort (Ixon.CheckOrder.addrLtFrom 1)) =
        Ixon.CheckOrder.mapRangeAcc (fun b => (bkts[b]!).qsort (Ixon.CheckOrder.addrLtFrom 1))
          0 256 (Array.emptyWithCapacity 256) := rfl
    rw [hMap1]
    have hPushAll : ∀ (l : List Address) (acc : Array Address),
        (forIn (m := Id) l acc fun a out => ForInStep.yield (out.push a)).toList = acc.toList ++ l := by
      intro l; induction l with
      | nil => intro _; simp [pure]
      | cons x rest ih =>
        intro acc; rw [List.forIn_cons]; dsimp only [bind, pure]; rw [ih]; simp
    have hAppAll : ∀ (l : List (Array Address)) (acc : Array Address),
        (forIn (m := Id) l acc fun b out => ForInStep.yield (out ++ b)).toList =
        acc.toList ++ (l.map Array.toList).flatten := by
      intro l; induction l with
      | nil => intro _; simp [pure]
      | cons x rest ih =>
        intro acc; rw [List.forIn_cons]; dsimp only [bind, pure]; rw [ih]; simp [Array.toList_append, List.append_assoc]
    rw [← Array.forIn_toList, ← Array.forIn_toList, hAppAll, hPushAll]
    have hE0 : (Array.emptyWithCapacity xs.size : Array Address).toList = [] := rfl
    have hE256 : (Array.emptyWithCapacity 256 : Array (Array Address)).toList = [] := rfl
    rw [hE0, List.nil_append, mapRangeAcc_toList_eq, hE256, List.nil_append]
    have hListEq : (((List.range (256 - 0)).map fun k => (bkts[0 + k]!).qsort (Ixon.CheckOrder.addrLtFrom 1)).map Array.toList) =
        bkts.toList.map (fun bk => (bk.qsort (Ixon.CheckOrder.addrLtFrom 1)).toList) := by
      apply List.ext_getElem
      · simp [hSc0.1]
      · intro i hi1 hi2
        have hi256 : i < 256 := by simp at hi1; omega
        rw [List.getElem_map, List.getElem_map, List.getElem_map, List.getElem_range]
        have hGetBang : bkts[i]! = bkts[i]'(by rw [hSc0.1]; exact hi256) := by
          simp [hSc0.1, hi256]
        rw [Nat.zero_add, hGetBang, Array.getElem_toList]
    rw [hListEq]
    exact radix_combine_spec 0 id xs emp bkts hSc0.1
      (fun bk => bk.qsort (Ixon.CheckOrder.addrLtFrom 1))
      hSc0.2.1 hSc0.2.2.1 (fun b hb => hSc0.2.2.2 b (by rw [hSc0.1]; exact hb)) fun b hb =>
        qsort_perm_and_pairwise (Ixon.CheckOrder.addrLtFrom 1)
          (fun x => addrLtFrom_go_irrefl x.hash 1 (min x.hash.size x.hash.size))
          (fun _ _ _ h1 h2 => addrLtFrom_trans 1 h1 h2)
          (fun _ _ _ h1 h2 => addrLtFrom_neg_trans 1 h1 h2) _

private theorem sortAddresses_eq_of_sorted_perm (xs ys : Array Address)
    (hPerm : xs.toList.Perm ys.toList)
    (hSorted : ys.toList.Pairwise (fun x y => addrLt y x = false)) :
    Ixon.CheckOrder.sortAddresses xs = ys := by
  have hSpec := sortAddresses_spec xs
  exact Array.ext' (perm_pairwise_eq_of_key id (hSpec.1.trans hPerm) hSpec.2 hSorted (Or.inr fun _ _ h => h))

/-- `Ixon.CheckOrder.wholeEnv` always returns duplicate-free addresses (`Nodup`),
allowing `prepareRecordsFastCore` to call `Artifact.materializeOrderParNodup`
and skip the 16-bucket HashSet `Nodup` check completely. -/
private theorem wholeEnv_nodup (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : Array (Address × Ixon.Constant)) :
    (Ixon.CheckOrder.wholeEnv t pre constants).toList.Nodup := by
  unfold Ixon.CheckOrder.wholeEnv
  dsimp only [Id.run, bind, pure]
  generalize (forIn (m := Id) pre.records
      (constants.foldl (fun (m : Std.HashMap Address Ixon.Constant) (x : Address × Ixon.Constant) => m.insert x.1 x.2) {})
      fun x st => if st.contains x.1 then ForInStep.yield st else ForInStep.yield (st.insert x.1 x.2)) = store
  generalize (Ixon.CheckOrder.order store _ _) = ords
  generalize (buildIndex _ store.toArray) = idx
  have hInner : ∀ (rs : List Address) (seen : Std.HashSet Address) (out : Array Address),
      out.toList.Nodup → (∀ x ∈ out.toList, seen.contains x = true) →
      let p := forIn (m := Id) rs (seen, out) fun r s =>
        if (s.1.contains r || !store.contains r) = true then ForInStep.yield s
        else ForInStep.yield (s.1.insert r, s.2.push r)
      p.2.toList.Nodup ∧ ∀ x ∈ p.2.toList, p.1.contains x = true := by
    intro rs
    induction rs with
    | nil => intro seen out hNd hSub; exact ⟨hNd, hSub⟩
    | cons r rest ih =>
      intro seen out hNd hSub
      dsimp only
      rw [List.forIn_cons]; dsimp only [bind, pure]
      by_cases hc : (seen.contains r || !store.contains r) = true
      · simp only [hc, ↓reduceIte]; exact ih seen out hNd hSub
      · have hcF : (seen.contains r || !store.contains r) = false := Bool.eq_false_iff.mpr hc
        simp only [hcF, Bool.false_eq_true, ↓reduceIte]
        have hNotSeen : seen.contains r = false := by
          cases hs : seen.contains r with
          | false => rfl
          | true => simp [hs] at hcF
        have hNotMem : r ∉ out.toList := fun hmem => by
          have := hSub r hmem; rw [hNotSeen] at this; cases this
        apply ih (seen.insert r) (out.push r)
        · rw [Array.toList_push, List.nodup_append]
          exact ⟨hNd, by simp, fun x hx y hy => by
            rw [List.mem_singleton] at hy; subst hy; intro heq; subst heq; exact hNotMem hx⟩
        · intro x hx
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
          rcases hx with hx | rfl
          · exact Or.inr (hSub x hx)
          · exact Or.inl rfl
  have hOuter : ∀ (ls : List Address)
      (seen : Std.HashSet Address) (out : Array Address),
      out.toList.Nodup → (∀ x ∈ out.toList, seen.contains x = true) →
      let p := forIn (m := Id) ls (seen, out) fun address s =>
        if s.1.contains address = true then ForInStep.yield s
        else
          let s1 := forIn (m := Id) (Ixon.CheckOrder.recursorRecords idx address)
            (s.1.insert address, s.2.push address) fun r s' =>
              if (s'.1.contains r || !store.contains r) = true then ForInStep.yield s'
              else ForInStep.yield (s'.1.insert r, s'.2.push r)
          ForInStep.yield (s1.1, s1.2)
      p.2.toList.Nodup ∧ ∀ x ∈ p.2.toList, p.1.contains x = true := by
    intro ls
    induction ls with
    | nil => intro seen out hNd hSub; exact ⟨hNd, hSub⟩
    | cons a rest ih =>
      intro seen out hNd hSub
      dsimp only
      rw [List.forIn_cons]; dsimp only [bind, pure]
      by_cases hc : seen.contains a = true
      · simp only [hc, ↓reduceIte]; exact ih seen out hNd hSub
      · have hcF : seen.contains a = false := Bool.eq_false_iff.mpr hc
        simp only [hcF, Bool.false_eq_true, ↓reduceIte]
        have hNotMem : a ∉ out.toList := fun hmem => by
          have := hSub a hmem; rw [hcF] at this; cases this
        have hNd1 : (out.push a).toList.Nodup := by
          rw [Array.toList_push, List.nodup_append]
          exact ⟨hNd, by simp, fun x hx y hy => by
            rw [List.mem_singleton] at hy; subst hy; intro heq; subst heq; exact hNotMem hx⟩
        have hSub1 : ∀ x ∈ (out.push a).toList, (seen.insert a).contains x = true := by
          intro x hx
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
          rcases hx with hx | rfl
          · exact Or.inr (hSub x hx)
          · exact Or.inl rfl
        rw [← Array.forIn_toList]
        have hIn := hInner (Ixon.CheckOrder.recursorRecords idx a).toList (seen.insert a) (out.push a) hNd1 hSub1
        exact ih _ _ hIn.1 hIn.2
  have hProj : ∀ (seen : Std.HashSet Address) (recs : List (Address × Ixon.Constant)) (acc : Array Address),
      (recs.map Prod.fst).Nodup →
      acc.toList.Nodup →
      (∀ x ∈ acc.toList, x ∉ recs.map Prod.fst) →
      (∀ x ∈ acc.toList, seen.contains x = false) →
      let p := forIn (m := Id) recs acc fun x pr =>
        let o := Ixon.CheckOrder.owner x.1 x.2
        if (o != x.1 && seen.contains o && !seen.contains x.1) = true then
          ForInStep.yield (pr.push x.1)
        else ForInStep.yield pr
      p.toList.Nodup ∧ ∀ x ∈ p.toList, seen.contains x = false := by
    intro seen recs
    induction recs with
    | nil => intro acc _ hNd _ hDisj; exact ⟨hNd, hDisj⟩
    | cons r rest ih =>
      intro acc hRecsNd hAccNd hAccNotIn hDisj
      rcases r with ⟨a, c⟩
      simp only [List.map_cons, List.nodup_cons] at hRecsNd
      dsimp only
      rw [List.forIn_cons]; dsimp only [bind, pure]
      have hRestNotIn : ∀ x ∈ acc.toList, x ∉ rest.map Prod.fst := fun x hx hmem =>
        hAccNotIn x hx (List.mem_cons_of_mem a hmem)
      by_cases hc : (Ixon.CheckOrder.owner a c != a && seen.contains (Ixon.CheckOrder.owner a c) && !seen.contains a) = true
      · simp only [hc, ↓reduceIte]
        have hNotSeen : seen.contains a = false := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          exact hc.2
        have hANotAcc : a ∉ acc.toList := fun hmem => hAccNotIn a hmem (List.mem_cons_self ..)
        apply ih (acc.push a) hRecsNd.2
        · rw [Array.toList_push, List.nodup_append]
          exact ⟨hAccNd, by simp, fun x hx y hy => by
            rw [List.mem_singleton] at hy; subst hy; intro heq; subst heq; exact hANotAcc hx⟩
        · intro x hx
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hRestNotIn x hx
          · exact hRecsNd.1
        · intro x hx
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hDisj x hx
          · exact hNotSeen
      · have hcF : (Ixon.CheckOrder.owner a c != a && seen.contains (Ixon.CheckOrder.owner a c) && !seen.contains a) = false :=
          Bool.eq_false_iff.mpr hc
        simp only [hcF, Bool.false_eq_true, ↓reduceIte]
        exact ih acc hRecsNd.2 hAccNd hRestNotIn hDisj
  have hForOrds :
      (forIn (m := Id) ords
        ((Std.HashSet.emptyWithCapacity store.size : Std.HashSet Address),
         (Array.emptyWithCapacity store.size : Array Address))
        fun address s =>
          if s.1.contains address = true then ForInStep.yield s
          else
            let s1 := forIn (m := Id) (Ixon.CheckOrder.recursorRecords idx address)
              (s.1.insert address, s.2.push address) fun r s' =>
                if (s'.1.contains r || !store.contains r) = true then ForInStep.yield s'
                else ForInStep.yield (s'.1.insert r, s'.2.push r)
            ForInStep.yield (s1.1, s1.2)) =
      (forIn (m := Id) ords.toList
        ((Std.HashSet.emptyWithCapacity store.size : Std.HashSet Address),
         (Array.emptyWithCapacity store.size : Array Address))
        fun address s =>
          if s.1.contains address = true then ForInStep.yield s
          else
            let s1 := forIn (m := Id) (Ixon.CheckOrder.recursorRecords idx address)
              (s.1.insert address, s.2.push address) fun r s' =>
                if (s'.1.contains r || !store.contains r) = true then ForInStep.yield s'
                else ForInStep.yield (s'.1.insert r, s'.2.push r)
            ForInStep.yield (s1.1, s1.2)) :=
    (Array.forIn_toList ..).symm
  rw [hForOrds]
  have hO := hOuter ords.toList
    (Std.HashSet.emptyWithCapacity store.size)
    (Array.emptyWithCapacity store.size)
    (by exact List.nodup_nil)
    (fun _ h => nomatch h)
  generalize hOutPair : forIn (m := Id) ords.toList
    ((Std.HashSet.emptyWithCapacity store.size : Std.HashSet Address),
     (Array.emptyWithCapacity store.size : Array Address)) _ = outPair at hO ⊢
  rcases outPair with ⟨seen, out⟩
  dsimp only at hO ⊢
  rw [← Array.forIn_toList]
  have hP := hProj seen store.toArray.toList (Array.emptyWithCapacity (store.size / 3))
    (hashMap_toArray_keys_nodup store)
    (by exact List.nodup_nil)
    (fun _ h => nomatch h)
    (fun _ h => nomatch h)
  generalize hPrArr : forIn (m := Id) store.toArray.toList
    (Array.emptyWithCapacity (store.size / 3) : Array Address) _ = projs at hP ⊢
  dsimp only at hP ⊢
  rw [Array.toList_filter]
  apply List.Pairwise.filter
  rw [Array.toList_append, List.pairwise_append]
  have hPerm := (sortAddresses_spec projs).1
  refine ⟨hO.1, hPerm.nodup_iff.mpr hP.1, fun x hx y hy heq => ?_⟩
  subst heq
  have hT := hO.2 x hx
  have hF := hP.2 x (hPerm.mem_iff.mp hy)
  rw [hT] at hF
  cases hF

private theorem sortAddrs_eq_sortAddresses [BEq Ordering] [LawfulBEq Ordering]
    (workers : Nat) (xs : Array Address) :
    sortAddrs workers xs = Ixon.CheckOrder.sortAddresses xs := by
  rw [sortAddrs_eq_qsort]
  have hLtEq : (fun a b : Address => a.cmpBytes b == .lt) = addrLt :=
    funext fun a => funext fun b => (addrLt_eq_cmpBytes a b).symm
  rw [hLtEq]
  have hQ := qsort_perm_and_pairwise addrLt addrLt_irrefl
    (fun _ _ _ h1 h2 => addrLtFrom_trans 0 h1 h2)
    (fun _ _ _ h1 h2 => addrLtFrom_neg_trans 0 h1 h2) xs
  exact (sortAddresses_eq_of_sorted_perm xs (xs.qsort addrLt) hQ.1.symm hQ.2).symm

private theorem foldl_forIn_store_keys_perm (store : Std.HashMap Address Ixon.Constant) :
    (Id.run do
      let mut keys : Array Address := Array.mkEmpty store.size
      for (a, _) in store do keys := keys.push a
      return keys).toList.Perm (store.toArray.toList.map Prod.fst) := by
  dsimp only [Id.run, bind, pure]
  have hKeysEq : (forIn (m := Id) store (Array.mkEmpty store.size)
      fun (x : Address × Ixon.Constant) (keys : Array Address) => ForInStep.yield (keys.push x.1)) =
      store.toList.foldl (fun keys (x : Address × Ixon.Constant) => keys.push x.1) #[] := by
    rw [Std.HashMap.forIn_eq_forIn_toList]
    have hE : (Array.mkEmpty store.size : Array Address) = #[] := rfl
    rw [hE]
    have hStep : ∀ (l : List (Address × Ixon.Constant)) (acc : Array Address),
        forIn (m := Id) l acc (fun x keys => ForInStep.yield (keys.push x.1)) =
        l.foldl (fun keys x => keys.push x.1) acc := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x rest ih => intro acc; rw [List.forIn_cons, List.foldl_cons]; exact ih _
    exact hStep store.toList #[]
  rw [hKeysEq]
  have hFoldPush : ∀ (l : List (Address × Ixon.Constant)) (acc : Array Address),
      (l.foldl (fun keys x => keys.push x.1) acc).toList = acc.toList ++ l.map Prod.fst := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x rest ih =>
      intro acc; simp only [List.foldl_cons, List.map_cons]
      rw [ih, Array.toList_push, List.append_assoc, List.singleton_append]
  rw [hFoldPush, Array.toList_empty, List.nil_append, Std.HashMap.toList_toArray]

private theorem hashMap_foldl_insert_keys_perm (xs : List (Address × Ixon.Constant))
    (hNd : (xs.map Prod.fst).Nodup) :
    (xs.foldl (fun (m : Std.HashMap Address Ixon.Constant) (p : Address × Ixon.Constant) =>
      m.insert p.1 p.2) {}).toArray.toList.map Prod.fst |>.Perm (xs.map Prod.fst) := by
  have hMem : ∀ (ys : List (Address × Ixon.Constant)) (m : Std.HashMap Address Ixon.Constant) (a : Address),
      (ys.foldl (fun (m : Std.HashMap Address Ixon.Constant) (p : Address × Ixon.Constant) =>
        m.insert p.1 p.2) m).contains a = true ↔
      m.contains a = true ∨ a ∈ ys.map Prod.fst := by
    intro ys
    induction ys with
    | nil => intro m a; simp
    | cons p rest ih =>
      intro m a
      simp only [List.foldl_cons, List.map_cons, List.mem_cons]
      rw [ih, Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ((rfl | hm) | hr)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hm
        · exact Or.inr (Or.inr hr)
      · rintro (hm | (rfl | hr))
        · exact Or.inl (Or.inr hm)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hr
  apply (List.perm_ext_iff_of_nodup (hashMap_toArray_keys_nodup _) hNd).mpr
  intro a
  rw [Std.HashMap.toList_toArray]
  have hInKeys : a ∈ (xs.foldl (fun (m : Std.HashMap Address Ixon.Constant) (p : Address × Ixon.Constant) =>
      m.insert p.1 p.2) {}).toList.map Prod.fst ↔
      (xs.foldl (fun (m : Std.HashMap Address Ixon.Constant) (p : Address × Ixon.Constant) =>
      m.insert p.1 p.2) {}).contains a = true := by
    rw [List.mem_map, Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨k, v⟩, hmem, rfl⟩
      exact ⟨v, Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem⟩
    · intro ⟨v, hv⟩
      exact ⟨(a, v), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hv, rfl⟩
  rw [hInKeys, hMem]
  simp

/-- Parallel `Ixon.CheckOrder.wholeEnv` reusing the already-built `input` store,
skipping `keys` HashMap-iteration + 122k radix sort when `!addedPre` and pre-sorted
keys are available, overlapping `buildIndex` and `literalEdgesFromMasks`+`groundEdges`,
and running parallel zero-copy `arrayFilterParWith` on `out ++ projections`,
proved bit-for-bit equal to `Ixon.CheckOrder.wholeEnv t pre constants.toArray`. -/
private def wholeEnvParIO {limits : Limits} (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant)) (input : RecordStore)
    (hInput : input = constants.toArray.foldl (fun m (a, c) => m.insert a c) {})
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (hStoreVc : ∀ (a : Address) (c : Ixon.Constant), input[a]? = some c → vcMap[a]?.map (VerifiedConst.const) = some c)
    (workers : Nat) (persist : Bool) (phaseLog : Bool)
    (litMasks? : Option (PreLitMasks limits vcMap) := none)
    (sortedKeys? : Option { ks : Array Address //
      ks.toList.Perm (constants.map Prod.fst) ∧
      ks.toList.Nodup ∧
      ks.toList.Pairwise (fun x y => addrLt y x = false) } := none) :
    IO ({ ord : Array Address // ord = Ixon.CheckOrder.wholeEnv t pre constants.toArray } ×
      Array Address × Array Nat × Array KeepItem) := do
  let t0 ← IO.monoMsNow
  let storePair := pre.records.foldl (fun (st, ad) (a, c) =>
    if st.contains a then (st, ad) else (st.insert a c, true)) (input, false)
  let store := storePair.1
  let addedPre := storePair.2
  have hMergeSpec := mergePreRecords_spec pre.records.toList input false
  have hStoreFoldEq : storePair = pre.records.toList.foldl (fun (st, ad) (a, c) =>
      if st.contains a then (st, ad) else (st.insert a c, true)) (input, false) := by
    dsimp only [storePair]
    rw [← Array.foldl_toList]
  have hStoreSpecEq : store = Id.run (do
      let mut store := input
      for (a, c) in pre.records do
        unless store.contains a do store := store.insert a c
      return store) := by
    dsimp only [store]
    rw [hStoreFoldEq, hMergeSpec.1]
    dsimp only [Id.run, bind, pure]
    rw [← Array.forIn_toList]
    have hFor : ∀ (xs : List (Address × Ixon.Constant)) (s : RecordStore),
        (forIn (m := Id) xs s fun x st =>
          if st.contains x.1 then ForInStep.yield st else ForInStep.yield (st.insert x.1 x.2)) =
        xs.foldl (fun st x => if st.contains x.1 then st else st.insert x.1 x.2) s := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons p rest ih =>
        intro s; rw [List.forIn_cons, List.foldl_cons]
        cases hc : s.contains p.1
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih _
        · simp only [↓reduceIte]; exact ih _
    exact (hFor pre.records.toList input).symm
  let evidence : RecordStore := pre.evidence.foldl
    (fun m (a, c) => if store.contains a then m else m.insert a c) {}
  let records := store.toArray
  let look : Store := fun a => store[a]? <|> evidence[a]?
  let roles : Bindings .anon := bindingsOf look t
  let first := Ixon.CheckOrder.firstOwners pre roles.names store
  if persist && workers > 1 then
    markPersistentAny store
    markPersistentAny evidence
    markPersistentAny records
    markPersistentAny look
    markPersistentAny roles
  have hRecIn : ∀ (k : Nat) (hk : k < records.size),
      (!addedPre || input.contains records[k].1) = true → input[records[k].1]? = some records[k].2 := by
    intro k hk hCond
    have hMemArr : records[k] ∈ store.toArray := Array.getElem_mem hk
    have hStoreGet : store[records[k].1]? = some records[k].2 :=
      (Std.HashMap.mem_toArray_iff_getElem?_eq_some (m := store)).mp hMemArr
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hCond
    rcases hCond with hAdF | hInC
    · have hEqInp : store = input := by
        dsimp only [store, addedPre] at hAdF ⊢
        rw [hStoreFoldEq] at hAdF ⊢
        exact hMergeSpec.2.1 hAdF
      rwa [← hEqInp]
    · have hEqAt : store[records[k].1]? = input[records[k].1]? := by
        dsimp only [store]
        rw [hStoreFoldEq]
        exact hMergeSpec.2.2 records[k].1 hInC
      rwa [← hEqAt]
  let t1 ← IO.monoMsNow
  let indexTask := runPar workers fun _ => buildIndex look records
  let extraTask := runPar workers fun _ =>
    let litEd := match litMasks? with
      | some lm => literalEdgesFromMasks workers roles.names records input addedPre vcMap lm
      | none => literalEdgesWith workers roles.names records
    Ixon.CheckOrder.mergeEdges (Ixon.CheckOrder.groundEdges roles.names) litEd
  let keysTask : Task (Array Address) :=
    if !addedPre then
      match sortedKeys? with
      | some ⟨ks, _, _, _⟩ => Task.pure ks
      | none =>
        runPar workers fun _ => Id.run do
          let mut keys : Array Address := Array.mkEmpty store.size
          for (a, _) in store do keys := keys.push a
          return Ixon.CheckOrder.sortAddressesWith workers keys
    else
      runPar workers fun _ => Id.run do
        let mut keys : Array Address := Array.mkEmpty store.size
        for (a, _) in store do keys := keys.push a
        return Ixon.CheckOrder.sortAddressesWith workers keys
  let extra := extraTask.get
  let keysSorted := keysTask.get
  let t2 ← IO.monoMsNow
  let ordPair := Ixon.CheckOrder.topoLevelOrderWithWaves workers store extra first keysSorted store.size
  let ordered := ordPair.1
  let ordWaveEnds := ordPair.2
  let t3 ← IO.monoMsNow
  let index := indexTask.get
  let t4 ← IO.monoMsNow
  let res := Id.run do
    let mut seen : Std.HashSet Address := Std.HashSet.emptyWithCapacity store.size
    let mut out : Array Address := Array.emptyWithCapacity store.size
    for address in ordered do
      if seen.contains address then continue
      seen := seen.insert address
      out := out.push address
      for r in Ixon.CheckOrder.recursorRecords index address do
        unless seen.contains r || !store.contains r do
          seen := seen.insert r
          out := out.push r
    let mut projections : Array Address := Array.emptyWithCapacity (store.size / 3)
    for (a, c) in records do
      let o := Ixon.CheckOrder.owner a c
      if o != a && seen.contains o && !seen.contains a then projections := projections.push a
    projections := sortAddrs workers projections
    let filtPred : Address → Bool := if addedPre then input.contains else store.contains
    return arrayFilterParWith workers filtPred (out ++ projections)
  let t5 ← IO.monoMsNow
  if phaseLog then
    IO.eprintln s!"[whole-fast]   wholeEnvPar: setup={t1 - t0}ms extra+keys={t2 - t1}ms postorder={t3 - t2}ms idxWait={t4 - t3}ms finish={t5 - t4}ms"
  let keep : Array KeepItem :=
    if store.size > 4096 then
      if persist && workers > 1 then
        #[.recIndex index, .extraMap extra, .addrs keysSorted]
      else
        #[.store store, .recArr records, .recIndex index, .extraMap extra, .addrs keysSorted]
    else #[]
  have hEq : res = Ixon.CheckOrder.wholeEnv t pre constants.toArray := by
    have hIdx : index = buildIndex look records := runPar_get workers _
    have hLitEq : (match litMasks? with
        | some lm => literalEdgesFromMasks workers roles.names records input addedPre vcMap lm
        | none => literalEdgesWith workers roles.names records) = literalEdges roles.names records := by
      cases litMasks? with
      | none => exact literalEdgesWith_eq workers roles.names records
      | some lm => exact literalEdgesFromMasks_eq workers roles.names records input addedPre vcMap lm hRecIn hStoreVc
    have hExt : extra = Ixon.CheckOrder.mergeEdges (Ixon.CheckOrder.groundEdges roles.names)
        (literalEdges roles.names records) := by
      dsimp only [extra, extraTask]
      rw [runPar_get]
      rw [hLitEq]
    have hSortEq : Ixon.CheckOrder.sortAddressesWith workers = Ixon.CheckOrder.sortAddresses :=
      funext (Ixon.CheckOrder.sortAddressesWith_eq workers)
    have hSortAddrsEq : sortAddrs workers = Ixon.CheckOrder.sortAddresses :=
      funext (sortAddrs_eq_sortAddresses workers)
    have hEqInpOfFalse : addedPre = false → store = input := by
      intro hAd
      dsimp only [store, addedPre] at hAd ⊢
      rw [hStoreFoldEq] at hAd ⊢
      exact hMergeSpec.2.1 hAd
    have hKeys : keysSorted = Id.run (do
        let mut keys : Array Address := Array.mkEmpty store.size
        for (a, _) in store do keys := keys.push a
        return Ixon.CheckOrder.sortAddresses keys) := by
      dsimp only [keysSorted, keysTask]
      by_cases hAd : addedPre = true
      · simp only [hAd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [runPar_get, hSortEq]
      · have hAdF : addedPre = false := Bool.eq_false_iff.mpr hAd
        simp only [hAdF, Bool.not_false, ↓reduceIte]
        match sortedKeys? with
        | none =>
          rw [runPar_get, hSortEq]
        | some ⟨ks, hPermKs, hNdKs, hSortKs⟩ =>
          have hEqInp : store = input := hEqInpOfFalse hAdF
          have hRawKeysPerm := foldl_forIn_store_keys_perm store
          have hInpFold : input = constants.foldl (fun (m : Std.HashMap Address Ixon.Constant) (p : Address × Ixon.Constant) =>
              m.insert p.1 p.2) {} := by
            rw [hInput, ← Array.foldl_toList]
          have hNdConst : (constants.map Prod.fst).Nodup := hPermKs.nodup_iff.mp hNdKs
          have hStorePerm : (store.toArray.toList.map Prod.fst).Perm (constants.map Prod.fst) := by
            rw [hEqInp, hInpFold]
            exact hashMap_foldl_insert_keys_perm constants hNdConst
          have hTotalPerm : (Id.run do
              let mut keys : Array Address := Array.mkEmpty store.size
              for (a, _) in store do keys := keys.push a
              return keys).toList.Perm ks.toList :=
            hRawKeysPerm.trans (hStorePerm.trans hPermKs.symm)
          exact (sortAddresses_eq_of_sorted_perm _ ks hTotalPerm hSortKs).symm
    have hOrd : ordered = Ixon.CheckOrder.order store extra first := by
      unfold Ixon.CheckOrder.order
      dsimp only [ordered, ordPair]
      rw [Ixon.CheckOrder.topoLevelOrderWithWaves_fst, Ixon.CheckOrder.topoLevelOrderWith_eq, hKeys]
      rfl
    have hFiltPredEq : (if addedPre then input.contains else store.contains) = input.contains := by
      by_cases hAd : addedPre = true
      · simp [hAd]
      · have hAdF : addedPre = false := Bool.eq_false_iff.mpr hAd
        simp [hAdF, hEqInpOfFalse hAdF]
    have hFiltParEq : arrayFilterParWith workers = fun p xs => xs.filter p :=
      funext fun p => funext (arrayFilterParWith_eq workers p)
    dsimp only [res]
    rw [hFiltPredEq, hFiltParEq, hSortAddrsEq, hOrd, hIdx, hExt]
    unfold Ixon.CheckOrder.wholeEnv
    dsimp only [evidence, records, look, roles, first]
    rw [hStoreSpecEq]
    subst hInput
    rfl
  return (⟨res, hEq⟩, ordered, ordWaveEnds, keep)

/-- Result of single-pass `prepareRecordsFastIO`, carrying erased proofs of
`Artifact.prepareRecords`, `AllVerified` on the ordered records, blob
authentication, `admitBinding`, and `Nodup` on decoded addresses. -/
structure FastPrepared (artifact : Ixon.Env) (limits : Limits) where
  input : Artifact.PreparedRecords
  hPrep : Artifact.prepareRecords artifact limits = .ok input
  hOrd : AllVerified limits input.prepared.records input.constants
  hBlobs : firstMismatch Address.admissionHash 0 input.prepared.blobs = none
  hAdmit : admitBinding Address.admissionHash input.prepared.binding = .ok input.prepared.table
  hNodup : (input.constants.map Prod.fst).Nodup
  orderArr : Array Address
  hOrderArr : orderArr.toList = input.prepared.records.map Prod.fst
  hPreOrd : preflight limits input.prepared.records input.prepared.blobs = .ok ()
  hUniqOrd : uniqueKeys input.prepared.records input.prepared.blobs = .ok ()
  store : RecordStore
  hStoreGet : ∀ (a : Address), store[a]? = (recordMap input.constants.toArray)[a]?
  orderedRaw : Array Address := #[]
  ordWaveEnds : Array Nat := #[]
  keepItems : Array KeepItem := #[]

/-- Primary key of a declaration (`none` for `.basisDecl` or empty `.indDecl`). -/
@[inline] private def declHeadKey? : Declaration .anon → Option (Key .anon)
  | .axiomDecl cv => some cv.name
  | .defnDecl cv _ _ => some cv.name
  | .thmDecl cv _ => some cv.name
  | .opaqueDecl cv _ => some cv.name
  | .quotDecl _ cv => some cv.name
  | .indDecl (ci :: _) _ => some ci.toConstantVal.name
  | .indDecl [] _ | .basisDecl _ => none

/-- Map `topoLevelOrderWithWaves`'s `ordered`-indexed `ordWaveEnds` to exact
`prepDecls`-indexed Phase-A wave boundaries in O(N) via a single linear pass
building `addrWave` and scanning `ds` once. -/
private def mapOrdWavesToDecls (table : Ix.Kernel.RoleTable) (store : RecordStore)
    (ordered : Array Address) (ordWaveEnds : Array Nat)
    (ds : Array (Declaration .anon)) (preCount : Nat := 0) : Array Nat := Id.run do
  if ordWaveEnds.size ≤ 1 || ordered.isEmpty || ds.isEmpty then
    return #[]
  let nOrd := ordered.size
  let nWaves := ordWaveEnds.size
  let mut addrWave : Std.HashMap Address Nat := Std.HashMap.emptyWithCapacity nOrd
  let mut w : Nat := 0
  for k in [0:nOrd] do
    while w < nWaves && k ≥ ordWaveEnds[w]! do
      w := w + 1
    addrWave := addrWave.insert ordered[k]! w
  let mut roleOwner : Std.HashMap Ix.Kernel.Role Address := Std.HashMap.emptyWithCapacity table.bound.size
  for (r, a) in table.bound do
    let ow := match store[a]? with
      | some c => Ixon.CheckOrder.owner a c
      | none => a
    roleOwner := roleOwner.insert r ow
  let mut out : Array Nat := Array.emptyWithCapacity (nWaves + 1)
  let startIdx := if preCount < ds.size then preCount else 0
  if startIdx > 0 then
    out := out.push startIdx
  let mut curWave : Nat := 0
  for idx in [startIdx:ds.size] do
    let wave? : Option Nat :=
      match declHeadKey? ds[idx]! with
      | some (.id a) =>
        match addrWave[a]? with
        | some wk => some wk
        | none =>
          match store[a]? with
          | some c => addrWave[Ixon.CheckOrder.owner a c]?
          | none => none
      | some (.role r) =>
        match roleOwner[r]? with
        | some ow => addrWave[ow]?
        | none => none
      | some (.aux _ _) | none => none
    if let some wk := wave? then
      if wk > curWave then
        if idx > 0 && (out.isEmpty || out.back! < idx) then
          out := out.push idx
        curWave := wk
  if out.isEmpty || out.back! < ds.size then
    out := out.push ds.size
  return out

private theorem resolveSource_mono {s₁ s₂ : Store}
    (hMono : ∀ a c, s₁ a = some c → s₂ a = some c)
    (a : Address) (c : Ixon.Constant) {r : ConstRef Address}
    (h : resolveSource s₁ a c = some r) : resolveSource s₂ a c = some r := by
  unfold resolveSource at h ⊢
  cases hc : c.info with
  | defn _ | recr _ | axio _ | quot _ =>
    simp [hc] at h ⊢; exact h
  | muts _ =>
    simp [hc] at h
  | dPrj p | iPrj p | rPrj p | cPrj p =>
    simp only [hc, bind, Option.bind] at h ⊢
    cases hg : (guard (emptyTables c = true) : Option Unit) with
    | none => rw [hg] at h; cases h
    | some _ =>
      rw [hg] at h; dsimp only at h ⊢
      cases hs : s₁ p.block with
      | none => rw [hs] at h; cases h
      | some owner =>
        rw [hs] at h; rw [hMono p.block owner hs]; exact h

private theorem except_bind_mono_ok {α β ε : Type} {x₁ x₂ : Except ε α} {f₁ f₂ : α → Except ε β} {v : β}
    (h : (x₁ >>= f₁) = .ok v)
    (hx : ∀ a, x₁ = .ok a → x₂ = .ok a)
    (hf : ∀ a, x₁ = .ok a → f₁ a = .ok v → f₂ a = .ok v) :
    (x₂ >>= f₂) = .ok v := by
  cases h1 : x₁ with
  | error e => rw [h1] at h; cases h
  | ok a =>
    rw [h1] at h
    rw [hx a h1]
    exact hf a h1 h

private theorem forIn_list_except_mono {α β ε : Type}
    (f₁ f₂ : α → β → Except ε (ForInStep β)) :
    ∀ (xs : List α) (b : β) (res : β),
      (∀ a ∈ xs, ∀ s r, f₁ a s = .ok r → f₂ a s = .ok r) →
      forIn (m := Except ε) xs b f₁ = .ok res →
      forIn (m := Except ε) xs b f₂ = .ok res
  | [], _, _, _, h => h
  | x :: rest, b, res, hstep, h => by
    simp only [List.forIn_cons, bind, Except.bind] at h ⊢
    cases hx : f₁ x b with
    | error e => rw [hx] at h; cases h
    | ok r =>
      rw [hx] at h
      rw [hstep x (List.mem_cons_self ..) b r hx]
      cases r with
      | done d => exact h
      | yield b' =>
        exact forIn_list_except_mono f₁ f₂ rest b' res
          (fun a ha => hstep a (List.mem_cons_of_mem x ha)) h

private theorem preludeRecords_mono (table : Ix.Kernel.RoleTable) {s₁ s₂ : Store}
    (hMono : ∀ a c, s₁ a = some c → s₂ a = some c) (groups : List (List Ix.Kernel.Role))
    {rs : Array (Address × Ixon.Constant)}
    (h : Ix.RoleBinding.preludeRecords table s₁ groups = .ok rs) :
    Ix.RoleBinding.preludeRecords table s₂ groups = .ok rs := by
  unfold Ix.RoleBinding.preludeRecords at h ⊢
  refine except_bind_mono_ok h (fun st hst => ?_) (fun _ _ hr => hr)
  refine forIn_list_except_mono _ _ groups (#[], #[]) st (fun group _ s r hr => ?_) hst
  refine except_bind_mono_ok hr (fun st1 hst1 => ?_) (fun _ _ hfin => hfin)
  refine forIn_list_except_mono _ _ group s st1 (fun role _ s1 r1 hr1 => ?_) hst1
  dsimp only at hr1 ⊢
  cases ha : table.addressOf? role with
  | none =>
    simp [ha, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr1
  | some address =>
    simp only [ha] at hr1
    dsimp only at hr1 ⊢
    cases hs1 : s₁ address with
    | none =>
      simp [hs1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr1
    | some record =>
      simp only [hs1] at hr1
      rw [hMono address record hs1]
      dsimp only at hr1 ⊢
      cases hres1 : resolveSource s₁ address record with
      | none =>
        simp [hres1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr1
      | some ref =>
        simp only [hres1] at hr1
        rw [resolveSource_mono hMono address record hres1]
        dsimp only at hr1 ⊢
        refine except_bind_mono_ok hr1 (fun st2 hst2 => ?_) (fun _ _ hfin => hfin)
        rw [← Array.forIn_toList] at hst2 ⊢
        refine forIn_list_except_mono _ _ [ref.block, address] s1 st2 (fun sel _ s2 r2 hr2 => ?_) hst2
        by_cases hc : s2.1.contains sel = true
        · simp only [hc, ↓reduceIte] at hr2 ⊢; exact hr2
        · have hcF : s2.1.contains sel = false := Bool.eq_false_iff.mpr hc
          simp only [hcF, Bool.false_eq_true, ↓reduceIte] at hr2 ⊢
          cases hsel : s₁ sel with
          | none =>
            simp [hsel, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr2
          | some val =>
            rw [hsel] at hr2
            rw [hMono sel val hsel]
            exact hr2

private def runPreludeChecks (table : Ix.Kernel.RoleTable)
    (preRecords : Array (Address × Ixon.Constant)) (blobs : Ix.Kernel.Ingress.Blobs) :
    Except Artifact.Error (Prelude .anon) :=
  match readPrelude table preRecords #[] blobs with
  | .error e => .error (.prelude e)
  | .ok pre =>
    match checkPreludeShape pre with
    | .error e => .error (.prelude e)
    | .ok () =>
      match checkFallbackRecursors pre with
      | .error e => .error (.prelude e)
      | .ok () =>
        match Artifact.checkPreludePinned table preRecords with
        | .error e => .error e
        | .ok () => .ok pre

private theorem runPreludeChecks_ok {table : Ix.Kernel.RoleTable}
    {preRecords : Array (Address × Ixon.Constant)} {blobs : Ix.Kernel.Ingress.Blobs}
    {pre : Prelude .anon} (h : runPreludeChecks table preRecords blobs = .ok pre) :
    readPrelude table preRecords #[] blobs = .ok pre ∧
    checkPreludeShape pre = .ok () ∧
    checkFallbackRecursors pre = .ok () ∧
    Artifact.checkPreludePinned table preRecords = .ok () := by
  have aux : ∀ (r1 : Except String (Prelude .anon))
      (r2 : Prelude .anon → Except String Unit)
      (r3 : Prelude .anon → Except String Unit)
      (r4 : Except Artifact.Error Unit),
      (match r1 with
       | .error e => Except.error (Artifact.Error.prelude e)
       | .ok p =>
         match r2 p with
         | .error e => .error (.prelude e)
         | .ok () =>
           match r3 p with
           | .error e => .error (.prelude e)
           | .ok () =>
             match r4 with
             | .error e => .error e
             | .ok () => .ok p) = .ok pre →
      r1 = .ok pre ∧ r2 pre = .ok () ∧ r3 pre = .ok () ∧ r4 = .ok () := by
    intro r1 r2 r3 r4 hm
    cases r1 with
    | error _ => cases hm
    | ok p =>
      dsimp only at hm
      cases h2 : r2 p with
      | error _ => rw [h2] at hm; cases hm
      | ok u2 =>
        cases u2; rw [h2] at hm; dsimp only at hm
        cases h3 : r3 p with
        | error _ => rw [h3] at hm; cases hm
        | ok u3 =>
          cases u3; rw [h3] at hm; dsimp only at hm
          cases r4 with
          | error _ => cases hm
          | ok u4 =>
            cases u4; dsimp only at hm
            injection hm with hpEq; subst hpEq
            exact ⟨rfl, h2, h3, rfl⟩
  exact aux _ _ _ _ h

private theorem except_bind_ok_step {ε α β : Type} {x : Except ε α} {f : α → Except ε β}
    {a : α} {b : β} (hx : x = .ok a) (hf : f a = .ok b) : (x >>= f) = .ok b := by
  rw [hx]; exact hf

private theorem except_mapError_ok {ε₁ ε₂ α : Type} {x : Except ε₁ α} {g : ε₁ → ε₂} {a : α}
    (hx : x = .ok a) : x.mapError g = .ok a := by
  rw [hx]; rfl

private theorem prepareRecords_ok_of_steps (artifact : Ixon.Env) (limits : Limits)
    (raw : Ixon.RoleBinding)
    (rawRecords : Array (Address × ByteArray)) (blobs : List (Address × ByteArray))
    (constants : List (Address × Ixon.Constant)) (table : Ix.Kernel.RoleTable)
    (preRecords : Array (Address × Ixon.Constant)) (pre : Prelude .anon)
    (order : Array Address) (ordered : Records) (decoded : List (Address × Ixon.Constant))
    (hints : Hints)
    (hrb : artifact.roleBinding = some raw)
    (hRawEq : rawRecords = (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
      fun x y => x.1.cmpBytes y.1 == .lt)
    (hBlobsEq : blobs = (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList)
    (hpre : preflight limits rawRecords.toList blobs = .ok ())
    (huniq : uniqueKeys rawRecords.toList blobs = .ok ())
    (hAuth : authenticate Address.admissionHash rawRecords.toList blobs = .ok ())
    (hadm : admitBinding Address.admissionHash ⟨raw.address, raw.bytes⟩ = .ok table)
    (hDecW : decodeWithin limits rawRecords.toList = .ok constants)
    (hlvl : admitLevels constants = .ok ())
    (hcb : Artifact.checkBindings table (constants.foldl (fun (m : RecordStore) (a, c) => m.insert a c) {}) = .ok ())
    (hpr : Ix.RoleBinding.preludeRecords table
      (fun x => (constants.foldl (fun (m : RecordStore) (a, c) => m.insert a c) {})[x]?)
      Ix.Kernel.preludeShape = .ok preRecords)
    (hrp : readPrelude table preRecords #[] blobs = .ok pre)
    (hcps : checkPreludeShape pre = .ok ())
    (hcfr : checkFallbackRecursors pre = .ok ())
    (hcpp : Artifact.checkPreludePinned table preRecords = .ok ())
    (hOrderEq : order = Ixon.CheckOrder.wholeEnv table pre constants.toArray)
    (hsz : (order.size == rawRecords.size) = true)
    (hmat : Artifact.materializeOrder artifact
      (constants.foldl (fun (m : RecordStore) (a, c) => m.insert a c) {}) order = .ok (ordered, decoded))
    (hHintsEq : hints = Hints.ofRecords constants.toArray artifact.anonHints) :
    Artifact.prepareRecords artifact limits = .ok {
      prepared := { binding := ⟨raw.address, raw.bytes⟩, table, pre, records := ordered, blobs, hints }
      constants := decoded
    } := by
  unfold Artifact.prepareRecords Artifact.prepareRecordsFor
  rw [hrb]; dsimp only
  rw [← hRawEq, ← hBlobsEq, hHintsEq]
  refine except_bind_ok_step (except_mapError_ok hpre) ?_
  refine except_bind_ok_step (except_mapError_ok huniq) ?_
  refine except_bind_ok_step (except_mapError_ok hAuth) ?_
  refine except_bind_ok_step (except_mapError_ok hadm) ?_
  refine except_bind_ok_step (except_mapError_ok hDecW) ?_
  refine except_bind_ok_step (except_mapError_ok hlvl) ?_
  refine except_bind_ok_step hcb ?_
  refine except_bind_ok_step (except_mapError_ok hpr) ?_
  refine except_bind_ok_step (except_mapError_ok hrp) ?_
  refine except_bind_ok_step (except_mapError_ok hcps) ?_
  refine except_bind_ok_step (except_mapError_ok hcfr) ?_
  refine except_bind_ok_step hcpp ?_
  rw [← hOrderEq, hsz]; simp only [↓reduceIte]
  refine except_bind_ok_step hmat ?_
  rfl

private structure SpecPreludeResult {limits : Limits}
    (binding : Ix.Kernel.Admission.Binding)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (blobs : Ix.Kernel.Ingress.Blobs) where
  table : Ix.Kernel.RoleTable
  hAdm : admitBinding Address.admissionHash binding = .ok table
  preRecs : Array (Address × Ixon.Constant)
  hPreRecs : Ix.RoleBinding.preludeRecords table (fun a => vcMap[a]?.map (·.const)) Ix.Kernel.preludeShape = .ok preRecs
  task : Task (Except Artifact.Error (Prelude .anon))
  hTask : task.get = runPreludeChecks table preRecs blobs

private def spawnSpecPrelude {limits : Limits} (workers : Nat)
    (binding : Ix.Kernel.Admission.Binding)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (blobs : Ix.Kernel.Ingress.Blobs) :
    (adm : Except Ix.Kernel.Admission.BindingError Ix.Kernel.RoleTable) ×
    PLift (adm = admitBinding Address.admissionHash binding) ×
    Option (SpecPreludeResult binding vcMap blobs) :=
  let adm := admitBinding Address.admissionHash binding
  if workers > 1 then
    match hA : adm with
    | .ok table0 =>
      match hP0 : Ix.RoleBinding.preludeRecords table0 (fun a => vcMap[a]?.map (·.const)) Ix.Kernel.preludeShape with
      | .ok preRecs0 =>
        ⟨.ok table0, ⟨hA.symm⟩, some {
          table := table0
          hAdm := hA
          preRecs := preRecs0
          hPreRecs := hP0
          task := runPar workers fun _ => runPreludeChecks table0 preRecs0 blobs
          hTask := runPar_get workers _
        }⟩
      | .error _ => ⟨.ok table0, ⟨hA.symm⟩, none⟩
    | .error e => ⟨.error e, ⟨hA.symm⟩, none⟩
  else ⟨adm, ⟨rfl⟩, none⟩

private def prepareRecordsFastCore (artifact : Ixon.Env) (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (vbMap : Std.HashMap Address VerifiedBlob)
    (workers : Nat) (persist : Bool)
    (phaseLog : Bool := false)
    (preSorted? : Option (PreSortedEnv artifact) := none)
    (litMasks? : Option (PreLitMasks limits vcMap) := none) :
    IO (Except Artifact.Error (Option (FastPrepared artifact limits))) := do
  let t0 ← IO.monoMsNow
  match hrb : artifact.roleBinding with
  | none => return .error .missingBinding
  | some raw =>
    let binding : Ix.Kernel.Admission.Binding := ⟨raw.address, raw.bytes⟩
    -- Obtain `blobs` first (tiny ~2k array) and speculatively overlap
    -- `readPrelude` + `checkPreludeShape` + `checkFallbackRecursors` + `checkPreludePinned`
    -- (using `vcMap`) across `rawRecords` sort, `matchVerifiedPar`, and `store` build!
    let ⟨blobs, hBlobsEq⟩ :
        { bl : List (Address × ByteArray) //
          bl = (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList } :=
      match preSorted? with
      | some ps => ⟨ps.blobsTask.get, ps.hBlobs⟩
      | none =>
        ⟨(sortPairsByAddr workers artifact.blobs.toArray).toList,
          congrArg Array.toList
            (sortPairsByAddr_eq_qsort workers _ (hashMap_toArray_keys_nodup artifact.blobs))⟩
    let ⟨admRes, ⟨hAdmResEq⟩, specPrelude?⟩ := spawnSpecPrelude workers binding vcMap blobs
    let ⟨rawRecords, hRawEq⟩ :
        { rawR : Array (Address × ByteArray) //
          rawR = (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
            fun x y => x.1.cmpBytes y.1 == .lt } :=
      match preSorted? with
      | some ps => ⟨ps.rawTask.get, ps.hRaw⟩
      | none =>
        ⟨sortPairsByAddr workers (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)),
          sortPairsByAddr_eq_qsort workers _ (hashMap_consts_raw_nodup artifact)⟩
    have hRawEq' : rawRecords = (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
        fun x y => x.1.cmpBytes y.1 == .lt := hRawEq
    have hBlobsEq' : blobs = (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList :=
      hBlobsEq
    -- Overlap `preflight` + `uniqueKeys` + `matchBlobs` (~55ms) with `matchVerified`
    -- + `store+prelude` + `wholeEnvParIO`, preserving exact error precedence!
    let preTask := runPar workers fun _ =>
      (preflight limits rawRecords.toList blobs,
       uniqueKeys rawRecords.toList blobs,
       matchBlobs vbMap blobs)
    have hPreTask : preTask.get =
        (preflight limits rawRecords.toList blobs,
         uniqueKeys rawRecords.toList blobs,
         matchBlobs vbMap blobs) := runPar_get workers _
    let t1 ← IO.monoMsNow
    match matchVerifiedPar workers limits vcMap rawRecords with
    | none =>
      match hpreT : preTask.get.1 with
      | .error e => return .error (.bytes e)
      | .ok () =>
        match huniqT : preTask.get.2.1 with
        | .error e => return .error (.bytes e)
        | .ok () => return .ok none
    | some ⟨constants, hRawVer, hRawIn⟩ =>
      have hDecW : decodeWithin limits rawRecords.toList = .ok constants :=
        hRawVer.decodeWithin_ok
      match hadm0 : admRes with
      | .error e =>
        match preTask.get.1 with
        | .error e' => return .error (.bytes e')
        | .ok () =>
          match preTask.get.2.1 with
          | .error e' => return .error (.bytes e')
          | .ok () => return .error (.binding e)
      | .ok table =>
        have hadm : admitBinding Address.admissionHash binding = .ok table := hAdmResEq.symm.trans hadm0
        let lvlTask := runPar workers fun _ => admitLevels constants
        let t2 ← IO.monoMsNow
        let store : RecordStore := constants.foldl (fun m (a, c) => m.insert a c) {}
        match hlvlT : lvlTask.get with
        | .error e =>
          match preTask.get.1 with
          | .error e' => return .error (.bytes e')
          | .ok () =>
            match preTask.get.2.1 with
            | .error e' => return .error (.bytes e')
            | .ok () => return .error (.admission e)
        | .ok () =>
          have hlvl : admitLevels constants = .ok () := (runPar_get workers _).symm.trans hlvlT
          match hcb : Artifact.checkBindings table store with
          | .error e =>
            match preTask.get.1 with
            | .error e' => return .error (.bytes e')
            | .ok () =>
              match preTask.get.2.1 with
              | .error e' => return .error (.bytes e')
              | .ok () => return .error e
          | .ok () =>
            match hpr : Ix.RoleBinding.preludeRecords table (store[·]?) Ix.Kernel.preludeShape with
            | .error e =>
              match preTask.get.1 with
              | .error e' => return .error (.bytes e')
              | .ok () =>
                match preTask.get.2.1 with
                | .error e' => return .error (.bytes e')
                | .ok () => return .error (.prelude e)
            | .ok preRecords =>
              -- Reuse already-completed speculative `readPrelude` + checks directly
              -- by `preludeRecords_mono` (`store[a]? = some c → vcMap[a]?.map (·.const) = some c`)!
              have hStoreVc : ∀ a c, store[a]? = some c → vcMap[a]?.map (VerifiedConst.const) = some c :=
                foldl_insert_mem_prop constants {} (fun _ _ h => by simp at h)
                  (fun e he => by
                    rcases hRawIn e he with ⟨v, hv, _, hConst, _⟩
                    rw [hv, Option.map_some, hConst])
              let preludeRes : Except Artifact.Error
                  { pre : Prelude .anon //
                    readPrelude table preRecords #[] blobs = .ok pre ∧
                    checkPreludeShape pre = .ok () ∧
                    checkFallbackRecursors pre = .ok () ∧
                    Artifact.checkPreludePinned table preRecords = .ok () } :=
                match specPrelude? with
                | some sp =>
                  have hEqT : sp.table = table := Except.ok.inj (sp.hAdm.symm.trans hadm)
                  have hPrVc : Ix.RoleBinding.preludeRecords table (fun a => vcMap[a]?.map (·.const))
                      Ix.Kernel.preludeShape = .ok preRecords :=
                    preludeRecords_mono table hStoreVc Ix.Kernel.preludeShape hpr
                  have hEqR : sp.preRecs = preRecords := by
                    have h0 : Ix.RoleBinding.preludeRecords table (fun a => vcMap[a]?.map (·.const))
                        Ix.Kernel.preludeShape = .ok sp.preRecs := hEqT ▸ sp.hPreRecs
                    exact Except.ok.inj (h0.symm.trans hPrVc)
                  match hSpec : sp.task.get with
                  | .error e => .error e
                  | .ok pre =>
                    have hRunOk : runPreludeChecks table preRecords blobs = .ok pre := by
                      have h0 : sp.task.get = runPreludeChecks table preRecords blobs := by
                        rw [sp.hTask, hEqT, hEqR]
                      exact h0.symm.trans hSpec
                    .ok ⟨pre, runPreludeChecks_ok hRunOk⟩
                | none =>
                  match hSeq : runPreludeChecks table preRecords blobs with
                  | .error e => .error e
                  | .ok pre => .ok ⟨pre, runPreludeChecks_ok hSeq⟩
              match preludeRes with
              | .error e =>
                match preTask.get.1 with
                | .error e' => return .error (.bytes e')
                | .ok () =>
                  match preTask.get.2.1 with
                  | .error e' => return .error (.bytes e')
                  | .ok () => return .error e
              | .ok ⟨pre, hrp, hcps, hcfr, hcpp⟩ =>
                let t3 ← IO.monoMsNow
                have hStoreInput : store = constants.toArray.foldl (fun m (a, c) => m.insert a c) {} := by
                  rw [← Array.foldl_toList]
                let rawKeys : Array Address := rawRecords.map Prod.fst
                have hRawQSpec : rawRecords.toList.Perm (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).toList ∧
                    rawRecords.toList.Pairwise (fun x y => addrLt y.1 x.1 = false) := by
                  have hLtEq : (fun a b : Address × ByteArray => a.1.cmpBytes b.1 == .lt) =
                      (fun a b => addrLt a.1 b.1) :=
                    funext fun a => funext fun b => (addrLt_eq_cmpBytes a.1 b.1).symm
                  rw [hRawEq', hLtEq]
                  exact qsort_perm_and_pairwise (fun a b : Address × ByteArray => addrLt a.1 b.1)
                    (fun x => addrLt_irrefl x.1)
                    (fun _ _ _ h1 h2 => addrLtFrom_trans 0 h1 h2)
                    (fun _ _ _ h1 h2 => addrLtFrom_neg_trans 0 h1 h2) _
                have hRawKeysPerm : rawKeys.toList.Perm (constants.map Prod.fst) := by
                  dsimp only [rawKeys]
                  rw [Array.toList_map, hRawVer.keys_eq]
                have hRawKeysNd : rawKeys.toList.Nodup := by
                  dsimp only [rawKeys]
                  rw [Array.toList_map]
                  exact (hRawQSpec.1.map Prod.fst).nodup_iff.mpr (hashMap_consts_raw_nodup artifact)
                have hRawKeysSort : rawKeys.toList.Pairwise (fun x y => addrLt y x = false) := by
                  dsimp only [rawKeys]
                  rw [Array.toList_map, List.pairwise_map]
                  exact hRawQSpec.2
                let (⟨order, hOrderEq⟩, orderedRaw, ordWaveEnds, wholeKeep) ← wholeEnvParIO table pre constants store hStoreInput
                  vcMap hStoreVc workers persist phaseLog litMasks? (some ⟨rawKeys, hRawKeysPerm, hRawKeysNd, hRawKeysSort⟩)
                let t4 ← IO.monoMsNow
                -- Join `preTask` now (already finished while `wholeEnvParIO` ran!).
                match hpreT : preTask.get.1 with
                | .error e => return .error (.bytes e)
                | .ok () =>
                  have hpre : preflight limits rawRecords.toList blobs = .ok () := by
                    rw [hPreTask] at hpreT; exact hpreT
                  match huniqT : preTask.get.2.1 with
                  | .error e => return .error (.bytes e)
                  | .ok () =>
                    have huniq : uniqueKeys rawRecords.toList blobs = .ok () := by
                      rw [hPreTask] at huniqT; exact huniqT
                    match hmbT : preTask.get.2.2 with
                    | none => return .ok none
                    | some ⟨hBlobs⟩ =>
                      have hAuth : authenticate Address.admissionHash rawRecords.toList blobs = .ok () :=
                        authenticate_ok_of_none (hRawVer.firstMismatch_none 0) hBlobs
                      if hsz : (order.size == rawRecords.size) = true then
                        let constArr := constants.toArray
                        if persist && workers > 1 then
                          markPersistentAny store
                          markPersistentAny order
                          markPersistentAny constArr
                        -- Overlap parallel `Hints.ofRecordsPar` with `Artifact.materializeOrderParNodup`
                        -- (skipping `partitionBuckets16Loop` + 16 HashSet `Nodup` checks via `wholeEnv_nodup`)!
                        -- Zero runtime `checkOrderVcPar`/`checkOrderedRawGo`: `AllVerified`
                        -- is proved directly from `hRawIn` + `qsort_perm` + `materializeOrder_sound`!
                        have hOrdNodup : order.toList.Nodup := by
                          rw [hOrderEq]
                          exact wholeEnv_nodup table pre constants.toArray
                        let hintsTask := runPar workers fun _ => Hints.ofRecordsPar workers constArr artifact.anonHints
                        match hmatPar : Artifact.materializeOrderParNodup workers artifact store order hOrdNodup with
                        | .error e =>
                          let _ := hintsTask.get
                          return .error e
                        | .ok (ordered, decoded) =>
                          have hmat : Artifact.materializeOrder artifact store order = .ok (ordered, decoded) :=
                            (Artifact.materializeOrderParNodup_eq workers artifact store order hOrdNodup).symm.trans hmatPar
                          let hints := hintsTask.get
                          have hHintsEq : hints = Hints.ofRecords constants.toArray artifact.anonHints :=
                            (runPar_get workers _).trans (Hints.ofRecordsPar_eq workers constArr artifact.anonHints)
                          let t5 ← IO.monoMsNow
                          if phaseLog then
                            IO.eprintln s!"[whole-fast] prep: sort+pre={t1 - t0}ms \
match={t2 - t1}ms store+prelude={t3 - t2}ms wholeEnv={t4 - t3}ms mat+hints={t5 - t4}ms"
                          let input : Artifact.PreparedRecords := {
                            prepared := { binding, table, pre, records := ordered, blobs, hints }
                            constants := decoded
                          }
                          have hPrep : Artifact.prepareRecords artifact limits = .ok input :=
                            prepareRecords_ok_of_steps artifact limits raw rawRecords blobs constants
                              table preRecords pre order ordered decoded hints
                              hrb hRawEq' hBlobsEq' hpre huniq hAuth hadm hDecW hlvl hcb hpr
                              hrp hcps hcfr hcpp hOrderEq hsz hmat hHintsEq
                          have hRawPerm : rawRecords.toList.Perm
                              (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).toList := by
                            rw [hRawEq']
                            have hLtEq : (fun (x y : Address × ByteArray) => x.1.cmpBytes y.1 == .lt) =
                                (fun x y => addrLt x.1 y.1) :=
                              funext fun x => funext fun y => (addrLt_eq_cmpBytes x.1 y.1).symm
                            rw [hLtEq]
                            exact (qsort_perm_and_pairwise (fun (x y : Address × ByteArray) => addrLt x.1 y.1)
                              (fun x => addrLt_irrefl x.1)
                              (fun _ _ _ h1 h2 => addrLtFrom_trans 0 h1 h2)
                              (fun _ _ _ h1 h2 => addrLtFrom_neg_trans 0 h1 h2) _).1
                          have hRawInArt : ∀ e ∈ constants,
                              ∃ (v : VerifiedConst limits), vcMap[e.1]? = some v ∧ e.1 = v.addr ∧ v.const = e.2 ∧
                                artifact.consts[e.1]?.map (Ixon.LazyConstant.rawBytes) = some v.raw := by
                            intro e he
                            rcases hRawIn e he with ⟨v, hv, hAddr, hConst, hMemRaw⟩
                            have hMemMap := hRawPerm.mem_iff.mp hMemRaw
                            rw [Array.toList_map, List.mem_map] at hMemMap
                            rcases hMemMap with ⟨⟨a', lc⟩, hMemArr, hPairEq⟩
                            injection hPairEq with haEq hRawEqP
                            subst haEq
                            have hGetArt : artifact.consts[e.1]? = some lc :=
                              (Std.HashMap.mem_toArray_iff_getElem?_eq_some (m := artifact.consts)).mp
                                (Array.mem_toList_iff.mp hMemArr)
                            exact ⟨v, hv, hAddr, hConst, by rw [hGetArt, Option.map_some, hRawEqP]⟩
                          have hStoreP : ∀ a c, store[a]? = some c →
                              (∃ (v : VerifiedConst limits), vcMap[a]? = some v ∧ a = v.addr ∧ v.const = c ∧
                                artifact.consts[a]?.map (Ixon.LazyConstant.rawBytes) = some v.raw) ∧
                              (a, c) ∈ constants :=
                            foldl_insert_mem_prop constants {}
                              (fun _ _ h => by simp at h)
                              (fun e he => ⟨hRawInArt e he, he⟩)
                          have hMatSound := materializeOrder_sound artifact store order hmat hStoreP
                          have hOrd : AllVerified limits ordered decoded :=
                            allVerified_of_storeMatch hMatSound.1 (fun i hi hi' =>
                              let h := hMatSound.2.1 i hi hi'
                              ⟨h.1, h.2.1.1, h.2.2⟩)
                          have hOrdKeys : order.toList = input.prepared.records.map Prod.fst :=
                            (materializeOrder_keys_eq artifact store order hmat).symm
                          have hOrdKeysNodup : (ordered.map Prod.fst).Nodup := by
                            rw [← hOrd.keys_eq]; exact hMatSound.2.2.1
                          have hUniqOrd : uniqueKeys ordered blobs = .ok () :=
                            uniqueKeys_of_nodup_and_ok hOrdKeysNodup huniq
                          have hOrdLen : ordered.length = rawRecords.toList.length := by
                            have h1 : order.size = rawRecords.size := eq_of_beq hsz
                            have h2 : ordered.length = order.toList.length := by
                              have hk := congrArg List.length hOrdKeys
                              simpa [input] using hk.symm
                            simpa [h1] using h2
                          have hOrdPermRaw : ordered.Perm rawRecords.toList := by
                            refine perm_of_nodup_subset_eq_length (nodup_of_map_local Prod.fst hOrdKeysNodup) ?_ hOrdLen
                            intro p hp
                            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
                            have hi' : i < decoded.length := hMatSound.1 ▸ hi
                            have hArt := (hMatSound.2.1 i hi hi').2.2
                            cases hlc : artifact.consts[ordered[i].1]? with
                            | none => rw [hlc] at hArt; cases hArt
                            | some lc =>
                              rw [hlc] at hArt
                              have hRawEq' : lc.rawBytes = ordered[i].2 := Option.some.inj hArt
                              have hMemA : (ordered[i].1, lc) ∈ artifact.consts.toArray.toList :=
                                Array.mem_toList_iff.mpr
                                  ((Std.HashMap.mem_toArray_iff_getElem?_eq_some (m := artifact.consts)).mpr hlc)
                              have hMemMap : ordered[i] ∈ (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).toList := by
                                rw [Array.toList_map]
                                exact List.mem_map.mpr ⟨(ordered[i].1, lc), hMemA, by
                                  rcases hEqP : ordered[i] with ⟨a', b'⟩
                                  simp [hEqP] at hRawEq' ⊢
                                  exact hRawEq'⟩
                              exact hRawPerm.mem_iff.mpr hMemMap
                          have hPreOrd : preflight limits ordered blobs = .ok () :=
                            preflight_perm limits hOrdPermRaw hpre
                          have hConstNodup : (constants.map Prod.fst).Nodup := by
                            rw [hRawVer.keys_eq]
                            exact uniqueKeys_records_nodup huniq
                          have hDecPermConst : decoded.Perm constants := by
                            have hDecLen : decoded.length = constants.length := by
                              have h1 := congrArg List.length hRawVer.keys_eq
                              simp only [List.length_map] at h1
                              omega
                            refine perm_of_nodup_subset_eq_length (nodup_of_map_local Prod.fst hMatSound.2.2.1) ?_ hDecLen
                            intro e he
                            obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem he
                            have hi : i < ordered.length := hMatSound.1.symm ▸ hi'
                            exact (hMatSound.2.1 i hi hi').2.1.2
                          have hStoreGet : ∀ a, store[a]? = (recordMap decoded.toArray)[a]? := by
                            intro a
                            have hDecNd : (decoded.toArray.toList.map Prod.fst).Nodup := by
                              simpa using hMatSound.2.2.1
                            rw [← recordMapFastNodup_getElem? decoded.toArray hDecNd a]
                            unfold recordMapFastNodup
                            rw [← Array.foldl_toList]
                            have hLHS : ∀ c, store[a]? = some c ↔ (a, c) ∈ constants := by
                              intro c; constructor
                              · intro h; rcases foldl_insert_getElem?_mem constants {} a c h with hm | he
                                · exact hm
                                · simp at he
                              · intro hm; exact foldl_insert_getElem?_of_mem_nodup constants hConstNodup {} hm
                            have hRHS : ∀ c, (decoded.foldl (fun (mp : Std.HashMap Address Ixon.Constant) (k, v) => mp.insert k v)
                                (Std.HashMap.emptyWithCapacity decoded.toArray.size))[a]? = some c ↔ (a, c) ∈ decoded := by
                              intro c; constructor
                              · intro h; rcases foldl_insert_getElem?_mem decoded _ a c h with hm | he
                                · exact hm
                                · simp at he
                              · intro hm; exact foldl_insert_getElem?_of_mem_nodup decoded hMatSound.2.2.1 _ hm
                            cases hL : store[a]? with
                            | some c =>
                              have hInC : (a, c) ∈ constants := (hLHS c).mp hL
                              have hInD : (a, c) ∈ decoded := hDecPermConst.mem_iff.mpr hInC
                              exact ((hRHS c).mpr hInD).symm
                            | none =>
                              cases hR : (decoded.foldl (fun (mp : Std.HashMap Address Ixon.Constant) (k, v) => mp.insert k v)
                                  (Std.HashMap.emptyWithCapacity decoded.toArray.size))[a]? with
                              | none => rfl
                              | some c =>
                                have hInD : (a, c) ∈ decoded := (hRHS c).mp hR
                                have hInC : (a, c) ∈ constants := hDecPermConst.mem_iff.mp hInD
                                rw [(hLHS c).mpr hInC] at hL; cases hL
                          let keepPrep : Array KeepItem :=
                            if rawRecords.size > 4096 then
                              if persist && workers > 1 then
                                wholeKeep ++ #[.rawArr rawRecords]
                              else
                                wholeKeep ++ #[.store store, .rawArr rawRecords, .addrs order]
                            else wholeKeep
                          return .ok (some ⟨input, hPrep, hOrd, hBlobs, hadm, hMatSound.2.2.1,
                            order, hOrdKeys, hPreOrd, hUniqOrd, store, hStoreGet, orderedRaw, ordWaveEnds, keepPrep⟩)
                      else
                        return .error (.coverage "record order does not cover the artifact")

def prepareRecordsFastIO (artifact : Ixon.Env) (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (vbMap : Std.HashMap Address VerifiedBlob)
    (workers : Nat := limits.workers.getD 32)
    (persist : Bool := workers > 1)
    (phaseLog : Bool := false)
    (preSorted? : Option (PreSortedEnv artifact) := none)
    (litMasks? : Option (PreLitMasks limits vcMap) := none) :
    IO (Except Artifact.Error (FastPrepared artifact limits)) := do
  match ← prepareRecordsFastCore artifact limits vcMap vbMap workers persist phaseLog preSorted? litMasks? with
  | .error e => return .error e
  | .ok (some fp) => return .ok fp
  | .ok none =>
    let rawRecords := artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)
    let blobs := artifact.blobs.toArray
    match buildVerifiedCaches limits rawRecords blobs workers with
    | some (vc', vb') =>
      match ← prepareRecordsFastCore artifact limits vc' vb' workers persist phaseLog preSorted? none with
      | .error e => return .error e
      | .ok (some fp) => return .ok fp
      | .ok none =>
        match Artifact.prepareRecordsPar artifact limits with
        | .error e => return .error e
        | .ok _ => return .error (.coverage "verified cache miss after rebuild")
    | none =>
      match Artifact.prepareRecordsPar artifact limits with
      | .error e => return .error e
      | .ok _ => return .error (.coverage "verified cache build failed")

/-! ## O(N) Zero-HashMap `preparePreludeFast` (`hoistNatOpGroundFast` + `frontOfFast`) -/

@[inline] private def roleNatOpBit (r : Ix.Kernel.Role) : UInt32 :=
  let i := r.toIdx
  if 41 ≤ i && i ≤ 55 then (1 : UInt32) <<< (i - 41).toUInt32 else 0

@[inline] private def keyNatOpBit : CName .anon → UInt32
  | .role r => roleNatOpBit r
  | _ => 0

@[inline] private def keyIsRole : CName .anon → Bool
  | .role _ => true
  | _ => false

@[inline] private def declHasRole : CDecl .anon → Bool
  | .axiomDecl cv | .defnDecl cv .. | .thmDecl cv .. | .opaqueDecl cv .. | .quotDecl _ cv =>
    keyIsRole cv.name
  | .indDecl block _ => block.any fun ci => keyIsRole ci.name
  | .basisDecl _ => false

@[inline] private def declNatOpMask : CDecl .anon → UInt32
  | .axiomDecl cv | .defnDecl cv .. | .thmDecl cv .. | .opaqueDecl cv .. | .quotDecl _ cv =>
    keyNatOpBit cv.name
  | .indDecl block _ => block.foldl (fun acc ci => acc ||| keyNatOpBit ci.name) 0
  | .basisDecl _ => 0

@[inline] private def roleNatOpDepsMask : Ix.Kernel.Role → UInt32
  | .natPred => 0x0001
  | .natAdd => 0x0002
  | .natSub => 0x0005
  | .natMul => 0x000a
  | .natPow => 0x001a
  | .natBeq => 0x0020
  | .natBle => 0x0040
  | .natDiv => 0x00c5
  | .natMod => 0x0145
  | .natGcd => 0x0340
  | .natLand => 0x05ca
  | .natLor => 0x09ce
  | .natXor => 0x11ca
  | .natShiftLeft => 0x204c
  | .natShiftRight => 0x40c4
  | _ => 0

private def hoistNeededFastGo (ds : @& Array (CDecl .anon)) (i : Nat) (seen need : UInt32) : Bool :=
  if h : i < ds.size then
    let d := ds[i]
    let bits := declNatOpMask d
    if (bits &&& need) != 0 then true
    else
      let seen' := seen ||| bits
      let need' := match d with
        | .defnDecl cv _ _ =>
          match cv.name with
          | .role r =>
            let dm := roleNatOpDepsMask r
            if dm == 0 then need else need ||| (dm &&& (~~~seen'))
          | _ => need
        | _ => need
      hoistNeededFastGo ds (i + 1) seen' need'
  else false
termination_by ds.size - i

private def hoistNatOpGroundFast (ds : Array (CDecl .anon)) : Array (CDecl .anon) :=
  if hoistNeededFastGo ds 0 0 0 then (Ix.Kernel.Frontend.hoistNatOpGround ds).1 else ds

private theorem u32_or_and_eq_zero {a b c : UInt32} (ha : (a &&& c) = 0) (hb : (b &&& c) = 0) :
    ((a ||| b) &&& c) = 0 := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  have ha' := congrArg (fun x => x.toBitVec[i]) ha
  have hb' := congrArg (fun x => x.toBitVec[i]) hb
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_ofNat,
    BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at ha' hb' ⊢
  cases hc : c.toBitVec[i] <;> simp_all

private theorem u32_or_and_self_left {a b c : UInt32} (ha : (a &&& c) = c) :
    ((a ||| b) &&& c) = c := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  have ha' := congrArg (fun x => x.toBitVec[i]) ha
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or,
    BitVec.getElem_and, BitVec.getElem_or] at ha' ⊢
  cases hc : c.toBitVec[i] <;> simp_all

private theorem u32_or_and_self_right {a b c : UInt32} (hb : (b &&& c) = c) :
    ((a ||| b) &&& c) = c := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  have hb' := congrArg (fun x => x.toBitVec[i]) hb
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or,
    BitVec.getElem_and, BitVec.getElem_or] at hb' ⊢
  cases hc : c.toBitVec[i] <;> simp_all

private theorem u32_and_not_self {a s c : UInt32} (ha : (a &&& c) = c) (hs : (s &&& c) = 0) :
    ((a &&& ~~~s) &&& c) = c := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  have ha' := congrArg (fun x => x.toBitVec[i]) ha
  have hs' := congrArg (fun x => x.toBitVec[i]) hs
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, UInt32.toBitVec_ofNat,
    BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at ha' hs' ⊢
  cases hc : c.toBitVec[i] <;> simp_all

private theorem u32_and_eq_zero_of_both {x y c : UInt32} (hxy : (x &&& y) = 0) (hy : (y &&& c) = c) :
    (x &&& c) = 0 := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  have h1 := congrArg (fun v => v.toBitVec[i]) hxy
  have h2 := congrArg (fun v => v.toBitVec[i]) hy
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_ofNat, BitVec.getElem_and, BitVec.getElem_zero] at h1 h2 ⊢
  cases hc : c.toBitVec[i] <;> simp_all

private theorem u32_and_self_eq_self (c : UInt32) : (c &&& c) = c := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp

private theorem role_of_roleNatOpBit_ne_zero (r : Ix.Kernel.Role) (h : roleNatOpBit r ≠ 0) :
    r = .natPred ∨ r = .natAdd ∨ r = .natSub ∨ r = .natMul ∨ r = .natPow ∨
    r = .natBeq ∨ r = .natBle ∨ r = .natDiv ∨ r = .natMod ∨ r = .natGcd ∨
    r = .natLand ∨ r = .natLor ∨ r = .natXor ∨ r = .natShiftLeft ∨ r = .natShiftRight := by
  cases r <;> simp [roleNatOpBit, Ix.Kernel.Role.toIdx] at h ⊢

private theorem keyNatOpBit_and_eq_zero_of_ne {k : CName .anon} {r : Ix.Kernel.Role}
    (hne : k ≠ .role r) : (keyNatOpBit k &&& roleNatOpBit r) = 0 := by
  cases k with
  | id _ | aux _ _ => simp [keyNatOpBit]
  | role r1 =>
    simp only [keyNatOpBit]
    by_cases h1 : roleNatOpBit r1 = 0
    · simp [h1]
    · by_cases h2 : roleNatOpBit r = 0
      · simp [h2]
      · have hr1 := role_of_roleNatOpBit_ne_zero r1 h1
        have hr2 := role_of_roleNatOpBit_ne_zero r h2
        have hneR : r1 ≠ r := fun e => hne (by subst e; rfl)
        rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hr2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hneR | decide

private theorem declNatOpMask_eq_zero_of_not_mem {d : CDecl .anon} {r : Ix.Kernel.Role}
    (hnm : (Key.role r : CName .anon) ∉ d.names) :
    (declNatOpMask d &&& roleNatOpBit r) = 0 := by
  cases d with
  | axiomDecl cv | defnDecl cv _ _ | thmDecl cv _ | opaqueDecl cv _ | quotDecl _ cv =>
    simp only [Declaration.names, List.mem_singleton] at hnm
    exact keyNatOpBit_and_eq_zero_of_ne (Ne.symm hnm)
  | basisDecl _ => simp [declNatOpMask]
  | indDecl block _ =>
    simp only [Declaration.names, List.mem_map, not_exists, not_and] at hnm
    simp only [declNatOpMask]
    have hfold : ∀ (xs : List (Ix.Kernel.ConstantInfo .anon)) (acc : UInt32),
        (acc &&& roleNatOpBit r) = 0 →
        (∀ ci ∈ xs, ci.name ≠ Key.role r) →
        ((xs.foldl (fun a x => a ||| keyNatOpBit x.name) acc) &&& roleNatOpBit r) = 0 := by
      intro xs
      induction xs with
      | nil => intro acc hacc _; exact hacc
      | cons x rest ih =>
        intro acc hacc hxs
        simp only [List.foldl_cons]
        apply ih
        · exact u32_or_and_eq_zero hacc (keyNatOpBit_and_eq_zero_of_ne (hxs x (List.mem_cons_self ..)))
        · exact fun ci hci => hxs ci (List.mem_cons_of_mem x hci)
    exact hfold block 0 UInt32.zero_and hnm

private theorem declNatOpMask_has_bit {d : CDecl .anon} {r : Ix.Kernel.Role}
    (hmem : (Key.role r : CName .anon) ∈ d.names) :
    (declNatOpMask d &&& roleNatOpBit r) = roleNatOpBit r := by
  cases d with
  | axiomDecl cv | defnDecl cv _ _ | thmDecl cv _ | opaqueDecl cv _ | quotDecl _ cv =>
    simp only [Declaration.names, List.mem_singleton] at hmem
    simp only [declNatOpMask, ← hmem, keyNatOpBit, u32_and_self_eq_self]
  | basisDecl _ => simp [Declaration.names] at hmem
  | indDecl block _ =>
    simp only [Declaration.names, List.mem_map] at hmem
    rcases hmem with ⟨ci, hci, hnm⟩
    simp only [declNatOpMask]
    have hfold : ∀ (xs : List (Ix.Kernel.ConstantInfo .anon)) (acc : UInt32),
        ((acc &&& roleNatOpBit r) = roleNatOpBit r ∨
          ∃ x ∈ xs, x.name = Key.role r) →
        ((xs.foldl (fun a x => a ||| keyNatOpBit x.name) acc) &&& roleNatOpBit r) = roleNatOpBit r := by
      intro xs
      induction xs with
      | nil =>
        intro acc h
        rcases h with ha | ⟨_, hm, _⟩
        · exact ha
        · cases hm
      | cons x rest ih =>
        intro acc h
        simp only [List.foldl_cons]
        apply ih
        rcases h with ha | ⟨y, hy, hyn⟩
        · exact Or.inl (u32_or_and_self_left ha)
        · rcases List.mem_cons.mp hy with rfl | hyr
          · exact Or.inl (u32_or_and_self_right (by rw [hyn]; exact u32_and_self_eq_self _))
          · exact Or.inr ⟨y, hyr, hyn⟩
    exact hfold block 0 (Or.inr ⟨ci, hci, hnm⟩)

private theorem isNatOpRecord_role {d : CDecl .anon} {c : CName .anon}
    (h : Ix.Kernel.Frontend.isNatOpRecord d = some c) :
    ∃ (cv : Ix.Kernel.ConstantVal .anon) (v : Ix.Kernel.Expr .anon) (hint : ReducibilityHint) (r : Ix.Kernel.Role),
      d = .defnDecl cv v hint ∧ cv.name = Key.role r ∧ c = Key.role r ∧ roleNatOpDepsMask r ≠ 0 := by
  cases d with
  | defnDecl cv v hint =>
    unfold Ix.Kernel.Frontend.isNatOpRecord at h
    dsimp only at h
    split at h
    · next hc =>
      injection h with hcEq
      subst hcEq
      cases hnm : cv.name with
      | id _ | aux _ _ =>
        rw [hnm] at hc
        simp [natDivModNames, natOpNames, natDivName, natModName, natGcdName,
          natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName,
          natPredName, natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName,
          roleKey] at hc
      | role r =>
        rw [hnm] at hc
        refine ⟨cv, v, hint, r, rfl, hnm, rfl, ?_⟩
        cases r <;> simp [natDivModNames, natOpNames, natDivName, natModName, natGcdName,
          natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName,
          natPredName, natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName,
          roleKey, roleNatOpDepsMask] at hc ⊢
    · cases h
  | _ => cases h

private theorem natOpDeps_role_mask (r : Ix.Kernel.Role) (g : CName .anon)
    (hg : g ∈ natOpDeps (.role r : CName .anon)) :
    ∃ r' : Ix.Kernel.Role, g = .role r' ∧
      roleNatOpBit r' ≠ 0 ∧
      (roleNatOpDepsMask r &&& roleNatOpBit r') = roleNatOpBit r' := by
  cases r <;>
    simp [natOpDeps, natDivName, natModName, natGcdName, natLandName, natLorName, natXorName,
      natShiftLeftName, natShiftRightName, natPredName, natAddName, natSubName, natMulName,
      natPowName, natBeqName, natBleName, roleKey] at hg <;>
    (rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, rfl, by decide, by decide⟩)

private theorem hoistNeededFastGo_no_hit (ds : Array (CDecl .anon)) (i : Nat) (seen need b : UInt32)
    (hfalse : hoistNeededFastGo ds i seen need = false)
    (hneed : (need &&& b) = b) :
    ∀ j (hj : j < ds.size), i ≤ j → (declNatOpMask ds[j] &&& b) = 0 := by
  unfold hoistNeededFastGo at hfalse
  split at hfalse
  · next hi =>
    dsimp only at hfalse
    split at hfalse
    · cases hfalse
    · next hzero =>
      have hzero' : (declNatOpMask ds[i] &&& need) = 0 := by
        simpa [bne_iff_ne] using hzero
      have hbi : (declNatOpMask ds[i] &&& b) = 0 := u32_and_eq_zero_of_both hzero' hneed
      have hneed' : ((match ds[i] with
          | .defnDecl cv _ _ =>
            match cv.name with
            | .role r =>
              let dm := roleNatOpDepsMask r
              if dm == 0 then need else need ||| (dm &&& ~~~(seen ||| declNatOpMask ds[i]))
            | _ => need
          | _ => need) &&& b) = b := by
        cases ds[i] with
        | defnDecl cv _ _ =>
          dsimp only
          cases cv.name with
          | role r =>
            dsimp only
            split
            · exact hneed
            · exact u32_or_and_self_left hneed
          | id _ | aux _ _ => exact hneed
        | axiomDecl _ | thmDecl _ _ | opaqueDecl _ _ | quotDecl _ _ | indDecl _ _ | basisDecl _ => exact hneed
      have ih := hoistNeededFastGo_no_hit ds (i + 1) _ _ b hfalse hneed'
      intro j hj hij
      by_cases hji : j = i
      · subst hji; exact hbi
      · exact ih j hj (by omega)
  · intro j hj hij; omega
termination_by ds.size - i

private theorem hoistNeededFastGo_no_late (ds : Array (CDecl .anon)) (i : Nat) (seen need : UInt32)
    (hfalse : hoistNeededFastGo ds i seen need = false)
    (k j : Nat) (hik : i ≤ k) (hkj : k < j) (hj : j < ds.size)
    (c : CName .anon) (hrec : Ix.Kernel.Frontend.isNatOpRecord ds[k] = some c)
    (r' : Ix.Kernel.Role) (hdep : (Key.role r' : CName .anon) ∈ natOpDeps c)
    (hseen : (seen &&& roleNatOpBit r') = 0)
    (hprev : ∀ m (hm : m < ds.size), i ≤ m → m ≤ k → (declNatOpMask ds[m] &&& roleNatOpBit r') = 0) :
    (declNatOpMask ds[j] &&& roleNatOpBit r') = 0 := by
  unfold hoistNeededFastGo at hfalse
  split at hfalse
  · next hi =>
    dsimp only at hfalse
    split at hfalse
    · cases hfalse
    · next hzero =>
      have hmi : (declNatOpMask ds[i] &&& roleNatOpBit r') = 0 := hprev i hi (Nat.le_refl _) hik
      have hseen' : ((seen ||| declNatOpMask ds[i]) &&& roleNatOpBit r') = 0 :=
        u32_or_and_eq_zero hseen hmi
      by_cases hki : k = i
      · subst hki
        obtain ⟨cv, v, hint, r, hdEq, hcvName, hcEq, hdmNe⟩ := isNatOpRecord_role hrec
        subst hcEq
        obtain ⟨r'', hr''Eq, _, hdmBit⟩ := natOpDeps_role_mask r (.role r') hdep
        injection hr''Eq with hrEq
        subst hrEq
        have hneed' : ((match ds[k] with
            | .defnDecl cv _ _ =>
              match cv.name with
              | .role r =>
                let dm := roleNatOpDepsMask r
                if dm == 0 then need else need ||| (dm &&& ~~~(seen ||| declNatOpMask ds[k]))
              | _ => need
            | _ => need) &&& roleNatOpBit r') = roleNatOpBit r' := by
          rw [hdEq]; dsimp only; rw [hcvName]; dsimp only
          have hdmFalse : (roleNatOpDepsMask r == 0) = false := beq_false_of_ne hdmNe
          rw [hdmFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact u32_or_and_self_right (u32_and_not_self hdmBit (hdEq ▸ hseen'))
        exact hoistNeededFastGo_no_hit ds (k + 1) _ _ (roleNatOpBit r') hfalse hneed' j hj (by omega)
      · exact hoistNeededFastGo_no_late ds (i + 1) _ _ hfalse k j (by omega) hkj hj c hrec r' hdep hseen'
          (fun m hm him hmk => hprev m hm (by omega) hmk)
  · omega
termination_by ds.size - i

private theorem hoistIdx_step_inv (ds : Array (CDecl .anon)) (i : Nat)
    (idx : Std.HashMap (CName .anon) Nat)
    (hP1 : ∀ g j, idx[g]? = some j → j < i ∧ g ∈ ds[j]!.names)
    (hP2 : ∀ g k, k < i → g ∈ ds[k]!.names → ∃ j ≤ k, idx[g]? = some j) :
    let idx' : Std.HashMap (CName .anon) Nat := forIn (m := Id) ds[i]!.names idx fun n m =>
      if (!m.contains n) = true then ForInStep.yield (m.insert n i) else ForInStep.yield m
    (∀ g j, idx'[g]? = some j → j < i + 1 ∧ g ∈ ds[j]!.names) ∧
    (∀ g k, k < i + 1 → g ∈ ds[k]!.names → ∃ j ≤ k, idx'[g]? = some j) := by
  have hL : ∀ (ns : List (CName .anon)) (m : Std.HashMap (CName .anon) Nat),
      (∀ n ∈ ns, n ∈ ds[i]!.names) →
      (∀ g j, m[g]? = some j → j < i + 1 ∧ g ∈ ds[j]!.names) →
      (∀ g k, k < i → g ∈ ds[k]!.names → ∃ j ≤ k, m[g]? = some j) →
      let m' : Std.HashMap (CName .anon) Nat := forIn (m := Id) ns m fun n acc =>
        if (!acc.contains n) = true then ForInStep.yield (acc.insert n i) else ForInStep.yield acc
      (∀ g j, m'[g]? = some j → j < i + 1 ∧ g ∈ ds[j]!.names) ∧
      (∀ g k, k < i → g ∈ ds[k]!.names → ∃ j ≤ k, m'[g]? = some j) ∧
      (∀ n ∈ ns, ∃ j ≤ i, m'[n]? = some j) := by
    intro ns
    induction ns with
    | nil =>
      intro m _ h1 h2
      refine ⟨h1, h2, fun _ h => nomatch h⟩
    | cons n rest ih =>
      intro m hsub h1 h2
      rw [List.forIn_cons]
      have hnMem : n ∈ ds[i]!.names := hsub n (List.mem_cons_self ..)
      have hStepEq : (if (!m.contains n) = true then ForInStep.yield (m.insert n i) else ForInStep.yield m) =
          ForInStep.yield (if !m.contains n then m.insert n i else m) := by
        split <;> rfl
      rw [hStepEq]
      dsimp only [bind, pure]
      let m1 := if !m.contains n then m.insert n i else m
      have hm1Pres : ∀ (g : CName .anon) j, m[g]? = some j → m1[g]? = some j := by
        intro g j hgj
        dsimp only [m1]
        split
        · next hnc =>
          rw [Std.HashMap.getElem?_insert]
          split
          · next hbeq =>
            have hgn : n = g := eq_of_beq hbeq
            subst hgn
            have hc : m.contains n = true := by
              rw [Std.HashMap.contains_eq_isSome_getElem?, hgj]; rfl
            simp [hc] at hnc
          · exact hgj
        · exact hgj
      have hm1P1 : ∀ g j, m1[g]? = some j → j < i + 1 ∧ g ∈ ds[j]!.names := by
        intro g j hgj
        dsimp only [m1] at hgj
        split at hgj
        · rw [Std.HashMap.getElem?_insert] at hgj
          split at hgj
          · next hbeq =>
            injection hgj with hjEq; subst hjEq
            have hng : n = g := eq_of_beq hbeq; subst hng
            exact ⟨Nat.lt_succ_self i, hnMem⟩
          · exact h1 g j hgj
        · exact h1 g j hgj
      have hm1P2 : ∀ g k, k < i → g ∈ ds[k]!.names → ∃ j ≤ k, m1[g]? = some j := by
        intro g k hk hgk
        obtain ⟨j, hjk, hgj⟩ := h2 g k hk hgk
        exact ⟨j, hjk, hm1Pres g j hgj⟩
      have hm1N : ∃ j ≤ i, m1[n]? = some j := by
        dsimp only [m1]
        cases hcn : m.contains n with
        | false =>
          simp only [Bool.not_false, ↓reduceIte, Std.HashMap.getElem?_insert, beq_self_eq_true]
          exact ⟨i, Nat.le_refl i, rfl⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hmn : m[n]? with
          | none => rw [Std.HashMap.contains_eq_isSome_getElem?, hmn] at hcn; cases hcn
          | some j =>
            have hj := (h1 n j hmn).1
            exact ⟨j, by omega, rfl⟩
      have hRest := ih m1 (fun x hx => hsub x (List.mem_cons_of_mem n hx)) hm1P1 hm1P2
      refine ⟨hRest.1, hRest.2.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · obtain ⟨j, hji, hmj⟩ := hm1N
        have hMono : ∀ (ys : List (CName .anon)) (acc : Std.HashMap (CName .anon) Nat),
            acc[x]? = some j →
            let m' : Std.HashMap (CName .anon) Nat := forIn (m := Id) ys acc fun y a =>
              if (!a.contains y) = true then ForInStep.yield (a.insert y i) else ForInStep.yield a
            m'[x]? = some j := by
          intro ys
          induction ys with
          | nil => intro acc hacc; exact hacc
          | cons y yr ihy =>
            intro acc hacc
            rw [List.forIn_cons]
            by_cases hny : (!acc.contains y) = true
            · simp only [hny, ↓reduceIte]
              apply ihy
              rw [Std.HashMap.getElem?_insert]
              split
              · next hbeq =>
                have hyn : y = x := eq_of_beq hbeq; subst hyn
                have hc : acc.contains y = true := by
                  rw [Std.HashMap.contains_eq_isSome_getElem?, hacc]; rfl
                simp [hc] at hny
              · exact hacc
            · simp only [hny]
              exact ihy acc hacc
        exact ⟨j, hji, hMono rest m1 hmj⟩
      · exact hRest.2.2 x hxr
  have hRes := hL ds[i]!.names idx (fun _ h => h)
    (fun g j hgj => ⟨Nat.lt_succ_of_lt (hP1 g j hgj).1, (hP1 g j hgj).2⟩) hP2
  refine ⟨hRes.1, fun g k hk hgk => ?_⟩
  by_cases hki : k = i
  · subst hki; exact hRes.2.2 g hgk
  · exact hRes.2.1 g k (by omega) hgk

private theorem hoistTargets_eq_empty_of_false (ds : Array (CDecl .anon))
    (hfalse : hoistNeededFastGo ds 0 0 0 = false) :
    Ix.Kernel.Frontend.hoistTargets ds = {} := by
  unfold Ix.Kernel.Frontend.hoistTargets
  dsimp only [Id.run, bind, pure]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  have hLoop1 : ∀ (len start : Nat) (idx : Std.HashMap (CName .anon) Nat),
      (∀ g j, idx[g]? = some j → j < start ∧ g ∈ ds[j]!.names) →
      (∀ g k, k < start → g ∈ ds[k]!.names → ∃ j ≤ k, idx[g]? = some j) →
      let idx' : Std.HashMap (CName .anon) Nat := forIn (m := Id) (List.range' start len 1) idx fun i acc =>
        ForInStep.yield (forIn (m := Id) ds[i]!.names acc fun n m =>
          if (!m.contains n) = true then ForInStep.yield (m.insert n i) else ForInStep.yield m)
      (∀ g j, idx'[g]? = some j → j < start + len ∧ g ∈ ds[j]!.names) ∧
      (∀ g k, k < start + len → g ∈ ds[k]!.names → ∃ j ≤ k, idx'[g]? = some j) := by
    intro len
    induction len with
    | zero =>
      intro start idx h1 h2
      simpa using ⟨h1, h2⟩
    | succ len ih =>
      intro start idx h1 h2
      rw [List.range'_succ, List.forIn_cons]
      dsimp only [bind, pure]
      have hStep := hoistIdx_step_inv ds start idx h1 h2
      have hNext := ih (start + 1) _ hStep.1 hStep.2
      simpa [Nat.add_assoc, Nat.add_comm 1] using hNext
  have hIdx := hLoop1 ds.size 0 {} (fun _ _ h => by simp at h) (fun _ _ hk => by omega)
  simp only [Nat.zero_add] at hIdx
  let idx : Std.HashMap (CName .anon) Nat := forIn (m := Id) (List.range' 0 ds.size 1)
    ({} : Std.HashMap (CName .anon) Nat) fun i acc =>
      ForInStep.yield (forIn (m := Id) ds[i]!.names acc fun n m =>
        if (!m.contains n) = true then ForInStep.yield (m.insert n i) else ForInStep.yield m)
  have hIdx1 : ∀ g j, idx[g]? = some j → j < ds.size ∧ g ∈ ds[j]!.names := hIdx.1
  have hIdx2 : ∀ g k, k < ds.size → g ∈ ds[k]!.names → ∃ j ≤ k, idx[g]? = some j := hIdx.2
  have hNoLate : ∀ i, i < ds.size → ∀ c, Ix.Kernel.Frontend.isNatOpRecord ds[i]! = some c →
      ∀ g ∈ natOpDeps c, ∀ j, idx[g]? = some j → ¬ (j > i) := by
    intro i hi c hrec g hg j hj hgt
    have hrec' : Ix.Kernel.Frontend.isNatOpRecord ds[i] = some c := by rwa [getElem!_pos ds i hi] at hrec
    obtain ⟨_, _, _, r, _, _, hcEq, _⟩ := isNatOpRecord_role hrec'
    subst hcEq
    obtain ⟨r', hgEq, hbitNe, _⟩ := natOpDeps_role_mask r g hg
    subst hgEq
    have ⟨hjLt, hjMem⟩ := hIdx1 (.role r') j hj
    have hprev : ∀ m (hm : m < ds.size), 0 ≤ m → m ≤ i → (declNatOpMask ds[m] &&& roleNatOpBit r') = 0 := by
      intro m hm _ hmi
      apply declNatOpMask_eq_zero_of_not_mem
      intro hmem
      have hmem' : (Key.role r' : CName .anon) ∈ ds[m]!.names := by rwa [getElem!_pos ds m hm]
      obtain ⟨j', hj'le, hj'eq⟩ := hIdx2 (.role r') m hm hmem'
      rw [hj] at hj'eq
      injection hj'eq with hjj'
      omega
    have hZero := hoistNeededFastGo_no_late ds 0 0 0 hfalse i j (Nat.zero_le _) hgt hjLt
      (.role r) hrec' r' hg UInt32.zero_and hprev
    have hjMem' : (Key.role r' : CName .anon) ∈ ds[j].names := by rwa [getElem!_pos ds j hjLt] at hjMem
    have hHas := declNatOpMask_has_bit hjMem'
    rw [hZero] at hHas
    exact hbitNe hHas.symm
  have hForInNoop : ∀ {α β : Type} (xs : List α) (init : β) (f : α → β → ForInStep β),
      (∀ x ∈ xs, f x init = ForInStep.yield init) →
      forIn (m := Id) xs init f = init := by
    intro α β xs init f h
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rw [List.forIn_cons, h x (List.mem_cons_self ..)]
      exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))
  apply hForInNoop
  intro i hi
  have hiLt : i < ds.size := by simp only [List.mem_range'] at hi; omega
  cases hrec : Ix.Kernel.Frontend.isNatOpRecord ds[i]! with
  | none => rfl
  | some c =>
    dsimp only
    congr 1
    apply hForInNoop
    intro g hg
    cases hj : idx[g]? with
    | none => rfl
    | some j =>
      have hnot := hNoLate i hiLt c hrec g hg j hj
      simp only [hnot, ↓reduceIte]

private theorem hoistNatOpGroundFast_eq (ds : Array (CDecl .anon)) :
    hoistNatOpGroundFast ds = (Ix.Kernel.Frontend.hoistNatOpGround ds).1 := by
  unfold hoistNatOpGroundFast
  cases h : hoistNeededFastGo ds 0 0 0 with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Ix.Kernel.Frontend.hoistNatOpGround
    rw [hoistTargets_eq_empty_of_false ds h]
    simp

private def collectRoleCands (ds : @& Array (CDecl .anon)) (i : Nat)
    (acc : Array (Nat × CDecl .anon)) : Array (Nat × CDecl .anon) :=
  if h : i < ds.size then
    let d := ds[i]
    let acc' := if declHasRole d then acc.push (i, d) else acc
    collectRoleCands ds (i + 1) acc'
  else acc
termination_by ds.size - i

private def pickCand (n : Option (CName .anon)) :
    List (Nat × CDecl .anon) → Option (Nat × CDecl .anon) × List (Nat × CDecl .anon)
  | [] => (none, [])
  | p :: rest =>
    if Ix.Kernel.Frontend.declares n p.2 then (some p, rest)
    else
      let (m, rest') := pickCand n rest
      (m, p :: rest')

private def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: rest =>
    if x < a then x :: a :: rest
    else if x == a then a :: rest
    else a :: insertSortedNat x rest

private def frontOfCandLoop (front : Array (CDecl .anon)) (drop : List Nat)
    (cand : List (Nat × CDecl .anon)) :
    List (CDecl .anon) → Array (CDecl .anon) × List Nat
  | [] => (front, drop)
  | p :: ps =>
    match pickCand (Ix.Kernel.Frontend.preludeKey p) cand with
    | (some (idx, d), cand') =>
      frontOfCandLoop (front.push d) (insertSortedNat idx drop) cand' ps
    | (none, cand') =>
      frontOfCandLoop (front.push p) drop cand' ps

private def filterDropSortedGo (ds : @& Array (CDecl .anon)) (i : Nat)
    (drop : List Nat) (acc : Array (CDecl .anon)) : Array (CDecl .anon) :=
  if h : i < ds.size then
    match drop with
    | [] => filterDropSortedGo ds (i + 1) [] (acc.push ds[i])
    | hd :: tl =>
      if i == hd then filterDropSortedGo ds (i + 1) tl acc
      else filterDropSortedGo ds (i + 1) (hd :: tl) (acc.push ds[i])
  else acc
termination_by ds.size - i

private def frontOfFast (pre : Array (CDecl .anon)) (ds : Array (CDecl .anon)) :
    Array (CDecl .anon) × Array (CDecl .anon) :=
  if pre.isEmpty then (#[], ds)
  else if pre.all (fun p => match Ix.Kernel.Frontend.preludeKey p with | some (.role _) => true | _ => false) then
    let cand := (collectRoleCands ds 0 (Array.emptyWithCapacity 64)).toList
    let (front, drop) := frontOfCandLoop (Array.emptyWithCapacity pre.size) [] cand pre.toList
    let rest := if drop.isEmpty then ds
      else filterDropSortedGo ds 0 drop (Array.emptyWithCapacity (ds.size - drop.length))
    (front, rest)
  else
    Ix.Kernel.Frontend.frontOf #[] pre.toList ds

/-- O(N) zero-HashMap fast path for `Ix.Kernel.Frontend.preparePrelude`,
proved bit-identical (`preparePreludeFast_eq`). -/
private def preparePreludeFast (pre : Ix.Kernel.Frontend.PreludeIx .anon)
    (ds : Array (CDecl .anon)) : Array (CDecl .anon) :=
  let (front, rest) := frontOfFast pre.decls ds
  let rest' := hoistNatOpGroundFast rest
  if front.isEmpty then rest' else front ++ rest'

private theorem pickSpec_eq_local (n : Option (CName .anon)) : ∀ l : List (CDecl .anon),
    Ix.Kernel.Frontend.pickSpec n l =
      (l[l.findIdx (Ix.Kernel.Frontend.declares n)]?, l.eraseIdx (l.findIdx (Ix.Kernel.Frontend.declares n)))
  | [] => rfl
  | d :: ds => by
    simp only [Ix.Kernel.Frontend.pickSpec, List.findIdx_cons]
    by_cases h : Ix.Kernel.Frontend.declares n d
    · simp [h]
    · simp only [h, ite_false, Bool.false_eq_true]
      rw [pickSpec_eq_local n ds]
      simp

private theorem pick_toList_local (n : Option (CName .anon)) (ds : Array (CDecl .anon)) :
    ((Ix.Kernel.Frontend.pick n ds).1, (Ix.Kernel.Frontend.pick n ds).2.toList) =
      Ix.Kernel.Frontend.pickSpec n ds.toList := by
  rw [pickSpec_eq_local]
  cases ds
  simp [Ix.Kernel.Frontend.pick]

private theorem frontOf_toList_local : ∀ (ps : List (CDecl .anon)) (acc ds : Array (CDecl .anon)),
    (Ix.Kernel.Frontend.frontOf acc ps ds).1.toList =
      acc.toList ++ (Ix.Kernel.Frontend.frontSpec ps ds.toList).1 ∧
    (Ix.Kernel.Frontend.frontOf acc ps ds).2.toList =
      (Ix.Kernel.Frontend.frontSpec ps ds.toList).2
  | [], acc, ds => by simp [Ix.Kernel.Frontend.frontOf, Ix.Kernel.Frontend.frontSpec]
  | p :: ps, acc, ds => by
    have hpick := pick_toList_local (Ix.Kernel.Frontend.preludeKey p) ds
    simp only [Prod.ext_iff] at hpick
    obtain ⟨hfst, hsnd⟩ := hpick
    obtain ⟨h₁, h₂⟩ := frontOf_toList_local ps
      (acc.push ((Ix.Kernel.Frontend.pick (Ix.Kernel.Frontend.preludeKey p) ds).1.getD p))
      (Ix.Kernel.Frontend.pick (Ix.Kernel.Frontend.preludeKey p) ds).2
    simp only [Ix.Kernel.Frontend.frontOf, Ix.Kernel.Frontend.frontSpec, h₁, h₂]
    simp only [hsnd, hfst, Array.toList_push, List.append_assoc, List.cons_append,
      List.nil_append, and_self]

private theorem declHasRole_of_declares_role {r : Ix.Kernel.Role} {d : CDecl .anon}
    (h : Ix.Kernel.Frontend.declares (some (.role r)) d = true) : declHasRole d = true := by
  simp only [Ix.Kernel.Frontend.declares, Option.any_some, List.contains_eq_mem, decide_eq_true_eq] at h
  cases d with
  | axiomDecl cv | defnDecl cv _ _ | thmDecl cv _ | opaqueDecl cv _ | quotDecl _ cv =>
    simp only [Declaration.names, List.mem_singleton] at h
    simp [declHasRole, ← h, keyIsRole]
  | basisDecl _ => simp [Declaration.names] at h
  | indDecl block _ =>
    simp only [Declaration.names, List.mem_map] at h
    rcases h with ⟨ci, hci, hnm⟩
    simp only [declHasRole, List.any_eq_true]
    exact ⟨ci, hci, by rw [hnm]; rfl⟩

private theorem insertSortedNat_contains (x : Nat) (l : List Nat) (y : Nat) :
    (insertSortedNat x l).contains y = (y == x || l.contains y) := by
  induction l with
  | nil =>
    by_cases h : y = x <;> simp [insertSortedNat, h]
  | cons a rest ih =>
    unfold insertSortedNat
    split
    · by_cases h1 : y = x <;> by_cases h2 : y = a <;> simp [h1, h2]
    · split
      · next hxa =>
        have hxEq : x = a := eq_of_beq hxa
        subst hxEq
        by_cases h1 : y = x <;> simp [h1]
      · simp only [List.contains_cons, ih]
        by_cases h1 : y = x <;> by_cases h2 : y = a <;>
          simp [h1, h2, beq_false_of_ne]

private theorem insertSortedNat_pairwise (x : Nat) (l : List Nat) (hp : l.Pairwise (· < ·)) :
    (insertSortedNat x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertSortedNat]
  | cons a rest ih =>
    rw [List.pairwise_cons] at hp
    unfold insertSortedNat
    split
    · next hlt =>
      rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, List.pairwise_cons.mpr hp⟩
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact hlt
      · exact Nat.lt_trans hlt (hp.1 y hyr)
    · split
      · exact List.pairwise_cons.mpr hp
      · next hge hne =>
        have hgt : a < x := by
          have : x ≠ a := fun e => hne (by simp [e])
          omega
        rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, ih hp.2⟩
        have hc : (insertSortedNat x rest).contains y = true := List.contains_iff_mem.mpr hy
        rw [insertSortedNat_contains, Bool.or_eq_true] at hc
        rcases hc with hyx | hyr
        · rw [eq_of_beq hyx]; exact hgt
        · exact hp.1 y (List.contains_iff_mem.mp hyr)

private def indexedFrom (ds : List (CDecl .anon)) (start : Nat) : List (Nat × CDecl .anon) :=
  match ds with
  | [] => []
  | d :: rest => (start, d) :: indexedFrom rest (start + 1)

private theorem indexedFrom_nodup_fst (ds : List (CDecl .anon)) (start : Nat) :
    ((indexedFrom ds start).map Prod.fst).Nodup ∧
    ∀ p ∈ indexedFrom ds start, start ≤ p.1 := by
  induction ds generalizing start with
  | nil => simp [indexedFrom]
  | cons d rest ih =>
    have ⟨hnd, hle⟩ := ih (start + 1)
    refine ⟨?_, ?_⟩
    · simp only [indexedFrom, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, hnd⟩
      rw [List.mem_map] at hm
      rcases hm with ⟨p, hp, hpeq⟩
      have := hle p hp; omega
    · intro p hp
      simp only [indexedFrom, List.mem_cons] at hp
      rcases hp with rfl | hpr
      · exact Nat.le_refl _
      · have := hle p hpr; omega

private theorem indexedFrom_map_snd (ds : List (CDecl .anon)) (start : Nat) :
    (indexedFrom ds start).map Prod.snd = ds := by
  induction ds generalizing start with
  | nil => rfl
  | cons d rest ih => simp [indexedFrom, ih]

private theorem collectRoleCands_toList (ds : Array (CDecl .anon)) (i : Nat) (hi : i ≤ ds.size)
    (acc : Array (Nat × CDecl .anon)) :
    (collectRoleCands ds i acc).toList =
      acc.toList ++ (indexedFrom (ds.toList.drop i) i).filter (fun p => declHasRole p.2) := by
  unfold collectRoleCands
  split
  · next hlt =>
    have hdrop : ds.toList.drop i = ds[i] :: ds.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]; rfl
    rw [collectRoleCands_toList ds (i + 1) (by omega), hdrop]
    simp only [indexedFrom, List.filter_cons]
    cases declHasRole ds[i] <;> simp [List.append_assoc]
  · next hge =>
    have hlen : ds.toList.length ≤ i := by simp; omega
    rw [List.drop_eq_nil_of_le hlen]
    simp [indexedFrom]
termination_by ds.size - i

private def filterDropList (xs : List (Nat × CDecl .anon)) (drop : List Nat) : List (CDecl .anon) :=
  (xs.filter fun p => !drop.contains p.1).map Prod.snd

private theorem pickCand_mem_fst {n : Option (CName .anon)} {cand cand' : List (Nat × CDecl .anon)}
    {p : Nat × CDecl .anon} (h : pickCand n cand = (some p, cand')) :
    p ∈ cand := by
  induction cand generalizing cand' with
  | nil => simp [pickCand] at h
  | cons q rest ih =>
    unfold pickCand at h
    split at h
    · injection h with hp _; injection hp with hp'; subst hp'; exact List.mem_cons_self ..
    · dsimp only at h
      cases hr : pickCand n rest with
      | mk m r' =>
        rw [hr] at h
        injection h with hm _
        dsimp only at hm
        subst hm
        exact List.mem_cons_of_mem q (ih hr)

private theorem pickSpec_of_pickCand {r : Ix.Kernel.Role} :
    ∀ (xs : List (Nat × CDecl .anon)) (drop : List Nat),
      (xs.map Prod.fst).Nodup →
      let cand := xs.filter fun p => !drop.contains p.1 && declHasRole p.2
      match pickCand (some (.role r)) cand with
      | (none, cand') =>
        Ix.Kernel.Frontend.pickSpec (some (.role r)) (filterDropList xs drop) =
          (none, filterDropList xs drop) ∧
        cand' = cand
      | (some (idx, d), cand') =>
        Ix.Kernel.Frontend.pickSpec (some (.role r)) (filterDropList xs drop) =
          (some d, filterDropList xs (insertSortedNat idx drop)) ∧
        cand' = xs.filter (fun p => !(insertSortedNat idx drop).contains p.1 && declHasRole p.2) := by
  intro xs
  induction xs with
  | nil => intro drop _; simp [pickCand, Ix.Kernel.Frontend.pickSpec, filterDropList]
  | cons q rest ih =>
    intro drop hnd
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hqNotMem, hndRest⟩
    have hRest := ih drop hndRest
    dsimp only at hRest ⊢
    by_cases hdrop : drop.contains q.1 = true
    · have hfd : filterDropList (q :: rest) drop = filterDropList rest drop := by
        simp only [filterDropList, List.filter_cons, hdrop, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hcand : (q :: rest).filter (fun p => !drop.contains p.1 && declHasRole p.2) =
          rest.filter (fun p => !drop.contains p.1 && declHasRole p.2) := by
        simp only [List.filter_cons, hdrop, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hfd, hcand]
      cases hpc : pickCand (some (.role r)) (rest.filter fun p => !drop.contains p.1 && declHasRole p.2) with
      | mk m cand' =>
        rw [hpc] at hRest
        cases m with
        | none => exact hRest
        | some p =>
          rcases p with ⟨idx, d⟩
          dsimp only at hRest ⊢
          have hdrop' : (insertSortedNat idx drop).contains q.1 = true := by
            rw [insertSortedNat_contains, hdrop, Bool.or_true]
          have hfd' : filterDropList (q :: rest) (insertSortedNat idx drop) =
              filterDropList rest (insertSortedNat idx drop) := by
            simp only [filterDropList, List.filter_cons, hdrop', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hcand' : (q :: rest).filter (fun p => !(insertSortedNat idx drop).contains p.1 && declHasRole p.2) =
              rest.filter (fun p => !(insertSortedNat idx drop).contains p.1 && declHasRole p.2) := by
            simp only [List.filter_cons, hdrop', Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hfd', hcand']
          exact hRest
    · have hdropF : drop.contains q.1 = false := Bool.eq_false_iff.mpr hdrop
      have hfd : filterDropList (q :: rest) drop = q.2 :: filterDropList rest drop := by
        simp only [filterDropList, List.filter_cons, hdropF, Bool.not_false, ↓reduceIte, List.map_cons]
      cases hrole : declHasRole q.2 with
      | false =>
        have hdeclF : Ix.Kernel.Frontend.declares (some (.role r)) q.2 = false := by
          cases hd : Ix.Kernel.Frontend.declares (some (.role r)) q.2 with
          | false => rfl
          | true => have := declHasRole_of_declares_role hd; rw [hrole] at this; cases this
        have hcand : (q :: rest).filter (fun p => !drop.contains p.1 && declHasRole p.2) =
            rest.filter (fun p => !drop.contains p.1 && declHasRole p.2) := by
          simp only [List.filter_cons, hdropF, hrole, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [hfd, hcand]
        cases hpc : pickCand (some (.role r)) (rest.filter fun p => !drop.contains p.1 && declHasRole p.2) with
        | mk m cand' =>
          rw [hpc] at hRest
          cases m with
          | none =>
            simp only [Ix.Kernel.Frontend.pickSpec, hdeclF, Bool.false_eq_true, ↓reduceIte, hRest.1, hRest.2, and_self]
          | some p =>
            rcases p with ⟨idx, d⟩
            dsimp only at hRest ⊢
            have hmemCand := pickCand_mem_fst hpc
            have hmemRest := (List.mem_filter.mp hmemCand).1
            have hne : q.1 ≠ idx := fun e => hqNotMem (e ▸ List.mem_map.mpr ⟨(idx, d), hmemRest, rfl⟩)
            have hdrop' : (insertSortedNat idx drop).contains q.1 = false := by
              rw [insertSortedNat_contains, hdropF, beq_false_of_ne hne]; rfl
            have hfd' : filterDropList (q :: rest) (insertSortedNat idx drop) =
                q.2 :: filterDropList rest (insertSortedNat idx drop) := by
              simp only [filterDropList, List.filter_cons, hdrop', Bool.not_false, ↓reduceIte, List.map_cons]
            have hcand' : (q :: rest).filter (fun p => !(insertSortedNat idx drop).contains p.1 && declHasRole p.2) =
                rest.filter (fun p => !(insertSortedNat idx drop).contains p.1 && declHasRole p.2) := by
              simp only [List.filter_cons, hdrop', hrole, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hfd', hcand']
            simp only [Ix.Kernel.Frontend.pickSpec, hdeclF, Bool.false_eq_true, ↓reduceIte, hRest.1, hRest.2, and_self]
      | true =>
        have hcand : (q :: rest).filter (fun p => !drop.contains p.1 && declHasRole p.2) =
            q :: rest.filter (fun p => !drop.contains p.1 && declHasRole p.2) := by
          simp only [List.filter_cons, hdropF, hrole, Bool.not_false, Bool.and_true, ↓reduceIte]
        rw [hfd, hcand]
        cases hdecl : Ix.Kernel.Frontend.declares (some (.role r)) q.2 with
        | true =>
          simp only [pickCand, hdecl, ↓reduceIte, Ix.Kernel.Frontend.pickSpec]
          have hEqRest : ∀ p ∈ rest, (insertSortedNat q.1 drop).contains p.1 = drop.contains p.1 := by
            intro p hp
            have hne : p.1 ≠ q.1 := fun e => hqNotMem (e ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
            rw [insertSortedNat_contains, beq_false_of_ne hne, Bool.false_or]
          have hfd' : filterDropList (q :: rest) (insertSortedNat q.1 drop) = filterDropList rest drop := by
            have hqIn : (insertSortedNat q.1 drop).contains q.1 = true := by
              rw [insertSortedNat_contains, beq_self_eq_true, Bool.true_or]
            simp only [filterDropList, List.filter_cons, hqIn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            congr 1
            exact List.filter_congr fun p hp => by rw [hEqRest p hp]
          have hcand' : (q :: rest).filter (fun p => !(insertSortedNat q.1 drop).contains p.1 && declHasRole p.2) =
              rest.filter (fun p => !drop.contains p.1 && declHasRole p.2) := by
            have hqIn : (insertSortedNat q.1 drop).contains q.1 = true := by
              rw [insertSortedNat_contains, beq_self_eq_true, Bool.true_or]
            simp only [List.filter_cons, hqIn, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact List.filter_congr fun p hp => by rw [hEqRest p hp]
          rw [hfd', hcand']
          exact ⟨rfl, rfl⟩
        | false =>
          simp only [pickCand, hdecl, Bool.false_eq_true, ↓reduceIte]
          cases hpc : pickCand (some (.role r)) (rest.filter fun p => !drop.contains p.1 && declHasRole p.2) with
          | mk m cand' =>
            rw [hpc] at hRest
            cases m with
            | none =>
              simp only [Ix.Kernel.Frontend.pickSpec, hdecl, Bool.false_eq_true, ↓reduceIte, hRest.1, hRest.2, and_self]
            | some p =>
              rcases p with ⟨idx, d⟩
              dsimp only at hRest ⊢
              have hmemCand := pickCand_mem_fst hpc
              have hmemRest := (List.mem_filter.mp hmemCand).1
              have hne : q.1 ≠ idx := fun e => hqNotMem (e ▸ List.mem_map.mpr ⟨(idx, d), hmemRest, rfl⟩)
              have hdrop' : (insertSortedNat idx drop).contains q.1 = false := by
                rw [insertSortedNat_contains, hdropF, beq_false_of_ne hne]; rfl
              have hfd' : filterDropList (q :: rest) (insertSortedNat idx drop) =
                  q.2 :: filterDropList rest (insertSortedNat idx drop) := by
                simp only [filterDropList, List.filter_cons, hdrop', Bool.not_false, ↓reduceIte, List.map_cons]
              have hcand' : (q :: rest).filter (fun p => !(insertSortedNat idx drop).contains p.1 && declHasRole p.2) =
                  q :: rest.filter (fun p => !(insertSortedNat idx drop).contains p.1 && declHasRole p.2) := by
                simp only [List.filter_cons, hdrop', hrole, Bool.not_false, Bool.and_true, ↓reduceIte]
              rw [hfd', hcand']
              simp only [Ix.Kernel.Frontend.pickSpec, hdecl, Bool.false_eq_true, ↓reduceIte, hRest.1, hRest.2, and_self]

private theorem frontOfCandLoop_spec (xs : List (Nat × CDecl .anon)) (hnd : (xs.map Prod.fst).Nodup) :
    ∀ (ps : List (CDecl .anon)) (front : Array (CDecl .anon)) (drop : List Nat),
      drop.Pairwise (· < ·) →
      (∀ p ∈ ps, ∃ r : Ix.Kernel.Role, Ix.Kernel.Frontend.preludeKey p = some (.role r)) →
      let cand := xs.filter fun p => !drop.contains p.1 && declHasRole p.2
      let res := frontOfCandLoop front drop cand ps
      res.1.toList = front.toList ++ (Ix.Kernel.Frontend.frontSpec ps (filterDropList xs drop)).1 ∧
      filterDropList xs res.2 = (Ix.Kernel.Frontend.frontSpec ps (filterDropList xs drop)).2 ∧
      res.2.Pairwise (· < ·) := by
  intro ps
  induction ps with
  | nil =>
    intro front drop hpw _
    simp [frontOfCandLoop, Ix.Kernel.Frontend.frontSpec, hpw]
  | cons p rest ih =>
    intro front drop hpw hpre
    obtain ⟨r, hr⟩ := hpre p (List.mem_cons_self ..)
    have hRestPre : ∀ q ∈ rest, ∃ r : Ix.Kernel.Role, Ix.Kernel.Frontend.preludeKey q = some (.role r) :=
      fun q hq => hpre q (List.mem_cons_of_mem p hq)
    have hStep := pickSpec_of_pickCand (r := r) xs drop hnd
    dsimp only [frontOfCandLoop, Ix.Kernel.Frontend.frontSpec] at hStep ⊢
    rw [hr]
    cases hpc : pickCand (some (.role r)) (xs.filter fun q => !drop.contains q.1 && declHasRole q.2) with
    | mk m cand' =>
      rw [hpc] at hStep
      cases m with
      | none =>
        dsimp only at hStep ⊢
        rcases hStep with ⟨hPick, rfl⟩
        have hI := ih (front.push p) drop hpw hRestPre
        rw [hPick]
        dsimp only at hI ⊢
        refine ⟨by simpa [List.append_assoc] using hI.1, hI.2.1, hI.2.2⟩
      | some pair =>
        rcases pair with ⟨idx, d⟩
        dsimp only at hStep ⊢
        rcases hStep with ⟨hPick, rfl⟩
        have hI := ih (front.push d) (insertSortedNat idx drop) (insertSortedNat_pairwise idx drop hpw) hRestPre
        rw [hPick]
        dsimp only at hI ⊢
        refine ⟨by simpa [List.append_assoc] using hI.1, hI.2.1, hI.2.2⟩

private theorem filterDropSortedGo_toList (ds : Array (CDecl .anon)) (i : Nat) (hi : i ≤ ds.size)
    (drop : List Nat) (hpw : drop.Pairwise (· < ·)) (hge : ∀ x ∈ drop, i ≤ x)
    (acc : Array (CDecl .anon)) :
    (filterDropSortedGo ds i drop acc).toList =
      acc.toList ++ filterDropList (indexedFrom (ds.toList.drop i) i) drop := by
  unfold filterDropSortedGo
  split
  · next hlt =>
    have hdrop : ds.toList.drop i = ds[i] :: ds.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]; rfl
    cases drop with
    | nil =>
      rw [filterDropSortedGo_toList ds (i + 1) (by omega) [] (List.Pairwise.nil) (fun _ h => nomatch h)]
      rw [hdrop]
      simp [indexedFrom, filterDropList, List.append_assoc]
    | cons hd tl =>
      rw [List.pairwise_cons] at hpw
      have hhdGe : i ≤ hd := hge hd (List.mem_cons_self ..)
      dsimp only
      by_cases heq : i = hd
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [filterDropSortedGo_toList ds (i + 1) (by omega) tl hpw.2
            (fun y hy => Nat.succ_le_of_lt (hpw.1 y hy))]
        rw [hdrop]
        simp only [indexedFrom, filterDropList, List.filter_cons, List.contains_cons,
          beq_self_eq_true, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        congr 2
        refine List.filter_congr fun p hp => ?_
        have hpGe := (indexedFrom_nodup_fst (ds.toList.drop (i + 1)) (i + 1)).2 p hp
        have hne : (p.1 == i) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_or]
      · have hneB : (i == hd) = false := beq_false_of_ne heq
        simp only [hneB, Bool.false_eq_true, ↓reduceIte]
        rw [filterDropSortedGo_toList ds (i + 1) (by omega) (hd :: tl)
            (List.pairwise_cons.mpr hpw)
            (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hyt
              · omega
              · have := hpw.1 y hyt; omega)]
        rw [hdrop]
        have hnotIn : (hd :: tl).contains i = false := by
          cases hc : (hd :: tl).contains i with
          | false => rfl
          | true =>
            have hm := List.contains_iff_mem.mp hc
            rcases List.mem_cons.mp hm with rfl | hmt
            · exact absurd rfl heq
            · have := hpw.1 i hmt; omega
        simp only [indexedFrom, filterDropList, List.filter_cons, hnotIn, Bool.not_false,
          ↓reduceIte, List.map_cons, Array.toList_push, List.append_assoc, List.singleton_append]
  · next hgt =>
    have hlen : ds.toList.length ≤ i := by simp; omega
    rw [List.drop_eq_nil_of_le hlen]
    simp [indexedFrom, filterDropList]
termination_by ds.size - i

private theorem frontOfFast_eq (pre ds : Array (CDecl .anon)) :
    frontOfFast pre ds = Ix.Kernel.Frontend.frontOf #[] pre.toList ds := by
  unfold frontOfFast
  by_cases hemp : pre.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hp : pre = #[] := Array.isEmpty_iff.mp hemp
    subst hp; rfl
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    by_cases hall : pre.all (fun p => match Ix.Kernel.Frontend.preludeKey p with | some (.role _) => true | _ => false) = true
    · simp only [hall, ↓reduceIte]
      have hPreRole : ∀ p ∈ pre.toList, ∃ r : Ix.Kernel.Role, Ix.Kernel.Frontend.preludeKey p = some (.role r) := by
        intro p hp
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        have hhi : i < pre.size := by simpa using hi
        have hA := Array.all_eq_true.mp hall i hhi
        simp only [Array.getElem_toList]
        cases hk : Ix.Kernel.Frontend.preludeKey pre[i] with
        | none => rw [hk] at hA; cases hA
        | some k =>
          cases k with
          | role r => exact ⟨r, rfl⟩
          | _ => rw [hk] at hA; cases hA
      let xs := indexedFrom ds.toList 0
      have hnd : (xs.map Prod.fst).Nodup := (indexedFrom_nodup_fst ds.toList 0).1
      have hCandEq : (collectRoleCands ds 0 (Array.emptyWithCapacity 64)).toList =
          xs.filter (fun p => !([] : List Nat).contains p.1 && declHasRole p.2) := by
        rw [collectRoleCands_toList ds 0 (Nat.zero_le _)]
        simp [xs]
      have hLoop := frontOfCandLoop_spec xs hnd pre.toList (Array.emptyWithCapacity pre.size) []
        List.Pairwise.nil hPreRole
      have hF0 : (Array.emptyWithCapacity pre.size : Array (CDecl .anon)).toList = [] := rfl
      have hFD0 : filterDropList xs [] = ds.toList := by
        have hft : ∀ (l : List (Nat × CDecl .anon)), l.filter (fun _ => true) = l := by
          intro l; induction l with | nil => rfl | cons a r ih => simp [ih]
        simp only [filterDropList, List.contains_nil, Bool.not_false, hft, xs, indexedFrom_map_snd]
      rw [hF0, hFD0, List.nil_append] at hLoop
      dsimp only at hLoop
      have hSpec := frontOf_toList_local pre.toList #[] ds
      simp only [List.nil_append] at hSpec
      rw [hCandEq]
      cases hRes : frontOfCandLoop (Array.emptyWithCapacity pre.size) []
          (xs.filter fun p => !([] : List Nat).contains p.1 && declHasRole p.2) pre.toList with
      | mk front drop =>
        rw [hRes] at hLoop
        dsimp only at hLoop ⊢
        apply Prod.ext
        · apply Array.ext'
          rw [hLoop.1, ← hSpec.1]
        · apply Array.ext'
          rw [hSpec.2, ← hLoop.2.1]
          cases drop with
          | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte, hFD0]
          | cons hd tl =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            rw [filterDropSortedGo_toList ds 0 (Nat.zero_le _) (hd :: tl) hLoop.2.2 (fun _ _ => Nat.zero_le _)]
            simp [xs]
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]

private theorem preparePreludeFast_eq (pre : Ix.Kernel.Frontend.PreludeIx .anon)
    (ds : Array (CDecl .anon)) :
    preparePreludeFast pre ds = Ix.Kernel.Frontend.preparePrelude pre ds := by
  unfold preparePreludeFast Ix.Kernel.Frontend.preparePrelude Ix.Kernel.Frontend.prepareD
  rw [frontOfFast_eq]
  dsimp only
  rw [hoistNatOpGroundFast_eq]
  by_cases hemp : (Ix.Kernel.Frontend.frontOf #[] pre.decls.toList ds).1.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hE : (Ix.Kernel.Frontend.frontOf #[] pre.decls.toList ds).1 = #[] := Array.isEmpty_iff.mp hemp
    rw [hE, Array.empty_append]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]

/-! ## Single-Pass Certified Tiered & Logical Admission -/

/-- Single-pass certified tiered admission: runs `partitionTier`, `fenceOf`,
`readStreamParIO`, `checkDeclsIO`, `readTier`, and `checkTierC` ONCE each,
producing a genuine `Artifact.TierReceipt artifact limits` plus its partition
and equality `receipt.prepared = fp.input.prepared`. -/
private def checkTieredFastCoreIO (artifact : Ixon.Env) (limits : Limits)
    (fp : FastPrepared artifact limits) (pins : RolePins)
    (workers : Nat) (persist : Bool) (phaseLog : Bool := false)
    (ptPre? : Option { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
      pt = partitionTier fp.input.constants } := none)
    (onBeforePhaseA : IO Unit := pure ()) :
    IO (Except Artifact.TierError
      (({ receipt : Artifact.TierReceipt artifact limits //
          receipt.prepared = fp.input.prepared } ×
        { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
          pt = partitionTier fp.input.constants } ×
        FEnv .anon) × Array KeepItem)) := do
  let p := fp.input.prepared
  let t0 ← IO.monoMsNow
  let ⟨(logical, tier), hpart⟩ :
      { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
        pt = partitionTier fp.input.constants } :=
    match ptPre? with
    | some pt => pt
    | none => ⟨partitionTier fp.input.constants, rfl⟩
  have hpart' : partitionTier fp.input.constants = (logical, tier) := hpart.symm
  if hlen : (logical.length + tier.size == fp.input.constants.length) = true then
      have hLogicalNodup : (logical.map Prod.fst).Nodup := by
        have h0 := partitionTier_fst_nodup fp.hNodup
        simpa [hpart'] using h0
      let recArr := logical.toArray
      have hRecNodup : (recArr.toList.map Prod.fst).Nodup := by
        simpa [recArr] using hLogicalNodup
      if persist && workers > 1 then
        markPersistentAny recArr
      -- Build `(tierAddresses, tierBloom)` ONCE (~0.5 ms) and reuse for BOTH
      -- `fenceOfParWith` AND `preM` (`fp.store` minus `tierSet`, eliminating the
      -- 98k `recordMapFastNodup` HashMap build + `markPersistent`!).
      let tierAddresses : Std.HashSet Address :=
        if tier.isEmpty then {}
        else tier.foldl (fun s (_, a, _) => s.insert a) (Std.HashSet.emptyWithCapacity tier.size)
      let tierBloom : ByteArray :=
        if tier.isEmpty then bloomEmpty
        else tier.foldl (fun b (_, a, _) => bloomInsert b a) bloomEmpty
      if persist && workers > 1 && !tier.isEmpty then
        markPersistentAny tierAddresses
        markPersistentAny tierBloom
      have hTierSetEq : ∀ a, tierAddresses.contains a =
          (tier.foldl (fun (s : Std.HashSet Address) (_, x, _) => s.insert x) {}).contains a := by
        intro a; dsimp only [tierAddresses]; split
        · next he => rw [Array.isEmpty_iff.mp he]; rfl
        · rw [← Array.foldl_toList, ← Array.foldl_toList]
          exact hashSet_foldl_insert_contains (fun p : Nat × Address × Ixon.Constant => p.2.1)
            tier.toList _ {} (fun _ => by simp) a
      have hTierBloom : ∀ a, tierAddresses.contains a = true → bloomMayContain tierBloom a = true := by
        intro a ha; dsimp only [tierAddresses, tierBloom] at ha ⊢
        split at ha
        · simp at ha
        · next hne =>
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hList : ∀ (xs : List (Nat × Address × Ixon.Constant))
              (s : Std.HashSet Address) (b : ByteArray),
              b.size = bloomSize →
              (∀ x, s.contains x = true → bloomMayContain b x = true) →
              ∀ x, (xs.foldl (fun s (_, a, _) => s.insert a) s).contains x = true →
                   bloomMayContain (xs.foldl (fun b (_, a, _) => bloomInsert b a) b) x = true := by
            intro xs; induction xs with
            | nil => intro s b _ h x hx; exact h x hx
            | cons p rest ih =>
              intro s b hbs h x hx
              simp only [List.foldl_cons] at hx ⊢
              refine ih (s.insert p.2.1) (bloomInsert b p.2.1) ((bloomInsert_size b p.2.1).trans hbs) ?_ x hx
              intro y hy
              rw [Std.HashSet.contains_insert, Bool.or_eq_true] at hy
              rcases hy with heq | hmem
              · rw [← eq_of_beq heq]; exact bloomMayContain_self b hbs p.2.1
              · exact bloomMayContain_mono b p.2.1 y (h y hmem)
          rw [← Array.foldl_toList] at ha; rw [← Array.foldl_toList]
          exact hList tier.toList _ bloomEmpty bloomEmpty_size (fun _ h => by simp at h) a ha
      have hTierSetIff : ∀ a, tierAddresses.contains a = true ↔ a ∈ tier.toList.map (fun p => p.2.1) := by
        intro a
        rw [hTierSetEq a, ← Array.foldl_toList]
        have hMem : ∀ (xs : List (Nat × Address × Ixon.Constant)) (s : Std.HashSet Address),
            (xs.foldl (fun s (_, x, _) => s.insert x) s).contains a = true ↔
              s.contains a = true ∨ a ∈ xs.map (fun p => p.2.1) := by
          intro xs; induction xs with
          | nil => intro s; simp
          | cons q rest ih =>
            intro s; simp only [List.foldl_cons, List.map_cons, List.mem_cons, ih,
              Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
            constructor
            · rintro ((rfl | hs) | hr)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl hs
              · exact Or.inr (Or.inr hr)
            · rintro (hs | (rfl | hr))
              · exact Or.inl (Or.inr hs)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr hr
        simpa using hMem tier.toList {}
      have hPartPerm : (logical ++ tier.toList.map Prod.snd).Perm fp.input.constants := by
        have hp := partitionTier_perm fp.input.constants
        rw [hpart'] at hp; exact hp
      let mLookup : Address → Option Ixon.Constant := fun a =>
        if tier.isEmpty then fp.store[a]?
        else if bloomMayContain tierBloom a && tierAddresses.contains a then none
        else fp.store[a]?
      have hMLookup : ∀ a, mLookup a = (recordMap recArr)[a]? := by
        intro a
        have hAllGet : fp.store[a]? = (recordMap fp.input.constants.toArray)[a]? := fp.hStoreGet a
        have hAllNd : (fp.input.constants.toArray.toList.map Prod.fst).Nodup := by simpa using fp.hNodup
        have hAllIff : ∀ c, fp.store[a]? = some c ↔ (a, c) ∈ fp.input.constants := by
          intro c
          rw [hAllGet, ← recordMapFastNodup_getElem? fp.input.constants.toArray hAllNd a]
          unfold recordMapFastNodup; rw [← Array.foldl_toList]
          constructor
          · intro h; rcases foldl_insert_getElem?_mem fp.input.constants _ a c h with hm | he
            · exact hm
            · simp at he
          · intro hm; exact foldl_insert_getElem?_of_mem_nodup fp.input.constants fp.hNodup _ hm
        have hRecIff : ∀ c, (recordMap recArr)[a]? = some c ↔ (a, c) ∈ logical := by
          intro c
          rw [← recordMapFastNodup_getElem? recArr hRecNodup a]
          unfold recordMapFastNodup; rw [← Array.foldl_toList]
          have hLogEq : recArr.toList = logical := rfl
          rw [hLogEq]
          constructor
          · intro h; rcases foldl_insert_getElem?_mem logical _ a c h with hm | he
            · exact hm
            · simp at he
          · intro hm; exact foldl_insert_getElem?_of_mem_nodup logical hLogicalNodup _ hm
        have hDisj : ∀ a', a' ∈ tier.toList.map (fun p => p.2.1) → a' ∉ logical.map Prod.fst := by
          intro a' hInT hInL
          have hNdAll : ((logical ++ tier.toList.map Prod.snd).map Prod.fst).Nodup :=
            (hPartPerm.map Prod.fst).nodup_iff.mpr fp.hNodup
          rw [List.map_append, List.nodup_append] at hNdAll
          have hInT' : a' ∈ (tier.toList.map Prod.snd).map Prod.fst := by
            simpa [List.map_map, Function.comp_def] using hInT
          exact hNdAll.2.2 a' hInL a' hInT' rfl
        have hCondEq : (if tier.isEmpty = true then fp.store[a]?
            else if (bloomMayContain tierBloom a && tierAddresses.contains a) = true then none
            else fp.store[a]?) =
            if tierAddresses.contains a = true then none else fp.store[a]? := by
          by_cases hemp : tier.isEmpty = true
          · simp only [hemp, ↓reduceIte]
            have hTNone : tierAddresses.contains a = false := by
              dsimp only [tierAddresses]; simp [hemp]
            simp [hTNone]
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
            cases hc : tierAddresses.contains a with
            | false => simp
            | true => simp [hTierBloom a hc]
        dsimp only [mLookup]; rw [hCondEq]
        by_cases hInT : tierAddresses.contains a = true
        · simp only [hInT, ↓reduceIte]
          have hNotLog : a ∉ logical.map Prod.fst := hDisj a ((hTierSetIff a).mp hInT)
          cases hR : (recordMap recArr)[a]? with
          | none => rfl
          | some c =>
            have hMemL := (hRecIff c).mp hR
            exact absurd (List.mem_map.mpr ⟨(a, c), hMemL, rfl⟩) hNotLog
        · have hInTF : tierAddresses.contains a = false := Bool.eq_false_iff.mpr hInT
          simp only [hInTF, Bool.false_eq_true, ↓reduceIte]
          have hNotT : a ∉ tier.toList.map (fun p => p.2.1) := fun hm => hInT ((hTierSetIff a).mpr hm)
          cases hL : fp.store[a]? with
          | none =>
            cases hR : (recordMap recArr)[a]? with
            | none => rfl
            | some c =>
              have hInAll : (a, c) ∈ fp.input.constants :=
                hPartPerm.mem_iff.mp (List.mem_append_left _ ((hRecIff c).mp hR))
              rw [(hAllIff c).mpr hInAll] at hL; cases hL
          | some c =>
            have hInAll : (a, c) ∈ fp.input.constants := (hAllIff c).mp hL
            rcases List.mem_append.mp (hPartPerm.mem_iff.mpr hInAll) with hInL | hInTR
            · exact ((hRecIff c).mpr hInL).symm
            · exfalso; apply hNotT
              rw [List.mem_map] at hInTR ⊢
              rcases hInTR with ⟨p, hp, hpEq⟩
              exact ⟨p, hp, by rw [hpEq]⟩
      let mContains : Address → Bool := fun a =>
        if tier.isEmpty then fp.store.contains a
        else if bloomMayContain tierBloom a && tierAddresses.contains a then false
        else fp.store.contains a
      have hMContains : ∀ a, mContains a = (knownSpecOf recArr).contains a := by
        intro a
        have hIsSome : mContains a = (mLookup a).isSome := by
          dsimp only [mContains, mLookup]
          split
          · exact Std.HashMap.contains_eq_isSome_getElem?
          · split
            · rfl
            · exact Std.HashMap.contains_eq_isSome_getElem?
        rw [hIsSome, hMLookup a, ← Std.HashMap.contains_eq_isSome_getElem?, recordMap_contains_eq_known]
      let preM : PreBuiltMap recArr := ⟨mLookup, mContains, hMLookup, hMContains⟩
      let (cxPre, ⟨fenceRes, hFenceEq⟩) ← streamContextParCoreIO p.table p.pre logical recArr rfl p.blobs p.hints.lookup
        workers persist phaseLog (some ⟨hRecNodup⟩)
        (fun _ => fenceOfParWith workers tierAddresses tierBloom recArr tier) (some preM)
      match hfencePar : fenceRes with
      | some (a, dep) =>
        return .error (.admission (.fence a dep))
      | none =>
        have hfence : fenceOf logical tier = none := by
          have h1 : fenceOf recArr.toList tier = none :=
            (fenceOfParWith_eq workers tierAddresses tierBloom recArr tier hTierSetEq hTierBloom).symm.trans
              (hFenceEq.symm.trans hfencePar)
          simpa [recArr] using h1
        let t1 ← IO.monoMsNow
        let (⟨readRes, hReadEq⟩, readKeep) ← readStreamParCoreIO p.table p.pre logical p.blobs p.hints.lookup
          workers persist phaseLog (some (cxPre, ⟨recArr, rfl⟩)) (some ⟨hLogicalNodup⟩)
        let t2 ← IO.monoMsNow
        match hrr : readRes with
        | .error e =>
          return .error (.preparation (.admission e))
        | .ok (ev, decls) =>
          have hRead : readStream Address.admissionHash p.table p.pre logical p.blobs p.hints.lookup =
              .ok (ev, decls) := hReadEq.symm.trans hrr
          let prepDecls := preparePreludeFast p.pre.ix decls
          have hPrepDeclsEq : prepDecls = Ix.Kernel.Frontend.preparePrelude p.pre.ix decls :=
            preparePreludeFast_eq p.pre.ix decls
          let t2a ← IO.monoMsNow
          match hev : Artifact.checkEvidence p.table ev prepDecls with
          | .error e =>
            return .error (.preparation e)
          | .ok () =>
            have hPrepTiered : Artifact.prepareTiered artifact limits = .ok p := by
              unfold Artifact.prepareTiered Artifact.prepareTieredFor
              change (do
                let input ← (Artifact.prepareRecords artifact limits).mapError Artifact.TierError.preparation
                let p₀ := input.prepared
                let (l₀, t₀) := partitionTier input.constants
                unless l₀.length + t₀.size == input.constants.length do
                  throw (Artifact.TierError.preparation (.coverage "tier partition does not cover every input record"))
                if let some (address, dependency) := fenceOf l₀ t₀ then
                  throw (Artifact.TierError.admission (.fence address dependency))
                let (evidence, declarations) ← (readStream Address.admissionHash p₀.table p₀.pre
                  l₀ p₀.blobs p₀.hints.lookup).mapError (Artifact.TierError.preparation ∘ Artifact.Error.admission)
                (Artifact.checkEvidence p₀.table evidence
                  (Ix.Kernel.Frontend.preparePrelude p₀.pre.ix declarations)).mapError Artifact.TierError.preparation
                return p₀) = .ok p
              rw [fp.hPrep]
              dsimp only [p] at hRead hev hPrepDeclsEq ⊢
              simp only [bind, Except.bind, Except.mapError, hpart', hlen, hfence,
                hRead, ← hPrepDeclsEq, hev, pure, Except.pure, ite_true]
            let t2b ← IO.monoMsNow
            match p.admitPins pins with
            | .error e =>
              return .error (.preparation e)
            | .ok () =>
              have hpreB : preflight limits p.records p.blobs = .ok () := fp.hPreOrd
              have huniqB : uniqueKeys p.records p.blobs = .ok () := fp.hUniqOrd
              let t' := p.table
              have hadmB : admitBinding Address.admissionHash p.binding = .ok t' := fp.hAdmit
              have htEq : t' = p.table := rfl
              match hpfB : p.preludeFor t' with
              | .error e => return .error (.admission (.entry (.prelude e)))
              | .ok pre' =>
                have hpreEq : pre' = p.pre := by
                  unfold Artifact.Prepared.preludeFor at hpfB
                  by_cases htb : (t'.toBytes == p.binding.bytes) = true
                  · simp [htb, pure, Except.pure] at hpfB; exact hpfB.symm
                  · simp [htb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hpfB
                let t2c ← IO.monoMsNow
                if phaseLog then
                  IO.eprintln s!"[whole-fast] part+fence={t1 - t0}ms readStream={t2 - t1}ms ({decls.size} decls) prep={t2a - t2}ms checkEv={t2b - t2a}ms pre+uniq={t2c - t2b}ms"
                onBeforePhaseA
                let tierFn : Unit →
                    { res : Except (Nat × ReadError) (Array (Nat × Tier.TierDecl .anon)) //
                      res = readTier (streamContext Address.admissionHash p.table p.pre
                        fp.input.constants p.blobs p.hints.lookup) tier } :=
                  fun _ =>
                    let ⟨tierCx, hTierCx⟩ := buildTierCtxFast p.table p.pre
                      fp.input.constants fp.hNodup p.blobs p.hints.lookup
                      cxPre.blobMap cxPre.hBlobMap fp.store fp.hStoreGet
                    ⟨readTier tierCx tier, hTierCx.readTier_congr tier⟩
                -- On 1T (`workers ≤ 1`), run `checkDeclsIO` then `tierFn ()` inline with
                -- ZERO `IO.mkRef`/`IO.Ref.set` so Lean never calls `lean_mark_mt` on `fp`/`cxPre`.
                let tierPairRes ←
                  if workers > 1 then do
                    let dsWaveEnds := mapOrdWavesToDecls p.table fp.store fp.orderedRaw fp.ordWaveEnds prepDecls p.pre.ix.decls.size
                    let recSizes := collectLogicalRawSizes p.records fp.input.constants recArr.size
                    let declSizes := alignDeclSizes recArr recSizes prepDecls
                    let tierTaskRef : IO.Ref (Option
                        (Task { res : Except (Nat × ReadError) (Array (Nat × Tier.TierDecl .anon)) //
                          res = readTier (streamContext Address.admissionHash p.table p.pre
                            fp.input.constants p.blobs p.hints.lookup) tier })) ← IO.mkRef none
                    let onPhaseBStart : IO Unit := do
                      tierTaskRef.set (some (runPar workers tierFn))
                    match ← checkDeclsIO ev prepDecls limits.fold workers persist phaseLog onPhaseBStart dsWaveEnds declSizes with
                    | .error (e, idx) =>
                      if let some t ← tierTaskRef.get then
                        let _ := t.get
                      return .error (.admission (.entry (.kernel e idx)))
                    | .ok cRes =>
                      let t3 ← IO.monoMsNow
                      let tierTask ← match ← tierTaskRef.get with
                        | some t => pure t
                        | none => pure (runPar workers tierFn)
                      pure (cRes, tierTask.get, t3)
                  else do
                    match ← checkDeclsIO ev prepDecls limits.fold workers persist phaseLog with
                    | .error (e, idx) =>
                      return .error (.admission (.entry (.kernel e idx)))
                    | .ok cRes =>
                      let t3 ← IO.monoMsNow
                      pure (cRes, tierFn (), t3)
                let (cRes, ⟨tierRes, hTierRes⟩, t3) := tierPairRes
                let logicalEnv := cRes.fe.env
                let hDecls := cRes.hDecls
                match hrtTask : tierRes with
                | .error (i, e) => return .error (.admission (.read i e))
                | .ok tds =>
                  have hrt : readTier (streamContext Address.admissionHash p.table p.pre
                      fp.input.constants p.blobs p.hints.lookup) tier = .ok tds :=
                    hTierRes.symm.trans hrtTask
                  let t4 ← IO.monoMsNow
                  match ← Ix.KernelCheck.PhaseAPar.checkTierParIO cRes.fe cRes.hCanon
                      cRes.hNodup (tds.toList.map (·.2)) limits.fold.core workers persist phaseLog with
                  | .error (e, k) =>
                    return .error (.admission (.tier e ((tds[k]?.map (·.1)).getD k)))
                  | .ok ⟨(_, ts), hctPar⟩ =>
                    have hct : Ix.Kernel.Tier.checkTierC (Ix.Kernel.mkFEnv logicalEnv)
                        (tds.toList.map (·.2)) limits.fold.core = .ok (_, ts) := by
                      simpa [logicalEnv, ← cRes.hCanon] using hctPar
                    let t5 ← IO.monoMsNow
                    if phaseLog then
                      IO.eprintln s!"[whole-fast] readTierWait={t4 - t3}ms checkTierPar={t5 - t4}ms ({ts.length} tier)"
                    have hAuthB : authenticate Address.admissionHash p.records p.blobs = .ok () :=
                      authenticate_ok_of_none (fp.hOrd.firstMismatch_none 0) fp.hBlobs
                    have hDecB : decodeWithin limits p.records = .ok fp.input.constants :=
                      fp.hOrd.decodeWithin_ok
                    have hChecked : checkBytesTieredUsing p.preludeFor Address.admissionHash
                        p.binding limits p.records p.blobs p.hints.lookup = .ok (logicalEnv, ts) := by
                      unfold checkBytesTieredUsing
                      simp only [hpreB, huniqB, hAuthB, hadmB, hpfB, hDecB,
                        bind, Except.bind, Except.mapError]
                      rw [htEq, hpreEq]
                      unfold checkConstantsTiered
                      rw [hpart']
                      dsimp only
                      rw [hfence]
                      dsimp only
                      have hCW : checkConstantsWith Address.admissionHash p.table p.pre logical
                          p.blobs p.hints.lookup limits.fold = .ok logicalEnv := by
                        unfold checkConstantsWith
                        rw [hRead]
                        simp only [bind, Except.bind, Except.mapError, ← hPrepDeclsEq]
                        exact congrArg (Except.mapError _) hDecls
                      rw [hCW]
                      dsimp only [Except.mapError, bind, Except.bind]
                      rw [hrt]
                      dsimp only [Except.mapError, bind, Except.bind]
                      rw [hct]
                      rfl
                    let keepTier : Array KeepItem :=
                      let base := readKeep ++ cRes.keepItems
                      if recArr.size > 4096 then
                        if persist && workers > 1 then
                          base ++ #[.decls prepDecls, .tierDecls tds]
                        else
                          base ++ #[.recArr recArr, .ctx cxPre.cx, .decls decls, .decls prepDecls, .tierDecls tds]
                      else base
                    return .ok ((⟨⟨p, logicalEnv, ts, hPrepTiered, hChecked⟩, rfl⟩,
                      ⟨(logical, tier), hpart⟩, cRes.fe), keepTier)
    else
      return .error (.preparation (.coverage "tier partition does not cover every input record"))

def checkTieredFastIO (artifact : Ixon.Env) (limits : Limits)
    (fp : FastPrepared artifact limits) (pins : RolePins)
    (workers : Nat) (persist : Bool) (phaseLog : Bool := false)
    (ptPre? : Option { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
      pt = partitionTier fp.input.constants } := none)
    (onBeforePhaseA : IO Unit := pure ()) :
    IO (Except Artifact.TierError
      ({ receipt : Artifact.TierReceipt artifact limits //
          receipt.prepared = fp.input.prepared } ×
        { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
          pt = partitionTier fp.input.constants } ×
        FEnv .anon)) := do
  match ← checkTieredFastCoreIO artifact limits fp pins workers persist phaseLog ptPre? onBeforePhaseA with
  | .error e => return .error e
  | .ok (res, _) => return .ok res

private def checkLogicalFastCoreIO (artifact : Ixon.Env) (limits : Limits)
    (fp : FastPrepared artifact limits) (pins : RolePins)
    (workers : Nat) (persist : Bool) (phaseLog : Bool := false) :
    IO (Except Artifact.Error
      (({ receipt : Artifact.Receipt artifact limits //
          receipt.prepared = fp.input.prepared } × FEnv .anon) × Array KeepItem)) := do
  let p := fp.input.prepared
  let t0 ← IO.monoMsNow
  have hpreB : preflight limits p.records p.blobs = .ok () := fp.hPreOrd
  have huniqB : uniqueKeys p.records p.blobs = .ok () := fp.hUniqOrd
  let t' := p.table
  have hadmB : admitBinding Address.admissionHash p.binding = .ok t' := fp.hAdmit
  have htEq : t' = p.table := rfl
  let (⟨readRes, hReadEq⟩, readKeep) ← readStreamParCoreIO p.table p.pre fp.input.constants p.blobs p.hints.lookup
    workers persist phaseLog none (some ⟨fp.hNodup⟩) (some ⟨fp.store, fp.hStoreGet⟩)
  let t1 ← IO.monoMsNow
  match hrr : readRes with
  | .error e => return .error (.admission e)
  | .ok (ev, decls) =>
    have hRead : readStream Address.admissionHash p.table p.pre fp.input.constants
        p.blobs p.hints.lookup = .ok (ev, decls) := hReadEq.symm.trans hrr
    let prepDecls := preparePreludeFast p.pre.ix decls
    have hPrepDeclsEq : prepDecls = Ix.Kernel.Frontend.preparePrelude p.pre.ix decls :=
      preparePreludeFast_eq p.pre.ix decls
    have hAuthB : authenticate Address.admissionHash p.records p.blobs = .ok () :=
      authenticate_ok_of_none (fp.hOrd.firstMismatch_none 0) fp.hBlobs
    have hDecB : decodeWithin limits p.records = .ok fp.input.constants :=
      fp.hOrd.decodeWithin_ok
    have hPW : prepareWith Address.admissionHash p.binding p.pre limits p.records p.blobs
        p.hints.lookup = .ok (ev, prepDecls) := by
      unfold prepareWith
      simp only [hpreB, huniqB, hAuthB, hadmB, hDecB, bind, Except.bind, Except.mapError]
      rw [htEq, hRead]
      dsimp only [pure, Except.pure]
      rw [← hPrepDeclsEq]
    match hev : Artifact.checkEvidence p.table ev prepDecls with
    | .error e => return .error e
    | .ok () =>
      have hPrep : Artifact.prepare artifact limits = .ok p := by
        unfold Artifact.prepare Artifact.prepareFor
        change (do
          let input ← Artifact.prepareRecords artifact limits
          let p₀ := input.prepared
          let (evidence, declarations) ← (prepareWith Address.admissionHash p₀.binding p₀.pre limits
            p₀.records p₀.blobs p₀.hints.lookup).mapError .admission
          Artifact.checkEvidence p₀.table evidence declarations
          return p₀) = .ok p
        rw [fp.hPrep]
        dsimp only [p] at hPW hev ⊢
        simp only [hPW, hev, bind, Except.bind, Except.mapError, pure, Except.pure]
      match p.admitPins pins with
      | .error e => return .error e
      | .ok () =>
        if phaseLog then
          IO.eprintln s!"[whole-fast] readStream={t1 - t0}ms ({decls.size} decls)"
        let dsWaveEnds := if workers > 1 then
            mapOrdWavesToDecls p.table fp.store fp.orderedRaw fp.ordWaveEnds prepDecls p.pre.ix.decls.size
          else #[]
        let declSizes := if workers > 1 then
            alignDeclSizes fp.input.constants.toArray (collectAllRawSizes p.records fp.input.constants.length) prepDecls
          else #[]
        match ← checkDeclsIO ev prepDecls limits.fold workers persist phaseLog (waveEnds := dsWaveEnds) (declSizes := declSizes) with
        | .error (e, idx) => return .error (.admission (.kernel e idx))
        | .ok cRes =>
          let target := cRes.fe.env
          have hDecls := cRes.hDecls
          have hChecked : checkBytesWith Address.admissionHash p.binding p.pre limits
              p.records p.blobs p.hints.lookup = .ok target := by
            unfold checkBytesWith
            simp only [hPW, bind, Except.bind, Except.mapError, hDecls, target]
          let keepLog : Array KeepItem :=
            let base := readKeep ++ cRes.keepItems
            if decls.size > 4096 then
              if persist && workers > 1 then base ++ #[.decls prepDecls]
              else base ++ #[.decls decls, .decls prepDecls]
            else base
          return .ok ((⟨⟨p, target, hPrep, hChecked⟩, rfl⟩, cRes.fe), keepLog)

/-- Single-pass certified logical (non-tiered) admission: runs `readStreamParIO`
and `checkDeclsIO` ONCE, producing a genuine `Artifact.Receipt artifact limits`. -/
def checkLogicalFastIO (artifact : Ixon.Env) (limits : Limits)
    (fp : FastPrepared artifact limits) (pins : RolePins)
    (workers : Nat) (persist : Bool) (phaseLog : Bool := false) :
    IO (Except Artifact.Error
      ({ receipt : Artifact.Receipt artifact limits //
          receipt.prepared = fp.input.prepared } × FEnv .anon)) := do
  match ← checkLogicalFastCoreIO artifact limits fp pins workers persist phaseLog with
  | .error e => return .error e
  | .ok (res, _) => return .ok res

/-! ## Flat-Array Parallel `Merkle.root` Proved Equal to `Ix.HostAdmission.Merkle.root` -/

private def dedupSortedArr (sorted : Array Address) : Array Address :=
  sorted.foldl (fun (out : Array Address) a =>
    if out.back? == some a then out else out.push a) (Array.emptyWithCapacity sorted.size)

private theorem dedupSortedArr_toList (sorted : Array Address) :
    (dedupSortedArr sorted).toList =
      (sorted.foldl (fun (out : List Address) a =>
        if out.head? == some a then out else a :: out) []).reverse := by
  have hStep : ∀ (xs : List Address) (outA : Array Address) (outL : List Address),
      outA.toList = outL.reverse →
      (xs.foldl (fun (out : Array Address) a =>
        if out.back? == some a then out else out.push a) outA).toList =
      (xs.foldl (fun (out : List Address) a =>
        if out.head? == some a then out else a :: out) outL).reverse := by
    intro xs
    induction xs with
    | nil => intro _ _ h; exact h
    | cons a rest ih =>
      intro outA outL hEq
      have hBack : outA.back? = outL.head? := by
        rw [Array.back?_eq_getElem?]
        cases hL : outL with
        | nil =>
          have h0 : outA.size = 0 := by rw [← Array.length_toList, hEq, hL]; rfl
          simp [h0]
        | cons x xs =>
          have hLen : outA.size = xs.length + 1 := by rw [← Array.length_toList, hEq, hL]; simp
          have hPos : outA.size - 1 < outA.size := by omega
          rw [Array.getElem?_eq_getElem hPos]
          have hAt : outA[outA.size - 1] = outA.toList[outA.size - 1]'(by simpa using hPos) := rfl
          rw [hAt]; simp only [hEq, hL, List.reverse_cons]
          have hIdx : outA.size - 1 = xs.reverse.length := by simp [hLen]
          rw [List.getElem_append_right (by omega)]
          simp [hIdx]
      simp only [List.foldl_cons, hBack]
      by_cases hH : (outL.head? == some a) = true
      · simp only [hH, ↓reduceIte]; exact ih outA outL hEq
      · have hHF : (outL.head? == some a) = false := Bool.eq_false_iff.mpr hH
        simp only [hHF, Bool.false_eq_true, ↓reduceIte]
        exact ih (outA.push a) (a :: outL) (by simp [Array.toList_push, hEq])
  unfold dedupSortedArr
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact hStep sorted.toList (Array.emptyWithCapacity sorted.size) [] rfl

private def zeroDigest64 : Cryptix.CertiBlake2b.Digest64 :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

@[inline] private def digestToAddrFast (d : Cryptix.CertiBlake2b.Digest64) : Address :=
  ⟨Ix.Address.B2M16Fast.digestToBytesFast d⟩

private theorem digestToAddrFast_zero :
    digestToAddrFast zeroDigest64 = Ix.HostAdmission.Merkle.padding := by
  unfold digestToAddrFast Ix.HostAdmission.Merkle.padding
  rw [Ix.Address.B2M16Fast.digestToBytesFast_eq]
  exact congrArg Address.mk (by decide : zeroDigest64.toBytes = ByteArray.mk (Array.replicate 64 0))

private theorem admissionHash_eq_root_toBytes (bytes : ByteArray) :
    Address.admissionHash bytes = ⟨(Cryptix.B2M16.root bytes).toBytes⟩ := by
  rw [Address.admissionHash_eq, Address.b2m16Pure_eq_fast, Ix.Address.B2M16Fast.b2m16PureFast_eq]

private theorem digestToAddrFast_leaf (a : Address) :
    digestToAddrFast (Ix.Address.B2M16Fast.hashLeafAddrFast a) = Ix.HostAdmission.Merkle.leaf a := by
  unfold digestToAddrFast Ix.HostAdmission.Merkle.leaf
  rw [admissionHash_eq_root_toBytes, Ix.Address.B2M16Fast.digestToBytesFast_eq,
      Ix.Address.B2M16Fast.hashLeafAddrFast_eq]

private theorem digestToAddrFast_node (l r : Cryptix.CertiBlake2b.Digest64) :
    digestToAddrFast (Ix.Address.B2M16Fast.hashNodeDigestFast l r) =
      Ix.HostAdmission.Merkle.node (digestToAddrFast l) (digestToAddrFast r) := by
  unfold digestToAddrFast Ix.HostAdmission.Merkle.node
  rw [admissionHash_eq_root_toBytes, Ix.Address.B2M16Fast.digestToBytesFast_eq,
      Ix.Address.B2M16Fast.hashNodeDigestFast_eq]

private def nextArrParDigest (workers : Nat) (xs : Array Cryptix.CertiBlake2b.Digest64) :
    Array Cryptix.CertiBlake2b.Digest64 :=
  let pairs := (xs.size + 1) / 2
  mapRangeChunksLocal workers 256 pairs fun i =>
    let a := if h : 2 * i < xs.size then xs[2 * i] else zeroDigest64
    let b := if h : 2 * i + 1 < xs.size then xs[2 * i + 1] else zeroDigest64
    Ix.Address.B2M16Fast.hashNodeDigestFast a b

private theorem nextArrParDigest_toList_aux (xs : Array Cryptix.CertiBlake2b.Digest64) :
    ∀ (l : List Cryptix.CertiBlake2b.Digest64) (offset : Nat),
      (∀ i (hi : i < l.length) (hxs : offset + i < xs.size), xs[offset + i] = l[i]) →
      offset + l.length = xs.size →
      ((List.range ((l.length + 1) / 2)).map fun i =>
        let a := if h : offset + 2 * i < xs.size then xs[offset + 2 * i] else zeroDigest64
        let b := if h : offset + 2 * i + 1 < xs.size then xs[offset + 2 * i + 1] else zeroDigest64
        digestToAddrFast (Ix.Address.B2M16Fast.hashNodeDigestFast a b)) =
      Ix.HostAdmission.Merkle.nextSpec (l.map digestToAddrFast)
  | [], _, _, _ => by simp [Ix.HostAdmission.Merkle.nextSpec]
  | [a], offset, hGet, hEnd => by
    simp only [List.length_singleton, Nat.reduceAdd, Nat.reduceDiv, List.range_one, List.map_singleton,
      Nat.mul_zero, Nat.add_zero, Ix.HostAdmission.Merkle.nextSpec]
    have h0Lt : offset < xs.size := by simp at hEnd; omega
    have hNotLt : ¬ (offset + 1 < xs.size) := by simp at hEnd; omega
    have ha : xs[offset] = a := by simpa using hGet 0 (by simp) h0Lt
    simp only [h0Lt, hNotLt, ↓reduceDIte, ha, digestToAddrFast_node, digestToAddrFast_zero]
  | a :: b :: rest', offset, hGet, hEnd => by
    have hDiv : (rest'.length + 2 + 1) / 2 = (rest'.length + 1) / 2 + 1 := by omega
    simp only [List.length_cons, hDiv, List.range_succ_eq_map, List.map_cons, List.map_map,
      Nat.mul_zero, Nat.add_zero, Ix.HostAdmission.Merkle.nextSpec]
    have h0Lt : offset < xs.size := by simp at hEnd; omega
    have h1Lt : offset + 1 < xs.size := by simp at hEnd; omega
    have ha : xs[offset] = a := hGet 0 (by simp) h0Lt
    have hb : xs[offset + 1] = b := hGet 1 (by simp) h1Lt
    simp only [h0Lt, h1Lt, ↓reduceDIte, ha, hb, digestToAddrFast_node, List.cons.injEq, true_and]
    have hTail := nextArrParDigest_toList_aux xs rest' (offset + 2) (fun i hi hxs => by
      have h2 := hGet (i + 2) (by simp; omega) (by omega)
      have hIdx : offset + (i + 2) = offset + 2 + i := by omega
      simpa [hIdx] using h2) (by simp at hEnd; omega)
    rw [← hTail]
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp_def]
    have hA : offset + 2 * (i + 1) = offset + 2 + 2 * i := by omega
    simp only [hA, digestToAddrFast_node]
termination_by l => l.length

private theorem nextArrParDigest_toList (workers : Nat) (xs : Array Cryptix.CertiBlake2b.Digest64) :
    (nextArrParDigest workers xs).toList.map digestToAddrFast =
      Ix.HostAdmission.Merkle.nextSpec (xs.toList.map digestToAddrFast) := by
  unfold nextArrParDigest
  rw [mapRangeChunksLocal_toList, List.map_map]
  simpa [Function.comp_def] using nextArrParDigest_toList_aux xs xs.toList 0
    (fun i hi hxs => by simp [Array.getElem_toList]) (by simp)

private def treeArrParDigest (workers : Nat) (xs : Array Cryptix.CertiBlake2b.Digest64) :
    Option Cryptix.CertiBlake2b.Digest64 :=
  if h0 : xs.size = 0 then none
  else if h1 : xs.size = 1 then some xs[0]
  else
    let nxt := nextArrParDigest workers xs
    have hlt : nxt.size < xs.size := by
      have hSz : nxt.size = (xs.size + 1) / 2 := by
        rw [← Array.length_toList]; dsimp only [nxt]; unfold nextArrParDigest; rw [mapRangeChunksLocal_toList]; simp
      omega
    treeArrParDigest workers nxt
termination_by xs.size

private theorem treeArrParDigest_eq (workers : Nat) (xs : Array Cryptix.CertiBlake2b.Digest64) :
    (treeArrParDigest workers xs).map digestToAddrFast =
      Ix.HostAdmission.Merkle.tree (xs.toList.map digestToAddrFast) := by
  unfold treeArrParDigest
  cases hList : xs.toList with
  | nil =>
    have h0 : xs.size = 0 := by rw [← Array.length_toList, hList]; rfl
    simp [h0, Ix.HostAdmission.Merkle.tree]
  | cons a rest =>
    cases rest with
    | nil =>
      have h1 : xs.size = 1 := by rw [← Array.length_toList, hList]; rfl
      simp only [h1, ↓reduceDIte, List.map_cons, List.map_nil, Ix.HostAdmission.Merkle.tree]
      have hg : xs[0]'(by omega) = xs.toList[0]'(by rw [hList]; simp) := rfl
      rw [hg]; simp [hList]
    | cons b rest' =>
      have hSz : xs.size = rest'.length + 2 := by rw [← Array.length_toList, hList]; simp
      have h0 : xs.size ≠ 0 := by omega
      have h1 : xs.size ≠ 1 := by omega
      simp only [h0, ↓reduceDIte, h1]
      have hlt : (nextArrParDigest workers xs).size < xs.size := by
        have hN : (nextArrParDigest workers xs).size = (xs.size + 1) / 2 := by
          rw [← Array.length_toList]; unfold nextArrParDigest; rw [mapRangeChunksLocal_toList]; simp
        omega
      rw [treeArrParDigest_eq workers (nextArrParDigest workers xs), nextArrParDigest_toList, hList,
          List.map_cons, List.map_cons, ← Ix.HostAdmission.Merkle.next_eq, Ix.HostAdmission.Merkle.tree]
termination_by xs.size

private def merkleRootPar (workers : Nat) (addresses : Array Address) :
    Except String (Option Address) := do
  for address in addresses do
    unless address.hash.size == 64 do throw "host root: address width is not 64 bytes"
  let sorted := sortAddrs workers addresses
  let unique := dedupSortedArr sorted
  let leaves := mapRangeChunksLocal workers 256 unique.size fun i =>
    Ix.Address.B2M16Fast.hashLeafAddrFast unique[i]!
  return (treeArrParDigest workers leaves).map digestToAddrFast

private theorem merkleRootPar_eq (workers : Nat) (addresses : Array Address) :
    merkleRootPar workers addresses = Ix.HostAdmission.Merkle.root addresses := by
  unfold merkleRootPar Ix.HostAdmission.Merkle.root
  have hSort : sortAddrs workers addresses =
      addresses.qsort fun a b => @BEq.beq Ordering instBEqOfDecidableEq (a.cmpBytes b) .lt :=
    @sortAddrs_eq_qsort instBEqOfDecidableEq inferInstance workers addresses
  have hLeaves : (mapRangeChunksLocal workers 256 (dedupSortedArr (sortAddrs workers addresses)).size
      fun i => Ix.Address.B2M16Fast.hashLeafAddrFast (dedupSortedArr (sortAddrs workers addresses))[i]!).toList.map
      digestToAddrFast =
      (dedupSortedArr (sortAddrs workers addresses)).toList.map Ix.HostAdmission.Merkle.leaf := by
    rw [mapRangeChunksLocal_toList, List.map_map]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < (dedupSortedArr (sortAddrs workers addresses)).size := by simp at h1; exact h1
    simp only [List.getElem_map, List.getElem_range, Function.comp_def, digestToAddrFast_leaf]
    rw [getElem!_pos _ i hi]; rfl
  have hRet : (treeArrParDigest workers
      (mapRangeChunksLocal workers 256 (dedupSortedArr (sortAddrs workers addresses)).size
        fun i => Ix.Address.B2M16Fast.hashLeafAddrFast (dedupSortedArr (sortAddrs workers addresses))[i]!)).map
      digestToAddrFast =
      Ix.HostAdmission.Merkle.tree
        ((addresses.qsort fun a b => @BEq.beq Ordering instBEqOfDecidableEq (a.cmpBytes b) .lt).foldl
          (fun (out : List Address) a => if out.head? == some a then out else a :: out) [] |>.reverse |>.map Ix.HostAdmission.Merkle.leaf) := by
    rw [treeArrParDigest_eq, hLeaves, dedupSortedArr_toList, hSort]
  simp only [hRet]

/-! ## Zero-Decode Parallel `statementOfFastIO` & `certifyFastIO` -/

private theorem require_eq_ok {P : Prop} [Decidable P] (msg : String) (h : P) :
    Ix.HostAdmission.require P msg = .ok ⟨h⟩ := by
  unfold Ix.HostAdmission.require
  split
  · rfl
  · rename_i hn; exact absurd h hn

private theorem forIn_option_eq_ok {α ε : Type} (o : Option α)
    (f : α → PUnit → Except ε (ForInStep PUnit))
    (hf : ∀ a, o = some a → f a () = pure (ForInStep.yield ())) :
    forIn o () f = Except.ok () := by
  cases o with
  | none => rfl
  | some a =>
    simp [forIn, forIn', hf a rfl]
    rfl

private theorem componentsOf_logical_ok (artifact : Ixon.Env) (limits : Limits)
    (receipt : Artifact.Receipt artifact limits)
    (constants : List (Address × Ixon.Constant))
    (all : Std.HashSet Address) (root spec : Address)
    (hclosed : artifact.assumptions.isEmpty = true)
    (hall : Ix.HostAdmission.unique (receipt.prepared.records.map (·.1)) = .ok all)
    (hmw : ∀ m, artifact.main = some m → (m.hash.size == 64) = true)
    (hmem : Ix.HostAdmission.MainMember artifact.main (receipt.prepared.records.map (·.1)))
    (hroot : Ix.HostAdmission.Merkle.root (receipt.prepared.records.map (·.1)).toArray = .ok (some root))
    (hspec : Ix.SpecDigest.specDigest = .ok spec)
    (hDecPar : Artifact.decodeRecordsPar limits receipt.prepared.records = .ok constants)
    (hKeys : constants.map (·.1) = receipt.prepared.records.map (·.1))
    (htier : (constants.any fun (_, c) => isTierInfo c.info) = false) :
    Ix.HostAdmission.statementOf artifact limits (.logical receipt) =
      .ok { kind := .logical, hostSpecDigest := spec,
            bindingHash := receipt.prepared.binding.address,
            contentRoot := root, main := artifact.main } := by
  let r : Ix.HostAdmission.Run artifact limits := .logical receipt
  have hrc : Ix.HostAdmission.require (artifact.assumptions.isEmpty = true)
      "host statement: external artifact assumptions are unsupported" = .ok ⟨hclosed⟩ := by
    unfold Ix.HostAdmission.require; simp [hclosed]
  have hall' : Ix.HostAdmission.unique (r.prepared.records.map (·.1)) = .ok all := hall
  have hrm : Ix.HostAdmission.require
      (Ix.HostAdmission.MainMember artifact.main (r.prepared.records.map (·.1)))
      "host statement: main is not an actual input record" = .ok ⟨hmem⟩ :=
    require_eq_ok _ hmem
  have hroot' : Ix.HostAdmission.Merkle.root (r.prepared.records.map (·.1)).toArray = .ok (some root) := hroot
  have hDecPar' : Artifact.decodeRecordsPar limits r.prepared.records = .ok constants := hDecPar
  have hrk : Ix.HostAdmission.require
      (constants.map (·.1) = r.prepared.records.map (·.1))
      "host statement: decoded records changed input coverage" = .ok ⟨hKeys⟩ :=
    require_eq_ok _ hKeys
  change Ix.HostAdmission.statementOf artifact limits r = _
  unfold Ix.HostAdmission.statementOf Ix.HostAdmission.componentsOf
  rw [hrc]; dsimp only [bind, Except.bind]
  rw [hall']; dsimp only [bind, Except.bind]
  rw [forIn_option_eq_ok artifact.main _ (fun m hm => by simp [hmw m hm])]
  dsimp only [bind, Except.bind]
  rw [hrm]; dsimp only [bind, Except.bind]
  split
  · rename_i he; rw [hroot'] at he; cases he
  · rename_i he; rw [hroot'] at he; cases he
  · rename_i root1 hroot1
    have : root1 = root := Option.some.inj (Except.ok.inj (hroot1.symm.trans hroot'))
    subst this
    split
    · rename_i he; rw [hspec] at he; cases he
    · rename_i spec1 hspec1
      have : spec1 = spec := Except.ok.inj (hspec1.symm.trans hspec)
      subst this
      split
      · rename_i he; rw [hDecPar'] at he; cases he
      · rename_i cs1 hcs1
        have : cs1 = constants := Except.ok.inj (hcs1.symm.trans hDecPar')
        subst this
        rw [hrk]; dsimp only [bind, Except.bind]
        dsimp only [r]
        split
        · rfl
        · rename_i hnt; exact absurd htier hnt

private theorem componentsOf_tiered_ok (artifact : Ixon.Env) (limits : Limits)
    (receipt : Artifact.TierReceipt artifact limits)
    (constants : List (Address × Ixon.Constant))
    (all partition : Std.HashSet Address) (root spec : Address)
    (l t : Option Address)
    (hclosed : artifact.assumptions.isEmpty = true)
    (hall : Ix.HostAdmission.unique (receipt.prepared.records.map (·.1)) = .ok all)
    (hmw : ∀ m, artifact.main = some m → (m.hash.size == 64) = true)
    (hmem : Ix.HostAdmission.MainMember artifact.main (receipt.prepared.records.map (·.1)))
    (hroot : Ix.HostAdmission.Merkle.root (receipt.prepared.records.map (·.1)).toArray = .ok (some root))
    (hspec : Ix.SpecDigest.specDigest = .ok spec)
    (hDecPar : Artifact.decodeRecordsPar limits receipt.prepared.records = .ok constants)
    (hKeys : constants.map (·.1) = receipt.prepared.records.map (·.1))
    (htier : (constants.any fun (_, c) => isTierInfo c.info) = true)
    (hpartU : Ix.HostAdmission.unique
      (((partitionTier constants).1.map (·.1)) ++ ((partitionTier constants).2.map fun (_, a, _) => a).toList) =
      .ok partition)
    (hcov : (partition.size == all.size && (receipt.prepared.records.map (·.1)).all partition.contains) = true)
    (hleft : Ix.HostAdmission.Merkle.root ((partitionTier constants).1.map (·.1)).toArray = .ok l)
    (hright : Ix.HostAdmission.Merkle.root ((partitionTier constants).2.map fun (_, a, _) => a) = .ok t) :
    Ix.HostAdmission.statementOf artifact limits (.tiered receipt) =
      .ok { kind := .tiered l t, hostSpecDigest := spec,
            bindingHash := receipt.prepared.binding.address,
            contentRoot := root, main := artifact.main } := by
  let r : Ix.HostAdmission.Run artifact limits := .tiered receipt
  have hrc : Ix.HostAdmission.require (artifact.assumptions.isEmpty = true)
      "host statement: external artifact assumptions are unsupported" = .ok ⟨hclosed⟩ := by
    unfold Ix.HostAdmission.require; simp [hclosed]
  have hall' : Ix.HostAdmission.unique (r.prepared.records.map (·.1)) = .ok all := hall
  have hrm : Ix.HostAdmission.require
      (Ix.HostAdmission.MainMember artifact.main (r.prepared.records.map (·.1)))
      "host statement: main is not an actual input record" = .ok ⟨hmem⟩ :=
    require_eq_ok _ hmem
  have hroot' : Ix.HostAdmission.Merkle.root (r.prepared.records.map (·.1)).toArray = .ok (some root) := hroot
  have hDecPar' : Artifact.decodeRecordsPar limits r.prepared.records = .ok constants := hDecPar
  have hrk : Ix.HostAdmission.require
      (constants.map (·.1) = r.prepared.records.map (·.1))
      "host statement: decoded records changed input coverage" = .ok ⟨hKeys⟩ :=
    require_eq_ok _ hKeys
  have hrt : Ix.HostAdmission.require
      ((constants.any fun (_, c) => isTierInfo c.info) = true)
      "host statement: tier mode has no tier input" = .ok ⟨htier⟩ :=
    require_eq_ok _ htier
  have hcov' : (partition.size == all.size && (r.prepared.records.map (·.1)).all partition.contains) = true := hcov
  change Ix.HostAdmission.statementOf artifact limits r = _
  unfold Ix.HostAdmission.statementOf Ix.HostAdmission.componentsOf
  rw [hrc]; dsimp only [bind, Except.bind]
  rw [hall']; dsimp only [bind, Except.bind]
  rw [forIn_option_eq_ok artifact.main _ (fun m hm => by simp [hmw m hm])]
  dsimp only [bind, Except.bind]
  rw [hrm]; dsimp only [bind, Except.bind]
  split
  · rename_i he; rw [hroot'] at he; cases he
  · rename_i he; rw [hroot'] at he; cases he
  · rename_i root1 hroot1
    have : root1 = root := Option.some.inj (Except.ok.inj (hroot1.symm.trans hroot'))
    subst this
    split
    · rename_i he; rw [hspec] at he; cases he
    · rename_i spec1 hspec1
      have : spec1 = spec := Except.ok.inj (hspec1.symm.trans hspec)
      subst this
      split
      · rename_i he; rw [hDecPar'] at he; cases he
      · rename_i cs1 hcs1
        have : cs1 = constants := Except.ok.inj (hcs1.symm.trans hDecPar')
        subst this
        rw [hrk]; dsimp only [bind, Except.bind]
        dsimp only [r]
        rw [hrt]; dsimp only [bind, Except.bind]
        rw [hpartU]; dsimp only [bind, Except.bind]
        split
        · split
          · simp_all
          · simp_all
          · rename_i l1 t1 hl1 hr1
            have : l1 = l := Except.ok.inj (hl1.symm.trans hleft)
            have : t1 = t := Except.ok.inj (hr1.symm.trans hright)
            subst this; subst ‹l1 = l›
            rfl
        · rename_i hnc; exact absurd hcov' hnc

private def statementOfLogicalFastIO (artifact : Ixon.Env) (limits : Limits)
    (receipt : Artifact.Receipt artifact limits)
    (constants : List (Address × Ixon.Constant))
    (hOrd : AllVerified limits receipt.prepared.records constants)
    (workers : Nat) (phaseLog : Bool) :
    IO (Except Ix.HostAdmission.Error
      { statement : Ix.HostAdmission.Statement //
        Ix.HostAdmission.statementOf artifact limits (.logical receipt) = .ok statement }) := do
  let t0 ← IO.monoMsNow
  match hclosed : Ix.HostAdmission.require (artifact.assumptions.isEmpty = true)
      "host statement: external artifact assumptions are unsupported" with
  | .error e => return .error e
  | .ok ⟨closed⟩ =>
    let mainCheck : Except Ix.HostAdmission.Error (PLift (∀ m, artifact.main = some m → (m.hash.size == 64) = true)) :=
      match hm : artifact.main with
      | none => .ok ⟨fun _ h => nomatch h⟩
      | some m =>
        if h64 : (m.hash.size == 64) = true then
          .ok ⟨fun m' h => by cases h; exact h64⟩
        else
          .error (.identity "host statement: main address width is not 64 bytes")
    match mainCheck with
    | .error e => return .error e
    | .ok ⟨hmw⟩ =>
      let specTask := runPar workers fun _ => Ix.SpecDigest.specDigest
      let hasTier := constants.any fun (_, c) => isTierInfo c.info
      let addresses := receipt.prepared.records.map (·.1)
      let rootTask := runPar workers fun _ => merkleRootPar workers addresses.toArray
      match hall : Ix.HostAdmission.unique addresses with
      | .error e => return .error e
      | .ok all =>
        match hmem : Ix.HostAdmission.require (Ix.HostAdmission.MainMember artifact.main addresses)
            "host statement: main is not an actual input record" with
        | .error e => return .error e
        | .ok ⟨member⟩ =>
          have hDecPar : Artifact.decodeRecordsPar limits receipt.prepared.records = .ok constants :=
            (Artifact.decodeRecordsPar_eq limits receipt.prepared.records).trans hOrd.decodeRecords_ok
          have hKeys : constants.map (·.1) = addresses := hOrd.keys_eq
          match hroot : rootTask.get with
          | .error e => return .error (.encoding e)
          | .ok none => return .error (.identity "host statement: no content root for an empty input")
          | .ok (some root) =>
            have rootEq : Ix.HostAdmission.Merkle.root addresses.toArray = .ok (some root) := by
              rw [runPar_get, merkleRootPar_eq] at hroot; exact hroot
            match hspec : specTask.get with
            | .error e => return .error (.encoding e)
            | .ok spec =>
              have specEq : Ix.SpecDigest.specDigest = .ok spec := by
                rw [runPar_get] at hspec; exact hspec
              if htier : hasTier = false then
                let stmt : Ix.HostAdmission.Statement := {
                  kind := .logical, hostSpecDigest := spec
                  bindingHash := receipt.prepared.binding.address
                  contentRoot := root, main := artifact.main
                }
                have hStmt : Ix.HostAdmission.statementOf artifact limits (.logical receipt) = .ok stmt :=
                  componentsOf_logical_ok artifact limits receipt constants all root spec
                    closed hall hmw member rootEq specEq hDecPar hKeys htier
                if phaseLog then
                  IO.eprintln s!"[whole-fast] statementOf (logical) {(← IO.monoMsNow) - t0}ms"
                return .ok ⟨stmt, hStmt⟩
              else
                return .error (.identity "host statement: logical mode has tier input")

private def statementOfTieredFastIO (artifact : Ixon.Env) (limits : Limits)
    (receipt : Artifact.TierReceipt artifact limits)
    (constants : List (Address × Ixon.Constant))
    (hOrd : AllVerified limits receipt.prepared.records constants)
    (parts? : Option { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
      pt = partitionTier constants })
    (workers : Nat) (phaseLog : Bool) :
    IO (Except Ix.HostAdmission.Error
      { statement : Ix.HostAdmission.Statement //
        Ix.HostAdmission.statementOf artifact limits (.tiered receipt) = .ok statement }) := do
  let t0 ← IO.monoMsNow
  match hclosed : Ix.HostAdmission.require (artifact.assumptions.isEmpty = true)
      "host statement: external artifact assumptions are unsupported" with
  | .error e => return .error e
  | .ok ⟨closed⟩ =>
    let mainCheck : Except Ix.HostAdmission.Error (PLift (∀ m, artifact.main = some m → (m.hash.size == 64) = true)) :=
      match hm : artifact.main with
      | none => .ok ⟨fun _ h => nomatch h⟩
      | some m =>
        if h64 : (m.hash.size == 64) = true then
          .ok ⟨fun m' h => by cases h; exact h64⟩
        else
          .error (.identity "host statement: main address width is not 64 bytes")
    match mainCheck with
    | .error e => return .error e
    | .ok ⟨hmw⟩ =>
      let specTask := runPar workers fun _ => Ix.SpecDigest.specDigest
      let hasTier := constants.any fun (_, c) => isTierInfo c.info
      let addresses := receipt.prepared.records.map (·.1)
      let rootTask := runPar workers fun _ => merkleRootPar workers addresses.toArray
      match hall : Ix.HostAdmission.unique addresses with
      | .error e => return .error e
      | .ok all =>
        match hmem : Ix.HostAdmission.require (Ix.HostAdmission.MainMember artifact.main addresses)
            "host statement: main is not an actual input record" with
        | .error e => return .error e
        | .ok ⟨member⟩ =>
          have hDecPar : Artifact.decodeRecordsPar limits receipt.prepared.records = .ok constants :=
            (Artifact.decodeRecordsPar_eq limits receipt.prepared.records).trans hOrd.decodeRecords_ok
          have hKeys : constants.map (·.1) = addresses := hOrd.keys_eq
          match hreqTier : Ix.HostAdmission.require (hasTier = true)
              "host statement: tier mode has no tier input" with
          | .error e => return .error e
          | .ok ⟨tierProof⟩ =>
            let ⟨parts, hPartsEq⟩ : { pt // pt = partitionTier constants } :=
              match parts? with
              | some pt => pt
              | none => ⟨partitionTier constants, rfl⟩
            let logical := parts.1.map (·.1)
            let typed := parts.2.map fun (_, a, _) => a
            let leftTask := runPar workers fun _ => merkleRootPar workers logical.toArray
            let rightTask := runPar workers fun _ => merkleRootPar workers typed
            match hpartU : Ix.HostAdmission.unique (logical ++ typed.toList) with
            | .error e => return .error e
            | .ok partition =>
              if hcov : (partition.size == all.size && addresses.all partition.contains) = true then
                match hroot : rootTask.get with
                | .error e => return .error (.encoding e)
                | .ok none => return .error (.identity "host statement: no content root for an empty input")
                | .ok (some root) =>
                  have rootEq : Ix.HostAdmission.Merkle.root addresses.toArray = .ok (some root) := by
                    rw [runPar_get, merkleRootPar_eq] at hroot; exact hroot
                  match hspec : specTask.get with
                  | .error e => return .error (.encoding e)
                  | .ok spec =>
                    have specEq : Ix.SpecDigest.specDigest = .ok spec := by
                      rw [runPar_get] at hspec; exact hspec
                    match hleft : leftTask.get, hright : rightTask.get with
                    | .error e, _ | _, .error e => return .error (.encoding e)
                    | .ok l, .ok t =>
                      have leftEq : Ix.HostAdmission.Merkle.root logical.toArray = .ok l := by
                        rw [runPar_get, merkleRootPar_eq] at hleft; exact hleft
                      have rightEq : Ix.HostAdmission.Merkle.root typed = .ok t := by
                        rw [runPar_get, merkleRootPar_eq] at hright; exact hright
                      let stmt : Ix.HostAdmission.Statement := {
                        kind := .tiered l t, hostSpecDigest := spec
                        bindingHash := receipt.prepared.binding.address
                        contentRoot := root, main := artifact.main
                      }
                      have hStmt : Ix.HostAdmission.statementOf artifact limits (.tiered receipt) = .ok stmt :=
                        componentsOf_tiered_ok artifact limits receipt constants all partition root spec l t
                          closed hall hmw member rootEq specEq hDecPar hKeys tierProof
                          (hPartsEq ▸ hpartU) hcov (hPartsEq ▸ leftEq) (hPartsEq ▸ rightEq)
                      if phaseLog then
                        IO.eprintln s!"[whole-fast] statementOf (tiered) {(← IO.monoMsNow) - t0}ms"
                      return .ok ⟨stmt, hStmt⟩
              else
                return .error (.identity "host statement: partition does not cover the complete input")

/-- Compute `Ix.HostAdmission.statementOf` with ZERO re-decoding of records (reusing
`hOrd.decodeRecords_ok` and `hOrd.keys_eq`) and parallel `Merkle.root` tasks,
returning an erased proof of exact equality with `Ix.HostAdmission.statementOf`. -/
def statementOfFastIO (artifact : Ixon.Env) (limits : Limits)
    (run : Ix.HostAdmission.Run artifact limits)
    (constants : List (Address × Ixon.Constant))
    (hOrd : AllVerified limits run.prepared.records constants)
    (parts? : Option { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
      pt = partitionTier constants } := none)
    (workers : Nat := 1) (phaseLog : Bool := false) :
    IO (Except Ix.HostAdmission.Error
      { statement : Ix.HostAdmission.Statement //
        Ix.HostAdmission.statementOf artifact limits run = .ok statement }) :=
  match run, hOrd with
  | .logical receipt, hOrd => statementOfLogicalFastIO artifact limits receipt constants hOrd workers phaseLog
  | .tiered receipt, hOrd => statementOfTieredFastIO artifact limits receipt constants hOrd parts? workers phaseLog

/-- Result of single-pass certified whole-artifact admission: the exact same
`Ix.HostAdmission.Checked statement artifact limits` as `HostAdmission.certify`,
plus the precomputed tier notice `(axioms, main?)` in `< 1 ms`. -/
structure CertifyFastResult (artifact : Ixon.Env) (limits : Limits) where
  statement : Ix.HostAdmission.Statement
  checked : Ix.HostAdmission.Checked statement artifact limits
  tierAxioms : Array Address
  tierMain : Option Address
  logicalFe : Option (FEnv .anon) := none
  keepItems : Array KeepItem := #[]

/-- Compute `(tierAxioms, tierMain)` directly from `partitionTier`'s tier array
in `< 1 ms` without re-decoding the entire `.ixe`! -/
def tierNoticeOfPartition (main? : Option Address)
    (tier : Array (Nat × Address × Ixon.Constant)) : Array Address × Option Address := Id.run do
  let mut axioms : Array Address := #[]
  let mut tierMain : Option Address := none
  for (_, a, c) in tier do
    if let .axio _ := c.info then axioms := axioms.push a
    if main? == some a then tierMain := some a
  return (axioms.qsort (compare · · == .lt), tierMain)

private def uniqueArrStep (seen : Std.HashSet Address) (addresses : Array Address) (i : Nat) :
    Except Ix.HostAdmission.Error (Std.HashSet Address) :=
  if h : i < addresses.size then
    let address := addresses[i]
    if address.hash.size == 64 then
      if seen.contains address then .error (.identity "host statement: duplicate prepared address")
      else uniqueArrStep (seen.insert address) addresses (i + 1)
    else .error (.identity "host statement: prepared address width is not 64 bytes")
  else .ok seen
termination_by addresses.size - i

private theorem uniqueArrStep_eq (addresses : Array Address) (i : Nat) (seen : Std.HashSet Address) :
    uniqueArrStep seen addresses i =
      forIn (addresses.toList.drop i) seen (fun (address : Address) s =>
        if (address.hash.size == 64) = true then
          if s.contains address then throw (.identity "host statement: duplicate prepared address")
          else pure (ForInStep.yield (s.insert address))
        else throw (.identity "host statement: prepared address width is not 64 bytes")) := by
  unfold uniqueArrStep
  by_cases h : i < addresses.size
  · simp only [h, ↓reduceDIte]
    have hdrop : addresses.toList.drop i = addresses[i] :: addresses.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using h)]; rfl
    rw [hdrop, List.forIn_cons]
    by_cases h64 : (addresses[i].hash.size == 64) = true
    · simp only [h64, ↓reduceIte]
      by_cases hc : seen.contains addresses[i] = true
      · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        exact uniqueArrStep_eq addresses (i + 1) (seen.insert addresses[i])
    · simp [h64, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp only [h, ↓reduceDIte]
    have hnil : addresses.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hnil, List.forIn_nil]; rfl
termination_by addresses.size - i

private theorem unique_forIn_eq (xs : List Address) :
    Ix.HostAdmission.unique xs =
      forIn xs {} (fun (address : Address) s =>
        if (address.hash.size == 64) = true then
          if s.contains address then throw (.identity "host statement: duplicate prepared address")
          else pure (ForInStep.yield (s.insert address))
        else throw (.identity "host statement: prepared address width is not 64 bytes")) := by
  have hStep : ∀ (ys : List Address) (s : Std.HashSet Address),
      forIn ys s (fun (address : Address) __s =>
        if (address.hash.size == 64) = true then
          if __s.contains address = true then
            (throw (.identity "host statement: duplicate prepared address") : Except Ix.HostAdmission.Error PUnit) >>=
              fun _ => pure (ForInStep.yield (__s.insert address))
          else pure (ForInStep.yield (__s.insert address))
        else
          (throw (.identity "host statement: prepared address width is not 64 bytes") : Except Ix.HostAdmission.Error PUnit) >>=
            fun _ =>
              if __s.contains address = true then
                (throw (.identity "host statement: duplicate prepared address") : Except Ix.HostAdmission.Error PUnit) >>=
                  fun _ => pure (ForInStep.yield (__s.insert address))
              else pure (ForInStep.yield (__s.insert address))) =
      forIn ys s (fun (address : Address) s =>
        if (address.hash.size == 64) = true then
          if s.contains address then throw (.identity "host statement: duplicate prepared address")
          else pure (ForInStep.yield (s.insert address))
        else throw (.identity "host statement: prepared address width is not 64 bytes")) := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons y rest ih =>
      intro s
      simp only [List.forIn_cons]
      by_cases h64 : (y.hash.size == 64) = true
      · simp only [h64, ↓reduceIte]
        by_cases hc : s.contains y = true
        · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
          exact ih (s.insert y)
      · simp [h64, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  unfold Ix.HostAdmission.unique
  have h1 := hStep xs {}
  dsimp only [bind, Except.bind, pure, Except.pure] at h1 ⊢
  rw [h1]
  have hId : ∀ {ε α : Type} (x : Except ε α),
      (match x with | Except.error err => Except.error err | Except.ok v => Except.ok v) = x :=
    fun x => by cases x <;> rfl
  exact hId _

private def uniqueArr (addresses : Array Address) : Except Ix.HostAdmission.Error (Std.HashSet Address) :=
  uniqueArrStep {} addresses 0

private theorem uniqueArr_eq (addresses : Array Address) :
    uniqueArr addresses = Ix.HostAdmission.unique addresses.toList := by
  unfold uniqueArr
  rw [uniqueArrStep_eq, List.drop_zero, unique_forIn_eq]

private def uniqueTwoArr (a b : Array Address) : Except Ix.HostAdmission.Error (Std.HashSet Address) :=
  match uniqueArrStep {} a 0 with
  | .error e => .error e
  | .ok s1 => uniqueArrStep s1 b 0

private theorem uniqueTwoArr_eq (a b : Array Address) :
    uniqueTwoArr a b = Ix.HostAdmission.unique (a.toList ++ b.toList) := by
  let step : Address → Std.HashSet Address →
      Except Ix.HostAdmission.Error (ForInStep (Std.HashSet Address)) :=
    fun address s =>
      if (address.hash.size == 64) = true then
        if s.contains address then throw (Ix.HostAdmission.Error.identity "host statement: duplicate prepared address")
        else pure (ForInStep.yield (s.insert address))
      else throw (Ix.HostAdmission.Error.identity "host statement: prepared address width is not 64 bytes")
  have hApp : ∀ (xs ys : List Address) (s : Std.HashSet Address),
      (match forIn xs s step with
        | Except.error e => Except.error e
        | Except.ok s1 => forIn ys s1 step) =
      forIn (xs ++ ys) s step := by
    intro xs
    induction xs with
    | nil => intro ys s; simp [List.forIn_nil, pure, Except.pure]
    | cons x rest ih =>
      intro ys s
      simp only [List.cons_append, List.forIn_cons]
      dsimp only [step]
      by_cases h64 : (x.hash.size == 64) = true
      · simp only [h64, ↓reduceIte]
        by_cases hc : s.contains x = true
        · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
          exact ih ys (s.insert x)
      · simp [h64, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  unfold uniqueTwoArr
  rw [uniqueArrStep_eq a 0 {}, List.drop_zero, unique_forIn_eq, ← hApp a.toList b.toList {}]
  cases forIn a.toList {} step with
  | error e => rfl
  | ok s1 => dsimp only; rw [uniqueArrStep_eq b 0 s1, List.drop_zero]

private theorem unique_mem_iff_contains {xs : List Address} {s : Std.HashSet Address}
    (h : Ix.HostAdmission.unique xs = .ok s) (a : Address) :
    a ∈ xs ↔ s.contains a = true := by
  have hStep : ∀ (ys : List Address) (acc out : Std.HashSet Address),
      forIn ys acc (fun (address : Address) st =>
        if (address.hash.size == 64) = true then
          if st.contains address then throw (Ix.HostAdmission.Error.identity "host statement: duplicate prepared address")
          else pure (ForInStep.yield (st.insert address))
        else throw (Ix.HostAdmission.Error.identity "host statement: prepared address width is not 64 bytes")) =
        (Except.ok out : Except Ix.HostAdmission.Error (Std.HashSet Address)) →
      (out.contains a = true ↔ acc.contains a = true ∨ a ∈ ys) := by
    intro ys
    induction ys with
    | nil =>
      intro acc out hout
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hout
      subst hout; simp
    | cons y rest ih =>
      intro acc out hout
      simp only [List.forIn_cons] at hout
      by_cases h64 : (y.hash.size == 64) = true
      · simp only [h64, ↓reduceIte] at hout
        by_cases hc : acc.contains y = true
        · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hout
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hout
          rw [ih (acc.insert y) out hout, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
          constructor
          · rintro ((rfl | ha) | hr)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl ha
            · exact Or.inr (Or.inr hr)
          · rintro (ha | (rfl | hr))
            · exact Or.inl (Or.inr ha)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr hr
      · simp [h64, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hout
  rw [unique_forIn_eq] at h
  have hiff := hStep xs {} s h
  simpa using hiff.symm

/-- Precomputed statement Merkle roots, uniqueness checks, and partition coverage
spawned BEFORE Phase A over flat `Array Address`es (ZERO 200k-cons-cell list
allocation or `markPersistent`, and ZERO 104k serial `HashSet` probes after Phase B!),
so `statementOf` joins in `< 1 ms` after `checkTieredFastIO`/`checkLogicalFastIO`. -/
private structure TieredStmtPre (addresses : List Address)
    (logical : List Address) (typed : Array Address) where
  allTask : Task (Except Ix.HostAdmission.Error (Std.HashSet Address))
  hAll : allTask.get = Ix.HostAdmission.unique addresses
  partCovTask : Task (Except Ix.HostAdmission.Error (Std.HashSet Address × Bool))
  hPart : partCovTask.get =
    (Ix.HostAdmission.unique (logical ++ typed.toList)).map fun p => (p, addresses.all p.contains)
  rootTask : Task (Except String (Option Address))
  hRoot : rootTask.get = Ix.HostAdmission.Merkle.root addresses.toArray
  leftTask : Task (Except String (Option Address))
  hLeft : leftTask.get = Ix.HostAdmission.Merkle.root logical.toArray
  rightTask : Task (Except String (Option Address))
  hRight : rightTask.get = Ix.HostAdmission.Merkle.root typed
  specTask : Task (Except String Address)
  hSpec : specTask.get = Ix.SpecDigest.specDigest

private def spawnTieredStmtPreArr (addrsArr logicalArr typed : Array Address)
    (workers : Nat) : TieredStmtPre addrsArr.toList logicalArr.toList typed :=
  let mWorkers := Nat.min 2 (Nat.max 1 (workers / 8))
  let allTask := runPar workers fun _ => uniqueArr addrsArr
  let partCovTask := runPar workers fun _ =>
    match uniqueTwoArr logicalArr typed with
    | .error e => .error e
    | .ok p => .ok (p, addrsArr.all p.contains)
  let rootTask := runPar workers fun _ => merkleRootPar mWorkers addrsArr
  let leftTask := runPar workers fun _ => merkleRootPar mWorkers logicalArr
  let rightTask := runPar workers fun _ => merkleRootPar mWorkers typed
  let specTask := runPar workers fun _ => Ix.SpecDigest.specDigest
  { allTask, hAll := (runPar_get workers _).trans (uniqueArr_eq addrsArr)
    partCovTask
    hPart := (runPar_get workers _).trans (by
      rw [uniqueTwoArr_eq]
      cases Ix.HostAdmission.unique (logicalArr.toList ++ typed.toList) with
      | error e => rfl
      | ok p =>
        dsimp only [Except.map]
        congr 2
        rw [← Array.all_toList])
    rootTask, hRoot := (runPar_get workers _).trans (merkleRootPar_eq mWorkers _)
    leftTask, hLeft := (runPar_get workers _).trans (merkleRootPar_eq mWorkers _)
    rightTask, hRight := (runPar_get workers _).trans (merkleRootPar_eq mWorkers _)
    specTask, hSpec := runPar_get workers _ }

private def statementOfTieredPreIO (artifact : Ixon.Env) (limits : Limits)
    (receipt : Artifact.TierReceipt artifact limits)
    (constants : List (Address × Ixon.Constant))
    (hOrd : AllVerified limits receipt.prepared.records constants)
    (pt : { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
      pt = partitionTier constants })
    (pre : TieredStmtPre (receipt.prepared.records.map (·.1))
      (pt.1.1.map (·.1)) (pt.1.2.map fun (_, a, _) => a))
    (phaseLog : Bool) :
    IO (Except Ix.HostAdmission.Error
      ({ statement : Ix.HostAdmission.Statement //
        Ix.HostAdmission.statementOf artifact limits (.tiered receipt) = .ok statement } × Array KeepItem)) := do
  let t0 ← IO.monoMsNow
  match hclosed : Ix.HostAdmission.require (artifact.assumptions.isEmpty = true)
      "host statement: external artifact assumptions are unsupported" with
  | .error e => return .error e
  | .ok ⟨closed⟩ =>
    let mainCheck : Except Ix.HostAdmission.Error (PLift (∀ m, artifact.main = some m → (m.hash.size == 64) = true)) :=
      match hm : artifact.main with
      | none => .ok ⟨fun _ h => nomatch h⟩
      | some m =>
        if h64 : (m.hash.size == 64) = true then
          .ok ⟨fun m' h => by cases h; exact h64⟩
        else
          .error (.identity "host statement: main address width is not 64 bytes")
    match mainCheck with
    | .error e => return .error e
    | .ok ⟨hmw⟩ =>
      let hasTier := constants.any fun (_, c) => isTierInfo c.info
      match hallT : pre.allTask.get with
      | .error e => return .error e
      | .ok all =>
        have hall : Ix.HostAdmission.unique (receipt.prepared.records.map (·.1)) = .ok all :=
          pre.hAll.symm.trans hallT
        let mainMemCheck : Except Ix.HostAdmission.Error
            (PLift (Ix.HostAdmission.MainMember artifact.main (receipt.prepared.records.map (·.1)))) :=
          match hm : artifact.main with
          | none => .ok ⟨trivial⟩
          | some m =>
            if hIn : all.contains m = true then
              .ok ⟨(unique_mem_iff_contains hall m).mpr hIn⟩
            else
              .error (.identity "host statement: main is not an actual input record")
        match mainMemCheck with
        | .error e => return .error e
        | .ok ⟨member⟩ =>
          have hDecPar : Artifact.decodeRecordsPar limits receipt.prepared.records = .ok constants :=
            (Artifact.decodeRecordsPar_eq limits receipt.prepared.records).trans hOrd.decodeRecords_ok
          have hKeys : constants.map (·.1) = receipt.prepared.records.map (·.1) := hOrd.keys_eq
          match hreqTier : Ix.HostAdmission.require (hasTier = true)
              "host statement: tier mode has no tier input" with
          | .error e => return .error e
          | .ok ⟨tierProof⟩ =>
            match hpartT : pre.partCovTask.get with
            | .error e => return .error e
            | .ok (partition, covAll) =>
              have hPartMap : (Ix.HostAdmission.unique
                  ((pt.1.1.map (·.1)) ++ (pt.1.2.map fun (_, a, _) => a).toList)).map
                  (fun p => (p, (receipt.prepared.records.map (·.1)).all p.contains)) =
                  .ok (partition, covAll) := pre.hPart.symm.trans hpartT
              have hPartPair : Ix.HostAdmission.unique
                  ((pt.1.1.map (·.1)) ++ (pt.1.2.map fun (_, a, _) => a).toList) = .ok partition ∧
                  covAll = (receipt.prepared.records.map (·.1)).all partition.contains := by
                cases hu : Ix.HostAdmission.unique
                    ((pt.1.1.map (·.1)) ++ (pt.1.2.map fun (_, a, _) => a).toList) with
                | error e => rw [hu] at hPartMap; cases hPartMap
                | ok p =>
                  rw [hu] at hPartMap
                  simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hPartMap
                  rcases hPartMap with ⟨rfl, hCov⟩
                  exact ⟨rfl, hCov.symm⟩
              have hpartU := hPartPair.1
              have hCovEq := hPartPair.2
              if hcov0 : (partition.size == all.size && covAll) = true then
                have hcov : (partition.size == all.size &&
                    (receipt.prepared.records.map (·.1)).all partition.contains) = true :=
                  hCovEq ▸ hcov0
                match hrootT : pre.rootTask.get with
                | .error e => return .error (.encoding e)
                | .ok none => return .error (.identity "host statement: no content root for an empty input")
                | .ok (some root) =>
                  have rootEq : Ix.HostAdmission.Merkle.root (receipt.prepared.records.map (·.1)).toArray = .ok (some root) :=
                    pre.hRoot.symm.trans hrootT
                  match hspecT : pre.specTask.get with
                  | .error e => return .error (.encoding e)
                  | .ok spec =>
                    have specEq : Ix.SpecDigest.specDigest = .ok spec :=
                      pre.hSpec.symm.trans hspecT
                    match hleftT : pre.leftTask.get, hrightT : pre.rightTask.get with
                    | .error e, _ | _, .error e => return .error (.encoding e)
                    | .ok l, .ok t =>
                      have leftEq : Ix.HostAdmission.Merkle.root (pt.1.1.map (·.1)).toArray = .ok l :=
                        pre.hLeft.symm.trans hleftT
                      have rightEq : Ix.HostAdmission.Merkle.root (pt.1.2.map fun (_, a, _) => a) = .ok t :=
                        pre.hRight.symm.trans hrightT
                      let stmt : Ix.HostAdmission.Statement := {
                        kind := .tiered l t, hostSpecDigest := spec
                        bindingHash := receipt.prepared.binding.address
                        contentRoot := root, main := artifact.main
                      }
                      have hStmt : Ix.HostAdmission.statementOf artifact limits (.tiered receipt) = .ok stmt :=
                        componentsOf_tiered_ok artifact limits receipt constants all partition root spec l t
                          closed hall hmw member rootEq specEq hDecPar hKeys tierProof
                          (pt.2 ▸ hpartU) hcov (pt.2 ▸ leftEq) (pt.2 ▸ rightEq)
                      if phaseLog then
                        IO.eprintln s!"[whole-fast] statementOf (tiered, pre-spawned) {(← IO.monoMsNow) - t0}ms"
                      let keepStmt : Array KeepItem :=
                        if all.size > 4096 then #[.addrSet all, .addrSet partition] else #[]
                      return .ok (⟨stmt, hStmt⟩, keepStmt)
              else
                return .error (.identity "host statement: partition does not cover the complete input")

/-- Single-pass IO counterpart of `Ix.HostAdmission.certify`, reusing pre-verified
constant/blob caches (`vcMap`, `vbMap`) and executing `readStream` once in parallel,
Wave-Parallel Phase A + `markPersistent` + Reverse-Guided Phase B, parallel
`checkTierParIO`, and pre-spawned zero-wait `statementOf`. -/
def certifyFastIO (artifact : Ixon.Env) (limits : Limits)
    (pins : RolePins := .committed)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (vbMap : Std.HashMap Address VerifiedBlob)
    (workers : Nat := limits.workers.getD 32)
    (persist : Bool := workers > 1)
    (phaseLog : Bool := false)
    (preSorted? : Option (PreSortedEnv artifact) := none)
    (litMasks? : Option (PreLitMasks limits vcMap) := none) :
    IO (Except Ix.HostAdmission.Error (CertifyFastResult artifact limits)) := do
  let tC0 ← IO.monoMsNow
  unless artifact.assumptions.isEmpty do
    return .error (.identity "host statement: external artifact assumptions are unsupported")
  match ← prepareRecordsFastIO artifact limits vcMap vbMap workers persist phaseLog preSorted? litMasks? with
  | .error e => return .error (.preparation e)
  | .ok fp =>
    let tMP0 ← IO.monoMsNow
    if phaseLog then
      IO.eprintln s!"[whole-fast]   after prepareRecordsFastIO: total={tMP0 - tC0}ms"
    -- Mark only the small shared tables (`table`, `pre`, `blobs`, `hints`) persistent
    -- here (~0.5ms) instead of walking 104k cons cells + pairs + ByteArrays in `p.records`.
    -- `fp.orderArr` is already persistent from `prepareRecordsFastCore`.
    if persist && workers > 1 then
      let p := fp.input.prepared
      markPersistentAny p.table
      markPersistentAny p.pre
      markPersistentAny p.blobs
      markPersistentAny p.hints
    if fp.input.hasTier then
      -- Pre-spawn statement Merkle & uniqueness tasks over flat `Array Address`es
      -- (`fp.orderArr`, `logicalArr`, `typedPre`) so ZERO 200k-cons-cell lists are
      -- allocated or walked by `markPersistent`!
      let ptPre : { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
          pt = partitionTier fp.input.constants } := ⟨partitionTier fp.input.constants, rfl⟩
      let addrsArr := fp.orderArr
      let logicalArr : Array Address := ptPre.1.1.foldl (fun acc p => acc.push p.1)
        (Array.emptyWithCapacity ptPre.1.1.length)
      have hLogicalArr : logicalArr.toList = ptPre.1.1.map Prod.fst := by
        have hF : ∀ (xs : List (Address × Ixon.Constant)) (acc : Array Address),
            (xs.foldl (fun a p => a.push p.1) acc).toList = acc.toList ++ xs.map Prod.fst := by
          intro xs; induction xs with
          | nil => intro _; simp
          | cons x rest ih => intro acc; simp only [List.foldl_cons, List.map_cons]; rw [ih]; simp
        simp [logicalArr]
      let typedPre := ptPre.1.2.map fun (_, a, _) => a
      if persist && workers > 1 then
        markPersistentAny logicalArr
        markPersistentAny typedPre
      if phaseLog then
        IO.eprintln s!"[whole-fast] markP(prep)+ptPre={(← IO.monoMsNow) - tMP0}ms"
      let (tieredRes, stmtPre) ←
        if workers > 1 then do
          let stmtPreRef : IO.Ref (Option (TieredStmtPre addrsArr.toList logicalArr.toList typedPre)) ← IO.mkRef none
          let onBeforePhaseA : IO Unit := do
            let sp ← IO.lazyPure fun _ => spawnTieredStmtPreArr addrsArr logicalArr typedPre workers
            stmtPreRef.set (some sp)
          let joinStmtPre : IO Unit := do
            if let some stmtPre ← stmtPreRef.get then
              let _ := stmtPre.allTask.get
              let _ := stmtPre.partCovTask.get
              let _ := stmtPre.rootTask.get
              let _ := stmtPre.leftTask.get
              let _ := stmtPre.rightTask.get
              let _ := stmtPre.specTask.get
              pure ()
          match ← checkTieredFastCoreIO artifact limits fp pins workers persist phaseLog (some ptPre) onBeforePhaseA with
          | .error e =>
            joinStmtPre
            return .error (.tiered e)
          | .ok res =>
            let stmtPre ← match ← stmtPreRef.get with
              | some sp => pure sp
              | none => pure (spawnTieredStmtPreArr addrsArr logicalArr typedPre workers)
            pure (res, stmtPre)
        else do
          -- On 1T (`workers ≤ 1`), run `checkTieredFastCoreIO` then `spawnTieredStmtPreArr` inline
          -- with ZERO `IO.mkRef`/`IO.Ref.set` so Lean never calls `lean_mark_mt`.
          match ← checkTieredFastCoreIO artifact limits fp pins workers persist phaseLog (some ptPre) with
          | .error e => return .error (.tiered e)
          | .ok res =>
            let stmtPre := spawnTieredStmtPreArr addrsArr logicalArr typedPre 1
            pure (res, stmtPre)
      let ((⟨receipt, hPrepEq⟩, _pt, logicalFe), tierKeep) := tieredRes
      let tAfterTiered ← IO.monoMsNow
      if phaseLog then
        IO.eprintln s!"[whole-fast]   after checkTieredFastIO: elapsed={tAfterTiered - tC0}ms"
      have hOrd' : AllVerified limits receipt.prepared.records fp.input.constants :=
        hPrepEq ▸ fp.hOrd
      have hPreEq : addrsArr.toList = receipt.prepared.records.map (·.1) :=
        fp.hOrderArr.trans (congrArg (fun p => p.records.map (·.1)) hPrepEq.symm)
      let stmtPre' : TieredStmtPre (receipt.prepared.records.map (·.1))
          (ptPre.1.1.map (·.1)) (ptPre.1.2.map fun (_, a, _) => a) :=
        hPreEq ▸ hLogicalArr ▸ stmtPre
      match ← statementOfTieredPreIO artifact limits receipt fp.input.constants hOrd'
          ptPre stmtPre' phaseLog with
      | .error e =>
        let _ := stmtPre.allTask.get
        let _ := stmtPre.partCovTask.get
        let _ := stmtPre.rootTask.get
        let _ := stmtPre.leftTask.get
        let _ := stmtPre.rightTask.get
        let _ := stmtPre.specTask.get
        return .error e
      | .ok (⟨statement, hStmt⟩, stmtKeep) =>
        let (tierAxioms, tierMain) := tierNoticeOfPartition artifact.main ptPre.1.2
        let keepAll : Array KeepItem :=
          let base := fp.keepItems ++ tierKeep ++ stmtKeep
          if fp.input.constants.length > 4096 then
            if persist && workers > 1 then
              base ++ #[.prepared fp.input, .constList ptPre.1.1, .tierArr ptPre.1.2, .fenv logicalFe]
            else
              base ++ #[.prepared fp.input, .constList ptPre.1.1, .tierArr ptPre.1.2,
                        .addrs logicalArr, .addrs typedPre, .fenv logicalFe]
          else base
        if phaseLog then
          IO.eprintln s!"[whole-fast]   certifyFastIO pre-return: elapsed={(← IO.monoMsNow) - tC0}ms"
        return .ok { statement, checked := ⟨.tiered receipt, hStmt⟩, tierAxioms, tierMain,
                     logicalFe := some logicalFe, keepItems := keepAll }
    else
      match ← checkLogicalFastCoreIO artifact limits fp pins workers persist phaseLog with
      | .error e =>
        return .error (.preparation e)
      | .ok ((⟨receipt, hPrepEq⟩, logicalFe), logKeep) =>
        have hOrd' : AllVerified limits (Ix.HostAdmission.Run.logical receipt).prepared.records fp.input.constants := by
          dsimp only [Ix.HostAdmission.Run.prepared]; rw [hPrepEq]; exact fp.hOrd
        match ← statementOfFastIO artifact limits (.logical receipt) fp.input.constants hOrd'
            none workers phaseLog with
        | .error e =>
          return .error e
        | .ok ⟨statement, hStmt⟩ =>
          let keepAll : Array KeepItem :=
            let base := fp.keepItems ++ logKeep
            if fp.input.constants.length > 4096 then
              if persist && workers > 1 then base ++ #[.fenv logicalFe]
              else base ++ #[.prepared fp.input, .fenv logicalFe]
            else base
          return .ok { statement, checked := ⟨.logical receipt, hStmt⟩, tierAxioms := #[], tierMain := none,
                       logicalFe := some logicalFe, keepItems := keepAll }

end Ix.KernelCheck.WholeFast
