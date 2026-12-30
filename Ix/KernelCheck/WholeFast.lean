module

public import Ix.HostAdmission
public import Ix.KernelCheck.Stream
import Ix.KernelCheck.PhaseAPar
import IxCK.Kernel.Verify.Cached.KnotCongr
import all Init.Util
import all IxCK.Ixon.Types.Kinds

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

private initialize keepAliveRef : IO.Ref (Array (BaseIO Unit)) ← IO.mkRef #[]

private def keepAlive {α : Type} (x : α) : BaseIO Unit := do
  let r ← IO.mkRef x
  keepAliveRef.modify (·.push (do let _ ← r.get; pure ()))

@[inline] private def shouldKeepAlive (persist : Bool) (n : Nat) : Bool :=
  persist || n > 4096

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
        (∀ e ∈ acc, vcMap[e.1]?.map (·.const) = some e.2) →
        matchVerifiedRangeBack limits vcMap arr lo hi k acc = some cs →
        AllVerified limits ((arr.toList.drop lo).take (hi - lo)) cs ∧
          ∀ e ∈ cs, vcMap[e.1]?.map (·.const) = some e.2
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
          · simp [hget]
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
          ∀ e ∈ cs, vcMap[e.1]?.map (·.const) = some e.2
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
      AllVerified limits arr.toList cs ∧ ∀ e ∈ cs, vcMap[e.1]?.map (·.const) = some e.2 } :=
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

/-- Direct array-indexed check that every `a ∈ order` matches its `VerifiedConst`
raw bytes in `vcMap` (overlaps `Artifact.materializeOrderPar`, eliminating `match2`
and serial `chunksOfList`!). -/
private def checkOrderVcRange (limits : Limits) (artifact : Ixon.Env)
    (vcMap : Std.HashMap Address (VerifiedConst limits)) (order : Array Address)
    (lo hi : Nat) : Bool :=
  if hlt : lo < hi then
    if h : lo < order.size then
      let a := order[lo]
      match artifact.consts[a]?, vcMap[a]? with
      | some lc, some v =>
        if (a == v.addr) && byteArrayEqPtr v.raw lc.rawBytes then
          checkOrderVcRange limits artifact vcMap order (lo + 1) hi
        else false
      | _, _ => false
    else true
  else true
termination_by hi - lo

private theorem checkOrderVcRange_sound (limits : Limits) (artifact : Ixon.Env)
    (vcMap : Std.HashMap Address (VerifiedConst limits)) (order : Array Address)
    (lo hi : Nat) (h : checkOrderVcRange limits artifact vcMap order lo hi = true) :
    ∀ (i : Nat) (hi' : i < order.size), lo ≤ i → i < hi →
      ∃ lc v, artifact.consts[order[i]]? = some lc ∧ vcMap[order[i]]? = some v ∧
        order[i] = v.addr ∧ v.raw = lc.rawBytes := by
  unfold checkOrderVcRange at h
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceDIte] at h
    by_cases hsz : lo < order.size
    · simp only [hsz, ↓reduceDIte] at h
      cases hlc : artifact.consts[order[lo]]? with
      | none => simp [hlc] at h
      | some lc =>
        cases hv : vcMap[order[lo]]? with
        | none => simp [hlc, hv] at h
        | some v =>
          simp only [hlc, hv] at h
          by_cases hcond : ((order[lo] == v.addr) && byteArrayEqPtr v.raw lc.rawBytes) = true
          · simp only [hcond, ↓reduceIte] at h
            intro i hi' hloi hihi
            by_cases heq : i = lo
            · subst heq
              simp only [Bool.and_eq_true] at hcond
              exact ⟨lc, v, hlc, hv, eq_of_beq hcond.1, byteArray_eq_of_eqPtr hcond.2⟩
            · exact checkOrderVcRange_sound limits artifact vcMap order (lo + 1) hi h i hi' (by omega) hihi
          · simp [hcond] at h
    · intro i hi' hloi _; omega
  · intro i _ hloi hihi; omega
termination_by hi - lo

private def checkOrderVcPar (workers : Nat) (limits : Limits) (artifact : Ixon.Env)
    (vcMap : Std.HashMap Address (VerifiedConst limits)) (order : Array Address) : Bool :=
  if workers ≤ 1 || order.size ≤ 512 then
    checkOrderVcRange limits artifact vcMap order 0 order.size
  else
    let chunk := Nat.max 256 ((order.size + workers - 1) / workers)
    let tasks := (rangesOf (chunk - 1) order.size 0).map fun (lo, hi) =>
      Task.spawn fun _ => checkOrderVcRange limits artifact vcMap order lo hi
    tasks.all Task.get

private theorem rangesOf_covers (step n lo : Nat) :
    ∀ i, lo ≤ i → i < n → ∃ p ∈ rangesOf step n lo, p.1 ≤ i ∧ i < p.2 := by
  unfold rangesOf
  by_cases hlt : lo < n
  · simp only [hlt, ↓reduceIte]
    intro i hloi hin
    by_cases h1 : i < Nat.min n (lo + step + 1)
    · exact ⟨(lo, Nat.min n (lo + step + 1)), List.mem_cons_self .., hloi, h1⟩
    · rcases rangesOf_covers step n (Nat.min n (lo + step + 1)) i (by omega) hin with ⟨p, hp, h1', h2'⟩
      exact ⟨p, List.mem_cons_of_mem _ hp, h1', h2'⟩
  · intro i hloi hin; omega
termination_by n - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

private theorem checkOrderVcPar_sound (workers : Nat) (limits : Limits) (artifact : Ixon.Env)
    (vcMap : Std.HashMap Address (VerifiedConst limits)) (order : Array Address)
    (h : checkOrderVcPar workers limits artifact vcMap order = true) :
    ∀ a ∈ order.toList, ∃ lc v, artifact.consts[a]? = some lc ∧ vcMap[a]? = some v ∧
      a = v.addr ∧ v.raw = lc.rawBytes := by
  have hRangeMem : ∀ (rs : List (Nat × Nat)),
      (∀ i < order.size, ∃ p ∈ rs, p.1 ≤ i ∧ i < p.2) →
      (rs.map fun (lo, hi) => Task.spawn fun _ => checkOrderVcRange limits artifact vcMap order lo hi).all Task.get = true →
      ∀ a ∈ order.toList, ∃ lc v, artifact.consts[a]? = some lc ∧ vcMap[a]? = some v ∧
        a = v.addr ∧ v.raw = lc.rawBytes := by
    intro rs hCov hall a ha
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨i, hi, rfl⟩
    have hi' : i < order.size := by simpa using hi
    rcases hCov i hi' with ⟨⟨lo, hiR⟩, hmem, hlo, hhi⟩
    rw [List.all_eq_true] at hall
    have ht : (Task.spawn fun _ => checkOrderVcRange limits artifact vcMap order lo hiR).get = true :=
      hall _ (List.mem_map.mpr ⟨(lo, hiR), hmem, rfl⟩)
    exact checkOrderVcRange_sound limits artifact vcMap order lo hiR ht i hi' hlo hhi
  unfold checkOrderVcPar at h
  split at h
  · intro a ha
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨i, hi, rfl⟩
    have hi' : i < order.size := by simpa using hi
    exact checkOrderVcRange_sound limits artifact vcMap order 0 order.size h i hi' (Nat.zero_le _) hi'
  · exact hRangeMem _ (fun i hi => rangesOf_covers _ order.size 0 i (Nat.zero_le _) hi) h

private theorem allVerified_of_checkOrderVc {limits : Limits} {artifact : Ixon.Env}
    {vcMap : Std.HashMap Address (VerifiedConst limits)}
    {ordered : List (Address × ByteArray)} {decoded : List (Address × Ixon.Constant)}
    (hlen : ordered.length = decoded.length)
    (hmat : ∀ (i : Nat) (hi : i < ordered.length) (hi' : i < decoded.length),
      ordered[i].1 = decoded[i].1 ∧
      vcMap[decoded[i].1]?.map (·.const) = some decoded[i].2 ∧
      artifact.consts[ordered[i].1]?.map (·.rawBytes) = some ordered[i].2)
    (hVc : ∀ (i : Nat) (hi : i < ordered.length),
      ∃ lc v, artifact.consts[ordered[i].1]? = some lc ∧ vcMap[ordered[i].1]? = some v ∧
        ordered[i].1 = v.addr ∧ v.raw = lc.rawBytes) :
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
      obtain ⟨hpq, hvcC, hrawC⟩ := h0
      rcases p with ⟨a, b⟩; rcases q with ⟨a', c⟩
      dsimp only at hpq hvcC hrawC
      subst hpq
      have hv0 := hVc 0 (Nat.zero_lt_succ _)
      dsimp only [List.getElem_cons_zero] at hv0
      rcases hv0 with ⟨lc, v, hlc, hv, hAddr, hRaw⟩
      rw [hlc] at hrawC; simp only [Option.map_some, Option.some.injEq] at hrawC
      rw [hv] at hvcC; simp only [Option.map_some, Option.some.injEq] at hvcC
      subst hrawC; subst hvcC
      refine .cons (hAddr ▸ hRaw ▸ v.hAuth) (hRaw ▸ v.hScan) (hRaw ▸ v.hDec) v.hExp ?_
      exact ih (Nat.succ.inj hlen)
        (fun i hi hi' => hmat (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi'))
        (fun i hi => hVc (i + 1) (Nat.succ_lt_succ hi))

private theorem verified_ordered_eq {limits : Limits}
    {vcMap : Std.HashMap Address (VerifiedConst limits)}
    {ordered : Records} {decoded decoded' : List (Address × Ixon.Constant)}
    (hMat : ordered.length = decoded.length ∧
      ∀ (i : Nat) (hi : i < ordered.length) (hi' : i < decoded.length),
        ordered[i].1 = decoded[i].1 ∧ vcMap[decoded[i].1]?.map (·.const) = some decoded[i].2)
    (hVer : AllVerified limits ordered decoded')
    (hIn' : ∀ e ∈ decoded', vcMap[e.1]?.map (·.const) = some e.2) :
    decoded' = decoded := by
  have hlen : decoded'.length = decoded.length := hVer.length_eq.trans hMat.1
  refine List.ext_getElem hlen fun i hi' hi => ?_
  have ho : i < ordered.length := hMat.1 ▸ hi
  have hkeys := hVer.keys_eq
  have hk1 : decoded'[i].1 = ordered[i].1 := by
    have := congrArg (fun l => l[i]?) hkeys
    simp [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem ho] at this
    exact this
  have ⟨hk2, hp2⟩ := hMat.2 i ho hi
  have hfst : decoded'[i].1 = decoded[i].1 := hk1.trans hk2
  have hp1 : vcMap[decoded'[i].1]?.map (·.const) = some decoded'[i].2 :=
    hIn' decoded'[i] (List.getElem_mem hi')
  rw [hfst] at hp1
  have hsnd : decoded'[i].2 = decoded[i].2 := Option.some.inj (hp1.symm.trans hp2)
  exact Prod.ext hfst hsnd

private def checkOrderedRawGo (limits : Limits) (vcMap : Std.HashMap Address (VerifiedConst limits)) :
    List (Address × ByteArray) → Bool
  | [] => true
  | (a, b) :: rest =>
    match vcMap[a]? with
    | some v =>
      if (a == v.addr) && byteArrayEqPtr v.raw b then
        checkOrderedRawGo limits vcMap rest
      else false
    | none => false

private theorem checkOrderedRawGo_append (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits)) :
    ∀ (l₁ l₂ : List (Address × ByteArray)),
      checkOrderedRawGo limits vcMap (l₁ ++ l₂) =
        (checkOrderedRawGo limits vcMap l₁ && checkOrderedRawGo limits vcMap l₂)
  | [], _ => by simp [checkOrderedRawGo]
  | (a, b) :: rest, l₂ => by
    simp only [List.cons_append, checkOrderedRawGo]
    cases vcMap[a]? with
    | none => simp
    | some v =>
      by_cases h : ((a == v.addr) && byteArrayEqPtr v.raw b) = true
      · simp only [h, ↓reduceIte]; exact checkOrderedRawGo_append limits vcMap rest l₂
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.false_and]

private theorem checkOrderedRawGo_flatten (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits)) :
    ∀ (cs : List (List (Address × ByteArray))),
      cs.all (checkOrderedRawGo limits vcMap) = checkOrderedRawGo limits vcMap cs.flatten
  | [] => rfl
  | c :: rest => by
    rw [List.all_cons, List.flatten_cons, checkOrderedRawGo_append, checkOrderedRawGo_flatten limits vcMap rest]

private def checkOrderedRawPar (limits : Limits) (vcMap : Std.HashMap Address (VerifiedConst limits))
    (workers : Nat) (xs : List (Address × ByteArray)) : Bool :=
  if workers ≤ 1 || xs.length ≤ 512 then
    checkOrderedRawGo limits vcMap xs
  else
    let chunk := Nat.max 256 ((xs.length + workers - 1) / workers)
    let tasks := (chunksOfList (chunk - 1) xs).map fun c =>
      Task.spawn fun _ => checkOrderedRawGo limits vcMap c
    tasks.all Task.get

private theorem checkOrderedRawPar_eq (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits)) (workers : Nat)
    (xs : List (Address × ByteArray)) :
    checkOrderedRawPar limits vcMap workers xs = checkOrderedRawGo limits vcMap xs := by
  unfold checkOrderedRawPar
  split
  · rfl
  · rw [List.all_map]
    have hf : (Task.get ∘ fun c => Task.spawn fun _ => checkOrderedRawGo limits vcMap c) =
        checkOrderedRawGo limits vcMap := by
      funext c; rfl
    rw [hf, checkOrderedRawGo_flatten, chunksOfList_flatten]

private theorem allVerified_of_checkOrderedRaw {limits : Limits}
    {vcMap : Std.HashMap Address (VerifiedConst limits)} :
    ∀ {ordered : List (Address × ByteArray)} {decoded : List (Address × Ixon.Constant)},
      checkOrderedRawGo limits vcMap ordered = true →
      ordered.length = decoded.length →
      (∀ (i : Nat) (hi : i < ordered.length) (hi' : i < decoded.length),
        ordered[i].1 = decoded[i].1 ∧ vcMap[decoded[i].1]?.map (·.const) = some decoded[i].2) →
      AllVerified limits ordered decoded
  | [], [], _, _, _ => .nil
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | (a, b) :: restO, (a', c) :: restD, hchk, hlen, hmat => by
    have h0 := hmat 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    dsimp only [List.getElem_cons_zero] at h0
    obtain ⟨haa, hvc⟩ := h0
    subst haa
    unfold checkOrderedRawGo at hchk
    cases hget : vcMap[a]? with
    | none => rw [hget] at hchk; cases hchk
    | some v =>
      rw [hget] at hchk hvc
      simp only [Option.map_some, Option.some.injEq] at hvc
      subst hvc
      by_cases hcond : ((a == v.addr) && byteArrayEqPtr v.raw b) = true
      · simp only [hcond, ↓reduceIte] at hchk
        simp only [Bool.and_eq_true] at hcond
        have hAddr : a = v.addr := eq_of_beq hcond.1
        have hRaw : v.raw = b := byteArray_eq_of_eqPtr hcond.2
        refine .cons (hAddr ▸ hRaw ▸ v.hAuth) (hRaw ▸ v.hScan) (hRaw ▸ v.hDec) v.hExp ?_
        refine allVerified_of_checkOrderedRaw hchk (Nat.succ.inj hlen) fun i hi hi' => ?_
        exact hmat (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk

/-! ## Parallel `readRecordsParIO` Proved Equal to `Ix.Kernel.Reader.readRecords` -/

/-- A pre-read record carrying an erased proof that `readRecord cx st a c = r`
for every reader state `st`, or a pre-decoded `.defn` awaiting only
state-dependent `lowerDefinition` (`st.heights` / `projRewrite`), or `.fallback`. -/
inductive PreReadEntry (cx : Ctx .anon) (a : Address) (c : Ixon.Constant) where
  | ready (r : Except ReadError (Read .anon)) (hEq : ∀ st, readRecord cx st a c = r)
  | defn (cv : CVal .anon) (value : CExpr .anon) (kind : Ix.DefKind) (safety : Ix.DefinitionSafety)
      (hEq : ∀ st, readRecord cx st a c =
        (do
          let (decl, rw) ← lowerDefinition (cx.hint (.member a 0)) st (st.heights.getD · 0)
            cv value kind safety
          pure { decls := #[decl], projRewrites := if rw then 1 else 0 }))
  | fallback

private theorem readRecord_defn_st_irrel (cx : Ctx .anon) (a : Address) (c : Ixon.Constant)
    (d : Ixon.Definition) (hc : c.info = .defn d)
    (hStateless : ∀ name typ val,
      cx.memberKey (.member a 0) = .ok name →
      (MemberReader.mk' cx c id (fun i => if i == 0 then some (cx.memberKey (.member a 0)) else none)).read d.typ = .ok typ →
      (MemberReader.mk' cx c id (fun i => if i == 0 then some (cx.memberKey (.member a 0)) else none)).read d.value = .ok val →
      needsState (cx.hint (.member a 0)) val d.kind = false) :
    ∀ st, readRecord cx st a c = readRecord cx {} a c := by
  intro st
  unfold readRecord
  rw [hc]
  dsimp only
  unfold readDefinition
  generalize hmr : MemberReader.mk' cx c id (fun i => if i == 0 then some (cx.memberKey (.member a 0)) else none) = mr
  cases hname : cx.memberKey (.member a 0) with
  | error e => rfl
  | ok name =>
    cases htyp : mr.read d.typ with
    | error e => rfl
    | ok typ =>
      cases hval : mr.read d.value with
      | error e => rfl
      | ok val =>
        have hns := hStateless name typ val hname (hmr ▸ htyp) (hmr ▸ hval)
        simp only [bind, Except.bind]
        rw [lowerDefinition_stateless (cx.hint (.member a 0)) st {}
          (st.heights.getD · 0) (({} : State .anon).heights.getD · 0)
          ⟨name, List.range d.lvls.toNat, typ⟩ val d.kind d.safety hns]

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
      (∀ e, strExpr = some e → ∃ s, strOfBlob cx.blob a = .ok s ∧ e = .lit (.strVal s))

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
      refine ⟨?_, ?_⟩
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

private def levelsArrOpt (univs : @& Array CLevel) (us : @& Array UInt64)
    (i : Nat) (acc : List CLevel) : Option (List CLevel) :=
  match i with
  | 0 => some acc
  | i' + 1 =>
    if h : i' < us.size then
      let idx := us[i'].toNat
      if hu : idx < univs.size then
        levelsArrOpt univs us i' (univs[idx] :: acc)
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
      obtain ⟨pfx, hmap, hls⟩ := ih (Nat.le_of_lt hlt) _ ls h
      have htake : us.toList.take (i' + 1) = us.toList.take i' ++ [us[i']] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hlt)]; rfl
      have hLvl : ecx.level us[i'] = .ok ecx.univs[us[i'].toNat] := by
        unfold ECx.level; rw [Array.getElem?_eq_getElem hu]; rfl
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

/-- Zero-`Except`-allocation `.anon` expression converter using `errExprSentinel`
(`.fvar 0 (.bvar 0)`) to report errors with a single 1-byte tag check. -/
private def convExprOpt (univs : @& Array CLevel) (sorts : @& Array (CExpr .anon))
    (refs : @& Array RefEntryOpt) (self0 : @& Option (CName .anon))
    (tbl : @& Array (CExpr .anon)) : (@& Ixon.Expr) → CExpr .anon
  | .var i => Ix.Kernel.Expr.mkBvar i.toNat
  | .sort i =>
    let idx := i.toNat
    if h : idx < sorts.size then sorts[idx] else errExprSentinel
  | .ref i us =>
    let idx := i.toNat
    if h : idx < refs.size then
      match refs[idx] with
      | .idConst k nullary =>
        let n := us.size
        if _h0 : n = 0 then nullary
        else if _h1 : n = 1 then
          let ui := (us[0]'(by omega)).toNat
          if hu : ui < univs.size then .const k (internLevel1 univs[ui])
          else errExprSentinel
        else if _h2 : n = 2 then
          let ui1 := (us[0]'(by omega)).toNat
          if hu1 : ui1 < univs.size then
            let ui2 := (us[1]'(by omega)).toNat
            if hu2 : ui2 < univs.size then .const k (internLevel2 univs[ui1] univs[ui2])
            else errExprSentinel
          else errExprSentinel
        else
          match levelsArrOpt univs us n [] with
          | some ls => .const k ls
          | none => errExprSentinel
      | .roleConst k nullary u0 uZ =>
        let n := us.size
        if _h0 : n = 0 then nullary
        else if _h1 : n = 1 then
          let ui := (us[0]'(by omega)).toNat
          if hu : ui < univs.size then
            match univs[ui] with
            | .param 0 => match u0 with | some e => e | none => .const k lvlListParam0
            | .zero => match uZ with | some e => e | none => .const k lvlListZero
            | l => .const k (internLevel1 l)
          else errExprSentinel
        else if _h2 : n = 2 then
          let ui1 := (us[0]'(by omega)).toNat
          if hu1 : ui1 < univs.size then
            let ui2 := (us[1]'(by omega)).toNat
            if hu2 : ui2 < univs.size then .const k (internLevel2 univs[ui1] univs[ui2])
            else errExprSentinel
          else errExprSentinel
        else
          match levelsArrOpt univs us n [] with
          | some ls => .const k ls
          | none => errExprSentinel
      | .blob _ _ => errExprSentinel
    else errExprSentinel
  | .recur i us =>
    if i == 0 then
      match self0 with
      | none => errExprSentinel
      | some k =>
        let n := us.size
        if _h0 : n = 0 then internNullaryConst k
        else if _h1 : n = 1 then
          let ui := (us[0]'(by omega)).toNat
          if hu : ui < univs.size then
            match univs[ui] with
            | .param 0 => match internUnary0Role? k with | some e => e | none => .const k lvlListParam0
            | .zero => match internUnaryZRole? k with | some e => e | none => .const k lvlListZero
            | l => .const k (internLevel1 l)
          else errExprSentinel
        else if _h2 : n = 2 then
          let ui1 := (us[0]'(by omega)).toNat
          if hu1 : ui1 < univs.size then
            let ui2 := (us[1]'(by omega)).toNat
            if hu2 : ui2 < univs.size then .const k (internLevel2 univs[ui1] univs[ui2])
            else errExprSentinel
          else errExprSentinel
        else
          match levelsArrOpt univs us n [] with
          | some ls => .const k ls
          | none => errExprSentinel
    else errExprSentinel
  | .prj i field v =>
    let idx := i.toNat
    if h : idx < refs.size then
      match refs[idx] with
      | .idConst k _ | .roleConst k _ _ _ =>
        let v' := convExprOpt univs sorts refs self0 tbl v
        if isErrExprSentinel v' then errExprSentinel else .proj k field.toNat v'
      | .blob _ _ => errExprSentinel
    else errExprSentinel
  | .str i =>
    let idx := i.toNat
    if h : idx < refs.size then
      match refs[idx] with
      | .blob _ (some e) => e
      | _ => errExprSentinel
    else errExprSentinel
  | .nat i =>
    let idx := i.toNat
    if h : idx < refs.size then
      match refs[idx] with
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
    let idx := i.toNat
    if h : idx < tbl.size then tbl[idx] else errExprSentinel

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
  | var i => intro _; rfl
  | sort i =>
    intro hne
    unfold convExprOpt at hne ⊢
    dsimp only at hne ⊢
    by_cases hi : i.toNat < sorts.size
    · simp only [hi, ↓reduceDIte] at hne ⊢
      have hu : i.toNat < ecx.univs.size := hSorts.1 ▸ hi
      rw [hSorts.2 i.toNat hi hu]
      unfold convExpr ECx.level
      rw [Array.getElem?_eq_getElem hu]; rfl
    · simp only [hi, ↓reduceDIte] at hne; cases hne
  | ref i us =>
    intro hne
    unfold convExprOpt at hne ⊢
    dsimp only at hne ⊢
    by_cases hi : i.toNat < refs.size
    · simp only [hi, ↓reduceDIte] at hne ⊢
      have hr : i.toNat < ecx.src.refs.size := hRefs.1 ▸ hi
      have hSound := hRefs.2 i.toNat hi hr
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
            by_cases hu : (us[0]'(by omega)).toNat < ecx.univs.size
            · simp only [hu, ↓reduceDIte]
              rw [ecx_levels_of_n1 ecx us h1 (hu := hu), internLevel1_eq_local]
            · simp only [hu, ↓reduceDIte] at hne; cases hne
          · simp only [h1, ↓reduceDIte] at hne ⊢
            by_cases h2 : us.size = 2
            · simp only [h2, ↓reduceDIte] at hne ⊢
              by_cases hu1 : (us[0]'(by omega)).toNat < ecx.univs.size
              · simp only [hu1, ↓reduceDIte] at hne ⊢
                by_cases hu2 : (us[1]'(by omega)).toNat < ecx.univs.size
                · simp only [hu2, ↓reduceDIte]
                  rw [ecx_levels_of_n2 ecx us h2 (hu1 := hu1) (hu2 := hu2), internLevel2_eq_local]
                · simp only [hu2, ↓reduceDIte] at hne; cases hne
              · simp only [hu1, ↓reduceDIte] at hne; cases hne
            · simp only [h2, ↓reduceDIte] at hne ⊢
              cases hls : levelsArrOpt ecx.univs us us.size [] with
              | none => rw [hls] at hne; cases hne
              | some ls => rw [levelsArrOpt_full_sound ecx us ls hls]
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
            by_cases hu : (us[0]'(by omega)).toNat < ecx.univs.size
            · simp only [hu, ↓reduceDIte]
              rw [ecx_levels_of_n1 ecx us h1 (hu := hu)]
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
            by_cases h2 : us.size = 2
            · simp only [h2, ↓reduceDIte] at hne ⊢
              by_cases hu1 : (us[0]'(by omega)).toNat < ecx.univs.size
              · simp only [hu1, ↓reduceDIte] at hne ⊢
                by_cases hu2 : (us[1]'(by omega)).toNat < ecx.univs.size
                · simp only [hu2, ↓reduceDIte]
                  rw [ecx_levels_of_n2 ecx us h2 (hu1 := hu1) (hu2 := hu2), internLevel2_eq_local]
                · simp only [hu2, ↓reduceDIte] at hne; cases hne
              · simp only [hu1, ↓reduceDIte] at hne; cases hne
            · simp only [h2, ↓reduceDIte] at hne ⊢
              cases hls : levelsArrOpt ecx.univs us us.size [] with
              | none => rw [hls] at hne; cases hne
              | some ls => rw [levelsArrOpt_full_sound ecx us ls hls]
    · simp only [hi, ↓reduceDIte] at hne; cases hne
  | recur i us =>
    intro hne
    unfold convExprOpt at hne ⊢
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
            by_cases hu : (us[0]'(by omega)).toNat < ecx.univs.size
            · simp only [hu, ↓reduceDIte]
              rw [ecx_levels_of_n1 ecx us h1 (hu := hu)]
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
            by_cases h2 : us.size = 2
            · simp only [h2, ↓reduceDIte] at hne ⊢
              by_cases hu1 : (us[0]'(by omega)).toNat < ecx.univs.size
              · simp only [hu1, ↓reduceDIte] at hne ⊢
                by_cases hu2 : (us[1]'(by omega)).toNat < ecx.univs.size
                · simp only [hu2, ↓reduceDIte]
                  rw [ecx_levels_of_n2 ecx us h2 (hu1 := hu1) (hu2 := hu2), internLevel2_eq_local]
                · simp only [hu2, ↓reduceDIte] at hne; cases hne
              · simp only [hu1, ↓reduceDIte] at hne; cases hne
            · simp only [h2, ↓reduceDIte] at hne ⊢
              cases hls : levelsArrOpt ecx.univs us us.size [] with
              | none => rw [hls] at hne; cases hne
              | some ls => rw [levelsArrOpt_full_sound ecx us ls hls]
    · have hi0F : (i == 0) = false := Bool.eq_false_iff.mpr hi0
      simp only [hi0F, Bool.false_eq_true, ↓reduceIte] at hne; cases hne
  | prj i field v ih =>
    intro hne
    unfold convExprOpt at hne ⊢
    dsimp only at hne ⊢
    by_cases hi : i.toNat < refs.size
    · simp only [hi, ↓reduceDIte] at hne ⊢
      have hr : i.toNat < ecx.src.refs.size := hRefs.1 ▸ hi
      have hSound := hRefs.2 i.toNat hi hr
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
    dsimp only at hne ⊢
    by_cases hi : i.toNat < refs.size
    · simp only [hi, ↓reduceDIte] at hne ⊢
      have hr : i.toNat < ecx.src.refs.size := hRefs.1 ▸ hi
      have hSound := hRefs.2 i.toNat hi hr
      cases hre : refs[i.toNat] with
      | idConst _ _ | roleConst _ _ _ _ => simp only [hre] at hne; cases hne
      | blob natE strE =>
        rw [hre] at hSound; simp only [hre] at hne ⊢
        cases strE with
        | none => cases hne
        | some e =>
          obtain ⟨s, hStr, rfl⟩ := hSound.2 e rfl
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
    dsimp only at hne ⊢
    by_cases hi : i.toNat < refs.size
    · simp only [hi, ↓reduceDIte] at hne ⊢
      have hr : i.toNat < ecx.src.refs.size := hRefs.1 ▸ hi
      have hSound := hRefs.2 i.toNat hi hr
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
    dsimp only at hne ⊢
    by_cases hi : i.toNat < tblOpt.size
    · simp only [hi, ↓reduceDIte] at hne ⊢
      have hi2 : i.toNat < tblSpec.size := hTbl.1 ▸ hi
      unfold convExpr
      rw [Array.getElem?_eq_getElem hi2]
      exact hTbl.2 i.toNat hi hi2 hne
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

/-- Fast zero-`Except`-allocation `.anon` record reader for `.defn`/`.axio`/`.quot`,
falling back to `readRecordWith` on error/sentinel or other record kinds. -/
private def readRecordFastAnon (cx : Ctx .anon) (lits : LitCache cx.blob)
    (ic : InternCache .anon) (st : State .anon) (owner : Address) (c : Ixon.Constant) :
    ReadM (Read .anon) :=
  match c.info with
  | .defn d =>
    match cx.memberKey (.member owner 0) with
    | .error e => .error e
    | .ok name =>
      let univs := c.univs.map (convUniv id)
      let sorts := univs.map (internSort (md := .anon))
      let refs := c.refs.map (mkRefEntryOpt cx lits)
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
          match lowerDefinition (cx.hint (.member owner 0)) st (st.heights.getD · 0)
              ⟨name, internLevelParams d.lvls.toNat, typ⟩ val d.kind d.safety with
          | .ok (decl, rw) => .ok { decls := #[decl], projRewrites := if rw then 1 else 0 }
          | .error e => .error e
  | .axio a =>
    if a.isUnsafe then declined "unsafe axiom"
    else
      match cx.memberKey (.member owner 0) with
      | .error e => .error e
      | .ok name =>
        let univs := c.univs.map (convUniv id)
        let sorts := univs.map (internSort (md := .anon))
        let refs := c.refs.map (mkRefEntryOpt cx lits)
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
      let refs := c.refs.map (mkRefEntryOpt cx lits)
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
    (ic : InternCache .anon) (st : State .anon) (owner : Address) (c : Ixon.Constant) :
    readRecordFastAnon cx lits ic st owner c = readRecord cx st owner c := by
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
      have hRefs : (c.refs.map (mkRefEntryOpt cx lits)).size = ecx.src.refs.size ∧
          ∀ (i : Nat) (h1 : i < (c.refs.map (mkRefEntryOpt cx lits)).size) (h2 : i < ecx.src.refs.size),
            (c.refs.map (mkRefEntryOpt cx lits))[i].Sound ecx.cx ecx.src.refs[i] :=
        ⟨by simp [ecx], fun i _ h2 => by simp [ecx, mkRefEntryOpt_sound]⟩
      have hSelf0 : ∀ k, some name = some k → ecx.self 0 = some (.ok k) := by
        intro k hk; cases hk; dsimp only [ecx, selfSpec]; rw [hkey]; rfl
      have hEmptyTbl : TblOptMatch (Array.emptyWithCapacity c.sharing.size) #[] :=
        ⟨rfl, fun _ h1 _ => nomatch h1⟩
      have hTbl := mkSharingTblOptGo_sound ecx _ _ (some name) hSorts hRefs hSelf0 0
        (Array.emptyWithCapacity c.sharing.size) #[] hEmptyTbl
      rw [List.drop_zero, ← memberReader_mk'_tbl_foldl cx c id selfSpec] at hTbl
      cases hTypErr : isErrExprSentinel (convExprOpt (c.univs.map (convUniv id))
          ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
          (c.refs.map (mkRefEntryOpt cx lits)) (some name)
          (mkSharingTblOptGo (c.univs.map (convUniv id))
            ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
            (c.refs.map (mkRefEntryOpt cx lits)) (some name) c.sharing 0
            (Array.emptyWithCapacity c.sharing.size)) d.typ) with
      | true => simp only [↓reduceIte]; exact readRecordWith_eq cx lits ic st owner c
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hTypOk := convExprOpt_sound ecx _ _ (some name) _ _ hSorts hRefs hSelf0 hTbl d.typ hTypErr
        cases hValErr : isErrExprSentinel (convExprOpt (c.univs.map (convUniv id))
            ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
            (c.refs.map (mkRefEntryOpt cx lits)) (some name)
            (mkSharingTblOptGo (c.univs.map (convUniv id))
              ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
              (c.refs.map (mkRefEntryOpt cx lits)) (some name) c.sharing 0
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
          cases lowerDefinition (cx.hint (.member owner 0)) st (st.heights.getD · 0)
              ⟨name, List.range d.lvls.toNat, _⟩ _ d.kind d.safety <;> rfl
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
        have hRefs : (c.refs.map (mkRefEntryOpt cx lits)).size = ecx.src.refs.size ∧
            ∀ (i : Nat) (h1 : i < (c.refs.map (mkRefEntryOpt cx lits)).size) (h2 : i < ecx.src.refs.size),
              (c.refs.map (mkRefEntryOpt cx lits))[i].Sound ecx.cx ecx.src.refs[i] :=
          ⟨by simp [ecx], fun i _ h2 => by simp [ecx, mkRefEntryOpt_sound]⟩
        have hTbl := mkSharingTblOptGo_sound ecx _ _ none hSorts hRefs (fun _ h => nomatch h) 0
          (Array.emptyWithCapacity c.sharing.size) #[] ⟨rfl, fun _ h1 _ => nomatch h1⟩
        rw [List.drop_zero, ← memberReader_mk'_tbl_foldl cx c id (fun _ => none)] at hTbl
        cases hTypErr : isErrExprSentinel (convExprOpt (c.univs.map (convUniv id))
            ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
            (c.refs.map (mkRefEntryOpt cx lits)) none
            (mkSharingTblOptGo (c.univs.map (convUniv id))
              ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
              (c.refs.map (mkRefEntryOpt cx lits)) none c.sharing 0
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
      have hRefs : (c.refs.map (mkRefEntryOpt cx lits)).size = ecx.src.refs.size ∧
          ∀ (i : Nat) (h1 : i < (c.refs.map (mkRefEntryOpt cx lits)).size) (h2 : i < ecx.src.refs.size),
            (c.refs.map (mkRefEntryOpt cx lits))[i].Sound ecx.cx ecx.src.refs[i] :=
        ⟨by simp [ecx], fun i _ h2 => by simp [ecx, mkRefEntryOpt_sound]⟩
      have hTbl := mkSharingTblOptGo_sound ecx _ _ none hSorts hRefs (fun _ h => nomatch h) 0
        (Array.emptyWithCapacity c.sharing.size) #[] ⟨rfl, fun _ h1 _ => nomatch h1⟩
      rw [List.drop_zero, ← memberReader_mk'_tbl_foldl cx c id (fun _ => none)] at hTbl
      cases hTypErr : isErrExprSentinel (convExprOpt (c.univs.map (convUniv id))
          ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
          (c.refs.map (mkRefEntryOpt cx lits)) none
          (mkSharingTblOptGo (c.univs.map (convUniv id))
            ((c.univs.map (convUniv id)).map (internSort (md := .anon)))
            (c.refs.map (mkRefEntryOpt cx lits)) none c.sharing 0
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
    (ic : InternCache .anon) (st : State .anon) (a : Address) (c : Ixon.Constant) :
    ReadM (Read .anon) :=
  readRecordFastAnon cx lits ic st a c

private theorem readRecordWithAnon_eq (cx : Ctx .anon) (lits : LitCache cx.blob)
    (ic : InternCache .anon) (st : State .anon) (a : Address) (c : Ixon.Constant) :
    readRecordWithAnon cx lits ic st a c = readRecord cx st a c :=
  readRecordFastAnon_eq cx lits ic st a c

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

/-- Pre-read one record in a worker thread against `cx`, `lits`, and `ic`,
returning a `PreReadEntry cx a c` with its erased state-independence proof. -/
def preReadOne (cx : Ctx .anon) (lits : LitCache cx.blob) (ic : InternCache .anon)
    (a : Address) (c : Ixon.Constant) : PreReadEntry cx a c :=
  match hc : c.info with
  | .dPrj _ | .iPrj _ | .rPrj _ | .cPrj _ =>
    .ready (readRecordWithAnon cx lits ic {} a c) fun st => by
      rw [readRecordWithAnon_eq]
      unfold readRecord
      rw [hc]
  | .axio _ =>
    .ready (readRecordWithAnon cx lits ic {} a c) fun st => by
      rw [readRecordWithAnon_eq]
      unfold readRecord
      rw [hc]
  | .quot _ =>
    .ready (readRecordWithAnon cx lits ic {} a c) fun st => by
      rw [readRecordWithAnon_eq]
      unfold readRecord
      rw [hc]
  | .recr _ =>
    .ready (readRecordWithAnon cx lits ic {} a c) fun st => by
      rw [readRecordWithAnon_eq]
      unfold readRecord
      rw [hc]
  | .defn d =>
    match hres : readRecordWithAnon cx lits ic {} a c with
    | .error e =>
      .ready (.error e) fun st => by
        rw [readRecordWithAnon_eq] at hres
        unfold readRecord at hres ⊢
        rw [hc] at hres ⊢
        dsimp only at hres ⊢
        unfold readDefinition at hres ⊢
        generalize MemberReader.mk' cx c id (fun i => if i == 0 then some (cx.memberKey (.member a 0)) else none) = mr at hres ⊢
        cases hname : cx.memberKey (.member a 0) with
        | error e' =>
          simp only [hname] at hres ⊢
          exact hres
        | ok name =>
          simp only [hname] at hres ⊢
          cases htyp : mr.read d.typ with
          | error e' =>
            simp only [htyp] at hres ⊢
            exact hres
          | ok typ =>
            simp only [htyp] at hres ⊢
            cases hval : mr.read d.value with
            | error e' =>
              simp only [hval] at hres ⊢
              exact hres
            | ok val =>
              simp only [hval] at hres ⊢
              unfold lowerDefinition at hres ⊢
              cases hs : safetyDeclineOf d.kind d.safety with
              | some why =>
                simp only [hs, declined, throw, throwThe, MonadExceptOf.throw,
                  bind, Except.bind] at hres ⊢
                exact hres
              | none =>
                simp only [hs, bind, Except.bind, pure, Except.pure] at hres
                cases hres
    | .ok rd =>
      let cvVal? : Option (CVal .anon × CExpr .anon) := match (rd.decls[0]? : Option (CDecl .anon)) with
        | some (.defnDecl cv v _) => some (cv, v)
        | some (.thmDecl cv v) => some (cv, v)
        | some (.opaqueDecl cv v) => some (cv, v)
        | _ => none
      match hcv? : cvVal? with
      | none => .fallback
      | some (cv, v) =>
        if hns : needsState (cx.hint (.member a 0)) v d.kind == false then
          .ready (.ok rd) fun st => by
            have hns' : needsState (cx.hint (.member a 0)) v d.kind = false := eq_of_beq hns
            rw [readRecordWithAnon_eq] at hres
            rw [← hres]
            refine readRecord_defn_st_irrel cx a c d hc (fun name typ val hname htyp hval => ?_) st
            unfold readRecord at hres
            rw [hc] at hres
            dsimp only at hres
            unfold readDefinition at hres
            generalize hmr : MemberReader.mk' cx c id (fun i => if i == 0 then some (cx.memberKey (.member a 0)) else none) = mr at hres
            rw [hmr] at htyp hval
            simp only [hname, htyp, hval, bind, Except.bind] at hres
            unfold lowerDefinition at hres
            rw [projRewrite_empty] at hres
            cases hs : safetyDeclineOf d.kind d.safety with
            | some why => simp [hs, declined, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hres
            | none =>
              simp only [hs, Option.getD_none, pure, Except.pure, Except.ok.injEq] at hres
              subst hres
              cases hd : d.kind with
              | defn =>
                simp only [cvVal?, hd] at hcv?
                cases hcv?
                rw [← hd]; exact hns'
              | thm =>
                simp only [cvVal?, hd] at hcv?
                cases hcv?
                rw [← hd]; exact hns'
              | opaq =>
                simp only [cvVal?, hd] at hcv?
                cases hcv?
                rw [← hd]; exact hns'
        else
          .defn cv v d.kind d.safety fun st => by
            rw [readRecordWithAnon_eq] at hres
            unfold readRecord at hres ⊢
            rw [hc] at hres ⊢
            dsimp only at hres ⊢
            unfold readDefinition at hres ⊢
            generalize MemberReader.mk' cx c id (fun i => if i == 0 then some (cx.memberKey (.member a 0)) else none) = mr at hres ⊢
            cases hname : cx.memberKey (.member a 0) with
            | error e' => simp [hname, bind, Except.bind] at hres
            | ok name =>
              cases htyp : mr.read d.typ with
              | error e' => simp [hname, htyp, bind, Except.bind] at hres
              | ok typ =>
                cases hval : mr.read d.value with
                | error e' => simp [hname, htyp, hval, bind, Except.bind] at hres
                | ok val =>
                  simp only [hname, htyp, hval, bind, Except.bind] at hres ⊢
                  unfold lowerDefinition at hres
                  rw [projRewrite_empty] at hres
                  cases hs : safetyDeclineOf d.kind d.safety with
                  | some why => simp [hs, declined, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hres
                  | none =>
                    simp only [hs, Option.getD_none, pure, Except.pure, Except.ok.injEq] at hres
                    subst hres
                    cases hd : d.kind with
                    | defn =>
                      simp only [cvVal?, hd] at hcv?
                      cases hcv?
                      rfl
                    | thm =>
                      simp only [cvVal?, hd] at hcv?
                      cases hcv?
                      rfl
                    | opaq =>
                      simp only [cvVal?, hd] at hcv?
                      cases hcv?
                      rfl
  | .muts ms =>
    if hInd : ms.any (fun | .indc _ => true | _ => false) then
      match hres : readRecordWithAnon cx lits ic {} a c with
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
      .ready (readRecordWithAnon cx lits ic {} a c) fun st => by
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
    else
      .fallback

private inductive PreReadVal where
  | ready (r : Except ReadError (Read .anon))
  | defn (cv : CVal .anon) (value : CExpr .anon) (kind : Ix.DefKind) (safety : Ix.DefinitionSafety)
  | fallback

private def PreReadVal.Matches (cx : Ctx .anon) (a : Address) (c : Ixon.Constant) : PreReadVal → Prop
  | .ready r => ∀ st, readRecord cx st a c = r
  | .defn cv value kind safety => ∀ st, readRecord cx st a c =
      (do
        let (decl, rw) ← lowerDefinition (cx.hint (.member a 0)) st (st.heights.getD · 0)
          cv value kind safety
        pure { decls := #[decl], projRewrites := if rw then 1 else 0 })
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
  let targetChunks := maxTasks * 8
  let chunkSize := Nat.max 64 (Nat.min 256 ((records.size + targetChunks - 1) / targetChunks))
  let fuel := (records.size + chunkSize - 1) / chunkSize + 2
  let mut tasks := Array.emptyWithCapacity maxTasks
  for _ in [0:maxTasks] do
    let t ← IO.asTask (prio := .dedicated) do
      let tw0 ← IO.monoMsNow
      let arr ← preReadWorkerLoopIO cx ic records chunkSize nextRef persist fuel {} #[]
      if persist then
        markPersistentAny arr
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
and all expression/key reading). Relaxes `keys.address` to `addressOf` so
singletons need not be inserted into `keys.address` (`singletonAt` resolves
them in O(1)). -/
private structure TierCtxEquiv (cx₁ cx₂ : Ctx .anon) : Prop where
  store : cx₁.store = cx₂.store
  blob : cx₁.blob = cx₂.blob
  roles : cx₁.roles = cx₂.roles
  reconstruct : cx₁.reconstruct = cx₂.reconstruct
  byAddress : ∀ (a : Address), cx₁.keys.byAddress[a]? = cx₂.keys.byAddress[a]?
  addressOf : ∀ (r : ConstRef Address), cx₁.addressOf r = cx₂.addressOf r

/-- Full reader-context equivalence allowing different `HashMap` bucket capacities
in `keys.byAddress` and projections-only `keys.address`. -/
private structure CtxEquiv (cx₁ cx₂ : Ctx .anon) : Prop extends TierCtxEquiv cx₁ cx₂ where
  index : cx₁.index = cx₂.index
  hint : cx₁.hint = cx₂.hint

private theorem CtxEquiv.refl (cx : Ctx .anon) : CtxEquiv cx cx :=
  { store := rfl, blob := rfl, roles := rfl, reconstruct := rfl,
    byAddress := fun _ => rfl, addressOf := fun _ => rfl, index := rfl, hint := rfl }

private theorem TierCtxEquiv.keyAt {cx₁ cx₂ : Ctx .anon} (h : TierCtxEquiv cx₁ cx₂) (a : Address) :
    cx₁.keyAt a = cx₂.keyAt a := by
  unfold Ctx.keyAt
  rw [h.byAddress, h.store, h.roles]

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
    | ok a => simp only [h.byAddress]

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
reusable `blobMap`, and an erased `CtxEquiv` proof against `streamContext`. -/
private structure StreamCxResult (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant)) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint) where
  cx : Ctx .anon
  lits : LitCache cx.blob
  blobMap : Std.HashMap Address ByteArray
  hBlobMap : ∀ (a : Address), blobMap[a]? = (blobMapSpec (blobs ++ pre.blobs))[a]?
  hCx : CtxEquiv cx (streamContext Address.admissionHash t pre constants blobs hint)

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

/-- Single-pass range scanner extracting `.muts` (~900), recursor-bearing (~900),
and special (`t.bound ∪ fallback`, ≤ 130) records from `recArr` in `< 0.5 ms`! -/
private def scanAuxRange (bloom : @& ByteArray) (special : @& Std.HashSet Address)
    (recArr : @& Array (Address × Ixon.Constant)) (lo hi : Nat)
    (muts recs spec : Array (Address × Ixon.Constant)) :
    Array (Address × Ixon.Constant) × Array (Address × Ixon.Constant) × Array (Address × Ixon.Constant) :=
  if hlt : lo < hi then
    if h : lo < recArr.size then
      let p := recArr[lo]
      let muts := if isMutsInfo p.2.info then muts.push p else muts
      let recs := if !(recursorMembers p.2).isEmpty then recs.push p else recs
      let spec := if bloomMayContain bloom p.1 && special.contains p.1 then spec.push p else spec
      scanAuxRange bloom special recArr (lo + 1) hi muts recs spec
    else (muts, recs, spec)
  else (muts, recs, spec)
termination_by hi - lo

private theorem scanAuxRange_toList (bloom : ByteArray) (special : Std.HashSet Address)
    (hBloom : ∀ a, special.contains a = true → bloomMayContain bloom a = true)
    (recArr : Array (Address × Ixon.Constant)) (lo hi : Nat)
    (muts recs spec : Array (Address × Ixon.Constant)) :
    let res := scanAuxRange bloom special recArr lo hi muts recs spec
    res.1.toList = muts.toList ++ ((recArr.toList.drop lo).take (hi - lo)).filter (fun p => isMutsInfo p.2.info) ∧
    res.2.1.toList = recs.toList ++ ((recArr.toList.drop lo).take (hi - lo)).filter (fun p => !(recursorMembers p.2).isEmpty) ∧
    res.2.2.toList = spec.toList ++ ((recArr.toList.drop lo).take (hi - lo)).filter (fun p => special.contains p.1) := by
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
      dsimp only at ih ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [ih.1, hdrop, hsub, List.take_succ_cons, List.filter_cons]
        cases isMutsInfo recArr[lo].2.info <;> simp [List.append_assoc]
      · rw [ih.2.1, hdrop, hsub, List.take_succ_cons, List.filter_cons]
        cases (recursorMembers recArr[lo].2).isEmpty <;> simp [List.append_assoc]
      · rw [ih.2.2, hcond, hdrop, hsub, List.take_succ_cons, List.filter_cons]
        cases special.contains recArr[lo].1 <;> simp [List.append_assoc]
    · simp only [h, ↓reduceDIte]
      have hge : recArr.toList.length ≤ lo := by simp; omega
      rw [List.drop_eq_nil_of_le hge, List.take_nil]; simp
  · simp only [hlt, ↓reduceDIte]
    have h0 : hi - lo = 0 := by omega
    rw [h0, List.take_zero]; simp
termination_by hi - lo

private def scanAuxPar (workers : Nat) (bloom : ByteArray) (special : Std.HashSet Address)
    (recArr : Array (Address × Ixon.Constant)) :
    Array (Address × Ixon.Constant) × Array (Address × Ixon.Constant) × Array (Address × Ixon.Constant) :=
  if workers ≤ 1 || recArr.size ≤ 512 then
    scanAuxRange bloom special recArr 0 recArr.size (Array.emptyWithCapacity 1024)
      (Array.emptyWithCapacity 1024) (Array.emptyWithCapacity 160)
  else
    let chunk := Nat.max 1024 ((recArr.size + workers - 1) / workers)
    let tasks := (rangesOf (chunk - 1) recArr.size 0).map fun (lo, hi) =>
      Task.spawn fun _ => scanAuxRange bloom special recArr lo hi #[] #[] #[]
    tasks.foldl (init := (Array.emptyWithCapacity 1024, Array.emptyWithCapacity 1024, Array.emptyWithCapacity 160))
      fun (am, ar, asp) t =>
        let (m, r, sp) := t.get
        (am ++ m, ar ++ r, asp ++ sp)

private theorem scanAuxPar_toList (workers : Nat) (bloom : ByteArray) (special : Std.HashSet Address)
    (hBloom : ∀ a, special.contains a = true → bloomMayContain bloom a = true)
    (recArr : Array (Address × Ixon.Constant)) :
    let res := scanAuxPar workers bloom special recArr
    res.1.toList = recArr.toList.filter (fun p => isMutsInfo p.2.info) ∧
    res.2.1.toList = recArr.toList.filter (fun p => !(recursorMembers p.2).isEmpty) ∧
    res.2.2.toList = recArr.toList.filter (fun p => special.contains p.1) := by
  unfold scanAuxPar
  split
  · have h := scanAuxRange_toList bloom special hBloom recArr 0 recArr.size
      (Array.emptyWithCapacity 1024) (Array.emptyWithCapacity 1024) (Array.emptyWithCapacity 160)
    have hE1 : (Array.emptyWithCapacity 1024 : Array (Address × Ixon.Constant)).toList = [] := rfl
    have hE2 : (Array.emptyWithCapacity 160 : Array (Address × Ixon.Constant)).toList = [] := rfl
    have hTake : (recArr.toList.drop 0).take (recArr.size - 0) = recArr.toList := by
      rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le (by simp)]
    dsimp only at h
    rw [hE1, hE2, List.nil_append, List.nil_append, List.nil_append, hTake] at h
    exact h
  · dsimp only
    have hFold : ∀ (rs : List (Nat × Nat))
        (am ar asp : Array (Address × Ixon.Constant)),
        let res := (rs.map fun (lo, hi) => scanAuxRange bloom special recArr lo hi #[] #[] #[]).foldl
          (init := (am, ar, asp)) fun (a1, a2, a3) (m, r, sp) =>
            (a1 ++ m, a2 ++ r, a3 ++ sp)
        res.1.toList = am.toList ++ (rs.map fun (lo, hi) => ((recArr.toList.drop lo).take (hi - lo)).filter (fun p => isMutsInfo p.2.info)).flatten ∧
        res.2.1.toList = ar.toList ++ (rs.map fun (lo, hi) => ((recArr.toList.drop lo).take (hi - lo)).filter (fun p => !(recursorMembers p.2).isEmpty)).flatten ∧
        res.2.2.toList = asp.toList ++ (rs.map fun (lo, hi) => ((recArr.toList.drop lo).take (hi - lo)).filter (fun p => special.contains p.1)).flatten := by
      intro rs
      induction rs with
      | nil => intro am ar asp; simp
      | cons p rest ih =>
        intro am ar asp
        rcases p with ⟨lo, hi⟩
        dsimp only
        simp only [List.map_cons, List.foldl_cons, List.flatten_cons]
        have hS := scanAuxRange_toList bloom special hBloom recArr lo hi #[] #[] #[]
        have hI := ih (am ++ (scanAuxRange bloom special recArr lo hi #[] #[] #[]).1)
          (ar ++ (scanAuxRange bloom special recArr lo hi #[] #[] #[]).2.1)
          (asp ++ (scanAuxRange bloom special recArr lo hi #[] #[] #[]).2.2)
        dsimp only at hS hI ⊢
        refine ⟨?_, ?_, ?_⟩
        · rw [hI.1, Array.toList_append, hS.1]; simp [List.append_assoc]
        · rw [hI.2.1, Array.toList_append, hS.2.1]; simp [List.append_assoc]
        · rw [hI.2.2, Array.toList_append, hS.2.2]; simp [List.append_assoc]
    have hMapTasks : ∀ (rs : List (Nat × Nat)) (acc : Array (Address × Ixon.Constant) × Array (Address × Ixon.Constant) × Array (Address × Ixon.Constant)),
        (rs.map fun (lo, hi) => Task.spawn fun _ => scanAuxRange bloom special recArr lo hi #[] #[] #[]).foldl
          (init := acc) (fun (a1, a2, a3) t => let (m, r, sp) := t.get; (a1 ++ m, a2 ++ r, a3 ++ sp)) =
        (rs.map fun (lo, hi) => scanAuxRange bloom special recArr lo hi #[] #[] #[]).foldl
          (init := acc) (fun (a1, a2, a3) (m, r, sp) => (a1 ++ m, a2 ++ r, a3 ++ sp)) := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons p rest ih => intro acc; exact ih _
    have hF := hFold (rangesOf (Nat.max 1024 ((recArr.size + workers - 1) / workers) - 1) recArr.size 0)
      (Array.emptyWithCapacity 1024) (Array.emptyWithCapacity 1024) (Array.emptyWithCapacity 160)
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
    have hR := rangesOf_flatten recArr.toList (Nat.max 1024 ((recArr.size + workers - 1) / workers) - 1) recArr.size 0
    have hTake : (recArr.toList.drop 0).take (recArr.size - 0) = recArr.toList := by
      rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le (by simp)]
    rw [hTake] at hR
    refine ⟨?_, ?_, ?_⟩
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
    · rw [hF.2.2, hE2, List.nil_append]
      have : ((rangesOf (Nat.max 1024 ((recArr.size + workers - 1) / workers) - 1) recArr.size 0).map
          fun (lo, hi) => ((recArr.toList.drop lo).take (hi - lo)).filter fun p => special.contains p.1).flatten =
          (((rangesOf (Nat.max 1024 ((recArr.size + workers - 1) / workers) - 1) recArr.size 0).map
          fun (lo, hi) => (recArr.toList.drop lo).take (hi - lo)).map (List.filter fun p => special.contains p.1)).flatten := by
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
  m : Std.HashMap Address Ixon.Constant
  hm : ∀ (a : Address), m[a]? = (recordMap recArr)[a]?
  index : RecIndex
  hIdx : index = buildIndex (fun a => m[a]? <|> ((recordMap fallback)[a]? <|> none))
    (indexedRecords (fun a => m[a]? <|> ((recordMap fallback)[a]? <|> none)) recArr fallback)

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
  fbExtra : Array (Address × Ixon.Constant)
  hRecRecsList : recRecs.toList = recArr.toList.filter (fun p => !(recursorMembers p.2).isEmpty)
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
  let recSpec := scanRes.2.2
  have hScan := scanAuxPar_toList workers specialBloom specialAddrs hSpecBloom recArr
  have hRecMutsList : recMuts.toList = recArr.toList.filter (fun p => isMutsInfo p.2.info) := hScan.1
  have hRecRecsList : recRecs.toList = recArr.toList.filter (fun p => !(recursorMembers p.2).isEmpty) := hScan.2.1
  have hRecSpecList : recSpec.toList = recArr.toList.filter (fun p => specialAddrs.contains p.1) := hScan.2.2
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
  ⟨fm, hfm, mutsMap, mutsStore, roles, recRecs, fbExtra, hRecRecsList, hMutsAgree, hFbEq, hRolesEq, hFbNotInRec⟩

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
    (onStage1 : Unit → α) :
    IO (StreamCxResult t pre constants blobs hint × { x : α // x = onStage1 () }) := do
  let fallback := pre.records ++ pre.evidence
  let maxTasks := Nat.max 1 workers
  if maxTasks == 1 || recArr.size ≤ 256 then
    let extra := onStage1 ()
    let ⟨m, hm⟩ : { x : Std.HashMap Address Ixon.Constant // ∀ (a : Address), x[a]? = (recordMap recArr)[a]? } :=
      match hNodup? with
      | some ⟨hnd⟩ => ⟨recordMapFastNodup recArr, recordMapFastNodup_getElem? recArr hnd⟩
      | none => ⟨recordMapFast recArr, recordMapFast_getElem? recArr⟩
    let fm := recordMapFast fallback
    have hfm : ∀ (a : Address), fm[a]? = (recordMap fallback)[a]? := recordMapFast_getElem? fallback
    let store : Store := fun a => m[a]? <|> (fm[a]? <|> none)
    have hStoreEq : store = fun a => (recordMap recArr)[a]? <|> ((recordMap fallback)[a]? <|> none) :=
      funext fun a => by dsimp only [store]; rw [hm a, hfm a]
    let blobMap := blobMapFast (blobs ++ pre.blobs)
    have hBlobMap : ∀ (a : Address), blobMap[a]? = (blobMapSpec (blobs ++ pre.blobs))[a]? :=
      blobMapFast_getElem? (blobs ++ pre.blobs)
    have hBlobEq : (fun a => blobMap[a]?) = (fun a => (blobMapSpec (blobs ++ pre.blobs))[a]?) :=
      funext hBlobMap
    let lits := buildLitCache (blobMap[·]?) (blobs ++ pre.blobs)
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
    let recRecs := recArr.filter (fun p => !(recursorMembers p.2).isEmpty)
    let index := buildIndex store (indexedRecsOnly store m.contains recRecs fallback)
    have hIdxEq : index = buildIndex store (indexedRecords store recArr fallback) := by
      dsimp only [index, recRecs]
      rw [indexedRecsOnly_eq_filter store (knownSpecOf recArr) hKnown recArr fallback,
          buildIndex_filter_recs]
      rfl
    let ⟨byA, hbyA⟩ : { x : Std.HashMap Address (CName .anon) //
        ∀ (a : Address), x[a]? = (keysByAddressFold store roles (recArr ++ fbExtra))[a]? } :=
      match hNodup? with
      | some ⟨hnd⟩ =>
        have hStMem : ∀ p ∈ recArr.toList, store p.1 = some p.2 := by
          intro p hp; dsimp only [store]
          have hmp : m[p.1]? = some p.2 := by
            rw [hm p.1, ← recordMapFastNodup_getElem? recArr hnd p.1]
            exact recordMapFastNodup_getElem?_of_mem recArr hnd hp
          rw [hmp]; rfl
        ⟨keysByAddressFast store roles recArr fbExtra,
         keysByAddressFast_getElem? store roles recArr fbExtra hnd hStMem⟩
      | none =>
        ⟨keysByAddressFoldPre store roles all,
         fun a => by rw [keysByAddressFoldPre_getElem?, hAllEq]⟩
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
      byAddress_sound := fun a k hk =>
        (keysOf store roles (recArr ++ fbExtra)).byAddress_sound a k
          (by rw [hKf.1, ← hbyA a]; exact hk)
      address_sound := haddrSound.down
    }
    let cx : Ctx .anon := {
      store, blob := (blobMap[·]?), roles, index, hint, reconstruct, keys
    }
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
        byAddress := fun a => by
          dsimp only [cx, keys]
          rw [hbyA a, ← hKf.1, hFbEq]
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
    return (⟨cx, lits, blobMap, hBlobMap, hCx⟩, ⟨extra, rfl⟩)
  else
    match hNodup? with
    | some ⟨hnd⟩ =>
      -- Fast single-stage parallel path (`hNodup` available):
      -- Pre-scan (~0.5 ms) extracts `.muts` (~900), recursors (~900), and
      -- `t.bound ∪ fallback` (≤ 130) so `m+buildIndex`, `byAddress`,
      -- projections-only `address`, `blobMap+lits`, and `onStage1` (`fenceOfPar`)
      -- ALL execute concurrently in ONE parallel wave!
      let ts0 ← IO.monoMsNow
      let ps := buildPreScanStage1 workers t recArr fallback hnd
      let fm := ps.fm
      have hfm := ps.hfm
      let mutsMap := ps.mutsMap
      let mutsStore := ps.mutsStore
      let roles := ps.roles
      let recRecs := ps.recRecs
      let fbExtra := ps.fbExtra
      let fullStoreSpec : Store := fun a => (recordMap recArr)[a]? <|> ((recordMap fallback)[a]? <|> none)
      if persist then
        markPersistentAny fm
        markPersistentAny mutsMap
        markPersistentAny mutsStore
        markPersistentAny roles
        if !fbExtra.isEmpty then markPersistentAny fbExtra
      let ts1 ← IO.monoMsNow
      -- ONE SINGLE PARALLEL STAGE: `m+buildIndex` || `byAddress` || proj-only `address` || `blobMap+lits` || `onStage1` (`fenceOfPar`)!
      let mIdxTask ← IO.asTask (prio := .dedicated) do
        let m := recordMapFastNodup recArr
        have hm : ∀ (a : Address), m[a]? = (recordMap recArr)[a]? := recordMapFastNodup_getElem? recArr hnd
        if persist then markPersistentAny m
        let store : Store := fun a => m[a]? <|> (fm[a]? <|> none)
        have hStSpec : store = fun a => m[a]? <|> ((recordMap fallback)[a]? <|> none) :=
          funext fun a => by dsimp only [store]; rw [hfm a]
        have hKnown : ∀ a, m.contains a = (knownSpecOf recArr).contains a := fun a => by
          rw [Std.HashMap.contains_eq_isSome_getElem?, hm a, ← Std.HashMap.contains_eq_isSome_getElem?,
              recordMap_contains_eq_known]
        let index := buildIndex store (indexedRecsOnly store m.contains recRecs fallback)
        if persist then markPersistentAny index
        have hIdx : index = buildIndex (fun a => m[a]? <|> ((recordMap fallback)[a]? <|> none))
            (indexedRecords (fun a => m[a]? <|> ((recordMap fallback)[a]? <|> none)) recArr fallback) := by
          have hRR : recRecs = recArr.filter (fun p => !(recursorMembers p.2).isEmpty) := by
            apply Array.ext'; rw [ps.hRecRecsList, Array.toList_filter]
          dsimp only [index]
          rw [hRR, indexedRecsOnly_eq_filter store (knownSpecOf recArr) hKnown recArr fallback,
              buildIndex_filter_recs, ← hStSpec]
          rfl
        pure (MIdxStage1.mk m hm index hIdx)
      let blobLitsTask ← IO.asTask (prio := .dedicated) do
        let blobMap := blobMapFast (blobs ++ pre.blobs)
        let lits := buildLitCache (blobMap[·]?) (blobs ++ pre.blobs)
        if persist then
          markPersistentAny blobMap
          markPersistentAny lits
        pure (BlobLitsStage1.mk blobMap (blobMapFast_getElem? (blobs ++ pre.blobs)) lits)
      let byATask ← IO.asTask (prio := .dedicated) do
        let byA := keysByAddressFastMuts mutsStore roles fm recArr fbExtra
        if persist then markPersistentAny byA
        pure (⟨byA, rfl⟩ : { x : Std.HashMap Address (CName .anon) //
          x = keysByAddressFastMuts mutsStore roles fm recArr fbExtra })
      let addrTask ← IO.asTask (prio := .dedicated) do
        let addr := keysAddressProjFast mutsStore fm recArr fbExtra
        if persist then markPersistentAny addr
        pure (⟨addr, rfl⟩ : { x : Std.HashMap (ConstRef Address) Address //
          x = keysAddressProjFast mutsStore fm recArr fbExtra })
      let extra := onStage1 ()
      let mIdx ← IO.ofExcept (← IO.wait mIdxTask)
      let blRes ← IO.ofExcept (← IO.wait blobLitsTask)
      let ⟨byA, hbyAEq⟩ ← IO.ofExcept (← IO.wait byATask)
      let ⟨addr, haddrEq⟩ ← IO.ofExcept (← IO.wait addrTask)
      let ts2 ← IO.monoMsNow
      if phaseLog then
        IO.eprintln s!"[whole-fast]   streamCxPar: scan={ts1 - ts0}ms par1={ts2 - ts1}ms"
      let m := mIdx.m
      have hm := mIdx.hm
      let index := mIdx.index
      let blobMap := blRes.blobMap
      have hBlobMap := blRes.hBlobMap
      let lits := blRes.lits
      let store : Store := fun a => m[a]? <|> (fm[a]? <|> none)
      have hStoreEq : store = fullStoreSpec :=
        funext fun a => by dsimp only [store, fullStoreSpec]; rw [hm a, hfm a]
      have hBlobEq : (fun a => blobMap[a]?) = (fun a => (blobMapSpec (blobs ++ pre.blobs))[a]?) :=
        funext hBlobMap
      have hMutsSt : ∀ (a : Address),
          (match mutsStore a with | some c => if isMutsInfo c.info then some c else none | none => none) =
          (match store a with | some c => if isMutsInfo c.info then some c else none | none => none) := by
        rw [hStoreEq]; exact ps.hMutsAgree
      have hRecStore : ∀ p ∈ recArr.toList, store p.1 = some p.2 := by
        intro p hp; dsimp only [store]
        have hmp : m[p.1]? = some p.2 := by
          rw [hm p.1, ← recordMapFastNodup_getElem? recArr hnd p.1]
          exact recordMapFastNodup_getElem?_of_mem recArr hnd hp
        rw [hmp]; rfl
      have hFbStore : ∀ p ∈ fbExtra.toList, store p.1 = fm[p.1]? := by
        intro p hp
        have hmNone : m[p.1]? = none := by
          rw [hm p.1]; exact ps.hFbNotInRec p hp
        dsimp only [store]; rw [hmNone]; cases fm[p.1]? <;> rfl
      let reconstruct := projectionAddress Address.admissionHash store
      have hbyA : ∀ (a : Address), byA[a]? = (keysByAddressFold store roles (recArr ++ fbExtra))[a]? := by
        rw [hbyAEq]; exact keysByAddressFastMuts_getElem? hMutsSt roles fm recArr fbExtra hnd hRecStore hFbStore
      have ⟨haddrSound0, haddrOf0⟩ := keysAddressProjFast_sound_and_addressOf hMutsSt recArr fbExtra
        hRecStore hFbStore roles reconstruct
      have haddrSound : ∀ r a, addr[r]? = some a → resolve store a = some r := by
        rw [haddrEq]; exact haddrSound0
      have hKf := keysOf_fields store roles (recArr ++ fbExtra)
      let keys : Keys .anon store roles := {
        byAddress := byA
        address := addr
        byAddress_sound := fun a k hk =>
          (keysOf store roles (recArr ++ fbExtra)).byAddress_sound a k
            (by rw [hKf.1, ← hbyA a]; exact hk)
        address_sound := haddrSound
      }
      let cx : Ctx .anon := {
        store, blob := (blobMap[·]?), roles, index, hint, reconstruct, keys
      }
      have hIdxEq : index = buildIndex store (indexedRecords store recArr fallback) := by
        have hS1 : (fun a => m[a]? <|> ((recordMap fallback)[a]? <|> none)) = store :=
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
          byAddress := fun a => by
            dsimp only [cx, keys]
            rw [hbyA a, ← hKf.1]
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
      return (⟨cx, lits, blobMap, hBlobMap, hCx⟩, ⟨extra, rfl⟩)
    | none =>
      let ts0 ← IO.monoMsNow
      let mTask ← IO.asTask (prio := .dedicated) do
        let m := recordMapFast recArr
        if persist then markPersistentAny m
        pure (⟨m, recordMapFast_getElem? recArr⟩ :
          { x : Std.HashMap Address Ixon.Constant // ∀ (a : Address), x[a]? = (recordMap recArr)[a]? })
      let fbTask ← IO.asTask (prio := .dedicated) do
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
      let idxTask ← IO.asTask (prio := .dedicated) do
        let recRecs := recArr.filter (fun p => !(recursorMembers p.2).isEmpty)
        let index := buildIndex store (indexedRecsOnly store m.contains recRecs fallback)
        if persist then markPersistentAny index
        pure (⟨index, rfl⟩ : { x // x = buildIndex store (indexedRecsOnly store m.contains recRecs fallback) })
      let litsTask ← IO.asTask (prio := .dedicated) do
        let lits := buildLitCache (blobMap[·]?) (blobs ++ pre.blobs)
        if persist then markPersistentAny lits
        pure lits
      let byATask ← IO.asTask (prio := .dedicated) do
        let res : { x : Std.HashMap Address (CName .anon) //
            ∀ (a : Address), x[a]? = (keysByAddressFold store roles (recArr ++ fbExtra))[a]? } :=
          ⟨keysByAddressFoldPre store roles all,
           fun a => by rw [keysByAddressFoldPre_getElem?, hAllEq]⟩
        if persist then markPersistentAny res.1
        pure res
      let addrTask ← IO.asTask (prio := .dedicated) do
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
          byAddress := fun a => by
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
      return (⟨cx, lits, blobMap, hBlobMap, hCx⟩, ⟨extra, rfl⟩)

/-- Fast context builder for `readTier`: skips `buildIndex` (unused by `readTier`),
reuses the already-built `blobMap`, pre-sizes all maps, and uses projections-only
`keys.address` (skipping ~83k singletons). -/
private def buildTierCtxFast (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant))
    (hNodup : (constants.map Prod.fst).Nodup)
    (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (blobMap : Std.HashMap Address ByteArray)
    (hBlobMap : ∀ (a : Address), blobMap[a]? = (blobMapSpec (blobs ++ pre.blobs))[a]?) :
    { cx : Ctx .anon //
      TierCtxEquiv cx (streamContext Address.admissionHash t pre constants blobs hint) } :=
  let recArr := constants.toArray
  have hnd : (recArr.toList.map Prod.fst).Nodup := by simpa [recArr] using hNodup
  let fallback := pre.records ++ pre.evidence
  let m := recordMapFastNodup recArr
  have hm : ∀ (a : Address), m[a]? = (recordMap recArr)[a]? := recordMapFastNodup_getElem? recArr hnd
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
    have hmp : m[p.1]? = some p.2 := recordMapFastNodup_getElem?_of_mem recArr hnd hp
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
  let byA := keysByAddressFast store roles recArr fbExtra
  let addr := keysAddressProjFast store fm recArr fbExtra
  have hbyA := keysByAddressFast_getElem? store roles recArr fbExtra hnd hStMem
  have ⟨haddrSound, haddrOf⟩ := keysAddressProjFast_sound_and_addressOf (fun _ => rfl) recArr fbExtra
    hStMem hFbSt roles reconstruct
  have hKf := keysOf_fields store roles (recArr ++ fbExtra)
  let keys : Keys .anon store roles := {
    byAddress := byA
    address := addr
    byAddress_sound := fun a k hk =>
      (keysOf store roles (recArr ++ fbExtra)).byAddress_sound a k
        (by rw [hKf.1, ← hbyA a]; exact hk)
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
      byAddress := fun a => by
        dsimp only [cx, keys]
        rw [hbyA a, ← hKf.1, hFbEq]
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
    let st := { st with heights := st.heights.insert cv.name (Ix.Kernel.Frontend.InModel.hintHeight h) }
    slimNoteConst preKeys preHasId st cv.name cv.levelParams cv.type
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
  unfold slimNote State.note
  cases d with
  | axiomDecl cv | thmDecl cv _ | opaqueDecl cv _ | quotDecl _ cv =>
    simpa [List.foldl] using h.noteConst cv.name cv.levelParams cv.type
  | defnDecl cv v hint =>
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
    exact SlimStateRel.noteInfoList k.decls slim full h
  | indDecl block _ =>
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
    if st.constTypes.size < 256 && out.size > 256 then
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
    if slim.constTypes.size < 256 && out.size > 256 then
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
        match preReadOne cx lits ic records[k].1 records[k].2 with
        | .ready r hEq =>
          preReadSliceLoopFastIO cx lits ic records lo hi (k + 1) (by omega)
            (acc.push (.ready r)) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq
                rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using hEq
        | .defn cv v kind safety hEq =>
          preReadSliceLoopFastIO cx lits ic records lo hi (k + 1) (by omega)
            (acc.push (.defn cv v kind safety)) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq
                rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using hEq
        | .fallback =>
          preReadSliceLoopFastIO cx lits ic records lo hi (k + 1) (by omega)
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
      let sl ← preReadSliceLoopFastIO cx lits ic records lo hi lo (Nat.le_refl _)
        (Array.emptyWithCapacity (hi - lo)) (by simp) (fun _ h => nomatch h)
      if persist then
        markPersistentAny sl
      preReadWorkerLoopFastIO cx lits ic records chunkSize nextRef persist fuel (acc.push sl)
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

@[inline] private def sliceLookup {cx : Ctx .anon} {records : Array (Address × Ixon.Constant)}
    (slices : Array (PreReadSlice cx records)) (si i : Nat) (hlt : i < records.size) :
    Option { v : PreReadVal // v.Matches cx records[i].1 records[i].2 } :=
  if hsi : si < slices.size then
    let s := slices[si]
    if hlo : s.lo ≤ i then
      let j := i - s.lo
      if hj : j < s.entries.size then
        have hEq : s.lo + j = i := by omega
        some ⟨s.entries[j], by simpa [hEq] using s.hSound j hj (by omega)⟩
      else none
    else none
  else none

private def SlimReadResult (preKeys : Std.HashSet (CName .anon))
    (spec : Except (ReadError × Nat) (State .anon × Array (CDecl .anon))) :
    Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) → Prop
  | .error e => spec = .error e
  | .ok (slimSt, decls) =>
    ∃ fullSt, spec = .ok (fullSt, decls) ∧ SlimStateRel preKeys slimSt fullSt

/-- Zero-copy slice-walking slim commit loop (when record addresses are `Nodup`):
walks sorted `PreReadSlice`s directly (eliminating `tbl.entries ++ s.entries`),
skips `constTypes`/`defValues` inserts for normal records, and lazily syncs
`out[synced..out.size)` into `constTypes`/`defValues` ONLY when an un-pre-read
`InModel.wants b = true` inductive block is encountered (zero fallback to serial
`readRecords`!). -/
private def commitSlicesSlimNoSeen (cx : Ctx .anon) (lits : LitCache cx.blob)
    (ic : InternCache .anon) (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (records : Array (Address × Ixon.Constant))
    (slices : Array (PreReadSlice cx records))
    (i si synced : Nat) (slim : State .anon) (out : Array (CDecl .anon)) :
    Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) :=
  if hlt : i < records.size then
    let si := advanceSlice slices i si
    let (a, c) := records[i]
    match sliceLookup slices si i hlt with
    | some ⟨.ready r, _⟩ =>
      match r with
      | .ok rd =>
        commitSlicesSlimNoSeen cx lits ic preKeys preHasId records slices (i + 1) si synced
          (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
      | .error e => .error (e, i)
    | some ⟨.defn cv v kind safety, _⟩ =>
      match lowerDefinition (cx.hint (.member a 0)) slim (slim.heights.getD · 0) cv v kind safety with
      | .ok (decl, _) =>
        commitSlicesSlimNoSeen cx lits ic preKeys preHasId records slices (i + 1) si synced
          (slimNote preKeys preHasId slim decl) (out.push decl)
      | .error e => .error (e, i)
    | _ =>
      if isIndBlock c then
        let slim := syncOutToState slim out synced records.size
        let synced := out.size
        match readRecordWithAnon cx lits ic slim a c with
        | .ok rd =>
          commitSlicesSlimNoSeen cx lits ic preKeys preHasId records slices (i + 1) si synced
            (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
        | .error e => .error (e, i)
      else
        match readRecordWithAnon cx lits ic slim a c with
        | .ok rd =>
          commitSlicesSlimNoSeen cx lits ic preKeys preHasId records slices (i + 1) si synced
            (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
        | .error e => .error (e, i)
  else
    .ok (slim, out)
termination_by records.size - i

private theorem commitSlicesSlimNoSeen_sound (cx : Ctx .anon) (lits : LitCache cx.blob)
    (ic : InternCache .anon) (pre : State .anon)
    (records : Array (Address × Ixon.Constant))
    (slices : Array (PreReadSlice cx records))
    (i si synced : Nat) (hi : i ≤ records.size)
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
      (commitSlicesSlimNoSeen cx lits ic (preKeysOf pre) (preHasIdOf pre) records slices i si synced slim out) := by
  unfold commitSlicesSlimNoSeen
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
    generalize hsi' : advanceSlice slices i si = si'
    cases hsl : sliceLookup slices si' i hlt with
    | some entry =>
      rcases entry with ⟨val, hMatch⟩
      cases val with
      | ready r =>
        have hrr : readRecord cx full records[i].1 records[i].2 = r := hMatch full
        rw [hrr]
        cases r with
        | error e => rfl
        | ok rd =>
          dsimp only
          rw [appendDecls_eq]
          exact commitSlicesSlimNoSeen_sound cx lits ic pre records slices (i + 1) si' synced hlt
            (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd.decls) (hLazy.commit rd)
      | defn cv v kind safety =>
        have hrr : readRecord cx full records[i].1 records[i].2 =
            (do
              let (decl, rw) ← lowerDefinition (cx.hint (.member records[i].1 0)) full (full.heights.getD · 0)
                cv v kind safety
              pure { decls := #[decl], projRewrites := if rw then 1 else 0 }) := hMatch full
        rw [hrr]
        have hLD : lowerDefinition (cx.hint (.member records[i].1 0)) slim (slim.heights.getD · 0) cv v kind safety =
            lowerDefinition (cx.hint (.member records[i].1 0)) full (full.heights.getD · 0) cv v kind safety := by
          rw [hRel.heights_getD, hRel.lowerDefinition_congr]
        dsimp only
        rw [hLD]
        cases hld : lowerDefinition (cx.hint (.member records[i].1 0)) full (full.heights.getD · 0) cv v kind safety with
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
          exact commitSlicesSlimNoSeen_sound cx lits ic pre records slices (i + 1) si' synced hlt
            (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ #[decl]) hLazy'
      | fallback =>
        dsimp only
        by_cases hInd : isIndBlock records[i].2 = true
        · simp only [hInd, ↓reduceIte]
          have ⟨hFullSync, hLazySync⟩ := hLazy.sync records.size
          rw [readRecordWithAnon_eq, hFullSync.readRecord_congr cx records[i].1 records[i].2]
          cases hrr : readRecord cx full records[i].1 records[i].2 with
          | error e => rfl
          | ok rd =>
            dsimp only
            rw [appendDecls_eq]
            exact commitSlicesSlimNoSeen_sound cx lits ic pre records slices (i + 1) si' out.size hlt
              (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd.decls) (hLazySync.commit rd)
        · have hNotInd : isIndBlock records[i].2 = false := Bool.eq_false_iff.mpr hInd
          simp only [hNotInd, Bool.false_eq_true, ↓reduceIte]
          rw [readRecordWithAnon_eq, hRel.readRecord_nonInd cx records[i].1 records[i].2 hNotInd]
          cases hrr : readRecord cx full records[i].1 records[i].2 with
          | error e => rfl
          | ok rd =>
            dsimp only
            rw [appendDecls_eq]
            exact commitSlicesSlimNoSeen_sound cx lits ic pre records slices (i + 1) si' synced hlt
              (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd.decls) (hLazy.commit rd)
    | none =>
      dsimp only
      by_cases hInd : isIndBlock records[i].2 = true
      · simp only [hInd, ↓reduceIte]
        have ⟨hFullSync, hLazySync⟩ := hLazy.sync records.size
        rw [readRecordWithAnon_eq, hFullSync.readRecord_congr cx records[i].1 records[i].2]
        cases hrr : readRecord cx full records[i].1 records[i].2 with
        | error e => rfl
        | ok rd =>
          dsimp only
          rw [appendDecls_eq]
          exact commitSlicesSlimNoSeen_sound cx lits ic pre records slices (i + 1) si' out.size hlt
            (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd.decls) (hLazySync.commit rd)
      · have hNotInd : isIndBlock records[i].2 = false := Bool.eq_false_iff.mpr hInd
        simp only [hNotInd, Bool.false_eq_true, ↓reduceIte]
        rw [readRecordWithAnon_eq, hRel.readRecord_nonInd cx records[i].1 records[i].2 hNotInd]
        cases hrr : readRecord cx full records[i].1 records[i].2 with
        | error e => rfl
        | ok rd =>
          dsimp only
          rw [appendDecls_eq]
          exact commitSlicesSlimNoSeen_sound cx lits ic pre records slices (i + 1) si' synced hlt
            (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd.decls) (hLazy.commit rd)
  · simp only [hlt, ↓reduceDIte]
    have hdrop : records.zipIdx.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop]
    exact ⟨full, rfl, hLazy.slimRel⟩
termination_by records.size - i

private theorem commitSlicesSlimNoSeen_zero_sound (cx : Ctx .anon) (lits : LitCache cx.blob)
    (ic : InternCache .anon) (pre : State .anon)
    (records : Array (Address × Ixon.Constant))
    (slices : Array (PreReadSlice cx records))
    (hNodup : (records.toList.map Prod.fst).Nodup) :
    SlimReadResult (preKeysOf pre) (readRecords cx pre records)
      (commitSlicesSlimNoSeen cx lits ic (preKeysOf pre) (preHasIdOf pre) records slices 0 0 0
        (slimInitState pre records.size) (Array.emptyWithCapacity records.size)) := by
  have hOut : (Array.emptyWithCapacity records.size : Array (CDecl .anon)) = #[] := rfl
  rw [hOut]
  have h := commitSlicesSlimNoSeen_sound cx lits ic pre records slices 0 0 0 (Nat.zero_le _) {}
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

/-- 1T sequential slim reader (with pre-built `LitCache`, `InternCache`, zero
`seen` HashSet, `slimCommit`, and lazy `syncOutToState` for `InModel.wants b = true`
blocks): zero fallback to uncached `readRecords`. -/
private def readRecordsSlimSeqNoSeen (cx : Ctx .anon) (lits : LitCache cx.blob)
    (ic : InternCache .anon) (preKeys : Std.HashSet (CName .anon)) (preHasId : Bool)
    (records : Array (Address × Ixon.Constant))
    (i synced : Nat) (slim : State .anon) (out : Array (CDecl .anon)) :
    Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) :=
  if hlt : i < records.size then
    let (a, c) := records[i]
    if isIndBlock c then
      match readRecordWithAnon cx lits ic {} a c with
      | .ok rd =>
        match rd.blocks with
        | (_, b) :: _ =>
          if Ix.Kernel.Frontend.InModel.wants b == false then
            readRecordsSlimSeqNoSeen cx lits ic preKeys preHasId records (i + 1) synced
              (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
          else
            let slim := syncOutToState slim out synced records.size
            let synced := out.size
            match readRecordWithAnon cx lits ic slim a c with
            | .ok rd =>
              readRecordsSlimSeqNoSeen cx lits ic preKeys preHasId records (i + 1) synced
                (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
            | .error e => .error (e, i)
        | [] =>
          let slim := syncOutToState slim out synced records.size
          let synced := out.size
          match readRecordWithAnon cx lits ic slim a c with
          | .ok rd =>
            readRecordsSlimSeqNoSeen cx lits ic preKeys preHasId records (i + 1) synced
              (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
          | .error e => .error (e, i)
      | .error _ =>
        let slim := syncOutToState slim out synced records.size
        let synced := out.size
        match readRecordWithAnon cx lits ic slim a c with
        | .ok rd =>
          readRecordsSlimSeqNoSeen cx lits ic preKeys preHasId records (i + 1) synced
            (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
        | .error e => .error (e, i)
    else
      match readRecordWithAnon cx lits ic slim a c with
      | .ok rd =>
        readRecordsSlimSeqNoSeen cx lits ic preKeys preHasId records (i + 1) synced
          (slimCommit preKeys preHasId slim rd) (appendDecls out rd.decls)
      | .error e => .error (e, i)
  else
    .ok (slim, out)
termination_by records.size - i

private theorem readRecordsSlimSeqNoSeen_sound (cx : Ctx .anon) (lits : LitCache cx.blob)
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
      (readRecordsSlimSeqNoSeen cx lits ic (preKeysOf pre) (preHasIdOf pre) records i synced slim out) := by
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
          records[i].1 records[i].2 = readRecord cx full records[i].1 records[i].2 := by
      rw [readRecordWithAnon_eq, hFullSync.readRecord_congr]
    by_cases hInd : isIndBlock records[i].2 = true
    · simp only [hInd, ↓reduceIte]
      cases hres : readRecordWithAnon cx lits ic {} records[i].1 records[i].2 with
      | error _ =>
        dsimp only
        rw [hSyncRead]
        cases readRecord cx full records[i].1 records[i].2 with
        | error _ => rfl
        | ok rd =>
          dsimp only; rw [appendDecls_eq]
          exact readRecordsSlimSeqNoSeen_sound cx lits ic pre records (i + 1) out.size hlt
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
            exact readRecordsSlimSeqNoSeen_sound cx lits ic pre records (i + 1) out.size hlt
              (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd'.decls) (hLazySync.commit rd')
        | cons nb rest =>
          rcases nb with ⟨n, b⟩
          dsimp only
          by_cases hw : (Ix.Kernel.Frontend.InModel.wants b == false) = true
          · simp only [hw, ↓reduceIte]
            rw [readRecordWithAnon_eq] at hres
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
            exact readRecordsSlimSeqNoSeen_sound cx lits ic pre records (i + 1) synced hlt
              (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd.decls) (hLazy.commit rd)
          · have hwF : (Ix.Kernel.Frontend.InModel.wants b == false) = false := Bool.eq_false_iff.mpr hw
            simp only [hwF, Bool.false_eq_true, ↓reduceIte]
            rw [hSyncRead]
            cases readRecord cx full records[i].1 records[i].2 with
            | error _ => rfl
            | ok rd' =>
              dsimp only; rw [appendDecls_eq]
              exact readRecordsSlimSeqNoSeen_sound cx lits ic pre records (i + 1) out.size hlt
                (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd'.decls) (hLazySync.commit rd')
    · have hNotInd : isIndBlock records[i].2 = false := Bool.eq_false_iff.mpr hInd
      simp only [hNotInd, Bool.false_eq_true, ↓reduceIte]
      rw [readRecordWithAnon_eq, hRel.readRecord_nonInd cx records[i].1 records[i].2 hNotInd]
      cases hrr : readRecord cx full records[i].1 records[i].2 with
      | error e => rfl
      | ok rd =>
        dsimp only
        rw [appendDecls_eq]
        exact readRecordsSlimSeqNoSeen_sound cx lits ic pre records (i + 1) synced hlt
          (seenSpec.insert records[i].1) hSeenSpec' hNodup' _ _ (out ++ rd.decls) (hLazy.commit rd)
  · simp only [hlt, ↓reduceDIte]
    have hdrop : records.zipIdx.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop]
    exact ⟨full, rfl, hLazy.slimRel⟩
termination_by records.size - i

private theorem readRecordsSlimSeqNoSeen_zero_sound (cx : Ctx .anon) (lits : LitCache cx.blob)
    (ic : InternCache .anon) (pre : State .anon)
    (records : Array (Address × Ixon.Constant))
    (hNodup : (records.toList.map Prod.fst).Nodup) :
    SlimReadResult (preKeysOf pre) (readRecords cx pre records)
      (readRecordsSlimSeqNoSeen cx lits ic (preKeysOf pre) (preHasIdOf pre) records 0 0
        (slimInitState pre records.size) (Array.emptyWithCapacity records.size)) := by
  have hOut : (Array.emptyWithCapacity records.size : Array (CDecl .anon)) = #[] := rfl
  rw [hOut]
  have h := readRecordsSlimSeqNoSeen_sound cx lits ic pre records 0 0 (Nat.zero_le _) {}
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
  ⟨res, by cases res with | error _ => rfl | ok p => exact ⟨p.1, rfl, SlimStateRel.refl _ p.1⟩⟩

/-- Parallel/1T slim `readRecords` using a pre-built persistent `LitCache`,
zero-copy slice-walking commit, and lazy `syncOutToState` (zero fallback to
serial `readRecords`, even when `InModel.wants b = true` inductive blocks occur). -/
private def readRecordsSlimParIO (cx : Ctx .anon) (lits : LitCache cx.blob) (pre : State .anon)
    (records : Array (Address × Ixon.Constant)) (workers : Nat) (persist : Bool)
    (phaseLog : Bool := false)
    (hNodup? : Option (PLift (records.toList.map Prod.fst).Nodup) := none) :
    IO { res : Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) //
      SlimReadResult (preKeysOf pre) (readRecords cx pre records) res } := do
  let maxTasks := Nat.max 1 workers
  let ic := InternCache.seedRoles .anon
  if maxTasks == 1 || records.size ≤ 256 then
    match hNodup? with
    | some ⟨hnd⟩ =>
      let preKeys := preKeysOf pre
      let preHasId := preHasIdOf pre
      let slimInit := slimInitState pre records.size
      let res := readRecordsSlimSeqNoSeen cx lits ic preKeys preHasId records 0 0
        slimInit (Array.emptyWithCapacity records.size)
      if persist && records.size > 4096 then
        if let .ok (slimSt, _) := res then keepAlive slimSt
      return ⟨res, readRecordsSlimSeqNoSeen_zero_sound cx lits ic pre records hnd⟩
    | none =>
      return mkFullSlimRes pre (readRecords cx pre records)
  let t0 ← IO.monoMsNow
  if persist then
    markPersistentAny cx
    markPersistentAny lits
    markPersistentAny records
    markPersistentAny ic
  let t1 ← IO.monoMsNow
  let nextRef ← IO.mkRef 0
  let targetChunks := maxTasks * 8
  let chunkSize := Nat.max 64 (Nat.min 256 ((records.size + targetChunks - 1) / targetChunks))
  let fuel := (records.size + chunkSize - 1) / chunkSize + 2
  let mut tasks := Array.emptyWithCapacity maxTasks
  for _ in [0:maxTasks] do
    let t ← IO.asTask (prio := .dedicated) do
      let tw0 ← IO.monoMsNow
      let arr ← preReadWorkerLoopFastIO cx lits ic records chunkSize nextRef persist fuel #[]
      if persist then
        markPersistentAny arr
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
  let ⟨res, hRes⟩ : { r : Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) //
      SlimReadResult (preKeysOf pre) (readRecords cx pre records) r } ←
    match hNodup? with
    | some ⟨hnd⟩ =>
      let preKeys := preKeysOf pre
      let preHasId := preHasIdOf pre
      let slimInit := slimInitState pre records.size
      let r := commitSlicesSlimNoSeen cx lits ic preKeys preHasId records slices 0 0 0
        slimInit (Array.emptyWithCapacity records.size)
      pure ⟨r, commitSlicesSlimNoSeen_zero_sound cx lits ic pre records slices hnd⟩
    | none =>
      let mut tbl : PreReadTable cx records := ⟨Array.emptyWithCapacity records.size, fun _ _ => by simp⟩
      for s in slices do
        if hLo : s.lo = tbl.entries.size then
          tbl := tbl.appendSlice s hLo
      let r := readRecordsCommitLoop cx ic records tbl.entries tbl.hSound 0
        (Std.HashSet.emptyWithCapacity records.size) pre (Array.emptyWithCapacity records.size)
      have hr : r = readRecords cx pre records :=
        readRecordsCommitLoop_zero_eq cx ic records tbl.entries tbl.hSound pre
      pure ⟨r, by
        cases hrr : r with
        | error e => exact (hrr ▸ hr).symm
        | ok p => exact ⟨p.1, (hrr ▸ hr).symm, SlimStateRel.refl _ p.1⟩⟩
  let t3 ← IO.monoMsNow
  if persist && records.size > 4096 then
    keepAlive slices
    if let .ok (slimSt, _) := res then keepAlive slimSt
  if phaseLog then
    IO.eprintln s!"[whole-fast]   readRecords: markP={t1 - t0}ms spawn={tSpawn - t1}ms wait={tWait - tSpawn}ms(w={minW}..{maxW}ms startDelay={maxStartDelay}ms) sort={t2 - tWait}ms commit={t3 - t2}ms"
  return ⟨res, hRes⟩

/-- Core parallel/1T `readStream` using `StreamCxResult` and `readRecordsSlimParIO`,
proved bit-for-bit equal to `Ix.Kernel.Admission.readStream`. -/
private def readStreamParCoreIO (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant)) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (workers : Nat) (persist : Bool) (phaseLog : Bool := false)
    (cxPre? : Option (StreamCxResult t pre constants blobs hint ×
      { a : Array (Address × Ixon.Constant) // a = constants.toArray }) := none)
    (hNodup? : Option (PLift (constants.map Prod.fst).Nodup) := none) :
    IO { res : Except Admission.Error (Ix.Kernel.Evidences .anon × Array (Ix.Kernel.Declaration .anon)) //
      res = readStream Address.admissionHash t pre constants blobs hint } := do
  let t0 ← IO.monoMsNow
  let (cxRes, ⟨recArr, hArr⟩) ←
    match cxPre? with
    | some pair => pure pair
    | none =>
      let recArr := constants.toArray
      if persist && workers > 1 then markPersistentAny recArr
      let hNdArr? : Option (PLift (recArr.toList.map Prod.fst).Nodup) :=
        hNodup?.map fun ⟨hnd⟩ => ⟨by simpa [recArr] using hnd⟩
      let (cxR, _) ← streamContextParCoreIO t pre constants recArr rfl blobs hint workers persist phaseLog hNdArr? (fun _ => ())
      pure (cxR, ⟨recArr, rfl⟩)
  let t1 ← IO.monoMsNow
  if phaseLog then
    IO.eprintln s!"[whole-fast]   streamContext={t1 - t0}ms"
  let hNodupArr? : Option (PLift (recArr.toList.map Prod.fst).Nodup) :=
    hNodup?.map fun ⟨hnd⟩ => ⟨by simpa [hArr] using hnd⟩
  let ⟨r, hr⟩ ← readRecordsSlimParIO cxRes.cx cxRes.lits pre.state recArr workers persist phaseLog hNodupArr?
  match hrr : r with
  | .error (e, i) =>
    have hEq : (Except.error (.read i e) : Except Admission.Error _) =
        readStream Address.admissionHash t pre constants blobs hint := by
      rw [hrr] at hr
      unfold SlimReadResult at hr
      unfold readStream; dsimp only
      rw [← hArr, ← cxRes.hCx.readRecords_congr, hr]
      rfl
    return ⟨.error (.read i e), hEq⟩
  | .ok (slimSt, decls) =>
    have hRelEx : ∃ fullSt, readRecords cxRes.cx pre.state recArr = .ok (fullSt, decls) ∧
        SlimStateRel (preKeysOf pre.state) slimSt fullSt := by
      rw [hrr] at hr; exact hr
    let keep := State.keepsPrelude pre.state slimSt
    if hKeep : keep = true then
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
      return ⟨.ok (ev, decls), hEq⟩
    else
      have hKeepF : keep = false := Bool.eq_false_iff.mpr hKeep
      have hEq : (Except.error .preludeCopy : Except Admission.Error _) =
          readStream Address.admissionHash t pre constants blobs hint := by
        rcases hRelEx with ⟨fullSt, hFull, hRel⟩
        have hKP : State.keepsPrelude pre.state fullSt = false :=
          (hRel.keepsPrelude (fun k hk => preKeysOf_mem pre.state hk)).symm.trans hKeepF
        unfold readStream; dsimp only
        rw [← hArr, ← cxRes.hCx.readRecords_congr, hFull]
        simp only [hKP, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
      return ⟨.error .preludeCopy, hEq⟩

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
    readStreamParCoreIO t pre constants blobs hint workers persist phaseLog none hNodup?
  | some (⟨cx, hCx⟩, ⟨recArr, hArr⟩) =>
    let lits := buildLitCache cx.blob (blobs ++ pre.blobs)
    let hNodupArr? : Option (PLift (recArr.toList.map Prod.fst).Nodup) :=
      hNodup?.map fun ⟨hnd⟩ => ⟨by simpa [hArr] using hnd⟩
    let ⟨r, hr⟩ ← readRecordsSlimParIO cx lits pre.state recArr workers persist phaseLog hNodupArr?
    match hrr : r with
    | .error (e, i) =>
      have hEq : (Except.error (.read i e) : Except Admission.Error _) =
          readStream Address.admissionHash t pre constants blobs hint := by
        rw [hrr] at hr; unfold SlimReadResult at hr
        unfold readStream; dsimp only; rw [← hArr, ← hCx, hr]; rfl
      return ⟨.error (.read i e), hEq⟩
    | .ok (slimSt, decls) =>
      have hRelEx : ∃ fullSt, readRecords cx pre.state recArr = .ok (fullSt, decls) ∧
          SlimStateRel (preKeysOf pre.state) slimSt fullSt := by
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

private def phaseBWorkerView (feView : FEnv .anon)
    (pend : Array (Ix.Kernel.Cached.PendingCheck .anon))
    (core : Ix.Kernel.Cached.CoreConfig) (nextRef : IO.Ref Nat) :
    Nat → Array (Nat × PhaseBViewResult feView pend core) →
    IO (Array (Nat × PhaseBViewResult feView pend core))
  | 0, acc => pure acc
  | fuel + 1, acc => do
    -- Reverse-guided 1-job atomic work stealing: heavy later theories run first
    -- and fine-grained 1-job claiming eliminates straggler tail variance.
    let idx? ← nextRef.modifyGet fun cur =>
      if cur == 0 then (none, 0)
      else (some (cur - 1), cur - 1)
    match idx? with
    | none => pure acc
    | some k =>
      let acc :=
        if hk : k < pend.size then
          acc.push (k, checkRecordResultView feView pend core k hk)
        else acc
      phaseBWorkerView feView pend core nextRef fuel acc

/-- Output of `checkDeclsIO`, carrying the canonical `FEnv` (reused directly by
`checkTierParIO` with zero `mkFEnv` rebuild!) plus `NodupNames` and the
kernel-verified `checkDecls` equality proof. -/
structure CheckDeclsResult (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (cfg : Ix.Kernel.Cached.FoldConfig) where
  fe : FEnv .anon
  hCanon : fe = mkFEnv fe.env
  hNodup : (fe.env.consts.map (·.name)).Nodup
  hDecls : Ix.Kernel.Cached.checkDecls .verified ev ds cfg = .ok fe.env

/-- Certified `checkDecls` in IO: Wave-Parallel Phase A (`PhaseAPar.installParIO`),
fast `markPersistent` on `feView`/`pend` (never touching `eRes.fe.env`),
reverse-guided atomic work-stealing Phase B, and `fullyChecked_checkDecls`
assembling the kernel-checked equality proof. -/
def checkDeclsIO (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (cfg : Ix.Kernel.Cached.FoldConfig) (workers : Nat) (persist : Bool)
    (phaseLog : Bool := false) (onPhaseBStart : IO Unit := pure ()) :
    IO (Except (CheckError .anon × Nat) (CheckDeclsResult ev ds cfg)) := do
  let maxTasks := Nat.max 1 workers
  let parRes ← match ← Ix.KernelCheck.PhaseAPar.installParIO ev ds cfg.core maxTasks persist phaseLog with
    | .error err => return .error err
    | .ok r => pure r
  let eRes := parRes.installed
  -- View sharing `eRes.fe.idx` with empty `env` so Phase-B worker closures
  -- never capture the 98k-cons `eRes.fe.env` list (eliminates `lean_mark_mt`!).
  let feView : FEnv .anon := { eRes.fe with env := Env.empty }
  let pend := eRes.pend
  let tMP0 ← IO.monoMsNow
  if persist && maxTasks > 1 && pend.size > 64 then
    markPersistentAny feView
    markPersistentAny pend
    markPersistentAny cfg.core
  let tMP := (← IO.monoMsNow) - tMP0
  onPhaseBStart
  -- Overlap `checkUnits ds` with Phase B (preserving exact error precedence:
  -- `collectChecks` error still takes priority over `checkUnits` error).
  let unitsTask := runPar maxTasks fun _ => Ix.Kernel.checkUnits ds
  let tB0 ← IO.monoMsNow
  let (tab, minW, maxW) ← if maxTasks == 1 || pend.size ≤ 64 then do
      let mut tab : Array (Option (Ix.Kernel.Cached.RecordResult .verified eRes)) :=
        Array.emptyWithCapacity pend.size
      for k in [0:pend.size] do
        if hk : k < eRes.pend.size then
          tab := tab.push (some (checkRecordResultAnon eRes k hk))
      pure (tab, 0, 0)
    else do
      let nextRef ← IO.mkRef pend.size
      let mut tasks := Array.emptyWithCapacity maxTasks
      for _ in [0:maxTasks] do
        tasks := tasks.push (← IO.asTask (prio := .dedicated) do
          let tw0 ← IO.monoMsNow
          let res ← phaseBWorkerView feView pend cfg.core nextRef (pend.size + 1) #[]
          pure (res, (← IO.monoMsNow) - tw0))
      let mut tab : Array (Option (Ix.Kernel.Cached.RecordResult .verified eRes)) :=
        Array.replicate pend.size none
      let mut minW := 1000000000
      let mut maxW := 0
      for t in tasks do
        let (arr, dur) ← IO.ofExcept (← IO.wait t)
        if dur < minW then minW := dur
        if dur > maxW then maxW := dur
        for (k, r) in arr do
          let rr : Ix.Kernel.Cached.RecordResult .verified eRes :=
            match r with
            | .error err => .error err
            | .ok ⟨j, hP⟩ =>
              .ok ⟨j, by
                rcases hP with ⟨hj, s', hrun⟩
                have hrun' : Ix.Kernel.Cached.checkPending .verified eRes.fe eRes.pend[j] { core := cfg.core } = .ok ((), s') := by
                  rw [← checkPending_congr_view (fe₁ := feView) (fe₂ := eRes.fe) rfl rfl eRes.pend[j] cfg.core]
                  exact hrun
                exact Ix.Kernel.Cached.groupChecked_of_run .verified eRes hj hrun'⟩
          tab := tab.set! k (some rr)
      pure (tab, minW, maxW)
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
        IO.eprintln s!"[whole-fast] markP {tMP}ms; phase B {tB}ms (collect+units {tC}ms, {maxTasks}w, worker min={minW}ms max={maxW}ms)"
      if shouldKeepAlive persist pend.size then
        keepAlive pend
      let fc := Ix.Kernel.Cached.FullyChecked.assemble .verified eRes hAll
      have hDecls : Ix.Kernel.Cached.checkDecls .verified ev ds cfg = .ok eRes.fe.env := by
        cases cfg with
        | mk w c =>
          exact Ix.Kernel.Cached.fullyChecked_checkDecls .verified fc hu w
      return .ok ⟨eRes.fe, parRes.hCanon, parRes.hNodup, hDecls⟩

/-! ## Single-Pass Certified `prepareRecordsFastIO` -/

/-- Pre-spawned sorted raw records & blobs for `prepareRecordsFastCore`, allowing
`FastLoad.loadVerifiedSplit` to overlap `rawRecords.qsort` with §4/§5 skip and
prefix checks while preserving exact propositional equality. -/
structure PreSortedEnv (artifact : Ixon.Env) where
  rawTask : Task (Array (Address × ByteArray))
  hRaw : rawTask.get = (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
    fun x y => x.1.cmpBytes y.1 == .lt
  blobsTask : Task (List (Address × ByteArray))
  hBlobs : blobsTask.get = (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList

def spawnPreSortedEnv (artifact : Ixon.Env) (workers : Nat) : PreSortedEnv artifact :=
  { rawTask := runPar workers fun _ =>
      (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
        fun x y => x.1.cmpBytes y.1 == .lt
    hRaw := runPar_get workers _
    blobsTask := runPar workers fun _ =>
      (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList
    hBlobs := runPar_get workers _ }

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

/-- Parallel `Ixon.CheckOrder.wholeEnv` reusing the already-built `input` store
and overlapping `buildIndex`, `literalEdgesWith`+`groundEdges`, and `keys.qsort`,
proved bit-for-bit equal to `Ixon.CheckOrder.wholeEnv t pre constants.toArray`. -/
private def wholeEnvParIO (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant)) (input : RecordStore)
    (hInput : input = constants.toArray.foldl (fun m (a, c) => m.insert a c) {})
    (workers : Nat) (persist : Bool) (phaseLog : Bool) :
    IO { ord : Array Address // ord = Ixon.CheckOrder.wholeEnv t pre constants.toArray } := do
  let t0 ← IO.monoMsNow
  let store := Id.run do
    let mut store := input
    for (a, c) in pre.records do
      unless store.contains a do store := store.insert a c
    return store
  let evidence : RecordStore := pre.evidence.foldl
    (fun m (a, c) => if store.contains a then m else m.insert a c) {}
  let records := store.toArray
  let look : Store := fun a => store[a]? <|> evidence[a]?
  let roles : Bindings .anon := bindingsOf look t
  let first := pre.records.foldl (fun acc (a, c) =>
    let o := Ixon.CheckOrder.owner a c
    if acc.contains o then acc else acc.push o) #[]
  if persist && workers > 1 then
    markPersistentAny store
    markPersistentAny evidence
    markPersistentAny records
    markPersistentAny look
    markPersistentAny roles
  let t1 ← IO.monoMsNow
  let indexTask := runPar workers fun _ => buildIndex look records
  let extraTask := runPar workers fun _ =>
    Ixon.CheckOrder.mergeEdges (Ixon.CheckOrder.groundEdges roles.names)
      (literalEdgesWith workers roles.names records)
  let keysTask := runPar workers fun _ => Id.run do
    let mut keys : Array Address := Array.mkEmpty store.size
    for (a, _) in store do keys := keys.push a
    return Ixon.CheckOrder.sortAddressesWith workers keys
  let extra := extraTask.get
  let keysSorted := keysTask.get
  let t2 ← IO.monoMsNow
  let ordered := Ixon.CheckOrder.postorderWith workers store extra (first ++ keysSorted) store.size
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
    projections := Ixon.CheckOrder.sortAddressesWith workers projections
    return (out ++ projections).filter input.contains
  let t5 ← IO.monoMsNow
  if phaseLog then
    IO.eprintln s!"[whole-fast]   wholeEnvPar: setup={t1 - t0}ms extra+keys={t2 - t1}ms postorder={t3 - t2}ms idxWait={t4 - t3}ms finish={t5 - t4}ms"
  if persist && store.size > 4096 then
    keepAlive store
    keepAlive evidence
    keepAlive records
    keepAlive index
    keepAlive extra
    keepAlive keysSorted
  have hEq : res = Ixon.CheckOrder.wholeEnv t pre constants.toArray := by
    have hIdx : index = buildIndex look records := runPar_get workers _
    have hExt : extra = Ixon.CheckOrder.mergeEdges (Ixon.CheckOrder.groundEdges roles.names)
        (literalEdges roles.names records) := by
      have h0 : extra = Ixon.CheckOrder.mergeEdges (Ixon.CheckOrder.groundEdges roles.names)
          (literalEdgesWith workers roles.names records) := runPar_get workers _
      rw [literalEdgesWith_eq] at h0
      exact h0
    have hSortEq : Ixon.CheckOrder.sortAddressesWith workers = Ixon.CheckOrder.sortAddresses :=
      funext (Ixon.CheckOrder.sortAddressesWith_eq workers)
    have hKeys : keysSorted = Id.run (do
        let mut keys : Array Address := Array.mkEmpty store.size
        for (a, _) in store do keys := keys.push a
        return Ixon.CheckOrder.sortAddresses keys) := by
      have hk : keysSorted = Id.run (do
          let mut keys : Array Address := Array.mkEmpty store.size
          for (a, _) in store do keys := keys.push a
          return Ixon.CheckOrder.sortAddressesWith workers keys) := runPar_get workers _
      rw [hSortEq] at hk
      exact hk
    have hOrd : ordered = Ixon.CheckOrder.order store extra first := by
      unfold Ixon.CheckOrder.order
      dsimp only [ordered]
      rw [Ixon.CheckOrder.postorderWith_eq, hKeys]
      rfl
    dsimp only [res]
    rw [hOrd, hIdx, hExt, hSortEq]
    unfold Ixon.CheckOrder.wholeEnv
    dsimp only [store, evidence, records, look, roles, first]
    subst hInput
    rfl
  return ⟨res, hEq⟩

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

private def prepareRecordsFastCore (artifact : Ixon.Env) (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (vbMap : Std.HashMap Address VerifiedBlob)
    (workers : Nat) (persist : Bool)
    (phaseLog : Bool := false)
    (preSorted? : Option (PreSortedEnv artifact) := none) :
    IO (Except Artifact.Error (Option (FastPrepared artifact limits))) := do
  let t0 ← IO.monoMsNow
  match hrb : artifact.roleBinding with
  | none => return .error .missingBinding
  | some raw =>
    let binding : Ix.Kernel.Admission.Binding := ⟨raw.address, raw.bytes⟩
    let ⟨rawRecords, hRawEq, blobs, hBlobsEq⟩ :
        (rawR : Array (Address × ByteArray)) ×
        PLift (rawR = (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
          fun x y => x.1.cmpBytes y.1 == .lt) ×
        (bl : List (Address × ByteArray)) ×
        PLift (bl = (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList) :=
      match preSorted? with
      | some ps => ⟨ps.rawTask.get, ⟨ps.hRaw⟩, ps.blobsTask.get, ⟨ps.hBlobs⟩⟩
      | none =>
        let blobsTask := runPar workers fun _ =>
          (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList
        let rawR := (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
          fun x y => x.1.cmpBytes y.1 == .lt
        ⟨rawR, ⟨rfl⟩, blobsTask.get, ⟨runPar_get workers _⟩⟩
    have hRawEq' : rawRecords = (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
        fun x y => x.1.cmpBytes y.1 == .lt := hRawEq.down
    have hBlobsEq' : blobs = (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList :=
      hBlobsEq.down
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
      match hadm : admitBinding Address.admissionHash binding with
      | .error e =>
        match preTask.get.1 with
        | .error e' => return .error (.bytes e')
        | .ok () =>
          match preTask.get.2.1 with
          | .error e' => return .error (.bytes e')
          | .ok () => return .error (.binding e)
      | .ok table =>
        match hlvl : admitLevels constants with
        | .error e =>
          match preTask.get.1 with
          | .error e' => return .error (.bytes e')
          | .ok () =>
            match preTask.get.2.1 with
            | .error e' => return .error (.bytes e')
            | .ok () => return .error (.admission e)
        | .ok () =>
          let t2 ← IO.monoMsNow
          let store : RecordStore := constants.foldl (fun m (a, c) => m.insert a c) {}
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
              match hrp : readPrelude table preRecords #[] blobs with
              | .error e =>
                match preTask.get.1 with
                | .error e' => return .error (.bytes e')
                | .ok () =>
                  match preTask.get.2.1 with
                  | .error e' => return .error (.bytes e')
                  | .ok () => return .error (.prelude e)
              | .ok pre =>
                match hcps : checkPreludeShape pre with
                | .error e =>
                  match preTask.get.1 with
                  | .error e' => return .error (.bytes e')
                  | .ok () =>
                    match preTask.get.2.1 with
                    | .error e' => return .error (.bytes e')
                    | .ok () => return .error (.prelude e)
                | .ok () =>
                  match hcfr : checkFallbackRecursors pre with
                  | .error e =>
                    match preTask.get.1 with
                    | .error e' => return .error (.bytes e')
                    | .ok () =>
                      match preTask.get.2.1 with
                      | .error e' => return .error (.bytes e')
                      | .ok () => return .error (.prelude e)
                  | .ok () =>
                    match hcpp : Artifact.checkPreludePinned table preRecords with
                    | .error e =>
                      match preTask.get.1 with
                      | .error e' => return .error (.bytes e')
                      | .ok () =>
                        match preTask.get.2.1 with
                        | .error e' => return .error (.bytes e')
                        | .ok () => return .error e
                    | .ok () =>
                      let t3 ← IO.monoMsNow
                      have hStoreInput : store = constants.toArray.foldl (fun m (a, c) => m.insert a c) {} := by
                        rw [← Array.foldl_toList]
                      let ⟨order, hOrderEq⟩ ← wholeEnvParIO table pre constants store hStoreInput
                        workers persist phaseLog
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
                              if persist && workers > 1 then
                                markPersistentAny store
                                markPersistentAny order
                              -- Overlap `checkOrderVcPar` (direct over `order : Array Address`,
                              -- zero `chunksOfList` copy!) with `Artifact.materializeOrderPar` on multi-T.
                              let chkOrderTask? : Option { t : Task Bool // t.get = checkOrderVcPar workers limits artifact vcMap order } :=
                                if workers > 1 then
                                  some ⟨runPar workers fun _ => checkOrderVcPar workers limits artifact vcMap order,
                                    runPar_get workers _⟩
                                else none
                              match hmatPar : Artifact.materializeOrderPar workers artifact store order with
                              | .error e =>
                                if let some ⟨ct, _⟩ := chkOrderTask? then let _ := ct.get
                                return .error e
                              | .ok (ordered, decoded) =>
                                have hmat : Artifact.materializeOrder artifact store order = .ok (ordered, decoded) :=
                                  (Artifact.materializeOrderPar_eq workers artifact store order).symm.trans hmatPar
                                let t5 ← IO.monoMsNow
                                if phaseLog then
                                  IO.eprintln s!"[whole-fast] prep: sort+pre={t1 - t0}ms \
match={t2 - t1}ms store+prelude={t3 - t2}ms wholeEnv={t4 - t3}ms mat={t5 - t4}ms"
                                let hints := Hints.ofStore store artifact.anonHints
                                let input : Artifact.PreparedRecords := {
                                  prepared := { binding, table, pre, records := ordered, blobs, hints }
                                  constants := decoded
                                }
                                have hPrep : Artifact.prepareRecords artifact limits = .ok input := by
                                  unfold Artifact.prepareRecords Artifact.prepareRecordsFor
                                  dsimp only [binding, store, hints, input] at *
                                  rw [← hRawEq', ← hBlobsEq']
                                  simp only [hrb, hpre, huniq, hAuth, hadm, hDecW, hlvl, hcb, hpr,
                                    hrp, hcps, hcfr, hcpp, ← hOrderEq, hsz, hmat,
                                    bind, Except.bind, Except.mapError, pure, Except.pure,
                                    ite_true]
                                have hStoreP : ∀ a c, store[a]? = some c →
                                    vcMap[a]?.map (VerifiedConst.const) = some c :=
                                  foldl_insert_mem_prop constants {}
                                    (fun _ _ h => by simp at h) hRawIn
                                have hMatSound := materializeOrder_sound artifact store order hmat hStoreP
                                let hOrdOpt : Option (PLift (AllVerified limits ordered decoded)) :=
                                  match chkOrderTask? with
                                  | some ⟨ct, hct⟩ =>
                                    if hchk : ct.get = true then
                                      have hVcAll := checkOrderVcPar_sound workers limits artifact vcMap order (hct ▸ hchk)
                                      some ⟨allVerified_of_checkOrderVc hMatSound.1 hMatSound.2.1
                                        (fun i hi => hVcAll ordered[i].1 (hMatSound.2.2.2 i hi))⟩
                                    else none
                                  | none =>
                                    if hchk : checkOrderedRawGo limits vcMap ordered = true then
                                      some ⟨allVerified_of_checkOrderedRaw hchk hMatSound.1
                                        (fun i hi hi' => let h := hMatSound.2.1 i hi hi'; ⟨h.1, h.2.1⟩)⟩
                                    else none
                                match hOrdOpt with
                                | some ⟨hOrd⟩ =>
                                  let t6 ← IO.monoMsNow
                                  if phaseLog then
                                    IO.eprintln s!"[whole-fast]   match2={t6 - t5}ms"
                                  if persist && rawRecords.size > 4096 then
                                    keepAlive store
                                    keepAlive rawRecords
                                    keepAlive order
                                  return .ok (some ⟨input, hPrep, hOrd, hBlobs, hadm, hMatSound.2.2.1⟩)
                                | none => return .ok none
                            else
                              return .error (.coverage "record order does not cover the artifact")

def prepareRecordsFastIO (artifact : Ixon.Env) (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (vbMap : Std.HashMap Address VerifiedBlob)
    (workers : Nat := limits.workers.getD 32)
    (persist : Bool := workers > 1)
    (phaseLog : Bool := false)
    (preSorted? : Option (PreSortedEnv artifact) := none) :
    IO (Except Artifact.Error (FastPrepared artifact limits)) := do
  match ← prepareRecordsFastCore artifact limits vcMap vbMap workers persist phaseLog preSorted? with
  | .error e => return .error e
  | .ok (some fp) => return .ok fp
  | .ok none =>
    let rawRecords := artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)
    let blobs := artifact.blobs.toArray
    match buildVerifiedCaches limits rawRecords blobs workers with
    | some (vc', vb') =>
      match ← prepareRecordsFastCore artifact limits vc' vb' workers persist phaseLog preSorted? with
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

/-! ## Single-Pass Certified Tiered & Logical Admission -/

/-- Single-pass certified tiered admission: runs `partitionTier`, `fenceOf`,
`readStreamParIO`, `checkDeclsIO`, `readTier`, and `checkTierC` ONCE each,
producing a genuine `Artifact.TierReceipt artifact limits` plus its partition
and equality `receipt.prepared = fp.input.prepared`. -/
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
      -- Mark `recArr` persistent once, then overlap `streamContextParCoreIO` Stage 1
      -- (pre-sized `recordMapFastNodup`, `knownFast`, `fm+blobMap+lits`) with
      -- `fenceOfPar` and `preUniqTask`, followed by Stage 2 (`buildIndex` ||
      -- `keysByAddressFast` || `keysAddressFast`)!
      have hLogicalNodup : (logical.map Prod.fst).Nodup := by
        have h0 := partitionTier_fst_nodup fp.hNodup
        simpa [hpart'] using h0
      let recArr := logical.toArray
      have hRecNodup : (recArr.toList.map Prod.fst).Nodup := by
        simpa [recArr] using hLogicalNodup
      if persist && workers > 1 then
        markPersistentAny recArr
      let preUniqTask := runPar workers fun _ =>
        (preflight limits p.records p.blobs, uniqueKeys p.records p.blobs)
      let (cxPre, ⟨fenceRes, hFenceEq⟩) ← streamContextParCoreIO p.table p.pre logical recArr rfl p.blobs p.hints.lookup
        workers persist phaseLog (some ⟨hRecNodup⟩) (fun _ => fenceOfPar workers recArr tier)
      match hfencePar : fenceRes with
      | some (a, dep) =>
        let _ := preUniqTask.get
        return .error (.admission (.fence a dep))
      | none =>
        have hfence : fenceOf logical tier = none := by
          have h1 : fenceOf recArr.toList tier = none :=
            (fenceOfPar_eq workers recArr tier).symm.trans (hFenceEq.symm.trans hfencePar)
          simpa [recArr] using h1
        let t1 ← IO.monoMsNow
        let ⟨readRes, hReadEq⟩ ← readStreamParCoreIO p.table p.pre logical p.blobs p.hints.lookup
          workers persist phaseLog (some (cxPre, ⟨recArr, rfl⟩)) (some ⟨hLogicalNodup⟩)
        let t2 ← IO.monoMsNow
        match hrr : readRes with
        | .error e =>
          let _ := preUniqTask.get
          return .error (.preparation (.admission e))
        | .ok (ev, decls) =>
          have hRead : readStream Address.admissionHash p.table p.pre logical p.blobs p.hints.lookup =
              .ok (ev, decls) := hReadEq.symm.trans hrr
          let prepDecls := Ix.Kernel.Frontend.preparePrelude p.pre.ix decls
          let t2a ← IO.monoMsNow
          match hev : Artifact.checkEvidence p.table ev prepDecls with
          | .error e =>
            let _ := preUniqTask.get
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
              dsimp only [p, prepDecls] at hRead hev ⊢
              simp only [bind, Except.bind, Except.mapError, hpart', hlen, hfence,
                hRead, hev, pure, Except.pure, ite_true]
            let t2b ← IO.monoMsNow
            match p.admitPins pins with
            | .error e =>
              let _ := preUniqTask.get
              return .error (.preparation e)
            | .ok () =>
              have hPreUniq : preUniqTask.get = (preflight limits p.records p.blobs, uniqueKeys p.records p.blobs) :=
                runPar_get workers _
              match hpreBT : preUniqTask.get.1 with
              | .error e => return .error (.admission (.entry (Admission.Error.ofBytes e)))
              | .ok () =>
                have hpreB : preflight limits p.records p.blobs = .ok () := by
                  rw [hPreUniq] at hpreBT; exact hpreBT
                match huniqBT : preUniqTask.get.2 with
                | .error e => return .error (.admission (.entry (Admission.Error.ofBytes e)))
                | .ok () =>
                  have huniqB : uniqueKeys p.records p.blobs = .ok () := by
                    rw [hPreUniq] at huniqBT; exact huniqBT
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
                    -- Spawn deferred statement Merkle tasks NOW (right as Phase A starts)
                    -- so they execute on idle cores during serial `commitWindow` instead of
                    -- contending with `streamContextParIO` / `fenceOfPar` / `readRecordsParIO`!
                    onBeforePhaseA
                    -- Spawn tier reading only AFTER `checkDeclsIO` finishes Phase A
                    -- and single-threaded `markPersistentAny eRes.fe.idx`/`eRes.pend`,
                    -- overlapping Phase B without ever racing with `markPersistentAny`.
                    let tierFn : Unit →
                        { res : Except (Nat × ReadError) (Array (Nat × Tier.TierDecl .anon)) //
                          res = readTier (streamContext Address.admissionHash p.table p.pre
                            fp.input.constants p.blobs p.hints.lookup) tier } :=
                      fun _ =>
                        let ⟨tierCx, hTierCx⟩ := buildTierCtxFast p.table p.pre
                          fp.input.constants fp.hNodup p.blobs p.hints.lookup
                          cxPre.blobMap cxPre.hBlobMap
                        ⟨readTier tierCx tier, hTierCx.readTier_congr tier⟩
                    let tierTaskRef : IO.Ref (Option
                        (Task { res : Except (Nat × ReadError) (Array (Nat × Tier.TierDecl .anon)) //
                          res = readTier (streamContext Address.admissionHash p.table p.pre
                            fp.input.constants p.blobs p.hints.lookup) tier })) ← IO.mkRef none
                    let onPhaseBStart : IO Unit := do
                      tierTaskRef.set (some (runPar workers tierFn))
                    match ← checkDeclsIO ev prepDecls limits.fold workers persist phaseLog onPhaseBStart with
                    | .error (e, idx) =>
                      if let some t ← tierTaskRef.get then
                        let _ := t.get
                      return .error (.admission (.entry (.kernel e idx)))
                    | .ok cRes =>
                      let logicalEnv := cRes.fe.env
                      let hDecls := cRes.hDecls
                      let t3 ← IO.monoMsNow
                      let tierTask ← match ← tierTaskRef.get with
                        | some t => pure t
                        | none => pure (runPar workers tierFn)
                      let ⟨tierRes, hTierRes⟩ := tierTask.get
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
                              simp only [bind, Except.bind, Except.mapError]
                              exact congrArg (Except.mapError _) hDecls
                            rw [hCW]
                            dsimp only [Except.mapError, bind, Except.bind]
                            rw [hrt]
                            dsimp only [Except.mapError, bind, Except.bind]
                            rw [hct]
                            rfl
                          if shouldKeepAlive persist recArr.size then
                            keepAlive recArr
                            keepAlive cxPre
                            keepAlive decls
                            keepAlive prepDecls
                            keepAlive tds
                          return .ok (⟨⟨p, logicalEnv, ts, hPrepTiered, hChecked⟩, rfl⟩,
                            ⟨(logical, tier), hpart⟩, cRes.fe)
    else
      return .error (.preparation (.coverage "tier partition does not cover every input record"))

/-- Single-pass certified logical (non-tiered) admission: runs `readStreamParIO`
and `checkDeclsIO` ONCE, producing a genuine `Artifact.Receipt artifact limits`. -/
def checkLogicalFastIO (artifact : Ixon.Env) (limits : Limits)
    (fp : FastPrepared artifact limits) (pins : RolePins)
    (workers : Nat) (persist : Bool) (phaseLog : Bool := false) :
    IO (Except Artifact.Error
      ({ receipt : Artifact.Receipt artifact limits //
          receipt.prepared = fp.input.prepared } × FEnv .anon)) := do
  let p := fp.input.prepared
  let t0 ← IO.monoMsNow
  match hpreB : preflight limits p.records p.blobs with
  | .error e => return .error (.admission (Admission.Error.ofBytes e))
  | .ok () =>
    match huniqB : uniqueKeys p.records p.blobs with
    | .error e => return .error (.admission (Admission.Error.ofBytes e))
    | .ok () =>
      match hadmB : admitBinding Address.admissionHash p.binding with
      | .error e => return .error (.admission (.binding e))
      | .ok t' =>
        have htEq : t' = p.table :=
          Except.ok.inj (hadmB.symm.trans fp.hAdmit)
        let ⟨readRes, hReadEq⟩ ← readStreamParCoreIO p.table p.pre fp.input.constants p.blobs p.hints.lookup
          workers persist phaseLog none (some ⟨fp.hNodup⟩)
        let t1 ← IO.monoMsNow
        match hrr : readRes with
        | .error e => return .error (.admission e)
        | .ok (ev, decls) =>
          have hRead : readStream Address.admissionHash p.table p.pre fp.input.constants
              p.blobs p.hints.lookup = .ok (ev, decls) := hReadEq.symm.trans hrr
          let prepDecls := Ix.Kernel.Frontend.preparePrelude p.pre.ix decls
          have hAuthB : authenticate Address.admissionHash p.records p.blobs = .ok () :=
            authenticate_ok_of_none (fp.hOrd.firstMismatch_none 0) fp.hBlobs
          have hDecB : decodeWithin limits p.records = .ok fp.input.constants :=
            fp.hOrd.decodeWithin_ok
          have hPW : prepareWith Address.admissionHash p.binding p.pre limits p.records p.blobs
              p.hints.lookup = .ok (ev, prepDecls) := by
            unfold prepareWith
            simp only [hpreB, huniqB, hAuthB, hadmB, hDecB, bind, Except.bind, Except.mapError]
            rw [htEq, hRead]
            rfl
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
              match ← checkDeclsIO ev prepDecls limits.fold workers persist phaseLog with
              | .error (e, idx) => return .error (.admission (.kernel e idx))
              | .ok cRes =>
                let target := cRes.fe.env
                have hDecls := cRes.hDecls
                have hChecked : checkBytesWith Address.admissionHash p.binding p.pre limits
                    p.records p.blobs p.hints.lookup = .ok target := by
                  unfold checkBytesWith
                  simp only [hPW, bind, Except.bind, Except.mapError, hDecls, target]
                if shouldKeepAlive persist decls.size then
                  keepAlive decls
                  keepAlive prepDecls
                return .ok (⟨⟨p, target, hPrep, hChecked⟩, rfl⟩, cRes.fe)

/-! ## Parallel `Merkle.root` Proved Equal to `Ix.HostAdmission.Merkle.root` -/

private def mapParList {α β : Type} (workers : Nat) (f : α → β) (xs : List α) : List β :=
  if workers ≤ 1 || xs.length ≤ 512 then
    xs.map f
  else
    let chunk := Nat.max 256 ((xs.length + workers - 1) / workers)
    let tasks := (chunksOfList (chunk - 1) xs).map fun c => Task.spawn fun _ => c.map f
    (tasks.map Task.get).flatten

private theorem map_flatten_eq {α β : Type} (f : α → β) :
    ∀ (cs : List (List α)), (cs.map fun c => c.map f).flatten = cs.flatten.map f
  | [] => rfl
  | c :: rest => by rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, map_flatten_eq f rest]

private theorem mapParList_eq {α β : Type} (workers : Nat) (f : α → β) (xs : List α) :
    mapParList workers f xs = xs.map f := by
  unfold mapParList
  split
  · rfl
  · simp only [List.map_map, Function.comp_def, spawn_get_eq]
    rw [map_flatten_eq, chunksOfList_flatten]

private theorem nextSpec_append_even : ∀ (l₁ l₂ : List Address),
    l₁.length % 2 = 0 →
    Ix.HostAdmission.Merkle.nextSpec (l₁ ++ l₂) =
      Ix.HostAdmission.Merkle.nextSpec l₁ ++ Ix.HostAdmission.Merkle.nextSpec l₂
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: rest, l₂, h => by
    have h' : rest.length % 2 = 0 := by simp at h; omega
    simp only [List.cons_append, Ix.HostAdmission.Merkle.nextSpec, nextSpec_append_even rest l₂ h']

private def chunksEven {α : Type} (pairs : Nat) : List α → List (List α)
  | [] => []
  | a :: l =>
    let k := 2 * (pairs + 1)
    (a :: l).take k :: chunksEven pairs ((a :: l).drop k)
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

private theorem nextSpec_chunksEven (pairs : Nat) :
    ∀ (xs : List Address),
      ((chunksEven pairs xs).map Ix.HostAdmission.Merkle.next).flatten =
        Ix.HostAdmission.Merkle.nextSpec xs
  | [] => by simp [chunksEven, Ix.HostAdmission.Merkle.nextSpec]
  | a :: l => by
    rw [chunksEven, List.map_cons, List.flatten_cons, Ix.HostAdmission.Merkle.next_eq,
      nextSpec_chunksEven pairs ((a :: l).drop (2 * (pairs + 1)))]
    by_cases hlen : 2 * (pairs + 1) ≤ (a :: l).length
    · have he : ((a :: l).take (2 * (pairs + 1))).length % 2 = 0 := by
        rw [List.length_take, Nat.min_eq_left hlen]; omega
      rw [← nextSpec_append_even _ _ he, List.take_append_drop]
    · have hge : (a :: l).length ≤ 2 * (pairs + 1) := Nat.le_of_not_le hlen
      rw [List.take_of_length_le hge, List.drop_of_length_le hge]
      simp [Ix.HostAdmission.Merkle.nextSpec]
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

private def nextPar (workers : Nat) (xs : List Address) : List Address :=
  if workers ≤ 1 || xs.length ≤ 512 then
    Ix.HostAdmission.Merkle.next xs
  else
    let pairs := Nat.max 128 ((xs.length / 2 + workers - 1) / workers)
    let tasks := (chunksEven (pairs - 1) xs).map fun c =>
      Task.spawn fun _ => Ix.HostAdmission.Merkle.next c
    (tasks.map Task.get).flatten

private theorem nextPar_eq (workers : Nat) (xs : List Address) :
    nextPar workers xs = Ix.HostAdmission.Merkle.next xs := by
  unfold nextPar
  split
  · rfl
  · simp only [List.map_map, Function.comp_def, spawn_get_eq]
    rw [nextSpec_chunksEven, Ix.HostAdmission.Merkle.next_eq]

private def treePar (workers : Nat) : List Address → Option Address
  | [] => none
  | [a] => some a
  | a :: b :: rest =>
    have hlt : (nextPar workers (a :: b :: rest)).length < (a :: b :: rest).length := by
      rw [nextPar_eq]; exact Ix.HostAdmission.Merkle.next_length_lt a b rest
    treePar workers (nextPar workers (a :: b :: rest))
termination_by xs => xs.length

private theorem treePar_eq (workers : Nat) (xs : List Address) :
    treePar workers xs = Ix.HostAdmission.Merkle.tree xs := by
  induction xs using Ix.HostAdmission.Merkle.tree.induct with
  | case1 => simp [treePar, Ix.HostAdmission.Merkle.tree]
  | case2 a => simp [treePar, Ix.HostAdmission.Merkle.tree]
  | case3 a b rest ih =>
    rw [treePar, Ix.HostAdmission.Merkle.tree, nextPar_eq]
    exact ih

private def merkleRootPar (workers : Nat) (addresses : Array Address) :
    Except String (Option Address) := do
  for address in addresses do
    unless address.hash.size == 64 do throw "host root: address width is not 64 bytes"
  let sorted := addresses.qsort fun a b => @BEq.beq Ordering instBEqOfDecidableEq (a.cmpBytes b) .lt
  let unique := sorted.foldl (fun (out : List Address) a =>
    if out.head? == some a then out else a :: out) [] |>.reverse
  return treePar workers (mapParList workers Ix.HostAdmission.Merkle.leaf unique)

private theorem merkleRootPar_eq (workers : Nat) (addresses : Array Address) :
    merkleRootPar workers addresses = Ix.HostAdmission.Merkle.root addresses := by
  unfold merkleRootPar Ix.HostAdmission.Merkle.root
  simp only [treePar_eq, mapParList_eq]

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

/-- Precomputed statement Merkle roots & uniqueness checks spawned BEFORE Phase A
so `statementOf` joins in `0 ms` after `checkTieredFastIO`/`checkLogicalFastIO`. -/
private structure TieredStmtPre (addresses : List Address)
    (logical : List Address) (typed : Array Address) where
  allTask : Task (Except Ix.HostAdmission.Error (Std.HashSet Address))
  hAll : allTask.get = Ix.HostAdmission.unique addresses
  partTask : Task (Except Ix.HostAdmission.Error (Std.HashSet Address))
  hPart : partTask.get = Ix.HostAdmission.unique (logical ++ typed.toList)
  rootTask : Task (Except String (Option Address))
  hRoot : rootTask.get = Ix.HostAdmission.Merkle.root addresses.toArray
  leftTask : Task (Except String (Option Address))
  hLeft : leftTask.get = Ix.HostAdmission.Merkle.root logical.toArray
  rightTask : Task (Except String (Option Address))
  hRight : rightTask.get = Ix.HostAdmission.Merkle.root typed
  specTask : Task (Except String Address)
  hSpec : specTask.get = Ix.SpecDigest.specDigest

private def spawnTieredStmtPre (addresses logical : List Address) (typed : Array Address)
    (workers : Nat) : TieredStmtPre addresses logical typed :=
  -- Keep background Merkle parallelism modest (`≤ 2` per tree) so `stmtPre`
  -- never oversubscribes the machine during `readRecordsParIO` / Phase A,
  -- while still finishing in ~150ms well before Phase B completes.
  let mWorkers := Nat.min 2 (Nat.max 1 (workers / 8))
  let allTask := runPar workers fun _ => Ix.HostAdmission.unique addresses
  let partTask := runPar workers fun _ => Ix.HostAdmission.unique (logical ++ typed.toList)
  let rootTask := runPar workers fun _ => merkleRootPar mWorkers addresses.toArray
  let leftTask := runPar workers fun _ => merkleRootPar mWorkers logical.toArray
  let rightTask := runPar workers fun _ => merkleRootPar mWorkers typed
  let specTask := runPar workers fun _ => Ix.SpecDigest.specDigest
  { allTask, hAll := runPar_get workers _
    partTask, hPart := runPar_get workers _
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
      let hasTier := constants.any fun (_, c) => isTierInfo c.info
      let addresses := receipt.prepared.records.map (·.1)
      match hallT : pre.allTask.get with
      | .error e => return .error e
      | .ok all =>
        have hall : Ix.HostAdmission.unique addresses = .ok all := pre.hAll.symm.trans hallT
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
            match hpartT : pre.partTask.get with
            | .error e => return .error e
            | .ok partition =>
              have hpartU : Ix.HostAdmission.unique
                  ((pt.1.1.map (·.1)) ++ (pt.1.2.map fun (_, a, _) => a).toList) = .ok partition :=
                pre.hPart.symm.trans hpartT
              if hcov : (partition.size == all.size && addresses.all partition.contains) = true then
                match hrootT : pre.rootTask.get with
                | .error e => return .error (.encoding e)
                | .ok none => return .error (.identity "host statement: no content root for an empty input")
                | .ok (some root) =>
                  have rootEq : Ix.HostAdmission.Merkle.root addresses.toArray = .ok (some root) :=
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
                      return .ok ⟨stmt, hStmt⟩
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
    (preSorted? : Option (PreSortedEnv artifact) := none) :
    IO (Except Ix.HostAdmission.Error (CertifyFastResult artifact limits)) := do
  let tC0 ← IO.monoMsNow
  unless artifact.assumptions.isEmpty do
    return .error (.identity "host statement: external artifact assumptions are unsupported")
  match ← prepareRecordsFastIO artifact limits vcMap vbMap workers persist phaseLog preSorted? with
  | .error e => return .error (.preparation e)
  | .ok fp =>
    let tMP0 ← IO.monoMsNow
    if phaseLog then
      IO.eprintln s!"[whole-fast]   after prepareRecordsFastIO: total={tMP0 - tC0}ms"
    -- Quiescent single-owner phase: `vcMap`/`vbMap` are no longer live and no
    -- background tasks inside `certifyFastIO` have been spawned yet. Mark
    -- `fp.input.prepared` persistent once here so every `Address`/blob/table/prelude
    -- object shared with `stmtPre`, `readStreamParIO`, and `tierReadTask` already
    -- has `m_rc == 0` before any parallel task starts.
    if persist && workers > 1 then
      markPersistentAny fp.input.prepared
    if fp.input.hasTier then
      -- Pre-spawn statement Merkle & uniqueness tasks ONLY over already-persistent
      -- address lists so they never race with `markPersistentAny` in `checkTieredFastIO`.
      let ptPre : { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
          pt = partitionTier fp.input.constants } := ⟨partitionTier fp.input.constants, rfl⟩
      let addrsPre := fp.input.prepared.records.map (·.1)
      let logicalPre := ptPre.1.1.map (·.1)
      let typedPre := ptPre.1.2.map fun (_, a, _) => a
      if persist && workers > 1 then
        markPersistentAny addrsPre
        markPersistentAny logicalPre
        markPersistentAny typedPre
      let stmtPreRef : IO.Ref (Option (TieredStmtPre addrsPre logicalPre typedPre)) ← IO.mkRef none
      let onBeforePhaseA : IO Unit := do
        let sp ← IO.lazyPure fun _ => spawnTieredStmtPre addrsPre logicalPre typedPre workers
        stmtPreRef.set (some sp)
      if phaseLog then
        IO.eprintln s!"[whole-fast] markP(prep)+ptPre={(← IO.monoMsNow) - tMP0}ms"
      let joinStmtPre : IO Unit := do
        if let some stmtPre ← stmtPreRef.get then
          let _ := stmtPre.allTask.get
          let _ := stmtPre.partTask.get
          let _ := stmtPre.rootTask.get
          let _ := stmtPre.leftTask.get
          let _ := stmtPre.rightTask.get
          let _ := stmtPre.specTask.get
          pure ()
      match ← checkTieredFastIO artifact limits fp pins workers persist phaseLog (some ptPre) onBeforePhaseA with
      | .error e =>
        joinStmtPre
        return .error (.tiered e)
      | .ok (⟨receipt, hPrepEq⟩, _pt, logicalFe) =>
        let tAfterTiered ← IO.monoMsNow
        if phaseLog then
          IO.eprintln s!"[whole-fast]   after checkTieredFastIO: elapsed={tAfterTiered - tC0}ms"
        let stmtPre ← match ← stmtPreRef.get with
          | some sp => pure sp
          | none => pure (spawnTieredStmtPre addrsPre logicalPre typedPre workers)
        have hOrd' : AllVerified limits receipt.prepared.records fp.input.constants :=
          hPrepEq ▸ fp.hOrd
        have hPreEq : receipt.prepared.records.map (·.1) = fp.input.prepared.records.map (·.1) :=
          congrArg (fun p => p.records.map (·.1)) hPrepEq
        let stmtPre' : TieredStmtPre (receipt.prepared.records.map (·.1))
            (ptPre.1.1.map (·.1)) (ptPre.1.2.map fun (_, a, _) => a) := hPreEq ▸ stmtPre
        match ← statementOfTieredPreIO artifact limits receipt fp.input.constants hOrd'
            ptPre stmtPre' phaseLog with
        | .error e =>
          joinStmtPre
          return .error e
        | .ok ⟨statement, hStmt⟩ =>
          let (tierAxioms, tierMain) := tierNoticeOfPartition artifact.main ptPre.1.2
          if shouldKeepAlive persist fp.input.constants.length then
            keepAlive fp
            keepAlive ptPre
            keepAlive stmtPre
            keepAlive addrsPre
            keepAlive logicalPre
            keepAlive typedPre
          if phaseLog then
            IO.eprintln s!"[whole-fast]   certifyFastIO pre-return: elapsed={(← IO.monoMsNow) - tC0}ms"
          return .ok { statement, checked := ⟨.tiered receipt, hStmt⟩, tierAxioms, tierMain,
                       logicalFe := some logicalFe }
    else
      match ← checkLogicalFastIO artifact limits fp pins workers persist phaseLog with
      | .error e =>
        return .error (.preparation e)
      | .ok (⟨receipt, hPrepEq⟩, logicalFe) =>
        have hOrd' : AllVerified limits (Ix.HostAdmission.Run.logical receipt).prepared.records fp.input.constants := by
          dsimp only [Ix.HostAdmission.Run.prepared]; rw [hPrepEq]; exact fp.hOrd
        match ← statementOfFastIO artifact limits (.logical receipt) fp.input.constants hOrd'
            none workers phaseLog with
        | .error e =>
          return .error e
        | .ok ⟨statement, hStmt⟩ =>
          if shouldKeepAlive persist fp.input.constants.length then
            keepAlive fp
          return .ok { statement, checked := ⟨.logical receipt, hStmt⟩, tierAxioms := #[], tierMain := none,
                       logicalFe := some logicalFe }

end Ix.KernelCheck.WholeFast
