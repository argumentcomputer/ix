import IxCC.X86.Avx2.LowerVec

/-!
# Zero-Copy `ByteSlice` Views over `ByteArray` (`IxCC.X86.Avx2.ByteSlice`)

Provides a strictly pure Lean (`zero extern`, `zero unsafe`, `zero partial`) zero-copy
view `ByteSlice` over an immutable `ByteArray`:
- `data : ByteArray`, `offset : Nat`, `len : Nat`, `hbound : offset + len ≤ data.size`.
- O(1) zero-copy `ofByteArray`, `subslice`, `subslice?`, `splitAt`, `splitAtExact?`,
  `get`, `get?`.
- Direct zero-copy little-endian vector reads `readVec128?`, `readVec256?`, `readVec512?`
  (plus `readVec128`, `readVec256`, `readVec512` and `takeVec512?`) reading straight out
  of `data` with no intermediate `ByteArray` slice or `List` allocation.
- Formal soundness theorems: `toByteArray_subslice`, `splitAt_append`,
  `readVec128?_eq_ofLanes8`, `readVec256?_eq_ofLanes8`, `readVec512?_eq_ofLanes8`,
  `lane8_readVec512?`, and `readVec512?_subslice`.
-/

set_option autoImplicit false

namespace IxCC.X86.Avx2

open IxCC.X86.Avx2.Avx512

/-- Zero-copy immutable view over the byte range `[offset, offset + len)` of `data`. -/
structure ByteSlice where
  data : ByteArray
  offset : Nat
  len : Nat
  hbound : offset + len ≤ data.size

namespace ByteSlice

/-- Empty zero-copy slice. -/
def empty : ByteSlice :=
  { data := ByteArray.empty, offset := 0, len := 0, hbound := by simp }

/-- View covering the entire `ByteArray` without copying. -/
def ofByteArray (ba : ByteArray) : ByteSlice :=
  { data := ba, offset := 0, len := ba.size, hbound := by omega }

/-- Whether the slice has length `0`. -/
def isEmpty (s : ByteSlice) : Bool := s.len == 0

/-- Bounds-checked direct byte read from `s.data` with zero allocation. -/
def get (s : ByteSlice) (i : Fin s.len) : UInt8 :=
  s.data.data[s.offset + i.val]'(by
    have hb := s.hbound
    have hi := i.isLt
    change s.offset + i.val < s.data.data.size
    change s.offset + s.len ≤ s.data.data.size at hb
    omega)

/-- Optional direct byte read from `s.data` with zero allocation. -/
def get? (s : ByteSlice) (i : Nat) : Option UInt8 :=
  if h : i < s.len then some (s.get ⟨i, h⟩) else none

/-- Materialize the viewed byte range into a fresh `ByteArray` (specification/export only;
view operations never invoke this). -/
def toByteArray (s : ByteSlice) : ByteArray :=
  s.data.extract s.offset (s.offset + s.len)

/-- Zero-copy subslice `[start, start + length)` sharing `s.data`. -/
def subslice (s : ByteSlice) (start length : Nat) (h : start + length ≤ s.len) : ByteSlice :=
  { data := s.data
    offset := s.offset + start
    len := length
    hbound := by have := s.hbound; omega }

/-- Checked zero-copy subslice returning `none` when out of bounds. -/
def subslice? (s : ByteSlice) (start length : Nat) : Option ByteSlice :=
  if h : start + length ≤ s.len then some (s.subslice start length h) else none

/-- Total zero-copy split at `min k s.len`, returning two views sharing `s.data`. -/
def splitAt (s : ByteSlice) (k : Nat) : ByteSlice × ByteSlice :=
  let mid := min k s.len
  ( { data := s.data, offset := s.offset, len := mid,
      hbound := by have := s.hbound; omega },
    { data := s.data, offset := s.offset + mid, len := s.len - mid,
      hbound := by have := s.hbound; omega } )

/-- Exact zero-copy split at `k`, returning `none` if `k > s.len`. -/
def splitAtExact? (s : ByteSlice) (k : Nat) : Option (ByteSlice × ByteSlice) :=
  if h : k ≤ s.len then
    some ( { data := s.data, offset := s.offset, len := k,
             hbound := by have := s.hbound; omega },
           { data := s.data, offset := s.offset + k, len := s.len - k,
             hbound := by have := s.hbound; omega } )
  else
    none

/-- Total zero-copy little-endian 128-bit vector read straight from `s.data`. -/
def readVec128 (s : ByteSlice) (pos : Nat) (h : pos + 16 ≤ s.len) : Vec128 :=
  LowerVec.ofLanes8_128 fun i => s.get ⟨pos + i.val, by omega⟩

/-- Bounds-checked zero-copy little-endian 128-bit vector read straight from `s.data`. -/
def readVec128? (s : ByteSlice) (pos : Nat) : Option Vec128 :=
  if h : pos + 16 ≤ s.len then some (s.readVec128 pos h) else none

/-- Total zero-copy little-endian 256-bit vector read straight from `s.data`. -/
def readVec256 (s : ByteSlice) (pos : Nat) (h : pos + 32 ≤ s.len) : Vec256 :=
  ofLanes8 fun i => s.get ⟨pos + i.val, by omega⟩

/-- Bounds-checked zero-copy little-endian 256-bit vector read straight from `s.data`. -/
def readVec256? (s : ByteSlice) (pos : Nat) : Option Vec256 :=
  if h : pos + 32 ≤ s.len then some (s.readVec256 pos h) else none

/-- Total zero-copy little-endian 512-bit vector read straight from `s.data`. -/
def readVec512 (s : ByteSlice) (pos : Nat) (h : pos + 64 ≤ s.len) : Vec512 :=
  ofLanes8_512 fun i => s.get ⟨pos + i.val, by omega⟩

/-- Bounds-checked zero-copy little-endian 512-bit vector read straight from `s.data`. -/
def readVec512? (s : ByteSlice) (pos : Nat) : Option Vec512 :=
  if h : pos + 64 ≤ s.len then some (s.readVec512 pos h) else none

/-- Streaming zero-copy 64-byte read returning the vector and remaining tail view. -/
def takeVec512? (s : ByteSlice) : Option (Vec512 × ByteSlice) :=
  if h : 64 ≤ s.len then
    some (s.readVec512 0 (by omega), s.subslice 64 (s.len - 64) (by omega))
  else
    none

/-! ## Zero-Copy Preservation & Soundness Theorems -/

private theorem byteArray_extract_data (ba : ByteArray) (b e : Nat) :
    (ba.extract b e).data = ba.data.extract b e := by
  have hempty : (ByteArray.emptyWithCapacity 0).data = #[] := rfl
  simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, hempty,
    Array.extract_empty, Array.empty_append, Array.append_empty]
  by_cases h : b ≤ e
  · rw [show b + (e - b) = e by omega]
  · have h1 : e - b = 0 := by omega
    rw [h1, Nat.add_zero, Array.extract_eq_empty_of_le (Nat.min_le_left b ba.data.size),
      Array.extract_eq_empty_of_le (by omega)]

private theorem byteArray_ext_data {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a; cases b; cases h; rfl

theorem subslice_data (s : ByteSlice) (start length : Nat) (h : start + length ≤ s.len) :
    (s.subslice start length h).data = s.data := rfl

theorem splitAt_data (s : ByteSlice) (k : Nat) :
    (s.splitAt k).1.data = s.data ∧ (s.splitAt k).2.data = s.data := ⟨rfl, rfl⟩

theorem size_toByteArray (s : ByteSlice) : s.toByteArray.size = s.len := by
  have hb : s.offset + s.len ≤ s.data.data.size := s.hbound
  change (s.data.extract s.offset (s.offset + s.len)).data.size = s.len
  rw [byteArray_extract_data, Array.size_extract]
  omega

theorem get_toByteArray (s : ByteSlice) (i : Fin s.len) :
    s.toByteArray.data[i.val]'(by
      have := size_toByteArray s
      change i.val < s.toByteArray.size
      omega) = s.get i := by
  unfold toByteArray get
  simp only [byteArray_extract_data, Array.getElem_extract]

theorem toByteArray_ofByteArray (ba : ByteArray) :
    (ofByteArray ba).toByteArray = ba := by
  apply byteArray_ext_data
  unfold toByteArray ofByteArray
  rw [byteArray_extract_data, Nat.zero_add]
  exact Array.extract_eq_self_of_le (Nat.le_refl ba.data.size)

theorem toByteArray_subslice (s : ByteSlice) (start length : Nat)
    (h : start + length ≤ s.len) :
    (s.subslice start length h).toByteArray =
      s.toByteArray.extract start (start + length) := by
  have hb : s.offset + s.len ≤ s.data.data.size := s.hbound
  apply byteArray_ext_data
  unfold toByteArray subslice
  simp only [byteArray_extract_data, Array.extract_extract]
  congr 1 <;> omega

theorem splitAt_append (s : ByteSlice) (k : Nat) :
    (s.splitAt k).1.toByteArray ++ (s.splitAt k).2.toByteArray = s.toByteArray := by
  have hb : s.offset + s.len ≤ s.data.data.size := s.hbound
  apply byteArray_ext_data
  unfold splitAt toByteArray
  simp only [ByteArray.data_append, byteArray_extract_data]
  have hmid : s.offset + min k s.len + (s.len - min k s.len) = s.offset + s.len := by omega
  rw [hmid]
  exact Array.extract_append_extract
    (as := s.data.data) (i := s.offset) (j := s.offset + min k s.len) (k := s.offset + s.len)
    |>.trans (by congr 1 <;> omega)

theorem get?_eq_some_iff (s : ByteSlice) (i : Nat) (b : UInt8) :
    s.get? i = some b ↔ ∃ h : i < s.len, s.get ⟨i, h⟩ = b := by
  unfold get?
  by_cases h : i < s.len
  · simp [h]
  · simp [h]

theorem readVec128?_eq_ofLanes8 (s : ByteSlice) (pos : Nat) (h : pos + 16 ≤ s.len) :
    s.readVec128? pos =
      some (LowerVec.ofLanes8_128 fun i =>
        s.data.data[s.offset + pos + i.val]'(by
          have hb : s.offset + s.len ≤ s.data.data.size := s.hbound
          omega)) := by
  unfold readVec128? readVec128 get
  simp only [h, ↓reduceDIte, Option.some.injEq]
  congr 1; funext i; congr 1; omega

theorem readVec256?_eq_ofLanes8 (s : ByteSlice) (pos : Nat) (h : pos + 32 ≤ s.len) :
    s.readVec256? pos =
      some (ofLanes8 fun i =>
        s.data.data[s.offset + pos + i.val]'(by
          have hb : s.offset + s.len ≤ s.data.data.size := s.hbound
          omega)) := by
  unfold readVec256? readVec256 get
  simp only [h, ↓reduceDIte, Option.some.injEq]
  congr 1; funext i; congr 1; omega

theorem readVec512?_eq_ofLanes8 (s : ByteSlice) (pos : Nat) (h : pos + 64 ≤ s.len) :
    s.readVec512? pos =
      some (ofLanes8_512 fun i =>
        s.data.data[s.offset + pos + i.val]'(by
          have hb : s.offset + s.len ≤ s.data.data.size := s.hbound
          omega)) := by
  unfold readVec512? readVec512 get
  simp only [h, ↓reduceDIte, Option.some.injEq]
  congr 1; funext i; congr 1; omega

theorem readVec128?_none_of_gt (s : ByteSlice) (pos : Nat) (h : s.len < pos + 16) :
    s.readVec128? pos = none := by
  have hnot : ¬ (pos + 16 ≤ s.len) := by omega
  simp [readVec128?, hnot]

theorem readVec256?_none_of_gt (s : ByteSlice) (pos : Nat) (h : s.len < pos + 32) :
    s.readVec256? pos = none := by
  have hnot : ¬ (pos + 32 ≤ s.len) := by omega
  simp [readVec256?, hnot]

theorem readVec512?_none_of_gt (s : ByteSlice) (pos : Nat) (h : s.len < pos + 64) :
    s.readVec512? pos = none := by
  have hnot : ¬ (pos + 64 ≤ s.len) := by omega
  simp [readVec512?, hnot]

theorem lane8_readVec512? (s : ByteSlice) (pos : Nat) (h : pos + 64 ≤ s.len) (i : Fin 64) :
    ∃ v, s.readVec512? pos = some v ∧ lane8_512 v i = s.get ⟨pos + i.val, by omega⟩ := by
  refine ⟨s.readVec512 pos h, by simp [readVec512?, h], ?_⟩
  exact lane8_512_ofLanes8_512 _ i

theorem readVec512?_subslice (s : ByteSlice) (start length pos : Nat)
    (hsub : start + length ≤ s.len) (hpos : pos + 64 ≤ length) :
    (s.subslice start length hsub).readVec512? pos = s.readVec512? (start + pos) := by
  have hfull : start + pos + 64 ≤ s.len := by omega
  rw [readVec512?_eq_ofLanes8 _ pos hpos, readVec512?_eq_ofLanes8 s (start + pos) hfull]
  simp only [subslice, Option.some.injEq]
  congr 1; funext i; congr 1; omega

theorem takeVec512?_sound (s : ByteSlice) (h : 64 ≤ s.len) :
    ∃ v tail, s.takeVec512? = some (v, tail) ∧
      s.readVec512? 0 = some v ∧
      tail.data = s.data ∧
      tail.offset = s.offset + 64 ∧
      tail.len = s.len - 64 := by
  refine ⟨s.readVec512 0 (by omega), s.subslice 64 (s.len - 64) (by omega),
    by simp [takeVec512?, h],
    by simp [readVec512?, show 0 + 64 ≤ s.len by omega],
    rfl, rfl, rfl⟩

end ByteSlice

end IxCC.X86.Avx2
