/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP.Spec
import IxFP.Word
import IxFP.Bridge

/-!
# `IxNN.Tensor`: Deterministic Tensor Containers, `TensorBlobV1` Ingress, and Canonical `leftSplit`

Pure-Lean (`Init` + `IxFP`, zero Mathlib) tensor core for `IxNN`:

* Canonical tile/chunk geometry matching `IxCC.Sys.Thread.Model` and `B2M16`:
  `K_TILE = 16`, `CHUNK_SIZE = 256 = 16 * K_TILE`.
* Carbon `P1-3.1` IEEE-754 RNE `-0.0f` (`0x8000_0000`) additive identity for idle
  `F32` reduction slots, with machine-checked `add32v_negZero_right`,
  `add32v_negZero_left`, and negative control `add32v_negZero_posZero_flips_sign`.
* Typed bounds-checked tensor containers (`Shape`, `Tensor α`, `TensorF32`,
  `TensorBF16`, `TensorFP8`, `TensorI8`) with `batchRow` / `row`, `sliceBatch`,
  and `gatherRows`.
* `TensorBlobV1` (`0xE9 14`) header/flag/element ingress checks enforcing Carbon
  `P0-3.2` (`flags &&& 0x03 == 0x03` = `FLAG_FINITE_ONLY ||| FLAG_CANONICAL_QNAN`)
  and rejecting `flags = 0x02`, `sNaN`, non-canonical `qNaN`, `±∞`, `FP8` `0x7F`/`0xFF`,
  and `MX_E8M0` `0xFF`.
* Canonical power-of-2 `leftSplit` binary tree reduction (`leftSplitFold`,
  `bottomUpLeftSplit`, `chunkBySize`) with machine-checked:
  - `leftSplit_chunk_eq_seq`
  - `leftSplit_powerOfTwo_splitK_eq_seq`
  - `leftSplit_splitK_padded_negZero_eq_seq`
-/

set_option autoImplicit false

namespace IxNN

open IEEEFloat IxFP.Spec IxFP.Word IxFP.Bridge

/-! ## Canonical Geometry & IEEE-754 RNE `-0.0f` Additive Identity (`P1-3.1`) -/

/-- Canonical SIMD tile width matching `IxCC.Sys.Thread.Model` and `B2M16` (`K_TILE = 16`). -/
def K_TILE : Nat := 16

/-- Canonical reduction chunk size matching `IxCC.Sys.Thread.Model` and `B2M16` (`C = 256`). -/
def CHUNK_SIZE : Nat := 256

theorem CHUNK_SIZE_eq : CHUNK_SIZE = 16 * K_TILE := rfl
theorem CHUNK_SIZE_eq_pow2 : CHUNK_SIZE = 2 ^ 8 := rfl

/-- IEEE-754 `+0.0f` (`0x0000_0000`). -/
def f32PosZero : UInt32 := 0x0000_0000

/-- IEEE-754 `-0.0f` (`0x8000_0000`): unique two-sided additive identity for finite `F32`
under RNE (`x86Policy`), used for idle additive `F32` slots per Carbon `P1-3.1`. -/
def f32NegZero : UInt32 := 0x8000_0000

theorem f32NegZero_isFinite : (fromBits32 f32NegZero).isFinite = true := by decide
theorem f32PosZero_isFinite : (fromBits32 f32PosZero).isFinite = true := by decide
theorem add32v_negZero_negZero : add32v f32NegZero f32NegZero = f32NegZero := by decide

/-- Negative control (`P1-3.1`): `+0.0f` is NOT an additive identity on `-0.0f` under RNE,
because `(-0.0f) + (+0.0f) = +0.0f`, flipping the sign bit! -/
theorem add32v_negZero_posZero_flips_sign :
    add32v f32NegZero f32PosZero = f32PosZero ∧ f32PosZero ≠ f32NegZero := by decide

private theorem finite_zero_rat {f : Format} (s : Bool) :
    (Value.finite s 0 0 : Value f).rat = 0 := by
  unfold Value.rat Value.toRat? Value.sig; simp

private theorem finite_decode_fields_of_rat_zero {a : Bits Format.binary32}
    (hfin : a.isFinite = true) (hzero : (decode a).rat = 0) :
    decode a = .finite (decode a).sign 0 0 := by
  have hv := decode_valid a
  unfold Bits.isFinite at hfin
  generalize hd : decode a = v at hfin hzero hv
  cases v with
  | inf _ => simp [Value.isFinite] at hfin
  | nan _ _ => simp [Value.isFinite] at hfin
  | finite s be m =>
    have hq : (Value.finite s be m : Value Format.binary32).toRat? = some 0 := by
      unfold Value.rat at hzero; simp [Value.toRat?] at hzero ⊢; exact hzero
    have hsig : (Value.finite s be m : Value Format.binary32).sig = 0 := by
      rw [Value.toRat?_finite, Option.some.injEq, Rat.mul_assoc] at hq
      rcases Nat.eq_zero_or_pos (Value.finite s be m : Value Format.binary32).sig with h0 | hpos
      · exact h0
      · exfalso
        have hpos_r := Grid.natMul_pow_pos hpos (Value.finite s be m : Value Format.binary32).qexp
        cases s
        · simp only [Value.signRat, Bool.false_eq_true, ↓reduceIte, Rat.one_mul] at hq
          rw [hq] at hpos_r; exact Rat.lt_irrefl hpos_r
        · simp only [Value.signRat, ↓reduceIte] at hq
          have : ((Value.finite true be m : Value Format.binary32).sig : Rat) *
              2 ^ (Value.finite true be m : Value Format.binary32).qexp = 0 := by grind
          rw [this] at hpos_r; exact Rat.lt_irrefl hpos_r
    obtain ⟨rfl, rfl⟩ := Value.toRat?_sig_eq Format.binary32_wf hv hsig
    rfl

private theorem nan_propagate_two_none {f : Format} {a b : Bits f}
    (ha : a.isNaN = false) (hb : b.isNaN = false) :
    X86Float.NaN.propagate [a, b] = none := by
  unfold X86Float.NaN.propagate; simp [List.find?, ha, hb]

/-- **Carbon `P1-3.1` Right Additive Identity:** for EVERY finite `F32` `x`,
`add32v x (-0.0f) = x` bit-for-bit (preserving `-0.0f`, `+0.0f`, subnormals, and normals). -/
theorem add32v_negZero_right (x : UInt32) (hfin : (fromBits32 x).isFinite = true) :
    add32v x f32NegZero = x := by
  have ha : (fromBits32 x).isNaN = false := Bits.isNaN_eq_false_of_isFinite hfin
  have hb : (fromBits32 f32NegZero).isNaN = false := by decide
  have hdb : decode (fromBits32 f32NegZero) = .finite true 0 0 := by decide
  have hspec := add32_eq_spec (fromBits32 x) (fromBits32 f32NegZero)
  rw [toBits32_fromBits32, toBits32_fromBits32] at hspec
  unfold add32v
  rw [hspec]; dsimp only
  rw [X86Float.SSE.add_eq_cases, nan_propagate_two_none ha hb]; dsimp only
  rw [hdb]
  unfold Bits.isFinite at hfin
  cases hda : decode (fromBits32 x) with
  | nan _ _ => simp [hda, Value.isFinite] at hfin
  | inf _ => simp [hda, Value.isFinite] at hfin
  | finite sa ba ma =>
    dsimp only
    rw [finite_zero_rat true, Rat.add_zero]
    unfold IEEEFloat.Spec.finite
    by_cases hrz : (Value.finite sa ba ma : Value Format.binary32).rat = 0
    · rw [ite_eq_left hrz]
      have h0 := finite_decode_fields_of_rat_zero (by unfold Bits.isFinite; rw [hda]; rfl) (by rw [hda]; exact hrz)
      rw [hda] at h0
      have hba : ba = 0 := by cases h0; rfl
      have hma : ma = 0 := by cases h0; rfl
      subst hba; subst hma
      have hzs : IEEEFloat.Spec.sumZeroSign Format.binary32 .nearestEven
          (Value.finite sa 0 0) (Value.finite true 0 0) = sa := by cases sa <;> decide
      rw [hzs]
      have henc : encode (Value.zero sa : Value Format.binary32) = fromBits32 x := by
        change encode (Value.finite sa 0 0 : Value Format.binary32) = fromBits32 x
        rw [← hda, encode_decode]
      rw [henc, toBits32_fromBits32]
    · rw [ite_eq_right hrz]
      have hrr := roundBits_rat Format.binary32_wf .nearestEven (fromBits32 x)
        (by rw [hda]; rfl) (by rw [hda]; exact hrz)
      rw [hda] at hrr; rw [hrr]; exact toBits32_fromBits32 x

/-- **Carbon `P1-3.1` Left Additive Identity:** for EVERY finite `F32` `x`,
`add32v (-0.0f) x = x` bit-for-bit. -/
theorem add32v_negZero_left (x : UInt32) (hfin : (fromBits32 x).isFinite = true) :
    add32v f32NegZero x = x := by
  have ha : (fromBits32 f32NegZero).isNaN = false := by decide
  have hb : (fromBits32 x).isNaN = false := Bits.isNaN_eq_false_of_isFinite hfin
  have hda : decode (fromBits32 f32NegZero) = .finite true 0 0 := by decide
  have hspec := add32_eq_spec (fromBits32 f32NegZero) (fromBits32 x)
  rw [toBits32_fromBits32, toBits32_fromBits32] at hspec
  unfold add32v
  rw [hspec]; dsimp only
  rw [X86Float.SSE.add_eq_cases, nan_propagate_two_none ha hb]; dsimp only
  rw [hda]
  unfold Bits.isFinite at hfin
  cases hdb : decode (fromBits32 x) with
  | nan _ _ => simp [hdb, Value.isFinite] at hfin
  | inf _ => simp [hdb, Value.isFinite] at hfin
  | finite sb bb mb =>
    dsimp only
    rw [finite_zero_rat true, Rat.zero_add]
    unfold IEEEFloat.Spec.finite
    by_cases hrz : (Value.finite sb bb mb : Value Format.binary32).rat = 0
    · rw [ite_eq_left hrz]
      have h0 := finite_decode_fields_of_rat_zero (by unfold Bits.isFinite; rw [hdb]; rfl) (by rw [hdb]; exact hrz)
      rw [hdb] at h0
      have hbb : bb = 0 := by cases h0; rfl
      have hmb : mb = 0 := by cases h0; rfl
      subst hbb; subst hmb
      have hzs : IEEEFloat.Spec.sumZeroSign Format.binary32 .nearestEven
          (Value.finite true 0 0) (Value.finite sb 0 0) = sb := by cases sb <;> decide
      rw [hzs]
      have henc : encode (Value.zero sb : Value Format.binary32) = fromBits32 x := by
        change encode (Value.finite sb 0 0 : Value Format.binary32) = fromBits32 x
        rw [← hdb, encode_decode]
      rw [henc, toBits32_fromBits32]
    · rw [ite_eq_right hrz]
      have hrr := roundBits_rat Format.binary32_wf .nearestEven (fromBits32 x)
        (by rw [hdb]; rfl) (by rw [hdb]; exact hrz)
      rw [hdb] at hrr; rw [hrr]; exact toBits32_fromBits32 x

/-! ## `Shape` and Pure-Lean Tensor Containers -/

/-- Tensor shape descriptor (row-major dimensions). -/
structure Shape where
  dims : List Nat
  deriving DecidableEq, Repr, Inhabited

namespace Shape

def rank (s : Shape) : Nat := s.dims.length
def numel (s : Shape) : Nat := s.dims.foldl (· * ·) 1

def scalar : Shape := ⟨[]⟩
def vec (n : Nat) : Shape := ⟨[n]⟩
def mat (rows cols : Nat) : Shape := ⟨[rows, cols]⟩

@[simp] theorem numel_scalar : scalar.numel = 1 := rfl
@[simp] theorem numel_vec (n : Nat) : (vec n).numel = n := by simp [numel, vec]
@[simp] theorem numel_mat (rows cols : Nat) : (mat rows cols).numel = rows * cols := by
  simp [numel, mat]

/-- Row-major linear offset for 2D tensors `[rows, cols]`. -/
@[inline] def flatIndex2D (cols r c : Nat) : Nat := r * cols + c

theorem flatIndex2D_lt {rows cols r c : Nat} (hr : r < rows) (hc : c < cols) :
    flatIndex2D cols r c < rows * cols := by
  unfold flatIndex2D
  have h1 : (r + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols hr
  rw [Nat.succ_mul] at h1; omega

end Shape

/-- Extract contiguous row `b` of width `cols` from flat row-major storage. -/
def extractRow {α : Type} (data : Array α) (cols b : Nat) : Array α :=
  data.extract (b * cols) (b * cols + cols)

theorem extractRow_size {α : Type} (data : Array α) {rows cols b : Nat}
    (hsz : data.size = rows * cols) (hb : b < rows) :
    (extractRow data cols b).size = cols := by
  unfold extractRow
  have hle : b * cols + cols ≤ rows * cols := by
    have h1 : (b + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols hb
    rw [Nat.succ_mul] at h1; exact h1
  rw [Array.size_extract, hsz]; omega

theorem extractRow_getElem {α : Type} (data : Array α) {rows cols b k : Nat}
    (hsz : data.size = rows * cols) (hb : b < rows) (hk : k < cols) :
    (extractRow data cols b)[k]'(by rw [extractRow_size data hsz hb]; exact hk) =
      data[b * cols + k]'(by rw [hsz]; exact Shape.flatIndex2D_lt hb hk) := by
  simp [extractRow]

/-- Build a flat 2D array of size `rows * cols` from `(r, c) ↦ f r c`. -/
def arrayOfFn2D {α : Type} (rows cols : Nat) (f : Nat → Nat → α) : Array α :=
  Array.ofFn (n := rows * cols) fun idx => f (idx.val / cols) (idx.val % cols)

theorem arrayOfFn2D_size {α : Type} (rows cols : Nat) (f : Nat → Nat → α) :
    (arrayOfFn2D rows cols f).size = rows * cols := by simp [arrayOfFn2D]

theorem arrayOfFn2D_getElem {α : Type} (rows cols : Nat) (f : Nat → Nat → α)
    {r c : Nat} (hr : r < rows) (hc : c < cols) :
    (arrayOfFn2D rows cols f)[r * cols + c]'(by
      rw [arrayOfFn2D_size]; exact Shape.flatIndex2D_lt hr hc) = f r c := by
  have hpos : 0 < cols := Nat.lt_of_le_of_lt (Nat.zero_le c) hc
  simp only [arrayOfFn2D, Array.getElem_ofFn]
  have hdiv : (r * cols + c) / cols = r := by
    rw [Nat.mul_comm r cols, Nat.mul_add_div hpos, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod : (r * cols + c) % cols = c := by
    rw [Nat.mul_comm r cols, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  rw [hdiv, hmod]

theorem extractRow_arrayOfFn2D {α : Type} (rows cols : Nat) (f : Nat → Nat → α)
    {b : Nat} (hb : b < rows) :
    extractRow (arrayOfFn2D rows cols f) cols b = Array.ofFn (n := cols) (fun c => f b c.val) := by
  apply Array.ext
  · rw [extractRow_size _ (arrayOfFn2D_size rows cols f) hb, Array.size_ofFn]
  · intro k _ hk2
    have hk : k < cols := by simpa using hk2
    rw [extractRow_getElem _ (arrayOfFn2D_size rows cols f) hb hk, arrayOfFn2D_getElem rows cols f hb hk]
    simp

/-- Generic bounds-checked pure-Lean tensor container (`data.size = shape.numel`). -/
structure Tensor (α : Type) where
  shape : Shape
  data : Array α
  hSize : data.size = shape.numel
  deriving DecidableEq, Repr

/-- Deterministic `F32` tensor (`UInt32` bijective to `Bits Format.binary32`). -/
abbrev TensorF32 := Tensor UInt32
/-- Deterministic `BF16` tensor (`UInt16` bijective to `Bits Format.bfloat16`). -/
abbrev TensorBF16 := Tensor UInt16
/-- Deterministic OCP `FP8 E4M3FN` tensor (`UInt8` bijective to `BitVec 8`). -/
abbrev TensorFP8 := Tensor UInt8
/-- Deterministic two's-complement `INT8` tensor (`UInt8` bijective to `BitVec 8`). -/
abbrev TensorI8 := Tensor UInt8

namespace Tensor

def ofArray? {α : Type} (shape : Shape) (data : Array α) : Option (Tensor α) :=
  if h : data.size = shape.numel then some ⟨shape, data, h⟩ else none

def ofFn2D {α : Type} (rows cols : Nat) (f : Nat → Nat → α) : Tensor α :=
  ⟨Shape.mat rows cols, arrayOfFn2D rows cols f, by rw [arrayOfFn2D_size, Shape.numel_mat]⟩

def get? {α : Type} (t : Tensor α) (idx : Nat) : Option α := t.data[idx]?

def get2D? {α : Type} (t : Tensor α) (rows cols r c : Nat) : Option α :=
  if t.shape == Shape.mat rows cols && r < rows && c < cols then
    t.data[Shape.flatIndex2D cols r c]?
  else none

def get2D {α : Type} (t : Tensor α) {rows cols : Nat} (hShape : t.shape = Shape.mat rows cols)
    (r c : Nat) (hr : r < rows) (hc : c < cols) : α :=
  t.data[Shape.flatIndex2D cols r c]'(by
    rw [t.hSize, hShape, Shape.numel_mat]; exact Shape.flatIndex2D_lt hr hc)

/-- Slice row `b` (batch item `b`) of a 2D `[B, cols]` tensor. -/
def batchRow {α : Type} (t : Tensor α) (cols b : Nat) : Array α := extractRow t.data cols b

/-- Alias for `batchRow`. -/
abbrev row {α : Type} (t : Tensor α) (cols b : Nat) : Array α := t.batchRow cols b

theorem batchRow_size {α : Type} (t : Tensor α) {rows cols b : Nat}
    (hShape : t.shape = Shape.mat rows cols) (hb : b < rows) :
    (t.batchRow cols b).size = cols :=
  extractRow_size t.data (by rw [t.hSize, hShape, Shape.numel_mat]) hb

theorem batchRow_getElem {α : Type} (t : Tensor α) {rows cols b k : Nat}
    (hShape : t.shape = Shape.mat rows cols) (hb : b < rows) (hk : k < cols) :
    (t.batchRow cols b)[k]'(by rw [t.batchRow_size hShape hb]; exact hk) =
      t.get2D hShape b k hb hk :=
  extractRow_getElem t.data (by rw [t.hSize, hShape, Shape.numel_mat]) hb hk

theorem batchRow_ofFn2D {α : Type} (rows cols : Nat) (f : Nat → Nat → α) {b : Nat} (hb : b < rows) :
    (ofFn2D rows cols f).batchRow cols b = Array.ofFn (n := cols) (fun c => f b c.val) :=
  extractRow_arrayOfFn2D rows cols f hb

/-- Gather/permute rows from a `[B, cols]` tensor according to index array `perm`. -/
def gatherRows {α : Type} [Inhabited α] (t : Tensor α) (cols : Nat) (perm : Array Nat) : Tensor α :=
  ofFn2D perm.size cols fun j k =>
    let srcRow := perm[j]?.getD 0
    (t.batchRow cols srcRow)[k]?.getD default

theorem gatherRows_shape {α : Type} [Inhabited α] (t : Tensor α) (cols : Nat) (perm : Array Nat) :
    (t.gatherRows cols perm).shape = Shape.mat perm.size cols := rfl

theorem gatherRows_batchRow {α : Type} [Inhabited α] (t : Tensor α) {rows cols : Nat}
    (hShape : t.shape = Shape.mat rows cols) (perm : Array Nat)
    {j : Nat} (hj : j < perm.size) (hsrc : perm[j]'hj < rows) :
    (t.gatherRows cols perm).batchRow cols j = t.batchRow cols (perm[j]'hj) := by
  unfold gatherRows
  rw [batchRow_ofFn2D perm.size cols _ hj]
  apply Array.ext
  · rw [Array.size_ofFn, t.batchRow_size hShape hsrc]
  · intro k hk1 _
    have hk : k < cols := by simpa using hk1
    simp only [Array.getElem_ofFn, Array.getElem?_eq_getElem hj, Option.getD_some]
    have hsz : k < (t.batchRow cols (perm[j]'hj)).size := by
      rw [t.batchRow_size hShape hsrc]; exact hk
    rw [Array.getElem?_eq_getElem hsz, Option.getD_some]

/-- Contiguous batch chunk `[lo, hi)` of a `[B, cols]` tensor. -/
def sliceBatch {α : Type} [Inhabited α] (t : Tensor α) (cols lo hi : Nat) : Tensor α :=
  t.gatherRows cols (Array.ofFn (n := hi - lo) fun i => lo + i.val)

theorem sliceBatch_shape {α : Type} [Inhabited α] (t : Tensor α) (cols lo hi : Nat) :
    (t.sliceBatch cols lo hi).shape = Shape.mat (hi - lo) cols := by
  simp [sliceBatch, gatherRows, ofFn2D]

theorem sliceBatch_batchRow {α : Type} [Inhabited α] (t : Tensor α) {rows cols lo hi j : Nat}
    (hShape : t.shape = Shape.mat rows cols) (hhi : hi ≤ rows) (hj : j < hi - lo) :
    (t.sliceBatch cols lo hi).batchRow cols j = t.batchRow cols (lo + j) := by
  unfold sliceBatch
  have h := t.gatherRows_batchRow hShape (Array.ofFn (n := hi - lo) fun i => lo + i.val)
    (j := j) (by simpa using hj) (by simp; omega)
  simpa using h

end Tensor

/-! ## `TensorBlobV1` (`0xE9 14`) Header, Flag, & Ingress Checks (`P0-3.2`) -/

/-- Wire tag byte 0 of `TensorBlobV1` (`0xE9`). -/
def TENSOR_BLOB_TAG_0 : UInt8 := 0xE9
/-- Wire tag byte 1 of `TensorBlobV1` (`0x14`). -/
def TENSOR_BLOB_TAG_1 : UInt8 := 0x14
/-- Maximum supported rank matching `crates/ixon/src/tensor_blob.rs`. -/
def TENSOR_BLOB_MAX_RANK : Nat := 8
/-- Required 64-byte payload alignment matching `crates/ixon/src/tensor_blob.rs`. -/
def TENSOR_BLOB_PAYLOAD_ALIGN : Nat := 64
/-- Header flag bit 2: carries a 64-byte `B2M16` `blockScaleRef`. -/
def FLAG_HAS_BLOCK_SCALE_REF : UInt8 := 0x04
/-- Reserved header flag bits (`bits 3..7`, MUST be 0). -/
def FLAG_RESERVED_MASK : UInt8 := 0xF8

/-- Parsed `TensorBlobV1` (`0xE9 14`) header fields matching `crates/ixon/src/tensor_blob.rs`. -/
structure TensorBlobHeader where
  tag0 : UInt8
  tag1 : UInt8
  verMajor : UInt8
  verMinor : UInt8
  dtypeCode : UInt8
  flags : UInt8
  rank : UInt8
  dims : List Nat
  maxAbsBits : UInt64
  payloadLen : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Validate `maxAbsBits` encoding against `dtype` and `finiteOnly`
(exact match for `crates/ixon/src/tensor_blob.rs:199-250`). -/
def validateMaxAbsBits (dtype : TensorDType) (finiteOnly : Bool) (bits : UInt64) : Bool :=
  match dtype with
  | .f32 =>
    (bits &&& 0xFFFF_FFFF_8000_0000) == 0 && (!finiteOnly || (bits &&& 0x7F80_0000) != 0x7F80_0000)
  | .f64 =>
    (bits &&& 0x8000_0000_0000_0000) == 0 && (!finiteOnly || (bits &&& 0x7FF0_0000_0000_0000) != 0x7FF0_0000_0000_0000)
  | .bf16 =>
    (bits &&& 0xFFFF_FFFF_FFFF_8000) == 0 && (!finiteOnly || (bits &&& 0x7F80) != 0x7F80)
  | .f16 =>
    (bits &&& 0xFFFF_FFFF_FFFF_8000) == 0 && (!finiteOnly || (bits &&& 0x7C00) != 0x7C00)
  | .fp8E4m3fn =>
    (bits &&& 0xFFFF_FFFF_FFFF_FF80) == 0 && (!finiteOnly || bits != 0x7F)
  | .fp8E5m2 =>
    (bits &&& 0xFFFF_FFFF_FFFF_FF80) == 0 && (!finiteOnly || (bits &&& 0x7C) != 0x7C)
  | .mxE8m0 =>
    (bits &&& 0xFFFF_FFFF_FFFF_FF00) == 0 && (!finiteOnly || bits != 0xFF)
  | .nvfp4E2m1 => bits ≤ 0x07
  | .i8 | .i32 | .i64 => true

/-- Expected packed byte length for `numElems` elements of `dtype`. -/
def expectedPayloadLen (dtype : TensorDType) (numElems : Nat) : Nat :=
  match dtype.elemBytes? with
  | some w => numElems * w
  | none => (numElems / 2) + (numElems % 2)

/-- **Carbon `P0-3.2` Fail-Closed `TensorBlobV1` (`0xE9 14`) Header Gate:**
enforces tag `0xE9 14`, known `dtype`, zero reserved flags, AND
`flags &&& 0x03 == 0x03` (`TensorBlobFlags.wholeNetFiniteFlags` =
`FLAG_FINITE_ONLY ||| FLAG_CANONICAL_QNAN`), valid rank/dims, valid `maxAbsBits`,
and exact payload length! -/
def checkTensorBlobHeaderFinite (h : TensorBlobHeader) (expectedDType : TensorDType) : Bool :=
  h.tag0 == TENSOR_BLOB_TAG_0 &&
  h.tag1 == TENSOR_BLOB_TAG_1 &&
  TensorDType.fromCode? h.dtypeCode == some expectedDType &&
  (h.flags &&& FLAG_RESERVED_MASK) == 0 &&
  TensorBlobFlags.checkTensorHeaderFinite h.flags &&
  h.rank.toNat ≤ TENSOR_BLOB_MAX_RANK &&
  h.dims.length == h.rank.toNat &&
  validateMaxAbsBits expectedDType true h.maxAbsBits &&
  h.payloadLen.toNat == expectedPayloadLen expectedDType (Shape.numel ⟨h.dims⟩)

theorem checkTensorBlobHeaderFinite_implies_flags03 (h : TensorBlobHeader) (d : TensorDType)
    (hok : checkTensorBlobHeaderFinite h d = true) :
    (h.flags &&& TensorBlobFlags.wholeNetFiniteFlags) = TensorBlobFlags.wholeNetFiniteFlags ∧
    TensorBlobFlags.finiteOnly h.flags = true ∧
    TensorBlobFlags.canonicalQNaNOnly h.flags = true := by
  unfold checkTensorBlobHeaderFinite at hok
  simp only [Bool.and_eq_true] at hok
  have hfl : TensorBlobFlags.checkTensorHeaderFinite h.flags = true := hok.1.1.1.1.2
  have hboth := TensorBlobFlags.checkTensorHeaderFinite_implies_both h.flags hfl
  unfold TensorBlobFlags.checkTensorHeaderFinite at hfl
  exact ⟨eq_of_beq hfl, hboth.1, hboth.2⟩

/-- **Carbon `P0-3.2` Negative Control:** ANY `TensorBlobV1` header with `flags = 0x02`
(`FLAG_CANONICAL_QNAN` without `FLAG_FINITE_ONLY`) is unconditionally rejected! -/
theorem checkTensorBlobHeaderFinite_rejects_flags02 (h : TensorBlobHeader) (d : TensorDType)
    (hf : h.flags = 0x02) :
    checkTensorBlobHeaderFinite h d = false := by
  unfold checkTensorBlobHeaderFinite; rw [hf]
  have hrej : TensorBlobFlags.checkTensorHeaderFinite 0x02 = false :=
    TensorBlobFlags.checkTensorHeaderFinite_rejects_qnanOnly
  simp [hrej]

/-- Element-level `WholeNetFiniteNoNaN` ingress check for `BF16`. -/
@[inline] def checkWholeNetElemBF16 (flags : UInt8) (maxAbsBits : UInt64) (w : UInt16) : Bool :=
  TensorBlobFlags.checkTensorHeaderFinite flags &&
  ((w &&& 0x7F80) != 0x7F80) &&
  ((w &&& 0x7FFF).toUInt64 ≤ maxAbsBits)

/-- Element-level `WholeNetFiniteNoNaN` ingress check for `FP8 E4M3FN`
(rejects `0x7F` and `0xFF` NaNs and enforces `|w| ≤ maxAbsBits`). -/
@[inline] def checkWholeNetElemFP8 (flags : UInt8) (maxAbsBits : UInt64) (w : UInt8) : Bool :=
  TensorBlobFlags.checkTensorHeaderFinite flags &&
  ((w &&& 0x7F) != 0x7F) &&
  ((w &&& 0x7F).toUInt64 ≤ maxAbsBits)

/-- Element-level `WholeNetFiniteNoNaN` ingress check for `MX_E8M0` (rejects `0xFF` NaN!). -/
@[inline] def checkWholeNetElemE8M0 (flags : UInt8) (maxAbsBits : UInt64) (w : UInt8) : Bool :=
  TensorBlobFlags.checkTensorHeaderFinite flags && (w != 0xFF) && (w.toUInt64 ≤ maxAbsBits)

/-- Two's-complement unsigned magnitude of a signed `INT8` byte (in `[0, 128]`). -/
@[inline] def i8SignedAbs (w : UInt8) : UInt64 :=
  if (w &&& 0x80) != 0 then (256 - w.toNat).toUInt64 else w.toUInt64

/-- Element-level `WholeNetFiniteNoNaN` ingress check for `INT8`. -/
@[inline] def checkWholeNetElemI8 (flags : UInt8) (maxAbsBits : UInt64) (w : UInt8) : Bool :=
  TensorBlobFlags.checkTensorHeaderFinite flags && (i8SignedAbs w ≤ maxAbsBits)

private theorem nat_and_shifted_mask (x s m : Nat) :
    x &&& ((2 ^ m - 1) * 2 ^ s) = ((x / 2 ^ s) % 2 ^ m) * 2 ^ s := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, ← Nat.shiftLeft_eq (2 ^ m - 1) s, ← Nat.shiftLeft_eq ((x / 2 ^ s) % 2 ^ m) s,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hs : s ≤ i
  · simp only [decide_eq_true hs, Bool.true_and, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    by_cases hm : i - s < m
    · simp [hm, show s + (i - s) = i by omega]
    · simp [hm]
  · simp [hs]

theorem checkWholeNetElemBF16_finite (flags : UInt8) (maxAbsBits : UInt64) (w : UInt16)
    (h : checkWholeNetElemBF16 flags maxAbsBits w = true) :
    (decode (f := Format.bfloat16) w.toBitVec).isFinite = true := by
  unfold checkWholeNetElemBF16 at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have hne : (w &&& 0x7F80) ≠ 0x7F80 := h.1.2
  have hbe : Bits.bexp (f := Format.bfloat16) w.toBitVec ≠ Format.bfloat16.maxBExp := by
    intro heq
    apply hne
    apply UInt16.toNat_inj.mp
    have hm := nat_and_shifted_mask w.toNat 7 8
    have hbe' : (w.toNat / 2 ^ 7) % 2 ^ 8 = 255 := heq
    rw [UInt16.toNat_and]
    change w.toNat &&& ((2 ^ 8 - 1) * 2 ^ 7) = (2 ^ 8 - 1) * 2 ^ 7
    rw [hm, hbe']
  rw [IEEEFloat.decode_eq_decodeFields]
  unfold IEEEFloat.decodeFields
  simp [hbe, Value.isFinite]

theorem checkWholeNetElemFP8_finite (flags : UInt8) (maxAbsBits : UInt64) (w : UInt8)
    (h : checkWholeNetElemFP8 flags maxAbsBits w = true) :
    E4M3FN.isFinite w.toBitVec = true := by
  unfold checkWholeNetElemFP8 at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have hne : (w &&& 0x7F) ≠ 0x7F := h.1.2
  unfold E4M3FN.isFinite E4M3FN.isNaN
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  intro heq; apply hne; apply UInt8.toNat_inj.mp
  have h1 := congrArg BitVec.toNat heq; simpa [UInt8.toNat_and] using h1

/-- Whole-tensor `TensorBlobV1` (`0xE9 14`) ingress checks. -/
def validateTensorF32Ingress (hdr : TensorBlobHeader) (t : TensorF32) : Bool :=
  checkTensorBlobHeaderFinite hdr .f32 && (t.shape.dims == hdr.dims) &&
  t.data.all (TensorBlobFlags.checkWholeNetElemF32 hdr.flags hdr.maxAbsBits)

def validateTensorBF16Ingress (hdr : TensorBlobHeader) (t : TensorBF16) : Bool :=
  checkTensorBlobHeaderFinite hdr .bf16 && (t.shape.dims == hdr.dims) &&
  t.data.all (checkWholeNetElemBF16 hdr.flags hdr.maxAbsBits)

def validateTensorFP8Ingress (hdr : TensorBlobHeader) (t : TensorFP8) : Bool :=
  checkTensorBlobHeaderFinite hdr .fp8E4m3fn && (t.shape.dims == hdr.dims) &&
  t.data.all (checkWholeNetElemFP8 hdr.flags hdr.maxAbsBits)

def validateTensorI8Ingress (hdr : TensorBlobHeader) (t : TensorI8) : Bool :=
  checkTensorBlobHeaderFinite hdr .i8 && (t.shape.dims == hdr.dims) &&
  t.data.all (checkWholeNetElemI8 hdr.flags hdr.maxAbsBits)

theorem validateTensorF32Ingress_all_finite (hdr : TensorBlobHeader) (t : TensorF32)
    (hok : validateTensorF32Ingress hdr t = true) :
    ∀ (i : Nat) (hi : i < t.data.size),
      (fromBits32 (t.data[i]'hi)).isFinite = true ∧
      (fromBits32 (t.data[i]'hi)).isNaN = false ∧
      ((t.data[i]'hi) &&& 0x7FFF_FFFF).toUInt64 ≤ hdr.maxAbsBits := by
  unfold validateTensorF32Ingress at hok
  simp only [Bool.and_eq_true, Array.all_eq_true] at hok
  intro i hi
  have hsp := TensorBlobFlags.checkWholeNetElemF32_spec hdr.flags hdr.maxAbsBits (t.data[i]'hi) (hok.2 i hi)
  exact ⟨hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.2⟩

theorem validateTensorBF16Ingress_all_finite (hdr : TensorBlobHeader) (t : TensorBF16)
    (hok : validateTensorBF16Ingress hdr t = true) :
    ∀ (i : Nat) (hi : i < t.data.size),
      (decode (f := Format.bfloat16) (t.data[i]'hi).toBitVec).isFinite = true := by
  unfold validateTensorBF16Ingress at hok
  simp only [Bool.and_eq_true, Array.all_eq_true] at hok
  intro i hi
  exact checkWholeNetElemBF16_finite hdr.flags hdr.maxAbsBits (t.data[i]'hi) (hok.2 i hi)

theorem validateTensorFP8Ingress_all_finite (hdr : TensorBlobHeader) (t : TensorFP8)
    (hok : validateTensorFP8Ingress hdr t = true) :
    ∀ (i : Nat) (hi : i < t.data.size),
      E4M3FN.isFinite (t.data[i]'hi).toBitVec = true := by
  unfold validateTensorFP8Ingress at hok
  simp only [Bool.and_eq_true, Array.all_eq_true] at hok
  intro i hi
  exact checkWholeNetElemFP8_finite hdr.flags hdr.maxAbsBits (t.data[i]'hi) (hok.2 i hi)

/-! ## Canonical Power-of-2 `leftSplit` Reduction & Split-K Invariance (`P1-3.1`)

Matches `IxCC.Sys.Thread.Model` and `B2M16` definitionally. -/

def largestPow2LtAux : Nat → Nat → Nat → Nat
  | 0, acc, _ => acc
  | fuel + 1, acc, n => if 2 * acc < n then largestPow2LtAux fuel (2 * acc) n else acc

/-- Canonical `leftSplit` pivot: largest power of 2 strictly less than `n` (`1` for `n ≤ 2`). -/
def leftSplitMid (n : Nat) : Nat := if n ≤ 2 then 1 else largestPow2LtAux n 1 n

theorem leftSplitMid_spec_aux : ∀ (fuel acc n : Nat),
    0 < acc → acc < n → n ≤ acc * 2 ^ (fuel + 1) →
    (∃ k, largestPow2LtAux fuel acc n = acc * 2 ^ k) ∧
    largestPow2LtAux fuel acc n < n ∧ n ≤ 2 * largestPow2LtAux fuel acc n
  | 0, acc, n, _, hlt, hle => by
      simp only [largestPow2LtAux]; exact ⟨⟨0, by simp⟩, hlt, by simpa [Nat.mul_comm] using hle⟩
  | fuel + 1, acc, n, _, hlt, hle => by
      simp only [largestPow2LtAux]
      by_cases h2 : 2 * acc < n
      · simp only [h2, ↓reduceIte]
        have hle' : n ≤ (2 * acc) * 2 ^ (fuel + 1) := by
          have heq : acc * 2 ^ (fuel + 2) = (2 * acc) * 2 ^ (fuel + 1) := by
            rw [Nat.pow_succ (2 : Nat) (fuel + 1)]; simp [Nat.mul_assoc, Nat.mul_comm]
          exact Nat.le_trans hle (Nat.le_of_eq heq)
        obtain ⟨⟨k, hk⟩, hlt', hle''⟩ := leftSplitMid_spec_aux fuel (2 * acc) n (by omega) h2 hle'
        exact ⟨⟨k + 1, by rw [hk, Nat.pow_succ]; simp [Nat.mul_assoc, Nat.mul_comm]⟩, hlt', hle''⟩
      · simp only [h2, ↓reduceIte]; exact ⟨⟨0, by simp⟩, hlt, by omega⟩

theorem leftSplitMid_spec {n : Nat} (hn : 2 ≤ n) :
    (∃ k, leftSplitMid n = 2 ^ k) ∧ leftSplitMid n < n ∧ n ≤ 2 * leftSplitMid n := by
  unfold leftSplitMid
  by_cases h2 : n ≤ 2
  · simp only [h2, ↓reduceIte]
    have hn2 : n = 2 := by omega
    subst hn2
    exact ⟨⟨0, rfl⟩, by decide, by decide⟩
  · simp only [h2, ↓reduceIte]
    have hpow : n ≤ 1 * 2 ^ (n + 1) := by
      rw [Nat.one_mul]
      have hlt_pow : ∀ m, m < 2 ^ m := fun m => by
        induction m with | zero => decide | succ k ih => rw [Nat.pow_succ]; omega
      have h1 := hlt_pow n; have h2' : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
    obtain ⟨⟨k, hk⟩, hlt, hle⟩ := leftSplitMid_spec_aux n 1 n (by decide) (by omega) hpow
    exact ⟨⟨k, by simpa using hk⟩, hlt, hle⟩

theorem leftSplitMid_pos (n : Nat) : 1 ≤ leftSplitMid n := by
  unfold leftSplitMid
  by_cases h2 : n ≤ 2
  · simp [h2]
  · simp only [h2, ↓reduceIte]
    have hpow : ∀ fuel acc, 1 ≤ acc → 1 ≤ largestPow2LtAux fuel acc n := by
      intro fuel; induction fuel with
      | zero => intro acc ha; exact ha
      | succ _ ih => intro acc ha; simp only [largestPow2LtAux]; split; exact ih (2 * acc) (by omega); exact ha
    exact hpow n 1 (by decide)

theorem leftSplitMid_unique {n m : Nat} (hn : 2 ≤ n)
    (hpow : ∃ k, m = 2 ^ k) (hlt : m < n) (hle : n ≤ 2 * m) :
    m = leftSplitMid n := by
  obtain ⟨⟨k₂, hm₂⟩, hlt₂, hle₂⟩ := leftSplitMid_spec hn
  obtain ⟨k₁, hm₁⟩ := hpow
  have hlt_pow : ∀ a b, 2 ^ a < 2 ^ b → 2 * 2 ^ a ≤ 2 ^ b := by
    intro a b h
    have hab : a < b := by
      match Nat.lt_or_ge a b with
      | .inl h' => exact h'
      | .inr hge => have := Nat.pow_le_pow_right (n := 2) (by decide) hge; omega
    have hstep := Nat.pow_le_pow_right (n := 2) (by decide) hab; rw [Nat.pow_succ] at hstep; omega
  rw [hm₂] at hlt₂ hle₂; rw [hm₁] at hlt hle ⊢; rw [hm₂]
  by_cases h12 : 2 ^ k₁ < 2 ^ k₂
  · have := hlt_pow k₁ k₂ h12; omega
  · by_cases h21 : 2 ^ k₂ < 2 ^ k₁
    · have := hlt_pow k₂ k₁ h21; omega
    · omega

theorem leftSplitMid_half {n : Nat} (hn : 3 ≤ n) :
    leftSplitMid ((n + 1) / 2) = leftSplitMid n / 2 := by
  obtain ⟨⟨k, hk⟩, hlt, hle⟩ := leftSplitMid_spec (by omega : 2 ≤ n)
  have heven : leftSplitMid n = 2 * 2 ^ (k - 1) := by
    rw [hk]; cases k with | zero => simp at hk; omega | succ _ => simp only [Nat.add_sub_cancel, Nat.pow_succ]; omega
  rw [show leftSplitMid n / 2 = 2 ^ (k - 1) by omega]
  exact (leftSplitMid_unique (by omega) ⟨k - 1, rfl⟩ (by omega) (by omega)).symm

def leftSplitReduce {α : Type} (op : α → α → α) (zero : α) : Nat → List α → α
  | _, [] => zero
  | _, [x] => x
  | 0, x :: _ => x
  | fuel + 1, xs =>
      let mid := leftSplitMid xs.length
      op (leftSplitReduce op zero fuel (xs.take mid)) (leftSplitReduce op zero fuel (xs.drop mid))

/-- Canonical deterministic `leftSplit` binary tree reduction over `xs`. -/
def leftSplitFold {α : Type} (op : α → α → α) (zero : α) (xs : List α) : α :=
  leftSplitReduce op zero xs.length xs

theorem leftSplitReduce_fuel_indep {α : Type} (op : α → α → α) (zero : α) :
    ∀ (f₁ f₂ : Nat) (xs : List α), xs.length ≤ f₁ → xs.length ≤ f₂ →
      leftSplitReduce op zero f₁ xs = leftSplitReduce op zero f₂ xs
  | f₁, f₂, [], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | f₁, f₂, [_], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | 0, _, _ :: _ :: _, h1, _ => by simp at h1
  | _, 0, _ :: _ :: _, _, h2 => by simp at h2
  | f₁ + 1, f₂ + 1, a :: b :: rest, h1, h2 => by
      simp only [leftSplitReduce]
      have ⟨_, hmidLt, _⟩ := leftSplitMid_spec (by simp : 2 ≤ (a :: b :: rest).length)
      have hmidPos := leftSplitMid_pos (a :: b :: rest).length
      have htLen : ((a :: b :: rest).take (leftSplitMid (a :: b :: rest).length)).length =
          leftSplitMid (a :: b :: rest).length := List.length_take_of_le (by omega)
      have hdLen : ((a :: b :: rest).drop (leftSplitMid (a :: b :: rest).length)).length =
          (a :: b :: rest).length - leftSplitMid (a :: b :: rest).length := List.length_drop
      rw [leftSplitReduce_fuel_indep op zero f₁ f₂ _ (by omega) (by omega),
          leftSplitReduce_fuel_indep op zero f₁ f₂ _ (by omega) (by omega)]

@[simp] theorem leftSplitFold_nil {α : Type} (op : α → α → α) (zero : α) : leftSplitFold op zero [] = zero := rfl
@[simp] theorem leftSplitFold_singleton {α : Type} (op : α → α → α) (zero : α) (x : α) : leftSplitFold op zero [x] = x := rfl
theorem leftSplitFold_pair {α : Type} (op : α → α → α) (zero : α) (x y : α) : leftSplitFold op zero [x, y] = op x y := rfl

theorem leftSplitFold_split {α : Type} (op : α → α → α) (zero : α) (xs : List α)
    (hlen : 2 ≤ xs.length) :
    let mid := leftSplitMid xs.length
    leftSplitFold op zero xs =
      op (leftSplitFold op zero (xs.take mid)) (leftSplitFold op zero (xs.drop mid)) := by
  cases xs with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b rest' =>
      have ⟨_, hmidLt, _⟩ := leftSplitMid_spec hlen
      have hmidPos := leftSplitMid_pos (a :: b :: rest').length
      unfold leftSplitFold; simp only [List.length_cons, leftSplitReduce]
      have h1 := leftSplitReduce_fuel_indep op zero (rest'.length + 1)
        ((a :: b :: rest').take (leftSplitMid (a :: b :: rest').length)).length _
        (by rw [List.length_take_of_le (by simp at hmidLt ⊢; omega)]; simp at hmidLt ⊢; omega) (Nat.le_refl _)
      have h2 := leftSplitReduce_fuel_indep op zero (rest'.length + 1)
        ((a :: b :: rest').drop (leftSplitMid (a :: b :: rest').length)).length _
        (by rw [List.length_drop]; simp at hmidPos ⊢; omega) (Nat.le_refl _)
      have hlen_eq : rest'.length + 1 + 1 = (a :: b :: rest').length := rfl
      rw [hlen_eq, h1, h2]

/-! ### Bottom-Up Pairing Equivalence -/

def pairPass {α : Type} (op : α → α → α) : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest => op x y :: pairPass op rest

theorem pairPass_length {α : Type} (op : α → α → α) :
    ∀ xs : List α, (pairPass op xs).length = (xs.length + 1) / 2
  | [] => by simp [pairPass]
  | [_] => by simp [pairPass]
  | _ :: _ :: rest => by simp only [pairPass, List.length_cons, pairPass_length op rest]; omega

theorem pairPass_append_even {α : Type} (op : α → α → α) :
    ∀ (xs ys : List α), xs.length % 2 = 0 →
      pairPass op (xs ++ ys) = pairPass op xs ++ pairPass op ys
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | x :: y :: rest, ys, h => by
      simp only [List.cons_append, pairPass, pairPass_append_even op rest ys (by simp at h; omega)]

theorem pairPass_take_even {α : Type} (op : α → α → α) (xs : List α) {m : Nat} (heven : m % 2 = 0) :
    (pairPass op xs).take (m / 2) = pairPass op (xs.take m) := by
  by_cases hle : m ≤ xs.length
  · have hsp : xs = xs.take m ++ xs.drop m := (List.take_append_drop m xs).symm
    have htm : (xs.take m).length = m := List.length_take_of_le hle
    have hpm : (pairPass op (xs.take m)).length = m / 2 := by rw [pairPass_length, htm]; omega
    calc (pairPass op xs).take (m / 2)
        = (pairPass op (xs.take m ++ xs.drop m)).take (m / 2) := by rw [← hsp]
      _ = (pairPass op (xs.take m) ++ pairPass op (xs.drop m)).take (m / 2) := by
            rw [pairPass_append_even op _ _ (by rw [htm]; exact heven)]
      _ = pairPass op (xs.take m) := by rw [← hpm, List.take_left]
  · have htm : xs.take m = xs := List.take_of_length_le (by omega)
    rw [htm, List.take_of_length_le]
    rw [pairPass_length]; omega

theorem pairPass_drop_even {α : Type} (op : α → α → α) (xs : List α) {m : Nat} (heven : m % 2 = 0) :
    (pairPass op xs).drop (m / 2) = pairPass op (xs.drop m) := by
  by_cases hle : m ≤ xs.length
  · have hsp : xs = xs.take m ++ xs.drop m := (List.take_append_drop m xs).symm
    have htm : (xs.take m).length = m := List.length_take_of_le hle
    have hpm : (pairPass op (xs.take m)).length = m / 2 := by rw [pairPass_length, htm]; omega
    calc (pairPass op xs).drop (m / 2)
        = (pairPass op (xs.take m ++ xs.drop m)).drop (m / 2) := by rw [← hsp]
      _ = (pairPass op (xs.take m) ++ pairPass op (xs.drop m)).drop (m / 2) := by
            rw [pairPass_append_even op _ _ (by rw [htm]; exact heven)]
      _ = pairPass op (xs.drop m) := by rw [← hpm, List.drop_left]
  · have hdm : xs.drop m = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdm, pairPass, List.drop_eq_nil_of_le]
    rw [pairPass_length]; omega

def bottomUpAux {α : Type} (op : α → α → α) (zero : α) : Nat → List α → α
  | _, [] => zero
  | _, [x] => x
  | 0, x :: _ => x
  | fuel + 1, xs => bottomUpAux op zero fuel (pairPass op xs)

/-- Iterative bottom-up `leftSplit` reduction matching `ThreadShell` `TB.lsInit..TB.lsDone`. -/
def bottomUpLeftSplit {α : Type} (op : α → α → α) (zero : α) (xs : List α) : α :=
  bottomUpAux op zero xs.length xs

theorem bottomUpAux_fuel_indep {α : Type} (op : α → α → α) (zero : α) :
    ∀ (f₁ f₂ : Nat) (xs : List α), xs.length ≤ f₁ → xs.length ≤ f₂ →
      bottomUpAux op zero f₁ xs = bottomUpAux op zero f₂ xs
  | f₁, f₂, [], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | f₁, f₂, [_], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | 0, _, _ :: _ :: _, h1, _ => by simp at h1
  | _, 0, _ :: _ :: _, _, h2 => by simp at h2
  | f₁ + 1, f₂ + 1, a :: b :: rest, h1, h2 => by
      simp only [bottomUpAux]
      have hp : (pairPass op (a :: b :: rest)).length = (rest.length + 3) / 2 := by rw [pairPass_length]; simp
      simp only [List.length_cons] at h1 h2
      exact bottomUpAux_fuel_indep op zero f₁ f₂ _ (by omega) (by omega)

theorem bottomUpLeftSplit_pairPass {α : Type} (op : α → α → α) (zero : α) (xs : List α) :
    bottomUpLeftSplit op zero (pairPass op xs) = bottomUpLeftSplit op zero xs := by
  cases xs with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      unfold bottomUpLeftSplit; simp only [List.length_cons, bottomUpAux]
      exact (bottomUpAux_fuel_indep op zero (rest'.length + 1) (pairPass op (a :: b :: rest')).length _
        (by rw [pairPass_length]; simp; omega) (Nat.le_refl _)).symm

theorem bottomUpLeftSplit_split {α : Type} (op : α → α → α) (zero : α) :
    ∀ (n : Nat) (xs : List α), xs.length = n → 2 ≤ n →
      let mid := leftSplitMid n
      bottomUpLeftSplit op zero xs =
        op (bottomUpLeftSplit op zero (xs.take mid)) (bottomUpLeftSplit op zero (xs.drop mid)) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hlen hn
    by_cases h2 : n = 2
    · subst h2
      cases xs with
      | nil => simp at hlen
      | cons a rest =>
        cases rest with | nil => simp at hlen | cons b rest' =>
          cases rest' with | nil => rfl | cons _ _ => simp at hlen
    · have ⟨⟨k, hk⟩, _, _⟩ := leftSplitMid_spec hn
      have heven : leftSplitMid n % 2 = 0 := by
        rw [hk]; cases k with | zero => simp at hk; omega | succ _ => rw [Nat.pow_succ]; omega
      have hih := ih ((n + 1) / 2) (by omega) (pairPass op xs) (by rw [pairPass_length, hlen]) (by omega)
      dsimp only at hih ⊢
      rw [← bottomUpLeftSplit_pairPass op zero xs, hih, leftSplitMid_half (by omega),
          pairPass_take_even op xs heven, pairPass_drop_even op xs heven,
          bottomUpLeftSplit_pairPass, bottomUpLeftSplit_pairPass]

theorem bottomUpLeftSplit_eq_leftSplitFold {α : Type} (op : α → α → α) (zero : α) :
    ∀ xs : List α, bottomUpLeftSplit op zero xs = leftSplitFold op zero xs := by
  intro xs
  have haux : ∀ n (ys : List α), ys.length = n → bottomUpLeftSplit op zero ys = leftSplitFold op zero ys := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ys hlen
      cases ys with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b rest' =>
          have hge2 : 2 ≤ n := by simp at hlen; omega
          have ⟨_, hmidLt, _⟩ := leftSplitMid_spec hge2
          have hmidPos := leftSplitMid_pos n
          rw [bottomUpLeftSplit_split op zero n (a :: b :: rest') hlen hge2,
              leftSplitFold_split op zero (a :: b :: rest') (by omega), hlen,
              ih (leftSplitMid n) hmidLt _ (List.length_take_of_le (by omega)),
              ih (n - leftSplitMid n) (by omega) _ (by rw [List.length_drop, hlen])]
  exact haux xs.length xs rfl

theorem leftSplitFold_pairPass {α : Type} (op : α → α → α) (zero : α) (xs : List α) :
    leftSplitFold op zero (pairPass op xs) = leftSplitFold op zero xs := by
  rw [← bottomUpLeftSplit_eq_leftSplitFold, ← bottomUpLeftSplit_eq_leftSplitFold]
  exact bottomUpLeftSplit_pairPass op zero xs

/-! ### Chunking & Aligned Power-of-2 Split-K Invariance Theorems -/

def chunkBySize {α : Type} (sz : Nat) : Nat → List α → List (List α)
  | _, [] => []
  | 0, xs => [xs]
  | fuel + 1, xs => if xs.length ≤ sz then [xs] else xs.take sz :: chunkBySize sz fuel (xs.drop sz)

/-- Total chunk partition with fuel `xs.length`. -/
def chunksOf {α : Type} (sz : Nat) (xs : List α) : List (List α) := chunkBySize sz xs.length xs

theorem chunkBySize_fuel_indep {α : Type} (sz : Nat) (hsz : 1 ≤ sz) :
    ∀ (f₁ f₂ : Nat) (xs : List α), xs.length ≤ f₁ → xs.length ≤ f₂ →
      chunkBySize sz f₁ xs = chunkBySize sz f₂ xs
  | f₁, f₂, [], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | 0, _, _ :: _, h1, _ => by simp at h1
  | _, 0, _ :: _, _, h2 => by simp at h2
  | f₁ + 1, f₂ + 1, x :: rest, h1, h2 => by
      simp only [chunkBySize]; split
      · rfl
      · congr 1; exact chunkBySize_fuel_indep sz hsz f₁ f₂ _ (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)

theorem chunksOf_nil {α : Type} (sz : Nat) : chunksOf sz ([] : List α) = [] := rfl

theorem chunksOf_of_le {α : Type} {sz : Nat} {xs : List α} (hne : xs ≠ []) (hle : xs.length ≤ sz) :
    chunksOf sz xs = [xs] := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons x rest =>
    unfold chunksOf; simp only [List.length_cons, chunkBySize]
    exact ite_eq_left hle

theorem chunksOf_of_gt {α : Type} {sz : Nat} (hsz : 1 ≤ sz) {xs : List α} (hgt : sz < xs.length) :
    chunksOf sz xs = xs.take sz :: chunksOf sz (xs.drop sz) := by
  cases xs with
  | nil => simp at hgt
  | cons x rest =>
    unfold chunksOf; simp only [List.length_cons, chunkBySize]
    simp only [List.length_cons] at hgt
    rw [ite_eq_right (by omega : ¬ (rest.length + 1 ≤ sz))]
    congr 1
    exact chunkBySize_fuel_indep sz hsz rest.length ((x :: rest).drop sz).length _
      (by rw [List.length_drop]; simp; omega) (Nat.le_refl _)

theorem chunksOf_one {α : Type} (xs : List α) : chunksOf 1 xs = xs.map (fun x => [x]) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      rw [chunksOf_of_gt (by decide) (by simp)]
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
      rw [ih]; rfl

/-- Key doubling step: grouping by `2^(r+1)` and folding each block with `leftSplitFold`
produces the EXACT same list as `pairPass op` on the `2^r`-blocked folds! -/
theorem chunksOf_pow2_succ_map_leftSplit {α : Type} (op : α → α → α) (zero : α) (r : Nat) :
    ∀ (n : Nat) (xs : List α), xs.length = n →
      (chunksOf (2 ^ (r + 1)) xs).map (leftSplitFold op zero) =
        pairPass op ((chunksOf (2 ^ r) xs).map (leftSplitFold op zero)) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hlen
    have hpos_r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hpow_succ : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    cases xs with
    | nil => rfl
    | cons a rest =>
      let ys := a :: rest
      have hne : ys ≠ [] := by simp [ys]
      have hyl : ys.length = n := hlen
      by_cases h1 : ys.length ≤ 2 ^ r
      · rw [chunksOf_of_le hne (by omega : ys.length ≤ 2 ^ (r + 1)), chunksOf_of_le hne h1]; rfl
      · by_cases h2 : ys.length ≤ 2 ^ (r + 1)
        · rw [chunksOf_of_le hne h2, chunksOf_of_gt hpos_r (by omega)]
          have hdrop_ne : ys.drop (2 ^ r) ≠ [] := by
            intro h; have := congrArg List.length h; rw [List.length_drop] at this; simp at this; omega
          rw [chunksOf_of_le hdrop_ne (by rw [List.length_drop]; omega)]
          simp only [List.map_cons, List.map_nil, pairPass]; congr 1
          have hge2 : 2 ≤ ys.length := by omega
          rw [leftSplitFold_split op zero ys hge2, ← leftSplitMid_unique hge2 ⟨r, rfl⟩ (by omega) (by omega)]
        · rw [chunksOf_of_gt (by omega : 1 ≤ 2 ^ (r + 1)) (by omega),
              chunksOf_of_gt hpos_r (by omega),
              chunksOf_of_gt hpos_r (by rw [List.length_drop]; omega)]
          simp only [List.map_cons, pairPass]
          have hdd : (ys.drop (2 ^ r)).drop (2 ^ r) = ys.drop (2 ^ (r + 1)) := by
            rw [List.drop_drop]; congr 1; omega
          rw [hdd]; congr 1
          · have htLen : (ys.take (2 ^ (r + 1))).length = 2 ^ (r + 1) := List.length_take_of_le (by omega)
            have hge2 : 2 ≤ (ys.take (2 ^ (r + 1))).length := by omega
            rw [leftSplitFold_split op zero (ys.take (2 ^ (r + 1))) hge2,
                ← leftSplitMid_unique hge2 ⟨r, rfl⟩ (by omega) (by omega),
                List.take_take, Nat.min_eq_left (by omega)]
            congr 2; rw [List.drop_take, show 2 ^ (r + 1) - 2 ^ r = 2 ^ r by omega]
          · exact ih (ys.drop (2 ^ (r + 1))).length (by rw [List.length_drop]; omega) _ rfl

/-- **Master Aligned Power-of-2 Split-K Invariance Theorem (`leftSplit_powerOfTwo_splitK_eq_seq`):**
for ANY power-of-2 Split-K block size `2^r`, ANY list `cs : List α` (arbitrary length!), and ANY
binary operation `op` (non-associative, non-commutative!), partitioning `cs` into aligned `2^r`
blocks, reducing each block with `leftSplitFold`, and merging via `leftSplitFold` equals
sequential `leftSplitFold op zero cs` **bit-for-bit**! -/
theorem leftSplit_powerOfTwo_splitK_eq_seq {α : Type} (op : α → α → α) (zero : α)
    (r : Nat) (cs : List α) :
    leftSplitFold op zero ((chunksOf (2 ^ r) cs).map (leftSplitFold op zero)) =
      leftSplitFold op zero cs := by
  induction r with
  | zero =>
    change leftSplitFold op zero ((chunksOf 1 cs).map (leftSplitFold op zero)) = _
    rw [chunksOf_one, List.map_map]
    have hfun : leftSplitFold op zero ∘ (fun x => [x]) = id := by funext x; rfl
    rw [hfun, List.map_id]
  | succ r ih =>
    rw [chunksOf_pow2_succ_map_leftSplit op zero r cs.length cs rfl, leftSplitFold_pairPass, ih]

/-- Canonical `C = 256` chunked `leftSplit` reduction. -/
def leftSplitChunked256 {α : Type} (op : α → α → α) (zero : α) (xs : List α) : α :=
  leftSplitFold op zero ((chunksOf CHUNK_SIZE xs).map (leftSplitFold op zero))

/-- **`leftSplit_chunk_eq_seq`:** canonical `C = 256` chunked `leftSplit` reduction equals
flat `leftSplitFold` bit-for-bit for ANY non-associative `op` and ANY input length! -/
theorem leftSplit_chunk_eq_seq {α : Type} (op : α → α → α) (zero : α) (xs : List α) :
    leftSplitChunked256 op zero xs = leftSplitFold op zero xs := by
  unfold leftSplitChunked256; rw [CHUNK_SIZE_eq_pow2]
  exact leftSplit_powerOfTwo_splitK_eq_seq op zero 8 xs

/-! ### Carbon `P1-3.1` Idle-Worker Padding with `-0.0f` (`f32NegZero`) -/

theorem pairPass_append_rightId_aux {α : Type} (op : α → α → α)
    (P : α → Prop) (idVal : α) (hIdP : P idVal) (hRightId : ∀ a, P a → op a idVal = a) :
    ∀ (n : Nat) (xs : List α) (pad : Nat), xs.length = n → (∀ x ∈ xs, P x) →
      ∃ pad', pairPass op (xs ++ List.replicate pad idVal) =
        pairPass op xs ++ List.replicate pad' idVal := by
  have hrep : ∀ k : Nat, ∃ k', pairPass op (List.replicate k idVal) = List.replicate k' idVal := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => exact ⟨0, rfl⟩
      | 1 => exact ⟨1, rfl⟩
      | m + 2 =>
        obtain ⟨k', hk'⟩ := ih m (by omega)
        exact ⟨k' + 1, by simp only [List.replicate_succ, pairPass, hRightId idVal hIdP, hk']⟩
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs pad hlen hP
    match xs with
    | [] => simpa [pairPass] using hrep pad
    | [x] =>
      cases pad with
      | zero => exact ⟨0, by simp [pairPass]⟩
      | succ pad' =>
        obtain ⟨k', hk'⟩ := hrep pad'
        exact ⟨k', by simp only [List.singleton_append, List.replicate_succ, pairPass,
          hRightId x (hP x List.mem_cons_self), hk']⟩
    | x :: y :: rest =>
      have hPrest : ∀ z ∈ rest, P z := fun z hz => hP z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
      obtain ⟨pad', hrest⟩ := ih rest.length (by simp at hlen; omega) rest pad rfl hPrest
      exact ⟨pad', by simp only [List.cons_append, pairPass, hrest]⟩

private theorem pairPass_preserves_P {α : Type} (op : α → α → α) (P : α → Prop)
    (hOpP : ∀ a b, P a → P b → P (op a b)) :
    ∀ (xs : List α), (∀ x ∈ xs, P x) → ∀ y ∈ pairPass op xs, P y
  | [], _, _, hy => by cases hy
  | [x], hP, y, hy => by simp only [pairPass, List.mem_singleton] at hy; subst hy; exact hP y List.mem_cons_self
  | x :: y :: rest, hP, z, hz => by
      simp only [pairPass, List.mem_cons] at hz
      rcases hz with rfl | hzr
      · exact hOpP x y (hP x List.mem_cons_self) (hP y (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact pairPass_preserves_P op P hOpP rest
          (fun w hw => hP w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) z hzr

/-- Padding any list `xs` with trailing copies of a two-sided identity `idVal` (closed under
`P`) leaves `leftSplitFold op idVal` **bit-identical** for ANY non-associative `op`! -/
theorem leftSplitFold_append_replicate_rightId {α : Type} (op : α → α → α)
    (P : α → Prop) (idVal : α) (hIdP : P idVal)
    (hOpP : ∀ a b, P a → P b → P (op a b)) (hRightId : ∀ a, P a → op a idVal = a)
    (xs : List α) (pad : Nat) (hP : ∀ x ∈ xs, P x) :
    leftSplitFold op idVal (xs ++ List.replicate pad idVal) = leftSplitFold op idVal xs := by
  rw [← bottomUpLeftSplit_eq_leftSplitFold, ← bottomUpLeftSplit_eq_leftSplitFold]
  have haux : ∀ (m : Nat) (ys : List α) (p : Nat),
      ys.length + p = m → (∀ y ∈ ys, P y) →
      bottomUpLeftSplit op idVal (ys ++ List.replicate p idVal) = bottomUpLeftSplit op idVal ys := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro ys p hm hPy
      by_cases hlen : ys.length + p ≤ 1
      · cases ys with
        | nil =>
          cases p with
          | zero => rfl
          | succ p' =>
            have hp0 : p' = 0 := by simp at hlen; omega
            subst hp0; rfl
        | cons y rest =>
          have hpair : rest = [] ∧ p = 0 := by
            cases rest with
            | nil => exact ⟨rfl, by simp at hlen; omega⟩
            | cons _ _ => simp at hlen; omega
          rcases hpair with ⟨rfl, rfl⟩; rfl
      · obtain ⟨p', hpp⟩ := pairPass_append_rightId_aux op P idVal hIdP hRightId ys.length ys p rfl hPy
        have hlt : (pairPass op ys).length + p' < m := by
          have h1 := congrArg List.length hpp
          rw [pairPass_length, List.length_append, List.length_replicate,
              List.length_append, List.length_replicate, hm] at h1
          omega
        rw [← bottomUpLeftSplit_pairPass op idVal (ys ++ List.replicate p idVal), hpp,
            ih ((pairPass op ys).length + p') hlt (pairPass op ys) p' rfl (pairPass_preserves_P op P hOpP ys hPy),
            bottomUpLeftSplit_pairPass]
  exact haux (xs.length + pad) xs pad rfl hP

/-- **Carbon `P1-3.1` Split-K Idle-Worker `-0.0f` Theorem:**
if every active Split-K partial in `cs` (and every intermediate `add32v` sum) satisfies `P`
(implying finiteness), padding idle worker slots with `-0.0f` (`f32NegZero`) yields the EXACT
bit-identical `F32` result of sequential `leftSplitFold add32v f32NegZero cs`! -/
theorem leftSplit_splitK_padded_negZero_eq_seq
    (P : UInt32 → Prop) (hFin : ∀ x, P x → (fromBits32 x).isFinite = true)
    (hNegZeroP : P f32NegZero) (hAddP : ∀ a b, P a → P b → P (add32v a b))
    (r pad : Nat) (cs : List UInt32) (hcsP : ∀ c ∈ cs, P c) :
    let partials := (chunksOf (2 ^ r) cs).map (leftSplitFold add32v f32NegZero)
    leftSplitFold add32v f32NegZero (partials ++ List.replicate pad f32NegZero) =
      leftSplitFold add32v f32NegZero cs := by
  have hFoldP : ∀ (ys : List UInt32), (∀ y ∈ ys, P y) → P (leftSplitFold add32v f32NegZero ys) := by
    intro ys
    have haux : ∀ n (zs : List UInt32), zs.length = n → (∀ z ∈ zs, P z) →
        P (leftSplitFold add32v f32NegZero zs) := by
      intro n; induction n using Nat.strongRecOn with
      | ind n ih =>
        intro zs hlen hPz
        cases zs with
        | nil => exact hNegZeroP
        | cons a rest =>
          cases rest with
          | nil => exact hPz a List.mem_cons_self
          | cons b rest' =>
            have hge2 : 2 ≤ (a :: b :: rest').length := by simp
            have ⟨_, hmidLt, _⟩ := leftSplitMid_spec hge2
            have hmidPos := leftSplitMid_pos (a :: b :: rest').length
            rw [leftSplitFold_split add32v f32NegZero (a :: b :: rest') hge2]
            exact hAddP _ _
              (ih _ (by rw [List.length_take_of_le (by omega)]; omega) _ rfl (fun z hz => hPz z (List.mem_of_mem_take hz)))
              (ih _ (by rw [List.length_drop]; omega) _ rfl (fun z hz => hPz z (List.mem_of_mem_drop hz)))
    exact haux ys.length ys rfl
  have hSub : ∀ (sz f : Nat) (ys : List UInt32), (∀ y ∈ ys, P y) →
      ∀ blk ∈ chunkBySize sz f ys, ∀ x ∈ blk, P x := by
    intro sz f; induction f with
    | zero =>
      intro ys hPy blk hblk
      cases ys with
      | nil => simp [chunkBySize] at hblk
      | cons _ _ => simp only [chunkBySize, List.mem_singleton] at hblk; subst hblk; exact hPy
    | succ _ ih =>
      intro ys hPy blk hblk
      cases ys with
      | nil => simp [chunkBySize] at hblk
      | cons _ _ =>
        simp only [chunkBySize] at hblk; split at hblk
        · simp only [List.mem_singleton] at hblk; subst hblk; exact hPy
        · simp only [List.mem_cons] at hblk
          rcases hblk with rfl | hmem
          · exact fun x hx => hPy x (List.mem_of_mem_take hx)
          · exact ih _ (fun x hx => hPy x (List.mem_of_mem_drop hx)) blk hmem
  have hPartP : ∀ p ∈ (chunksOf (2 ^ r) cs).map (leftSplitFold add32v f32NegZero), P p := by
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨blk, hblk, rfl⟩
    exact hFoldP blk (hSub (2 ^ r) cs.length cs hcsP blk hblk)
  dsimp only
  rw [leftSplitFold_append_replicate_rightId add32v P f32NegZero hNegZeroP hAddP
        (fun a ha => add32v_negZero_right a (hFin a ha)) _ pad hPartP,
      leftSplit_powerOfTwo_splitK_eq_seq]

end IxNN
