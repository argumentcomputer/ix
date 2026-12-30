import IxCC.Lir.Semantics
import IxCC.Rt.Rc.Array.Layout

/-!
# Zero-Copy `ByteSlice` View Lowering (`IxCC.Rt.ByteSlice`)

Pure-Lean 3-word zero-copy slice descriptor `(base, offset, len)` over an
`ArrayKind.bytes` cell (`header@+0`, `size@+8`, `cap@+16`, `payload@+24`),
plus allocation-free, RC-free `Lir.Func` kernels:

* `sliceInit`: `(cell) -> (cell, 0, cell.size)` — zero copy, zero RC, zero alloc.
* `sliceSub`: `(base, off, len, relOff, subLen) -> (base, off + relOff, subLen)` —
  bounds-checked (`relOff + subLen ≤ len`, overflow-safe via `relOff ≤ len ∧ subLen ≤ len - relOff`),
  traps out-of-bounds.
* `sliceLoad8`: `(base, off, len, idx) -> byte` — bounds-checked (`idx < len`),
  loads raw byte at `[base + off + idx + 24]`.
* `sliceLoad64`: `(base, off, len, idx) -> u64` — bounds-checked (`idx + 8 ≤ len`,
  overflow-safe via `8 ≤ len ∧ idx ≤ len - 8`), loads unaligned LE 64-bit word at
  `[base + off + idx + 24]`.

Zero `@[extern]`, zero `unsafe`, zero `partial`, zero heap allocation, zero RC calls.
-/

set_option autoImplicit false

namespace IxCC.Rt.ByteSlice

open IxCC.Lir
open IxCC.Rt.Rc.Array (arraySizeOffset arrayPayloadOffset)

/-- Pure-Lean zero-copy view descriptor over a byte cell's payload. -/
structure View where
  base : Word
  offset : Word
  len : Word
  deriving DecidableEq, Repr, Inhabited

/-- Pure subslice transition mirroring `sliceSub` (overflow-safe bounds check). -/
def subView? (vw : View) (relOff subLen : Word) : Option View :=
  if relOff ≤ vw.len && subLen ≤ vw.len - relOff then
    some { base := vw.base, offset := vw.offset + relOff, len := subLen }
  else
    none

/-- Pure split transition splitting `vw` into `[0, mid)` and `[mid, vw.len)`. -/
def splitView? (vw : View) (mid : Word) : Option (View × View) :=
  if mid ≤ vw.len then
    some ({ base := vw.base, offset := vw.offset, len := mid },
          { base := vw.base, offset := vw.offset + mid, len := vw.len - mid })
  else
    none

/-- Pure payload byte address for index `idx` inside `vw` (`base + 24 + offset + idx`). -/
def byteAddr (vw : View) (idx : Word) : Word :=
  vw.base + UInt64.ofNat arrayPayloadOffset + vw.offset + idx

/-- Semantic predicate: `vw` lies within a byte cell of payload size `cellSize`. -/
def InCell (cellSize : Nat) (vw : View) : Prop :=
  vw.offset.toNat + vw.len.toNat ≤ cellSize

/-- `subView?` preserves `InCell` and matches exact half-open interval composition. -/
theorem subView?_inCell {cellSize : Nat} {vw vw' : View} {relOff subLen : Word}
    (hcs : cellSize < 2 ^ 64)
    (hin : InCell cellSize vw)
    (hsub : subView? vw relOff subLen = some vw') :
    InCell cellSize vw' ∧
      vw'.offset.toNat = vw.offset.toNat + relOff.toNat ∧
      vw'.len.toNat = subLen.toNat ∧
      vw'.base = vw.base := by
  unfold subView? at hsub
  split at hsub
  · next hok =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hle1 : relOff.toNat ≤ vw.len.toNat := hok.1
    have hle2 : subLen.toNat ≤ vw.len.toNat - relOff.toNat := by
      have hthis : subLen.toNat ≤ (vw.len - relOff).toNat := hok.2
      rw [UInt64.toNat_sub_of_le vw.len relOff hok.1] at hthis
      exact hthis
    cases hsub
    have hadd : (vw.offset + relOff).toNat = vw.offset.toNat + relOff.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
      unfold InCell at hin; omega
    exact ⟨by unfold InCell; dsimp only; rw [hadd]; unfold InCell at hin; omega, hadd, rfl, rfl⟩
  · cases hsub

/-- `splitView?` partitions `vw` into two adjacent, non-overlapping views covering `vw`. -/
theorem splitView?_spec {vw l r : View} {mid : Word}
    (hs : splitView? vw mid = some (l, r)) :
    l.base = vw.base ∧ r.base = vw.base ∧
      l.offset = vw.offset ∧
      l.len = mid ∧
      r.offset = vw.offset + mid ∧
      l.len.toNat + r.len.toNat = vw.len.toNat := by
  unfold splitView? at hs
  split at hs
  · next hle =>
    cases hs
    have hsub : (vw.len - mid).toNat = vw.len.toNat - mid.toNat :=
      UInt64.toNat_sub_of_le vw.len mid hle
    have hle' : mid.toNat ≤ vw.len.toNat := hle
    exact ⟨rfl, rfl, rfl, rfl, rfl, by dsimp only; rw [hsub]; omega⟩
  · cases hs

/-- `subView?` fails closed whenever `relOff > vw.len`. -/
theorem subView?_rejects_oob_off {vw : View} {relOff subLen : Word}
    (hgt : vw.len < relOff) :
    subView? vw relOff subLen = none := by
  unfold subView?
  have hgt' : vw.len.toNat < relOff.toNat := hgt
  have hnot : ¬ (relOff ≤ vw.len) := by
    intro hle; have hle' : relOff.toNat ≤ vw.len.toNat := hle; omega
  simp [hnot]

/-- `subView?` fails closed whenever `subLen > vw.len - relOff`. -/
theorem subView?_rejects_oob_len {vw : View} {relOff subLen : Word}
    (hle : relOff ≤ vw.len) (hgt : vw.len - relOff < subLen) :
    subView? vw relOff subLen = none := by
  unfold subView?
  have hgt' : (vw.len - relOff).toNat < subLen.toNat := hgt
  have hnot : ¬ (subLen ≤ vw.len - relOff) := by
    intro hle2; have hle2' : subLen.toNat ≤ (vw.len - relOff).toNat := hle2; omega
  simp [hle, hnot]

/-! ## Zero-Copy, Zero-RC, Zero-Alloc `Lir.Func` Lowering -/

private def toLbl (t : Label) : Edge := { target := t }

/-- `sliceInit(cell) -> (cell, 0, cell.size)` (reads `size` at `[cell + 8]`). -/
def sliceInitFunc : Func where
  name := "rt_byte_slice_init"
  params := [0]
  results := 3
  blocks := #[
    { body := #[
        .assign 1 (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat arraySizeOffset })
      ]
      term := .ret [.v 0, .imm 0, .v 1] }
  ]

/-- `sliceSub(base, off, len, relOff, subLen) -> (base, off + relOff, subLen)`.
Traps on `relOff > len` or `subLen > len - relOff` (overflow-safe). -/
def sliceSubFunc : Func where
  name := "rt_byte_slice_sub"
  params := [0, 1, 2, 3, 4]
  results := 3
  blocks := #[
    { term := .br .ule .w64 (.v 3) (.v 2) (toLbl 1) (toLbl 3) },
    { body := #[.assign 5 (.bin .sub .w64 (.v 2) (.v 3))]
      term := .br .ule .w64 (.v 4) (.v 5) (toLbl 2) (toLbl 3) },
    { body := #[.assign 6 (.bin .add .w64 (.v 1) (.v 3))]
      term := .ret [.v 0, .v 6, .v 4] },
    { term := .trap, cold := true }
  ]

/-- `sliceLoad8(base, off, len, idx) -> byte` (`idx < len`, loads `[base + off + idx + 24]`). -/
def sliceLoad8Func : Func where
  name := "rt_byte_slice_load8"
  params := [0, 1, 2, 3]
  results := 1
  blocks := #[
    { term := .br .ult .w64 (.v 3) (.v 2) (toLbl 1) (toLbl 2) },
    { body := #[
        .assign 4 (.bin .add .w64 (.v 1) (.v 3)),
        .assign 5 (.bin .add .w64 (.v 0) (.v 4)),
        .assign 6 (.load .w8 .zero { base := some (.v 5), disp := Int.ofNat arrayPayloadOffset })
      ]
      term := .ret [.v 6] },
    { term := .trap, cold := true }
  ]

/-- `sliceLoad64(base, off, len, idx) -> u64` (`8 ≤ len ∧ idx ≤ len - 8`, LE unaligned load). -/
def sliceLoad64Func : Func where
  name := "rt_byte_slice_load64"
  params := [0, 1, 2, 3]
  results := 1
  blocks := #[
    { term := .br .ule .w64 (.imm 8) (.v 2) (toLbl 1) (toLbl 3) },
    { body := #[.assign 4 (.bin .sub .w64 (.v 2) (.imm 8))]
      term := .br .ule .w64 (.v 3) (.v 4) (toLbl 2) (toLbl 3) },
    { body := #[
        .assign 5 (.bin .add .w64 (.v 1) (.v 3)),
        .assign 6 (.bin .add .w64 (.v 0) (.v 5)),
        .assign 7 (.load .w64 .zero { base := some (.v 6), disp := Int.ofNat arrayPayloadOffset })
      ]
      term := .ret [.v 7] },
    { term := .trap, cold := true }
  ]

/-- Whether a `Lir.Func` performs zero calls and zero stores (strictly read-only, zero RC/alloc). -/
def isZeroRcReadOnly (f : Func) : Bool :=
  f.blocks.all fun b =>
    b.body.all fun s =>
      match s with
      | .call .. | .store .. => false
      | _ => true

/-- All four `ByteSlice` LIR kernels perform zero calls and zero stores (zero RC, zero alloc). -/
theorem byteSlice_funcs_zero_rc_readOnly :
    isZeroRcReadOnly sliceInitFunc = true ∧
    isZeroRcReadOnly sliceSubFunc = true ∧
    isZeroRcReadOnly sliceLoad8Func = true ∧
    isZeroRcReadOnly sliceLoad64Func = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [isZeroRcReadOnly, sliceInitFunc, sliceSubFunc,
    sliceLoad8Func, sliceLoad64Func]

end IxCC.Rt.ByteSlice
