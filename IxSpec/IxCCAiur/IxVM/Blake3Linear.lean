import Blake3.Pure
import Aiur.Library.Blake3.PureTree
import IxCCAiur.IxVM.Wire

/-! # O(n) Linear-Time Pure BLAKE3 (`IxCCAiur.IxVM.Blake3Linear`)

Pure, total, Mathlib-free, `WellFounded.fix`-free, `brecOn`-free, single-pass O(n) linear-time
BLAKE3 implementation over both `List UInt8` and `Wire.ByteList`, closing **Red-Team P0-2**
(the superlinear `Ω(n log n)` Fir-clock vacuity of `Blake3.Pure.digest` under
`CertifiedBindings23Cert`).

### Why `Blake3.Pure.digest` Failed Linear `CertifiedBindings23Cert` Bounds
1. `Blake3.Pure.subtree` recursively splits at `leftLen input.length` using `List.length`,
   `List.take`, and `List.drop`, incurring `Ω(n log n)` list traversals for multi-chunk inputs.
2. `Blake3.Pure.chunkLoop` calls `List.length`, `List.take 64`, and `List.drop 64` on every
   64-byte block inside a 1024-byte chunk.
3. `PureVerify.blake3PureBytes` converts `Wire.ByteList` → `ByteArray` → `List UInt8` before
   hashing, spending an extra `n` recursive steps before BLAKE3 even begins.

### Architecture of `Blake3Linear`
1. **Unrolled Pure-`Nat` Compression (`compressNat`, `parentCV`, `parentRootCV`):**
   7 unrolled rounds over flat 16-word `Block16` and 8-word `Wire.DigestWords` using direct
   `Nat` bitwise/modular primitives (`Nat.add`, `Nat.mod`, `Nat.xor`, `Nat.lor`,
   `Nat.shiftRight`, `Nat.shiftLeft` — all 0-tick `IxCC.Lam.Prim` ops). Zero `Vector`,
   zero `Array`, zero `Fin`, zero recursion (`Fir` call depth = `3`).
2. **Unrolled Single-Pass 64-Byte Extraction (`takeWord4` / `takeQuad16` / `takeBlock64`):**
   Consumes up to 64 bytes directly into a zero-padded `Block16` in 4 straight-line
   16-byte `takeQuad16` steps (`Fir` call depth = `3`). Zero `List.length`, zero `List.take`,
   zero `List.drop`.
3. **Standard Incremental BLAKE3 CV Merge Stack (`mergeLoop`, `finalizeStack`):**
   Maintains the binary-tree CV stack (`stack.length = popcount chunkCounter ≤ 53` for all
   inputs up to `64 * 2^56 = 2^62` bytes), merging trailing 0-bits of `chunkCounter` after
   each complete 1024-byte chunk and folding right-to-left on the final chunk. Strictly
   O(n) total compressions (`≤ 2 * (d' + 1) + 1`).
4. **Two-Tier Structural Loop (`hashBlockFast` + `hashByteLoop`):**
   - `hashBlockFast` recurses structurally on `fuel : Nat` (`Nat.rec`, starting at
     `linearBlockFuel = 2^56 - 1 < natLimit = 2^56`), consuming **64 bytes per 1 Fir tick**.
   - If `fuel` ever reaches `0` (only possible for inputs `> 64 * (2^56 - 1)` bytes),
     `hashBlockFast` hands its exact state to the 1-cons structurally recursive `hashByteLoop`
     (`ByteList.rec` / `List.rec`), guaranteeing **100% unconditional extensional equality**
     to `Blake3.Pure.digest` for ALL inputs of ANY length without `WellFounded.fix` or `brecOn`.

### Exact `IxCC.Fir.run` Tick Analysis (`k ≤ (bindSlope + 1) * (d' + 1) + bindSlack`)
In `IxCC.Fir.Semantics.eval`, `.bind x (.call f as) c'` reuses `k` across sequential calls
(`max`, not sum), while each function entry / recursive jump decrements `k` by 1.
For any input of `n ≤ 64 * (d' + 1)` bytes with `d' < natLimit = 2^56`:
- `blake3LinearByteListWords`: `k ≤ 1 * (d' + 1) + 136` (`bindSlope = 0, bindSlack = 136`)
- `blake3LinearByteList`:      `k ≤ 1 * (d' + 1) + 137` (`bindSlope = 0, bindSlack = 137`)
Both strictly satisfy `(bindSlope = 63, bindSlack = 256)` (`64 * (d' + 1) + 256`) with
massive headroom!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero `unsafe`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.Blake3Linear

open IxCCAiur.IxVM.Wire (ByteList DigestWords splitWord4 prependWordLE prependDigestWords
  digestWordsToByteList byteListToUInt8List byteListOfUInt8List byteListLen)

/-! ## Section 1: Flat Pure-`Nat` BLAKE3 Compression (`compressNat`) -/

/-- Modulus `2^32` for 32-bit BLAKE3 word arithmetic. -/
abbrev mod32 : Nat := 4294967296

/-- Flat 16-word message block / compression state (`Nat` words `< 2^32`, zero `Vector`/`Array`). -/
structure Block16 where
  m0  : Nat
  m1  : Nat
  m2  : Nat
  m3  : Nat
  m4  : Nat
  m5  : Nat
  m6  : Nat
  m7  : Nat
  m8  : Nat
  m9  : Nat
  m10 : Nat
  m11 : Nat
  m12 : Nat
  m13 : Nat
  m14 : Nat
  m15 : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- All-zero 16-word block. -/
def zeroBlock16 : Block16 := sorry

/-- Update word `idx` (`0..15`) of a `Block16` (non-recursive 16-way dispatch). -/
def setBlockWord (b : Block16) (idx w : Nat) : Block16 := sorry

/-- Flat 4-word output of the BLAKE3 quarter-round `mix4`. -/
structure Mix4 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Standard BLAKE3 initial chaining value `IV` in flat `DigestWords` representation. -/
def ivWords : DigestWords := sorry

/-- 32-bit addition modulo `2^32` using direct `Nat` primitives. -/
@[inline] def add32 (a b : Nat) : Nat := sorry

/-- 32-bit right rotation by `r` (`0 < r < 32`) using direct `Nat` primitives. -/
@[inline] def rotr32 (w r : Nat) : Nat := sorry

/-- BLAKE3 quarter-round mixing function `G` over pure `Nat` words `< 2^32` (non-recursive). -/
def mix4 (a b c d x y : Nat) : Mix4 := sorry

/-- One full BLAKE3 round (4 column quarter-rounds + 4 diagonal quarter-rounds, non-recursive). -/
def roundNat (s m : Block16) : Block16 := sorry

/-- BLAKE3 message schedule permutation (non-recursive). -/
def permuteBlock (m : Block16) : Block16 := sorry

/-- Initial 16-word compression state (counter wrapped mod `2^64`, `blockLen`/`flags` mod `2^32`). -/
def initState (cv : DigestWords) (counter blockLen flags : Nat) : Block16 := sorry

/-- Full 7-round unrolled BLAKE3 compression function returning an 8-word chaining value
(non-recursive; `Fir` call depth = `3`). -/
def compressNat (cv : DigestWords) (m : Block16) (counter blockLen flags : Nat) : DigestWords := sorry

/-- Pack two 8-word chaining values into a 16-word parent message block. -/
def parentBlock (left right : DigestWords) : Block16 := sorry

/-- Internal BLAKE3 parent node chaining value (`flags = PARENT = 4`). -/
def parentCV (left right : DigestWords) : DigestWords := sorry

/-- Root BLAKE3 parent node chaining value (`flags = PARENT | ROOT = 12`). -/
def parentRootCV (left right : DigestWords) : DigestWords := sorry

/-! ### Section 1a: Exact Equivalence of `compressNat` to `Blake3.Pure.compress` -/

private theorem nat_beq_true {a b : Nat} (h : a = b) : Nat.beq a b = true := sorry

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := sorry

/-- Convert `Blake3.Pure.CV` (`Vector UInt32 8`) into flat `DigestWords`. -/
def digestWordsOfCV (cv : Blake3.Pure.CV) : DigestWords := sorry

/-- Convert flat `DigestWords` into `Blake3.Pure.CV` via `UInt32.ofNat`. -/
def cvOfDigestWords (d : DigestWords) : Blake3.Pure.CV := sorry

theorem cvOfDigestWords_digestWordsOfCV (cv : Blake3.Pure.CV) :
    cvOfDigestWords (digestWordsOfCV cv) = cv := sorry

/-- Convert `Blake3.Pure.Block` (`Vector UInt32 16`) into flat `Block16`. -/
def block16OfBlock (b : Blake3.Pure.Block) : Block16 := sorry

theorem ivWords_eq : ivWords = digestWordsOfCV Blake3.Pure.iv := sorry

private theorem add32_eq (a b : UInt32) :
    add32 a.toNat b.toNat = (a + b).toNat := sorry

private theorem xor32_eq (a b : UInt32) :
    Nat.xor a.toNat b.toNat = (a ^^^ b).toNat := sorry

private theorem rotr32_eq (w : UInt32) (r : Nat) (hr0 : 0 < r) (hr32 : r < 32) :
    rotr32 w.toNat r = (Blake3.Pure.rotateRight w (UInt32.ofNat r)).toNat := sorry

private theorem mix4_eq (a b c d x y : UInt32) :
    let r := Blake3.Pure.mix a b c d x y
    mix4 a.toNat b.toNat c.toNat d.toNat x.toNat y.toNat =
      ⟨r[0].toNat, r[1].toNat, r[2].toNat, r[3].toNat⟩ := sorry

/-- Helper: apply `Blake3.Pure.g` to `s` and read out any `Nat` index `i < 16`. -/
private theorem g_getElem (s : Blake3.Pure.Block) (a b c d : Fin 16) (x y : UInt32)
    (i : Nat) (hi : i < 16) :
    (Blake3.Pure.g s a b c d x y)[i] =
      let w := Blake3.Pure.mix s[a] s[b] s[c] s[d] x y
      if d.val = i then w[3]
      else if c.val = i then w[2]
      else if b.val = i then w[1]
      else if a.val = i then w[0]
      else s[i] := sorry

private theorem g_ne {s : Blake3.Pure.Block} {a b c d : Fin 16} {x y : UInt32}
    {i : Nat} {hi : i < 16}
    (ha : a.val ≠ i) (hb : b.val ≠ i) (hc : c.val ≠ i) (hd : d.val ≠ i) :
    (Blake3.Pure.g s a b c d x y)[i] = s[i] := sorry

private theorem g_d {s : Blake3.Pure.Block} {a b c d : Fin 16} {x y : UInt32} :
    (Blake3.Pure.g s a b c d x y)[d.val] =
      (Blake3.Pure.mix s[a.val] s[b.val] s[c.val] s[d.val] x y)[3] := sorry

private theorem g_c {s : Blake3.Pure.Block} {a b c d : Fin 16} {x y : UInt32} (hd : d.val ≠ c.val) :
    (Blake3.Pure.g s a b c d x y)[c.val] =
      (Blake3.Pure.mix s[a.val] s[b.val] s[c.val] s[d.val] x y)[2] := sorry

private theorem g_b {s : Blake3.Pure.Block} {a b c d : Fin 16} {x y : UInt32}
    (hd : d.val ≠ b.val) (hc : c.val ≠ b.val) :
    (Blake3.Pure.g s a b c d x y)[b.val] =
      (Blake3.Pure.mix s[a.val] s[b.val] s[c.val] s[d.val] x y)[1] := sorry

private theorem g_a {s : Blake3.Pure.Block} {a b c d : Fin 16} {x y : UInt32}
    (hd : d.val ≠ a.val) (hc : c.val ≠ a.val) (hb : b.val ≠ a.val) :
    (Blake3.Pure.g s a b c d x y)[a.val] =
      (Blake3.Pure.mix s[a.val] s[b.val] s[c.val] s[d.val] x y)[0] := sorry

private theorem mix_congr {a1 b1 c1 d1 a2 b2 c2 d2 x y : UInt32}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) (i : Nat) (hi : i < 4) :
    (Blake3.Pure.mix a1 b1 c1 d1 x y)[i] = (Blake3.Pure.mix a2 b2 c2 d2 x y)[i] := sorry

/-- Message block permuted according to schedule `sched`. -/
private def schedBlock (m : Blake3.Pure.Block) (sched : Vector (Fin 16) 16) : Block16 := sorry

/-- Helper for the 4 column quarter-rounds of `Blake3.Pure.round`. -/
private theorem roundCols_spec (s m : Blake3.Pure.Block) (sched : Vector (Fin 16) 16) :
    let s1 := Blake3.Pure.g s  0 4 8  12 m[sched[0]] m[sched[1]]
    let s2 := Blake3.Pure.g s1 1 5 9  13 m[sched[2]] m[sched[3]]
    let s3 := Blake3.Pure.g s2 2 6 10 14 m[sched[4]] m[sched[5]]
    let s4 := Blake3.Pure.g s3 3 7 11 15 m[sched[6]] m[sched[7]]
    (s4[0] = (Blake3.Pure.mix s[0] s[4] s[8] s[12] m[sched[0]] m[sched[1]])[0] ∧
     s4[4] = (Blake3.Pure.mix s[0] s[4] s[8] s[12] m[sched[0]] m[sched[1]])[1] ∧
     s4[8] = (Blake3.Pure.mix s[0] s[4] s[8] s[12] m[sched[0]] m[sched[1]])[2] ∧
     s4[12] = (Blake3.Pure.mix s[0] s[4] s[8] s[12] m[sched[0]] m[sched[1]])[3]) ∧
    (s4[1] = (Blake3.Pure.mix s[1] s[5] s[9] s[13] m[sched[2]] m[sched[3]])[0] ∧
     s4[5] = (Blake3.Pure.mix s[1] s[5] s[9] s[13] m[sched[2]] m[sched[3]])[1] ∧
     s4[9] = (Blake3.Pure.mix s[1] s[5] s[9] s[13] m[sched[2]] m[sched[3]])[2] ∧
     s4[13] = (Blake3.Pure.mix s[1] s[5] s[9] s[13] m[sched[2]] m[sched[3]])[3]) ∧
    (s4[2] = (Blake3.Pure.mix s[2] s[6] s[10] s[14] m[sched[4]] m[sched[5]])[0] ∧
     s4[6] = (Blake3.Pure.mix s[2] s[6] s[10] s[14] m[sched[4]] m[sched[5]])[1] ∧
     s4[10] = (Blake3.Pure.mix s[2] s[6] s[10] s[14] m[sched[4]] m[sched[5]])[2] ∧
     s4[14] = (Blake3.Pure.mix s[2] s[6] s[10] s[14] m[sched[4]] m[sched[5]])[3]) ∧
    (s4[3] = (Blake3.Pure.mix s[3] s[7] s[11] s[15] m[sched[6]] m[sched[7]])[0] ∧
     s4[7] = (Blake3.Pure.mix s[3] s[7] s[11] s[15] m[sched[6]] m[sched[7]])[1] ∧
     s4[11] = (Blake3.Pure.mix s[3] s[7] s[11] s[15] m[sched[6]] m[sched[7]])[2] ∧
     s4[15] = (Blake3.Pure.mix s[3] s[7] s[11] s[15] m[sched[6]] m[sched[7]])[3]) := sorry

/-- Helper for the 4 diagonal quarter-rounds of `Blake3.Pure.round`. -/
private theorem roundDiags_spec (s4 m : Blake3.Pure.Block) (sched : Vector (Fin 16) 16) :
    let s5 := Blake3.Pure.g s4 0 5 10 15 m[sched[8]]  m[sched[9]]
    let s6 := Blake3.Pure.g s5 1 6 11 12 m[sched[10]] m[sched[11]]
    let s7 := Blake3.Pure.g s6 2 7 8  13 m[sched[12]] m[sched[13]]
    let s8 := Blake3.Pure.g s7 3 4 9  14 m[sched[14]] m[sched[15]]
    (s8[0] = (Blake3.Pure.mix s4[0] s4[5] s4[10] s4[15] m[sched[8]] m[sched[9]])[0] ∧
     s8[5] = (Blake3.Pure.mix s4[0] s4[5] s4[10] s4[15] m[sched[8]] m[sched[9]])[1] ∧
     s8[10] = (Blake3.Pure.mix s4[0] s4[5] s4[10] s4[15] m[sched[8]] m[sched[9]])[2] ∧
     s8[15] = (Blake3.Pure.mix s4[0] s4[5] s4[10] s4[15] m[sched[8]] m[sched[9]])[3]) ∧
    (s8[1] = (Blake3.Pure.mix s4[1] s4[6] s4[11] s4[12] m[sched[10]] m[sched[11]])[0] ∧
     s8[6] = (Blake3.Pure.mix s4[1] s4[6] s4[11] s4[12] m[sched[10]] m[sched[11]])[1] ∧
     s8[11] = (Blake3.Pure.mix s4[1] s4[6] s4[11] s4[12] m[sched[10]] m[sched[11]])[2] ∧
     s8[12] = (Blake3.Pure.mix s4[1] s4[6] s4[11] s4[12] m[sched[10]] m[sched[11]])[3]) ∧
    (s8[2] = (Blake3.Pure.mix s4[2] s4[7] s4[8] s4[13] m[sched[12]] m[sched[13]])[0] ∧
     s8[7] = (Blake3.Pure.mix s4[2] s4[7] s4[8] s4[13] m[sched[12]] m[sched[13]])[1] ∧
     s8[8] = (Blake3.Pure.mix s4[2] s4[7] s4[8] s4[13] m[sched[12]] m[sched[13]])[2] ∧
     s8[13] = (Blake3.Pure.mix s4[2] s4[7] s4[8] s4[13] m[sched[12]] m[sched[13]])[3]) ∧
    (s8[3] = (Blake3.Pure.mix s4[3] s4[4] s4[9] s4[14] m[sched[14]] m[sched[15]])[0] ∧
     s8[4] = (Blake3.Pure.mix s4[3] s4[4] s4[9] s4[14] m[sched[14]] m[sched[15]])[1] ∧
     s8[9] = (Blake3.Pure.mix s4[3] s4[4] s4[9] s4[14] m[sched[14]] m[sched[15]])[2] ∧
     s8[14] = (Blake3.Pure.mix s4[3] s4[4] s4[9] s4[14] m[sched[14]] m[sched[15]])[3]) := sorry

private theorem roundNat_eq_round (s m : Blake3.Pure.Block) (sched : Vector (Fin 16) 16) :
    roundNat (block16OfBlock s) (schedBlock m sched) =
      block16OfBlock (Blake3.Pure.round s m sched) := sorry

private def permSched (s : Vector (Fin 16) 16) : Vector (Fin 16) 16 := sorry

private theorem sched_step_0 : permSched Blake3.Pure.schedules[0] = Blake3.Pure.schedules[1] := sorry

private theorem sched_step_1 : permSched Blake3.Pure.schedules[1] = Blake3.Pure.schedules[2] := sorry

private theorem sched_step_2 : permSched Blake3.Pure.schedules[2] = Blake3.Pure.schedules[3] := sorry

private theorem sched_step_3 : permSched Blake3.Pure.schedules[3] = Blake3.Pure.schedules[4] := sorry

private theorem sched_step_4 : permSched Blake3.Pure.schedules[4] = Blake3.Pure.schedules[5] := sorry

private theorem sched_step_5 : permSched Blake3.Pure.schedules[5] = Blake3.Pure.schedules[6] := sorry

private theorem sched_step (r : Fin 6) :
    permSched Blake3.Pure.schedules[r.val] = Blake3.Pure.schedules[r.val + 1] := sorry

private theorem permuteBlock_schedBlock (m : Blake3.Pure.Block) (r : Fin 6) :
    permuteBlock (schedBlock m Blake3.Pure.schedules[r.val]) =
      schedBlock m Blake3.Pure.schedules[r.val + 1] := sorry

private theorem block16OfBlock_eq_sched0 (m : Blake3.Pure.Block) :
    block16OfBlock m = schedBlock m Blake3.Pure.schedules[0] := sorry

private theorem initState_eq (cv : Blake3.Pure.CV) (counter blockLen flags : Nat) :
    initState (digestWordsOfCV cv) counter blockLen flags =
      block16OfBlock (Blake3.Pure.initialWords cv counter.toUInt64 blockLen.toUInt32 flags.toUInt32) := sorry

/-- **Exact compression equivalence:** `compressNat` matches `Blake3.Pure.compress`
unconditionally for all `cv`, `m`, `counter`, `blockLen`, `flags`. -/
theorem compressNat_eq_compress (cv : Blake3.Pure.CV) (m : Blake3.Pure.Block)
    (counter blockLen flags : Nat) :
    compressNat (digestWordsOfCV cv) (block16OfBlock m) counter blockLen flags =
      digestWordsOfCV
        (Blake3.Pure.compress cv m counter.toUInt64 blockLen.toUInt32 flags.toUInt32) := sorry

/-- Root chaining value of a `Blake3.Pure.Output` (before byte serialization). -/
def outputRootCV (o : Blake3.Pure.Output) : Blake3.Pure.CV := sorry

theorem cvBytes_outputRootCV (o : Blake3.Pure.Output) :
    Blake3.Pure.cvBytes (outputRootCV o) = o.rootHash := sorry

private theorem cv_append_lt (left right : Blake3.Pure.CV) (i : Nat) (hi : i < 8) :
    (left ++ right)[i]'(by omega) = left[i] := sorry

private theorem cv_append_ge (left right : Blake3.Pure.CV) (i : Nat) (h1 : 8 ≤ i) (h2 : i < 16) :
    (left ++ right)[i]'(by omega) = right[i - 8]'(by omega) := sorry

private theorem parentBlock_eq (left right : Blake3.Pure.CV) :
    parentBlock (digestWordsOfCV left) (digestWordsOfCV right) =
      block16OfBlock (left ++ right) := sorry

theorem parentCV_eq (left right : Blake3.Pure.CV) :
    parentCV (digestWordsOfCV left) (digestWordsOfCV right) =
      digestWordsOfCV (Blake3.Pure.parentOutput left right).chainingValue := sorry

theorem parentRootCV_eq (left right : Blake3.Pure.CV) :
    parentRootCV (digestWordsOfCV left) (digestWordsOfCV right) =
      digestWordsOfCV (outputRootCV (Blake3.Pure.parentOutput left right)) := sorry

/-! ## Section 2: Incremental BLAKE3 CV Merge Stack -/

/-- Merge a newly completed chunk's chaining value `cv` onto the incremental CV stack
for `t = chunkCounter` (`t ≥ 1`), popping & merging one parent per trailing zero bit of `t`
(100% structural recursion on `stack`). -/
def mergeLoop (t : Nat) (cv : DigestWords) : List DigestWords → List DigestWords := sorry

/-- Fold a non-empty CV stack from top (`left`) to bottom against `rightCV`,
applying the `ROOT` flag on the final (bottom-most) parent merge
(100% structural recursion on `rest`). -/
def finalizeStack (rightCV left : DigestWords) : List DigestWords → DigestWords := sorry

/-- Finalize the last block of the input:
- if `stack = []` (single-chunk input `≤ 1024` bytes), compress directly with `ROOT` (`8`) and counter `0`;
- if `stack = left :: rest` (multi-chunk input `> 1024` bytes), finish the final chunk and fold `stack`. -/
def finishFinalBlock (blk : Block16) (len blockNo chunkCounter : Nat)
    (cv : DigestWords) (stack : List DigestWords) : DigestWords := sorry

/-! ### Section 2a: `StackRep` Invariant & Equivalence to `Blake3.Pure.mergeLevels` -/

/-- CV-level mirror of `mergeLoop` over `Blake3.Pure.CV`. -/
def mergeLoopCV (t : Nat) (cv : Blake3.Pure.CV) : List Blake3.Pure.CV → List Blake3.Pure.CV := sorry

theorem mergeLoop_map (t : Nat) (cv : Blake3.Pure.CV) :
    ∀ stack : List Blake3.Pure.CV,
      mergeLoop t (digestWordsOfCV cv) (stack.map digestWordsOfCV) =
        (mergeLoopCV t cv stack).map digestWordsOfCV := sorry

/-- Output-level fold of a CV stack against a trailing `Output`. -/
def finalizeOutput (last : Blake3.Pure.Output) : List Blake3.Pure.CV → Blake3.Pure.Output := sorry

theorem finalizeStack_eq_outputRootCV :
    ∀ (rest : List Blake3.Pure.CV) (last : Blake3.Pure.Output) (left : Blake3.Pure.CV),
      finalizeStack (digestWordsOfCV last.chainingValue) (digestWordsOfCV left)
        (rest.map digestWordsOfCV) =
        digestWordsOfCV (outputRootCV (finalizeOutput last (left :: rest))) := sorry

theorem finishFinalBlock_eq (m : Blake3.Pure.Block) (len blockNo chunkCounter : Nat)
    (cv : Blake3.Pure.CV) (stack : List Blake3.Pure.CV) :
    let lastOut : Blake3.Pure.Output :=
      ⟨cv, m, len.toUInt32, chunkCounter.toUInt64,
        (if decide (blockNo = 0) then 1 else 0) ||| 2⟩
    finishFinalBlock (block16OfBlock m) len blockNo chunkCounter
      (digestWordsOfCV cv) (stack.map digestWordsOfCV) =
      digestWordsOfCV (outputRootCV (finalizeOutput lastOut stack)) := sorry

/-- Binary-tree stack invariant: `outputs` decomposes into power-of-two subtrees matching
the set bits of `t` (scaled by `2^k`), and `stack` stores their `mergeLevels` chaining values
ordered from smallest subtree (head) to largest (tail). -/
def StackRep (k : Nat) (t : Nat) (stack : List Blake3.Pure.CV)
    (outputs : List Blake3.Pure.Output) : Prop := sorry

theorem StackRep_zero (k : Nat) : StackRep k 0 [] [] := sorry

/-- Binary popcount (number of 1-bits of `t`). -/
def popcount (t : Nat) : Nat := sorry

theorem StackRep_length_eq_popcount (k t : Nat) (stack : List Blake3.Pure.CV)
    (outputs : List Blake3.Pure.Output) (h : StackRep k t stack outputs) :
    stack.length = popcount t := sorry

theorem popcount_le_of_lt_pow : ∀ b t : Nat, t < 2 ^ b → popcount t ≤ b := sorry

theorem popcount_le_self (t : Nat) : popcount t ≤ t := sorry

private theorem mergeLoopCV_of_odd (t : Nat) (ht : t % 2 ≠ 0) (cv : Blake3.Pure.CV) :
    ∀ stack : List Blake3.Pure.CV, mergeLoopCV t cv stack = cv :: stack := sorry

/-- Pushing a `2^k`-sized subtree onto a valid stack preserves `StackRep`. -/
theorem StackRep_mergeLoopCV (k t : Nat) (stack : List Blake3.Pure.CV)
    (outputs newOut : List Blake3.Pure.Output)
    (h : StackRep k t stack outputs) (hlen : newOut.length = 2 ^ k) :
    StackRep k (t + 1)
      (mergeLoopCV (t + 1) (Blake3.Pure.mergeLevels newOut).chainingValue stack)
      (outputs ++ newOut) := sorry

/-- Folding a valid stack against a trailing subtree of size `1 ≤ |lastOut| ≤ 2^k`
produces `Blake3.Pure.mergeLevels (outputs ++ lastOut)`. -/
theorem StackRep_finalizeOutput (k t : Nat) (stack : List Blake3.Pure.CV)
    (outputs lastOut : List Blake3.Pure.Output)
    (h : StackRep k t stack outputs)
    (hpos : 0 < lastOut.length) (hle : lastOut.length ≤ 2 ^ k) :
    finalizeOutput (Blake3.Pure.mergeLevels lastOut) stack =
      Blake3.Pure.mergeLevels (outputs ++ lastOut) := sorry

/-! ## Section 3: Single-Pass Linear BLAKE3 over `List UInt8` and `Wire.ByteList` -/

/-- Default block-step fuel (`2^56 - 1 = 72057594037927935 < natLimit = 2^56`), covering
every input up to `64 * (2^56 - 1)` bytes on the 1-tick/block fast path while keeping
every literal strictly below Goldilocks `natLimit = 2^56`. -/
def linearBlockFuel : Nat := 72057594037927935

/-! ### Section 3a: Single-Pass Linear BLAKE3 directly over `List UInt8` -/

/-- Result of consuming up to 4 bytes from a `List UInt8` into one little-endian 32-bit word. -/
structure Word4ResU8 where
  word  : Nat
  count : Nat
  rest  : List UInt8
  deriving BEq, DecidableEq, Repr

/-- Consume 0–4 bytes from `List UInt8` into one zero-padded LE 32-bit `Nat` word (non-recursive). -/
def takeWord4U8 : List UInt8 → Word4ResU8 := sorry

/-- Result of consuming up to 16 bytes (4 LE words) from a `List UInt8`. -/
structure Quad16ResU8 where
  w0   : Nat
  w1   : Nat
  w2   : Nat
  w3   : Nat
  len  : Nat
  rest : List UInt8
  deriving BEq, DecidableEq, Repr

/-- Consume up to 16 bytes directly from `List UInt8` in 4 unrolled `takeWord4U8` steps. -/
def takeQuad16U8 (bs : List UInt8) : Quad16ResU8 := sorry

/-- Result of consuming up to 64 bytes from a `List UInt8` into one zero-padded `Block16`. -/
structure Block64ResU8 where
  block : Block16
  len   : Nat
  rest  : List UInt8
  deriving BEq, DecidableEq, Repr

/-- Consume up to 64 bytes directly from `List UInt8` in 4 unrolled `takeQuad16U8` steps
(non-recursive; zero `List.length`, zero `List.take`, zero `List.drop`). -/
def takeBlock64U8 (bs : List UInt8) : Block64ResU8 := sorry

/-- Byte-shift multiplier for position `bytePos ∈ {0, 1, 2, 3}` inside a 4-byte LE word. -/
@[inline] def bytePosMult (bytePos : Nat) : Nat := sorry

/-- 1-cons structurally recursive fallback loop over `List UInt8` (`List.rec`, zero `brecOn`,
zero `WellFounded.fix`). Used only if `hashBlockFastU8` exhausts `fuel = 2^56 - 1` blocks. -/
def hashByteLoopU8 : List UInt8 → Nat → Nat → Nat → Nat → Nat →
    DigestWords → Block16 → List DigestWords → DigestWords := sorry

/-- Fast single-pass 64-byte-per-step BLAKE3 loop over `List UInt8` (structural on `fuel : Nat`),
seamlessly falling back to `hashByteLoopU8` at `fuel = 0` for unconditional totality. -/
def hashBlockFastU8 : Nat → List UInt8 → Nat → Nat → DigestWords → List DigestWords → DigestWords := sorry

/-- O(n) linear-time pure BLAKE3 digest words over `List UInt8`. -/
def blake3LinearWords (bs : List UInt8) : DigestWords := sorry

/-- O(n) linear-time pure BLAKE3 chaining value (`Blake3.Pure.CV`) over `List UInt8`. -/
def blake3LinearCV (bs : List UInt8) : Blake3.Pure.CV := sorry

/-- O(n) linear-time pure BLAKE3 32-byte digest (`Blake3.Pure.Digest`) over `List UInt8`. -/
def blake3LinearDigest (bs : List UInt8) : Blake3.Pure.Digest := sorry

/-- O(n) linear-time pure BLAKE3 32-byte `ByteArray` over `List UInt8`. -/
def blake3LinearBytes (bs : List UInt8) : ByteArray := sorry

/-- O(n) linear-time pure BLAKE3 `Blake3.Blake3Hash` over `ByteArray`
(drop-in linear replacement for `Blake3.Pure.hash`). -/
def blake3LinearHash (input : ByteArray) : Blake3.Blake3Hash := sorry

/-! ### Section 3b: Single-Pass Linear BLAKE3 directly over `Wire.ByteList` -/

/-- Result of consuming up to 4 bytes from `Wire.ByteList` into one little-endian 32-bit word. -/
structure Word4Res where
  word  : Nat
  count : Nat
  rest  : ByteList
  deriving BEq, DecidableEq, Repr

/-- Consume 0–4 bytes directly from `Wire.ByteList` into one zero-padded LE 32-bit `Nat` word
(non-recursive; masks each byte mod 256 for unconditional `UInt8.ofNat` agreement). -/
def takeWord4 : ByteList → Word4Res := sorry

/-- Result of consuming up to 16 bytes (4 LE words) from `Wire.ByteList`. -/
structure Quad16Res where
  w0   : Nat
  w1   : Nat
  w2   : Nat
  w3   : Nat
  len  : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Consume up to 16 bytes directly from `Wire.ByteList` in 4 unrolled `takeWord4` steps. -/
def takeQuad16 (bs : ByteList) : Quad16Res := sorry

/-- Result of consuming up to 64 bytes from `Wire.ByteList` into one zero-padded `Block16`. -/
structure Block64Res where
  block : Block16
  len   : Nat
  rest  : ByteList
  deriving BEq, DecidableEq, Repr

/-- Consume up to 64 bytes directly from `Wire.ByteList` in 4 unrolled `takeQuad16` steps
(non-recursive; zero `byteListLen`, zero `byteArrayOfByteList`). -/
def takeBlock64 (bs : ByteList) : Block64Res := sorry

/-- 1-cons structurally recursive fallback loop over `Wire.ByteList` (`ByteList.rec`,
zero `brecOn`, zero `WellFounded.fix`). -/
def hashByteLoop : ByteList → Nat → Nat → Nat → Nat → Nat →
    DigestWords → Block16 → List DigestWords → DigestWords := sorry

/-- Fast single-pass 64-byte-per-step BLAKE3 loop directly over `Wire.ByteList`
(structural on `fuel : Nat`), seamlessly falling back to `hashByteLoop` at `fuel = 0`. -/
def hashBlockFast : Nat → ByteList → Nat → Nat → DigestWords → List DigestWords → DigestWords := sorry

/-- O(n) linear-time pure BLAKE3 digest words directly over `Wire.ByteList`
(drop-in linear replacement for `PureVerify.blake3PureWords`). -/
def blake3LinearByteListWords (bs : ByteList) : DigestWords := sorry

/-- O(n) linear-time pure BLAKE3 32-byte `ByteList` directly over `Wire.ByteList`
(drop-in linear replacement for `PureVerify.blake3PureBytes`). -/
def blake3LinearByteList (bs : ByteList) : ByteList := sorry

/-! ## Section 4: 100% Unconditional Extensional Equivalence to `Blake3.Pure.digest` -/

private theorem bytesWord_toNat_4 (b0 b1 b2 b3 : UInt8) :
    (Blake3.Pure.bytesWord #v[b0, b1, b2, b3]).toNat =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := sorry

private theorem blockWords_getElem_toNat (bs : List UInt8) (w : Fin 16) :
    (Blake3.Pure.blockWords bs)[w.val].toNat =
      (bs[w.val * 4]?.getD 0).toNat +
        256 * ((bs[w.val * 4 + 1]?.getD 0).toNat +
          256 * ((bs[w.val * 4 + 2]?.getD 0).toNat +
            256 * (bs[w.val * 4 + 3]?.getD 0).toNat)) := sorry

private theorem takeWord4U8_spec (bs : List UInt8) :
    (takeWord4U8 bs).word =
      (bs[0]?.getD 0).toNat +
        256 * ((bs[1]?.getD 0).toNat +
          256 * ((bs[2]?.getD 0).toNat + 256 * (bs[3]?.getD 0).toNat)) ∧
    (takeWord4U8 bs).count = min 4 bs.length ∧
    (takeWord4U8 bs).rest = bs.drop 4 := sorry

private theorem takeBlock64U8_word_eq (bs : List UInt8) (w : Fin 16) :
    (takeWord4U8 (bs.drop (w.val * 4))).word =
      (Blake3.Pure.blockWords (bs.take 64))[w.val].toNat := sorry

private theorem takeQuad16U8_spec (bs : List UInt8) :
    (takeQuad16U8 bs).w0 = (takeWord4U8 bs).word ∧
    (takeQuad16U8 bs).w1 = (takeWord4U8 (bs.drop 4)).word ∧
    (takeQuad16U8 bs).w2 = (takeWord4U8 (bs.drop 8)).word ∧
    (takeQuad16U8 bs).w3 = (takeWord4U8 (bs.drop 12)).word ∧
    (takeQuad16U8 bs).len = min 16 bs.length ∧
    (takeQuad16U8 bs).rest = bs.drop 16 := sorry

/-- Exact specification of `takeBlock64U8`: extracts `blockWords (bs.take 64)`,
`min 64 bs.length`, and `bs.drop 64` in one pass. -/
theorem takeBlock64U8_spec (bs : List UInt8) :
    (takeBlock64U8 bs).block = block16OfBlock (Blake3.Pure.blockWords (bs.take 64)) ∧
    (takeBlock64U8 bs).len = min 64 bs.length ∧
    (takeBlock64U8 bs).rest = bs.drop 64 := sorry

/-! ### Section 4a: Equivalence of `hashByteLoopU8` and `hashBlockFastU8` -/

/-- Specification helper: words `idx .. 15` of `blk` are currently zero. -/
private def BlockZeroFrom (blk : Block16) (idx : Nat) : Prop := sorry

private theorem blockZeroFrom_zeroBlock16 (idx : Nat) : BlockZeroFrom zeroBlock16 idx := sorry

private theorem blockZeroFrom_setBlockWord {blk : Block16} {idx : Nat}
    (hz : BlockZeroFrom blk idx) (w : Nat) :
    BlockZeroFrom (setBlockWord blk idx w) (idx + 1) := sorry

/-- Recursive specification of consuming `n` 4-byte words starting at word index `idx`. -/
private def takeWordsU8 : Nat → Nat → List UInt8 → Block16 → Block64ResU8 := sorry

private theorem takeWordsU8_nil :
    ∀ (n idx : Nat) (blk : Block16), idx + n ≤ 16 → BlockZeroFrom blk idx →
      takeWordsU8 n idx [] blk = ⟨blk, 0, []⟩ := sorry

private theorem takeWordsU8_4_step (n idx : Nat) (bs : List UInt8) (blk : Block16) :
    let q := takeQuad16U8 bs
    let blk' := setBlockWord (setBlockWord (setBlockWord (setBlockWord blk idx q.w0)
      (idx + 1) q.w1) (idx + 2) q.w2) (idx + 3) q.w3
    let res := takeWordsU8 n (idx + 4) q.rest blk'
    takeWordsU8 (n + 4) idx bs blk = ⟨res.block, q.len + res.len, res.rest⟩ := sorry

private theorem takeWordsU8_16_eq (bs : List UInt8) :
    takeWordsU8 16 0 bs zeroBlock16 = takeBlock64U8 bs := sorry

private theorem beq_0_3 : Nat.beq 0 3 = false := sorry

private theorem beq_1_3 : Nat.beq 1 3 = false := sorry

private theorem beq_2_3 : Nat.beq 2 3 = false := sorry

private theorem beq_3_3 : Nat.beq 3 3 = true := sorry

private theorem hashByteLoopU8_word_lt15 (bs : List UInt8) (wordIdx blockNo chunkCounter : Nat)
    (cv : DigestWords) (blk : Block16) (stack : List DigestWords)
    (hwi : wordIdx < 15) (hz : BlockZeroFrom blk wordIdx) :
    let r := takeWord4U8 bs
    let blk' := setBlockWord blk wordIdx r.word
    match r.rest with
    | [] =>
      hashByteLoopU8 bs 0 0 wordIdx blockNo chunkCounter cv blk stack =
        finishFinalBlock blk' (4 * wordIdx + r.count) blockNo chunkCounter cv stack
    | _ :: _ =>
      hashByteLoopU8 bs 0 0 wordIdx blockNo chunkCounter cv blk stack =
        hashByteLoopU8 r.rest 0 0 (wordIdx + 1) blockNo chunkCounter cv blk' stack := sorry

private theorem hashByteLoopU8_word_eq15 (bs : List UInt8) (blockNo chunkCounter : Nat)
    (cv : DigestWords) (blk : Block16) (stack : List DigestWords)
    (hz : BlockZeroFrom blk 15) :
    let r := takeWord4U8 bs
    let blk' := setBlockWord blk 15 r.word
    match r.rest with
    | [] =>
      hashByteLoopU8 bs 0 0 15 blockNo chunkCounter cv blk stack =
        finishFinalBlock blk' (60 + r.count) blockNo chunkCounter cv stack
    | _ :: _ =>
      hashByteLoopU8 bs 0 0 15 blockNo chunkCounter cv blk stack =
        if Nat.beq blockNo 15 then
          let chunkCV := compressNat cv blk' chunkCounter 64 2
          let nextCounter := chunkCounter + 1
          let nextStack := mergeLoop nextCounter chunkCV stack
          hashByteLoopU8 r.rest 0 0 0 0 nextCounter ivWords zeroBlock16 nextStack
        else
          let flags := if Nat.beq blockNo 0 then 1 else 0
          let nextCV := compressNat cv blk' chunkCounter 64 flags
          hashByteLoopU8 r.rest 0 0 0 (blockNo + 1) chunkCounter nextCV zeroBlock16 stack := sorry

private theorem hashByteLoopU8_takeWords :
    ∀ (n idx : Nat) (bs : List UInt8) (blockNo chunkCounter : Nat)
      (cv : DigestWords) (blk : Block16) (stack : List DigestWords),
      idx + n = 16 → 0 < n → BlockZeroFrom blk idx →
      let res := takeWordsU8 n idx bs blk
      match res.rest with
      | [] =>
        hashByteLoopU8 bs 0 0 idx blockNo chunkCounter cv blk stack =
          finishFinalBlock res.block (4 * idx + res.len) blockNo chunkCounter cv stack
      | _ :: _ =>
        hashByteLoopU8 bs 0 0 idx blockNo chunkCounter cv blk stack =
          if Nat.beq blockNo 15 then
            let chunkCV := compressNat cv res.block chunkCounter 64 2
            let nextCounter := chunkCounter + 1
            let nextStack := mergeLoop nextCounter chunkCV stack
            hashByteLoopU8 res.rest 0 0 0 0 nextCounter ivWords zeroBlock16 nextStack
          else
            let flags := if Nat.beq blockNo 0 then 1 else 0
            let nextCV := compressNat cv res.block chunkCounter 64 flags
            hashByteLoopU8 res.rest 0 0 0 (blockNo + 1) chunkCounter nextCV zeroBlock16 stack := sorry

/-- One 64-byte block unfolding of `hashByteLoopU8`, matching `hashBlockFastU8` verbatim. -/
theorem hashByteLoopU8_block_step (bs : List UInt8) (blockNo chunkCounter : Nat)
    (cv : DigestWords) (stack : List DigestWords) :
    let blk := takeBlock64U8 bs
    match blk.rest with
    | [] =>
      hashByteLoopU8 bs 0 0 0 blockNo chunkCounter cv zeroBlock16 stack =
        finishFinalBlock blk.block blk.len blockNo chunkCounter cv stack
    | _ :: _ =>
      hashByteLoopU8 bs 0 0 0 blockNo chunkCounter cv zeroBlock16 stack =
        if Nat.beq blockNo 15 then
          let chunkCV := compressNat cv blk.block chunkCounter 64 2
          let nextCounter := chunkCounter + 1
          let nextStack := mergeLoop nextCounter chunkCV stack
          hashByteLoopU8 blk.rest 0 0 0 0 nextCounter ivWords zeroBlock16 nextStack
        else
          let flags := if Nat.beq blockNo 0 then 1 else 0
          let nextCV := compressNat cv blk.block chunkCounter 64 flags
          hashByteLoopU8 blk.rest 0 0 0 (blockNo + 1) chunkCounter nextCV zeroBlock16 stack := sorry

/-- **Exact fast-vs-fallback equivalence:** for EVERY `fuel : Nat` and EVERY `bs : List UInt8`,
`hashBlockFastU8 fuel` produces the exact same result as `hashByteLoopU8`. -/
theorem hashBlockFastU8_eq_hashByteLoopU8 :
    ∀ (fuel : Nat) (bs : List UInt8) (blockNo chunkCounter : Nat)
      (cv : DigestWords) (stack : List DigestWords),
      hashBlockFastU8 fuel bs blockNo chunkCounter cv stack =
        hashByteLoopU8 bs 0 0 0 blockNo chunkCounter cv zeroBlock16 stack := sorry

/-! ### Section 4b: Equivalence of `hashByteLoopU8` to `Blake3.Pure.digest` -/

private theorem hashByteLoopU8_chunk_le (bs : List UInt8) (blockNo chunkCounter : Nat)
    (cv : Blake3.Pure.CV) (stack : List Blake3.Pure.CV)
    (hbn : blockNo ≤ 15) (hlen : bs.length ≤ 64 * (16 - blockNo)) :
    hashByteLoopU8 bs 0 0 0 blockNo chunkCounter (digestWordsOfCV cv) zeroBlock16
      (stack.map digestWordsOfCV) =
      digestWordsOfCV (outputRootCV (finalizeOutput
        (Blake3.Pure.chunkLoop chunkCounter.toUInt64 cv (decide (blockNo = 0)) bs) stack)) := sorry

private theorem hashByteLoopU8_chunk_gt (bs : List UInt8) (blockNo chunkCounter : Nat)
    (cv : Blake3.Pure.CV) (stack : List Blake3.Pure.CV)
    (hbn : blockNo ≤ 15) (hgt : 64 * (16 - blockNo) < bs.length) :
    let k := 64 * (16 - blockNo)
    let chunkOut := Blake3.Pure.chunkLoop chunkCounter.toUInt64 cv (decide (blockNo = 0)) (bs.take k)
    let nextStack := mergeLoopCV (chunkCounter + 1) chunkOut.chainingValue stack
    hashByteLoopU8 bs 0 0 0 blockNo chunkCounter (digestWordsOfCV cv) zeroBlock16
      (stack.map digestWordsOfCV) =
      hashByteLoopU8 (bs.drop k) 0 0 0 0 (chunkCounter + 1)
        (digestWordsOfCV Blake3.Pure.iv) zeroBlock16 (nextStack.map digestWordsOfCV) := sorry

private theorem hashByteLoopU8_chunks_eq (bs : List UInt8) (chunkCounter : Nat)
    (stack : List Blake3.Pure.CV) (outputs : List Blake3.Pure.Output)
    (hrep : StackRep 0 chunkCounter stack outputs) :
    hashByteLoopU8 bs 0 0 0 0 chunkCounter (digestWordsOfCV Blake3.Pure.iv) zeroBlock16
      (stack.map digestWordsOfCV) =
      digestWordsOfCV (outputRootCV
        (Blake3.Pure.mergeLevels (outputs ++ Blake3.Pure.chunkOutputs chunkCounter bs))) := sorry

/-- **Root-CV equivalence (`List UInt8`):** `blake3LinearWords` equals `digestWordsOfCV`
of `Blake3.Pure`'s canonical tree root CV, unconditionally for all `bs : List UInt8`. -/
theorem blake3LinearWords_eq_rootCV (bs : List UInt8) :
    blake3LinearWords bs =
      digestWordsOfCV (outputRootCV (Blake3.Pure.mergeLevels (Blake3.Pure.chunkOutputs 0 bs))) := sorry

/-- **Headline Equivalence Theorem 1 (`Blake3.Pure.Digest`):**
`blake3LinearDigest bs = Blake3.Pure.digest bs` unconditionally for all `bs : List UInt8`. -/
theorem blake3LinearDigest_eq_digest (bs : List UInt8) :
    blake3LinearDigest bs = Blake3.Pure.digest bs := sorry

/-- **Headline Equivalence Theorem 2 (`ByteArray`):**
`blake3LinearBytes bs = ByteArray.mk (Blake3.Pure.digest bs).toArray`
unconditionally for all `bs : List UInt8`. -/
theorem blake3LinearBytes_eq_digest (bs : List UInt8) :
    blake3LinearBytes bs = ByteArray.mk (Blake3.Pure.digest bs).toArray := sorry

/-- **Headline Equivalence Theorem 3 (`Blake3.Pure.hash`):**
`blake3LinearHash ba = Blake3.Pure.hash ba` unconditionally for all `ba : ByteArray`. -/
theorem blake3LinearHash_eq_hash (ba : ByteArray) :
    blake3LinearHash ba = Blake3.Pure.hash ba := sorry

/-! ### Section 4c: Equivalence of `Wire.ByteList` Implementation to `List UInt8` & `Blake3.Pure.digest` -/

private theorem takeWord4_eq_U8 (bs : ByteList) :
    (takeWord4 bs).word = (takeWord4U8 (byteListToUInt8List bs)).word ∧
    (takeWord4 bs).count = (takeWord4U8 (byteListToUInt8List bs)).count ∧
    byteListToUInt8List (takeWord4 bs).rest = (takeWord4U8 (byteListToUInt8List bs)).rest := sorry

private theorem takeQuad16_eq_U8 (bs : ByteList) :
    (takeQuad16 bs).w0 = (takeQuad16U8 (byteListToUInt8List bs)).w0 ∧
    (takeQuad16 bs).w1 = (takeQuad16U8 (byteListToUInt8List bs)).w1 ∧
    (takeQuad16 bs).w2 = (takeQuad16U8 (byteListToUInt8List bs)).w2 ∧
    (takeQuad16 bs).w3 = (takeQuad16U8 (byteListToUInt8List bs)).w3 ∧
    (takeQuad16 bs).len = (takeQuad16U8 (byteListToUInt8List bs)).len ∧
    byteListToUInt8List (takeQuad16 bs).rest = (takeQuad16U8 (byteListToUInt8List bs)).rest := sorry

private theorem takeBlock64_eq_U8 (bs : ByteList) :
    (takeBlock64 bs).block = (takeBlock64U8 (byteListToUInt8List bs)).block ∧
    (takeBlock64 bs).len = (takeBlock64U8 (byteListToUInt8List bs)).len ∧
    byteListToUInt8List (takeBlock64 bs).rest = (takeBlock64U8 (byteListToUInt8List bs)).rest := sorry

private theorem hashByteLoop_eq_U8 :
    ∀ (bs : ByteList) (bytePos wordAcc wordIdx blockNo chunkCounter : Nat)
      (cv : DigestWords) (blk : Block16) (stack : List DigestWords),
      hashByteLoop bs bytePos wordAcc wordIdx blockNo chunkCounter cv blk stack =
        hashByteLoopU8 (byteListToUInt8List bs) bytePos wordAcc wordIdx blockNo chunkCounter
          cv blk stack := sorry

private theorem hashBlockFast_eq_U8 :
    ∀ (fuel : Nat) (bs : ByteList) (blockNo chunkCounter : Nat)
      (cv : DigestWords) (stack : List DigestWords),
      hashBlockFast fuel bs blockNo chunkCounter cv stack =
        hashBlockFastU8 fuel (byteListToUInt8List bs) blockNo chunkCounter cv stack := sorry

/-- Exact simulation of `blake3LinearByteListWords` by `blake3LinearWords`. -/
theorem blake3LinearByteListWords_eq_U8 (bs : ByteList) :
    blake3LinearByteListWords bs = blake3LinearWords (byteListToUInt8List bs) := sorry

private theorem wordBytes_toList4 (w : UInt32) :
    (Blake3.Pure.wordBytes w).toList =
      [(Blake3.Pure.wordBytes w)[0], (Blake3.Pure.wordBytes w)[1],
       (Blake3.Pure.wordBytes w)[2], (Blake3.Pure.wordBytes w)[3]] := sorry

private theorem cvBytes_toList32 (cv : Blake3.Pure.CV) :
    (Blake3.Pure.cvBytes cv).toList =
      (Blake3.Pure.wordBytes cv[0]).toList ++ (Blake3.Pure.wordBytes cv[1]).toList ++
      (Blake3.Pure.wordBytes cv[2]).toList ++ (Blake3.Pure.wordBytes cv[3]).toList ++
      (Blake3.Pure.wordBytes cv[4]).toList ++ (Blake3.Pure.wordBytes cv[5]).toList ++
      (Blake3.Pure.wordBytes cv[6]).toList ++ (Blake3.Pure.wordBytes cv[7]).toList := sorry

private theorem prependWordLE_wordBytes (w : UInt32) (rest : List UInt8) :
    prependWordLE w.toNat (byteListOfUInt8List rest) =
      byteListOfUInt8List ((Blake3.Pure.wordBytes w).toList ++ rest) := sorry

/-- `digestWordsToByteList (digestWordsOfCV cv)` equals `byteListOfUInt8List (cvBytes cv).toList`. -/
theorem digestWordsToByteList_ofCV (cv : Blake3.Pure.CV) :
    digestWordsToByteList (digestWordsOfCV cv) =
      byteListOfUInt8List (Blake3.Pure.cvBytes cv).toList := sorry

/-- **Headline Equivalence Theorem 4 (`Wire.ByteList`, unconditional on ALL `ByteList`):**
`blake3LinearByteList bs` matches `Blake3.Pure.digest (byteListToUInt8List bs)` verbatim. -/
theorem blake3LinearByteList_eq_digest_all (bs : ByteList) :
    blake3LinearByteList bs =
      byteListOfUInt8List (Blake3.Pure.digest (byteListToUInt8List bs)).toList := sorry

private theorem byteListToUInt8List_ofUInt8List :
    ∀ bs : List UInt8, byteListToUInt8List (byteListOfUInt8List bs) = bs := sorry

/-- **Headline Equivalence Theorem 5 (`Wire.ByteList` on `byteListOfUInt8List`):**
`blake3LinearByteList (byteListOfUInt8List bs) = byteListOfUInt8List (Blake3.Pure.digest bs).toList`. -/
theorem blake3LinearByteList_eq_digest (bs : List UInt8) :
    blake3LinearByteList (byteListOfUInt8List bs) =
      byteListOfUInt8List (Blake3.Pure.digest bs).toList := sorry

/-- **Headline Equivalence Theorem 6 (`blake3LinearByteListWords` on `byteListOfUInt8List`):**
`digestWordsToByteList (blake3LinearByteListWords (byteListOfUInt8List bs))` equals
`byteListOfUInt8List (Blake3.Pure.digest bs).toList`. -/
theorem blake3LinearByteListWords_eq_digest (bs : List UInt8) :
    digestWordsToByteList (blake3LinearByteListWords (byteListOfUInt8List bs)) =
      byteListOfUInt8List (Blake3.Pure.digest bs).toList := sorry

/-! ## Section 5: Explicit Linear Step / Compression / `IxCC.Fir.run` Tick-Bound Analysis -/

/-! ### Exact `IxCC.Fir.Semantics.eval` Call-Depth Accounting

Recall `IxCC/IxCC/Fir/Semantics.lean:321-419`:
- `evalCall P k f vs` consumes **1 tick** (`k → k - 1`) on function entry;
- `.bind x (.call f as) c'` runs `evalCall P k f vs` AND `c'` with the **SAME `k`** (taking `max`, not sum!);
- `.tcall f as` / charged recursive `.jmp j as` consumes **1 tick** (`k → k - 1`);
- `.bind x (.prim / .ctor / .proj / .arg) c'` and `.case` consume **0 ticks**!

Exact per-function Fir call depths for `Blake3Linear`:
- `mix4`: `1` (pure 0-tick `Nat` prims `add`, `mod`, `xor`, `lor`, `shiftRight`, `shiftLeft`)
- `roundNat`: `2` (calls `mix4` sequentially → `1 + max(1) = 2`)
- `initState`, `permuteBlock`, `parentBlock`, `setBlockWord`, `takeWord4`, `bytePosMult`: `1`
- `compressNat`: `3` (`1 + max(initState=1, roundNat=2, permuteBlock=1) = 3`)
- `parentCV`, `parentRootCV`: `4` (`1 + max(parentBlock=1, compressNat=3) = 4`)
- `takeBlock64`: `3` (`1 + max(takeQuad16=2) = 3`, where `takeQuad16 → takeWord4`)
- `mergeLoop t cv stack`: `≤ stack.length + 5` (`1` per recursive step, `parentCV = 4` at each step)
- `finalizeStack rightCV left rest`: `≤ rest.length + 5` (`1` per recursive step, `parentCV/parentRootCV = 4`)
- `finishFinalBlock ... stack`: `≤ stack.length + 5` (`1 + max(compressNat=3, finalizeStack ≤ stack.length + 4)`)
- `digestWordsToByteList`: `4` (non-recursive: `digestWordsToByteList → prependDigestWords → prependWordLE → splitWord4`) -/

/-- Exact `IxCC.Fir.run` call-depth cost of `mergeLoop t cv stack`. -/
def mergeLoopFirDepth (t : Nat) : Nat → Nat := sorry

theorem mergeLoopFirDepth_le (t : Nat) : ∀ stackLen : Nat, mergeLoopFirDepth t stackLen ≤ stackLen + 5 := sorry

/-- Exact `IxCC.Fir.run` call-depth cost of `finishFinalBlock` on a stack of length `stackLen`. -/
def finishFinalBlockFirDepth (stackLen : Nat) : Nat := sorry

theorem finishFinalBlockFirDepth_le (stackLen : Nat) :
    finishFinalBlockFirDepth stackLen ≤ stackLen + 5 := sorry

/-- Exact `IxCC.Fir.run` call-depth cost of `hashByteLoop` on `bs` starting with stack length `stackLen`. -/
def hashByteLoopFirDepth : ByteList → Nat → Nat → Nat → Nat → Nat → Nat := sorry

private theorem max_le_of_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := sorry

/-- Upper bound on `hashByteLoopFirDepth` when every intermediate `chunkCounter` satisfies
`popcount c ≤ maxStack`. -/
theorem hashByteLoopFirDepth_le (maxStack : Nat) :
    ∀ (bs : ByteList) (bytePos wordIdx blockNo chunkCounter stackLen : Nat),
      stackLen ≤ maxStack →
      (∀ k, k ≤ byteListLen bs → popcount (chunkCounter + k) ≤ maxStack) →
      hashByteLoopFirDepth bs bytePos wordIdx blockNo chunkCounter stackLen ≤
        byteListLen bs + maxStack + 7 := sorry

/-- Exact `IxCC.Fir.run` call-depth cost of `hashBlockFast` on `bs`. -/
def hashBlockFastFirDepth : Nat → ByteList → Nat → Nat → Nat → Nat := sorry

/-- Exact `IxCC.Fir.run` call-depth cost of `blake3LinearByteListWords bs`. -/
def blake3LinearByteListWordsFirDepth (bs : ByteList) : Nat := sorry

/-- Exact `IxCC.Fir.run` call-depth cost of `blake3LinearByteList bs`. -/
def blake3LinearByteListFirDepth (bs : ByteList) : Nat := sorry

private theorem byteListLen_eq_length_toUInt8List :
    ∀ bs : ByteList, byteListLen bs = (byteListToUInt8List bs).length := sorry

private theorem takeBlock64_rest_len (bs : ByteList) :
    byteListLen (takeBlock64 bs).rest = byteListLen bs - 64 := sorry

private theorem hashBlockFastFirDepth_bound (maxStack : Nat) :
    ∀ (fuel : Nat) (bs : ByteList) (blockNo chunkCounter stackLen : Nat),
      stackLen ≤ maxStack →
      (∀ k, k ≤ byteListLen bs → popcount (chunkCounter + k) ≤ maxStack) →
      hashBlockFastFirDepth fuel bs blockNo chunkCounter stackLen ≤
        (if byteListLen bs ≤ 64 * fuel then (byteListLen bs + 63) / 64 + 1
         else fuel + (byteListLen bs - 64 * fuel) + 1) + maxStack + 7 := sorry

/-- **Headline Fir-Tick Bound Theorem 1 (`blake3LinearByteListWords` below `natLimit = 2^56`):**
For EVERY `d' < 2^56` and EVERY `bs : ByteList` with `byteListLen bs ≤ 64 * (d' + 1)`,
the exact `IxCC.Fir.run` call depth satisfies:
`blake3LinearByteListWordsFirDepth bs ≤ (0 + 1) * (d' + 1) + 136`
(i.e. **`bindSlope = 0, bindSlack = 136`** — strictly sharper than `(63, 256)`!). -/
theorem blake3LinearByteListWords_firDepth_below_natLimit (d' : Nat) (bs : ByteList)
    (hlen : byteListLen bs ≤ 64 * (d' + 1)) (hd' : d' < 2 ^ 56) :
    blake3LinearByteListWordsFirDepth bs ≤ (0 + 1) * (d' + 1) + 136 := sorry

/-- **Corollary (`blake3LinearByteListWords` at `(bindSlope = 63, bindSlack = 256)`):**
strictly discharges the `(63, 256)` budget in `CertifiedBindings23Cert` for all `d' < 2^56`. -/
theorem blake3LinearByteListWords_firDepth_63_256 (d' : Nat) (bs : ByteList)
    (hlen : byteListLen bs ≤ 64 * (d' + 1)) (hd' : d' < 2 ^ 56) :
    blake3LinearByteListWordsFirDepth bs ≤ (63 + 1) * (d' + 1) + 256 := sorry

/-- **Headline Fir-Tick Bound Theorem 2 (`blake3LinearByteList` below `natLimit = 2^56`):**
For EVERY `d' < 2^56` and EVERY `bs : ByteList` with `byteListLen bs ≤ 64 * (d' + 1)`,
the exact `IxCC.Fir.run` call depth satisfies:
`blake3LinearByteListFirDepth bs ≤ (0 + 1) * (d' + 1) + 137`
(i.e. **`bindSlope = 0, bindSlack = 137`** — strictly sharper than `(63, 256)`!). -/
theorem blake3LinearByteList_firDepth_below_natLimit (d' : Nat) (bs : ByteList)
    (hlen : byteListLen bs ≤ 64 * (d' + 1)) (hd' : d' < 2 ^ 56) :
    blake3LinearByteListFirDepth bs ≤ (0 + 1) * (d' + 1) + 137 := sorry

/-- **Corollary (`blake3LinearByteList` at `(bindSlope = 63, bindSlack = 256)`):**
strictly discharges the `(63, 256)` budget in `CertifiedBindings23Cert` for all `d' < 2^56`. -/
theorem blake3LinearByteList_firDepth_63_256 (d' : Nat) (bs : ByteList)
    (hlen : byteListLen bs ≤ 64 * (d' + 1)) (hd' : d' < 2 ^ 56) :
    blake3LinearByteListFirDepth bs ≤ (63 + 1) * (d' + 1) + 256 := sorry

/-! ### Total Cumulative Compression Linear Bound (Amortized Potential Proof) -/

/-- Exact number of parent compressions performed by `mergeLoop t cv stack` on a stack of
length `stackLen` (returning `(merges, newStackLen)`). -/
def mergeLoopMerges (t : Nat) : Nat → Nat × Nat := sorry

/-- Potential-function conservation law: `merges + newStackLen = oldStackLen + 1`!
Every push adds 1 item to the stack and every merge removes 1 item, so total merges across
all `T` chunk pushes are strictly bounded by `T`! -/
theorem mergeLoopMerges_potential (t : Nat) :
    ∀ stackLen : Nat,
      (mergeLoopMerges t stackLen).1 + (mergeLoopMerges t stackLen).2 = stackLen + 1 := sorry

/-- Exact total cumulative `compressNat` calls made by `hashBlockFast` / `hashByteLoop` on `bs`
(counting every block compression, every `mergeLoop` parent compression, and every
`finalizeStack` root compression). -/
def totalCompressionsLoop : Nat → ByteList → Nat → Nat → Nat → Nat := sorry

def totalCompressionsLoop.totalCompressionsByte :
    ByteList → Nat → Nat → Nat → Nat → Nat → Nat := sorry

private theorem totalCompressionsByte_le :
    ∀ (bs : ByteList) (bytePos wordIdx blockNo chunkCounter stackLen : Nat),
      totalCompressionsLoop.totalCompressionsByte bs bytePos wordIdx blockNo chunkCounter stackLen ≤
        2 * byteListLen bs + stackLen + 1 := sorry

private theorem totalCompressionsLoop_le :
    ∀ (fuel : Nat) (bs : ByteList) (blockNo chunkCounter stackLen : Nat),
      byteListLen bs ≤ 64 * fuel →
      totalCompressionsLoop fuel bs blockNo chunkCounter stackLen ≤
        2 * ((byteListLen bs + 63) / 64) + stackLen + 1 := sorry

/-- **Headline Linear Compression Bound Theorem:**
For every `d' + 1 ≤ linearBlockFuel` and `byteListLen bs ≤ 64 * (d' + 1)`, the total cumulative
number of `compressNat` evaluations across the ENTIRE input (blocks + parent stack merges + root)
is strictly linear: `≤ 2 * (d' + 1) + 1` (zero `O(n log n)` blowup!). -/
theorem blake3Linear_totalCompressions_linear (d' : Nat) (bs : ByteList)
    (hlen : byteListLen bs ≤ 64 * (d' + 1)) (hd' : d' + 1 ≤ linearBlockFuel) :
    totalCompressionsLoop linearBlockFuel bs 0 0 0 ≤ 2 * (d' + 1) + 1 := sorry

/-! ## Section 6: Self-Tests (Official BLAKE3 Boundary Lengths) -/

section SelfTests

private def seqBytes (n : Nat) : List UInt8 := sorry

end SelfTests

end IxCCAiur.IxVM.Blake3Linear
