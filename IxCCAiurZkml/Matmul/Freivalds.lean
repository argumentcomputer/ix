import IxCCAiurZkml.Common
import IxCCAiurZkml.Float.Fp8Quire
import IxCCAiurZkml.Matmul.Blake2bPacked
import Ix.Crypto.Blake2b512
import Ix.Address.B2M16
import Ix.TensorBlobV1

/-! # Certified $O(n^2)$ Freivalds Matmul & Flat-Loop Fused Baseline (`IxCCAiurZkml.Matmul.Freivalds`)

Flat-loop (zero recursive tree-driver overhead!) Formal Aiur circuits for both checked
`INT8 × INT8 → Int32` (via a 256-row static LUT `int8_to_u8`) and OCP `FP8 E4M3FN` quire
(via a 254-row NaN-rejecting static LUT `fp8_decode`):

1. **`ZkmlLuts` (510 static table rows total):**
   - `int8_to_u8`: 256-row LUT mapping signed Goldilocks `[-128, 127]` to its exact two's-complement
     byte `0..255` (simultaneously enforcing INT8 bounds and producing exact `TensorBlobV1` bytes).
   - `fp8_decode`: 254-row NaN-rejecting LUT (`0x7F`/`0xFF` omitted) mapping finite OCP `FP8 E4M3FN`
     bytes to exact `2^9`-scaled Goldilocks field elements.
2. **`DirectMatmul` (Flat-Loop Fused `DirectMatmulTile16` Baseline, 510 static rows):**
   - Eliminates the 73%-overhead tree wrapper for a clean apples-to-apples $O(n^3)$ baseline
     (`verify_direct_int8`, `verify_direct_fp8`).
3. **`FreivaldsCore` (Hash-Free External-Challenge PCS-Pinned Core, 510 static rows):**
   - **SECURITY NOTICE:** `FreivaldsCore` takes external challenge(s) `alpha` (and `gamma`) and
     REQUIRES an outer PCS commitment of `(A, B, C)` BEFORE challenge sampling (for `0.7` Stage-1 /
     Stage-2 pinning). For standalone soundness today without outer PCS pinning, use
     `FreivaldsCommitted` below.
   - Implements BOTH `k = 5` independent challenges in `Fp` (forward Horner, zero `r` ROM) AND
     `k = 1` challenge in `Fp^5 = Fp[X]/(X^5 - 3)` (`O(N)` precomputed `r_j = α^j`, scalar-times-`Ext5`
     in all $O(n^2)$ passes, `≤ (N-1)/p^5 ≤ 2^{-307}` soundness for `N ≤ 2^{13}`), PLUS batched
     Q/K/V right-Freivalds `X(v_Q + γ v_K + γ^2 v_V) = (Q + γ K + γ^2 V) r` (`3×` fewer `X` checks!).
4. **`FreivaldsCommitted` (100% Standalone Sound TODAY, Zero `crates/aiur` Edits):**
   - Streams each matrix `(B, A, C)` **EXACTLY ONCE** in forward row-major order, simultaneously
     range-checking/LUT-decoding every entry, hashing into domain-separated `Blake2bPacked`
     commitments (including exact multi-chunk `TensorBlobV1` `0xE9 14` `B2M16` weight binding for `B`),
     deriving `k = 5` canonical Goldilocks challenges via `fs_commit_matmul_meta` + `fs_squeeze5_gl`,
     range-checking `C` (`Int32` `< 2^32` biased / `Int64` quire `< 2^63` biased), and verifying
     `A(B r_rev(α_t)) = C r_rev(α_t)` in $O(MK + KN + MN)$ rows.

All circuits use ONLY hint channels already registered natively in `crates/stark-verifier`
(`"stark.io.read1"`, `"stark.io.read8"`, `"u32.bytes"`, `"bytes_le"`, `"ixcc.divmod"`,
`"goldilocks.inverse"`), enabling zero-edit Xeon CPU & Blackwell GPU `Protocol v7`/`v7-zk` proving!

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Matmul.Freivalds

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Ix.Crypto.Blake2b512
open Ix.Address.B2M16
open IxCCAiurZkml
open IxCCAiurZkml.Float.Fp8Quire
open IxCCAiurZkml.Matmul.Blake2bPacked

/-! ## Section 1: Pure Lean Reference, Encoders & Native `stark.io` Hint Dispatcher -/

/-- Canonical Goldilocks `Nat` representative of signed integer `z ∈ [-halfP, halfP]`. -/
def signedToGoldilocksNat (z : Int) : Nat :=
  if z < 0 then modulus - (-z).toNat else z.toNat

/-- Canonical two's-complement byte of signed `INT8` `z ∈ [-128, 127]`. -/
def int8ToByte (z : Int) : UInt8 :=
  if z < 0 then UInt8.ofNat (256 - (-z).toNat) else UInt8.ofNat z.toNat

/-- Encode a row-major `INT8` matrix (`Array Int`, entries in `[-128, 127]`) as raw bytes. -/
def encodeInt8MatrixBytes (xs : Array Int) : ByteArray :=
  ByteArray.mk (xs.map int8ToByte)

/-- Encode a row-major `FP8 E4M3FN` matrix (`Array UInt8`) as raw bytes. -/
def encodeFp8MatrixBytes (xs : Array UInt8) : ByteArray :=
  ByteArray.mk xs

/-- Encode a row-major `Int32` matrix as little-endian biased `u32` (`c + 2^31`) bytes. -/
def encodeInt32BiasedBytes (xs : Array Int) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (xs.size * 4)
  for c in xs do
    let u : Nat := (c + 2147483648).toNat
    out := out.push (UInt8.ofNat (u % 256))
    out := out.push (UInt8.ofNat ((u / 256) % 256))
    out := out.push (UInt8.ofNat ((u / 65536) % 256))
    out := out.push (UInt8.ofNat ((u / 16777216) % 256))
  return out

/-- Encode a row-major `FP8` quire `Int64` matrix (`c ∈ [-2^62, 2^62 - 1]`) as LE biased `u64` (`c + 2^62`). -/
def encodeInt64QuireBiasedBytes (xs : Array Int) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (xs.size * 8)
  for c in xs do
    let u : Nat := (c + 4611686018427387904).toNat
    for sh in [0, 8, 16, 24, 32, 40, 48, 56] do
      out := out.push (UInt8.ofNat ((u / (2 ^ sh)) % 256))
  return out

/-- Exact `TensorBlobV1` (`0xE9 14`, `DType.i8`, `finiteOnly = true`, `maxAbsBits = 128`) for `K × N` `INT8` weights. -/
def tensorBlobV1Int8 (k n : Nat) (bs : Array Int) :
    Except Ix.TensorBlobV1.TensorBlobError (ByteArray × Digest64) := do
  let blob : Ix.TensorBlobV1.TensorBlob := {
    dtype := .i8
    finiteOnly := true
    rank := 2
    dims := #[k.toUInt64, n.toUInt64]
    maxAbsBits := 128
    blockScaleRef := none
    payload := encodeInt8MatrixBytes bs
  }
  let wire ← Ix.TensorBlobV1.encode blob
  let root ← Ix.TensorBlobV1.commitment blob
  pure (wire, root)

/-- Exact `TensorBlobV1` (`0xE9 14`, `DType.fp8E4m3fn`, `finiteOnly = true`, `maxAbsBits = 0x7E`) for `K × N` `FP8` weights. -/
def tensorBlobV1Fp8 (k n : Nat) (bs : Array UInt8) :
    Except Ix.TensorBlobV1.TensorBlobError (ByteArray × Digest64) := do
  let blob : Ix.TensorBlobV1.TensorBlob := {
    dtype := .fp8E4m3fn
    finiteOnly := true
    rank := 2
    dims := #[k.toUInt64, n.toUInt64]
    maxAbsBits := 0x7E
    blockScaleRef := none
    payload := encodeFp8MatrixBytes bs
  }
  let wire ← Ix.TensorBlobV1.encode blob
  let root ← Ix.TensorBlobV1.commitment blob
  pure (wire, root)

/-- Pure Lean reference exact `INT8 × INT8 → Int` matrix multiplication (`M × K` times `K × N`). -/
def matmulInt8 (m k n : Nat) (a b : Array Int) : Array Int := Id.run do
  let mut c := Array.replicate (m * n) (0 : Int)
  for i in [0:m] do
    for j in [0:n] do
      let mut acc : Int := 0
      for r in [0:k] do
        acc := acc + a[i * k + r]! * b[r * n + j]!
      c := c.set! (i * n + j) acc
  return c

/-- Pure Lean reference exact `FP8 E4M3FN` quire matrix multiplication (scaled by `2^18`). -/
def matmulFp8Quire (m k n : Nat) (a b : Array UInt8) : Array Int := Id.run do
  let mut c := Array.replicate (m * n) (0 : Int)
  for i in [0:m] do
    for j in [0:n] do
      let mut acc : Int := 0
      for r in [0:k] do
        acc := acc + decodeE4M3FNScaled a[i * k + r]!.toNat * decodeE4M3FNScaled b[r * n + j]!.toNat
      c := c.set! (i * n + j) acc
  return c

/-- Transpose a `rows × cols` row-major array into `cols × rows` (for `DirectMatmulTile16` channel 1). -/
def transposeArray {α : Type} [Inhabited α] (rows cols : Nat) (xs : Array α) : Array α := Id.run do
  let mut out := Array.replicate (rows * cols) default
  for r in [0:rows] do
    for c in [0:cols] do
      out := out.set! (c * rows + r) xs[r * cols + c]!
  return out

/-- Convert signed integer array to Goldilocks field array. -/
def intsToFields (xs : Array Int) : Array F :=
  xs.map fun z => ((signedToGoldilocksNat z : Nat) : F)

/-- Convert byte array (`Array UInt8`) to Goldilocks field array. -/
def bytesToFields (xs : Array UInt8) : Array F :=
  xs.map fun b => (b.toNat : F)

/-- Modular inverse in Goldilocks `Fp` via Fermat's little theorem (`x^(p-2)`). -/
private def fpPow (base : F) (exp : Nat) : F := Id.run do
  let mut b := base
  let mut e := exp
  let mut acc : F := 1
  while e > 0 do
    if e % 2 == 1 then
      acc := acc * b
    b := b * b
    e := e / 2
  return acc

/-- Honest Lean hint dispatcher mirroring `crates/stark-verifier::prepare` EXACTLY
(`"stark.io.read1"`, `"stark.io.read8"`, `"stark.io.read64"`, `"u32.bytes"`, `"bytes_le"`,
`"ixcc.divmod"`, `"goldilocks.inverse"`). -/
def streamHints (arenas : Array (Array F))
    (fallback : HintDispatcher F := fun _ _ => .error .unavailable) : HintDispatcher F :=
  fun channel key =>
    let readSlice (n : Nat) : Constant F → Except HintError (Constant F)
      | .tuple [.field chF, .field offF] =>
        let ch := chF.val
        let off := offF.val
        match arenas[ch]? with
        | none => .error (.message s!"stark.io.read{n}: invalid channel {ch}")
        | some arr =>
          if off + n ≤ arr.size then
            let slice := (List.range n).map fun i => .field arr[off + i]!
            .ok (.tuple slice)
          else
            .error (.message s!"stark.io.read{n}: OOB ch={ch} off={off} len={arr.size}")
      | _ => .error (.message s!"stark.io.read{n}: expected (channel, offset)")
    match channel, key with
    | "stark.io.read1", k => readSlice 1 k
    | "stark.io.read8", k => readSlice 8 k
    | "stark.io.read64", k => readSlice 64 k
    | "u32.bytes", .field x =>
      let w : Nat := x.val % 4294967296
      .ok (.tuple [
        .field ((w % 256 : Nat) : F),
        .field (((w / 256) % 256 : Nat) : F),
        .field (((w / 65536) % 256 : Nat) : F),
        .field (((w / 16777216) % 256 : Nat) : F)
      ])
    | "bytes_le", .field x =>
      let w : Nat := x.val
      .ok (.tuple ((List.range 8).map fun i => .field (((w / (2 ^ (8 * i))) % 256 : Nat) : F)))
    | "ixcc.divmod", .tuple [.field xF, .field yF] =>
      let x := xF.val
      let y := yF.val
      if y == 0 then .ok (.tuple [.field 0, .field xF])
      else .ok (.tuple [.field ((x / y : Nat) : F), .field ((x % y : Nat) : F)])
    | "goldilocks.inverse", .field x =>
      if x == 0 then .ok (.field 0)
      else .ok (.field (fpPow x (modulus - 2)))
    | _, _ => fallback channel key

/-! ## Section 2: Shared Compact Static LUT Module (`ZkmlLuts` — 510 Rows Total) -/

/-- Signed `INT8` canonical values `-128..127` in canonical two's-complement order (`0..127, -128..-1`). -/
def int8SignedOrder : List Int :=
  (List.range 128).map (fun i => (i : Int)) ++
    (List.range 128).map (fun i => (i : Int) - 128)

def zkmlLutDecls : Modules.Program Nat := aiur_library% ⟦
module ZkmlLuts {
  table int8_inputs: (Field,) {}
  table int8_bytes: Field {}
  map int8_to_u8(x: Field) -> Field = int8_inputs => int8_bytes;

  table fp8_inputs: (Field,) {}
  table fp8_scaled: Field {}
  map fp8_decode(b: Field) -> Field = fp8_inputs => fp8_scaled;
}
⟧

def zkmlLutTables : List (Generic.Table Nat) := [
  ⟨"int8_inputs", .tuple [.field], int8SignedOrder.map fun z => .tuple [.literal (signedToGoldilocksNat z)]⟩,
  ⟨"int8_bytes",  .field,          (List.range 256).map fun u => .literal u⟩,
  ⟨"fp8_inputs",  .tuple [.field], finiteByteCodes.map fun b => .tuple [.literal b]⟩,
  ⟨"fp8_scaled",  .field,          finiteByteCodes.map fun b => .literal (decodeE4M3FNGoldilocksNat b)⟩
]

/-- Populated `ZkmlLuts` `Modules.Program Nat` (510 total static rows, zero `UInt8` 526k tables!). -/
def zkmlLutsNat : Modules.Program Nat :=
  { zkmlLutDecls with modules := zkmlLutDecls.modules.map fun m =>
      { m with body := match m.body with
        | .definitions d => .definitions { d with program.tables := zkmlLutTables }
        | body => body } }

/-! ## Section 3: Circuit #1 — Flat-Loop Fused `DirectMatmulTile16` Baseline -/

def directMatmulDecls : Modules.Program Nat := aiur_library% zkmlLutsNat ⟦
module DirectMatmul {
  -- 16-lane flat tail-recursive INT8 dot product (ch0 = A, ch1 = B^T).
  fn dot16_int8_loop(a_off: Field, b_off: Field, k_rem: Field, acc: Field) -> Field {
    match k_rem {
      0 => acc,
      _ => {
        let a0 = hint::<[Field; 8]>("stark.io.read8", (0, a_off));
        let a1 = hint::<[Field; 8]>("stark.io.read8", (0, a_off + 8));
        let b0 = hint::<[Field; 8]>("stark.io.read8", (1, b_off));
        let b1 = hint::<[Field; 8]>("stark.io.read8", (1, b_off + 8));
        let _ = ZkmlLuts::int8_to_u8(a0[0]); let _ = ZkmlLuts::int8_to_u8(a0[1]);
        let _ = ZkmlLuts::int8_to_u8(a0[2]); let _ = ZkmlLuts::int8_to_u8(a0[3]);
        let _ = ZkmlLuts::int8_to_u8(a0[4]); let _ = ZkmlLuts::int8_to_u8(a0[5]);
        let _ = ZkmlLuts::int8_to_u8(a0[6]); let _ = ZkmlLuts::int8_to_u8(a0[7]);
        let _ = ZkmlLuts::int8_to_u8(a1[0]); let _ = ZkmlLuts::int8_to_u8(a1[1]);
        let _ = ZkmlLuts::int8_to_u8(a1[2]); let _ = ZkmlLuts::int8_to_u8(a1[3]);
        let _ = ZkmlLuts::int8_to_u8(a1[4]); let _ = ZkmlLuts::int8_to_u8(a1[5]);
        let _ = ZkmlLuts::int8_to_u8(a1[6]); let _ = ZkmlLuts::int8_to_u8(a1[7]);
        let _ = ZkmlLuts::int8_to_u8(b0[0]); let _ = ZkmlLuts::int8_to_u8(b0[1]);
        let _ = ZkmlLuts::int8_to_u8(b0[2]); let _ = ZkmlLuts::int8_to_u8(b0[3]);
        let _ = ZkmlLuts::int8_to_u8(b0[4]); let _ = ZkmlLuts::int8_to_u8(b0[5]);
        let _ = ZkmlLuts::int8_to_u8(b0[6]); let _ = ZkmlLuts::int8_to_u8(b0[7]);
        let _ = ZkmlLuts::int8_to_u8(b1[0]); let _ = ZkmlLuts::int8_to_u8(b1[1]);
        let _ = ZkmlLuts::int8_to_u8(b1[2]); let _ = ZkmlLuts::int8_to_u8(b1[3]);
        let _ = ZkmlLuts::int8_to_u8(b1[4]); let _ = ZkmlLuts::int8_to_u8(b1[5]);
        let _ = ZkmlLuts::int8_to_u8(b1[6]); let _ = ZkmlLuts::int8_to_u8(b1[7]);
        let s = acc
          + a0[0] * b0[0] + a0[1] * b0[1] + a0[2] * b0[2] + a0[3] * b0[3]
          + a0[4] * b0[4] + a0[5] * b0[5] + a0[6] * b0[6] + a0[7] * b0[7]
          + a1[0] * b1[0] + a1[1] * b1[1] + a1[2] * b1[2] + a1[3] * b1[3]
          + a1[4] * b1[4] + a1[5] * b1[5] + a1[6] * b1[6] + a1[7] * b1[7];
        dot16_int8_loop(a_off + 16, b_off + 16, k_rem - 1, s)
      },
    }
  }

  fn col_loop_int8(a_row: Field, b_col: Field, c_off: Field, n_rem: Field, k_tiles: Field) -> () {
    match n_rem {
      0 => (),
      _ => {
        let sum = dot16_int8_loop(a_row, b_col, k_tiles, 0);
        let [c_val] = hint::<[Field; 1]>("stark.io.read1", (2, c_off));
        constrain_eq!(sum, c_val, "direct int8 matmul mismatch");
        col_loop_int8(a_row, b_col + 16 * k_tiles, c_off + 1, n_rem - 1, k_tiles)
      },
    }
  }

  fn row_loop_int8(a_row: Field, c_row: Field, m_rem: Field, k_tiles: Field, n: Field) -> () {
    match m_rem {
      0 => (),
      _ => {
        col_loop_int8(a_row, 0, c_row, n, k_tiles);
        row_loop_int8(a_row + 16 * k_tiles, c_row + n, m_rem - 1, k_tiles, n)
      },
    }
  }

  -- Flat-loop fused `DirectMatmulTile16` baseline for checked `INT8 × INT8 → Int32`.
  fn verify_direct_int8(m: Field, k_tiles: Field, n: Field) -> Field {
    row_loop_int8(0, 0, m, k_tiles, n);
    1
  }

  -- 16-lane flat tail-recursive FP8 E4M3FN quire dot product (ch0 = A, ch1 = B^T).
  fn dot16_fp8_loop(a_off: Field, b_off: Field, k_rem: Field, acc: Field) -> Field {
    match k_rem {
      0 => acc,
      _ => {
        let a0 = hint::<[Field; 8]>("stark.io.read8", (0, a_off));
        let a1 = hint::<[Field; 8]>("stark.io.read8", (0, a_off + 8));
        let b0 = hint::<[Field; 8]>("stark.io.read8", (1, b_off));
        let b1 = hint::<[Field; 8]>("stark.io.read8", (1, b_off + 8));
        let s = acc
          + ZkmlLuts::fp8_decode(a0[0]) * ZkmlLuts::fp8_decode(b0[0])
          + ZkmlLuts::fp8_decode(a0[1]) * ZkmlLuts::fp8_decode(b0[1])
          + ZkmlLuts::fp8_decode(a0[2]) * ZkmlLuts::fp8_decode(b0[2])
          + ZkmlLuts::fp8_decode(a0[3]) * ZkmlLuts::fp8_decode(b0[3])
          + ZkmlLuts::fp8_decode(a0[4]) * ZkmlLuts::fp8_decode(b0[4])
          + ZkmlLuts::fp8_decode(a0[5]) * ZkmlLuts::fp8_decode(b0[5])
          + ZkmlLuts::fp8_decode(a0[6]) * ZkmlLuts::fp8_decode(b0[6])
          + ZkmlLuts::fp8_decode(a0[7]) * ZkmlLuts::fp8_decode(b0[7])
          + ZkmlLuts::fp8_decode(a1[0]) * ZkmlLuts::fp8_decode(b1[0])
          + ZkmlLuts::fp8_decode(a1[1]) * ZkmlLuts::fp8_decode(b1[1])
          + ZkmlLuts::fp8_decode(a1[2]) * ZkmlLuts::fp8_decode(b1[2])
          + ZkmlLuts::fp8_decode(a1[3]) * ZkmlLuts::fp8_decode(b1[3])
          + ZkmlLuts::fp8_decode(a1[4]) * ZkmlLuts::fp8_decode(b1[4])
          + ZkmlLuts::fp8_decode(a1[5]) * ZkmlLuts::fp8_decode(b1[5])
          + ZkmlLuts::fp8_decode(a1[6]) * ZkmlLuts::fp8_decode(b1[6])
          + ZkmlLuts::fp8_decode(a1[7]) * ZkmlLuts::fp8_decode(b1[7]);
        dot16_fp8_loop(a_off + 16, b_off + 16, k_rem - 1, s)
      },
    }
  }

  fn col_loop_fp8(a_row: Field, b_col: Field, c_off: Field, n_rem: Field, k_tiles: Field) -> () {
    match n_rem {
      0 => (),
      _ => {
        let sum = dot16_fp8_loop(a_row, b_col, k_tiles, 0);
        let [c_val] = hint::<[Field; 1]>("stark.io.read1", (2, c_off));
        constrain_eq!(sum, c_val, "direct fp8 matmul mismatch");
        col_loop_fp8(a_row, b_col + 16 * k_tiles, c_off + 1, n_rem - 1, k_tiles)
      },
    }
  }

  fn row_loop_fp8(a_row: Field, c_row: Field, m_rem: Field, k_tiles: Field, n: Field) -> () {
    match m_rem {
      0 => (),
      _ => {
        col_loop_fp8(a_row, 0, c_row, n, k_tiles);
        row_loop_fp8(a_row + 16 * k_tiles, c_row + n, m_rem - 1, k_tiles, n)
      },
    }
  }

  -- Flat-loop fused `DirectMatmulTile16` baseline for NaN-rejecting `FP8 E4M3FN` quire.
  fn verify_direct_fp8(m: Field, k_tiles: Field, n: Field) -> Field {
    row_loop_fp8(0, 0, m, k_tiles, n);
    1
  }
}
⟧

def directMatmulProgram : Modules.Program F :=
  (zkmlLutsNat.append directMatmulDecls).toField F

def directMatmulEntries : List String := [
  "DirectMatmul::verify_direct_int8",
  "DirectMatmul::verify_direct_fp8"
]

/-! ## Section 4: Circuit #2 — Hash-Free External-Challenge `FreivaldsCore`
(Covers `k = 5` in `Fp`, `k = 1` in `Fp^5 = Fp[X]/(X^5 - 3)`, and Batched Q/K/V right-Freivalds) -/

def freivaldsCoreDecls : Modules.Program Nat := aiur_library% zkmlLutsNat ⟦
module FreivaldsCore {
  type Vec5 = [Field; 5];
  enum YChunk8 { Nil, Cons([Vec5; 8], &YChunk8) }
  enum ZList   { Nil, Cons(Vec5, &ZList) }

  inline fn vec5_zero() -> Vec5 { [0, 0, 0, 0, 0] }
  inline fn vec5_one_ext5() -> Vec5 { [1, 0, 0, 0, 0] }

  inline fn vec5_add(a: Vec5, b: Vec5) -> Vec5 {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4] + b[4]]
  }

  inline fn vec5_scale(s: Field, v: Vec5) -> Vec5 {
    [s * v[0], s * v[1], s * v[2], s * v[3], s * v[4]]
  }

  inline fn vec5_constrain_eq(a: Vec5, b: Vec5) -> () {
    constrain_eq!(a[0], b[0], "freivalds vec5[0] mismatch");
    constrain_eq!(a[1], b[1], "freivalds vec5[1] mismatch");
    constrain_eq!(a[2], b[2], "freivalds vec5[2] mismatch");
    constrain_eq!(a[3], b[3], "freivalds vec5[3] mismatch");
    constrain_eq!(a[4], b[4], "freivalds vec5[4] mismatch");
  }

  -- Forward Horner update of 5 independent Goldilocks challenges by 8 elements `v[0..7]`.
  inline fn horner8_k5(acc: Vec5, alpha: Vec5, v: [Field; 8]) -> Vec5 {
    let a0 = alpha[0]; let a1 = alpha[1]; let a2 = alpha[2]; let a3 = alpha[3]; let a4 = alpha[4];
    let s0 = (((((((acc[0] * a0 + v[0]) * a0 + v[1]) * a0 + v[2]) * a0 + v[3]) * a0 + v[4]) * a0 + v[5]) * a0 + v[6]) * a0 + v[7];
    let s1 = (((((((acc[1] * a1 + v[0]) * a1 + v[1]) * a1 + v[2]) * a1 + v[3]) * a1 + v[4]) * a1 + v[5]) * a1 + v[6]) * a1 + v[7];
    let s2 = (((((((acc[2] * a2 + v[0]) * a2 + v[1]) * a2 + v[2]) * a2 + v[3]) * a2 + v[4]) * a2 + v[5]) * a2 + v[6]) * a2 + v[7];
    let s3 = (((((((acc[3] * a3 + v[0]) * a3 + v[1]) * a3 + v[2]) * a3 + v[3]) * a3 + v[4]) * a3 + v[5]) * a3 + v[6]) * a3 + v[7];
    let s4 = (((((((acc[4] * a4 + v[0]) * a4 + v[1]) * a4 + v[2]) * a4 + v[3]) * a4 + v[4]) * a4 + v[5]) * a4 + v[6]) * a4 + v[7];
    [s0, s1, s2, s3, s4]
  }

  -- Exact `Fp^5 = Fp[X] / (X^5 - 3)` multiplication (irreducible over Goldilocks `p = 2^64 - 2^32 + 1`).
  inline fn ext5_mul(a: Vec5, b: Vec5) -> Vec5 {
    let c0 = a[0] * b[0] + 3 * (a[1] * b[4] + a[2] * b[3] + a[3] * b[2] + a[4] * b[1]);
    let c1 = a[0] * b[1] + a[1] * b[0] + 3 * (a[2] * b[4] + a[3] * b[3] + a[4] * b[2]);
    let c2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0] + 3 * (a[3] * b[4] + a[4] * b[3]);
    let c3 = a[0] * b[3] + a[1] * b[2] + a[2] * b[1] + a[3] * b[0] + 3 * (a[4] * b[4]);
    let c4 = a[0] * b[4] + a[1] * b[3] + a[2] * b[2] + a[3] * b[1] + a[4] * b[0];
    [c0, c1, c2, c3, c4]
  }

  -- Scalar-times-`Vec5` 8-lane dot product `acc + ∑_{j=0}^7 v[j] * r[j]` (5 base muls/elem!).
  inline fn dot8_vec5(acc: Vec5, v: [Field; 8], r: [Vec5; 8]) -> Vec5 {
    let s0 = acc[0] + v[0]*r[0][0] + v[1]*r[1][0] + v[2]*r[2][0] + v[3]*r[3][0]
                    + v[4]*r[4][0] + v[5]*r[5][0] + v[6]*r[6][0] + v[7]*r[7][0];
    let s1 = acc[1] + v[0]*r[0][1] + v[1]*r[1][1] + v[2]*r[2][1] + v[3]*r[3][1]
                    + v[4]*r[4][1] + v[5]*r[5][1] + v[6]*r[6][1] + v[7]*r[7][1];
    let s2 = acc[2] + v[0]*r[0][2] + v[1]*r[1][2] + v[2]*r[2][2] + v[3]*r[3][2]
                    + v[4]*r[4][2] + v[5]*r[5][2] + v[6]*r[6][2] + v[7]*r[7][2];
    let s3 = acc[3] + v[0]*r[0][3] + v[1]*r[1][3] + v[2]*r[2][3] + v[3]*r[3][3]
                    + v[4]*r[4][3] + v[5]*r[5][3] + v[6]*r[6][3] + v[7]*r[7][3];
    let s4 = acc[4] + v[0]*r[0][4] + v[1]*r[1][4] + v[2]*r[2][4] + v[3]*r[3][4]
                    + v[4]*r[4][4] + v[5]*r[5][4] + v[6]*r[6][4] + v[7]*r[7][4];
    [s0, s1, s2, s3, s4]
  }

  fn rev_ychunk8(xs: &YChunk8, acc: &YChunk8) -> &YChunk8 {
    match *xs {
      YChunk8::Nil => acc,
      YChunk8::Cons(chunk, rest) => rev_ychunk8(rest, &YChunk8::Cons(chunk, acc)),
    }
  }

  fn rev_zlist(xs: &ZList, acc: &ZList) -> &ZList {
    match *xs {
      ZList::Nil => acc,
      ZList::Cons(v, rest) => rev_zlist(rest, &ZList::Cons(v, acc)),
    }
  }

  inline fn check8_int8(x: [Field; 8]) -> () {
    let _ = ZkmlLuts::int8_to_u8(x[0]); let _ = ZkmlLuts::int8_to_u8(x[1]);
    let _ = ZkmlLuts::int8_to_u8(x[2]); let _ = ZkmlLuts::int8_to_u8(x[3]);
    let _ = ZkmlLuts::int8_to_u8(x[4]); let _ = ZkmlLuts::int8_to_u8(x[5]);
    let _ = ZkmlLuts::int8_to_u8(x[6]); let _ = ZkmlLuts::int8_to_u8(x[7]);
  }

  inline fn decode8_fp8(x: [Field; 8]) -> [Field; 8] {
    [ZkmlLuts::fp8_decode(x[0]), ZkmlLuts::fp8_decode(x[1]),
     ZkmlLuts::fp8_decode(x[2]), ZkmlLuts::fp8_decode(x[3]),
     ZkmlLuts::fp8_decode(x[4]), ZkmlLuts::fp8_decode(x[5]),
     ZkmlLuts::fp8_decode(x[6]), ZkmlLuts::fp8_decode(x[7])]
  }

  -- Shared `z = A * y` row dot product over forward `YChunk8` (INT8 checked).
  fn row_ay_int8(a_off: Field, y_ptr: &YChunk8, acc: Vec5) -> (Field, Vec5) {
    match *y_ptr {
      YChunk8::Nil => (a_off, acc),
      YChunk8::Cons(yc, rest) => {
        let x = hint::<[Field; 8]>("stark.io.read8", (0, a_off));
        check8_int8(x);
        row_ay_int8(a_off + 8, rest, dot8_vec5(acc, x, yc))
      },
    }
  }

  -- Shared `z = A * y` row dot product over forward `YChunk8` (FP8 decoded).
  fn row_ay_fp8(a_off: Field, y_ptr: &YChunk8, acc: Vec5) -> (Field, Vec5) {
    match *y_ptr {
      YChunk8::Nil => (a_off, acc),
      YChunk8::Cons(yc, rest) => {
        let raw = hint::<[Field; 8]>("stark.io.read8", (0, a_off));
        let x = decode8_fp8(raw);
        row_ay_fp8(a_off + 8, rest, dot8_vec5(acc, x, yc))
      },
    }
  }

  -- ── Variant A: `k = 5` in `Fp` (forward Horner, zero `r` ROM) ──

  fn row_horner_int8(ch: Field, off: Field, n8_rem: Field, alpha: Vec5, acc: Vec5) -> (Field, Vec5) {
    match n8_rem {
      0 => (off, acc),
      _ => {
        let x = hint::<[Field; 8]>("stark.io.read8", (ch, off));
        check8_int8(x);
        row_horner_int8(ch, off + 8, n8_rem - 1, alpha, horner8_k5(acc, alpha, x))
      },
    }
  }

  fn row_horner_fp8(ch: Field, off: Field, n8_rem: Field, alpha: Vec5, acc: Vec5) -> (Field, Vec5) {
    match n8_rem {
      0 => (off, acc),
      _ => {
        let raw = hint::<[Field; 8]>("stark.io.read8", (ch, off));
        let x = decode8_fp8(raw);
        row_horner_fp8(ch, off + 8, n8_rem - 1, alpha, horner8_k5(acc, alpha, x))
      },
    }
  }

  fn row_horner_raw(ch: Field, off: Field, n8_rem: Field, alpha: Vec5, acc: Vec5) -> (Field, Vec5) {
    match n8_rem {
      0 => (off, acc),
      _ => {
        let x = hint::<[Field; 8]>("stark.io.read8", (ch, off));
        row_horner_raw(ch, off + 8, n8_rem - 1, alpha, horner8_k5(acc, alpha, x))
      },
    }
  }

  fn pass_b_k5_int8(b_off: Field, k8_rem: Field, n8: Field, alpha: Vec5, y_rev: &YChunk8) -> &YChunk8 {
    match k8_rem {
      0 => rev_ychunk8(y_rev, &YChunk8::Nil),
      _ => {
        let (o1, y0) = row_horner_int8(1, b_off, n8, alpha, vec5_zero());
        let (o2, y1) = row_horner_int8(1, o1,    n8, alpha, vec5_zero());
        let (o3, y2) = row_horner_int8(1, o2,    n8, alpha, vec5_zero());
        let (o4, y3) = row_horner_int8(1, o3,    n8, alpha, vec5_zero());
        let (o5, y4) = row_horner_int8(1, o4,    n8, alpha, vec5_zero());
        let (o6, y5) = row_horner_int8(1, o5,    n8, alpha, vec5_zero());
        let (o7, y6) = row_horner_int8(1, o6,    n8, alpha, vec5_zero());
        let (o8, y7) = row_horner_int8(1, o7,    n8, alpha, vec5_zero());
        pass_b_k5_int8(o8, k8_rem - 1, n8, alpha,
          &YChunk8::Cons([y0, y1, y2, y3, y4, y5, y6, y7], y_rev))
      },
    }
  }

  fn pass_b_k5_fp8(b_off: Field, k8_rem: Field, n8: Field, alpha: Vec5, y_rev: &YChunk8) -> &YChunk8 {
    match k8_rem {
      0 => rev_ychunk8(y_rev, &YChunk8::Nil),
      _ => {
        let (o1, y0) = row_horner_fp8(1, b_off, n8, alpha, vec5_zero());
        let (o2, y1) = row_horner_fp8(1, o1,    n8, alpha, vec5_zero());
        let (o3, y2) = row_horner_fp8(1, o2,    n8, alpha, vec5_zero());
        let (o4, y3) = row_horner_fp8(1, o3,    n8, alpha, vec5_zero());
        let (o5, y4) = row_horner_fp8(1, o4,    n8, alpha, vec5_zero());
        let (o6, y5) = row_horner_fp8(1, o5,    n8, alpha, vec5_zero());
        let (o7, y6) = row_horner_fp8(1, o6,    n8, alpha, vec5_zero());
        let (o8, y7) = row_horner_fp8(1, o7,    n8, alpha, vec5_zero());
        pass_b_k5_fp8(o8, k8_rem - 1, n8, alpha,
          &YChunk8::Cons([y0, y1, y2, y3, y4, y5, y6, y7], y_rev))
      },
    }
  }

  fn pass_ac_k5_int8(a_off: Field, c_off: Field, m_rem: Field, n8: Field,
                     alpha: Vec5, y_fwd: &YChunk8) -> () {
    match m_rem {
      0 => (),
      _ => {
        let (a_next, z) = row_ay_int8(a_off, y_fwd, vec5_zero());
        let (c_next, w) = row_horner_raw(2, c_off, n8, alpha, vec5_zero());
        vec5_constrain_eq(z, w);
        pass_ac_k5_int8(a_next, c_next, m_rem - 1, n8, alpha, y_fwd)
      },
    }
  }

  fn pass_ac_k5_fp8(a_off: Field, c_off: Field, m_rem: Field, n8: Field,
                    alpha: Vec5, y_fwd: &YChunk8) -> () {
    match m_rem {
      0 => (),
      _ => {
        let (a_next, z) = row_ay_fp8(a_off, y_fwd, vec5_zero());
        let (c_next, w) = row_horner_raw(2, c_off, n8, alpha, vec5_zero());
        vec5_constrain_eq(z, w);
        pass_ac_k5_fp8(a_next, c_next, m_rem - 1, n8, alpha, y_fwd)
      },
    }
  }

  fn verify_core_int8_k5(m: Field, k_tiles: Field, n_tiles: Field, alpha: Vec5) -> Field {
    let k8 = 2 * k_tiles;
    let n8 = 2 * n_tiles;
    let y_fwd = pass_b_k5_int8(0, k8, n8, alpha, &YChunk8::Nil);
    pass_ac_k5_int8(0, 0, m, n8, alpha, y_fwd);
    1
  }

  fn verify_core_fp8_k5(m: Field, k_tiles: Field, n_tiles: Field, alpha: Vec5) -> Field {
    let k8 = 2 * k_tiles;
    let n8 = 2 * n_tiles;
    let y_fwd = pass_b_k5_fp8(0, k8, n8, alpha, &YChunk8::Nil);
    pass_ac_k5_fp8(0, 0, m, n8, alpha, y_fwd);
    1
  }

  -- ── Variant B: `k = 1` in `Fp^5 = Fp[X] / (X^5 - 3)` (`O(N)` Vandermonde precompute, `≤ 2^{-307}`) ──

  fn build_r_ext5(n8_rem: Field, alpha: Vec5, cur: Vec5, acc: &YChunk8) -> &YChunk8 {
    match n8_rem {
      0 => rev_ychunk8(acc, &YChunk8::Nil),
      _ => {
        let r0 = cur;
        let r1 = ext5_mul(r0, alpha);
        let r2 = ext5_mul(r1, alpha);
        let r3 = ext5_mul(r2, alpha);
        let r4 = ext5_mul(r3, alpha);
        let r5 = ext5_mul(r4, alpha);
        let r6 = ext5_mul(r5, alpha);
        let r7 = ext5_mul(r6, alpha);
        let next = ext5_mul(r7, alpha);
        build_r_ext5(n8_rem - 1, alpha, next,
          &YChunk8::Cons([r0, r1, r2, r3, r4, r5, r6, r7], acc))
      },
    }
  }

  fn row_ext5_int8(ch: Field, off: Field, r_ptr: &YChunk8, acc: Vec5) -> (Field, Vec5) {
    match *r_ptr {
      YChunk8::Nil => (off, acc),
      YChunk8::Cons(rc, rest) => {
        let x = hint::<[Field; 8]>("stark.io.read8", (ch, off));
        check8_int8(x);
        row_ext5_int8(ch, off + 8, rest, dot8_vec5(acc, x, rc))
      },
    }
  }

  fn row_ext5_fp8(ch: Field, off: Field, r_ptr: &YChunk8, acc: Vec5) -> (Field, Vec5) {
    match *r_ptr {
      YChunk8::Nil => (off, acc),
      YChunk8::Cons(rc, rest) => {
        let raw = hint::<[Field; 8]>("stark.io.read8", (ch, off));
        let x = decode8_fp8(raw);
        row_ext5_fp8(ch, off + 8, rest, dot8_vec5(acc, x, rc))
      },
    }
  }

  fn row_ext5_raw(ch: Field, off: Field, r_ptr: &YChunk8, acc: Vec5) -> (Field, Vec5) {
    match *r_ptr {
      YChunk8::Nil => (off, acc),
      YChunk8::Cons(rc, rest) => {
        let x = hint::<[Field; 8]>("stark.io.read8", (ch, off));
        row_ext5_raw(ch, off + 8, rest, dot8_vec5(acc, x, rc))
      },
    }
  }

  fn pass_b_ext5_int8(b_off: Field, k8_rem: Field, r_fwd: &YChunk8, y_rev: &YChunk8) -> &YChunk8 {
    match k8_rem {
      0 => rev_ychunk8(y_rev, &YChunk8::Nil),
      _ => {
        let (o1, y0) = row_ext5_int8(1, b_off, r_fwd, vec5_zero());
        let (o2, y1) = row_ext5_int8(1, o1,    r_fwd, vec5_zero());
        let (o3, y2) = row_ext5_int8(1, o2,    r_fwd, vec5_zero());
        let (o4, y3) = row_ext5_int8(1, o3,    r_fwd, vec5_zero());
        let (o5, y4) = row_ext5_int8(1, o4,    r_fwd, vec5_zero());
        let (o6, y5) = row_ext5_int8(1, o5,    r_fwd, vec5_zero());
        let (o7, y6) = row_ext5_int8(1, o6,    r_fwd, vec5_zero());
        let (o8, y7) = row_ext5_int8(1, o7,    r_fwd, vec5_zero());
        pass_b_ext5_int8(o8, k8_rem - 1, r_fwd,
          &YChunk8::Cons([y0, y1, y2, y3, y4, y5, y6, y7], y_rev))
      },
    }
  }

  fn pass_b_ext5_fp8(b_off: Field, k8_rem: Field, r_fwd: &YChunk8, y_rev: &YChunk8) -> &YChunk8 {
    match k8_rem {
      0 => rev_ychunk8(y_rev, &YChunk8::Nil),
      _ => {
        let (o1, y0) = row_ext5_fp8(1, b_off, r_fwd, vec5_zero());
        let (o2, y1) = row_ext5_fp8(1, o1,    r_fwd, vec5_zero());
        let (o3, y2) = row_ext5_fp8(1, o2,    r_fwd, vec5_zero());
        let (o4, y3) = row_ext5_fp8(1, o3,    r_fwd, vec5_zero());
        let (o5, y4) = row_ext5_fp8(1, o4,    r_fwd, vec5_zero());
        let (o6, y5) = row_ext5_fp8(1, o5,    r_fwd, vec5_zero());
        let (o7, y6) = row_ext5_fp8(1, o6,    r_fwd, vec5_zero());
        let (o8, y7) = row_ext5_fp8(1, o7,    r_fwd, vec5_zero());
        pass_b_ext5_fp8(o8, k8_rem - 1, r_fwd,
          &YChunk8::Cons([y0, y1, y2, y3, y4, y5, y6, y7], y_rev))
      },
    }
  }

  fn pass_ac_ext5_int8(a_off: Field, c_off: Field, m_rem: Field,
                       r_fwd: &YChunk8, y_fwd: &YChunk8) -> () {
    match m_rem {
      0 => (),
      _ => {
        let (a_next, z) = row_ay_int8(a_off, y_fwd, vec5_zero());
        let (c_next, w) = row_ext5_raw(2, c_off, r_fwd, vec5_zero());
        vec5_constrain_eq(z, w);
        pass_ac_ext5_int8(a_next, c_next, m_rem - 1, r_fwd, y_fwd)
      },
    }
  }

  fn pass_ac_ext5_fp8(a_off: Field, c_off: Field, m_rem: Field,
                      r_fwd: &YChunk8, y_fwd: &YChunk8) -> () {
    match m_rem {
      0 => (),
      _ => {
        let (a_next, z) = row_ay_fp8(a_off, y_fwd, vec5_zero());
        let (c_next, w) = row_ext5_raw(2, c_off, r_fwd, vec5_zero());
        vec5_constrain_eq(z, w);
        pass_ac_ext5_fp8(a_next, c_next, m_rem - 1, r_fwd, y_fwd)
      },
    }
  }

  fn verify_core_int8_ext5(m: Field, k_tiles: Field, n_tiles: Field, alpha: Vec5) -> Field {
    let k8 = 2 * k_tiles;
    let n8 = 2 * n_tiles;
    let r_fwd = build_r_ext5(n8, alpha, vec5_one_ext5(), &YChunk8::Nil);
    let y_fwd = pass_b_ext5_int8(0, k8, r_fwd, &YChunk8::Nil);
    pass_ac_ext5_int8(0, 0, m, r_fwd, y_fwd);
    1
  }

  fn verify_core_fp8_ext5(m: Field, k_tiles: Field, n_tiles: Field, alpha: Vec5) -> Field {
    let k8 = 2 * k_tiles;
    let n8 = 2 * n_tiles;
    let r_fwd = build_r_ext5(n8, alpha, vec5_one_ext5(), &YChunk8::Nil);
    let y_fwd = pass_b_ext5_fp8(0, k8, r_fwd, &YChunk8::Nil);
    pass_ac_ext5_fp8(0, 0, m, r_fwd, y_fwd);
    1
  }

  -- ── Variant C: Batched Q/K/V Right-Freivalds (`X(v_Q + γ v_K + γ^2 v_V) = (Q + γ K + γ^2 V) r`) ──
  -- Streams & LUT-checks shared activation matrix `X` (`T × D`) ONLY ONCE (`3×` cheaper on `X`!).

  fn combine_qkv_y(vq: &YChunk8, vk: &YChunk8, vv: &YChunk8, g: Field, g2: Field,
                   acc: &YChunk8) -> &YChunk8 {
    match *vq {
      YChunk8::Nil => rev_ychunk8(acc, &YChunk8::Nil),
      YChunk8::Cons(cq, rq) => match *vk {
        YChunk8::Nil => rev_ychunk8(acc, &YChunk8::Nil),
        YChunk8::Cons(ck, rk) => match *vv {
          YChunk8::Nil => rev_ychunk8(acc, &YChunk8::Nil),
          YChunk8::Cons(cv, rv) => {
            let comb = [
              vec5_add(cq[0], vec5_add(vec5_scale(g, ck[0]), vec5_scale(g2, cv[0]))),
              vec5_add(cq[1], vec5_add(vec5_scale(g, ck[1]), vec5_scale(g2, cv[1]))),
              vec5_add(cq[2], vec5_add(vec5_scale(g, ck[2]), vec5_scale(g2, cv[2]))),
              vec5_add(cq[3], vec5_add(vec5_scale(g, ck[3]), vec5_scale(g2, cv[3]))),
              vec5_add(cq[4], vec5_add(vec5_scale(g, ck[4]), vec5_scale(g2, cv[4]))),
              vec5_add(cq[5], vec5_add(vec5_scale(g, ck[5]), vec5_scale(g2, cv[5]))),
              vec5_add(cq[6], vec5_add(vec5_scale(g, ck[6]), vec5_scale(g2, cv[6]))),
              vec5_add(cq[7], vec5_add(vec5_scale(g, ck[7]), vec5_scale(g2, cv[7])))
            ];
            combine_qkv_y(rq, rk, rv, g, g2, &YChunk8::Cons(comb, acc))
          },
        },
      },
    }
  }

  fn pass_qkv_xc_int8(x_off: Field, q_off: Field, k_off: Field, v_off: Field,
                      t_rem: Field, n8: Field, alpha: Vec5, g: Field, g2: Field,
                      v_comb: &YChunk8) -> () {
    match t_rem {
      0 => (),
      _ => {
        let (x_next, z) = row_ay_int8(x_off, v_comb, vec5_zero());
        let (q_next, wq) = row_horner_raw(2, q_off, n8, alpha, vec5_zero());
        let (k_next, wk) = row_horner_raw(2, k_off, n8, alpha, vec5_zero());
        let (v_next, wv) = row_horner_raw(2, v_off, n8, alpha, vec5_zero());
        let w = vec5_add(wq, vec5_add(vec5_scale(g, wk), vec5_scale(g2, wv)));
        vec5_constrain_eq(z, w);
        pass_qkv_xc_int8(x_next, q_next, k_next, v_next, t_rem - 1, n8, alpha, g, g2, v_comb)
      },
    }
  }

  fn pass_qkv_xc_fp8(x_off: Field, q_off: Field, k_off: Field, v_off: Field,
                     t_rem: Field, n8: Field, alpha: Vec5, g: Field, g2: Field,
                     v_comb: &YChunk8) -> () {
    match t_rem {
      0 => (),
      _ => {
        let (x_next, z) = row_ay_fp8(x_off, v_comb, vec5_zero());
        let (q_next, wq) = row_horner_raw(2, q_off, n8, alpha, vec5_zero());
        let (k_next, wk) = row_horner_raw(2, k_off, n8, alpha, vec5_zero());
        let (v_next, wv) = row_horner_raw(2, v_off, n8, alpha, vec5_zero());
        let w = vec5_add(wq, vec5_add(vec5_scale(g, wk), vec5_scale(g2, wv)));
        vec5_constrain_eq(z, w);
        pass_qkv_xc_fp8(x_next, q_next, k_next, v_next, t_rem - 1, n8, alpha, g, g2, v_comb)
      },
    }
  }

  fn verify_core_qkv_int8(t: Field, d_tiles: Field, n_tiles: Field, alpha: Vec5, gamma: Field) -> Field {
    let d8 = 2 * d_tiles;
    let n8 = 2 * n_tiles;
    let w_sz = 16 * d_tiles * 16 * n_tiles;
    let o_sz = t * 16 * n_tiles;
    let vq = pass_b_k5_int8(0,        d8, n8, alpha, &YChunk8::Nil);
    let vk = pass_b_k5_int8(w_sz,     d8, n8, alpha, &YChunk8::Nil);
    let vv = pass_b_k5_int8(2 * w_sz, d8, n8, alpha, &YChunk8::Nil);
    let g2 = gamma * gamma;
    let v_comb = combine_qkv_y(vq, vk, vv, gamma, g2, &YChunk8::Nil);
    pass_qkv_xc_int8(0, 0, o_sz, 2 * o_sz, t, n8, alpha, gamma, g2, v_comb);
    1
  }

  fn verify_core_qkv_fp8(t: Field, d_tiles: Field, n_tiles: Field, alpha: Vec5, gamma: Field) -> Field {
    let d8 = 2 * d_tiles;
    let n8 = 2 * n_tiles;
    let w_sz = 16 * d_tiles * 16 * n_tiles;
    let o_sz = t * 16 * n_tiles;
    let vq = pass_b_k5_fp8(0,        d8, n8, alpha, &YChunk8::Nil);
    let vk = pass_b_k5_fp8(w_sz,     d8, n8, alpha, &YChunk8::Nil);
    let vv = pass_b_k5_fp8(2 * w_sz, d8, n8, alpha, &YChunk8::Nil);
    let g2 = gamma * gamma;
    let v_comb = combine_qkv_y(vq, vk, vv, gamma, g2, &YChunk8::Nil);
    pass_qkv_xc_fp8(0, 0, o_sz, 2 * o_sz, t, n8, alpha, gamma, g2, v_comb);
    1
  }
}
⟧

def freivaldsCoreProgram : Modules.Program F :=
  (zkmlLutsNat.append freivaldsCoreDecls).toField F

def freivaldsCoreEntries : List String := [
  "FreivaldsCore::verify_core_int8_k5",
  "FreivaldsCore::verify_core_fp8_k5",
  "FreivaldsCore::verify_core_int8_ext5",
  "FreivaldsCore::verify_core_fp8_ext5",
  "FreivaldsCore::verify_core_qkv_int8",
  "FreivaldsCore::verify_core_qkv_fp8"
]

/-! ## Section 5: Circuit #3 — Standalone Sound `FreivaldsCommitted`
(Single-Pass Packed `BLAKE2b-512` Fiat-Shamir + Multi-Chunk `TensorBlobV1` `B2M16` Weight Binding) -/

def committedDeps : Modules.Program Nat :=
  Aiur.Library.U8.templates.append Aiur.Library.U64.declarations
    |>.append Aiur.Library.Field.declarations
    |>.append Blake2bPacked.declarations
    |>.append zkmlLutsNat

def freivaldsCommittedDecls : Modules.Program Nat := aiur_library% committedDeps ⟦
module FreivaldsCommitted {
  type U8      = UInt8::U8;
  type WordP   = [Field; 2];
  type DigestP = [WordP; 8];
  type Block128P = [WordP; 16];
  type Vec5    = [Field; 5];
  -- Streaming 128-byte block buffer holding up to 14 `WordP`s (28 fields) between compressions.
  type Buf14   = [WordP; 14];

  enum YChunk8    { Nil, Cons([Vec5; 8], &YChunk8) }
  enum ZList      { Nil, Cons(Vec5, &ZList) }
  enum DigestList { Nil, Cons(DigestP, &DigestList) }

  inline fn vec5_zero() -> Vec5 { [0, 0, 0, 0, 0] }
  inline fn wp0() -> WordP { [0, 0] }
  inline fn buf14_zero() -> Buf14 {
    [wp0(), wp0(), wp0(), wp0(), wp0(), wp0(), wp0(),
     wp0(), wp0(), wp0(), wp0(), wp0(), wp0(), wp0()]
  }
  inline fn digest_zero() -> DigestP {
    [wp0(), wp0(), wp0(), wp0(), wp0(), wp0(), wp0(), wp0()]
  }

  inline fn vec5_constrain_eq(a: Vec5, b: Vec5) -> () {
    constrain_eq!(a[0], b[0], "frv committed z!=w [0]");
    constrain_eq!(a[1], b[1], "frv committed z!=w [1]");
    constrain_eq!(a[2], b[2], "frv committed z!=w [2]");
    constrain_eq!(a[3], b[3], "frv committed z!=w [3]");
    constrain_eq!(a[4], b[4], "frv committed z!=w [4]");
  }

  inline fn pack4f(b0: Field, b1: Field, b2: Field, b3: Field) -> Field {
    b0 + 256 * b1 + 65536 * b2 + 16777216 * b3
  }

  inline fn pack8_wordp(b: [Field; 8]) -> WordP {
    [pack4f(b[0], b[1], b[2], b[3]), pack4f(b[4], b[5], b[6], b[7])]
  }

  inline fn check_u32(x: Field) -> () {
    let _ = Blake2bPacked::u32_to_bytes(x);
  }

  -- Checked `min(16384, rem)` for multi-chunk `B2M16` leaf sizing (via `"ixcc.divmod"`).
  -- Returns `(chunk_len, is_single_remaining)` where `is_single_remaining = 1` iff `rem <= 16384`.
  fn b2m_chunk_len(rem: Field) -> (Field, Field) {
    let (q, r) = hint::<(Field, Field)>("ixcc.divmod", (rem - 1, 16384));
    check_u32(q);
    check_u32(r);
    check_u32(16383 - r);
    constrain_eq!(q * 16384 + r, rem - 1, "b2m chunk_len divmod");
    match q {
      0 => (rem, 1),
      _ => (16384, 0),
    }
  }

  -- Checked `leftSplit(n)` = largest power of 2 strictly less than `n` (`n >= 2`).
  fn left_split_aux(n: Field, p: Field) -> Field {
    let p2 = 2 * p;
    let (q, r) = hint::<(Field, Field)>("ixcc.divmod", (n - 1, p2));
    check_u32(q);
    check_u32(r);
    check_u32(p2 - 1 - r);
    constrain_eq!(q * p2 + r, n - 1, "b2m left_split divmod");
    match q {
      0 => p,
      _ => left_split_aux(n, p2),
    }
  }

  fn rev_ychunk8(xs: &YChunk8, acc: &YChunk8) -> &YChunk8 {
    match *xs {
      YChunk8::Nil => acc,
      YChunk8::Cons(c, rest) => rev_ychunk8(rest, &YChunk8::Cons(c, acc)),
    }
  }

  fn rev_zlist(xs: &ZList, acc: &ZList) -> &ZList {
    match *xs {
      ZList::Nil => acc,
      ZList::Cons(v, rest) => rev_zlist(rest, &ZList::Cons(v, acc)),
    }
  }

  fn rev_digests(xs: &DigestList, acc: &DigestList) -> &DigestList {
    match *xs {
      DigestList::Nil => acc,
      DigestList::Cons(d, rest) => rev_digests(rest, &DigestList::Cons(d, acc)),
    }
  }

  fn split_digests(xs: &DigestList, n: Field) -> (&DigestList, &DigestList) {
    match n {
      0 => (&DigestList::Nil, xs),
      _ => match *xs {
        DigestList::Nil => {
          constrain_eq!(0, 1, "b2m split underflow");
          (&DigestList::Nil, &DigestList::Nil)
        },
        DigestList::Cons(d, rest) => {
          let (l, r) = split_digests(rest, n - 1);
          (&DigestList::Cons(d, l), r)
        },
      },
    }
  }

  fn b2m_reduce(xs: &DigestList, count: Field, is_root: Field) -> DigestP {
    match count {
      1 => match *xs {
        DigestList::Cons(d, _) => d,
        DigestList::Nil => {
          constrain_eq!(0, 1, "b2m reduce empty");
          digest_zero()
        },
      },
      _ => {
        let left_n = left_split_aux(count, 1);
        let (ls, rs) = split_digests(xs, left_n);
        let l_dig = b2m_reduce(ls, left_n, 0);
        let r_dig = b2m_reduce(rs, count - left_n, 0);
        Blake2bPacked::b2m_node_compress_packed(l_dig, r_dig, is_root)
      },
    }
  }

  -- Exact 64-byte rank-2 `TensorBlobV1` (`0xE9 14`, `0x00 0x06`, `finiteOnly=1`, `canonicalQNaNOnly=1`,
  -- `rank=2`, `dims=[K, N]`, `maxAbsBits`, `payloadLen=K*N`, 25 zero pad bytes) header in `[WordP; 8]`.
  fn tensor_blob_v1_header(dtype_code: Field, max_abs: Field, k: Field, n: Field) -> [WordP; 8] {
    let kb = Blake2bPacked::u32_to_bytes(k);
    let nb = Blake2bPacked::u32_to_bytes(n);
    let pb = Blake2bPacked::u32_to_bytes(k * n);
    let k0 = UInt8::to_field(kb[0]); let k1 = UInt8::to_field(kb[1]);
    let k2 = UInt8::to_field(kb[2]); let k3 = UInt8::to_field(kb[3]);
    let n0 = UInt8::to_field(nb[0]); let n1 = UInt8::to_field(nb[1]);
    let n2 = UInt8::to_field(nb[2]); let n3 = UInt8::to_field(nb[3]);
    let p0 = UInt8::to_field(pb[0]); let p1 = UInt8::to_field(pb[1]);
    let p2 = UInt8::to_field(pb[2]); let p3 = UInt8::to_field(pb[3]);
    let w0: WordP = [100668649, dtype_code + 256 * 3 + 65536 * 2 + 16777216 * k0];
    let w1: WordP = [k1 + 256 * k2 + 65536 * k3, 16777216 * n0];
    let w2: WordP = [n1 + 256 * n2 + 65536 * n3, 16777216 * max_abs];
    let w3: WordP = [0, 16777216 * p0];
    let w4: WordP = [p1 + 256 * p2 + 65536 * p3, 0];
    [w0, w1, w2, w3, w4, [0, 0], [0, 0], [0, 0]]
  }

  -- ── Streaming `matInitDigest` Pusher (2 words / 8 words per call) ──

  -- Push 2 `WordP`s (16 bytes = one 16-element INT8/FP8 tile) into raw `matInitDigest` stream.
  fn raw_push2(h: DigestP, b: Buf14, fill: Field, t_lo: Field, total_bytes: Field,
               w0: WordP, w1: WordP) -> (DigestP, Buf14, Field, Field) {
    match fill {
      0  => (h, [w0, w1, b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], b[12], b[13]], 2, t_lo),
      2  => (h, [b[0], b[1], w0, w1, b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], b[12], b[13]], 4, t_lo),
      4  => (h, [b[0], b[1], b[2], b[3], w0, w1, b[6], b[7], b[8], b[9], b[10], b[11], b[12], b[13]], 6, t_lo),
      6  => (h, [b[0], b[1], b[2], b[3], b[4], b[5], w0, w1, b[8], b[9], b[10], b[11], b[12], b[13]], 8, t_lo),
      8  => (h, [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], w0, w1, b[10], b[11], b[12], b[13]], 10, t_lo),
      10 => (h, [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], w0, w1, b[12], b[13]], 12, t_lo),
      12 => (h, [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], w0, w1], 14, t_lo),
      _ => {
        constrain_eq!(fill, 14, "raw_push2 fill must be 14");
        let new_t = t_lo + 128;
        let is_last = match new_t - total_bytes { 0 => 1, _ => 0 };
        let blk: Block128P = [
          b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
          b[8], b[9], b[10], b[11], b[12], b[13], w0, w1
        ];
        let h_next = Blake2bPacked::compress_packed(h, blk, [new_t, 0], [0, 0], is_last);
        (h_next, b, 0, new_t)
      },
    }
  }

  -- Push 2 `WordP`s (16 bytes) into multi-chunk `TensorBlobV1` `B2M16` streaming hasher!
  -- State tuple: `(h, buf14, fill, chunk_t, chunk_idx, rem_total, leaves_rev, leaf_count)`.
  fn blob_push2(
    h: DigestP, b: Buf14, fill: Field, chunk_t: Field,
    chunk_idx: Field, rem_total: Field, leaves: &DigestList, leaf_cnt: Field,
    w0: WordP, w1: WordP
  ) -> (DigestP, Buf14, Field, Field, Field, Field, &DigestList, Field) {
    match fill {
      0  => (h, [w0, w1, b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], b[12], b[13]], 2, chunk_t, chunk_idx, rem_total, leaves, leaf_cnt),
      2  => (h, [b[0], b[1], w0, w1, b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], b[12], b[13]], 4, chunk_t, chunk_idx, rem_total, leaves, leaf_cnt),
      4  => (h, [b[0], b[1], b[2], b[3], w0, w1, b[6], b[7], b[8], b[9], b[10], b[11], b[12], b[13]], 6, chunk_t, chunk_idx, rem_total, leaves, leaf_cnt),
      6  => (h, [b[0], b[1], b[2], b[3], b[4], b[5], w0, w1, b[8], b[9], b[10], b[11], b[12], b[13]], 8, chunk_t, chunk_idx, rem_total, leaves, leaf_cnt),
      8  => (h, [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], w0, w1, b[10], b[11], b[12], b[13]], 10, chunk_t, chunk_idx, rem_total, leaves, leaf_cnt),
      10 => (h, [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], w0, w1, b[12], b[13]], 12, chunk_t, chunk_idx, rem_total, leaves, leaf_cnt),
      12 => (h, [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], w0, w1], 14, chunk_t, chunk_idx, rem_total, leaves, leaf_cnt),
      _ => {
        constrain_eq!(fill, 14, "blob_push2 fill must be 14");
        let blk: Block128P = [
          b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
          b[8], b[9], b[10], b[11], b[12], b[13], w0, w1
        ];
        match chunk_t - 16256 {
          0 => {
            -- 128th block of a full 16,384-byte `B2M16` leaf chunk!
            let cv = Blake2bPacked::compress_packed(h, blk, [16384, 0], [0, 0], 1);
            let new_leaves = &DigestList::Cons(cv, leaves);
            let new_rem = rem_total - 16384;
            let new_idx = chunk_idx + 1;
            let (next_len, _) = b2m_chunk_len(new_rem);
            let h_next = Blake2bPacked::b2m_leaf_init_packed([new_idx, 0], next_len, 0);
            (h_next, b, 0, 0, new_idx, new_rem, new_leaves, leaf_cnt + 1)
          },
          _ => {
            let new_t = chunk_t + 128;
            let h_next = Blake2bPacked::compress_packed(h, blk, [new_t, 0], [0, 0], 0);
            (h_next, b, 0, new_t, chunk_idx, rem_total, leaves, leaf_cnt)
          },
        }
      },
    }
  }

  -- Finalize multi-chunk `TensorBlobV1` `B2M16` commitment (flushes the trailing 64-byte half-block).
  fn blob_finalize(
    h: DigestP, b: Buf14, fill: Field, chunk_t: Field,
    rem_total: Field, leaves: &DigestList, leaf_cnt: Field
  ) -> DigestP {
    constrain_eq!(fill, 8, "blob_finalize trailing half-block fill==8");
    let final_t = chunk_t + 64;
    constrain_eq!(final_t, rem_total, "blob_finalize exact total length");
    let blk: Block128P = [
      b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
      [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0]
    ];
    let cv_last = Blake2bPacked::compress_packed(h, blk, [final_t, 0], [0, 0], 1);
    let all_rev = &DigestList::Cons(cv_last, leaves);
    let all_fwd = rev_digests(all_rev, &DigestList::Nil);
    b2m_reduce(all_fwd, leaf_cnt + 1, 1)
  }

  -- Forward Horner 16-element tile (`k = 5` in `Fp`).
  inline fn horner8_k5(acc: Vec5, alpha: Vec5, v: [Field; 8]) -> Vec5 {
    let a0 = alpha[0]; let a1 = alpha[1]; let a2 = alpha[2]; let a3 = alpha[3]; let a4 = alpha[4];
    let s0 = (((((((acc[0] * a0 + v[0]) * a0 + v[1]) * a0 + v[2]) * a0 + v[3]) * a0 + v[4]) * a0 + v[5]) * a0 + v[6]) * a0 + v[7];
    let s1 = (((((((acc[1] * a1 + v[0]) * a1 + v[1]) * a1 + v[2]) * a1 + v[3]) * a1 + v[4]) * a1 + v[5]) * a1 + v[6]) * a1 + v[7];
    let s2 = (((((((acc[2] * a2 + v[0]) * a2 + v[1]) * a2 + v[2]) * a2 + v[3]) * a2 + v[4]) * a2 + v[5]) * a2 + v[6]) * a2 + v[7];
    let s3 = (((((((acc[3] * a3 + v[0]) * a3 + v[1]) * a3 + v[2]) * a3 + v[3]) * a3 + v[4]) * a3 + v[5]) * a3 + v[6]) * a3 + v[7];
    let s4 = (((((((acc[4] * a4 + v[0]) * a4 + v[1]) * a4 + v[2]) * a4 + v[3]) * a4 + v[4]) * a4 + v[5]) * a4 + v[6]) * a4 + v[7];
    [s0, s1, s2, s3, s4]
  }

  inline fn dot8_vec5(acc: Vec5, v: [Field; 8], r: [Vec5; 8]) -> Vec5 {
    let s0 = acc[0] + v[0]*r[0][0] + v[1]*r[1][0] + v[2]*r[2][0] + v[3]*r[3][0]
                    + v[4]*r[4][0] + v[5]*r[5][0] + v[6]*r[6][0] + v[7]*r[7][0];
    let s1 = acc[1] + v[0]*r[0][1] + v[1]*r[1][1] + v[2]*r[2][1] + v[3]*r[3][1]
                    + v[4]*r[4][1] + v[5]*r[5][1] + v[6]*r[6][1] + v[7]*r[7][1];
    let s2 = acc[2] + v[0]*r[0][2] + v[1]*r[1][2] + v[2]*r[2][2] + v[3]*r[3][2]
                    + v[4]*r[4][2] + v[5]*r[5][2] + v[6]*r[6][2] + v[7]*r[7][2];
    let s3 = acc[3] + v[0]*r[0][3] + v[1]*r[1][3] + v[2]*r[2][3] + v[3]*r[3][3]
                    + v[4]*r[4][3] + v[5]*r[5][3] + v[6]*r[6][3] + v[7]*r[7][3];
    let s4 = acc[4] + v[0]*r[0][4] + v[1]*r[1][4] + v[2]*r[2][4] + v[3]*r[3][4]
                    + v[4]*r[4][4] + v[5]*r[5][4] + v[6]*r[6][4] + v[7]*r[7][4];
    [s0, s1, s2, s3, s4]
  }

  -- Check 8 signed INT8 elements via LUT and return their 8 two's-complement bytes as `WordP`.
  inline fn int8_pack8(x: [Field; 8]) -> WordP {
    let u0 = ZkmlLuts::int8_to_u8(x[0]); let u1 = ZkmlLuts::int8_to_u8(x[1]);
    let u2 = ZkmlLuts::int8_to_u8(x[2]); let u3 = ZkmlLuts::int8_to_u8(x[3]);
    let u4 = ZkmlLuts::int8_to_u8(x[4]); let u5 = ZkmlLuts::int8_to_u8(x[5]);
    let u6 = ZkmlLuts::int8_to_u8(x[6]); let u7 = ZkmlLuts::int8_to_u8(x[7]);
    [pack4f(u0, u1, u2, u3), pack4f(u4, u5, u6, u7)]
  }

  -- Decode 8 FP8 E4M3FN bytes via NaN-rejecting LUT and pack raw bytes into `WordP`.
  inline fn fp8_decode_pack8(raw: [Field; 8]) -> ([Field; 8], WordP) {
    let v = [
      ZkmlLuts::fp8_decode(raw[0]), ZkmlLuts::fp8_decode(raw[1]),
      ZkmlLuts::fp8_decode(raw[2]), ZkmlLuts::fp8_decode(raw[3]),
      ZkmlLuts::fp8_decode(raw[4]), ZkmlLuts::fp8_decode(raw[5]),
      ZkmlLuts::fp8_decode(raw[6]), ZkmlLuts::fp8_decode(raw[7])
    ];
    (v, pack8_wordp(raw))
  }

  -- ── Pass 1: Single-Pass `B` (`K × N`, ch1) — Hash (`matInit` or `TensorBlobV1`) + `y = B r_rev(α)` ──

  fn b_row_raw_int8(
    off: Field, nt_rem: Field, alpha: Vec5, acc: Vec5,
    h: DigestP, buf: Buf14, fill: Field, t_lo: Field, total_b: Field
  ) -> (Field, Vec5, DigestP, Buf14, Field, Field) {
    match nt_rem {
      0 => (off, acc, h, buf, fill, t_lo),
      _ => {
        let x0 = hint::<[Field; 8]>("stark.io.read8", (1, off));
        let x1 = hint::<[Field; 8]>("stark.io.read8", (1, off + 8));
        let w0 = int8_pack8(x0);
        let w1 = int8_pack8(x1);
        let acc1 = horner8_k5(acc, alpha, x0);
        let acc2 = horner8_k5(acc1, alpha, x1);
        let (h1, buf1, fill1, t1) = raw_push2(h, buf, fill, t_lo, total_b, w0, w1);
        b_row_raw_int8(off + 16, nt_rem - 1, alpha, acc2, h1, buf1, fill1, t1, total_b)
      },
    }
  }

  fn b_pass_raw_int8(
    off: Field, k8_rem: Field, nt: Field, alpha: Vec5,
    h: DigestP, buf: Buf14, fill: Field, t_lo: Field, total_b: Field, y_rev: &YChunk8
  ) -> (&YChunk8, DigestP) {
    match k8_rem {
      0 => {
        constrain_eq!(fill, 0, "b raw int8 trailing bytes");
        constrain_eq!(t_lo, total_b, "b raw int8 byte count");
        (rev_ychunk8(y_rev, &YChunk8::Nil), h)
      },
      _ => {
        let (o1, y0, h1, b1, f1, t1) = b_row_raw_int8(off, nt, alpha, vec5_zero(), h,  buf, fill, t_lo, total_b);
        let (o2, y1, h2, b2, f2, t2) = b_row_raw_int8(o1,  nt, alpha, vec5_zero(), h1, b1,  f1,   t1,   total_b);
        let (o3, y2, h3, b3, f3, t3) = b_row_raw_int8(o2,  nt, alpha, vec5_zero(), h2, b2,  f2,   t2,   total_b);
        let (o4, y3, h4, b4, f4, t4) = b_row_raw_int8(o3,  nt, alpha, vec5_zero(), h3, b3,  f3,   t3,   total_b);
        let (o5, y4, h5, b5, f5, t5) = b_row_raw_int8(o4,  nt, alpha, vec5_zero(), h4, b4,  f4,   t4,   total_b);
        let (o6, y5, h6, b6, f6, t6) = b_row_raw_int8(o5,  nt, alpha, vec5_zero(), h5, b5,  f5,   t5,   total_b);
        let (o7, y6, h7, b7, f7, t7) = b_row_raw_int8(o6,  nt, alpha, vec5_zero(), h6, b6,  f6,   t6,   total_b);
        let (o8, y7, h8, b8, f8, t8) = b_row_raw_int8(o7,  nt, alpha, vec5_zero(), h7, b7,  f7,   t7,   total_b);
        b_pass_raw_int8(o8, k8_rem - 1, nt, alpha, h8, b8, f8, t8, total_b,
          &YChunk8::Cons([y0, y1, y2, y3, y4, y5, y6, y7], y_rev))
      },
    }
  }

  fn b_row_blob_int8(
    off: Field, nt_rem: Field, alpha: Vec5, acc: Vec5,
    h: DigestP, buf: Buf14, fill: Field, ct: Field, cidx: Field, rem: Field,
    lvs: &DigestList, lcnt: Field
  ) -> (Field, Vec5, DigestP, Buf14, Field, Field, Field, Field, &DigestList, Field) {
    match nt_rem {
      0 => (off, acc, h, buf, fill, ct, cidx, rem, lvs, lcnt),
      _ => {
        let x0 = hint::<[Field; 8]>("stark.io.read8", (1, off));
        let x1 = hint::<[Field; 8]>("stark.io.read8", (1, off + 8));
        let w0 = int8_pack8(x0);
        let w1 = int8_pack8(x1);
        let acc1 = horner8_k5(acc, alpha, x0);
        let acc2 = horner8_k5(acc1, alpha, x1);
        let (h1, b1, f1, ct1, ci1, r1, lv1, lc1) = blob_push2(h, buf, fill, ct, cidx, rem, lvs, lcnt, w0, w1);
        b_row_blob_int8(off + 16, nt_rem - 1, alpha, acc2, h1, b1, f1, ct1, ci1, r1, lv1, lc1)
      },
    }
  }

  fn b_pass_blob_int8(
    off: Field, k8_rem: Field, nt: Field, alpha: Vec5,
    h: DigestP, buf: Buf14, fill: Field, ct: Field, cidx: Field, rem: Field,
    lvs: &DigestList, lcnt: Field, y_rev: &YChunk8
  ) -> (&YChunk8, DigestP) {
    match k8_rem {
      0 => (rev_ychunk8(y_rev, &YChunk8::Nil), blob_finalize(h, buf, fill, ct, rem, lvs, lcnt)),
      _ => {
        let (o1, y0, h1, b1, f1, ct1, ci1, r1, lv1, lc1) = b_row_blob_int8(off, nt, alpha, vec5_zero(), h,  buf, fill, ct,  cidx, rem, lvs, lcnt);
        let (o2, y1, h2, b2, f2, ct2, ci2, r2, lv2, lc2) = b_row_blob_int8(o1,  nt, alpha, vec5_zero(), h1, b1,  f1,   ct1, ci1,  r1,  lv1, lc1);
        let (o3, y2, h3, b3, f3, ct3, ci3, r3, lv3, lc3) = b_row_blob_int8(o2,  nt, alpha, vec5_zero(), h2, b2,  f2,   ct2, ci2,  r2,  lv2, lc2);
        let (o4, y3, h4, b4, f4, ct4, ci4, r4, lv4, lc4) = b_row_blob_int8(o3,  nt, alpha, vec5_zero(), h3, b3,  f3,   ct3, ci3,  r3,  lv3, lc3);
        let (o5, y4, h5, b5, f5, ct5, ci5, r5, lv5, lc5) = b_row_blob_int8(o4,  nt, alpha, vec5_zero(), h4, b4,  f4,   ct4, ci4,  r4,  lv4, lc4);
        let (o6, y5, h6, b6, f6, ct6, ci6, r6, lv6, lc6) = b_row_blob_int8(o5,  nt, alpha, vec5_zero(), h5, b5,  f5,   ct5, ci5,  r5,  lv5, lc5);
        let (o7, y6, h7, b7, f7, ct7, ci7, r7, lv7, lc7) = b_row_blob_int8(o6,  nt, alpha, vec5_zero(), h6, b6,  f6,   ct6, ci6,  r6,  lv6, lc6);
        let (o8, y7, h8, b8, f8, ct8, ci8, r8, lv8, lc8) = b_row_blob_int8(o7,  nt, alpha, vec5_zero(), h7, b7,  f7,   ct7, ci7,  r7,  lv7, lc7);
        b_pass_blob_int8(o8, k8_rem - 1, nt, alpha, h8, b8, f8, ct8, ci8, r8, lv8, lc8,
          &YChunk8::Cons([y0, y1, y2, y3, y4, y5, y6, y7], y_rev))
      },
    }
  }

  fn b_row_raw_fp8(
    off: Field, nt_rem: Field, alpha: Vec5, acc: Vec5,
    h: DigestP, buf: Buf14, fill: Field, t_lo: Field, total_b: Field
  ) -> (Field, Vec5, DigestP, Buf14, Field, Field) {
    match nt_rem {
      0 => (off, acc, h, buf, fill, t_lo),
      _ => {
        let r0 = hint::<[Field; 8]>("stark.io.read8", (1, off));
        let r1 = hint::<[Field; 8]>("stark.io.read8", (1, off + 8));
        let (v0, w0) = fp8_decode_pack8(r0);
        let (v1, w1) = fp8_decode_pack8(r1);
        let acc1 = horner8_k5(acc, alpha, v0);
        let acc2 = horner8_k5(acc1, alpha, v1);
        let (h1, buf1, fill1, t1) = raw_push2(h, buf, fill, t_lo, total_b, w0, w1);
        b_row_raw_fp8(off + 16, nt_rem - 1, alpha, acc2, h1, buf1, fill1, t1, total_b)
      },
    }
  }

  fn b_pass_raw_fp8(
    off: Field, k8_rem: Field, nt: Field, alpha: Vec5,
    h: DigestP, buf: Buf14, fill: Field, t_lo: Field, total_b: Field, y_rev: &YChunk8
  ) -> (&YChunk8, DigestP) {
    match k8_rem {
      0 => {
        constrain_eq!(fill, 0, "b raw fp8 trailing bytes");
        constrain_eq!(t_lo, total_b, "b raw fp8 byte count");
        (rev_ychunk8(y_rev, &YChunk8::Nil), h)
      },
      _ => {
        let (o1, y0, h1, b1, f1, t1) = b_row_raw_fp8(off, nt, alpha, vec5_zero(), h,  buf, fill, t_lo, total_b);
        let (o2, y1, h2, b2, f2, t2) = b_row_raw_fp8(o1,  nt, alpha, vec5_zero(), h1, b1,  f1,   t1,   total_b);
        let (o3, y2, h3, b3, f3, t3) = b_row_raw_fp8(o2,  nt, alpha, vec5_zero(), h2, b2,  f2,   t2,   total_b);
        let (o4, y3, h4, b4, f4, t4) = b_row_raw_fp8(o3,  nt, alpha, vec5_zero(), h3, b3,  f3,   t3,   total_b);
        let (o5, y4, h5, b5, f5, t5) = b_row_raw_fp8(o4,  nt, alpha, vec5_zero(), h4, b4,  f4,   t4,   total_b);
        let (o6, y5, h6, b6, f6, t6) = b_row_raw_fp8(o5,  nt, alpha, vec5_zero(), h5, b5,  f5,   t5,   total_b);
        let (o7, y6, h7, b7, f7, t7) = b_row_raw_fp8(o6,  nt, alpha, vec5_zero(), h6, b6,  f6,   t6,   total_b);
        let (o8, y7, h8, b8, f8, t8) = b_row_raw_fp8(o7,  nt, alpha, vec5_zero(), h7, b7,  f7,   t7,   total_b);
        b_pass_raw_fp8(o8, k8_rem - 1, nt, alpha, h8, b8, f8, t8, total_b,
          &YChunk8::Cons([y0, y1, y2, y3, y4, y5, y6, y7], y_rev))
      },
    }
  }

  fn b_row_blob_fp8(
    off: Field, nt_rem: Field, alpha: Vec5, acc: Vec5,
    h: DigestP, buf: Buf14, fill: Field, ct: Field, cidx: Field, rem: Field,
    lvs: &DigestList, lcnt: Field
  ) -> (Field, Vec5, DigestP, Buf14, Field, Field, Field, Field, &DigestList, Field) {
    match nt_rem {
      0 => (off, acc, h, buf, fill, ct, cidx, rem, lvs, lcnt),
      _ => {
        let r0 = hint::<[Field; 8]>("stark.io.read8", (1, off));
        let r1 = hint::<[Field; 8]>("stark.io.read8", (1, off + 8));
        let (v0, w0) = fp8_decode_pack8(r0);
        let (v1, w1) = fp8_decode_pack8(r1);
        let acc1 = horner8_k5(acc, alpha, v0);
        let acc2 = horner8_k5(acc1, alpha, v1);
        let (h1, b1, f1, ct1, ci1, r1, lv1, lc1) = blob_push2(h, buf, fill, ct, cidx, rem, lvs, lcnt, w0, w1);
        b_row_blob_fp8(off + 16, nt_rem - 1, alpha, acc2, h1, b1, f1, ct1, ci1, r1, lv1, lc1)
      },
    }
  }

  fn b_pass_blob_fp8(
    off: Field, k8_rem: Field, nt: Field, alpha: Vec5,
    h: DigestP, buf: Buf14, fill: Field, ct: Field, cidx: Field, rem: Field,
    lvs: &DigestList, lcnt: Field, y_rev: &YChunk8
  ) -> (&YChunk8, DigestP) {
    match k8_rem {
      0 => (rev_ychunk8(y_rev, &YChunk8::Nil), blob_finalize(h, buf, fill, ct, rem, lvs, lcnt)),
      _ => {
        let (o1, y0, h1, b1, f1, ct1, ci1, r1, lv1, lc1) = b_row_blob_fp8(off, nt, alpha, vec5_zero(), h,  buf, fill, ct,  cidx, rem, lvs, lcnt);
        let (o2, y1, h2, b2, f2, ct2, ci2, r2, lv2, lc2) = b_row_blob_fp8(o1,  nt, alpha, vec5_zero(), h1, b1,  f1,   ct1, ci1,  r1,  lv1, lc1);
        let (o3, y2, h3, b3, f3, ct3, ci3, r3, lv3, lc3) = b_row_blob_fp8(o2,  nt, alpha, vec5_zero(), h2, b2,  f2,   ct2, ci2,  r2,  lv2, lc2);
        let (o4, y3, h4, b4, f4, ct4, ci4, r4, lv4, lc4) = b_row_blob_fp8(o3,  nt, alpha, vec5_zero(), h3, b3,  f3,   ct3, ci3,  r3,  lv3, lc3);
        let (o5, y4, h5, b5, f5, ct5, ci5, r5, lv5, lc5) = b_row_blob_fp8(o4,  nt, alpha, vec5_zero(), h4, b4,  f4,   ct4, ci4,  r4,  lv4, lc4);
        let (o6, y5, h6, b6, f6, ct6, ci6, r6, lv6, lc6) = b_row_blob_fp8(o5,  nt, alpha, vec5_zero(), h5, b5,  f5,   ct5, ci5,  r5,  lv5, lc5);
        let (o7, y6, h7, b7, f7, ct7, ci7, r7, lv7, lc7) = b_row_blob_fp8(o6,  nt, alpha, vec5_zero(), h6, b6,  f6,   ct6, ci6,  r6,  lv6, lc6);
        let (o8, y7, h8, b8, f8, ct8, ci8, r8, lv8, lc8) = b_row_blob_fp8(o7,  nt, alpha, vec5_zero(), h7, b7,  f7,   ct7, ci7,  r7,  lv7, lc7);
        b_pass_blob_fp8(o8, k8_rem - 1, nt, alpha, h8, b8, f8, ct8, ci8, r8, lv8, lc8,
          &YChunk8::Cons([y0, y1, y2, y3, y4, y5, y6, y7], y_rev))
      },
    }
  }

  -- ── Pass 2: Single-Pass `A` (`M × K`, ch0) — Hash (`matInit`) + `z = A y` ──

  fn a_row_int8(
    off: Field, y_ptr: &YChunk8, acc: Vec5,
    h: DigestP, buf: Buf14, fill: Field, t_lo: Field, total_a: Field
  ) -> (Field, Vec5, DigestP, Buf14, Field, Field) {
    match *y_ptr {
      YChunk8::Nil => (off, acc, h, buf, fill, t_lo),
      YChunk8::Cons(yc0, rest0) => match *rest0 {
        YChunk8::Nil => {
          constrain_eq!(0, 1, "a_row_int8 expects even number of YChunk8 (K % 16 == 0)");
          (off, acc, h, buf, fill, t_lo)
        },
        YChunk8::Cons(yc1, rest1) => {
          let x0 = hint::<[Field; 8]>("stark.io.read8", (0, off));
          let x1 = hint::<[Field; 8]>("stark.io.read8", (0, off + 8));
          let w0 = int8_pack8(x0);
          let w1 = int8_pack8(x1);
          let acc1 = dot8_vec5(acc, x0, yc0);
          let acc2 = dot8_vec5(acc1, x1, yc1);
          let (h1, buf1, fill1, t1) = raw_push2(h, buf, fill, t_lo, total_a, w0, w1);
          a_row_int8(off + 16, rest1, acc2, h1, buf1, fill1, t1, total_a)
        },
      },
    }
  }

  fn a_pass_int8(
    off: Field, m_rem: Field, y_fwd: &YChunk8,
    h: DigestP, buf: Buf14, fill: Field, t_lo: Field, total_a: Field, z_rev: &ZList
  ) -> (&ZList, DigestP) {
    match m_rem {
      0 => {
        constrain_eq!(fill, 0, "a int8 trailing bytes");
        constrain_eq!(t_lo, total_a, "a int8 byte count");
        (rev_zlist(z_rev, &ZList::Nil), h)
      },
      _ => {
        let (o1, z_i, h1, b1, f1, t1) = a_row_int8(off, y_fwd, vec5_zero(), h, buf, fill, t_lo, total_a);
        a_pass_int8(o1, m_rem - 1, y_fwd, h1, b1, f1, t1, total_a, &ZList::Cons(z_i, z_rev))
      },
    }
  }

  fn a_row_fp8(
    off: Field, y_ptr: &YChunk8, acc: Vec5,
    h: DigestP, buf: Buf14, fill: Field, t_lo: Field, total_a: Field
  ) -> (Field, Vec5, DigestP, Buf14, Field, Field) {
    match *y_ptr {
      YChunk8::Nil => (off, acc, h, buf, fill, t_lo),
      YChunk8::Cons(yc0, rest0) => match *rest0 {
        YChunk8::Nil => {
          constrain_eq!(0, 1, "a_row_fp8 expects even number of YChunk8 (K % 16 == 0)");
          (off, acc, h, buf, fill, t_lo)
        },
        YChunk8::Cons(yc1, rest1) => {
          let r0 = hint::<[Field; 8]>("stark.io.read8", (0, off));
          let r1 = hint::<[Field; 8]>("stark.io.read8", (0, off + 8));
          let (v0, w0) = fp8_decode_pack8(r0);
          let (v1, w1) = fp8_decode_pack8(r1);
          let acc1 = dot8_vec5(acc, v0, yc0);
          let acc2 = dot8_vec5(acc1, v1, yc1);
          let (h1, buf1, fill1, t1) = raw_push2(h, buf, fill, t_lo, total_a, w0, w1);
          a_row_fp8(off + 16, rest1, acc2, h1, buf1, fill1, t1, total_a)
        },
      },
    }
  }

  fn a_pass_fp8(
    off: Field, m_rem: Field, y_fwd: &YChunk8,
    h: DigestP, buf: Buf14, fill: Field, t_lo: Field, total_a: Field, z_rev: &ZList
  ) -> (&ZList, DigestP) {
    match m_rem {
      0 => {
        constrain_eq!(fill, 0, "a fp8 trailing bytes");
        constrain_eq!(t_lo, total_a, "a fp8 byte count");
        (rev_zlist(z_rev, &ZList::Nil), h)
      },
      _ => {
        let (o1, z_i, h1, b1, f1, t1) = a_row_fp8(off, y_fwd, vec5_zero(), h, buf, fill, t_lo, total_a);
        a_pass_fp8(o1, m_rem - 1, y_fwd, h1, b1, f1, t1, total_a, &ZList::Cons(z_i, z_rev))
      },
    }
  }

  -- ── Pass 3: Single-Pass `C` (`M × N`, ch2) — Range-Check + Hash (`matInit`) + `w == z` ──

  -- Range-check `c ∈ [-2^31, 2^31 - 1]` via `u = c + 2^31 < 2^32` using built-in `"u32.bytes"`.
  inline fn check_i32_bias(c: Field) -> Field {
    let u = c + 2147483648;
    let _ = Blake2bPacked::u32_to_bytes(u);
    u
  }

  -- Range-check `c ∈ [-2^62, 2^62 - 1] ⊂ [-(p-1)/2, (p-1)/2]` via `u = c + 2^62 < 2^63`
  -- using built-in `"bytes_le"` + `UInt8::from_fields(b7, b7 + 128)` (zero bit-decomp!).
  fn check_i63_quire_wordp(c: Field) -> WordP {
    let u = c + 4611686018427387904;
    let raw = hint::<[Field; 8]>("bytes_le", u);
    let (b0, b1) = UInt8::from_fields(raw[0], raw[1]);
    let (b2, b3) = UInt8::from_fields(raw[2], raw[3]);
    let (b4, b5) = UInt8::from_fields(raw[4], raw[5]);
    let (b6, b7) = UInt8::from_fields(raw[6], raw[7]);
    let _ = UInt8::from_fields(raw[7], raw[7] + 128);
    let lo = Blake2bPacked::pack4(b0, b1, b2, b3);
    let hi = Blake2bPacked::pack4(b4, b5, b6, b7);
    constrain_eq!(lo + 4294967296 * hi, u, "fp8 quire C u63 recomposition");
    [lo, hi]
  }

  -- Push 8 `WordP`s (64 bytes = 16 biased `Int32` outputs) into `matInitDigest` stream (2-arm toggle!).
  fn raw_push8(
    h: DigestP, half: [WordP; 8], has_half: Field, t_lo: Field, total_c: Field,
    w: [WordP; 8]
  ) -> (DigestP, [WordP; 8], Field, Field) {
    match has_half {
      0 => (h, w, 1, t_lo),
      _ => {
        let new_t = t_lo + 128;
        let is_last = match new_t - total_c { 0 => 1, _ => 0 };
        let blk: Block128P = [
          half[0], half[1], half[2], half[3], half[4], half[5], half[6], half[7],
          w[0],    w[1],    w[2],    w[3],    w[4],    w[5],    w[6],    w[7]
        ];
        let h_next = Blake2bPacked::compress_packed(h, blk, [new_t, 0], [0, 0], is_last);
        (h_next, half, 0, new_t)
      },
    }
  }

  fn c_row_i32(
    off: Field, nt_rem: Field, alpha: Vec5, acc: Vec5,
    h: DigestP, half: [WordP; 8], has_half: Field, t_lo: Field, total_c: Field
  ) -> (Field, Vec5, DigestP, [WordP; 8], Field, Field) {
    match nt_rem {
      0 => (off, acc, h, half, has_half, t_lo),
      _ => {
        let x0 = hint::<[Field; 8]>("stark.io.read8", (2, off));
        let x1 = hint::<[Field; 8]>("stark.io.read8", (2, off + 8));
        let w: [WordP; 8] = [
          [check_i32_bias(x0[0]), check_i32_bias(x0[1])],
          [check_i32_bias(x0[2]), check_i32_bias(x0[3])],
          [check_i32_bias(x0[4]), check_i32_bias(x0[5])],
          [check_i32_bias(x0[6]), check_i32_bias(x0[7])],
          [check_i32_bias(x1[0]), check_i32_bias(x1[1])],
          [check_i32_bias(x1[2]), check_i32_bias(x1[3])],
          [check_i32_bias(x1[4]), check_i32_bias(x1[5])],
          [check_i32_bias(x1[6]), check_i32_bias(x1[7])]
        ];
        let acc1 = horner8_k5(acc, alpha, x0);
        let acc2 = horner8_k5(acc1, alpha, x1);
        let (h1, half1, hh1, t1) = raw_push8(h, half, has_half, t_lo, total_c, w);
        c_row_i32(off + 16, nt_rem - 1, alpha, acc2, h1, half1, hh1, t1, total_c)
      },
    }
  }

  fn c_pass_i32(
    off: Field, z_fwd: &ZList, nt: Field, alpha: Vec5,
    h: DigestP, half: [WordP; 8], has_half: Field, t_lo: Field, total_c: Field
  ) -> DigestP {
    match *z_fwd {
      ZList::Nil => {
        constrain_eq!(has_half, 0, "c i32 trailing half-block");
        constrain_eq!(t_lo, total_c, "c i32 byte count");
        h
      },
      ZList::Cons(z_i, z_rest) => {
        let (o1, w_i, h1, half1, hh1, t1) = c_row_i32(off, nt, alpha, vec5_zero(), h, half, has_half, t_lo, total_c);
        vec5_constrain_eq(z_i, w_i);
        c_pass_i32(o1, z_rest, nt, alpha, h1, half1, hh1, t1, total_c)
      },
    }
  }

  -- 16 FP8-quire `Int64` outputs = 128 bytes = 1 exact `Block128P` (zero buffering needed!).
  fn c_row_i64(
    off: Field, nt_rem: Field, alpha: Vec5, acc: Vec5,
    h: DigestP, t_lo: Field, total_c: Field
  ) -> (Field, Vec5, DigestP, Field) {
    match nt_rem {
      0 => (off, acc, h, t_lo),
      _ => {
        let x0 = hint::<[Field; 8]>("stark.io.read8", (2, off));
        let x1 = hint::<[Field; 8]>("stark.io.read8", (2, off + 8));
        let blk: Block128P = [
          check_i63_quire_wordp(x0[0]), check_i63_quire_wordp(x0[1]),
          check_i63_quire_wordp(x0[2]), check_i63_quire_wordp(x0[3]),
          check_i63_quire_wordp(x0[4]), check_i63_quire_wordp(x0[5]),
          check_i63_quire_wordp(x0[6]), check_i63_quire_wordp(x0[7]),
          check_i63_quire_wordp(x1[0]), check_i63_quire_wordp(x1[1]),
          check_i63_quire_wordp(x1[2]), check_i63_quire_wordp(x1[3]),
          check_i63_quire_wordp(x1[4]), check_i63_quire_wordp(x1[5]),
          check_i63_quire_wordp(x1[6]), check_i63_quire_wordp(x1[7])
        ];
        let acc1 = horner8_k5(acc, alpha, x0);
        let acc2 = horner8_k5(acc1, alpha, x1);
        let new_t = t_lo + 128;
        let is_last = match new_t - total_c { 0 => 1, _ => 0 };
        let h1 = Blake2bPacked::compress_packed(h, blk, [new_t, 0], [0, 0], is_last);
        c_row_i64(off + 16, nt_rem - 1, alpha, acc2, h1, new_t, total_c)
      },
    }
  }

  fn c_pass_i64(
    off: Field, z_fwd: &ZList, nt: Field, alpha: Vec5,
    h: DigestP, t_lo: Field, total_c: Field
  ) -> DigestP {
    match *z_fwd {
      ZList::Nil => {
        constrain_eq!(t_lo, total_c, "c i64 byte count");
        h
      },
      ZList::Cons(z_i, z_rest) => {
        let (o1, w_i, h1, t1) = c_row_i64(off, nt, alpha, vec5_zero(), h, t_lo, total_c);
        vec5_constrain_eq(z_i, w_i);
        c_pass_i64(o1, z_rest, nt, alpha, h1, t1, total_c)
      },
    }
  }

  -- ── 4 Public Standalone-Sound Entrypoints (`M = 16*m_tiles`, `K = 16*k_tiles`, `N = 16*n_tiles`) ──

  -- Mode 1: Checked `INT8 × INT8 → Int32`, raw `matInitDigest` commitment on `(A, B, C)`.
  fn verify_committed_int8(
    m_tiles: Field, k_tiles: Field, n_tiles: Field,
    root_a: DigestP, root_b: DigestP, root_c: DigestP
  ) -> Field {
    check_u32(m_tiles - 1); check_u32(k_tiles - 1); check_u32(n_tiles - 1);
    let m = 16 * m_tiles; let k = 16 * k_tiles; let n = 16 * n_tiles;
    check_u32(m * k); check_u32(k * n); check_u32(4 * m * n);
    let fs_d = Blake2bPacked::fs_commit_matmul_meta(1, m, k, n, root_a, root_b, root_c);
    let alpha = Blake2bPacked::fs_squeeze5_gl(fs_d);
    let (y_fwd, hb) = b_pass_raw_int8(0, 2 * k_tiles, n_tiles, alpha,
      Blake2bPacked::mat_init_packed(), buf14_zero(), 0, 0, k * n, &YChunk8::Nil);
    Blake2bPacked::digestp_eq_constrain(hb, root_b);
    let (z_fwd, ha) = a_pass_int8(0, m, y_fwd,
      Blake2bPacked::mat_init_packed(), buf14_zero(), 0, 0, m * k, &ZList::Nil);
    Blake2bPacked::digestp_eq_constrain(ha, root_a);
    let hc = c_pass_i32(0, z_fwd, n_tiles, alpha,
      Blake2bPacked::mat_init_packed(), digest_zero(), 0, 0, 4 * m * n);
    Blake2bPacked::digestp_eq_constrain(hc, root_c);
    1
  }

  -- Mode 2: Checked `INT8 × INT8 → Int32`, exact `TensorBlobV1` (`0xE9 14` `B2M16`) binding on `B`.
  fn verify_committed_int8_blob(
    m_tiles: Field, k_tiles: Field, n_tiles: Field,
    root_a: DigestP, root_b: DigestP, root_c: DigestP
  ) -> Field {
    check_u32(m_tiles - 1); check_u32(k_tiles - 1); check_u32(n_tiles - 1);
    let m = 16 * m_tiles; let k = 16 * k_tiles; let n = 16 * n_tiles;
    check_u32(m * k); check_u32(64 + k * n); check_u32(4 * m * n);
    let fs_d = Blake2bPacked::fs_commit_matmul_meta(2, m, k, n, root_a, root_b, root_c);
    let alpha = Blake2bPacked::fs_squeeze5_gl(fs_d);
    let total_blob = 64 + k * n;
    let (len0, is_single) = b2m_chunk_len(total_blob);
    let h_b0 = Blake2bPacked::b2m_leaf_init_packed([0, 0], len0, is_single);
    let hdr = tensor_blob_v1_header(16, 128, k, n); -- dtype=0x10 (i8), maxAbsBits=128
    let buf0: Buf14 = [hdr[0], hdr[1], hdr[2], hdr[3], hdr[4], hdr[5], hdr[6], hdr[7],
                       wp0(), wp0(), wp0(), wp0(), wp0(), wp0()];
    let (y_fwd, hb) = b_pass_blob_int8(0, 2 * k_tiles, n_tiles, alpha,
      h_b0, buf0, 8, 0, 0, total_blob, &DigestList::Nil, 0, &YChunk8::Nil);
    Blake2bPacked::digestp_eq_constrain(hb, root_b);
    let (z_fwd, ha) = a_pass_int8(0, m, y_fwd,
      Blake2bPacked::mat_init_packed(), buf14_zero(), 0, 0, m * k, &ZList::Nil);
    Blake2bPacked::digestp_eq_constrain(ha, root_a);
    let hc = c_pass_i32(0, z_fwd, n_tiles, alpha,
      Blake2bPacked::mat_init_packed(), digest_zero(), 0, 0, 4 * m * n);
    Blake2bPacked::digestp_eq_constrain(hc, root_c);
    1
  }

  -- Mode 3: NaN-rejecting `FP8 E4M3FN` quire, raw `matInitDigest` commitment on `(A, B, C)`.
  fn verify_committed_fp8(
    m_tiles: Field, k_tiles: Field, n_tiles: Field,
    root_a: DigestP, root_b: DigestP, root_c: DigestP
  ) -> Field {
    check_u32(m_tiles - 1); check_u32(k_tiles - 1); check_u32(n_tiles - 1);
    let m = 16 * m_tiles; let k = 16 * k_tiles; let n = 16 * n_tiles;
    check_u32(m * k); check_u32(k * n); check_u32(8 * m * n);
    let fs_d = Blake2bPacked::fs_commit_matmul_meta(3, m, k, n, root_a, root_b, root_c);
    let alpha = Blake2bPacked::fs_squeeze5_gl(fs_d);
    let (y_fwd, hb) = b_pass_raw_fp8(0, 2 * k_tiles, n_tiles, alpha,
      Blake2bPacked::mat_init_packed(), buf14_zero(), 0, 0, k * n, &YChunk8::Nil);
    Blake2bPacked::digestp_eq_constrain(hb, root_b);
    let (z_fwd, ha) = a_pass_fp8(0, m, y_fwd,
      Blake2bPacked::mat_init_packed(), buf14_zero(), 0, 0, m * k, &ZList::Nil);
    Blake2bPacked::digestp_eq_constrain(ha, root_a);
    let hc = c_pass_i64(0, z_fwd, n_tiles, alpha,
      Blake2bPacked::mat_init_packed(), 0, 8 * m * n);
    Blake2bPacked::digestp_eq_constrain(hc, root_c);
    1
  }

  -- Mode 4: NaN-rejecting `FP8 E4M3FN` quire, exact `TensorBlobV1` (`0xE9 14` `B2M16`) binding on `B`.
  fn verify_committed_fp8_blob(
    m_tiles: Field, k_tiles: Field, n_tiles: Field,
    root_a: DigestP, root_b: DigestP, root_c: DigestP
  ) -> Field {
    check_u32(m_tiles - 1); check_u32(k_tiles - 1); check_u32(n_tiles - 1);
    let m = 16 * m_tiles; let k = 16 * k_tiles; let n = 16 * n_tiles;
    check_u32(m * k); check_u32(64 + k * n); check_u32(8 * m * n);
    let fs_d = Blake2bPacked::fs_commit_matmul_meta(4, m, k, n, root_a, root_b, root_c);
    let alpha = Blake2bPacked::fs_squeeze5_gl(fs_d);
    let total_blob = 64 + k * n;
    let (len0, is_single) = b2m_chunk_len(total_blob);
    let h_b0 = Blake2bPacked::b2m_leaf_init_packed([0, 0], len0, is_single);
    let hdr = tensor_blob_v1_header(5, 126, k, n); -- dtype=0x05 (fp8E4m3fn), maxAbsBits=0x7E=126
    let buf0: Buf14 = [hdr[0], hdr[1], hdr[2], hdr[3], hdr[4], hdr[5], hdr[6], hdr[7],
                       wp0(), wp0(), wp0(), wp0(), wp0(), wp0()];
    let (y_fwd, hb) = b_pass_blob_fp8(0, 2 * k_tiles, n_tiles, alpha,
      h_b0, buf0, 8, 0, 0, total_blob, &DigestList::Nil, 0, &YChunk8::Nil);
    Blake2bPacked::digestp_eq_constrain(hb, root_b);
    let (z_fwd, ha) = a_pass_fp8(0, m, y_fwd,
      Blake2bPacked::mat_init_packed(), buf14_zero(), 0, 0, m * k, &ZList::Nil);
    Blake2bPacked::digestp_eq_constrain(ha, root_a);
    let hc = c_pass_i64(0, z_fwd, n_tiles, alpha,
      Blake2bPacked::mat_init_packed(), 0, 8 * m * n);
    Blake2bPacked::digestp_eq_constrain(hc, root_c);
    1
  }
}
⟧

def freivaldsCommittedProgram : Modules.Program F :=
  (Aiur.Library.U8.source.append Aiur.Library.U64.declarations
    |>.append Aiur.Library.Field.declarations
    |>.append Blake2bPacked.declarations
    |>.append zkmlLutsNat
    |>.append freivaldsCommittedDecls).toField F

def freivaldsCommittedEntries : List String := [
  "FreivaldsCommitted::verify_committed_int8",
  "FreivaldsCommitted::verify_committed_int8_blob",
  "FreivaldsCommitted::verify_committed_fp8",
  "FreivaldsCommitted::verify_committed_fp8_blob",
  "FreivaldsCommitted::b2m_chunk_len",
  "FreivaldsCommitted::left_split_aux"
]

end IxCCAiurZkml.Matmul.Freivalds
