/-!
# Constant-Time FrodoKEM-1344 `UInt16` Matrix & Full-Scan CDT Library (`IxMP.Matrix.Frodo1344`)

Pure-Lean constant-time primitives for ISO/IEC 18033-2 FrodoKEM-1344
(`n = 1344`, `mBar = nBar = 8`, `q = 2^16`, `B = 4`):

* Flat row-major `Array UInt16` wrapping matrix operations (`addMat`, `subMat`,
  `mulMat`, `mulAddMat`, `mulAddAsPlusE`, `mulAddSaPlusE`, `mulAddSbPlusE`)
  whose loop bounds and array indices depend solely on public dimensions.
* Branchless 7-entry full-scan CDT discrete Gaussian sampler (`sampleCdt1344`,
  `sampleMatrix`) over the FrodoKEM-1344 table `T_χ` with zero early exits and
  zero secret-indexed table loads.
* Canonical 4-bit-per-entry `frodoEncode` / `frodoDecode` (`8 × 8` `UInt16`
  matrix ↔ 32-byte message) and little-endian `pack16` / `unpack16` wire codecs.

Imports nothing beyond Lean's prelude `Init`.
-/

namespace IxMP.Matrix.Frodo1344

/-- Matrix dimension `n` for FrodoKEM-1344. -/
def n : Nat := 1344

/-- Batch row count `mBar` for FrodoKEM-1344. -/
def mBar : Nat := 8

/-- Batch column count `nBar` for FrodoKEM-1344. -/
def nBar : Nat := 8

/-- Modulus bit-width `log₂ q = 16` (`q = 2^16`, native `UInt16` wraparound). -/
def logQ : Nat := 16

/-- Extracted bits per matrix entry `B = 4` (`2^4 = 16` symbols per entry). -/
def extractedBits : Nat := 4

/-- Message length in bytes: `mBar * nBar * B / 8 = 32`. -/
def msgBytes : Nat := 32

/-- Encoded matrix entry count: `mBar * nBar = 64`. -/
def msgEntries : Nat := 64

/-- Rounding half-step `2^(logQ - B - 1) = 2^11 = 2048`. -/
def roundHalf : UInt16 := 2048

/-- Bit shift between message nibbles and `UInt16` coefficients: `logQ - B = 12`. -/
def encodeShift : UInt16 := 12

/-- Official FrodoKEM-1344 cumulative distribution table `T_χ` (`7` entries, max `|e| = 6`). -/
def cdtTable : List UInt16 :=
  [9142, 23462, 30338, 32361, 32725, 32765, 32767]

/-- Centered signed representative of a `UInt16` value in `[-32768, 32767]`. -/
def centeredInt16 (x : UInt16) : Int :=
  if x.toNat < 32768 then (x.toNat : Int) else (x.toNat : Int) - 65536

/-- Centered magnitude `|x|` of a `UInt16` value in `[0, 32768]`. -/
def centeredAbs16 (x : UInt16) : Nat :=
  if x.toNat < 32768 then x.toNat else 65536 - x.toNat

/-! ## Constant-time 7-entry full-scan CDT Gaussian sampler -/

/-- Branchless 15-bit comparison: for `thresh < 2^15` and `t < 2^15`,
returns `1` when `thresh < t` and `0` when `t ≤ thresh`. -/
@[inline] def ctGt15 (thresh t : UInt16) : UInt16 :=
  (thresh - t) >>> 15

/-- Branchless full-scan over all 7 entries of `cdtTable` (no early exit, no
secret-indexed loads). -/
def cdtScan (t : UInt16) : UInt16 :=
  cdtTable.foldl (fun acc thresh => acc + ctGt15 thresh t) 0

/-- Constant-time FrodoKEM-1344 discrete Gaussian sample from a 16-bit uniform
word `r`. Bit 0 is the sign bit (`1` negates mod `2^16`); bits `1..15` form the
15-bit unsigned threshold input `t = r >>> 1`. -/
def sampleCdt1344 (r : UInt16) : UInt16 :=
  let sign : UInt16 := r &&& 1
  let t : UInt16 := r >>> 1
  let mag : UInt16 := cdtScan t
  let mask : UInt16 := 0 - sign
  (mask ^^^ mag) + sign

/-- Apply `sampleCdt1344` elementwise to an array of 16-bit uniform words. -/
def sampleMatrix (r : Array UInt16) : Array UInt16 :=
  r.map sampleCdt1344

/-! ## Flat row-major `UInt16` matrix operations -/

/-- Total row-major accessor at `(i, j)` in a matrix of width `cols` (public indices only). -/
@[inline] def matEntry (a : Array UInt16) (cols i j : Nat) : UInt16 :=
  a[i * cols + j]?.getD 0

/-- Tail-recursive forward-order sum `∑_{k=0}^{len-1} f k` in `UInt16`. -/
def sumRange (len : Nat) (f : Nat → UInt16) : UInt16 :=
  let rec go (i : Nat) (acc : UInt16) : Nat → UInt16
    | 0 => acc
    | rem + 1 => go (i + 1) (acc + f i) rem
  go 0 0 len

/-- Zero `rows × cols` matrix. -/
def zeroMat (rows cols : Nat) : Array UInt16 :=
  Array.replicate (rows * cols) 0

/-- Proof-indexed elementwise wrapping addition loop appending `rem` entries to `out`. -/
def addMatLoop (a b : Array UInt16) :
    (rem i : Nat) → (ha : i + rem ≤ a.size) → (hb : i + rem ≤ b.size) →
    Array UInt16 → Array UInt16
  | 0, _, _, _, out => out
  | rem + 1, i, ha, hb, out =>
      let v := a[i]'(by omega) + b[i]'(by omega)
      addMatLoop a b rem (i + 1) (by omega) (by omega) (out.push v)

/-- Proof-indexed elementwise wrapping subtraction loop appending `rem` entries to `out`. -/
def subMatLoop (a b : Array UInt16) :
    (rem i : Nat) → (ha : i + rem ≤ a.size) → (hb : i + rem ≤ b.size) →
    Array UInt16 → Array UInt16
  | 0, _, _, _, out => out
  | rem + 1, i, ha, hb, out =>
      let v := a[i]'(by omega) - b[i]'(by omega)
      subMatLoop a b rem (i + 1) (by omega) (by omega) (out.push v)

/-- Proof-indexed inner dot product `acc + ∑_{t=0}^{rem-1} a[aOff + t] * b[bOff + t * cols]`,
advancing row/column offsets by addition with no inner multiplications or bounds checks. -/
def dotLoop (a b : Array UInt16) (cols : Nat) :
    (rem aOff bOff : Nat) →
    (ha : aOff + rem ≤ a.size) →
    (hb : rem = 0 ∨ bOff + (rem - 1) * cols < b.size) →
    UInt16 → UInt16
  | 0, _, _, _, _, acc => acc
  | rem + 1, aOff, bOff, ha, hb, acc =>
      have ha0 : aOff < a.size := by omega
      have hb0 : bOff < b.size := by
        rcases hb with h0 | hlt
        · cases h0
        · exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt
      let prod := a[aOff]'ha0 * b[bOff]'hb0
      have hb' : rem = 0 ∨ (bOff + cols) + (rem - 1) * cols < b.size := by
        cases rem with
        | zero => exact .inl rfl
        | succ r =>
            right
            rcases hb with h0 | hlt
            · cases h0
            · have heq : (bOff + cols) + r * cols = bOff + (r + 1) * cols := by
                rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm cols (r * cols)]
              rw [Nat.add_sub_cancel r 1, heq]
              rw [Nat.add_sub_cancel (r + 1) 1] at hlt
              exact hlt
      dotLoop a b cols rem (aOff + 1) (bOff + cols) (by omega) hb' (acc + prod)

/-- Fill `rem` columns of one row of `A * B` starting at `(aRowOff, j)` into `out`. -/
def mulColsLoop (a b : Array UInt16) (inner cols aRowOff : Nat)
    (haRow : aRowOff + inner ≤ a.size) (hb : inner * cols ≤ b.size) :
    (rem j : Nat) → (hRem : j + rem = cols) → Array UInt16 → Array UInt16
  | 0, _, _, out => out
  | rem + 1, j, hRem, out =>
      have hj : j < cols := by omega
      have hbDot : inner = 0 ∨ j + (inner - 1) * cols < b.size := by
        cases inner with
        | zero => exact .inl rfl
        | succ r =>
            right
            have h1 : j + r * cols < cols + r * cols := Nat.add_lt_add_right hj _
            have h2 : cols + r * cols = (r + 1) * cols := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
            exact Nat.lt_of_lt_of_le (h2 ▸ h1) hb
      let v := dotLoop a b cols inner aRowOff j haRow hbDot 0
      mulColsLoop a b inner cols aRowOff haRow hb rem (j + 1) (by omega) (out.push v)

/-- Fill `rem` rows of `A * B` starting at row offset `aRowOff` into `out`. -/
def mulRowsLoop (a b : Array UInt16) (inner cols : Nat) (hb : inner * cols ≤ b.size) :
    (rem aRowOff : Nat) → (ha : aRowOff + rem * inner ≤ a.size) →
    Array UInt16 → Array UInt16
  | 0, _, _, out => out
  | rem + 1, aRowOff, ha, out =>
      have haRow : aRowOff + inner ≤ a.size := by
        have hle : aRowOff + inner ≤ aRowOff + (rem + 1) * inner := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact Nat.le_trans hle ha
      have haNext : (aRowOff + inner) + rem * inner ≤ a.size := by
        have heq : (aRowOff + inner) + rem * inner = aRowOff + (rem + 1) * inner := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [heq]; exact ha
      let out' := mulColsLoop a b inner cols aRowOff haRow hb cols 0 (Nat.zero_add cols) out
      mulRowsLoop a b inner cols hb rem (aRowOff + inner) haNext out'

/-- Fill `rem` columns of one row of `A * B + E` starting at `(aRowOff, j, eOff)` into `out`. -/
def mulAddColsLoop (a b e : Array UInt16) (inner cols aRowOff : Nat)
    (haRow : aRowOff + inner ≤ a.size) (hb : inner * cols ≤ b.size) :
    (rem j eOff : Nat) → (hRem : j + rem = cols) → (he : eOff + rem ≤ e.size) →
    Array UInt16 → Array UInt16
  | 0, _, _, _, _, out => out
  | rem + 1, j, eOff, hRem, he, out =>
      have hj : j < cols := by omega
      have he0 : eOff < e.size := by omega
      have hbDot : inner = 0 ∨ j + (inner - 1) * cols < b.size := by
        cases inner with
        | zero => exact .inl rfl
        | succ r =>
            right
            have h1 : j + r * cols < cols + r * cols := Nat.add_lt_add_right hj _
            have h2 : cols + r * cols = (r + 1) * cols := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
            exact Nat.lt_of_lt_of_le (h2 ▸ h1) hb
      let v := dotLoop a b cols inner aRowOff j haRow hbDot 0 + e[eOff]'he0
      mulAddColsLoop a b e inner cols aRowOff haRow hb rem (j + 1) (eOff + 1)
        (by omega) (by omega) (out.push v)

/-- Fill `rem` rows of `A * B + E` starting at `(aRowOff, eRowOff)` into `out`. -/
def mulAddRowsLoop (a b e : Array UInt16) (inner cols : Nat) (hb : inner * cols ≤ b.size) :
    (rem aRowOff eRowOff : Nat) →
    (ha : aRowOff + rem * inner ≤ a.size) →
    (he : eRowOff + rem * cols ≤ e.size) →
    Array UInt16 → Array UInt16
  | 0, _, _, _, _, out => out
  | rem + 1, aRowOff, eRowOff, ha, he, out =>
      have haRow : aRowOff + inner ≤ a.size := by
        have hle : aRowOff + inner ≤ aRowOff + (rem + 1) * inner := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact Nat.le_trans hle ha
      have heRow : eRowOff + cols ≤ e.size := by
        have hle : eRowOff + cols ≤ eRowOff + (rem + 1) * cols := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact Nat.le_trans hle he
      have haNext : (aRowOff + inner) + rem * inner ≤ a.size := by
        have heq : (aRowOff + inner) + rem * inner = aRowOff + (rem + 1) * inner := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [heq]; exact ha
      have heNext : (eRowOff + cols) + rem * cols ≤ e.size := by
        have heq : (eRowOff + cols) + rem * cols = eRowOff + (rem + 1) * cols := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [heq]; exact he
      let out' := mulAddColsLoop a b e inner cols aRowOff haRow hb cols 0 eRowOff
        (Nat.zero_add cols) heRow out
      mulAddRowsLoop a b e inner cols hb rem (aRowOff + inner) (eRowOff + cols)
        haNext heNext out'

/-- Elementwise wrapping matrix addition `A + B` over `rows × cols`. -/
def addMat (rows cols : Nat) (a b : Array UInt16) : Array UInt16 :=
  let total := rows * cols
  if ha : total ≤ a.size then
    if hb : total ≤ b.size then
      addMatLoop a b total 0 (by simpa using ha) (by simpa using hb)
        (Array.emptyWithCapacity total)
    else
      Array.ofFn (n := total) fun idx => a[idx.val]?.getD 0 + b[idx.val]?.getD 0
  else
    Array.ofFn (n := total) fun idx => a[idx.val]?.getD 0 + b[idx.val]?.getD 0

/-- Elementwise wrapping matrix subtraction `A - B` over `rows × cols`. -/
def subMat (rows cols : Nat) (a b : Array UInt16) : Array UInt16 :=
  let total := rows * cols
  if ha : total ≤ a.size then
    if hb : total ≤ b.size then
      subMatLoop a b total 0 (by simpa using ha) (by simpa using hb)
        (Array.emptyWithCapacity total)
    else
      Array.ofFn (n := total) fun idx => a[idx.val]?.getD 0 - b[idx.val]?.getD 0
  else
    Array.ofFn (n := total) fun idx => a[idx.val]?.getD 0 - b[idx.val]?.getD 0

/-- Wrapping matrix multiplication `A * B` for `A : rows × inner`, `B : inner × cols`. -/
def mulMat (rows inner cols : Nat) (a b : Array UInt16) : Array UInt16 :=
  if ha : rows * inner ≤ a.size then
    if hb : inner * cols ≤ b.size then
      mulRowsLoop a b inner cols hb rows 0 (by simpa using ha)
        (Array.emptyWithCapacity (rows * cols))
    else
      Array.ofFn (n := rows * cols) fun idx =>
        let i := idx.val / cols
        let j := idx.val % cols
        sumRange inner (fun k => matEntry a inner i k * matEntry b cols k j)
  else
    Array.ofFn (n := rows * cols) fun idx =>
      let i := idx.val / cols
      let j := idx.val % cols
      sumRange inner (fun k => matEntry a inner i k * matEntry b cols k j)

/-- Fused wrapping matrix multiply-accumulate `A * B + E` for
`A : rows × inner`, `B : inner × cols`, `E : rows × cols`. -/
def mulAddMat (rows inner cols : Nat) (a b e : Array UInt16) : Array UInt16 :=
  if ha : rows * inner ≤ a.size then
    if hb : inner * cols ≤ b.size then
      if he : rows * cols ≤ e.size then
        mulAddRowsLoop a b e inner cols hb rows 0 0 (by simpa using ha) (by simpa using he)
          (Array.emptyWithCapacity (rows * cols))
      else
        Array.ofFn (n := rows * cols) fun idx =>
          let i := idx.val / cols
          let j := idx.val % cols
          sumRange inner (fun k => matEntry a inner i k * matEntry b cols k j) +
            matEntry e cols i j
    else
      Array.ofFn (n := rows * cols) fun idx =>
        let i := idx.val / cols
        let j := idx.val % cols
        sumRange inner (fun k => matEntry a inner i k * matEntry b cols k j) +
          matEntry e cols i j
  else
    Array.ofFn (n := rows * cols) fun idx =>
      let i := idx.val / cols
      let j := idx.val % cols
      sumRange inner (fun k => matEntry a inner i k * matEntry b cols k j) +
        matEntry e cols i j

/-- FrodoKEM KeyGen matrix product `B = A * S + E` (`A : n × n`, `S, E : n × nBar`). -/
def mulAddAsPlusE (a s e : Array UInt16) (n_ : Nat := n) (nBar_ : Nat := nBar) : Array UInt16 :=
  mulAddMat n_ n_ nBar_ a s e

/-- FrodoKEM Encaps matrix product `B' = S' * A + E'` (`S', E' : mBar × n`, `A : n × n`). -/
def mulAddSaPlusE (s' a e' : Array UInt16) (mBar_ : Nat := mBar) (n_ : Nat := n) : Array UInt16 :=
  mulAddMat mBar_ n_ n_ s' a e'

/-- FrodoKEM Encaps shared-matrix product `V = S' * B + E''`
(`S' : mBar × n`, `B : n × nBar`, `E'' : mBar × nBar`). -/
def mulAddSbPlusE (s' b e'' : Array UInt16) (mBar_ : Nat := mBar) (n_ : Nat := n)
    (nBar_ : Nat := nBar) : Array UInt16 :=
  mulAddMat mBar_ n_ nBar_ s' b e''

/-! ## Canonical message encode/decode and little-endian `UInt16` wire codecs -/

/-- Total byte lookup into a `ByteArray` using only public index and size. -/
@[inline] def byteAt (b : ByteArray) (i : Nat) : UInt8 :=
  b.data[i]?.getD 0

/-- Encode a single 4-bit nibble into a `UInt16` entry scaled by `2^(logQ - B) = 2^12`. -/
@[inline] def encodeNibble (nib : UInt8) : UInt16 :=
  (nib &&& 0x0F).toUInt16 <<< encodeShift

/-- Decode a noisy `UInt16` entry back to a 4-bit nibble with rounding half-step `2^11`. -/
@[inline] def decodeNibble (c : UInt16) : UInt8 :=
  ((c + roundHalf) >>> encodeShift).toUInt8 &&& 0x0F

/-- Proof-indexed nibble encoder loop appending `2 * rem` entries from `data[i..i+rem-1]`. -/
def frodoEncodeLoop (data : Array UInt8) :
    (rem i : Nat) → (h : i + rem ≤ data.size) → Array UInt16 → Array UInt16
  | 0, _, _, out => out
  | rem + 1, i, h, out =>
      let b := data[i]'(by omega)
      let out1 := out.push (encodeNibble b)
      let out2 := out1.push (encodeNibble (b >>> 4))
      frodoEncodeLoop data rem (i + 1) (by omega) out2

/-- Canonical FrodoKEM-1344 message encoder: unpacks a 32-byte message into
64 `UInt16` entries (`8 × 8` matrix), 4 bits per entry in little-endian nibble order. -/
def frodoEncode (m : ByteArray) : Array UInt16 :=
  if hm : msgBytes ≤ m.data.size then
    frodoEncodeLoop m.data msgBytes 0 (by simpa using hm) (Array.emptyWithCapacity msgEntries)
  else
    Array.ofFn (n := msgEntries) fun idx =>
      let b := byteAt m (idx.val / 2)
      let shift : UInt8 := UInt8.ofNat ((idx.val % 2) * 4)
      encodeNibble (b >>> shift)

/-- Proof-indexed nibble decoder loop appending `rem` bytes from `mat[i..i+2*rem-1]`. -/
def frodoDecodeLoop (mat : Array UInt16) :
    (rem i : Nat) → (h : i + 2 * rem ≤ mat.size) → Array UInt8 → Array UInt8
  | 0, _, _, out => out
  | rem + 1, i, h, out =>
      let lo := decodeNibble (mat[i]'(by omega))
      let hi := decodeNibble (mat[i + 1]'(by omega))
      frodoDecodeLoop mat rem (i + 2) (by omega) (out.push (lo ||| (hi <<< 4)))

/-- Canonical FrodoKEM-1344 message decoder: rounds each of the 64 `UInt16`
entries (`8 × 8` matrix) to a 4-bit nibble and packs them into 32 bytes. -/
def frodoDecode (mat : Array UInt16) : ByteArray :=
  if hm : msgEntries ≤ mat.size then
    ByteArray.mk (frodoDecodeLoop mat msgBytes 0
      (by unfold msgEntries msgBytes at *; omega) (Array.emptyWithCapacity msgBytes))
  else
    ByteArray.mk <| Array.ofFn (n := msgBytes) fun idx =>
      let lo := decodeNibble (mat[2 * idx.val]?.getD 0)
      let hi := decodeNibble (mat[2 * idx.val + 1]?.getD 0)
      lo ||| (hi <<< 4)

/-- Little-endian wire encoder: packs `k` `UInt16` values into `2 * k` bytes. -/
def pack16 (a : Array UInt16) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := 2 * a.size) fun idx =>
    let w := a[idx.val / 2]?.getD 0
    let shift : UInt16 := UInt16.ofNat ((idx.val % 2) * 8)
    (w >>> shift).toUInt8

/-- Little-endian wire decoder: unpacks `2 * k` bytes into `k` `UInt16` values. -/
def unpack16 (b : ByteArray) : Array UInt16 :=
  Array.ofFn (n := b.size / 2) fun idx =>
    let lo : UInt16 := (byteAt b (2 * idx.val)).toUInt16
    let hi : UInt16 := (byteAt b (2 * idx.val + 1)).toUInt16
    lo ||| (hi <<< 8)

end IxMP.Matrix.Frodo1344
