/-!
# Pure RFC 7693 `BLAKE2b-512` (`IxMP.Crypto.Blake2b512`)

Bit-for-bit parity with `Ix.Crypto.Blake2b512`:
- `Digest64` with `toBytes`, `ofBytes?`, `ofBytesAt?`, `toHex`, `ofHex?`, `toBytes_size`,
  and exact round-trip `ofBytes?_toBytes`.
- Full RFC 7693 `compress`, `hash`, `hashPersonal` / `hashWithPersonal`, `hashWithSaltPersonal`,
  `hashChecked`, `hashKeyed`, `hashKeyedWithSaltPersonal`, `hashPair64WithInit`,
  `hashPair64WithSaltPersonal`, and single-block 128-byte Merkle compression `hashPair128`
  (plus strict `hashPair128Bytes`).
- Kernel-checked RFC 7693 KAT theorems for `""`, `"abc"`, keyed `""`, and keyed `"abc"`
  (zero `sorry`, zero `native_decide`, zero `bv_decide`, strictly standard axioms).
- Imports nothing beyond Lean `Init` (zero `BLAKE3`, zero `IxCC`).
-/

set_option autoImplicit false

namespace IxMP.Crypto.Blake2b512

/-! ## Little-Endian Helpers & `Digest64` -/

/-- Byte `i` of `bytes`, or zero past the end. -/
@[inline] def byteOrZero (bytes : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bytes.size then bytes[i]'h else 0

/-- 64-bit little-endian word at byte offset `i`, zero-padded past the end. -/
@[inline] def word64 (bytes : ByteArray) (i : Nat) : UInt64 :=
  (byteOrZero bytes i).toUInt64
    ||| ((byteOrZero bytes (i + 1)).toUInt64 <<< 8)
    ||| ((byteOrZero bytes (i + 2)).toUInt64 <<< 16)
    ||| ((byteOrZero bytes (i + 3)).toUInt64 <<< 24)
    ||| ((byteOrZero bytes (i + 4)).toUInt64 <<< 32)
    ||| ((byteOrZero bytes (i + 5)).toUInt64 <<< 40)
    ||| ((byteOrZero bytes (i + 6)).toUInt64 <<< 48)
    ||| ((byteOrZero bytes (i + 7)).toUInt64 <<< 56)

/-- Append eight little-endian bytes of `w` to `bytes`. -/
@[inline] def pushWord64 (bytes : ByteArray) (w : UInt64) : ByteArray :=
  (((((((bytes.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
    (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
    (w >>> 48).toUInt8).push (w >>> 56).toUInt8

/-- Append four little-endian bytes of `w` to `bytes`. -/
@[inline] def pushWord32 (bytes : ByteArray) (w : UInt32) : ByteArray :=
  (((bytes.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8

/-- A 64-byte (512-bit) `BLAKE2b-512` digest as eight little-endian `UInt64` words. -/
structure Digest64 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  w7 : UInt64
  deriving BEq, DecidableEq, Inhabited, Hashable

namespace Digest64

/-- All-zero 64-byte digest. -/
def zero : Digest64 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Encode `d` as exact 64 little-endian bytes. -/
def toBytes (d : Digest64) : ByteArray :=
  [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7].foldl
    pushWord64 (ByteArray.emptyWithCapacity 64)

/-- Decode `Digest64` from exactly 64 bytes. -/
def ofBytes? (bytes : ByteArray) : Option Digest64 :=
  if bytes.size = 64 then
    some ⟨word64 bytes 0, word64 bytes 8, word64 bytes 16, word64 bytes 24,
      word64 bytes 32, word64 bytes 40, word64 bytes 48, word64 bytes 56⟩
  else none

/-- Decode `Digest64` at byte offset `offset` (requires `offset + 64 ≤ bytes.size`). -/
def ofBytesAt? (bytes : ByteArray) (offset : Nat) : Option Digest64 :=
  if offset + 64 ≤ bytes.size then
    some ⟨word64 bytes offset, word64 bytes (offset + 8),
      word64 bytes (offset + 16), word64 bytes (offset + 24),
      word64 bytes (offset + 32), word64 bytes (offset + 40),
      word64 bytes (offset + 48), word64 bytes (offset + 56)⟩
  else none

def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

def hexValue? (c : Char) : Option UInt8 :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48).toUInt8
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87).toUInt8
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55).toUInt8
  else none

def hexBytes? : List Char → ByteArray → Option ByteArray
  | [], acc => some acc
  | [_], _ => none
  | hi :: lo :: rest, acc =>
    match hexValue? hi, hexValue? lo with
    | some h, some l => hexBytes? rest (acc.push ((h <<< 4) ||| l))
    | _, _ => none

/-- Lowercase 128-char hex string. -/
def toHex (d : Digest64) : String :=
  String.ofList <| d.toBytes.data.toList.flatMap fun (byte : UInt8) =>
    [hexDigit (byte >>> 4), hexDigit (byte &&& 15)]

/-- Parse 128-char hex string. -/
def ofHex? (text : String) : Option Digest64 :=
  (hexBytes? text.toList ByteArray.empty).bind ofBytes?

instance : Repr Digest64 := ⟨fun d _ => Std.Format.text d.toHex⟩

def word64Bytes (w : UInt64) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
    (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

private theorem pushWord64_toList (bytes : ByteArray) (w : UInt64) :
    (pushWord64 bytes w).data.toList = bytes.data.toList ++ word64Bytes w := by
  simp [pushWord64, word64Bytes, ByteArray.push, List.append_assoc]

private theorem foldl_pushWord64_toList (acc : ByteArray) (ws : List UInt64) :
    (ws.foldl pushWord64 acc).data.toList =
      acc.data.toList ++ ws.flatMap word64Bytes := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, pushWord64_toList, List.append_assoc]

/-- Every `Digest64.toBytes` has exact size 64. -/
theorem toBytes_size (d : Digest64) : d.toBytes.size = 64 := by
  rw [ByteArray.size, ← Array.length_toList]
  unfold toBytes
  rw [foldl_pushWord64_toList]
  simp only [ByteArray.emptyWithCapacity, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_append, word64Bytes, List.length_cons, List.length_nil]
  rfl


private theorem testBit_word64_of_bytes (w : UInt64) (i : Nat) (hi : i < 64) :
    (w.toUInt8.toUInt64
      ||| ((w >>> 8).toUInt8.toUInt64 <<< 8)
      ||| ((w >>> 16).toUInt8.toUInt64 <<< 16)
      ||| ((w >>> 24).toUInt8.toUInt64 <<< 24)
      ||| ((w >>> 32).toUInt8.toUInt64 <<< 32)
      ||| ((w >>> 40).toUInt8.toUInt64 <<< 40)
      ||| ((w >>> 48).toUInt8.toUInt64 <<< 48)
      ||| ((w >>> 56).toUInt8.toUInt64 <<< 56)).toNat.testBit i = w.toNat.testBit i := by
  have h8  : (8  : UInt64).toNat % 64 = 8  := rfl
  have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
  have h24 : (24 : UInt64).toNat % 64 = 24 := rfl
  have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
  have h40 : (40 : UInt64).toNat % 64 = 40 := rfl
  have h48 : (48 : UInt64).toNat % 64 = 48 := rfl
  have h56 : (56 : UInt64).toNat % 64 = 56 := rfl
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
    UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, h8, h16, h24, h32, h40, h48, h56,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have hi64 : decide (i < 64) = true := decide_eq_true hi
  simp only [hi64, Bool.true_and]
  have hbyte (k : Nat) (hk : k ≤ i) (hk8 : i < k + 8) :
      (decide (k ≤ i) && (decide (i - k < 8) && w.toNat.testBit (k + (i - k)))) =
        w.toNat.testBit i := by
    have h1 : decide (k ≤ i) = true := decide_eq_true hk
    have h2 : decide (i - k < 8) = true := decide_eq_true (by omega)
    rw [h1, h2, Bool.true_and, Bool.true_and, show k + (i - k) = i by omega]
  have hi8 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hi8 with h | ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩
  · simp [decide_eq_true h, decide_eq_false (show ¬(8 ≤ i) by omega),
      decide_eq_false (show ¬(16 ≤ i) by omega), decide_eq_false (show ¬(24 ≤ i) by omega),
      decide_eq_false (show ¬(32 ≤ i) by omega), decide_eq_false (show ¬(40 ≤ i) by omega),
      decide_eq_false (show ¬(48 ≤ i) by omega), decide_eq_false (show ¬(56 ≤ i) by omega)]
  · rw [hbyte 8 hl hr]
    simp [decide_eq_false (show ¬(i < 8) by omega), decide_eq_false (show ¬(16 ≤ i) by omega),
      decide_eq_false (show ¬(24 ≤ i) by omega), decide_eq_false (show ¬(32 ≤ i) by omega),
      decide_eq_false (show ¬(40 ≤ i) by omega), decide_eq_false (show ¬(48 ≤ i) by omega),
      decide_eq_false (show ¬(56 ≤ i) by omega)]
  · rw [hbyte 16 hl hr]
    simp [decide_eq_false (show ¬(i < 8) by omega), decide_eq_false (show ¬(i - 8 < 8) by omega),
      decide_eq_false (show ¬(24 ≤ i) by omega), decide_eq_false (show ¬(32 ≤ i) by omega),
      decide_eq_false (show ¬(40 ≤ i) by omega), decide_eq_false (show ¬(48 ≤ i) by omega),
      decide_eq_false (show ¬(56 ≤ i) by omega)]
  · rw [hbyte 24 hl hr]
    simp [decide_eq_false (show ¬(i < 8) by omega), decide_eq_false (show ¬(i - 8 < 8) by omega),
      decide_eq_false (show ¬(i - 16 < 8) by omega), decide_eq_false (show ¬(32 ≤ i) by omega),
      decide_eq_false (show ¬(40 ≤ i) by omega), decide_eq_false (show ¬(48 ≤ i) by omega),
      decide_eq_false (show ¬(56 ≤ i) by omega)]
  · rw [hbyte 32 hl hr]
    simp [decide_eq_false (show ¬(i < 8) by omega), decide_eq_false (show ¬(i - 8 < 8) by omega),
      decide_eq_false (show ¬(i - 16 < 8) by omega), decide_eq_false (show ¬(i - 24 < 8) by omega),
      decide_eq_false (show ¬(40 ≤ i) by omega), decide_eq_false (show ¬(48 ≤ i) by omega),
      decide_eq_false (show ¬(56 ≤ i) by omega)]
  · rw [hbyte 40 hl hr]
    simp [decide_eq_false (show ¬(i < 8) by omega), decide_eq_false (show ¬(i - 8 < 8) by omega),
      decide_eq_false (show ¬(i - 16 < 8) by omega), decide_eq_false (show ¬(i - 24 < 8) by omega),
      decide_eq_false (show ¬(i - 32 < 8) by omega), decide_eq_false (show ¬(48 ≤ i) by omega),
      decide_eq_false (show ¬(56 ≤ i) by omega)]
  · rw [hbyte 48 hl hr]
    simp [decide_eq_false (show ¬(i < 8) by omega), decide_eq_false (show ¬(i - 8 < 8) by omega),
      decide_eq_false (show ¬(i - 16 < 8) by omega), decide_eq_false (show ¬(i - 24 < 8) by omega),
      decide_eq_false (show ¬(i - 32 < 8) by omega), decide_eq_false (show ¬(i - 40 < 8) by omega),
      decide_eq_false (show ¬(56 ≤ i) by omega)]
  · rw [hbyte 56 hl hr]
    simp [decide_eq_false (show ¬(i < 8) by omega), decide_eq_false (show ¬(i - 8 < 8) by omega),
      decide_eq_false (show ¬(i - 16 < 8) by omega), decide_eq_false (show ¬(i - 24 < 8) by omega),
      decide_eq_false (show ¬(i - 32 < 8) by omega), decide_eq_false (show ¬(i - 40 < 8) by omega),
      decide_eq_false (show ¬(i - 48 < 8) by omega)]

theorem reassemble_word64 (w : UInt64) :
    w.toUInt8.toUInt64
      ||| ((w >>> 8).toUInt8.toUInt64 <<< 8)
      ||| ((w >>> 16).toUInt8.toUInt64 <<< 16)
      ||| ((w >>> 24).toUInt8.toUInt64 <<< 24)
      ||| ((w >>> 32).toUInt8.toUInt64 <<< 32)
      ||| ((w >>> 40).toUInt8.toUInt64 <<< 40)
      ||| ((w >>> 48).toUInt8.toUInt64 <<< 48)
      ||| ((w >>> 56).toUInt8.toUInt64 <<< 56) = w := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · exact testBit_word64_of_bytes w i hi
  · have hge : 64 ≤ i := by omega
    have hlt1 : (w.toUInt8.toUInt64
      ||| ((w >>> 8).toUInt8.toUInt64 <<< 8)
      ||| ((w >>> 16).toUInt8.toUInt64 <<< 16)
      ||| ((w >>> 24).toUInt8.toUInt64 <<< 24)
      ||| ((w >>> 32).toUInt8.toUInt64 <<< 32)
      ||| ((w >>> 40).toUInt8.toUInt64 <<< 40)
      ||| ((w >>> 48).toUInt8.toUInt64 <<< 48)
      ||| ((w >>> 56).toUInt8.toUInt64 <<< 56)).toNat < 2 ^ 64 := UInt64.toNat_lt _
    have hlt2 : w.toNat < 2 ^ 64 := UInt64.toNat_lt _
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) hge)),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega) hge))]

theorem byteOrZero_toList (bytes : ByteArray) (i : Nat) :
    byteOrZero bytes i = bytes.data.toList.getD i 0 := by
  unfold byteOrZero
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < bytes.size
  · simp [h, ByteArray.getElem_eq_getElem_data]
  · simp [h]

theorem toBytes_toList (d : Digest64) :
    d.toBytes.data.toList =
      word64Bytes d.w0 ++ word64Bytes d.w1 ++ word64Bytes d.w2 ++ word64Bytes d.w3 ++
      word64Bytes d.w4 ++ word64Bytes d.w5 ++ word64Bytes d.w6 ++ word64Bytes d.w7 := by
  unfold toBytes
  rw [foldl_pushWord64_toList]
  simp [ByteArray.emptyWithCapacity, List.append_assoc]
  rfl

private theorem word64_toBytes_0 (d : Digest64) : word64 d.toBytes 0 = d.w0 := by
  simp only [word64, byteOrZero_toList, toBytes_toList, word64Bytes, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add]
  exact reassemble_word64 d.w0

private theorem word64_toBytes_8 (d : Digest64) : word64 d.toBytes 8 = d.w1 := by
  simp only [word64, byteOrZero_toList, toBytes_toList, word64Bytes, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
  exact reassemble_word64 d.w1

private theorem word64_toBytes_16 (d : Digest64) : word64 d.toBytes 16 = d.w2 := by
  simp only [word64, byteOrZero_toList, toBytes_toList, word64Bytes, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
  exact reassemble_word64 d.w2

private theorem word64_toBytes_24 (d : Digest64) : word64 d.toBytes 24 = d.w3 := by
  simp only [word64, byteOrZero_toList, toBytes_toList, word64Bytes, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
  exact reassemble_word64 d.w3

private theorem word64_toBytes_32 (d : Digest64) : word64 d.toBytes 32 = d.w4 := by
  simp only [word64, byteOrZero_toList, toBytes_toList, word64Bytes, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
  exact reassemble_word64 d.w4

private theorem word64_toBytes_40 (d : Digest64) : word64 d.toBytes 40 = d.w5 := by
  simp only [word64, byteOrZero_toList, toBytes_toList, word64Bytes, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
  exact reassemble_word64 d.w5

private theorem word64_toBytes_48 (d : Digest64) : word64 d.toBytes 48 = d.w6 := by
  simp only [word64, byteOrZero_toList, toBytes_toList, word64Bytes, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
  exact reassemble_word64 d.w6

private theorem word64_toBytes_56 (d : Digest64) : word64 d.toBytes 56 = d.w7 := by
  simp only [word64, byteOrZero_toList, toBytes_toList, word64Bytes, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
  exact reassemble_word64 d.w7

/-- Exact round-trip: `Digest64.ofBytes? d.toBytes = some d`. -/
theorem ofBytes?_toBytes (d : Digest64) : ofBytes? d.toBytes = some d := by
  unfold ofBytes?
  rw [ite_eq_left d.toBytes_size,
      word64_toBytes_0, word64_toBytes_8, word64_toBytes_16, word64_toBytes_24,
      word64_toBytes_32, word64_toBytes_40, word64_toBytes_48, word64_toBytes_56]

/-- `Digest64.ofBytes?` rejects any byte array whose size is not 64. -/
theorem ofBytes?_none_of_size_ne {bytes : ByteArray} (h : bytes.size ≠ 64) :
    ofBytes? bytes = none := by
  simp [ofBytes?, h]

end Digest64

/-! ## RFC 7693 `BLAKE2b` Compression Core -/

/-- RFC 7693 §2.6 initialization vector `IV[0..7]`. -/
def iv : Digest64 :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

/-- A 128-byte message block as sixteen little-endian `UInt64` words. -/
structure Block where
  m0 : UInt64
  m1 : UInt64
  m2 : UInt64
  m3 : UInt64
  m4 : UInt64
  m5 : UInt64
  m6 : UInt64
  m7 : UInt64
  m8 : UInt64
  m9 : UInt64
  m10 : UInt64
  m11 : UInt64
  m12 : UInt64
  m13 : UInt64
  m14 : UInt64
  m15 : UInt64
  deriving BEq, DecidableEq, Inhabited

/-- All-zero 128-byte block. -/
def Block.zero : Block := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Working vector `v[0..15]`. -/
structure State where
  v0 : UInt64
  v1 : UInt64
  v2 : UInt64
  v3 : UInt64
  v4 : UInt64
  v5 : UInt64
  v6 : UInt64
  v7 : UInt64
  v8 : UInt64
  v9 : UInt64
  v10 : UInt64
  v11 : UInt64
  v12 : UInt64
  v13 : UInt64
  v14 : UInt64
  v15 : UInt64
  deriving BEq, DecidableEq, Inhabited

@[inline] def rotR64 (x n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

/-- RFC 7693 §3.1 quarter-round `G`. -/
@[inline] def mix (a b c d x y : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let a := a + b + x
  let d := rotR64 (d ^^^ a) 32
  let c := c + d
  let b := rotR64 (b ^^^ c) 24
  let a := a + b + y
  let d := rotR64 (d ^^^ a) 16
  let c := c + d
  let b := rotR64 (b ^^^ c) 63
  (a, b, c, d)

/-- RFC 7693 §2.7 message word permutation `SIGMA[r mod 10]`. -/
def sigmaBlock (r : Nat) (m : Block) : Block :=
  match r % 10 with
  | 0 => m
  | 1 => ⟨m.m14, m.m10, m.m4, m.m8, m.m9, m.m15, m.m13, m.m6,
          m.m1, m.m12, m.m0, m.m2, m.m11, m.m7, m.m5, m.m3⟩
  | 2 => ⟨m.m11, m.m8, m.m12, m.m0, m.m5, m.m2, m.m15, m.m13,
          m.m10, m.m14, m.m3, m.m6, m.m7, m.m1, m.m9, m.m4⟩
  | 3 => ⟨m.m7, m.m9, m.m3, m.m1, m.m13, m.m12, m.m11, m.m14,
          m.m2, m.m6, m.m5, m.m10, m.m4, m.m0, m.m15, m.m8⟩
  | 4 => ⟨m.m9, m.m0, m.m5, m.m7, m.m2, m.m4, m.m10, m.m15,
          m.m14, m.m1, m.m11, m.m12, m.m6, m.m8, m.m3, m.m13⟩
  | 5 => ⟨m.m2, m.m12, m.m6, m.m10, m.m0, m.m11, m.m8, m.m3,
          m.m4, m.m13, m.m7, m.m5, m.m15, m.m14, m.m1, m.m9⟩
  | 6 => ⟨m.m12, m.m5, m.m1, m.m15, m.m14, m.m13, m.m4, m.m10,
          m.m0, m.m7, m.m6, m.m3, m.m9, m.m2, m.m8, m.m11⟩
  | 7 => ⟨m.m13, m.m11, m.m7, m.m14, m.m12, m.m1, m.m3, m.m9,
          m.m5, m.m0, m.m15, m.m4, m.m8, m.m6, m.m2, m.m10⟩
  | 8 => ⟨m.m6, m.m15, m.m14, m.m9, m.m11, m.m3, m.m0, m.m8,
          m.m12, m.m2, m.m13, m.m7, m.m1, m.m4, m.m10, m.m5⟩
  | _ => ⟨m.m10, m.m2, m.m8, m.m4, m.m7, m.m6, m.m1, m.m5,
          m.m15, m.m11, m.m9, m.m14, m.m3, m.m12, m.m13, m.m0⟩

def roundCol (s : State) (pm : Block) : State :=
  let (v0, v4, v8, v12) := mix s.v0 s.v4 s.v8 s.v12 pm.m0 pm.m1
  let (v1, v5, v9, v13) := mix s.v1 s.v5 s.v9 s.v13 pm.m2 pm.m3
  let (v2, v6, v10, v14) := mix s.v2 s.v6 s.v10 s.v14 pm.m4 pm.m5
  let (v3, v7, v11, v15) := mix s.v3 s.v7 s.v11 s.v15 pm.m6 pm.m7
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

def roundDiag (s : State) (pm : Block) : State :=
  let (v0, v5, v10, v15) := mix s.v0 s.v5 s.v10 s.v15 pm.m8 pm.m9
  let (v1, v6, v11, v12) := mix s.v1 s.v6 s.v11 s.v12 pm.m10 pm.m11
  let (v2, v7, v8, v13) := mix s.v2 s.v7 s.v8 s.v13 pm.m12 pm.m13
  let (v3, v4, v9, v14) := mix s.v3 s.v4 s.v9 s.v14 pm.m14 pm.m15
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

def round (r : Nat) (s : State) (m : Block) : State :=
  let pm := sigmaBlock r m
  roundDiag (roundCol s pm) pm

def roundsFrom (r : Nat) : Nat → State → Block → State
  | 0, s, _ => s
  | k + 1, s, m => roundsFrom (r + 1) k (round r s m) m

def rounds12 (s : State) (m : Block) : State :=
  roundsFrom 0 12 s m

def initCompressState (h : Digest64) (tLo tHi : UInt64) (isLast : Bool) : State :=
  let f0 : UInt64 := if isLast then 0xffffffffffffffff else 0
  ⟨h.w0, h.w1, h.w2, h.w3, h.w4, h.w5, h.w6, h.w7,
   iv.w0, iv.w1, iv.w2, iv.w3, iv.w4 ^^^ tLo, iv.w5 ^^^ tHi, iv.w6 ^^^ f0, iv.w7⟩

def finalizeCompress (h : Digest64) (v : State) : Digest64 :=
  ⟨h.w0 ^^^ v.v0 ^^^ v.v8, h.w1 ^^^ v.v1 ^^^ v.v9,
   h.w2 ^^^ v.v2 ^^^ v.v10, h.w3 ^^^ v.v3 ^^^ v.v11,
   h.w4 ^^^ v.v4 ^^^ v.v12, h.w5 ^^^ v.v5 ^^^ v.v13,
   h.w6 ^^^ v.v6 ^^^ v.v14, h.w7 ^^^ v.v7 ^^^ v.v15⟩

/-- RFC 7693 §3.2 BLAKE2b compression function `F(h, m, t, f)`. -/
def compress (h : Digest64) (m : Block) (tLo tHi : UInt64) (isLast : Bool) : Digest64 :=
  finalizeCompress h (rounds12 (initCompressState h tLo tHi isLast) m)

/-- Read a 128-byte little-endian block from `bytes` starting at `offset`,
zero-padded past the end. -/
def bytesBlock (bytes : ByteArray) (offset : Nat) : Block :=
  ⟨word64 bytes offset, word64 bytes (offset + 8),
   word64 bytes (offset + 16), word64 bytes (offset + 24),
   word64 bytes (offset + 32), word64 bytes (offset + 40),
   word64 bytes (offset + 48), word64 bytes (offset + 56),
   word64 bytes (offset + 64), word64 bytes (offset + 72),
   word64 bytes (offset + 80), word64 bytes (offset + 88),
   word64 bytes (offset + 96), word64 bytes (offset + 104),
   word64 bytes (offset + 112), word64 bytes (offset + 120)⟩

/-- Assemble `left || right` (128 bytes) directly into a single `Block`. -/
def pair64Block (left right : Digest64) : Block :=
  ⟨left.w0, left.w1, left.w2, left.w3, left.w4, left.w5, left.w6, left.w7,
   right.w0, right.w1, right.w2, right.w3, right.w4, right.w5, right.w6, right.w7⟩

/-- RFC 7693 §2.5 parameter-block initialization for sequential mode
(`fanout = 1`, `depth = 1`), supporting `outLen` (`1..64`), `keyLen` (`0..64`),
**`salt[0..16]`** (`p4`/`p5` XORed into `iv.w4`/`iv.w5`), and **`personal[0..16]`**
(`p6`/`p7` XORed into `iv.w6`/`iv.w7`). -/
def initState (outLen : UInt8 := 64) (keyLen : UInt8 := 0)
    (salt : ByteArray := ByteArray.empty)
    (personal : ByteArray := ByteArray.empty) : Digest64 :=
  let p0 : UInt64 := (0x01010000 : UInt64) ||| (keyLen.toUInt64 <<< 8) ||| outLen.toUInt64
  let p4 : UInt64 := word64 salt 0
  let p5 : UInt64 := word64 salt 8
  let p6 : UInt64 := word64 personal 0
  let p7 : UInt64 := word64 personal 8
  ⟨iv.w0 ^^^ p0, iv.w1, iv.w2, iv.w3,
   iv.w4 ^^^ p4, iv.w5 ^^^ p5, iv.w6 ^^^ p6, iv.w7 ^^^ p7⟩

def initState512 (salt : ByteArray := ByteArray.empty)
    (personal : ByteArray := ByteArray.empty) : Digest64 :=
  initState 64 0 salt personal

def initState512Plain : Digest64 :=
  initState 64 0 ByteArray.empty ByteArray.empty

@[inline] def addCounter (tLo tHi delta : UInt64) : UInt64 × UInt64 :=
  let nextLo := tLo + delta
  let nextHi := if nextLo < tLo then tHi + 1 else tHi
  (nextLo, nextHi)

def chainBlocks (h : Digest64) (blockAt : Nat → Block) (tLo tHi : UInt64) (startIdx : Nat) :
    Nat → Digest64 × UInt64 × UInt64
  | 0 => (h, tLo, tHi)
  | n + 1 =>
    let (tLo', tHi') := addCounter tLo tHi 128
    let h' := compress h (blockAt startIdx) tLo' tHi' false
    chainBlocks h' blockAt tLo' tHi' (startIdx + 1) n

def hashBlocksFrom (h : Digest64) (tLo tHi : UInt64) (totalLen : Nat)
    (blockAt : Nat → Block) : Digest64 :=
  if totalLen = 0 then
    compress h Block.zero tLo tHi true
  else
    let numFull := (totalLen - 1) / 128
    let finalLen := totalLen - 128 * numFull
    let (hPre, tLoPre, tHiPre) := chainBlocks h blockAt tLo tHi 0 numFull
    let (tLoF, tHiF) := addCounter tLoPre tHiPre finalLen.toUInt64
    compress hPre (blockAt numFull) tLoF tHiF true

def hashWithInit (h : Digest64) (bytes : ByteArray) : Digest64 :=
  hashBlocksFrom h 0 0 bytes.size (fun i => bytesBlock bytes (128 * i))

/-- Unkeyed RFC 7693 `BLAKE2b-512` with optional `personal` (backward-compatible signature). -/
def hashWithPersonal (personal : ByteArray) (bytes : ByteArray) : Digest64 :=
  hashWithInit (initState512 ByteArray.empty personal) bytes

/-- Unkeyed RFC 7693 `BLAKE2b-512` with `salt[0..16]` and `personal[0..16]`. -/
def hashWithSaltPersonal (salt personal : ByteArray) (bytes : ByteArray) : Digest64 :=
  hashWithInit (initState512 salt personal) bytes

/-- Full RFC 7693 `BLAKE2b` with `outLen` (`1..64`), `key` (`0..64`),
`salt` (`0..16`), and `personal` (`0..16`), failing closed on out-of-range
parameters. -/
def hashChecked (outLen : UInt8) (key salt personal bytes : ByteArray) :
    Except String ByteArray := do
  if outLen = 0 || outLen > 64 then
    throw s!"BLAKE2b: outLen {outLen} outside 1..64"
  if key.size > 64 then
    throw s!"BLAKE2b: key length {key.size} > 64"
  if salt.size > 16 then
    throw s!"BLAKE2b: salt length {salt.size} > 16"
  if personal.size > 16 then
    throw s!"BLAKE2b: personal length {personal.size} > 16"
  let digest :=
    if key.size = 0 then
      hashWithInit (initState outLen 0 salt personal) bytes
    else
      let h0 := initState outLen key.size.toUInt8 salt personal
      let keyBlock := bytesBlock key 0
      if bytes.size = 0 then
        compress h0 keyBlock 128 0 true
      else
        let h1 := compress h0 keyBlock 128 0 false
        hashBlocksFrom h1 128 0 bytes.size (fun i => bytesBlock bytes (128 * i))
  return digest.toBytes.extract 0 outLen.toNat

/-- Keyed RFC 7693 `BLAKE2b-512` with `salt[0..16]` and `personal[0..16]`. -/
def hashKeyedWithSaltPersonal (key salt personal bytes : ByteArray) : Digest64 :=
  if key.size = 0 then
    hashWithSaltPersonal salt personal bytes
  else
    let h0 := initState 64 key.size.toUInt8 salt personal
    let keyBlock := bytesBlock key 0
    if bytes.size = 0 then
      compress h0 keyBlock 128 0 true
    else
      let h1 := compress h0 keyBlock 128 0 false
      hashBlocksFrom h1 128 0 bytes.size (fun i => bytesBlock bytes (128 * i))

/-- Keyed RFC 7693 `BLAKE2b-512` (`salt = empty`). -/
def hashKeyed (key : ByteArray) (personal : ByteArray := ByteArray.empty)
    (bytes : ByteArray) : Digest64 :=
  hashKeyedWithSaltPersonal key ByteArray.empty personal bytes

/-- Standard unkeyed, unpersonalized RFC 7693 `BLAKE2b-512`. -/
def hash (bytes : ByteArray) : Digest64 :=
  hashWithInit initState512Plain bytes

/-- Single-block 2-to-1 Merkle compression of `left || right` (128 bytes = 1 compression). -/
def hashPair64WithInit (h left right : Digest64) : Digest64 :=
  compress h (pair64Block left right) 128 0 true

/-- Single-block 2-to-1 compression with `salt[0..16]` and `personal[0..16]`. -/
def hashPair64WithSaltPersonal (salt personal : ByteArray) (left right : Digest64) : Digest64 :=
  hashPair64WithInit (initState512 salt personal) left right

/-- Alias for `hashWithPersonal` (matching `IxMP.Crypto.Blake2b512` API). -/
@[inline] def hashPersonal (personal : ByteArray) (bytes : ByteArray) : Digest64 :=
  hashWithPersonal personal bytes

/-- Single-block 128-byte 2-to-1 Merkle compression of `left || right` with optional `personal`. -/
def hashPair128 (left right : Digest64) (personal : ByteArray := ByteArray.empty) : Digest64 :=
  hashPair64WithInit (initState512 ByteArray.empty personal) left right

/-- Strict byte-array wrapper around `hashPair128`: rejects inputs whose size is not 64. -/
def hashPair128Bytes (left right : ByteArray)
    (personal : ByteArray := ByteArray.empty) : Option ByteArray :=
  match Digest64.ofBytes? left, Digest64.ofBytes? right with
  | some l, some r => some (hashPair128 l r personal).toBytes
  | _, _ => none

theorem hashPair128_toBytes_size (left right : Digest64)
    (personal : ByteArray := ByteArray.empty) :
    (hashPair128 left right personal).toBytes.size = 64 :=
  Digest64.toBytes_size _

theorem hashPair128Bytes_size {left right out : ByteArray} {personal : ByteArray}
    (h : hashPair128Bytes left right personal = some out) :
    out.size = 64 := by
  unfold hashPair128Bytes at h
  cases hl : Digest64.ofBytes? left with
  | none => simp [hl] at h
  | some l =>
    cases hr : Digest64.ofBytes? right with
    | none => simp [hl, hr] at h
    | some r =>
      simp [hl, hr] at h
      rw [← h]
      exact hashPair128_toBytes_size l r personal

private theorem pair_toBytes_toList (left right : Digest64) :
    (left.toBytes ++ right.toBytes).data.toList =
      Digest64.word64Bytes left.w0 ++ Digest64.word64Bytes left.w1 ++
      Digest64.word64Bytes left.w2 ++ Digest64.word64Bytes left.w3 ++
      Digest64.word64Bytes left.w4 ++ Digest64.word64Bytes left.w5 ++
      Digest64.word64Bytes left.w6 ++ Digest64.word64Bytes left.w7 ++
      Digest64.word64Bytes right.w0 ++ Digest64.word64Bytes right.w1 ++
      Digest64.word64Bytes right.w2 ++ Digest64.word64Bytes right.w3 ++
      Digest64.word64Bytes right.w4 ++ Digest64.word64Bytes right.w5 ++
      Digest64.word64Bytes right.w6 ++ Digest64.word64Bytes right.w7 := by
  rw [show (left.toBytes ++ right.toBytes).data.toList =
        left.toBytes.data.toList ++ right.toBytes.data.toList by
      simp [ByteArray.data_append, Array.toList_append]]
  rw [Digest64.toBytes_toList left, Digest64.toBytes_toList right]
  simp [List.append_assoc]

private theorem bytesBlock_pair_toBytes (left right : Digest64) :
    bytesBlock (left.toBytes ++ right.toBytes) 0 = pair64Block left right := by
  unfold bytesBlock pair64Block
  simp only [Nat.zero_add, word64, Digest64.byteOrZero_toList, pair_toBytes_toList,
    Digest64.word64Bytes, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ, Digest64.reassemble_word64]

/-- Single-block `hashPair128` agrees identically with `hashWithPersonal` on `left.toBytes ++ right.toBytes`. -/
theorem hashPair128_eq_hashWithPersonal (left right : Digest64)
    (personal : ByteArray := ByteArray.empty) :
    hashPair128 left right personal = hashWithPersonal personal (left.toBytes ++ right.toBytes) := by
  unfold hashPair128 hashPair64WithInit hashWithPersonal hashWithInit hashBlocksFrom
  have hsz : (left.toBytes ++ right.toBytes).size = 128 := by
    rw [ByteArray.size_append, Digest64.toBytes_size, Digest64.toBytes_size]
  simp only [hsz, show (128 : Nat) ≠ 0 by omega, ↓reduceIte,
    show (128 - 1) / 128 = 0 by omega, Nat.mul_zero, Nat.sub_zero,
    chainBlocks, addCounter, bytesBlock_pair_toBytes]
  have hlt : ¬ ((128 : UInt64) < 0) := by decide
  rw [show (0 : UInt64) + (128 : Nat).toUInt64 = (128 : UInt64) by decide,
      ite_eq_right hlt]

/-! ## Kernel-Checked RFC 7693 KAT Proofs (Zero `native_decide`) -/

private def checkHalfRounds (r : Nat) :
    Nat → State → Block → List (State × State) → Option State
  | 0, s, _, [] => some s
  | k + 1, s, m, (sc, sd) :: rest =>
    let pm := sigmaBlock r m
    if roundCol s pm = sc ∧ roundDiag sc pm = sd then
      checkHalfRounds (r + 1) k sd m rest
    else none
  | _, _, _, _ => none

private theorem roundsFrom_of_checkHalfRounds :
    ∀ r k s m trace res,
      checkHalfRounds r k s m trace = some res → roundsFrom r k s m = res
  | _, 0, s, _, [], res, h => by
    simp only [checkHalfRounds, Option.some.injEq] at h
    exact h
  | r, k + 1, s, m, (sc, sd) :: rest, res, h => by
    simp only [checkHalfRounds] at h
    split at h
    · next hcd =>
      have hround : round r s m = sd := by
        unfold round; dsimp only; rw [hcd.1, hcd.2]
      rw [roundsFrom, hround]
      exact roundsFrom_of_checkHalfRounds (r + 1) k sd m rest res h
    · cases h
  | _, 0, _, _, _ :: _, _, h => by simp [checkHalfRounds] at h
  | _, _ + 1, _, _, [], _, h => by simp [checkHalfRounds] at h

private theorem compress_of_trace (h : Digest64) (m : Block) (tLo tHi : UInt64) (isLast : Bool)
    (trace : List (State × State)) (final : State) (out : Digest64)
    (htr : checkHalfRounds 0 12 (initCompressState h tLo tHi isLast) m trace = some final)
    (hout : finalizeCompress h final = out) :
    compress h m tLo tHi isLast = out := by
  unfold compress rounds12
  rw [roundsFrom_of_checkHalfRounds 0 12 _ m trace final htr, hout]

private theorem hashWithInit_singleBlock_of_trace (h : Digest64) (bytes : ByteArray)
    (m : Block) (trace : List (State × State)) (final : State) (out : Digest64)
    (hpos : 0 < bytes.size) (hle : bytes.size ≤ 128)
    (hm : bytesBlock bytes 0 = m)
    (htr : checkHalfRounds 0 12 (initCompressState h bytes.size.toUInt64 0 true) m trace = some final)
    (hout : finalizeCompress h final = out) :
    hashWithInit h bytes = out := by
  have hne : bytes.size ≠ 0 := by omega
  have hfull : (bytes.size - 1) / 128 = 0 := by omega
  unfold hashWithInit hashBlocksFrom
  simp only [hne, ↓reduceIte, hfull, Nat.mul_zero, Nat.sub_zero, chainBlocks, addCounter]
  have h0 : (0 : UInt64) + bytes.size.toUInt64 = bytes.size.toUInt64 := by
    apply UInt64.toNat_inj.mp; simp
  have hlt : ¬ (bytes.size.toUInt64 < 0) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; simp at this
  rw [h0, ite_eq_right hlt, hm]
  exact compress_of_trace h m bytes.size.toUInt64 0 true trace final out htr hout

/-- RFC 7693 `BLAKE2b-512("")`. -/
def katDigestEmpty : Digest64 :=
  ⟨0x03590142f7026a78, 0x72d2522585fdc6c6, 0x614758e140472f91, 0x19541ff717e2868a,
   0x5358eeaf31105ed2, 0x4bb04e9344648913, 0x55b748145b683a90, 0xcee29bfe1a706fd5⟩

/-- RFC 7693 Appendix A `BLAKE2b-512("abc")`. -/
def katDigestAbc : Digest64 :=
  ⟨0x0d4d1c983fa580ba, 0xe9f6129fb697276a, 0xb7c45a68142f214c, 0xd1a2ffdb6fbb124b,
   0x2d79ab2a39c5877d, 0x95cc3345ded552c2, 0x5a92f1dba88ad318, 0x239900d4ed8623b9⟩

private def katTraceEmpty : List (State × State) := [
  (⟨0xf0c9aa0de38b9b89, 0x63b7dedf4a4e5ad3, 0xbe50eb454e0a93d7, 0x949804b0483ead14, 0xbbdf873400fee49a, 0xed49c30cd311d50e, 0xa056671704b00d71, 0x75e6432fc4661b06, 0x685eb2bc42983d3d, 0x7bee264bf3cdadfe, 0xb2752dadd66bd8f9, 0xa99463cb37905929, 0xf111fd8b64c5099d, 0x254ef880a19a8726, 0x789d43381c47f584, 0xa25ef57d7da312ee⟩, ⟨0x86b7dbabb0f09c18, 0x042b1d69e8a11a6c, 0xa84662dec110476d, 0x9709cc4f004ad3ca, 0x55da1906e421bacd, 0x552d6643edbe2b38, 0xebf8498c61853a98, 0xb3df98146350f817, 0xade0f8639f37e49b, 0xec7f4ce9c51d9f7a, 0x8232ddb10c8c3e1d, 0x75e0f3b5a9602f64, 0xa2112e107cb01dbe, 0x91981bac4b25d069, 0x1b16c273a86528a0, 0x047f4d89b9d2ccbd⟩),
  (⟨0x7597e574ee6d10de, 0xb974c78aaae43a04, 0xc5d55a51fe575cff, 0xf18abe4759fed175, 0xf1f45e6d2565d3a7, 0x97c68a326942dbfe, 0xe338f534aed18e9c, 0xdcd0fe6c8ee4ea45, 0x61ffdff4cbe8502a, 0x2bff06c5e025999f, 0x400ad77c8ca91db4, 0x48c926d5b11170b6, 0xca7c9c35ae2f90ed, 0xa205240e52476224, 0x32e74f25f0f4717f, 0xf89f2bc3b91b1768⟩, ⟨0x36185660d108f0c7, 0xcfcd9962b53fe049, 0x11ccf85c39377f86, 0xbbbdb3fefae9e9b0, 0x5b1f303ac5bcb86b, 0x97b49ace92cf0a15, 0x6472d7b32530c50e, 0x572e972204667c58, 0x44b1d40ca9c8066e, 0x75b10f57195b18a1, 0xe363abde303e86e1, 0x0126b77ac912752e, 0xc0c33857c12fe3ee, 0x0336ceb7dd3c3994, 0xba21342d679d2b71, 0xb4a3d8acadd424c9⟩),
  (⟨0x91b4d86319f47b70, 0x469b66ce9f88da4a, 0xe3eddd888a34b56d, 0x17612d2583bd8473, 0xc44b69001aa5be08, 0xe95308acc8d9c31f, 0x060df14b0a0d83e8, 0xdfbd444ab656618e, 0x6258e5478e7c0d3a, 0x2bb0b6cb33150e63, 0x6ea8f5dcaecab12d, 0x6baa4021df462eac, 0xc5bcc65e92bf4800, 0x20ccd3a9b504fb3c, 0x514fda18b26d462a, 0x17ff45e56fe425f2⟩, ⟨0x959ce92262e83562, 0xa2f873ba883d7d94, 0x79495c5b96225cc2, 0x39913eb994355f22, 0x6e72f0501a64cba2, 0x2f9c44071c7725e9, 0xb9d3d70a2689a2f3, 0x667ecabcec2e627d, 0x06a15fd6238074f9, 0x6addd0bbf8e07976, 0x8d5b2a110e226427, 0x8aa6f025cde3ce1b, 0xe3d399d165880128, 0xaeb88cc6b19c7545, 0x131f159f3ae81ed6, 0x918818b6f25f0e10⟩),
  (⟨0x3c8e17e391dd5415, 0x4e264c713f9796e6, 0xe047061009887dbd, 0xf5cdb0111dd8c9b2, 0x18c5747e6f78f118, 0xacf32d592b6e16a2, 0x879f47a6b2979547, 0x01d7c279c4de0811, 0x341c844e232c2b9d, 0x2de802030f55f838, 0x6ee671791597b4ab, 0xd55647a67f1a0c1b, 0x14b6244b17cf7601, 0xade15b0e9a4943bb, 0x5b476604e773298a, 0xd87287f17f9e2c40⟩, ⟨0xcee31fda05e09423, 0xefeec4549c15a21f, 0xd7d5fe1369ef4085, 0x615f00105d32f7d4, 0x3f44f6806f36fd46, 0xdb903c77d05b05ce, 0xaea137baedc0d85f, 0x5df3f6686032bf07, 0x5b4ecebdab91e534, 0x4d69a0c0f87a43a9, 0x88a9c4a6a0b8ab8b, 0xcd79abe1df0619dd, 0x12430a0e9e785d66, 0xd30283fa38662610, 0xb55f0b7d935008e6, 0x56ee0c36592d3413⟩),
  (⟨0xda24e4d46f83de11, 0x784212467c8f71ad, 0xa6a997b180932b22, 0xb0fe2364ef3e7983, 0x85fe04dc156873b1, 0x71b0bcd1695bc422, 0x8652ae22e6ef1f8e, 0x88495f1ab76fb00b, 0x0903cc17f0d87570, 0x941b4f12a4b32bd1, 0x631b36f25b949df9, 0x358f83616a6f1aad, 0xc245314b28db73e8, 0xf29b2c5493bb64f2, 0x1591624987b3b3bb, 0x83cd54b6a1ac0682⟩, ⟨0x422cd0531747177d, 0xaca90170cb46a77c, 0x5cd2fa092cd7c8a7, 0x7f0290d3d3506b11, 0xe0998256b1a83796, 0x9154735d4dee0e42, 0xf300188dda5a2a4e, 0xd63b00bfcf9b5b79, 0xc6fd8363131940c6, 0x384aa9b9967d6616, 0xbefd17039890726b, 0xd7944d418ae50366, 0x565ee70ce3a3f797, 0x123ff76b45d6f0be, 0x2119fc17ce5cf03d, 0xe26e3b5f74e2df5f⟩),
  (⟨0x3c884fbc9ca90049, 0x0fe56dd291d29a49, 0x511db812713334d2, 0xf932dd0f49536f17, 0x63ef5d7d5aa6df55, 0xfdfd71892f1e8680, 0xc7ec2e8f50698272, 0xa11bba5142e8097f, 0xa83653ac7eeade9c, 0xaf1941c0ef12a7cb, 0x62bcb23cc23580e4, 0x737896530713ac32, 0xb5ec17c4f738e831, 0x19ec530728d2be10, 0xda529870bada1ff9, 0xc5db2f3bc4dafe00⟩, ⟨0xc56fa3d1f32216b7, 0x108741b173e06ef4, 0x1a42f2499884fd79, 0x82b7cd387ac87998, 0x0c17788b8bfec6a7, 0xc0942feb77ede861, 0xaaf66a5d1e50371a, 0x12284b38714398f2, 0x211d5a79dcc87351, 0xa39e2eee1331487f, 0x6aa3f5799cac7bde, 0x6dce90611e8c49b4, 0xe5510583b53b11dd, 0xdc1d868b72087351, 0xdb649b979cadfdb8, 0xf8c9ca72db180c7c⟩),
  (⟨0x31d2a544ad7f53f8, 0xa6f3699adc4b70ac, 0x1fad71e6a1aa2e38, 0x8a635d27b6f08285, 0xaa575442aa70a084, 0x2190cbb53b541368, 0x48a3c28b3219f546, 0x01d250f008c732e8, 0x356022c67b6626d8, 0xc51f92276dd710e3, 0x7e25f47a73d80306, 0xf56a6ccece87f68f, 0x4a26fbc969c799a9, 0x87bb3f354d9ed14d, 0xe90935d5b8cdbff7, 0x5087bd7743d1dad9⟩, ⟨0x3c276d02a14cedac, 0x0fd2643bbd110738, 0x0d9615f347f5254a, 0x2eefd79efcdc87ea, 0xb02e00ba1b23a7e0, 0x43116aa3e003eae1, 0x1bbfd31d44648cb0, 0x33dfdd62b493838c, 0xf5f9bdadc7ca05ec, 0xa222266996eab711, 0x494b49594878733c, 0x2de4d19b0c99e71e, 0xd0d76870986018a0, 0xd8a9ea79a59ee131, 0x0355f7434b60216f, 0x20229725d0bba2a8⟩),
  (⟨0x5c01c666e0baf5ab, 0x8a1525795a6823da, 0x4573281bc764a530, 0x775a83be21162771, 0xcbbb3482d7b90fde, 0xaa337551d5ab3431, 0xafeac664201b1b8b, 0x031eb96c2c82ed8d, 0x0a71c2eb4f96e7f0, 0xe228ec315786abd9, 0xcbe85c392b077ef3, 0x9505920a79e76d3d, 0xf06778114b4adc38, 0x077cb29f3651d022, 0xbb63824ab88eed64, 0x055516912a6063fb⟩, ⟨0xd2cd698694395bd7, 0xd51a6e46a0364bc8, 0x4f68675b2aa47970, 0x88fff62acac216e7, 0x156565e554198e1e, 0x24e9b1cd1fb4e51c, 0x0b9db0a5ea50cda8, 0xf88c2b77e7e88dc5, 0xfa909068c548a051, 0x4f588f1b7bfe1897, 0xdeecf52b52094375, 0x9ed45a3bd09b6ab7, 0xd804e4d38d1b69ae, 0x2a688ade25c46549, 0x2cedc8be2c0132b4, 0x76fe4ecb23a19759⟩),
  (⟨0x4f74e6b6a7c81096, 0xd82a98e12e403537, 0x00dfb41d91cfb93b, 0x66e4077a064feadb, 0xf8945897c632854d, 0xaf48bc04efc58b86, 0x49787e3feef910f6, 0xa18ac7ef5e711ae4, 0x9b083b015c6c6407, 0x898226cf19b7c190, 0x8165a3038ba6fa58, 0xb5928620fc9dcb5d, 0x3b2e2a3d66ed97fe, 0x9ffa4205cd4cfe2c, 0x6984382bc1b1e624, 0x85b2f7ef348ff13d⟩, ⟨0x7281cd46b839be05, 0xf3bba6993c631226, 0x302370868ee3afe6, 0xe614e77fee66bcbe, 0xfb4c5ed9c7877de5, 0xf8fb96470f646616, 0x6572de3722b9c93d, 0xcf770c34d4211c89, 0x6a037263f4b25583, 0x7b3aa802c227f264, 0x0fb9e1a8a71e12e2, 0x60a1e0638e752f67, 0x2f3a886f774a26ee, 0x91ef0d2f5ab5b373, 0xe484eb277173d89a, 0xeb51d183a067c336⟩),
  (⟨0x8f5263aa4292edda, 0xd0f96254a2ac8d6c, 0x1f0790738bface5d, 0x23d90ac1b97eb980, 0x3b404190e90a9791, 0x5a2623537cf2222f, 0x6a0245fd274dccbd, 0x62e8560211edb2f6, 0xbc241741b654fa38, 0x495134dde89c0427, 0x3c70634b49fbb364, 0x5f393c0dfe003942, 0x499587d97eae0066, 0xbca3c18ba91bdff4, 0x6bc7dfe931cafae8, 0x9bb7413910b0e7a4⟩, ⟨0x22d18eaf3ffebbc9, 0x5ea01fce59cdfa7f, 0xce80a7099d0c6c35, 0xcf19c03a772a9905, 0x2ea69dacbb393845, 0xbdd5ded96b68c732, 0x9e43ee5a72786677, 0xe0e7619e24d85128, 0x3ce3705ced4fc276, 0xe7533d31893ddbd6, 0x67b3e8dd35cdc859, 0xec858051b6ef936d, 0xd5f7e9f445812aa3, 0x4bcbfa73f9aea040, 0x0abe5c5a6bc343f4, 0x7c0d8de479024d31⟩),
  (⟨0x38288d31380a9ad8, 0xaf9d97460378bd3c, 0x9dbc75b9c819429a, 0xd46fa309fd49dad3, 0x7b436afbf35dc4c1, 0x9de7556dd3e59df6, 0xceaf28c8737ca028, 0xd837b3d9ccaf0090, 0x5b11d5a8c57c44aa, 0xddd43228d7b33570, 0x57a07431812a3ffa, 0x487558dd871170ee, 0x5f77869e539cbc85, 0xb9e89305f6b754c6, 0x8ba4f9fbe4e1ae63, 0x76ef316f04153145⟩, ⟨0xc49dff996e1909bf, 0xae6416b1e707d43f, 0xadf3f9f93c268f87, 0xe69cbd8f49b67afc, 0xd3e9f2e4e29ac0cf, 0x5eb6ab98f46a6425, 0x613326dfdf1e16c2, 0x8abada8fb1e1464f, 0xf2a2bd227faeef7a, 0x7f1d56fb2843bb0f, 0x41d54936181de2e3, 0x008ec5cc9f9d7dba, 0x92af8b0df750c63c, 0x3511cf8cee15f03a, 0x8d02f2da8c788da1, 0xda4fcb78f612cef9⟩),
  (⟨0xe63014c7bceefaf9, 0x31c7b3350f26f9f8, 0x6cc945913d98678e, 0xc5ef07a3a4a7b246, 0xa77053dd9cec5fb0, 0x18dfa627d01d832d, 0xa67aab5855dd6bcd, 0x7747e4dbf7922049, 0x1e100ba7a24d1fb3, 0xa8c323f9dbba0002, 0x8e9f711408bd74a3, 0xef349de952c6e0df, 0x838a41d31875b6c6, 0xf43e04a07b6b372d, 0xb58dfbf56e79bfbd, 0xe120c86a08110fbf⟩, ⟨0xf073bffaf051091c, 0x2aae4f5841e01ac0, 0xd27ff3884b83021c, 0xce5f22010215aa1e, 0x07c8eb0f00adc62b, 0xfc64ba212c28bea0, 0x405e700d2c635d3c, 0xee9b2389c76da0d2, 0x992358dff5eeaa2c, 0xe31bb3f840d77b3d, 0x8f56581bf550d5a6, 0x7244c8cc4aea1a65, 0x059e57df9c5b1a28, 0x2cd19c3e43725bac, 0x0a6ae1b28c4adac7, 0x7b99756ece63ee7e⟩)
]

private def katFinalEmpty : State :=
  ⟨0xf073bffaf051091c, 0x2aae4f5841e01ac0, 0xd27ff3884b83021c, 0xce5f22010215aa1e,
   0x07c8eb0f00adc62b, 0xfc64ba212c28bea0, 0x405e700d2c635d3c, 0xee9b2389c76da0d2,
   0x992358dff5eeaa2c, 0xe31bb3f840d77b3d, 0x8f56581bf550d5a6, 0x7244c8cc4aea1a65,
   0x059e57df9c5b1a28, 0x2cd19c3e43725bac, 0x0a6ae1b28c4adac7, 0x7b99756ece63ee7e⟩

private def katBlockAbc : Block :=
  ⟨0x0000000000636261, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def katTraceAbc : List (State × State) := [
  (⟨0xf0c9aa0f86491dea, 0x63b7dedf4a4e5ad3, 0xbe50eb454e0a93d7, 0x949804b0483ead14, 0xb7defc3d0277e11f, 0xed49c30cd311d50e, 0xa056671704b00d71, 0x75e6432fc4661b06, 0xee5e0f39647a9fff, 0x7bee264bf3cdadfe, 0xb2752dadd66bd8f9, 0xa99463cb37905929, 0x7772fc2886a76c5f, 0x254ef880a19a8726, 0x789d43381c47f584, 0xa25ef57d7da312ee⟩, ⟨0x86b7c1568029bb79, 0xc12cbcc809ff59f3, 0xc6a5214cc0eaca8e, 0x0c87cd524c14cc5d, 0x44ee6039bd86a9f7, 0xa447c850aa694a7e, 0xde080f1bb1c0f84b, 0x595cb8a9a1aca66c, 0xbec3ae837eac4887, 0x6267fc79df9d6ad1, 0xfa87b01273fa6dbe, 0x521a715c63e08d8a, 0xe02d0975b8d37a83, 0x1c7b754f08b7d193, 0x8f885a76b6e578fe, 0x2318a24e2140fc64⟩),
  (⟨0x7d7ebc91065eb487, 0x2985dbd3b522b163, 0x83dcc7c95110e507, 0xd5f7d943ae7a12d4, 0xa2a2bb290a6fa0ac, 0x48daa2180cca574f, 0x25804d5986d6e07f, 0x47dc958f84e67b9c, 0xe089c6944d999f41, 0x607c07b706df2755, 0x4defb1cc1d0e5211, 0x53fd198002cb9dc5, 0x9c62f81da3622dd5, 0x4134955aae31cc2d, 0x8f1947927dee7a35, 0x3561197657eee886⟩, ⟨0x53281e83806010f2, 0x3594b403f81b4393, 0x8cd63c7462de0dff, 0x85f693f3da53f974, 0xbaabdbb2f386d9ae, 0xca5425aec65a10a8, 0xc6a22e2ff0f7aa48, 0xc6a56a51cb89c595, 0x224e6a3369224f96, 0x500e125e58a92923, 0xe9e4ad0d0e1a0d48, 0x85df9dc143c59a74, 0x92a3aaaa6d952b7f, 0xc5fdf71090fae853, 0x2a8a40f15a462dd0, 0x572d17effdd37358⟩),
  (⟨0x224d9730ddde8c9b, 0xe430476788c41ef0, 0x4f163fda2e4243bf, 0x41dd8960f0de029d, 0x1161e9566cec8636, 0x956fe864884ac584, 0x4dfeb83fd06a086b, 0x78c811fddf5c5824, 0x1cc968515f81e2e0, 0xaef099868dce0a96, 0x5d62892a32598f4d, 0xc92583e5a4ae6f86, 0xdc073c3e56ef42ae, 0x3052cabffb0fb2d1, 0x69ea4685aa4d57b0, 0xeb3719d34531eb68⟩, ⟨0x60ed96aa7ad41725, 0xe46a743c71800b9d, 0x1a04b543a01f156b, 0xa2f8716e775c4877, 0xda0a61bcde4267ea, 0xb1dd230754d7bdee, 0x25a1422779e06d14, 0xe6823ae4c3ff58a5, 0xa1677e19f37fd5da, 0x22bdce6976b08c51, 0xf1de8696bec11bf1, 0xa0ebd586a4a1d2c8, 0xc804ebab11c99fa9, 0x8e0cec959c715793, 0x7c45557fae0d4d89, 0x716343f52fdd265e⟩),
  (⟨0x6b864497a655fb47, 0xc1fd6110ffa75065, 0x817908f78a142cfa, 0xce1577a72bc1ce7b, 0xc4b99c558f3684e9, 0x065b83216e96ed93, 0xf2d93929736e5b04, 0x2795f81cfb8f7633, 0xd2d2821a8aa43e4c, 0xa898085d8e04f013, 0x38bf8d18c9a387f9, 0xd750375d8da19646, 0xe88b2359a43154a6, 0x2bb39bdbff08e7ec, 0x8eee368bc701c9f4, 0x21ddda93f0e5d3d8⟩, ⟨0xbb2a77d3a8382351, 0x45eb47971f23b103, 0x98be297f6e45c684, 0xa36077dee3370b89, 0x8a03c4cb7e97590a, 0x24192e49ebf54ea0, 0x4f82c9401cb32d7a, 0x8ccd013726420dc4, 0xa9c9a8f17b1fc614, 0x55908187977514a0, 0x5b44273e66b19d27, 0xb6d5c9fca2579327, 0x086092cfb858437e, 0x5c4be2156dbeecf9, 0x2efede99ed4eff16, 0x3e7b5f234cd1f804⟩),
  (⟨0x3e5bab618a5fbc72, 0x9be6aa793ad3a7c9, 0xc5252a4d03f65b2f, 0x1fe21186bd238be3, 0x475dcc427f3fcd87, 0xbb2d4d7552ba222d, 0xcdcfc26e59d1d349, 0x8bc33bc025ae3c8e, 0x5a8388e35cb33b75, 0xec74922286e7b930, 0x3a03d6ba54158e95, 0xaa550590a17d6cd1, 0x1222a0cc9444c711, 0x303dfd40b9230c9c, 0x7709a29326a5c548, 0xadd65a4af0cfb375⟩, ⟨0xc79c15b3d423b099, 0x2da2224e8da97556, 0x77d2b26df1c45c55, 0x8934eb09a3456052, 0x0f6d9eeed157da2a, 0x6fe66467af88c0a9, 0x4eb0b76284c7aafb, 0x299c8e725d954697, 0xb2240b59e6d567d3, 0x2643c2370e49ebfd, 0x79e02eef20cdb1ae, 0x64b3eed7bb602f39, 0xb97d2d439e4df63d, 0xc718e755294c9111, 0x1f0893f2772bb373, 0x1205ea4a7859807d⟩),
  (⟨0xf4e55384dc924147, 0xf015d00b613578c6, 0x648495058cae3d2f, 0x54567270ac75c4ea, 0xb7b58d9367a4043d, 0x02ca058bf3799684, 0xb9668b8ebf3fa717, 0x292f756a3507a223, 0xc601582b84c4b49a, 0x53e84b90ddbf8985, 0x42b26ef24a2100f5, 0x35134241b118cf10, 0xd8a6cfd32f7ab2e6, 0x1925e46b74e53ba5, 0xc70d65404fc75525, 0x57dc2cd554e40ca1⟩, ⟨0xe58f97d6385baee4, 0x7640aa9764da137a, 0xdeb4c7c23efe287e, 0x70f6f41c8783c9f6, 0x7127cd48c76a7708, 0x9e472af0be3db3f6, 0x0f244c62ddf71788, 0x219828aa83880842, 0x41cca9073c8c4d0d, 0x5c7912bc10df3b4b, 0xa2c3abbd37510ee2, 0xcb5668cc2a9f7859, 0x8733794f07ac1500, 0xc67a6be42335aa6f, 0xacb22b28681e4c82, 0xdb2161604cbc9828⟩),
  (⟨0xd0d5bb6a10dae2b5, 0xf5d2174aff6cf2cd, 0x39337b3da7e963ab, 0x588d5ef9a0a6492f, 0x860aa9f111072cea, 0x90ee681d04ce182a, 0x7e1ec202f5042fa8, 0x04d72048395b53ff, 0x391b02b399972abc, 0xa93d75cc5e322748, 0x74550619f0763471, 0x4795d2168937df08, 0xfee428bf8b86c15e, 0x4ca1f5f07a552d91, 0x5ca64dd877b9e682, 0x34881f3a14e9e908⟩, ⟨0x6e2d286eeadedc81, 0xbcf02c0787e86358, 0x57d56a56dd015edf, 0x55d899d40a5d0d0a, 0x819415b56220c459, 0xb63c479a6a769f02, 0x258e55e0ec1f362a, 0x3a3b4ec60e19dfdc, 0x04d769b3fcb048db, 0xb78a9a33e9bff4dd, 0x5777272ae1e930c0, 0x5a387849e578dbf6, 0x92aac307cf2c0afc, 0x30aaccc4f06dafaa, 0x483893cc094f8863, 0xe03c6cc89c26bf92⟩),
  (⟨0x2c42e52d8c060ff2, 0xa357b3b1736ec0a1, 0xd916516a31320b04, 0x41d37d7ecbfc6541, 0x8ffac8c5ec5cb0e6, 0x1355530d9510b6da, 0x56af9e7816abf9be, 0x1c460b4a606cc880, 0x7b7cc36bc928376b, 0x3981e9894b87e52a, 0x70e55e0e63448924, 0xbf9c914183b31c1b, 0xf2d1af914f0bf16d, 0x7fc4a1651e4130e8, 0x58ff19794c000469, 0xe113c5832e0abbd3⟩, ⟨0xffc83ece76024d01, 0x1be7bffb8c5cc5f9, 0xa35a18cbac4c65b7, 0xb7c2c7e6d88c285f, 0x81937da314a50838, 0xe1179523a2541963, 0x3a1fad7106232b8f, 0x1c7ede92ab8b9c46, 0xa3c2d35e4f685c10, 0xa53d3f73aa619624, 0x30bbcc0285a22f65, 0xbcefbb6a81539e5d, 0x3841def6f4c9848a, 0x98662c85fba726d4, 0x7762439bd5a851bd, 0xb0b9f0d443d1a889⟩),
  (⟨0xa9126c152d800655, 0xac1632ba715ebf08, 0x7c1849df4e91206f, 0x94aaf312690f9253, 0x4165a65ac9e3c45b, 0xdfe2d8cd3101f453, 0x41aa56fe49862d7f, 0x13e3a2c50cfad099, 0x87047c8ec6295331, 0x40e7b1fdda2d2585, 0x3e4ba8ddb8e29996, 0x49989dfa62e90301, 0x64d2d77cbda6949a, 0xc6927901cb3215c7, 0xa5c81bdf8924e48a, 0xc4fe53007c9d0df7⟩, ⟨0x753a70a1e8faeadd, 0x6b0d43ca2c25d629, 0xf8343ba8b94f8c0b, 0xbc7d062b0db5cf35, 0x58540ee1b1aebc47, 0x63c5b9b80d294cb9, 0x490870ecad27debd, 0xb2a90ddf667287fe, 0x316cc9ebeefad8fc, 0x4a466bcd021526a4, 0x5da7f7638cec5669, 0xd9c8826727d306fc, 0x88ed6c4f3bd7a537, 0x19ae688ddf67f026, 0x4d8707aab40f7e6d, 0xfd3f572687fea4f1⟩),
  (⟨0xc0df0f0e596ec5a9, 0x87ca07d5e3d64cb6, 0xd11bc20e8ef44efc, 0x0df3ea89aaa44e12, 0xb4014455ff7c2ca0, 0x65bf544e084bb313, 0x3478342ab05ecf87, 0x88274463ca98e874, 0xa9502da0417b08d5, 0x0a28a074aea2f05d, 0x15e30f6c705383f7, 0xdade744ed33782e5, 0xd66561a10d1d1c0d, 0xd9b961e2d51134aa, 0xe5c30363d6ab824f, 0x0d3efe25194b38bd⟩, ⟨0xe630c747ccd59c4f, 0xbc713d41127571ca, 0x46db183025025078, 0x6727e81260610140, 0x2d04185eac2a8cba, 0x5f311b88904056ec, 0x40bd313009201aab, 0x0099d4f82a2a1eab, 0x6dd4fbc1de60165d, 0xb3b0b51de3c86270, 0x900aee2f233b08e5, 0xa07199d87ad058d8, 0x2c6b25593d717852, 0x37e8ca471beaa5f8, 0x2cfc1bac10ef4457, 0x01369ec18746e775⟩),
  (⟨0xfdd2c6435d5a301b, 0x6e446afbc3efad36, 0x46d963ee934efeea, 0x5523c5b930d1aeb6, 0x2ca29c4d619bafa1, 0xfcd5d76a6de20047, 0x8b7f1e6cfc2a0039, 0xadbdc7977150b805, 0x7ccca8ba533b7361, 0xacc8f98717c8e4a3, 0x7afe95b81b3993db, 0x3bbceb651eeed2c9, 0xcae4b9c0357b6205, 0x3fb8d71b07b5efa5, 0xac2678144c9a382a, 0x8d7d58ee3d275626⟩, ⟨0xe801f73b9768c760, 0x35c6d22320be511d, 0x306f27584f65495e, 0xb51776adf569a77b, 0xf4f1be86690b3c34, 0x3cc88735d1475e4b, 0x5dac67921ff76949, 0x1cdb9d31ad70cc4e, 0x35ba354a9c7df448, 0x4929cbe45679d73e, 0x733d1a17248f39db, 0x92d57b736f5f170a, 0x61b5c0a41d491399, 0xb5c333457e12844a, 0xbd696be010d0d889, 0x02231e1a917fe0bd⟩),
  (⟨0xac495068076fe1c4, 0xf3ae6a427a75e234, 0x83933b99d54089ee, 0x31db95ba436e4db7, 0x5198d8d539a3fbce, 0xb8eacc53aead98b1, 0x55b2599798b3a4a1, 0xb20b2179d2dcd8c6, 0xe799f6cc9a2a23d7, 0x5d6a76c05f26fe94, 0x5fae8064a9ba0517, 0x06ed116649fdb58d, 0x94a2b1744065ba29, 0x88297fb94160bd39, 0x6ce4fc1f51b7e632, 0x4072027e06ce90be⟩, ⟨0x12ef8a641ec4f6d6, 0xbced5de977c9faf5, 0x733ca476c5148639, 0x97df596b0610f6fc, 0xf42c16519ad5afa7, 0xaa5ac1888e10467e, 0x217d930aa51787f3, 0x906a6ff19e573942, 0x75ab709bd3dcbf24, 0xee7ce1f345947aa4, 0xf8960d6c2faf5f5e, 0xe332538a36b6d246, 0x885bef040ef6aa0b, 0xa4939a417bfb78a3, 0x646cbb7af6dce980, 0xe813a23c60af3b82⟩)
]

private def katFinalAbc : State :=
  ⟨0x12ef8a641ec4f6d6, 0xbced5de977c9faf5, 0x733ca476c5148639, 0x97df596b0610f6fc,
   0xf42c16519ad5afa7, 0xaa5ac1888e10467e, 0x217d930aa51787f3, 0x906a6ff19e573942,
   0x75ab709bd3dcbf24, 0xee7ce1f345947aa4, 0xf8960d6c2faf5f5e, 0xe332538a36b6d246,
   0x885bef040ef6aa0b, 0xa4939a417bfb78a3, 0x646cbb7af6dce980, 0xe813a23c60af3b82⟩

section KatProofs
set_option maxRecDepth 8192

theorem kat_empty : hash ByteArray.empty = katDigestEmpty := by
  unfold hash hashWithInit hashBlocksFrom
  have h0 : ByteArray.empty.size = 0 := rfl
  simp only [h0, ↓reduceIte]
  exact compress_of_trace initState512Plain Block.zero 0 0 true
    katTraceEmpty katFinalEmpty katDigestEmpty (by decide) (by decide)

theorem kat_empty_hex :
    (hash ByteArray.empty).toHex =
      String.ofList
        "786a02f742015903c6c6fd852552d272912f4740e15847618a86e217f71f5419d25e1031afee585313896444934eb04b903a685b1448b755d56f701afe9be2ce".toList := by
  rw [kat_empty]
  unfold Digest64.toHex
  congr 1

/-- Pure byte literal for `"abc"` so kernel `decide` avoids `@[extern]` `String.toUTF8`. -/
def katBytesAbc : ByteArray := ByteArray.mk #[0x61, 0x62, 0x63]

theorem kat_abc : hash katBytesAbc = katDigestAbc :=
  hashWithInit_singleBlock_of_trace initState512Plain katBytesAbc katBlockAbc
    katTraceAbc katFinalAbc katDigestAbc (by decide) (by decide) (by decide) (by decide) (by decide)

theorem kat_abc_hex :
    (hash katBytesAbc).toHex =
      String.ofList
        "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923".toList := by
  rw [kat_abc]
  unfold Digest64.toHex
  congr 1

end KatProofs


/-! ## Keyed RFC 7693 `BLAKE2b-512` KAT Proofs (64-byte key `0x00..0x3f`) -/

/-- Pure byte literal for the 64-byte test key `[0x00, 0x01, ..., 0x3f]`. -/
def katKey64 : ByteArray := ByteArray.mk #[0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f, 0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x3b, 0x3c, 0x3d, 0x3e, 0x3f]

private def katKey64Block : Block := ⟨0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x1716151413121110, 0x1f1e1d1c1b1a1918, 0x2726252423222120, 0x2f2e2d2c2b2a2928, 0x3736353433323130, 0x3f3e3d3c3b3a3938, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000⟩

/-- `BLAKE2b-512(key=0x00..0x3f, msg="")`. -/
def katDigestKeyedEmpty : Digest64 := ⟨0x8e86b10077b6eb10, 0x9046cf7a981744fb, 0xc290a5b72f979dae, 0x8647aa9a797128f0, 0x98ebf4f0e896e9b5, 0x2f2df405b014c21f, 0xdf531639993423f4, 0x6815c53fc1cbef7a⟩

/-- `BLAKE2b-512(key=0x00..0x3f, msg="abc")`. -/
def katDigestKeyedAbc : Digest64 := ⟨0x11a313dfdec3bb06, 0x88751b2555864939, 0x2d1b07aa5abbd3cc, 0x9e579540a0e0d844, 0x431f94cffdfb90d5, 0x7a4e6223e65cce70, 0xdadc09817a3ed376, 0x51fa8e8f2fd7579b⟩

private def katKeyedEmptyFinal : State := ⟨0x8b32a67b14bdf10d, 0x38c4ceb4a2f073d0, 0x997c1099be5c0eda, 0xf082ab50dd1499b7, 0xf66d12f48baec79a, 0xef2f48a9acf8d930, 0x3a169ddebccaad4d, 0xf3953ab7b566553d, 0x6fbdf11c91b69355, 0x13e5af4bbe2d9010, 0x6782465c6f5f6b5f, 0xd38af4f0fb7887b6, 0x3f88b47bcedeacfe, 0x5b07d42037d27730, 0xfac6524cdebf33d2, 0xc060329167d39b3e⟩

private def katKeyedEmptyTrace : List (State × State) :=
[
  (⟨0xfce69820f2d7e54c, 0xfb29447a67d3b4d2, 0x6ab848ba7e813e78, 0x54f62acbc45ac7a3, 0x51324affb424aa90, 0xf51fe27e1dfc14d3, 0x0eaba7be119fa97b, 0x0822ecc94f3e3b75, 0x032368569e359a63, 0x94080a0787607d39, 0x3f24fa943e91ea27, 0x5941806344cc196b, 0x8ad8f2a6176861c7, 0xf07b130c0c0f9155, 0xea6f72fedc981de5, 0xfd3de2458228a7dc⟩, ⟨0x239e4cc6508e236f, 0x51665f02708bb223, 0x5ed6bd50c47d405c, 0x2957743555b2949a, 0x9f63f3c865737808, 0x7883b736c2d197cd, 0x67111b45bef2f08c, 0x80b8ef7300078341, 0x2ba7f07576be07cf, 0xcc9f078def8a9e63, 0x8dd609bc5ed2e2b6, 0x7419ff6b28612b90, 0xacbd3f7d6088f387, 0x66d39f6655e846dd, 0x93af8db01be319f5, 0xbbb5b16511055fb5⟩),
  (⟨0xd2020b2c08ac48fa, 0x90e58f060c01d855, 0xafaf28d7fb99ccf3, 0xe2c3b514ea94f345, 0x6f8b2ed831e686ac, 0xa6e336cd3f37664b, 0x53f274a99d98f34c, 0xb639e4dcac52a769, 0x393a5df14a59eed5, 0x4ca4c8ce2a19de60, 0xc03e6a15b6e5e5ad, 0xda61ee563781f98e, 0x3709048b63dc6713, 0x7c6e9372a2cb9bc2, 0x99d5373c01caadd1, 0x2188a67cfd7afb31⟩, ⟨0xde9cbcce898917af, 0xc4eaa8c2109d7e3a, 0x58523d793ed00163, 0xc51d5831fbb90aa4, 0x362ee5e8028553cb, 0x700ae6aed71140f4, 0xb4a45e928e4ee533, 0xda5ab31adac3ce7a, 0xde07ab0536c8b4f2, 0xbf955b0899bbe796, 0x6eac1e9e5d13ff18, 0x1ba4a5b317c9d210, 0x72020baa0370cc4a, 0x9fa55d75d2e72757, 0x2c81837256f9e311, 0xfed6710bffb22ff2⟩),
  (⟨0x2bd9681234c64919, 0x59f503f9bec5ecc0, 0x4ae74cf604b100b1, 0x5afa38ebffac5ec1, 0xb50c670d8806db04, 0x5cba1f746933c744, 0x3ffb0219ee8f0525, 0xa4f04496dca0dff5, 0x4d8bf6dd6cb4b01d, 0x33a4603ee08ccf30, 0x6851efa50e125d71, 0x69fa0fd4477fea59, 0xe005a4a7cf22520f, 0x3ec56cbc9b801595, 0x4af4e457a0591414, 0x24867334ce079e02⟩, ⟨0xa428ef67935b8130, 0xf4b91cb2b80c1b7b, 0x63b143458fdde188, 0xb0bea00c2dbe7898, 0x4ea9ff14976bbf32, 0x548e2475dc03c344, 0x149f31e8b14d1b4c, 0x7a31012b4ba89c7a, 0x1895e7e5cd93f09f, 0x5ec52564c95cc22a, 0x31d275da1b609171, 0x0e3b5cbae4cc52e8, 0x9cf3f3f44440e107, 0x43fde4bd4f0e9e0d, 0x033697548ddd774c, 0x7582f7d561383f4e⟩),
  (⟨0x4f89052ce4811185, 0x6e31d2bb1cdf4c07, 0x02b91d18965b96fb, 0xbc25519424ed5121, 0x33ae6e70c8af094a, 0x86aaf47fa5fbfe85, 0xf246d056f0f1f61f, 0x7ed7379ad708328b, 0x04a0ee4c1a28134e, 0x35eb1d55b056b46a, 0x734bcfc12d486128, 0x2e5e2b91c002254a, 0xc9c96dc89db14a63, 0xf6fe8e16bb613747, 0x7481ce4e9680ed3d, 0x07c3a47a7bc87b80⟩, ⟨0x4e75abd40a9f75fc, 0x0fbc2f6027985544, 0x28f60329e683a355, 0xf79fbe87975736ee, 0xdccf3f5bf9862475, 0x22596aa061fd9094, 0x789f5129f4475982, 0xf840961c0b84e8eb, 0x8519cf405739c3da, 0xe9ac612f5579ceb9, 0x38d9d28f0920ebf8, 0xbc5af7b514bf4537, 0xe8b2aaf60e4d61f7, 0x54940312dec8b8cb, 0x38a48c8309d10c05, 0xdf46a832f14ee016⟩),
  (⟨0xe86cc587551d3853, 0x4c8467dadc6ca322, 0x5759ecf08b848784, 0xd289789b503db827, 0x7e72f330298800d3, 0x2da6b9ed6e224cb0, 0x119db346198f0a34, 0x6c1ab6d0c3b6745b, 0x0918accb59319c8b, 0xbad13f875b637cb2, 0x7f4687c77642dd67, 0x54a4789fccbaa263, 0x7995e2043e0196eb, 0x671c268cd011e9bb, 0x6260b355ed120b8b, 0x44b6811b8754609b⟩, ⟨0xefb8f36ee31e40b1, 0x5bb3ce51f902c843, 0x599a382d1234dc44, 0xc5d3403282c9e256, 0xb676c4ebd4c6b2a6, 0x900cffb996167e6e, 0x5f2fef2fd2b0c1a3, 0x467a44a2f88b0b66, 0x7dd27d66f3822a86, 0x0e83d53f07894917, 0x82911932dfdf8d91, 0x520644a6ea5f7a3c, 0x31679049f5ecdeb5, 0x223d0be6fc998f82, 0xd9e4bc1e99ab90b3, 0xbedeabd316f6b1bb⟩),
  (⟨0x1f7ad8796393d712, 0x6826a21d1c7d937f, 0x64afd8c0dab0477b, 0xa50dc6eb69531338, 0x4a2ce72035994bea, 0x5ba5749671c6ea73, 0xe67bdc69dcc0e40e, 0x048a9b4fca7712cd, 0x4723789a8250775e, 0xe8fd249662d16ea7, 0xd7e2426b1ca8da93, 0xfbe7695e37df8502, 0x8a35206102abefb1, 0x9ba656f45a7e1cb7, 0xd7051ae3d694bc84, 0x3c3ec8af9aecdbc0⟩, ⟨0x89c5ce95cf8c296f, 0x32d393c420b795d0, 0x04c303539b4c3006, 0x84a42c3a1d14cce3, 0xa6590853ef5a409a, 0x5232768ec83d43d2, 0x69d0cc0f9ae3e7ca, 0x85ae68ec997ba359, 0x595fbb34ba990412, 0xd577f50b84b344f4, 0xce666726b311e723, 0x412cccd30c654806, 0x0e720400ccb02762, 0x12e2fb9a45ac69d0, 0x6d17fbc6f8943459, 0x93f3eb55f7f051f4⟩),
  (⟨0xbee36583d9115f47, 0x2b868238ecf4eb6d, 0xe48fd2581076b7fc, 0xbcb337359b982893, 0x0de568719ddce4dc, 0x080ce907d83526f2, 0xab3f6c5ee4431f2c, 0xc78cb90eced08a1e, 0x5964d55521eebe78, 0x93741e5a14ec9bba, 0x2063b4dba8672fba, 0xe8fc206da68dd238, 0x8daeccb528e8e77d, 0x07a99dd409426a02, 0x83592a2bf1d113f2, 0x798c92f1f79d3913⟩, ⟨0xe20c5b38251cc1f5, 0xd0f8dea66115d1a3, 0x3691d563d79db62d, 0x3d4e39f936c99432, 0x1ec55160f68cad1a, 0x6025bd18e8dd0635, 0xef0ec844d2c5bc75, 0x46add5d45cb664a3, 0xd009de02cb1f5152, 0x7dd732e18612d04e, 0x64c514e041f4829e, 0x5459f99c28f3a2f8, 0x3edafc7a0212e147, 0xa09fe094fd7b7c28, 0x21bef5ea27647f08, 0x008ba1d9e5129166⟩),
  (⟨0xa6e0dc901be69b0e, 0x7b6b61918d4a13ce, 0x0c053fd378584a3e, 0xd66eb8c2fe4a057d, 0x277808a2b87fc7ba, 0x55805782d6c4c9f0, 0x863c6d2574cd5365, 0x36c927ae96c2fb26, 0xb5b32ba65c02c822, 0x21cea357637f6646, 0x1448a38c788c6726, 0x2830180e04ce8e03, 0xcbedbf5b52d825ed, 0x2ba1033d0ca95d89, 0x227c810232797c46, 0x884d9de638495ddb⟩, ⟨0xbe3f75af85f797f0, 0xfe7a7ed9e871520e, 0x2adc6445eeb0b3e7, 0x957751b3d329d868, 0x59fd9e2909feb296, 0x5d4a38834f0305fc, 0x929d06b9902fd722, 0x40d5531bdcf31326, 0x90bd6e02421ab4c0, 0xac84b42e8db2a36a, 0xa50f132dc2a18a34, 0x9ce209a20b20222a, 0x23e2aeb53c07223b, 0xd758296e7ca887df, 0x8f136ed5f3b2e5a9, 0x6b299ba3a6522635⟩),
  (⟨0xa1a238e2d482225d, 0xa80919026320df5f, 0x00f104bc96821886, 0x459a66c6aea632ab, 0x0fff9396028be456, 0xeb142cf995176c18, 0xd6aee7a3475e8e46, 0xb69b338d2b3e56d5, 0x55d1261d101c548c, 0x39ce77d9e1273159, 0x4f0e0f715f283346, 0xb30a25346e186d77, 0xc5e45e8d616fb813, 0x416ce3d5c6d7efbc, 0x1cac8da36a1ca4e8, 0x00db50d6ac7d18dd⟩, ⟨0x25d0c3f063368003, 0xe83c178a99d6ef4b, 0x1a6e4463657b0b36, 0x5c1535a3df149551, 0x41cd79cb643ed4a2, 0x97f19d634cc96faa, 0x0a778f7ebf5b4c8e, 0x42122f323c835854, 0x0da4ce706bcfdd99, 0xf7abb2feb0a73f79, 0xc9fc864e40ee57ab, 0x2f7e1e17ebb0ee29, 0xb163232cc23c228a, 0xadb61073d3bce28d, 0xe2ae873b864a9621, 0xb509e0345558ef5b⟩),
  (⟨0x70dce522fdc4d0db, 0x32df97cd43b495a7, 0xbefba50cb44517a4, 0x4a8b4aefb6e35c14, 0x262450cdedce989e, 0xab15950260148fa9, 0x24ed76ee9490ebce, 0x3e3db4c2642025c2, 0xe13aba35d5da2769, 0x5e01773a09f85246, 0x31d7e5cd6b4a209f, 0x7139718057072ede, 0xce4c7595930d2b39, 0x313907c32bb56e2f, 0x818158a1a3d132cf, 0xcdc239725319aedf⟩, ⟨0x8adeda10eafa8ba5, 0x700ed15447b2a3d9, 0x8514caaf6cc59be5, 0x61439d04ee216fc8, 0xf776bf30219a9ccf, 0xcececf59b1c917c2, 0x1a712b16099954b7, 0x18df87439e013eb7, 0xe4d29065f646da3c, 0x1236a3db56a03471, 0x098b384755c5a0c0, 0x957957136ba1883f, 0xd8f73b467b18de33, 0xeacd9ddef2fe41ab, 0xacd466235b791f0f, 0xc8f2841e144b3cca⟩),
  (⟨0x024d9bff2ed9cfe2, 0x8c5d22bc8ca76b67, 0x9d2385ecb71927ad, 0x3cf2ad11414c5462, 0x5b401d834126c7a5, 0x86ddd9a942ca2b04, 0x0147360173e02c45, 0x0b85887ceaf94be7, 0xc443fe6fb4abfeb4, 0x5425a30ac59a9026, 0x27eaa6d64b9dfaeb, 0xc999d26633c19e88, 0x6ae176c26cb87f75, 0x437b722eafbc3399, 0x5b675fdb8b5fdd61, 0x890097ed4e7438e7⟩, ⟨0x8d21aa89915578ef, 0x748599f29f14d914, 0x2fda2b4419c874de, 0x6f159a9a94ed0ed0, 0x5c263559ed2b1fc8, 0x03365e5957c6214e, 0x9741259c257e087b, 0xbb74f850f8fcd8be, 0xda8b60f20bc86d15, 0xf8f1caaae4ec7d2d, 0x026d1bcdb4526eae, 0x2d41d3fa8c324555, 0xf76818ba712b7851, 0x089922746b49f21a, 0x9b9f66395bfc57b8, 0x9aaab2f66888917e⟩),
  (⟨0xbc7386998ff51a7b, 0x407f9cd8aae735ae, 0x6fc94dd0a5a9b08e, 0x107e94c998ced482, 0x28e4a60d02068f18, 0xaf9b30ccc09bc5c3, 0x8ba75da43cd75b02, 0x53fd194592726b49, 0xc759f5b09077c648, 0x7650e70ef0a7f8cd, 0xed7e522278089eb4, 0x0743400b1e8b8e60, 0xdd22b3d8667f91da, 0x0aaa32cb75403c9c, 0x86570b736731f92d, 0xf49ff51fe23928ee⟩, ⟨0x8b32a67b14bdf10d, 0x38c4ceb4a2f073d0, 0x997c1099be5c0eda, 0xf082ab50dd1499b7, 0xf66d12f48baec79a, 0xef2f48a9acf8d930, 0x3a169ddebccaad4d, 0xf3953ab7b566553d, 0x6fbdf11c91b69355, 0x13e5af4bbe2d9010, 0x6782465c6f5f6b5f, 0xd38af4f0fb7887b6, 0x3f88b47bcedeacfe, 0x5b07d42037d27730, 0xfac6524cdebf33d2, 0xc060329167d39b3e⟩)
]

private def katKeyedAbcMid : Digest64 := ⟨0xff3e48ac606d2724, 0x2b6d0f03be548f10, 0xff2d7f8bccfba4b8, 0x72deac9005e263eb, 0xe6d620e38bba2bf1, 0x33164736804d08f5, 0xdbf004f0c01f6df4, 0xbc02b6384c348cde⟩

private def katKeyedAbcMidFinal : State := ⟨0x61583f17f6eeb0de, 0x6d4a906972cf180b, 0xccfc325dad2b7c13, 0xf615a222cdf72f91, 0xe3a82664afcdf619, 0x1ca1ece5f9fe9da5, 0x802b4a97fcdab01a, 0x2fbf59e0f1415a79, 0xf46f91dc643e1eb2, 0xfd4031ef48513020, 0x0fbfbea49f442080, 0x2184fb8897087a8b, 0x547054f889915f39, 0xb4b2c35f528df94f, 0x445897ccc7846085, 0xc85d22c1ae0bf7de⟩

private def katKeyedAbcMidTrace : List (State × State) :=
[
  (⟨0xfce69820f2d7e54c, 0xfb29447a67d3b4d2, 0x23e097aaf3a9fb3e, 0x54f62acbc45ac7a3, 0x51324affb424aa90, 0xf51fe27e1dfc14d3, 0x0accb7227842d04b, 0x0822ecc94f3e3b75, 0x032368569e359a63, 0x94080a0787607d39, 0xf4ff23aa97a79345, 0x5941806344cc196b, 0x8ad8f2a6176861c7, 0xf07b130c0c0f9155, 0xd0d6c459fc776f32, 0xfd3de2458228a7dc⟩, ⟨0x113f4711f6370dda, 0xc1e8e9f6ece8a4c8, 0xbc0e32ce6ce52ae8, 0x21acd1149aed697d, 0x16f72fc9d031db29, 0x0787928649aa6d20, 0x8a80eb13dbef3382, 0x3f2d5afa4c542c9b, 0x0f9c03270fd6e278, 0xf0ffccadca751ade, 0x1cfb0531c1b6252b, 0xfeb29bd3e125866a, 0xadf236960d2c63c5, 0xbd90f2e99528b09d, 0xd8efa5a4cc15ec13, 0x950083c41ad2f90c⟩),
  (⟨0xd33063a7de0b0d48, 0xc199a85b7477f866, 0x407e110d85311725, 0xec2b110685c3d9e3, 0x1a38955cd2bcb5a3, 0x7390b7fab316c593, 0x519d1e807fac80f3, 0x4ceb66c47c8569ac, 0x27e5a6627efc7e94, 0x68cb5d474349a797, 0x51207c6b038af8c2, 0x726f1ca15512a64d, 0x4d051874e9615bcf, 0xab2e0d042bce3971, 0xaf63c4bfa3741b51, 0x762911b87e127019⟩, ⟨0xbdc373ef66cb7b77, 0x124becb53559433c, 0x93387b2cf1f780e2, 0xdbbb553f3158ebd2, 0x030f307e8cd0e0fa, 0x249f863e6a33d122, 0x8368830aa49ed717, 0x1407bebba5ac2f87, 0x4c93194367d0d11a, 0x868cfcacd4fc6a71, 0x75bb885fff867705, 0x214d4a44796fdc58, 0x90970c0ccd236260, 0xfa34b940c28cd7b0, 0xfce2fb65f6c0abaa, 0x42615ffad815452d⟩),
  (⟨0x876c25f6510386a5, 0x2dd87ebeb3d5bb29, 0x87755ca7a804734d, 0xadcaf31f311b1ddb, 0xf91d215f1d34a1ea, 0x779c6f649cd421cb, 0xf52efe9dfba37250, 0x787d296f1cd78f26, 0xba171127d3fd7ac1, 0x542931755f2cb52e, 0x500763612ee05834, 0x82394b93d47dc511, 0x2ec4b9d31be70146, 0x709a70d9bd507f0a, 0xa34bb075762c1129, 0x51dba2daad6b9cb9⟩, ⟨0x66b715424dcef6b1, 0x76f6bc5381336e7b, 0xcde03d6e2b9ceaf2, 0xb3070d1803331f5e, 0x46357167320ac361, 0x6cb583a541907920, 0xb9c9ac917f1c4068, 0x5ee956c17a16697d, 0xd0d5c66f9d779281, 0x47e26bc608c45fc9, 0x51f4be35ff3f72d1, 0xa17e3aee3ce3d68e, 0x4dd0a782fb84edd2, 0x597870a679cf6436, 0xbb558b64a3f40690, 0xc131260b218be31d⟩),
  (⟨0x67604d3d14a86257, 0xf8ccc5a82f3bf7e0, 0xaf3eeee232f9bc9d, 0xc565817a2739fd52, 0xd9510b519507866e, 0x4164ed5c87efd842, 0x3dbb2d22ee46e464, 0x0b68bbf8a324c05e, 0x179d0cff9317ac3a, 0xc6462d2905a40204, 0x39489273ff63e371, 0xb6c1405cf8621458, 0x063027f753a5b552, 0xda525cdda12d7489, 0xde06a673c3280e05, 0xb88099a7eabcf7f8⟩, ⟨0x4772be211e80165a, 0x145e5ce3bb8abf21, 0x7cd2d87e5e8f0888, 0xf2615f68baf34393, 0xfae32ad7cf673259, 0xdd9cd02c651895ae, 0xec85863c74373ba3, 0x30923e54c7df9a01, 0x0bb61c5101a3a46d, 0xaedb47f7190226ff, 0x3eaf5129092fd356, 0x58eafff248c62464, 0x87210f56ecddd80c, 0x9bab24bf32ec6510, 0x692b8d08d2adfa43, 0xc0500264027019db⟩),
  (⟨0xc91a30f3047110bb, 0xfc97c472e7b8a9e5, 0xea7e588da98113e1, 0xd951daa6a2ccf480, 0xf7706f8ee9c51450, 0xc6a594dfa155e014, 0x434ac46e95db1ecc, 0xe57245b8ab522481, 0x0406753167654d20, 0xff62e695b01a02bc, 0x634cddadea6b12e0, 0x44e71e354a5304ac, 0xf715c820a04cc105, 0xd76685b6dc955d3a, 0xed27dd0bf7f540c4, 0x6b5959f31ee9406f⟩, ⟨0xa31ce8b789eb8b45, 0xd13e2a430a774d37, 0xfeae41386cf1cc2e, 0x1489ae0a73d47143, 0x7cf994549c40c2e4, 0x635f66b5fce71ac0, 0x43cf2b55774306d7, 0x09fc734a93b40402, 0xf3795418ad36609d, 0x1ad58c9282082e29, 0x35e0a68227691c0e, 0x30bc34cb374207ed, 0x0df60ce123f7c280, 0x9ae2aa3e7590bcb1, 0xcb1944d0cf267113, 0x1764183358176d0d⟩),
  (⟨0x876a4c92f4a3e4ad, 0x4a54c237c56535b6, 0x89db09b02597a1e2, 0xcde9900ac9e0e82f, 0xb1246a0e04b29147, 0x3bf496e9a01ca43e, 0x6586eaf4d1926b03, 0xe3c31c20dcb2b10f, 0x88af8f75b93ccdd7, 0xc37ab77e5adace90, 0xf294ed6456a9f85c, 0x61a4df89c9670155, 0x7a6c9da3d12bce79, 0x59a50554e7a13454, 0x94a3a1cbaca6a70d, 0xd14992768842c002⟩, ⟨0x54bc14aa79a42e3d, 0x6c5a3a963579e9a8, 0x32fd795e5c348d22, 0xb7003fae6b5481ef, 0xeea54f4a03823036, 0x1a2f9d07a1b0a351, 0x9a608aa767cdff46, 0xb23b3d78a932d8b5, 0x1c42cd310d73566b, 0x5fb69f2c9077e76a, 0xe720c28a1119d59a, 0x032266528bfb192c, 0x9e636f402d1ea00c, 0xada7d7161ffb680f, 0x2700c23b1add71eb, 0xb4eb6b1c7ea34268⟩),
  (⟨0x69e2baa386d58284, 0xae505cf18b34d36a, 0x82c2a262244d3704, 0x479bd9494f4c01dd, 0x1bfe5813e3aa883e, 0x4dc7113b854fe688, 0x04bf04ee762186ee, 0x471930dd0d9390a1, 0xfaac058b2f51bef6, 0x3e5bf0da6ba7ce2d, 0xb73b1c2b5b5a69eb, 0x14b6ae90916b4e49, 0x8e3039da44dc5bd7, 0xe0d5539fa2ffb304, 0xf13a5c1d5fe1ce13, 0xc88a0e91e0e56bc6⟩, ⟨0xcd9ce40a846e7198, 0xcadfadb2041ca623, 0xd4a1201e173dca0a, 0x464d850dc0637b38, 0x46b0671a6442fe5a, 0x32932b7f1a9be9f9, 0x990581f58f68b806, 0x57b5ec40feab1938, 0xd875c1eaad1f7dc9, 0xc1eb603dbf4d8e30, 0x56e74054b7413aa8, 0x8df9397b73ce5d80, 0x08edba8b7ded6069, 0x4aaa47be54bf3e33, 0x16782b5ac10552c3, 0xafea225ee5c0f24b⟩),
  (⟨0x96de6d504a680f9f, 0x2fbb116b046fa383, 0xf430a647404168d4, 0xee321b052e9e2c00, 0xdd21ee469a7ab3db, 0x650100c3621310b0, 0xaea6a7384e464459, 0xfe0dcf053e2a70e2, 0x6c01d5082c8bc640, 0xc1897a9c1b755277, 0xa028a4bba9b3ff90, 0x4e166b18cb604609, 0xfe30038262cb56c8, 0xf25022f6e60c7274, 0xe19d939376943b9f, 0x8034d1da44c63c55⟩, ⟨0x306e659a67c067ad, 0xf9cd5197a9931da1, 0xf9e1c37b15edd9f8, 0xf8bdb71145d34770, 0x42ae0145e4f4e1c4, 0x3d1cf37bd17e14b1, 0xa2a12c61ff1d3c93, 0x858df555e3f9f8de, 0x92abe25095b3337d, 0x370498139bd22667, 0x60d4bceb65a6176e, 0x2515e5e0cc358aec, 0xa680c9b3e08389c2, 0x8e42618668b91583, 0xcabc52037c654624, 0x2d48a30d10b8ccf9⟩),
  (⟨0x1bbb7c853ebc70e7, 0x3b48928b2b5dd0d7, 0xb58aec6212472ae7, 0x3cb73e4f2d560ee5, 0x4c7375c7197e9ba8, 0x75614b63733080e8, 0x312a6a2f3527c503, 0x92ebf17a5183de6d, 0x57515a93326bbb92, 0x3eeee8c609d4def1, 0x617cea7f78b219c5, 0x7e107459284722a1, 0x254084df8fe6326e, 0xf44228e0b55a93f5, 0x9739dce4bccd4479, 0x1c8300c0b3f8854f⟩, ⟨0x0992e213b5136654, 0x0a0f3f52fa35f156, 0x304f07ac9d247a03, 0x4f352cb7eda150f3, 0xcfad8f27231c8d57, 0xc8dadf20d9e2f418, 0x51ec084ca82cd893, 0xb69e60baae35f5f6, 0xeaecc7fd5c37bc7c, 0x710a8ce6ea2c3b95, 0x050d6a869ce51979, 0xf6a8017a0a604e0d, 0x8933e56c98e6b307, 0xb80bebc086053ee2, 0x3801b52cc243f3b2, 0xa17c0b869693388c⟩),
  (⟨0xa8340c3306c9934a, 0xe6d593a3e9f25a1a, 0x6b78837feda90c3c, 0x0c25bb3c5623c62a, 0x0a1ee885c59a5207, 0x3c2e9a60df15cfaf, 0x92641b455114d2ba, 0x6df28dbc104f1da5, 0x32d2f1a6f94aa78c, 0x72d21d3b9d3db45b, 0x3bfb0cb491612663, 0x7eecb54f8c3fc3c3, 0x071ce8fd4c9f56ba, 0xafa9b4c8482f8313, 0xf42529b0fb0314d1, 0x57d23c57cc41e3be⟩, ⟨0xe8712eed9cf6ff93, 0xeb151c4e1c3c282f, 0x1ce8e841fb507039, 0x22b7731fb082b2eb, 0x12884cfedcb81015, 0x9dff8f648758d9ef, 0x2a37425f23632156, 0x95cb711f30518798, 0x6eba01667a16ee8c, 0x8c28ec26ff9e91b0, 0xcaf14febf4bbf06d, 0x64c0cc4b70856bf0, 0x6e3b9c8d66206219, 0xeaa94dd529abac70, 0x3899c20a7fff52e3, 0x6557c1efafaa2f46⟩),
  (⟨0x7428aa984af402e5, 0x3a100a999be60e13, 0x95d3e7149872433f, 0x54ba6b64f5a104b6, 0x89f1fc940279b219, 0xa9e2f82e6b9a23cb, 0x40a76c24f30c5702, 0xb2b629c51acb3821, 0xa7e3e2d1c2043039, 0xae3650a1ffe9f028, 0xd80cdc3152f44ce9, 0xfc9800572b05c3db, 0x1e986eb9d8292530, 0x8300a51cb5c7d165, 0xcef0abf90758cead, 0xdc2aef162f917f4f⟩, ⟨0xadc5159f855c462e, 0xb34456d2631ebd91, 0x8e67eff61be28df7, 0x1dba981d815046e1, 0x0eaf37b0f3e7ba4e, 0xe52633a75f77fa91, 0x830d8c10e40f76df, 0x459994d1764f49e3, 0xe7111574d382b666, 0x3859abfcf0c64d35, 0x7d2a6b0b6175e236, 0xf90a261ba62be313, 0xa596e59f16f70731, 0x3832889d45f3d068, 0x8ae0e2f8e07f910c, 0x0bfe34da4c60477d⟩),
  (⟨0x3f59c8a8e46f719a, 0xdf1f53db683f5969, 0x166d6726b57ef9ef, 0x353d0713bb3ac66c, 0x65f82de9acc05bb9, 0x9101208ca3b9c7ea, 0x0e7dc3b28b168a0c, 0x13a050ce9fd3955e, 0x30196dacbd4b5cc2, 0x570e347bd35a63d2, 0x03c90ac6f007b01f, 0x93628c97df80ced7, 0xd95550eacfe5fd8d, 0x7e697f545af1ef9d, 0x671109e0f2fc2eeb, 0xde588ec2d0aad390⟩, ⟨0x61583f17f6eeb0de, 0x6d4a906972cf180b, 0xccfc325dad2b7c13, 0xf615a222cdf72f91, 0xe3a82664afcdf619, 0x1ca1ece5f9fe9da5, 0x802b4a97fcdab01a, 0x2fbf59e0f1415a79, 0xf46f91dc643e1eb2, 0xfd4031ef48513020, 0x0fbfbea49f442080, 0x2184fb8897087a8b, 0x547054f889915f39, 0xb4b2c35f528df94f, 0x445897ccc7846085, 0xc85d22c1ae0bf7de⟩)
]

private def katKeyedAbcFinal : State := ⟨0x57fd87d8160ee273, 0x24b0195cbb50d29a, 0x882fb88af3284984, 0x76ec31dda0770e90, 0x35deace676ee4797, 0x3f3ff29417df9f9f, 0x7d25158e1cb4955e, 0x45000de21e9c2cd7, 0xb960dcaba8a07e51, 0x87a80d7a508214b3, 0x5a19c0ab65683ef0, 0x9a65080d0575b53f, 0x901718ca00affcb3, 0x7667d78171ce591a, 0x7c0918ffa6952bdc, 0xa8f835557d7ff792⟩

private def katKeyedAbcTrace : List (State × State) :=
[
  (⟨0x534372dd8cc82497, 0x7c705b1c50872ecf, 0xc5152b9a71626ea5, 0x594b7f230c87c361, 0x4fe44deca1da5fd7, 0xf8d810dbd165d871, 0xf6ac6e8ca3bf7f5e, 0xf20586a8718565a0, 0xcadd2fbbf0d040ca, 0xe1810c8ff9577af2, 0x92a1905bb598e456, 0x5368df0e82b26048, 0x1f67122f45f93bd2, 0x107969efaf069501, 0xcc8d4cb07ba24a03, 0x6cb01823ae937986⟩, ⟨0x6dc3053516322f0f, 0x04615b9c78622f79, 0x68948a2d9edf7d2e, 0xccd33408539a4b37, 0x44d5d04c322a2a2d, 0x2ca46639dff7091c, 0xd6c7763e73159d48, 0x1c708339b0d5fdb4, 0xbf419676639d5633, 0x81c98edebc2d32e9, 0x37f5b26757ffb689, 0xfa272aecbd914fe8, 0xf4feb5dece631419, 0xa6832575cb6939bc, 0xca8819135d333638, 0xb4959d7d81bb3699⟩),
  (⟨0xdc3594829d9030d4, 0x7424520eb64f6a21, 0x05a940be8e9da2b4, 0x9bcb4aa5869aaf96, 0x7f21054fad308a21, 0xc0c5ce49f65a11b3, 0x0d94d0ef8cd986df, 0x6e38a879a42a67b1, 0x960c3da683ab9288, 0xa37c771ca6db3955, 0x40872825bac44b51, 0x059bc75f503f5573, 0x508b5a0ad9a7dbf6, 0x8e82e714532721c9, 0xbbcb496f6cf07b49, 0x85a91e0034d7db4c⟩, ⟨0xe9d510f394f9fba9, 0x2a01db90972b6c0e, 0x98a8eed1f689348a, 0x4da21e72ca8a8e9c, 0x701005926463fef3, 0x47e77dfcb881d9d4, 0x391571664fcc185a, 0x2ccace050a950d76, 0x32a2629b468bac9e, 0x8abdccb4a48eab9c, 0x6f2a10d95d4f55c8, 0xb4c2002174791480, 0x14fab02a53074619, 0x3aa6f947c57d0bea, 0x880612995c8c6bad, 0x87654ee889388dab⟩),
  (⟨0x2292d532e678ad93, 0xd17f0bdfb977e89a, 0x9d8e93eb5c9e91dc, 0x922755b3f8ff7a8d, 0x4128328820f09886, 0x0497887cb9a2fd92, 0x4ca11992fbc112ef, 0xfe836dcf2ca6c6dd, 0xe839a7e8fd62feb4, 0x5dde766c35b63e9e, 0x6d80bf7a6ba9cd8f, 0xe8fbdfdbb58cbd15, 0x0b3c88c869b7ab67, 0x48505baf45d7f238, 0xe37d8757b4a20526, 0xd812ce00440a05f6⟩, ⟨0x67c70a04a601ddf8, 0x869845fbdf6256ba, 0x9fb01604d884feb6, 0xec26178632ae3c58, 0x4d6a82befe4af3c0, 0xbeeabce014bf1149, 0x51e754d3eb2cdcf9, 0xb5e3638f822b80e4, 0x596fa58d8e2a658f, 0x3e63ce15679b50a5, 0x9fe9f2250fb9ba77, 0xc08b8ae0dfbf354d, 0xfb005a171515ca7e, 0xa4a35322bc850cc6, 0x3333417401b3029c, 0x4e5783d6a4d75939⟩),
  (⟨0xcc01300b4690beda, 0x4a36da15d6afa35f, 0x62d24508cf5166e8, 0xd7b86f7b2de7268a, 0xc8313bd754d5504c, 0xfa3bc4afca0bc2e2, 0xbc176c32ca0efe43, 0x369585f05d230d0f, 0x72d73eac08294504, 0x79ae356e078bda2d, 0xaf316c296e98f418, 0xaee4369d579cefc9, 0x680e7d582bcd08a1, 0xf2a60292bed0378f, 0x4d44a0d09c3b0df5, 0xde49c7b68b7ec1b9⟩, ⟨0xcc22bc6c39050309, 0xda22e0cee17233b1, 0x61682b2d1adeaa86, 0x8d9f8ea28747bd64, 0x455341f59662fa2f, 0xfdfb88bd563f93b0, 0x225b54e89e325009, 0x40d22d861a8d5541, 0x686976f0e3407e8e, 0x4f1c43aacfba3b99, 0x7b1803ef83774895, 0x42f930f20faaba0b, 0x08a1515149cd8f32, 0x62edf3cc6f55711f, 0xb6e69318f58155ea, 0x300457c0fc692170⟩),
  (⟨0x894d900c10746f04, 0x6a64d2e233245c3d, 0x31cf2bfbabf8b6b5, 0x7c626f09091e60b9, 0xb120d2913f64706b, 0xf8708bf8287196d9, 0x86d336ad9fba8cb3, 0x03ec688c1b69a695, 0xaf47f8e2df1b375e, 0x6e7e2ca9ef4a5fb0, 0x6d6230b33d3afa7f, 0x2c0686a66afd9d5e, 0xc0340fe7e20609a0, 0xc67d3280649c89d7, 0xa5b87d5e849e9edd, 0x8b5121de5cdcf76b⟩, ⟨0xdd6c9c2e268e973d, 0xa4677f69df3043f3, 0xbe3784d872076a13, 0x0f6f61260331036c, 0x375ebf3a39962a6d, 0x4e54b92cb6d5ebb4, 0x22ab12d86c259202, 0x2e4236351304a7df, 0x1f5aeb4a23275f26, 0x7a434016a665277e, 0x7c84dcbfb6c264ba, 0xa27afcb63a439202, 0x459b94bf9e39ee3c, 0xcc141dc9504581c1, 0x3fa8c3732edf8b0a, 0xaae7b9566e982c61⟩),
  (⟨0x02cfeb9286ca9bf7, 0xcb63a1a5685d7ffa, 0x0a0e16ff5e314370, 0xdb19679080eb810d, 0x3f3b0f323db1b9b5, 0x871925244d0fe702, 0x5b47a6604c61bc05, 0xae9def41b1cc041c, 0x719917b3387d0697, 0x9b2bfb9cf4d0a3d2, 0x8488ac7e59903af8, 0xca292795b253d7cc, 0x5420fcd2c404d79a, 0x5aa50d200fc356f5, 0x17b3fa41c383817b, 0xaf00a3b4e0ba17bd⟩, ⟨0xfff408e7c43f69c6, 0xe4dbee675774d767, 0x02c1eb205ac3b437, 0x23de56ea30559f01, 0x4489ec6303661470, 0xc949eccfdcf26c3b, 0x414a1c7508a85394, 0xf67191e4bc334cd2, 0x312d2c2d14dfcac2, 0x2bcd1616f00b6e07, 0x92ae0e571e1dd0d0, 0x9e95a85b26e1b2a2, 0x63b09460020225ff, 0xbf5602fffa59b8ca, 0x13825ec0ed533db2, 0xdac4cc949da3e2d6⟩),
  (⟨0x0fbd91fd25111375, 0x3b51cf6a7a64f47f, 0x4885b8f70ac0ad48, 0x79ea17c89da9702e, 0x44179d46b71577ef, 0x55dfe5bae0f80477, 0x22e57dd6bedc441c, 0x775d29b76e35608a, 0x6934521106e12ec8, 0x27c406ee3581b2e6, 0x150b0f8af83a8773, 0x6434ba22063a341e, 0x725fca1aca3402dc, 0x2db7f56f34026b17, 0xf41dc6ba828e5d4e, 0x547408c11ecd5d22⟩, ⟨0x41a013307a3fbb17, 0xdd36b2b685caf827, 0xc308e66fee876fc9, 0x495329c937dfefe5, 0x22285e39fe33472c, 0x5c3029065aa02410, 0x53b28fb3ee3bb52f, 0x5a2e9624d8e34558, 0x2e3148d319e0c35b, 0x9a455ba51c38a45e, 0xf21a8ffb5e8352c2, 0xd72622acbb94651b, 0x7f7c2e4388f1a9a2, 0x78088ffc80aa7cd2, 0x9c509f639c9a7dc3, 0xc46e5901345f4bd6⟩),
  (⟨0x0a2e19a7141d900b, 0x40436a641700a83e, 0x6b44a3859e29a9ff, 0x0a8b128ffcfaf238, 0x97668eb8e6e34dca, 0xe2b0a756bd7b8617, 0x4f74726a4a97ab86, 0xef213a1cc7beb7c8, 0xedd6ef60e8db2b2d, 0xf784dd0c68284f0c, 0x73331454e42d50c4, 0x1099cfaf8fe8e71f, 0xcf22faacb24608a9, 0xfc7e20820a81566e, 0x40bf2b1dfabe14c2, 0x14d72e176c649b15⟩, ⟨0x39987ad1520352e4, 0x795de4796df1ca5e, 0xa4056354c7057810, 0x37864cd0679db5b1, 0x8abb9669c4702b37, 0x430d3842a83667b3, 0x7225a417079698fe, 0x57deef8905d33e45, 0xe270f276e3f4896b, 0x50c960b361876034, 0xed3f25f2d41de9b8, 0xd0b4d5a08f923ae5, 0xec3caa83bf142d64, 0x8530cb6c54fd611e, 0x3fe42ee6181086d3, 0xbc0e8465f7e6aa0a⟩),
  (⟨0xf1c2253c7a471de3, 0x91cad48ca9b3b243, 0x91b6c31dbcb5ea08, 0xbe32a096a712cb1e, 0x3ebb1535c2e61134, 0x58da626563da91bc, 0xf9b57d777968e08b, 0xe18923864defe6bb, 0x32339e9b82a09752, 0xf93286e22266c8ec, 0x8751050a52ada8bf, 0xde09f5fe1fc9879a, 0xa65b58a57643522f, 0x6593d31f878390e8, 0xc385473a54c0957a, 0x732224005ccb9479⟩, ⟨0x017a63f4bf44458e, 0x57f302ceffe83b02, 0x166b9d02dba31197, 0x26988bd53bbe1bf5, 0x6d8e7b47ea13fe36, 0x8d6e31a40ab88d6a, 0x52fc128da63f98b5, 0x815b98954d17b590, 0xe3867a1476769a1c, 0x1f6debab24ccc0b8, 0xf06ac480e47ed35a, 0x650cb98c0fd4646e, 0x31a302acc22fd233, 0x242c9b4ddd29cd0f, 0xe9031ba0c2fd04d6, 0xe62f8390581286fa⟩),
  (⟨0xa092796019cf9003, 0x8843d0eea3617358, 0x4586eef1f844410e, 0x4fae1d1f185f6fa1, 0x5a309ba59b9de65f, 0xe37f994446cef19c, 0xe9ae8daba65ed2d1, 0xb32c91802733f7e0, 0x9c91d7f1bdb9bf10, 0xd35d50d9bba7d222, 0x28c879b4a54effaa, 0xfe2fb0749c1065ec, 0x4d93cbe5e8974764, 0xdc665fcad58d622c, 0xf53e0699406b7820, 0xc85b9f694a605984⟩, ⟨0xda8efe5519670d56, 0xa11c191071fcb0a7, 0xb51ca946cb1b6cb3, 0xbf54d961784617e4, 0xcbb5d6439859d54c, 0x043f53e15e5cd225, 0xd4ee10f5b1e646ed, 0x4df73492fb6f7aa7, 0x1a92b29dd6148e96, 0x70accbbd0fc9b525, 0xd463424017e6e2a5, 0xc55eb20cf0cf4908, 0x25d8004b185d4d9d, 0xb30b7fe9f384efce, 0xa9b94cc2f74124a6, 0x809bf070264e552e⟩),
  (⟨0x8efaf9a77091c4c4, 0xea75858285c4e144, 0x06aa08c6cacb672a, 0xd588394b2102b310, 0x7b29f59de90c536e, 0x87fa35f177e20b53, 0x19ce51752d24e123, 0x43a5a2e1a1b1a7c9, 0xd522dfc04aeb5676, 0x86e702680e9a5bd1, 0xf0786630db5bc31b, 0x69eefa267d95f361, 0x10172483f139f30d, 0xf25cc9a8e8809394, 0x91d48cea9fc0e978, 0x4e948073feeeacd5⟩, ⟨0x766d8519d84ad25b, 0xd248cdac2464a823, 0x996f6ac1f25cd896, 0x5d60e950a913f9b7, 0xe98a00f492a72ae0, 0xb77c2cc9849fe2eb, 0x8c24973bff97e773, 0xb7524b46fef596cc, 0x14b69abafaa502c5, 0x786bba1dd6576649, 0x84c643e42d98f331, 0x0816bd298eb11605, 0x5a579198fcc63030, 0xba961d92f7a64a4f, 0x5bb4c8af06566875, 0x7db060f0f9db802b⟩),
  (⟨0x42284151cf592fcd, 0xbf71d5d61b5c219b, 0x53eff2ee3e701b5d, 0x56afd5866290278c, 0x02f5014dd1f1af8c, 0x504f0ca4d82dc167, 0xc046c0bc94614f0e, 0x185eeb420cc9c5ed, 0xe34a3be58c9fe554, 0x9d8b5d321e41763e, 0x4e7890ae064bfcd3, 0xcdd3d54fbce275ff, 0x385bd41f8c5acaf9, 0xc67ce1d31497280e, 0xd20fa44d5a924050, 0x73eb077dc52e0b93⟩, ⟨0x57fd87d8160ee273, 0x24b0195cbb50d29a, 0x882fb88af3284984, 0x76ec31dda0770e90, 0x35deace676ee4797, 0x3f3ff29417df9f9f, 0x7d25158e1cb4955e, 0x45000de21e9c2cd7, 0xb960dcaba8a07e51, 0x87a80d7a508214b3, 0x5a19c0ab65683ef0, 0x9a65080d0575b53f, 0x901718ca00affcb3, 0x7667d78171ce591a, 0x7c0918ffa6952bdc, 0xa8f835557d7ff792⟩)
]

section KeyedKatProofs
set_option maxRecDepth 8192

theorem kat_keyed_empty :
    hashKeyed katKey64 ByteArray.empty ByteArray.empty = katDigestKeyedEmpty := by
  unfold hashKeyed hashKeyedWithSaltPersonal
  have hksz : katKey64.size = 64 := by decide
  have hmsz : ByteArray.empty.size = 0 := rfl
  simp only [hksz, show ¬ ((64 : Nat) = 0) by omega, hmsz, ↓reduceIte]
  have hkb : bytesBlock katKey64 0 = katKey64Block := by decide
  rw [hkb]
  exact compress_of_trace (initState 64 (64 : Nat).toUInt8 ByteArray.empty ByteArray.empty)
    katKey64Block 128 0 true katKeyedEmptyTrace katKeyedEmptyFinal katDigestKeyedEmpty
    (by decide) (by decide)

theorem kat_keyed_empty_hex :
    (hashKeyed katKey64 ByteArray.empty ByteArray.empty).toHex =
      String.ofList "10ebb67700b1868efb4417987acf4690ae9d972fb7a590c2f02871799aaa4786b5e996e8f0f4eb981fc214b005f42d2ff4233499391653df7aefcbc13fc51568".toList := by
  rw [kat_keyed_empty]
  unfold Digest64.toHex
  congr 1

theorem kat_keyed_abc :
    hashKeyed katKey64 ByteArray.empty katBytesAbc = katDigestKeyedAbc := by
  unfold hashKeyed hashKeyedWithSaltPersonal
  have hksz : katKey64.size = 64 := by decide
  have hmsz : katBytesAbc.size = 3 := by decide
  simp only [hksz, show ¬ ((64 : Nat) = 0) by omega, hmsz, show ¬ ((3 : Nat) = 0) by omega,
    ↓reduceIte]
  have hkb : bytesBlock katKey64 0 = katKey64Block := by decide
  rw [hkb]
  have hmid :
      compress (initState 64 (64 : Nat).toUInt8 ByteArray.empty ByteArray.empty)
        katKey64Block 128 0 false = katKeyedAbcMid :=
    compress_of_trace (initState 64 (64 : Nat).toUInt8 ByteArray.empty ByteArray.empty)
      katKey64Block 128 0 false katKeyedAbcMidTrace katKeyedAbcMidFinal katKeyedAbcMid
      (by decide) (by decide)
  rw [hmid]
  unfold hashBlocksFrom
  simp only [show ¬ ((3 : Nat) = 0) by omega, ↓reduceIte,
    show (3 - 1) / 128 = 0 by omega, Nat.mul_zero, Nat.sub_zero,
    chainBlocks, addCounter]
  have hmb : bytesBlock katBytesAbc 0 = katBlockAbc := by decide
  rw [hmb]
  have hadd : (128 : UInt64) + (3 : Nat).toUInt64 = 131 := by decide
  have hlt : ¬ ((131 : UInt64) < 128) := by decide
  rw [hadd, ite_eq_right hlt]
  exact compress_of_trace katKeyedAbcMid katBlockAbc 131 0 true
    katKeyedAbcTrace katKeyedAbcFinal katDigestKeyedAbc (by decide) (by decide)

theorem kat_keyed_abc_hex :
    (hashKeyed katKey64 ByteArray.empty katBytesAbc).toHex =
      String.ofList "06bbc3dedf13a31139498655251b7588ccd3bb5aaa071b2d44d8e0a04095579ed590fbfdcf941f4370ce5ce623624e7a76d33e7a8109dcda9b57d72f8f8efa51".toList := by
  rw [kat_keyed_abc]
  unfold Digest64.toHex
  congr 1

end KeyedKatProofs

end IxMP.Crypto.Blake2b512
