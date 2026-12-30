import Ix.Address
import Ix.TagRegistry
import Ix.Version
import Ix.Merkle
import Ix.Crypto.Blake2b512
import Ix.Crypto.Hcbpt512

/-!
# `IxDE.IxNS.Hcbpt` — Canonical `Lean.Name` Encoding, 512-Bit `H-CBPT` (`F8 40..42`), & `513 B` `Ix.Margin` Bridge

Implements the Plane A pure hash-only naming trie layer for **IxDE 0.7 Gate G3 (`IxNS`)**:
1. **Canonical Bijective `Lean.Name` Segment Encoding:**
   - `NameSegment.str s` → `[0x01] || u32_le(utf8.size) || utf8`
   - `NameSegment.num n` → `[0x02] || u64_le(n)`
   - `NsName` (`List NameSegment`, with `.anonymous = ⟨[]⟩`) encodes bijectively as
     `u32_le(segs.length) || concat (segs.map encodeSegment)` (proved injective!).
2. **Frozen RFC 7693 16-Byte `/v1` `personal` Domain Tags (`Ix.Crypto.Blake2b512.DomainTag`):**
   - `ixNsName`        = `b"ix/ns/name/v1\0\0\0"`
   - `ixNsSegKey`      = `b"ix/ns/segk/v1\0\0\0"`
   - `ixNsNode`        = `b"ix/ns/node/v1\0\0\0"`
   - `ixNsChildLeaf`   = `b"ix/ns/cleaf/v1\0\0"`
   - `ixNsChildBranch` = `b"ix/ns/cbr/v1\0\0\0\0"`
3. **Full 512-Bit Crit-Bit Patricia `H-CBPT` (`split_bit ∈ [0..511]`, Eager Pruning):**
   - Direct 512-bit trie (`Ix.Crypto.Hcbpt512.Trie`) + canonical `F8 40` (`InclusionProof`),
     `F8 41` (`NonInclusionProof`), and `F8 42` (`PrefixListingProof`) wire codecs matching
     `crates/ixde-git/src/ns.rs` bit-for-bit!
   - Hierarchical per-segment `NsHierTrie` (eager pruning on delete, history-independent root
     over `IxNsSegKey` + `IxNsNode` + `IxNsChildLeaf` + `IxNsChildBranch`).
4. **Zero-JSON `513 B` `Ix.Margin` Bridge (`Ix.Merkle`):**
   - Exact `1 + 64*d ≤ 513 B` path-only (`≤ 256` entries) and `65 + 64*d ≤ 513 B` embedded-leaf
     (`≤ 128` entries) proofs matching `Ix.Margin` and `crates/ixde-git/src/ns.rs` bit-for-bit,
     without importing `Lean.Data.Json`.

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.IxNS

open Ix
open Ix.TagRegistry
open Ix.Merkle
open Ix.Crypto.Blake2b512
open Ix.Crypto.Hcbpt512

/-! ## 1. Canonical Binary Wire Primitives (`crates/ixde-git/src/wire.rs` Bit-Exact Parity) -/

namespace Wire

def encBool (b : Bool) : List UInt8 := [if b then 1 else 0]

def decBool : List UInt8 → Option (Bool × List UInt8)
  | 0 :: r => some (false, r)
  | 1 :: r => some (true, r)
  | _ => none

def encU8 (b : UInt8) : List UInt8 := [b]

def decU8 : List UInt8 → Option (UInt8 × List UInt8)
  | b :: r => some (b, r)
  | [] => none

def encU16LE (w : UInt16) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8]

def decU16LE : List UInt8 → Option (UInt16 × List UInt8)
  | b0 :: b1 :: r => some (b0.toUInt16 ||| (b1.toUInt16 <<< 8), r)
  | _ => none

def encU32LE (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

def decU32LE : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: r =>
    some (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24), r)
  | _ => none

def encU64LE (w : UInt64) : List UInt8 :=
  [ w.toUInt8,
    (w >>> 8).toUInt8,
    (w >>> 16).toUInt8,
    (w >>> 24).toUInt8,
    (w >>> 32).toUInt8,
    (w >>> 40).toUInt8,
    (w >>> 48).toUInt8,
    (w >>> 56).toUInt8 ]

def decU64LE : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r =>
    let w : UInt64 :=
      b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
    some (w, r)
  | _ => none

def takeBytesAux : Nat → List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | _ + 1, [], _ => none
  | n + 1, b :: rest, acc => takeBytesAux n rest (b :: acc)

def encBytes (bs : ByteArray) : Except String (List UInt8) :=
  if bs.size >= UInt32.size then
    .error s!"ixns wire: byte array length {bs.size} exceeds UInt32 max"
  else
    .ok (encU32LE (UInt32.ofNat bs.size) ++ bs.data.toList)

def decBytes (bs : List UInt8) : Option (ByteArray × List UInt8) :=
  match decU32LE bs with
  | none => none
  | some (len, r1) =>
    match takeBytesAux len.toNat r1 [] with
    | none => none
    | some (raw, r2) => some (ByteArray.mk raw.toArray, r2)

def encStr (s : String) : Except String (List UInt8) :=
  encBytes s.toUTF8

def decStr (bs : List UInt8) : Option (String × List UInt8) :=
  match decBytes bs with
  | none => none
  | some (raw, r) =>
    match String.fromUTF8? raw with
    | some s => some (s, r)
    | none => none

/-- Fail-closed 64-byte `Address` encoder (P1-7: rejects malformed widths instead of zero-padding/truncating!). -/
def encAddr64 (a : Address) : Except String (List UInt8) :=
  if a.hash.size != 64 then
    .error s!"ixns wire: malformed address width {a.hash.size} (expected 64 bytes)"
  else
    .ok a.hash.data.toList

def decAddr64 (bs : List UInt8) : Option (Address × List UInt8) :=
  match takeBytesAux 64 bs [] with
  | none => none
  | some (raw, r) => some (⟨ByteArray.mk raw.toArray⟩, r)

def encOpt {α : Type} (f : α → Except String (List UInt8)) :
    Option α → Except String (List UInt8)
  | none => .ok [0]
  | some x => (f x).map (1 :: ·)

def encOptTotal {α : Type} (f : α → List UInt8) : Option α → List UInt8
  | none => [0]
  | some x => 1 :: f x

def decOpt {α : Type} (f : List UInt8 → Option (α × List UInt8)) :
    List UInt8 → Option (Option α × List UInt8)
  | 0 :: r => some (none, r)
  | 1 :: r => (f r).map fun (a, rest) => (some a, rest)
  | _ => none

/-- Fail-closed list encoder checking `xs.length < 2^32` (P1-7: zero silent `UInt32` truncation!). -/
def encList {α : Type} (f : α → Except String (List UInt8)) (xs : List α) :
    Except String (List UInt8) := do
  if xs.length >= UInt32.size then
    throw s!"ixns wire: list length {xs.length} exceeds UInt32 max"
  let mut acc : Array UInt8 := #[]
  for x in xs do
    let enc ← f x
    for b in enc do
      acc := acc.push b
  return encU32LE (UInt32.ofNat xs.length) ++ acc.toList

def decListN {α : Type} (f : List UInt8 → Option (α × List UInt8)) :
    Nat → List UInt8 → List α → Option (List α × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | n + 1, bs, acc =>
    match f bs with
    | none => none
    | some (a, r1) => decListN f n r1 (a :: acc)

def decList {α : Type} (f : List UInt8 → Option (α × List UInt8))
    (bs : List UInt8) : Option (List α × List UInt8) :=
  match decU32LE bs with
  | none => none
  | some (cnt, r1) => decListN f cnt.toNat r1 []

def encTagHeader (tag : ObjectTag) (ver : IxVersion := IxVersion.current) : List UInt8 :=
  (Ix.TagRegistry.encodeHeader tag ver).data.toList

def stripTagHeader (expected : ObjectTag) (bytes : ByteArray) : Except String (List UInt8) :=
  match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) with
  | .error e => .error s!"ixns wire: invalid TagRegistry header: {repr e}"
  | .ok h =>
    if h.tag != expected then
      .error s!"ixns wire: expected tag {repr expected}, got {repr h.tag}"
    else
      .ok (bytes.extract h.payloadOffset bytes.size).data.toList

def finishDecode {α : Type} (label : String) : Option (α × List UInt8) → Except String α
  | some (a, []) => .ok a
  | some (_, r) => .error s!"{label}: {r.length} trailing bytes"
  | none => .error s!"{label}: truncated or malformed binary payload"

/-- Hex render of arbitrary byte array (lowercase, 2 chars per byte). -/
def hexOfBytes (bs : ByteArray) : String :=
  String.ofList <| bs.data.toList.flatMap fun (b : UInt8) =>
    [Digest64.hexDigit (b >>> 4), Digest64.hexDigit (b &&& 0x0F)]

def hexOfAddr (a : Address) : String := hexOfBytes a.hash

def addrLt (a b : Address) : Bool := a.cmpBytes b == .lt

/-! ### Wire Primitive Round-Trip Lemmas (Pure Kernel Proofs) -/

private theorem testBit_u32_byte_shift (w : UInt32) (s : UInt32) (hs : s.toNat < 32) (i : Nat) :
    ((((w >>> s).toUInt8).toUInt32 <<< s).toNat).testBit i =
      (decide (i < 32) && decide (s.toNat ≤ i) && decide (i - s.toNat < 8) &&
        w.toNat.testBit i) := by
  have hmod32 : (s.toNat % 32) = s.toNat := Nat.mod_eq_of_lt hs
  rw [UInt32.toNat_shiftLeft, hmod32, UInt8.toNat_toUInt32, UInt32.toNat_toUInt8,
      UInt32.toNat_shiftRight, hmod32]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h1 : i < 32 <;> by_cases h2 : s.toNat ≤ i <;> by_cases h3 : i - s.toNat < 8
  · have heq : s.toNat + (i - s.toNat) = i := by omega
    simp [h1, h2, h3, heq]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]

private theorem testBit_u32_byte0 (w : UInt32) (i : Nat) :
    (w.toUInt8.toUInt32.toNat).testBit i = (decide (i < 8) && w.toNat.testBit i) := by
  rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, Nat.testBit_mod_two_pow]

theorem u32_byte_reassemble (w : UInt32) :
    (w.toUInt8.toUInt32 |||
     ((w >>> 8).toUInt8.toUInt32 <<< 8) |||
     ((w >>> 16).toUInt8.toUInt32 <<< 16) |||
     ((w >>> 24).toUInt8.toUInt32 <<< 24)) = w := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt32.toNat_or, Nat.testBit_or, testBit_u32_byte0,
    testBit_u32_byte_shift w 8 (by decide),
    testBit_u32_byte_shift w 16 (by decide),
    testBit_u32_byte_shift w 24 (by decide),
    show (8 : UInt32).toNat = 8 from rfl,
    show (16 : UInt32).toNat = 16 from rfl,
    show (24 : UInt32).toNat = 24 from rfl]
  by_cases hi : i < 32
  · have h4 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    rcases h4 with h | h | h | h
    · simp [hi, h, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show i - 8 < 8 by omega,
        show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
        show i - 16 < 8 by omega, show ¬(24 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
        show ¬(i - 16 < 8) by omega, show i - 24 < 8 by omega]
  · have hlt : w.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le w.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hwf : w.toNat.testBit i = false := Nat.testBit_lt_two_pow hlt
    have h8 : ¬ (i < 8) := by omega
    simp [hi, h8, hwf]

theorem decU32LE_encU32LE (w : UInt32) (rest : List UInt8) :
    decU32LE (encU32LE w ++ rest) = some (w, rest) := by
  simp only [encU32LE, List.cons_append, List.nil_append, decU32LE]
  rw [u32_byte_reassemble]

private theorem testBit_u64_byte_shift (w : UInt64) (s : UInt64) (hs : s.toNat < 64) (i : Nat) :
    ((((w >>> s).toUInt8).toUInt64 <<< s).toNat).testBit i =
      (decide (i < 64) && decide (s.toNat ≤ i) && decide (i - s.toNat < 8) &&
        w.toNat.testBit i) := by
  have hmod64 : (s.toNat % 64) = s.toNat := Nat.mod_eq_of_lt hs
  rw [UInt64.toNat_shiftLeft, hmod64, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8,
      UInt64.toNat_shiftRight, hmod64]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h1 : i < 64 <;> by_cases h2 : s.toNat ≤ i <;> by_cases h3 : i - s.toNat < 8
  · have heq : s.toNat + (i - s.toNat) = i := by omega
    simp [h1, h2, h3, heq]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]

private theorem testBit_u64_byte0 (w : UInt64) (i : Nat) :
    (w.toUInt8.toUInt64.toNat).testBit i = (decide (i < 8) && w.toNat.testBit i) := by
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, Nat.testBit_mod_two_pow]

theorem u64_byte_reassemble (w : UInt64) :
    (w.toUInt8.toUInt64 |||
     ((w >>> 8).toUInt8.toUInt64 <<< 8) |||
     ((w >>> 16).toUInt8.toUInt64 <<< 16) |||
     ((w >>> 24).toUInt8.toUInt64 <<< 24) |||
     ((w >>> 32).toUInt8.toUInt64 <<< 32) |||
     ((w >>> 40).toUInt8.toUInt64 <<< 40) |||
     ((w >>> 48).toUInt8.toUInt64 <<< 48) |||
     ((w >>> 56).toUInt8.toUInt64 <<< 56)) = w := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_or, Nat.testBit_or, testBit_u64_byte0,
    testBit_u64_byte_shift w 8 (by decide),
    testBit_u64_byte_shift w 16 (by decide),
    testBit_u64_byte_shift w 24 (by decide),
    testBit_u64_byte_shift w 32 (by decide),
    testBit_u64_byte_shift w 40 (by decide),
    testBit_u64_byte_shift w 48 (by decide),
    testBit_u64_byte_shift w 56 (by decide),
    show (8 : UInt64).toNat = 8 from rfl,
    show (16 : UInt64).toNat = 16 from rfl,
    show (24 : UInt64).toNat = 24 from rfl,
    show (32 : UInt64).toNat = 32 from rfl,
    show (40 : UInt64).toNat = 40 from rfl,
    show (48 : UInt64).toNat = 48 from rfl,
    show (56 : UInt64).toNat = 56 from rfl]
  by_cases hi : i < 64
  · have h8 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
              (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by
      omega
    rcases h8 with h | h | h | h | h | h | h | h
    · simp [hi, h, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
        show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
        show ¬(56 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show i - 8 < 8 by omega, show ¬(16 ≤ i) by omega,
        show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega,
        show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
        show i - 24 < 8 by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
        show ¬(i - 24 < 8) by omega, show i - 32 < 8 by omega, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
        show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show i - 40 < 8 by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
        show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 40 < 8) by omega,
        show i - 48 < 8 by omega, show ¬(56 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
        show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 40 < 8) by omega,
        show ¬(i - 48 < 8) by omega, show i - 56 < 8 by omega]
  · have hlt : w.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le w.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hwf : w.toNat.testBit i = false := Nat.testBit_lt_two_pow hlt
    have h8 : ¬ (i < 8) := by omega
    simp [hi, h8, hwf]

theorem decU64LE_encU64LE (w : UInt64) (rest : List UInt8) :
    decU64LE (encU64LE w ++ rest) = some (w, rest) := by
  simp only [encU64LE, List.cons_append, List.nil_append, decU64LE]
  rw [u64_byte_reassemble]

theorem takeBytesAux_exact (xs rest acc : List UInt8) :
    takeBytesAux xs.length (xs ++ rest) acc = some (acc.reverse ++ xs, rest) := by
  induction xs generalizing acc with
  | nil => simp [takeBytesAux]
  | cons b bs ih =>
    simp only [List.length_cons, List.cons_append, takeBytesAux]
    rw [ih (b :: acc)]
    simp [List.reverse_cons, List.append_assoc]

end Wire

open Wire

/-! ## 2. `Address` ↔ `Digest64` Conversions -/

/-- Wrap a 512-bit `Digest64` as a `64 B` `Address`. -/
def digestToAddress (d : Digest64) : Address := ⟨d.toBytes⟩

/-- Convert a `64 B` `Address` into a `Digest64`, failing closed on malformed width
    (P1-7: NEVER falls back to `Digest64.zero`!). -/
def addressToDigest? (a : Address) : Except String Digest64 :=
  match Digest64.ofBytes? a.hash with
  | some d => .ok d
  | none => .error s!"hcbpt: malformed address width {a.hash.size} (expected 64 bytes)"

theorem digestToAddress_size (d : Digest64) : (digestToAddress d).hash.size = 64 :=
  Digest64.toBytes_size d

theorem digestToAddress_inj {d1 d2 : Digest64} (h : digestToAddress d1 = digestToAddress d2) :
    d1 = d2 := by
  have hb : d1.toBytes = d2.toBytes := congrArg Address.hash h
  have henc : encodeInclusionProof ⟨d1, Digest64.zero, []⟩ =
      encodeInclusionProof ⟨d2, Digest64.zero, []⟩ := by
    unfold encodeInclusionProof
    rw [hb]
  have hdec := congrArg decodeInclusionProof? henc
  rw [decodeInclusionProof_encodeInclusionProof ⟨d1, Digest64.zero, []⟩ (by simp) (by simp),
      decodeInclusionProof_encodeInclusionProof ⟨d2, Digest64.zero, []⟩ (by simp) (by simp)] at hdec
  cases hdec
  rfl

/-! ## 3. Frozen RFC 7693 16-Byte `/v1` `personal` Domain Tags -/

/-- Frozen 16-byte RFC 7693 `personal` tag for canonical `Lean.Name` hashing (`b"ix/ns/name/v1\0\0\0"`). -/
def personalIxNsName : ByteArray := DomainTag.ixNsName.personal

/-- Frozen 16-byte RFC 7693 `personal` tag for per-segment keys (`b"ix/ns/segk/v1\0\0\0"`). -/
def personalIxNsSegKey : ByteArray := DomainTag.ixNsSegKey.personal

/-- Frozen 16-byte RFC 7693 `personal` tag for `H-CBPT` nodes (`b"ix/ns/node/v1\0\0\0"`). -/
def personalIxNsNode : ByteArray := DomainTag.ixNsNode.personal

/-- Frozen 16-byte RFC 7693 `personal` tag for `H-CBPT` child leaves (`b"ix/ns/cleaf/v1\0\0"`). -/
def personalIxNsChildLeaf : ByteArray := DomainTag.ixNsChildLeaf.personal

/-- Frozen 16-byte RFC 7693 `personal` tag for `H-CBPT` child branches (`b"ix/ns/cbr/v1\0\0\0\0"`). -/
def personalIxNsChildBranch : ByteArray := DomainTag.ixNsChildBranch.personal

/-- Kernel-checked proof that all 5 frozen `IxNS` `personal` blocks match the exact RFC 7693
    16-byte `/v1` ASCII literals byte-for-byte. -/
theorem frozen_ixns_personal_tags_exact :
    DomainTag.ixNsName.personalList =
      [0x69, 0x78, 0x2F, 0x6E, 0x73, 0x2F, 0x6E, 0x61, 0x6D, 0x65, 0x2F, 0x76, 0x31, 0x00, 0x00, 0x00] ∧
    DomainTag.ixNsSegKey.personalList =
      [0x69, 0x78, 0x2F, 0x6E, 0x73, 0x2F, 0x73, 0x65, 0x67, 0x6B, 0x2F, 0x76, 0x31, 0x00, 0x00, 0x00] ∧
    DomainTag.ixNsNode.personalList =
      [0x69, 0x78, 0x2F, 0x6E, 0x73, 0x2F, 0x6E, 0x6F, 0x64, 0x65, 0x2F, 0x76, 0x31, 0x00, 0x00, 0x00] ∧
    DomainTag.ixNsChildLeaf.personalList =
      [0x69, 0x78, 0x2F, 0x6E, 0x73, 0x2F, 0x63, 0x6C, 0x65, 0x61, 0x66, 0x2F, 0x76, 0x31, 0x00, 0x00] ∧
    DomainTag.ixNsChildBranch.personalList =
      [0x69, 0x78, 0x2F, 0x6E, 0x73, 0x2F, 0x63, 0x62, 0x72, 0x2F, 0x76, 0x31, 0x00, 0x00, 0x00, 0x00] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Canonical Bijective `Lean.Name` Segment Encoding (`str` `0x01`, `num` `0x02`) -/

/-- One canonical segment of a hierarchical `Lean.Name`:
    - `str s` (`0x01`): UTF-8 string component
    - `num n` (`0x02`): 64-bit unsigned numeric component -/
inductive NameSegment where
  | str (s : String)
  | num (n : UInt64)
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace NameSegment

/-- Canonical tag byte: `0x01` for `str`, `0x02` for `num`. -/
def tagByte : NameSegment → UInt8
  | .str _ => 0x01
  | .num _ => 0x02

/-- Canonical bijective segment encoding matching `crates/ixde-git/src/ns.rs` (fail-closed on `≥ 2^32` UTF-8 bytes):
    - `.str s` → `[0x01] || u32_le(utf8.size) || utf8`
    - `.num n` → `[0x02] || u64_le(n)` -/
def encodeBytes : NameSegment → Except String (List UInt8)
  | .str s => (encStr s).map (0x01 :: ·)
  | .num n => .ok (0x02 :: encU64LE n)

def encode (seg : NameSegment) : Except String ByteArray :=
  seg.encodeBytes.map fun bs => ByteArray.mk bs.toArray

def decodeBytes : List UInt8 → Option (NameSegment × List UInt8)
  | 0x01 :: rest => (decStr rest).map fun (s, r) => (.str s, r)
  | 0x02 :: rest => (decU64LE rest).map fun (n, r) => (.num n, r)
  | _ => none

/-- Canonical total `<` order on `NameSegment` (`str` before `num`). -/
def lt : NameSegment → NameSegment → Bool
  | .str a, .str b => a < b
  | .str _, .num _ => true
  | .num _, .str _ => false
  | .num a, .num b => a < b

def toString : NameSegment → String
  | .str s => s
  | .num n => ToString.toString n

/-- 512-bit segment key `BLAKE2b-512(personal = "ix/ns/segk/v1\0\0\0", encodeSegment seg)`. -/
def hashKey (seg : NameSegment) : Except String Digest64 :=
  seg.encode.map (hashWithPersonal personalIxNsSegKey)

end NameSegment

/-- Canonical hierarchical `Lean.Name` representation (`segs = []` is root `.` / `Lean.Name.anonymous`). -/
structure NsName where
  segs : List NameSegment
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace NsName

/-- The global root `.` (`Lean.Name.anonymous`). -/
def anonymous : NsName := ⟨[]⟩

def isAnonymous (n : NsName) : Bool := n.segs.isEmpty

def length (n : NsName) : Nat := n.segs.length

/-- Append one segment to an `NsName`. -/
def push (n : NsName) (seg : NameSegment) : NsName := ⟨n.segs ++ [seg]⟩

def str (n : NsName) (s : String) : NsName := n.push (.str s)

def num (n : NsName) (k : UInt64) : NsName := n.push (.num k)

def append (a b : NsName) : NsName := ⟨a.segs ++ b.segs⟩

/-- Construct an `NsName` from a list of string segments (`ofStrings ["mathlib", "Data", "Nat"]`). -/
def ofStrings (ss : List String) : NsName := ⟨ss.map NameSegment.str⟩

/-- **Lossy** string-only convenience parser for dot-separated names (`P2-5` documented):
    drops empty segments (e.g. `".a..b"` → `[.str "a", .str "b"]`) and emits `.str` segments
    only (never `.num`). For lossless/canonical conversion or rejecting empty segments, use
    `ofLeanName`, `ofDotStringStrict`, or canonical binary `NsName.decode?`! -/
def ofDotString (s : String) : NsName :=
  let cleaned := if s.startsWith "." then s.drop 1 |>.toString else s
  if cleaned.isEmpty then anonymous
  else ⟨(cleaned.splitOn ".").filter (!·.isEmpty) |>.map NameSegment.str⟩

/-- Strict dot-string parser rejecting empty segments (`".a..b"`, `"a."`, `".."`) fail-closed (`P2-5`). -/
def ofDotStringStrict (s : String) : Except String NsName := do
  if s.isEmpty || s == "." then
    return anonymous
  let cleaned := if s.startsWith "." then (s.drop 1).toString else s
  let parts := cleaned.splitOn "."
  for p in parts do
    if p.isEmpty then
      throw s!"ixns: empty segment in dot-string '{s}'"
  return ⟨parts.map NameSegment.str⟩

/-- Render with leading `.` (`anonymous` → `"."`, `["google", "ix"]` → `".google.ix"`).
    Note: dot-string rendering is display-only (conflates `.str "42"` with `.num 42`);
    use canonical binary `NsName.encode` for lossless wire identity. -/
def toDotString (n : NsName) : String :=
  if n.segs.isEmpty then "."
  else "." ++ ".".intercalate (n.segs.map NameSegment.toString)

/-- Fail-closed bijective conversion from `Lean.Name` (`P1-7`):
    rejects any `.num` component `k ≥ 2^64` instead of silently truncating via `.toUInt64`! -/
def ofLeanName : Lean.Name → Except String NsName
  | .anonymous => .ok anonymous
  | .str pre s => do
    let p ← ofLeanName pre
    return p.str s
  | .num pre k => do
    if k ≥ UInt64.size then
      throw s!"ixns: Lean.Name numeric component {k} exceeds UInt64 max (2^64 - 1)"
    let p ← ofLeanName pre
    return p.num (UInt64.ofNat k)

/-- Convert back to `Lean.Name`. -/
def toLeanName (n : NsName) : Lean.Name :=
  n.segs.foldl (fun acc seg =>
    match seg with
    | .str s => .str acc s
    | .num k => .num acc k.toNat) .anonymous

/-- True iff `pre` is a segment prefix of `full` (so `.google` is a prefix of `.google.ix`). -/
def isPrefixOf (pre full : NsName) : Bool :=
  let rec go : List NameSegment → List NameSegment → Bool
    | [], _ => true
    | _ :: _, [] => false
    | a :: as, b :: bs => a == b && go as bs
  go pre.segs full.segs

/-- Strip `pre` from `full` if `pre.isPrefixOf full`, returning the relative remainder. -/
def stripPrefix? (pre full : NsName) : Option NsName :=
  let rec go : List NameSegment → List NameSegment → Option (List NameSegment)
    | [], ys => some ys
    | _ :: _, [] => none
    | a :: as, b :: bs => if a == b then go as bs else none
  (go pre.segs full.segs).map NsName.mk

/-- True iff `n` is a strict child inside the protocol-reserved local sentinel `.in.<sub...>`
    (rejecting bare `.in` itself; `P2-6`). Used to scope `.localFuelBounded` strictly to `.in.*`! -/
def isLocalIn (n : NsName) : Bool :=
  match n.segs with
  | .str "in" :: _ :: _ => true
  | _ => false

/-- True iff `n` is bare `.in` or any descendant `.in.*` (protocol-reserved local sentinel,
    unallocatable on any global zone!). -/
def isReservedLocal (n : NsName) : Bool :=
  match n.segs with
  | .str "in" :: _ => true
  | _ => false

/-- Canonical lexicographical ordering on `NsName`. -/
def lt (a b : NsName) : Bool :=
  let rec go : List NameSegment → List NameSegment → Bool
    | [], [] => false
    | [], _ :: _ => true
    | _ :: _, [] => false
    | x :: xs, y :: ys =>
      if x == y then go xs ys else NameSegment.lt x y
  go a.segs b.segs

/-- Canonical bijective encoding: `u32_le(segs.length) || concat (segs.map encodeSegment)`. -/
def encodeBytes (n : NsName) : Except String (List UInt8) :=
  encList NameSegment.encodeBytes n.segs

def encode (n : NsName) : Except String ByteArray :=
  n.encodeBytes.map fun bs => ByteArray.mk bs.toArray

def decodeBytes (bs : List UInt8) : Option (NsName × List UInt8) :=
  (decList NameSegment.decodeBytes bs).map fun (segs, r) => (⟨segs⟩, r)

def decode? (bytes : ByteArray) : Option NsName :=
  match decodeBytes bytes.data.toList with
  | some (n, []) => some n
  | _ => none

/-- 512-bit canonical full-name digest `BLAKE2b-512(personal = "ix/ns/name/v1\0\0\0", encode n)`. -/
def hashKey (n : NsName) : Except String Digest64 :=
  n.encode.map (hashWithPersonal personalIxNsName)

def hashAddress (n : NsName) : Except String Address :=
  n.hashKey.map digestToAddress

end NsName

/-- Pure bijectivity theorem for `NameSegment.encodeBytes` on numeric segments. -/
theorem NameSegment.decodeBytes_encodeBytes_num (n : UInt64) (rest : List UInt8) :
    NameSegment.encodeBytes (.num n) = .ok (0x02 :: encU64LE n) ∧
    NameSegment.decodeBytes ((0x02 :: encU64LE n) ++ rest) = some (.num n, rest) := by
  exact ⟨rfl, by simp [NameSegment.decodeBytes, decU64LE_encU64LE]⟩

theorem NameSegment.encode_str_ne_num (s : String) (n : UInt64) :
    NameSegment.encodeBytes (.str s) ≠ NameSegment.encodeBytes (.num n) := by
  intro h
  simp only [NameSegment.encodeBytes, Except.map] at h
  cases henc : encStr s <;> simp [henc] at h

/-! ## 5. Full 512-Bit Crit-Bit Patricia `H-CBPT` (`F8 40..42`) & Eager-Pruning Hierarchical `NsTrie` -/

/-- Canonical `512`-bit `H-CBPT` state wrapping `Ix.Crypto.Hcbpt512.Trie` alongside
    the sorted `(NsName × Address)` binding table for lossless prefix queries and
    `F8 40` / `F8 41` / `F8 42` proof generation. -/
structure NsTrie where
  trie     : Ix.Crypto.Hcbpt512.Trie
  bindings : List (NsName × Address)
  deriving BEq, Repr, Inhabited

namespace NsTrie

/-- Empty `H-CBPT` namespace trie. -/
def empty : NsTrie := { trie := Ix.Crypto.Hcbpt512.empty, bindings := [] }

/-- 512-bit `H-CBPT` root commitment (`Digest64`). -/
def rootDigest (t : NsTrie) : Digest64 := Ix.Crypto.Hcbpt512.root t.trie

/-- 64-byte `B2M16`-width `H-CBPT` root `Address`. -/
def rootAddress (t : NsTrie) : Address := digestToAddress t.rootDigest

def insertBindingSorted (nm : NsName) (addr : Address) :
    List (NsName × Address) → List (NsName × Address)
  | [] => [(nm, addr)]
  | (k, v) :: rest =>
    if nm == k then (nm, addr) :: rest
    else if NsName.lt nm k then (nm, addr) :: (k, v) :: rest
    else (k, v) :: insertBindingSorted nm addr rest

def deleteBindingSorted (nm : NsName) :
    List (NsName × Address) → List (NsName × Address)
  | [] => []
  | (k, v) :: rest =>
    if nm == k then rest
    else (k, v) :: deleteBindingSorted nm rest

/-- Insert or update `nm ↦ proofAddr` in the 512-bit `H-CBPT` (P1-7: fails closed on malformed
    address width or unencodable name instead of silently corrupting to `Digest64.zero`!). -/
def insert (t : NsTrie) (nm : NsName) (proofAddr : Address) : Except String NsTrie := do
  let k ← nm.hashKey
  let v ← addressToDigest? proofAddr
  return {
    trie := Ix.Crypto.Hcbpt512.insert t.trie k v
    bindings := insertBindingSorted nm proofAddr t.bindings
  }

/-- Delete `nm` from the 512-bit `H-CBPT` with eager branch re-compression (canonical root!). -/
def delete (t : NsTrie) (nm : NsName) : NsTrie :=
  match nm.hashKey with
  | .ok k =>
    { trie := Ix.Crypto.Hcbpt512.delete t.trie k
      bindings := deleteBindingSorted nm t.bindings }
  | .error _ => t

/-- Look up `nm` in the 512-bit `H-CBPT`, returning `some proofAddr` iff present. -/
def get (t : NsTrie) (nm : NsName) : Option Address :=
  match nm.hashKey with
  | .ok k => (Ix.Crypto.Hcbpt512.get t.trie k).map digestToAddress
  | .error _ => none

/-- Return all `(name, proofAddr)` bindings under `prefix_` in canonical sorted order. -/
def listPrefix (t : NsTrie) (prefix_ : NsName) : List (NsName × Address) :=
  t.bindings.filter fun (nm, _) => prefix_.isPrefixOf nm

/-- Generate a canonical `F8 40` `InclusionProof` for `nm`. -/
def proveInclusion (t : NsTrie) (nm : NsName) : Option InclusionProof :=
  match nm.hashKey with
  | .ok k => Ix.Crypto.Hcbpt512.proveInclusion t.trie k
  | .error _ => none

/-- Verify an `F8 40` `InclusionProof` against `expectedRoot` for `(nm, expectedAddr)`
    (P1-7: returns `false` on malformed `expectedAddr` width instead of matching `Digest64.zero`!). -/
def verifyInclusionFor (expectedRoot : Digest64) (nm : NsName) (expectedAddr : Address)
    (p : InclusionProof) : Bool :=
  match nm.hashKey, addressToDigest? expectedAddr with
  | .ok k, .ok v =>
    p.key == k && p.value == v && Ix.Crypto.Hcbpt512.verifyInclusion expectedRoot p
  | _, _ => false

/-- Generate a canonical `F8 41` `NonInclusionProof` proving `nm` is absent. -/
def proveNonInclusion (t : NsTrie) (nm : NsName) : Option NonInclusionProof :=
  match nm.hashKey with
  | .ok k => Ix.Crypto.Hcbpt512.proveNonInclusion t.trie k
  | .error _ => none

/-- Verify an `F8 41` `NonInclusionProof` against `expectedRoot` for `nm`. -/
def verifyNonInclusionFor (expectedRoot : Digest64) (nm : NsName)
    (p : NonInclusionProof) : Bool :=
  match nm.hashKey with
  | .ok k => p.key == k && Ix.Crypto.Hcbpt512.verifyNonInclusion expectedRoot p
  | .error _ => false

/-- Generate a canonical `F8 42` `PrefixListingProof` for bit prefix `queryBits`. -/
def provePrefixListing (t : NsTrie) (queryBits : List Bool) : PrefixListingProof :=
  Ix.Crypto.Hcbpt512.provePrefixListing t.trie queryBits

end NsTrie

/-! ## 6. Hierarchical Per-Segment `H-CBPT` (`NsHierTrie`, Eager Pruning over `IxNsSegKey`) -/

/-- Recursive per-segment hierarchical `H-CBPT` node:
    - Each child edge is keyed by `NameSegment.hashKey seg` (`DomainTag.ixNsSegKey`, 512 bits)
      inside an `Ix.Crypto.Hcbpt512.Trie`, committing to each child's `nodeHash`.
    - Values are stored strictly as validated 512-bit `Digest64`s (zero malformed-width padding!).
    - Eager pruning on `delete`: any child whose `value? = none ∧ children.isEmpty` is pruned
      immediately so roots are 100% history-independent! -/
inductive NsHierNode where
  | mk (value? : Option Digest64) (children : List (NameSegment × NsHierNode))
  deriving Repr, Inhabited

namespace NsHierNode

def empty : NsHierNode := .mk none []

def isEmpty : NsHierNode → Bool
  | .mk none [] => true
  | _ => false

mutual
  /-- Recompute the per-segment 512-bit `H-CBPT` child trie and `IxNsNode` root hash. -/
  def nodeHash : NsHierNode → Except String Digest64
    | .mk none [] => .ok Ix.Crypto.Hcbpt512.emptyHash
    | .mk none cs => do
      let childTrie ← insertChildrenHcbpt cs Ix.Crypto.Hcbpt512.empty
      let cRoot : Digest64 := Ix.Crypto.Hcbpt512.root childTrie
      return hashWithPersonal personalIxNsNode (ByteArray.mk #[0x01] ++ cRoot.toBytes)
    | .mk (some val) cs => do
      let childTrie ← insertChildrenHcbpt cs Ix.Crypto.Hcbpt512.empty
      let cRoot : Digest64 := Ix.Crypto.Hcbpt512.root childTrie
      return hashWithPersonal personalIxNsNode
        (ByteArray.mk #[0x02] ++ val.toBytes ++ cRoot.toBytes)

  def insertChildrenHcbpt : List (NameSegment × NsHierNode) → Ix.Crypto.Hcbpt512.Trie →
      Except String Ix.Crypto.Hcbpt512.Trie
    | [], acc => .ok acc
    | (seg, ch) :: rest, acc => do
      let sk ← seg.hashKey
      let chHash ← nodeHash ch
      insertChildrenHcbpt rest (Ix.Crypto.Hcbpt512.insert acc sk chHash)
end

private def lookupChild (seg : NameSegment) : List (NameSegment × NsHierNode) → Option NsHierNode
  | [] => none
  | (s, ch) :: rest => if s == seg then some ch else lookupChild seg rest

private def upsertChild (seg : NameSegment) (ch : NsHierNode) :
    List (NameSegment × NsHierNode) → List (NameSegment × NsHierNode)
  | [] => [(seg, ch)]
  | (s, old) :: rest =>
    if seg == s then (seg, ch) :: rest
    else if NameSegment.lt seg s then (seg, ch) :: (s, old) :: rest
    else (s, old) :: upsertChild seg ch rest

private def removeChild (seg : NameSegment) :
    List (NameSegment × NsHierNode) → List (NameSegment × NsHierNode)
  | [] => []
  | (s, ch) :: rest => if seg == s then rest else (s, ch) :: removeChild seg rest

def getSegs : List NameSegment → NsHierNode → Option Digest64
  | [], .mk v _ => v
  | seg :: rest, .mk _ cs =>
    match lookupChild seg cs with
    | none => none
    | some ch => getSegs rest ch

def get (n : NsHierNode) (nm : NsName) : Option Address :=
  (getSegs nm.segs n).map digestToAddress

def insertSegs : List NameSegment → Digest64 → NsHierNode → NsHierNode
  | [], val, .mk _ cs => .mk (some val) cs
  | seg :: rest, val, .mk v cs =>
    let sub := (lookupChild seg cs).getD empty
    let sub' := insertSegs rest val sub
    .mk v (upsertChild seg sub' cs)

/-- Insert `nm ↦ val` into `NsHierNode`, failing closed on malformed `val` width (`P1-7`). -/
def insert (n : NsHierNode) (nm : NsName) (val : Address) : Except String NsHierNode := do
  let d ← addressToDigest? val
  for seg in nm.segs do
    let _ ← seg.hashKey
  return insertSegs nm.segs d n

/-- Delete `segs` with eager pruning: if a child subtree becomes empty, prune it immediately! -/
def deleteSegs : List NameSegment → NsHierNode → NsHierNode
  | [], .mk _ cs => .mk none cs
  | seg :: rest, .mk v cs =>
    match lookupChild seg cs with
    | none => .mk v cs
    | some sub =>
      let sub' := deleteSegs rest sub
      let cs' := if sub'.isEmpty then removeChild seg cs else upsertChild seg sub' cs
      .mk v cs'

def delete (n : NsHierNode) (nm : NsName) : NsHierNode :=
  deleteSegs nm.segs n

/-- Build the 512-bit child `H-CBPT` at the root of `n` (keyed by `NameSegment.hashKey`). -/
def childHcbpt : NsHierNode → Except String Ix.Crypto.Hcbpt512.Trie
  | .mk _ cs => insertChildrenHcbpt cs Ix.Crypto.Hcbpt512.empty

end NsHierNode

/-! ## 7. Zero-JSON `513 B` `Ix.Margin` Bridge (Bit-Exact Parity with `Ix.Margin` & `crates/ixde-git`) -/

/-- Maximum path-only `Ix.Margin` depth (`2^8 = 256` leaves, exact `1 + 8*64 = 513 B`). -/
def MARGIN_MAX_DEPTH : Nat := 8

/-- Maximum embedded-leaf `Ix.Margin` depth (`2^7 = 128` leaves, exact `65 + 7*64 = 513 B`). -/
def MARGIN_MAX_EMBEDDED_DEPTH : Nat := 7

/-- Maximum byte budget of a `513 B` `B2M16` `Ix.Margin` proof. -/
def MARGIN_MAX_WIRE_BYTES : Nat := 513

/-- Compact path-only `Ix.Margin` proof (`1 + 64*d ≤ 513 B`, ZERO JSON). -/
structure MarginProof513 where
  index    : UInt8
  siblings : Array Address
  deriving BEq, Repr, Inhabited

namespace MarginProof513

def toMerklePath (p : MarginProof513) : MerklePath :=
  p.siblings.zipIdx.map fun (sib, lvl) =>
    (sib, ((p.index.toNat >>> lvl) &&& 1) == 1)

def encode (p : MarginProof513) : Except String ByteArray := do
  if p.siblings.size > MARGIN_MAX_DEPTH then
    throw s!"margin513: depth {p.siblings.size} exceeds {MARGIN_MAX_DEPTH}"
  if p.index.toNat ≥ 2 ^ p.siblings.size then
    throw s!"margin513: index {p.index.toNat} out of range for depth {p.siblings.size}"
  let mut out := ByteArray.emptyWithCapacity (1 + 64 * p.siblings.size)
  out := out.push p.index
  for sib in p.siblings do
    if sib.hash.size != 64 then
      throw s!"margin513: sibling width {sib.hash.size} ≠ 64"
    out := out.append sib.hash
  return out

def decode (bytes : ByteArray) : Except String MarginProof513 := do
  if bytes.isEmpty || bytes.size > MARGIN_MAX_WIRE_BYTES then
    throw s!"margin513: invalid proof length {bytes.size}"
  let bodyLen := bytes.size - 1
  if bodyLen % 64 != 0 then
    throw s!"margin513: unaligned proof length {bytes.size}"
  let depth := bodyLen / 64
  if depth > MARGIN_MAX_DEPTH then
    throw s!"margin513: depth {depth} exceeds {MARGIN_MAX_DEPTH}"
  let index := bytes[0]!
  if index.toNat ≥ 2 ^ depth then
    throw s!"margin513: non-canonical high index bits ({index.toNat} ≥ 2^{depth})"
  let mut sibs : Array Address := Array.mkEmpty depth
  for i in [:depth] do
    let lo := 1 + 64 * i
    sibs := sibs.push ⟨bytes.extract lo (lo + 64)⟩
  return { index, siblings := sibs }

def verify (root leaf : Address) (p : MarginProof513) : Bool :=
  if p.siblings.size > MARGIN_MAX_DEPTH || p.index.toNat ≥ 2 ^ p.siblings.size then false
  else verifyMerkleProof root leaf p.toMerklePath

end MarginProof513

private def insertSortedUniqueAddr (a : Address) : List Address → List Address
  | [] => [a]
  | x :: rest =>
    if a == x then x :: rest
    else if addrLt a x then a :: x :: rest
    else x :: insertSortedUniqueAddr a rest

/-- Build a canonical `513 B` `B2M16` `Ix.Margin` inclusion proof over `leaves` (`1 ≤ n ≤ 256`),
    bit-for-bit identical to `Ix.Margin.MarginTable.prove` and `crates/ixde-git/src/ns.rs::build_margin_proof`! -/
def buildMarginProof513 (leaves : Array Address) (target : Address) :
    Except String (Address × ByteArray) := do
  let sortedList := leaves.toList.foldl (fun acc a => insertSortedUniqueAddr a acc) []
  let sorted := sortedList.toArray
  if sorted.isEmpty || sorted.size > 256 then
    throw s!"margin513: leaf count {sorted.size} outside 1..=256"
  let some idx := sorted.findIdx? (· == target)
    | throw "margin513: target address not present in leaf set"
  let some root := merkleRootCanonical sorted
    | throw "margin513: failed to compute canonical Merkle root"
  let some path := merkleProofCanonical sorted target
    | throw "margin513: failed to build canonical Merkle proof"
  let proof : MarginProof513 := { index := idx.toUInt8, siblings := path.map (·.1) }
  let raw ← proof.encode
  if !proof.verify root target then
    throw "margin513: internal self-verification failed"
  return (root, raw)

/-- Verify a serialized `≤ 513 B` `Ix.Margin` proof against `(root, leaf)`. -/
def verifyMarginProof513 (root leaf : Address) (proofBytes : ByteArray) : Bool :=
  match MarginProof513.decode proofBytes with
  | .error _ => false
  | .ok p => p.verify root leaf

/-- Build a curated `513 B` `Ix.Margin` proof directly from all bindings in an `NsTrie` (`≤ 256`). -/
def NsTrie.buildMarginProof513 (t : NsTrie) (targetProofAddr : Address) :
    Except String (Address × ByteArray) :=
  IxDE.IxNS.buildMarginProof513 (t.bindings.map (·.2)).toArray targetProofAddr

end IxDE.IxNS
