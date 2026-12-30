import IxCCAiur.Compression.Refine.Core
import IxCCAiur.Compression.Refine.Rep.Lists
import IxCCAiur.Compression.Refine.Aggr.Dec
import IxCCAiur.Compression.Refine.Aggr.Slice
import IxCCAiur.Compression.AggregatePure
import IxCCAiur.Compression.WireBridge.DeployedReadU64
import Ix.Address.Pure
import Ix.Cert.Aggr.FixedIxvmKey
import Ix.Cert.MultiStarkSource.Blake3

/-! # 64-byte `B2M16` addresses, digests, and claim contexts (`Refine.Aggr.B2M16Types`)

Additive 64-byte `B2M16` mirror types, heap representations, and pure helpers for
`MultiStark::ix_aggr` (Ix 0.6/1.0 "Bourbaki", 144-byte allowed blob, `B2M16::Address64Ref`,
`B2M16::hash`, `B2M16::pack_digest`, `B2M16::bytes_to_addr`).

Legacy 32-byte BLAKE3 definitions in `AggregatePure`, `ShapesRep`, and `ShapesHash` remain
untouched so all existing outer-STARK / v6-recursion proofs keep compiling unchanged. -/

set_option autoImplicit false

namespace Refine.Aggr.B2M16

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure AggregatePure WireBridge
open MultiStark (F)
open Cryptix.CertiBlake2b (Digest64 Block State)
open IxVM.Refinement.Ingress (bv u64v)

/-! ## 64-byte addresses and their heap representation -/

/-- A 64-byte `B2M16` content address. -/
abbrev Addr64 := Vector UInt8 64

/-- The Aiur pointer target type of `B2M16::Address64Ref = &[UInt8::U8; 64]`. -/
abbrev addr64Ty : Aiur.Ty := .tuple (List.replicate 64 .field)

/-- 64 bytes as a deployed `[UInt8::U8; 64]` tuple value. -/
def addr64V (a : Addr64) : SourceValue F :=
  .tuple (a.toList.map fun b => bv b)

theorem addr64V_type (a : Addr64) : Value.type (addr64V a) = addr64Ty := by
  simp only [addr64V, Value.type, addr64Ty, bv, List.map_map, Function.comp_def,
    List.map_const', Vector.length_toList]

/-- A deployed `B2M16::Address64Ref` pointing in heap `h` to the 64 bytes `a`. -/
def RepAddr64 (h : Heap F) (a : Addr64) (v : SourceValue F) : Prop :=
  ∃ idx, v = .ptr addr64Ty idx ∧ h[idx]? = some (addr64V a)

theorem repAddr64_mono : HeapMono₂ RepAddr64 := by
  intro h₁ h₂ a v ext ⟨idx, hv, hget⟩
  exact ⟨idx, hv, ext.getElem?_eq hget⟩

theorem RepAddr64.mono {h₁ h₂ : Heap F} {a : Addr64} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : RepAddr64 h₁ a v) : RepAddr64 h₂ a v :=
  repAddr64_mono ext r

theorem RepAddr64.load {h : Heap F} {a : Addr64} {v : SourceValue F}
    (r : RepAddr64 h a v) : loadValue h v = .ok (addr64V a) := by
  obtain ⟨idx, rfl, hget⟩ := r
  simp [loadValue, hget, addr64V_type, bind, Except.bind, pure, Except.pure]

theorem RepAddr64.of_snoc {h : Heap F} (a : Addr64) :
    RepAddr64 (h ++ [addr64V a]) a (.ptr addr64Ty h.length) :=
  ⟨h.length, rfl, List.getElem?_concat_length⟩

theorem addr64V_getElem? (a : Addr64) (i : Nat) (hi : i < 64) :
    (a.toList.map fun b => (bv b : SourceValue F))[i]? = some (bv a[i]) := by
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp [Vector.getElem_toList]

theorem projectValue_addr64V (a : Addr64) (i : Nat) (hi : i < 64) :
    projectValue (addr64V a) i = .ok (bv a[i]) := by
  simp [projectValue, addr64V, addr64V_getElem? a i hi, pure, Except.pure]

/-- Construct an `Addr64` from the first 64 bytes of a list (zero-padded if short). -/
def addr64OfList (l : List UInt8) : Addr64 :=
  Vector.ofFn fun i : Fin 64 => l.getD i.val 0

/-- Construct an `Addr64` from two 32-byte vectors. -/
def addr64OfHalves (lo hi : Vector UInt8 32) : Addr64 :=
  Vector.ofFn fun i : Fin 64 =>
    if h : i.val < 32 then lo[i.val] else hi[i.val - 32]

theorem addr64OfList_getElem (l : List UInt8) (i : Nat) (hi : i < 64) :
    (addr64OfList l)[i] = l.getD i 0 := by
  simp [addr64OfList]

theorem addr64OfList_eq_of_ge {l : List UInt8} (hl : 64 ≤ l.length) (i : Nat) (hi : i < 64) :
    (addr64OfList l)[i] = l[i]'(by omega) := by
  simp [addr64OfList, List.getD, List.getElem?_eq_getElem (show i < l.length by omega)]

theorem addr64OfList_toList_eq_take {l : List UInt8} (hl : 64 ≤ l.length) :
    (addr64OfList l).toList = l.take 64 := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hl]
  · intro i hi1 hi2
    rw [Vector.getElem_toList, addr64OfList_eq_of_ge hl i (by simpa using hi1),
      List.getElem_take]

theorem addr64_toList_inj {a b : Addr64} (h : a.toList = b.toList) : a = b := by
  apply Vector.ext
  intro i hi
  have := congrArg (fun xs => xs[i]?) h
  simpa [List.getElem?_eq_getElem (by simp; omega : i < a.toList.length),
    List.getElem?_eq_getElem (by simp; omega : i < b.toList.length),
    Vector.getElem_toList] using this

/-! ## Pure `B2M16` digest, address, 32-byte prefix, and 16-word packing -/

/-- Exact 8-byte little-endian `UInt64` decomposition as a `SourceValue F`. -/
abbrev u64W (w : UInt64) : SourceValue F := u64v w

/-- Deployed `Blake2b512::Digest64 = [UInt64::U64; 8]`. -/
def digest64V (d : Digest64) : SourceValue F :=
  .tuple [u64W d.w0, u64W d.w1, u64W d.w2, u64W d.w3,
          u64W d.w4, u64W d.w5, u64W d.w6, u64W d.w7]

/-- Deployed `Blake2b512::Block128 = [UInt64::U64; 16]`. -/
def block128V (b : Block) : SourceValue F :=
  .tuple [u64W b.m0, u64W b.m1, u64W b.m2, u64W b.m3,
          u64W b.m4, u64W b.m5, u64W b.m6, u64W b.m7,
          u64W b.m8, u64W b.m9, u64W b.m10, u64W b.m11,
          u64W b.m12, u64W b.m13, u64W b.m14, u64W b.m15]

/-- Deployed `[UInt64::U64; 16]` compression state. -/
def state16V (s : State) : SourceValue F :=
  .tuple [u64W s.v0, u64W s.v1, u64W s.v2, u64W s.v3,
          u64W s.v4, u64W s.v5, u64W s.v6, u64W s.v7,
          u64W s.v8, u64W s.v9, u64W s.v10, u64W s.v11,
          u64W s.v12, u64W s.v13, u64W s.v14, u64W s.v15]

/-- The `i`-th little-endian byte of a `UInt64`. -/
def u64Byte (w : UInt64) (i : Nat) : UInt8 :=
  (w >>> (8 * i).toUInt64).toUInt8

/-- Lay out a `Digest64` as a 64-byte `Addr64` (little-endian per word, matching `Digest64.toBytes`
and `B2M16::digest64_to_addr`). -/
def digest64ToAddr64 (d : Digest64) : Addr64 :=
  let ws : Vector UInt64 8 := ⟨#[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7], rfl⟩
  Vector.ofFn fun i : Fin 64 => u64Byte (ws[i.val / 8]'(by omega)) (i.val % 8)

private theorem byteArray_push_toList (b : ByteArray) (x : UInt8) :
    (b.push x).data.toList = b.data.toList ++ [x] := by
  simp [ByteArray.push]

theorem digest64ToAddr64_toList (d : Digest64) :
    (digest64ToAddr64 d).toList = d.toBytes.data.toList := by
  have he : (ByteArray.emptyWithCapacity 64).data.toList = [] := rfl
  unfold Digest64.toBytes
  simp only [List.foldl_cons, List.foldl_nil, Cryptix.CertiBlake2b.pushWord64,
    byteArray_push_toList, he, List.nil_append, List.cons_append]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi : i < 64 := by simpa using hi1
    rw [Vector.getElem_toList]
    simp only [digest64ToAddr64, Vector.getElem_ofFn, u64Byte]
    interval_cases i <;> rfl

/-- First 32 bytes (8 little-endian `u32` words) of a `Digest64`, matching `B2M16::pack_digest`. -/
def digest64Prefix32 (d : Digest64) : Digest32 :=
  { w0 := d.w0.toUInt32
    w1 := (d.w0 >>> 32).toUInt32
    w2 := d.w1.toUInt32
    w3 := (d.w1 >>> 32).toUInt32
    w4 := d.w2.toUInt32
    w5 := (d.w2 >>> 32).toUInt32
    w6 := d.w3.toUInt32
    w7 := (d.w3 >>> 32).toUInt32 }

/-- Pure `B2M16` 64-byte digest of a `List UInt8`. -/
def b2m16Digest (l : List UInt8) : Digest64 :=
  Cryptix.B2M16.root ⟨l.toArray⟩

/-- Pure `B2M16` 64-byte address of a `List UInt8` (`B2M16::bytes_to_addr`). -/
def b2m16Addr (l : List UInt8) : Addr64 :=
  digest64ToAddr64 (b2m16Digest l)

/-- Pure `B2M16` 64-byte address of a `ByteList`. -/
def b2m16BytesToAddr (bs : ByteList) : Addr64 :=
  b2m16Addr (CompressWrapSpec.byteListToUInt8List bs)

/-- First 32 bytes (8 LE `u32` words) of `B2M16` of a `List UInt8`. -/
def b2m16Prefix32 (l : List UInt8) : Digest32 :=
  digest64Prefix32 (b2m16Digest l)

/-- First 32 bytes (8 LE `u32` words) of `B2M16` of a `ByteList`. -/
def b2m16Prefix32Bytes (bs : ByteList) : Digest32 :=
  b2m16Prefix32 (CompressWrapSpec.byteListToUInt8List bs)

/-- Packed 8-word `B2M16` key/statement digest (`B2M16::pack_digest(B2M16::hash(l))`). -/
def b2m16KeyDigest (l : List UInt8) : Digest32Words :=
  packDigest (b2m16Prefix32 l)

/-- Packed 8-word `B2M16` statement digest on `ByteList`. -/
def b2m16StmtDigest (bs : ByteList) : Digest32Words :=
  packDigest (b2m16Prefix32Bytes bs)

/-- All 16 little-endian `u32` words of a 64-byte `Addr64` (matching `FixedIxvmKey::DIGEST_0..15`). -/
def addr64Words16 (a : Addr64) : Vector Nat 16 :=
  Vector.ofFn fun k : Fin 16 =>
    (a[4 * k.val]'(by omega)).toNat +
    256 * (a[4 * k.val + 1]'(by omega)).toNat +
    65536 * (a[4 * k.val + 2]'(by omega)).toNat +
    16777216 * (a[4 * k.val + 3]'(by omega)).toNat

/-- Word `k` (`0 ≤ k < 16`) of `addr64Words16 a`. -/
def addr64Word (a : Addr64) (k : Nat) : Nat :=
  (a.toList.getD (4 * k) 0).toNat +
  256 * (a.toList.getD (4 * k + 1) 0).toNat +
  65536 * (a.toList.getD (4 * k + 2) 0).toNat +
  16777216 * (a.toList.getD (4 * k + 3) 0).toNat

theorem addr64Word_eq (a : Addr64) (k : Fin 16) :
    addr64Word a k.val = (addr64Words16 a)[k.val] := by
  have hgetD : ∀ (i : Nat) (hi : i < 64), a.toList.getD i 0 = a[i] := by
    intro i hi
    simp [List.getD, List.getElem?_eq_getElem (by simp; omega : i < a.toList.length),
      Vector.getElem_toList]
  simp only [addr64Word, addr64Words16, Vector.getElem_ofFn]
  rw [hgetD (4 * k.val) (by omega), hgetD (4 * k.val + 1) (by omega),
    hgetD (4 * k.val + 2) (by omega), hgetD (4 * k.val + 3) (by omega)]

theorem addr64Word_lt (a : Addr64) (k : Nat) : addr64Word a k < 2 ^ 32 := by
  unfold addr64Word
  have h0 := (a.toList.getD (4 * k) 0).toNat_lt
  have h1 := (a.toList.getD (4 * k + 1) 0).toNat_lt
  have h2 := (a.toList.getD (4 * k + 2) 0).toNat_lt
  have h3 := (a.toList.getD (4 * k + 3) 0).toNat_lt
  omega

theorem addr64_eq_of_words16 {a b : Addr64}
    (h : ∀ k : Fin 16, addr64Word a k.val = addr64Word b k.val) : a = b := by
  apply Vector.ext
  intro i hi
  have hk : i / 4 < 16 := by omega
  have hw := h ⟨i / 4, hk⟩
  rw [addr64Word_eq, addr64Word_eq] at hw
  simp only [addr64Words16, Vector.getElem_ofFn] at hw
  have hb0a := (a[4 * (i / 4)]'(by omega)).toNat_lt
  have hb1a := (a[4 * (i / 4) + 1]'(by omega)).toNat_lt
  have hb2a := (a[4 * (i / 4) + 2]'(by omega)).toNat_lt
  have hb3a := (a[4 * (i / 4) + 3]'(by omega)).toNat_lt
  have hb0b := (b[4 * (i / 4)]'(by omega)).toNat_lt
  have hb1b := (b[4 * (i / 4) + 1]'(by omega)).toNat_lt
  have hb2b := (b[4 * (i / 4) + 2]'(by omega)).toNat_lt
  have hb3b := (b[4 * (i / 4) + 3]'(by omega)).toNat_lt
  apply UInt8.toNat_inj.mp
  have hcongr (j : Nat) (hj : j < 64) (he : i = j) (hv : a[j].toNat = b[j].toNat) :
      a[i].toNat = b[i].toNat := by subst he; exact hv
  have hrem : i = 4 * (i / 4) ∨ i = 4 * (i / 4) + 1 ∨
      i = 4 * (i / 4) + 2 ∨ i = 4 * (i / 4) + 3 := by omega
  rcases hrem with heq | heq | heq | heq
  · exact hcongr (4 * (i / 4)) (by omega) heq (by omega)
  · exact hcongr (4 * (i / 4) + 1) (by omega) heq (by omega)
  · exact hcongr (4 * (i / 4) + 2) (by omega) heq (by omega)
  · exact hcongr (4 * (i / 4) + 3) (by omega) heq (by omega)

theorem b2m16KeyDigest_canon (l : List UInt8) : WordsCanon (b2m16KeyDigest l) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact lt_p_of_lt32 (UInt32.toNat_lt _)

theorem b2m16Addr_eq_b2m16Pure (ba : ByteArray) :
    (b2m16Addr ba.data.toList).toList = (_root_.Address.b2m16Pure ba).hash.data.toList := by
  unfold b2m16Addr b2m16Digest _root_.Address.b2m16Pure
  exact digest64ToAddr64_toList _

theorem addr64Word_b2m16Addr_eq_digestWords (ba : ByteArray) (k : Fin 16) :
    addr64Word (b2m16Addr ba.data.toList) k.val =
      (MultiStark.FixedIxvmKey.digestWords (_root_.Address.b2m16Pure ba).hash).getD k.val 0 := by
  have hlist := b2m16Addr_eq_b2m16Pure ba
  have hgetD : ∀ n, (b2m16Addr ba.data.toList).toList.getD n 0 =
      (_root_.Address.b2m16Pure ba).hash.data.getD n 0 := by
    intro n
    rw [hlist, Array.getD_eq_getD_getElem?]
    simp only [List.getD, Array.getElem?_toList]
  unfold addr64Word MultiStark.FixedIxvmKey.digestWords
  fin_cases k <;> simp only [hgetD, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

/-- Equality of full 64-byte `B2M16` addresses implies equality of their 32-byte prefixes. -/
theorem digest64Prefix32_of_addr64_eq {d₁ d₂ : Digest64}
    (h : digest64ToAddr64 d₁ = digest64ToAddr64 d₂) :
    digest64Prefix32 d₁ = digest64Prefix32 d₂ := by
  have hb : ∀ (w : UInt64),
      w.toUInt32.toNat =
        (u64Byte w 0).toNat + 256 * (u64Byte w 1).toNat +
        65536 * (u64Byte w 2).toNat + 16777216 * (u64Byte w 3).toNat ∧
      (w >>> 32).toUInt32.toNat =
        (u64Byte w 4).toNat + 256 * (u64Byte w 5).toNat +
        65536 * (u64Byte w 6).toNat + 16777216 * (u64Byte w 7).toNat := by
    intro w
    have hw : w.toNat < 2 ^ 64 := w.toNat_lt
    simp only [u64Byte, UInt64.toUInt32_toNat, UInt64.toNat_shiftRight, UInt64.toUInt8_toNat,
      Nat.shiftRight_eq_div_pow]
    have hmod : (8 * 0).toUInt64.toNat % 64 = 0 ∧ (8 * 1).toUInt64.toNat % 64 = 8 ∧
      (8 * 2).toUInt64.toNat % 64 = 16 ∧ (8 * 3).toUInt64.toNat % 64 = 24 ∧
      (8 * 4).toUInt64.toNat % 64 = 32 ∧ (8 * 5).toUInt64.toNat % 64 = 40 ∧
      (8 * 6).toUInt64.toNat % 64 = 48 ∧ (8 * 7).toUInt64.toNat % 64 = 56 ∧
      (32 : UInt64).toNat % 64 = 32 := by decide
    simp only [hmod]
    constructor <;> omega
  have hget (i : Nat) (hi : i < 64) : (digest64ToAddr64 d₁)[i] = (digest64ToAddr64 d₂)[i] :=
    congrArg (fun v => v[i]) h
  have hbyte (j k : Nat) (hj : j < 8) (hk : k < 8) :
      u64Byte (#[d₁.w0, d₁.w1, d₁.w2, d₁.w3, d₁.w4, d₁.w5, d₁.w6, d₁.w7][j]'hj) k =
      u64Byte (#[d₂.w0, d₂.w1, d₂.w2, d₂.w3, d₂.w4, d₂.w5, d₂.w6, d₂.w7][j]'hj) k := by
    have := hget (8 * j + k) (by omega)
    simp only [digest64ToAddr64, Vector.getElem_ofFn,
      show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega] at this
    exact this
  have h0 : ∀ k (hk : k < 8), u64Byte d₁.w0 k = u64Byte d₂.w0 k := fun k hk => hbyte 0 k (by omega) hk
  have h1 : ∀ k (hk : k < 8), u64Byte d₁.w1 k = u64Byte d₂.w1 k := fun k hk => hbyte 1 k (by omega) hk
  have h2 : ∀ k (hk : k < 8), u64Byte d₁.w2 k = u64Byte d₂.w2 k := fun k hk => hbyte 2 k (by omega) hk
  have h3 : ∀ k (hk : k < 8), u64Byte d₁.w3 k = u64Byte d₂.w3 k := fun k hk => hbyte 3 k (by omega) hk
  simp only [digest64Prefix32, Digest32.mk.injEq]
  refine ⟨UInt32.toNat_inj.mp ?_, UInt32.toNat_inj.mp ?_, UInt32.toNat_inj.mp ?_,
    UInt32.toNat_inj.mp ?_, UInt32.toNat_inj.mp ?_, UInt32.toNat_inj.mp ?_,
    UInt32.toNat_inj.mp ?_, UInt32.toNat_inj.mp ?_⟩
  · rw [(hb d₁.w0).1, (hb d₂.w0).1, h0 0 (by omega), h0 1 (by omega), h0 2 (by omega), h0 3 (by omega)]
  · rw [(hb d₁.w0).2, (hb d₂.w0).2, h0 4 (by omega), h0 5 (by omega), h0 6 (by omega), h0 7 (by omega)]
  · rw [(hb d₁.w1).1, (hb d₂.w1).1, h1 0 (by omega), h1 1 (by omega), h1 2 (by omega), h1 3 (by omega)]
  · rw [(hb d₁.w1).2, (hb d₂.w1).2, h1 4 (by omega), h1 5 (by omega), h1 6 (by omega), h1 7 (by omega)]
  · rw [(hb d₁.w2).1, (hb d₂.w2).1, h2 0 (by omega), h2 1 (by omega), h2 2 (by omega), h2 3 (by omega)]
  · rw [(hb d₁.w2).2, (hb d₂.w2).2, h2 4 (by omega), h2 5 (by omega), h2 6 (by omega), h2 7 (by omega)]
  · rw [(hb d₁.w3).1, (hb d₂.w3).1, h3 0 (by omega), h3 1 (by omega), h3 2 (by omega), h3 3 (by omega)]
  · rw [(hb d₁.w3).2, (hb d₂.w3).2, h3 4 (by omega), h3 5 (by omega), h3 6 (by omega), h3 7 (by omega)]

theorem b2m16Prefix32_of_addr_eq {a b : List UInt8} (h : b2m16Addr a = b2m16Addr b) :
    b2m16Prefix32 a = b2m16Prefix32 b :=
  digest64Prefix32_of_addr64_eq h

theorem b2m16Prefix32Bytes_of_bytesToAddr_eq {a b : ByteList}
    (h : b2m16BytesToAddr a = b2m16BytesToAddr b) :
    b2m16Prefix32Bytes a = b2m16Prefix32Bytes b :=
  b2m16Prefix32_of_addr_eq h

theorem b2m16KeyDigest_ofBytes (l : List UInt8) :
    b2m16StmtDigest (ofBytes l) = b2m16KeyDigest l := by
  have : CompressWrapSpec.byteListToUInt8List (ofBytes l) = l := by
    induction l with
    | nil => rfl
    | cons b ls ih => simp [ofBytes, CompressWrapSpec.byteListToUInt8List, ih]
  simp [b2m16StmtDigest, b2m16Prefix32Bytes, b2m16KeyDigest, this]

theorem b2m16BytesToAddr_ofBytes (l : List UInt8) :
    b2m16BytesToAddr (ofBytes l) = b2m16Addr l := by
  have : CompressWrapSpec.byteListToUInt8List (ofBytes l) = l := by
    induction l with
    | nil => rfl
    | cons b ls ih => simp [ofBytes, CompressWrapSpec.byteListToUInt8List, ih]
  simp [b2m16BytesToAddr, this]

/-! ## 144-byte allowed blob, 64-byte optional addresses, contexts, and range statements -/

/-- The IxVM key address the 144-byte allowed blob pins: its bytes `0 … 63`. -/
def allowedV64 (blob : List UInt8) : Addr64 := addr64OfList (blob.take 64)

/-- The aggregator key address the 144-byte allowed blob pins: its bytes `72 … 135`. -/
def allowedA64 (blob : List UInt8) : Addr64 := addr64OfList ((blob.drop 72).take 64)

/-- 64-byte `B2M16` allowed-program identity (`144 B`: `ixvm_vk_addr[64] || verify_idx[8] ||
self_vk_addr[64] || aggr_idx[8]`). -/
structure AllowedParams64 where
  ixvmVkAddr : Addr64
  verifyIdx : Nat
  selfVkAddr : Addr64
  aggrIdx : Nat
  deriving BEq, DecidableEq

/-- The enum of deployed `Options::Option<B2M16::Address64Ref>`. -/
def optAddr64Enum : String := Aiur.Library.optionEnumName (.ptr (.array .field 64))

/-- A deployed `Options::Option<B2M16::Address64Ref>`. -/
def RepOptAddr64 (h : Heap F) : Option Addr64 → SourceValue F → Prop
  | none, v => v = .construct optAddr64Enum "None" []
  | some d, v => ∃ p, v = .construct optAddr64Enum "Some" [p] ∧ RepAddr64 h d p

theorem RepOptAddr64.mono {h₁ h₂ : Heap F} {o : Option Addr64} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : RepOptAddr64 h₁ o v) : RepOptAddr64 h₂ o v := by
  cases o with
  | none => exact r
  | some d =>
    obtain ⟨p, rfl, hp⟩ := r
    exact ⟨p, rfl, hp.mono ext⟩

/-- 64-byte `CheckEnv` claim context. -/
structure CheckEnvCtx64 where
  spec : Addr64
  binding : Addr64
  axioms : Option Addr64
  validator : Nat
  deriving BEq, DecidableEq

/-- Deployed 64-byte claim context `(spec, binding, axioms, validator)`. -/
def RepCtx64 (h : Heap F) (c : CheckEnvCtx64) (v : SourceValue F) : Prop :=
  ∃ s b o, v = .tuple [s, b, o, natV c.validator] ∧
    RepAddr64 h c.spec s ∧ RepAddr64 h c.binding b ∧
    RepOptAddr64 h c.axioms o ∧ Canon c.validator

theorem RepCtx64.mono {h₁ h₂ : Heap F} {c : CheckEnvCtx64} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : RepCtx64 h₁ c v) : RepCtx64 h₂ c v := by
  obtain ⟨s, b, o, rfl, hs, hb, ho, hc⟩ := r
  exact ⟨s, b, o, rfl, hs.mono ext, hb.mono ext, ho.mono ext, hc⟩

/-- Compare context bases `(spec, binding, validator)`. -/
def assertSameContextBase64 (c d : CheckEnvCtx64) : Nat :=
  if c.spec = d.spec ∧ c.binding = d.binding ∧ c.validator = d.validator then 1 else 0

/-- Read 64 bytes from a `ByteList` into an `Addr64`. -/
def readAddr64 (s : ByteList) : Option (Addr64 × ByteList) :=
  let rec go : Nat → ByteList → List UInt8 → Option (List UInt8 × ByteList)
    | 0, rest, acc => some (acc.reverse, rest)
    | n + 1, .cons b rest, acc =>
      if b < 256 then go n rest (UInt8.ofNat b :: acc) else none
    | _ + 1, .nil, _ => none
  match go 64 s [] with
  | some (bs, rest) => some (addr64OfList bs, rest)
  | none => none

/-- Read an optional 64-byte address (`0` = none, `1 || addr64` = some). -/
def readOptAddr64 (s : ByteList) : Option (Option Addr64 × ByteList) :=
  let r := readU8 s
  if r.ok == 0 then none
  else if r.val == 0 then some (none, r.rest)
  else if r.val == 1 then
    match readAddr64 r.rest with
    | some (a, rest) => some (some a, rest)
    | none => none
  else none

/-- Parsed 64-byte `CheckEnv` claim. -/
structure ParseCheckEnvOut64 where
  ok : Nat
  ctx : CheckEnvCtx64
  root : Addr64
  assumptions : Option Addr64
  deriving BEq, DecidableEq

/-- Zero 64-byte address. -/
def zeroAddr64 : Addr64 := Vector.replicate 64 0

/-- Default empty `CheckEnvCtx64`. -/
def zeroCtx64 : CheckEnvCtx64 := ⟨zeroAddr64, zeroAddr64, none, 0⟩

/-- Parse a 64-byte `CheckEnv` claim (`229 || 4 || validator || spec[64] || binding[64] ||
opt axioms || root[64] || opt assumptions`). -/
def parseCheckEnv64 (s : ByteList) : ParseCheckEnvOut64 :=
  let r1 := readU8 s
  if r1.ok == 0 || r1.val != 229 then ⟨0, zeroCtx64, zeroAddr64, none⟩ else
  let r2 := readU8 r1.rest
  if r2.ok == 0 || r2.val != 4 then ⟨0, zeroCtx64, zeroAddr64, none⟩ else
  let r3 := readU8 r2.rest
  if r3.ok == 0 || !(r3.val == 3 || r3.val == 4 || r3.val == 5) then
    ⟨0, zeroCtx64, zeroAddr64, none⟩
  else
    match readAddr64 r3.rest with
    | none => ⟨0, zeroCtx64, zeroAddr64, none⟩
    | some (spec, s4) =>
      match readAddr64 s4 with
      | none => ⟨0, zeroCtx64, zeroAddr64, none⟩
      | some (binding, s5) =>
        match readOptAddr64 s5 with
        | none => ⟨0, zeroCtx64, zeroAddr64, none⟩
        | some (ax, s6) =>
          match readAddr64 s6 with
          | none => ⟨0, zeroCtx64, zeroAddr64, none⟩
          | some (root, s7) =>
            match readOptAddr64 s7 with
            | none => ⟨0, zeroCtx64, zeroAddr64, none⟩
            | some (asm, .nil) => ⟨1, ⟨spec, binding, ax, r3.val⟩, root, asm⟩
            | some (_, .cons _ _) => ⟨0, zeroCtx64, zeroAddr64, none⟩

/-- Parsed 64-byte range statement (`82 || batchDigest[64] || lo[8] || hi[8] || residual[24]`). -/
structure ParseRangeOut64 where
  ok : Nat
  batchDigest : Addr64
  lo : U64Bytes
  hi : U64Bytes
  residual : ExtGl
  deriving BEq, DecidableEq

/-- Parse a 64-byte range statement (`Aggregation::aggr_parse_range`). -/
def parseRange64 (s : ByteList) : ParseRangeOut64 :=
  let r0 := readU8 s
  if r0.ok == 0 || r0.val != 82 then ⟨0, zeroAddr64, u64Zero, u64Zero, extZero⟩ else
  match readAddr64 r0.rest with
  | none => ⟨0, zeroAddr64, u64Zero, u64Zero, extZero⟩
  | some (d, s2) =>
    let rlo := readU64LE s2
    if rlo.ok == 0 then ⟨0, zeroAddr64, u64Zero, u64Zero, extZero⟩ else
    let rhi := readU64LE rlo.rest
    if rhi.ok == 0 then ⟨0, zeroAddr64, u64Zero, u64Zero, extZero⟩ else
    let rr0 := readU64LE rhi.rest
    if rr0.ok == 0 then ⟨0, zeroAddr64, u64Zero, u64Zero, extZero⟩ else
    let rr1 := readU64LE rr0.rest
    if rr1.ok == 0 then ⟨0, zeroAddr64, u64Zero, u64Zero, extZero⟩ else
    let rr2 := readU64LE rr1.rest
    if rr2.ok == 0 then ⟨0, zeroAddr64, u64Zero, u64Zero, extZero⟩ else
    match rr2.rest with
    | .cons _ _ => ⟨0, zeroAddr64, u64Zero, u64Zero, extZero⟩
    | .nil =>
      if glLtPBytes rlo.val == 0 || glLtPBytes rhi.val == 0 ||
          glLtPBytes rr0.val == 0 || glLtPBytes rr1.val == 0 || glLtPBytes rr2.val == 0 then
        ⟨0, zeroAddr64, u64Zero, u64Zero, extZero⟩
      else
        ⟨1, d, rlo.val, rhi.val,
          ⟨glValBytes rr0.val, glValBytes rr1.val, glValBytes rr2.val⟩⟩

theorem readAddr64_ofBytes (l : List UInt8) (hl : 64 ≤ l.length) :
    readAddr64 (ofBytes l) = some (addr64OfList (l.take 64), ofBytes (l.drop 64)) := by
  have hgo : ∀ (n : Nat) (xs acc : List UInt8), n ≤ xs.length →
      readAddr64.go n (ofBytes xs) acc =
        some (acc.reverse ++ xs.take n, ofBytes (xs.drop n)) := by
    intro n
    induction n with
    | zero => intro xs acc _; simp [readAddr64.go]
    | succ n ih =>
      intro xs acc hxs
      cases xs with
      | nil => simp at hxs
      | cons b rest =>
        simp only [ofBytes, readAddr64.go, b.toNat_lt, ↓reduceIte, UInt8.ofNat_toNat]
        rw [ih rest (b :: acc) (by simpa using hxs)]
        simp [List.append_assoc]
  unfold readAddr64
  rw [hgo 64 l [] hl]
  simp

theorem parseRange64_valid {bs : ByteList} (h : (parseRange64 bs).ok = 1) :
    CompressWrapSpec.ValidU64Bytes (parseRange64 bs).lo ∧
    CompressWrapSpec.ValidU64Bytes (parseRange64 bs).hi ∧
    glLtPBytes (parseRange64 bs).lo = 1 ∧
    glLtPBytes (parseRange64 bs).hi = 1 := by
  have readU64LE_valid : ∀ {s : ByteList}, (readU64LE s).ok ≠ 0 →
      CompressWrapSpec.ValidU64Bytes (readU64LE s).val := by
    intro s hs
    unfold readU64LE at hs ⊢
    cases s with | nil => simp at hs | cons b0 s1 =>
    cases s1 with | nil => simp at hs | cons b1 s2 =>
    cases s2 with | nil => simp at hs | cons b2 s3 =>
    cases s3 with | nil => simp at hs | cons b3 s4 =>
    cases s4 with | nil => simp at hs | cons b4 s5 =>
    cases s5 with | nil => simp at hs | cons b5 s6 =>
    cases s6 with | nil => simp at hs | cons b6 s7 =>
    cases s7 with | nil => simp at hs | cons b7 s8 =>
    simp only at hs
    split_ifs at hs ⊢ <;> simp_all [CompressWrapSpec.ValidU64Bytes]
  unfold parseRange64 at h ⊢
  dsimp only at h ⊢
  cases h0 : ((readU8 bs).ok == 0 || (readU8 bs).val != 82) <;>
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · cases h1 : readAddr64 (readU8 bs).rest with
    | none => simp [h1] at h
    | some p =>
      rcases p with ⟨d, s2⟩
      simp only [h1] at h ⊢
      cases h2 : ((readU64LE s2).ok == 0) <;>
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · cases h3 : ((readU64LE (readU64LE s2).rest).ok == 0) <;>
          simp only [h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
        · cases h4 : ((readU64LE (readU64LE (readU64LE s2).rest).rest).ok == 0) <;>
            simp only [h4, Bool.false_eq_true, ↓reduceIte] at h ⊢
          · cases h5 : ((readU64LE (readU64LE (readU64LE (readU64LE s2).rest).rest).rest).ok == 0) <;>
              simp only [h5, Bool.false_eq_true, ↓reduceIte] at h ⊢
            · cases h6 : ((readU64LE (readU64LE (readU64LE (readU64LE (readU64LE s2).rest).rest).rest).rest).ok == 0) <;>
                simp only [h6, Bool.false_eq_true, ↓reduceIte] at h ⊢
              · cases h7 : (readU64LE (readU64LE (readU64LE (readU64LE (readU64LE s2).rest).rest).rest).rest).rest with
                | cons _ _ => simp [h7] at h
                | nil =>
                  simp only [h7] at h ⊢
                  cases h8 : (glLtPBytes (readU64LE s2).val == 0 ||
                      glLtPBytes (readU64LE (readU64LE s2).rest).val == 0 ||
                      glLtPBytes (readU64LE (readU64LE (readU64LE s2).rest).rest).val == 0 ||
                      glLtPBytes (readU64LE (readU64LE (readU64LE (readU64LE s2).rest).rest).rest).val == 0 ||
                      glLtPBytes (readU64LE (readU64LE (readU64LE (readU64LE (readU64LE s2).rest).rest).rest).rest).val == 0) <;>
                    simp only [h8, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h8
                    have glLt_eq_one : ∀ u, glLtPBytes u ≠ 0 → glLtPBytes u = 1 := by
                      intro u hu
                      unfold glLtPBytes at hu ⊢
                      dsimp only at hu ⊢
                      split_ifs at hu ⊢ <;> omega
                    exact ⟨readU64LE_valid (beq_eq_false_iff_ne.mp h2),
                      readU64LE_valid (beq_eq_false_iff_ne.mp h3),
                      glLt_eq_one _ h8.1.1.1.1, glLt_eq_one _ h8.1.1.1.2⟩
                  · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
  · cases h

end Refine.Aggr.B2M16
