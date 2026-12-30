module

public import Ix.IxonV6.IxeContainerV6
public import Ix.Cert.Compile
public import Ix.Address.Pure
import all Ix.IxonV6.IxeContainerV6
import all Ix.TagRegistry
import all Ix.Version
import all Ix.Cert.Compile
import all Ix.Merkle

/-!
# SoA `.ixe` v6 Container Round-Trip, Incremental `CompileOverlay`, and Online 18/21 Bridge

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
strictly `[propext, Classical.choice, Quot.sound]`.

Three self-contained certified bridges for the additive `Ix 0.6.0` ("Bourbaki")
SoA `.ixe` v6 container (`[0xE9, 0x00, 0x00, 0x06]`):

1. **Container framing round-trip (`encode_verifyAndReadHeader`).**
   Every valid `IxeContainerV6` encoded by `IxeContainerV6.encode` passes
   `IxeContainerV6.verifyAndReadHeader`, verifying the `[0xE9, 0x00, 0x00, 0x06]`
   header, footer tag mirror, zero reserved words, 64-byte alignment of every
   section and `§D` directory, per-section `B2M16` prefix-32 digests, footer
   `B2M16` digest, strictly-ascending `§2i.addrs`, and `128 B` single-block
   `MerkleV1` `stored_root`.
2. **Incremental `--base` overlay (`CompileOverlay`, `compileOverlay_eq`).**
   Applying a compatible delta environment over a base `Ixon.Env` produces the
   exact order-independent pointwise union on every serialized map (`consts`,
   `blobs`, `anonHints`, `names`, `named`, `comms`), preserving every entry of
   both `base` and `delta`.
3. **Online 18/21 check bridge (`checkReportOnline`, `checkReportSeal`,
   `checkReportOnline_sound`).**
   Splits `Ix.Cert.checkReport`'s 21 checks into the 18 online per-block/per-entry
   checks and the 3 global cross-block recursor/family seal checks
   (`unownedRecursor`, `strayFamilyMember`, `recursorShapeError`), proving
   `checkReportOnline env cenv out = .ok () ∧ checkReportSeal env out blocks = .ok () ↔
   Ix.Cert.checkReport env cenv out blocks = .ok ()`.
-/

public section

namespace Ix.IxonV6.CompileOverlay

open Ixon.V6
open Ix.IxonV6.IxeContainerV6
open Ix.Crypto.Blake2b512

/-! ## 1. Little-Endian Word & `DirEntry64` Round-Trip -/

private theorem byteArray_getElem_push_eq (a : ByteArray) (b : UInt8) :
    (a.push b)[a.size]'(by simp) = b := by
  show (a.data.push b)[a.data.size]'(by simp) = b
  exact Array.getElem_push_eq

private theorem byteArray_getElem_push_lt (a : ByteArray) (b : UInt8) (i : Nat) (hi : i < a.size) :
    (a.push b)[i]'(by simp; omega) = a[i]'hi := by
  show (a.data.push b)[i]'(by simp [ByteArray.size_data]; omega) = a.data[i]'hi
  exact Array.getElem_push_lt hi

private theorem byteArray_getElem_push (a : ByteArray) (b : UInt8) (i : Nat) (hi : i < (a.push b).size) :
    (a.push b)[i]'hi = if h : i < a.size then a[i]'h else b := by
  by_cases h : i < a.size
  · rw [dite_eq_left h]; exact byteArray_getElem_push_lt a b i h
  · rw [dite_eq_right h]
    have heq : i = a.size := by simp [ByteArray.size_push] at hi; omega
    subst heq; exact byteArray_getElem_push_eq a b

private theorem byteArray_append_push (a b : ByteArray) (x : UInt8) :
    (a ++ b).push x = a ++ b.push x := by
  apply ByteArray.ext
  rw [ByteArray.data_push, ByteArray.data_append, ByteArray.data_append, ByteArray.data_push,
    Array.append_push]

private theorem byteArray_extract_extract (a : ByteArray) (i j k l : Nat) :
    (a.extract i j).extract k l = a.extract (i + k) (min (i + l) j) :=
  ByteArray.extract_extract

private theorem byteArray_push_eq_append (a : ByteArray) (x : UInt8) :
    a.push x = a ++ ByteArray.mk #[x] := by
  apply ByteArray.ext
  rw [ByteArray.data_push, ByteArray.data_append, Array.push_eq_append]

private theorem pushU64LE_cat (a : ByteArray) (v : UInt64) :
    pushU64LE a v = a ++ pushU64LE ByteArray.empty v := by
  simp only [pushU64LE, pushWord64, byteArray_push_eq_append, ByteArray.append_assoc,
    ByteArray.empty_append]

private theorem pushU32LE_cat (a : ByteArray) (v : UInt32) :
    pushU32LE a v = a ++ pushU32LE ByteArray.empty v := by
  simp only [pushU32LE, pushWord32, byteArray_push_eq_append, ByteArray.append_assoc,
    ByteArray.empty_append]

private theorem byteArray_extract_split (a : ByteArray) (i : Nat) (h : i ≤ a.size) :
    a.extract 0 i ++ a.extract i a.size = a := by
  apply ByteArray.ext
  apply Array.ext
  · rw [ByteArray.data_append, Array.size_append, ByteArray.data_extract, ByteArray.data_extract,
      Array.size_extract, Array.size_extract]
    have hs : a.data.size = a.size := rfl
    rw [hs]; omega
  · intro k hk1 hk2
    have hsz1 : (a.extract 0 i).data.size = i := by
      rw [ByteArray.data_extract, Array.size_extract]
      have hs : a.data.size = a.size := rfl
      rw [hs]; omega
    by_cases hki : k < i
    · have hl := Array.getElem_append_left (xs := (a.extract 0 i).data) (ys := (a.extract i a.size).data) (i := k)
        (h := by rw [ByteArray.data_append] at hk1; exact hk1) (hlt := by rw [hsz1]; exact hki)
      simpa only [ByteArray.data_append, ByteArray.data_extract, Array.getElem_extract, Nat.zero_add] using hl
    · have hr := Array.getElem_append_right (xs := (a.extract 0 i).data) (ys := (a.extract i a.size).data) (i := k)
        (h := by rw [ByteArray.data_append] at hk1; exact hk1) (hle := by rw [hsz1]; omega)
      simp only [ByteArray.data_append, ByteArray.data_extract] at hr ⊢
      have hidx : i + (k - (a.data.extract 0 i).size) = k := by rw [Array.size_extract]; omega
      simpa only [Array.getElem_extract, hidx] using hr

private theorem byteArray_extract_append_extract (a : ByteArray) {i j k : Nat}
    (hij : i ≤ j) (hjk : j ≤ k) (hka : k ≤ a.size) :
    a.extract i j ++ a.extract j k = a.extract i k := by
  apply ByteArray.ext
  apply Array.ext
  · rw [ByteArray.data_append, Array.size_append, ByteArray.data_extract, ByteArray.data_extract,
      ByteArray.data_extract, Array.size_extract, Array.size_extract, Array.size_extract]
    have hs : a.data.size = a.size := rfl
    rw [hs]; omega
  · intro m hm1 hm2
    have hsz1 : (a.extract i j).data.size = j - i := by
      rw [ByteArray.data_extract, Array.size_extract]
      have hs : a.data.size = a.size := rfl
      rw [hs]; omega
    by_cases hm : m < j - i
    · have hl := Array.getElem_append_left (xs := (a.extract i j).data) (ys := (a.extract j k).data) (i := m)
        (h := by rw [ByteArray.data_append] at hm1; exact hm1) (hlt := by rw [hsz1]; exact hm)
      simpa only [ByteArray.data_append, ByteArray.data_extract, Array.getElem_extract] using hl
    · have hr := Array.getElem_append_right (xs := (a.extract i j).data) (ys := (a.extract j k).data) (i := m)
        (h := by rw [ByteArray.data_append] at hm1; exact hm1) (hle := by rw [hsz1]; omega)
      simp only [ByteArray.data_append, ByteArray.data_extract] at hr ⊢
      have hs : a.data.size = a.size := rfl
      have hidx : j + (m - (a.data.extract i j).size) = i + m := by rw [Array.size_extract, hs]; omega
      simpa only [Array.getElem_extract, hidx] using hr

private theorem nat_lor_shift_eq (n : Nat) (k : Nat) (a b : Nat)
    (ha : a < 2 ^ k) (hb : b * 2 ^ k = n - a) (hdiv : a = n % 2 ^ k) :
    a ||| b * 2 ^ k = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < k
  · have hbt : (b * 2 ^ k).testBit i = false := by
      rw [Nat.testBit_mul_two_pow]
      simp [Nat.not_le.mpr hi]
    rw [hbt, Bool.or_false, hdiv, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  · have hge : k ≤ i := Nat.le_of_not_lt hi
    have hat : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge))
    rw [hat, Bool.false_or, Nat.testBit_mul_two_pow, decide_eq_true hge, Bool.true_and]
    have hq : b = n / 2 ^ k := by
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hle : a ≤ n := by rw [hdiv]; exact Nat.mod_le _ _
      have hn : n = a + b * 2 ^ k := by rw [hb, Nat.add_sub_of_le hle]
      rw [hn, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hq, Nat.testBit_div_two_pow, show i - k + k = i by omega]

private theorem byteOrZero_append_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    byteOrZero (a ++ b) i = a[i]'hi := by
  unfold byteOrZero
  have hlt : i < (a ++ b).size := by simp only [ByteArray.size_append]; omega
  rw [dite_eq_left hlt, ByteArray.getElem_append_left hi]

private theorem byteOrZero_push_self (a : ByteArray) (b : UInt8) :
    byteOrZero (a.push b) a.size = b := by
  unfold byteOrZero
  have hlt : a.size < (a.push b).size := by simp
  rw [dite_eq_left hlt, byteArray_getElem_push_eq]

private theorem byteOrZero_push_lt (a : ByteArray) (b : UInt8) (i : Nat) (hi : i < a.size) :
    byteOrZero (a.push b) i = a[i]'hi := by
  unfold byteOrZero
  have hlt : i < (a.push b).size := by simp; omega
  rw [dite_eq_left hlt, byteArray_getElem_push_lt a b i hi]

private theorem byteOrZero_push_append_self (before : ByteArray) (b : UInt8) (after : ByteArray) :
    byteOrZero (before.push b ++ after) before.size = b := by
  rw [byteOrZero_append_left (before.push b) after before.size (by simp),
    byteArray_getElem_push_eq]

private theorem byteOrZero_push_append_lt (before : ByteArray) (b : UInt8) (after : ByteArray)
    (i : Nat) (hi : i < before.size) :
    byteOrZero (before.push b ++ after) i = before[i]'hi := by
  rw [byteOrZero_append_left (before.push b) after i (by simp; omega),
    byteArray_getElem_push_lt before b i hi]

theorem pushU32LE_size (bs : ByteArray) (v : UInt32) :
    (pushU32LE bs v).size = bs.size + 4 := by
  simp [pushU32LE, pushWord32, ByteArray.size_push]

theorem pushU64LE_size (bs : ByteArray) (v : UInt64) :
    (pushU64LE bs v).size = bs.size + 8 := by
  simp [pushU64LE, pushWord64, ByteArray.size_push]

private theorem u32_reassemble (n : Nat) (hn : n < 4294967296) :
    (((n % 256 ||| (n / 256 % 256) * 256) |||
      (n / 65536 % 256) * 65536) ||| (n / 16777216 % 256) * 16777216) = n := by
  have s1 := nat_lor_shift_eq (n % 65536) 8 (n % 256) (n / 256 % 256) (by omega) (by omega) (by omega)
  have s2 := nat_lor_shift_eq (n % 16777216) 16 (n % 65536) (n / 65536 % 256) (by omega) (by omega) (by omega)
  have s3 := nat_lor_shift_eq n 24 (n % 16777216) (n / 16777216 % 256) (by omega) (by omega) (by omega)
  rw [s1, s2, s3]

private theorem u64_reassemble (n : Nat) (hn : n < 18446744073709551616) :
    (((((((n % 256 ||| (n / 256 % 256) * 256) |||
      (n / 65536 % 256) * 65536) |||
      (n / 16777216 % 256) * 16777216) |||
      (n / 4294967296 % 256) * 4294967296) |||
      (n / 1099511627776 % 256) * 1099511627776) |||
      (n / 281474976710656 % 256) * 281474976710656) |||
      (n / 72057594037927936 % 256) * 72057594037927936) = n := by
  have s1 := nat_lor_shift_eq (n % 65536) 8 (n % 256) (n / 256 % 256) (by omega) (by omega) (by omega)
  have s2 := nat_lor_shift_eq (n % 16777216) 16 (n % 65536) (n / 65536 % 256) (by omega) (by omega) (by omega)
  have s3 := nat_lor_shift_eq (n % 4294967296) 24 (n % 16777216) (n / 16777216 % 256) (by omega) (by omega) (by omega)
  have s4 := nat_lor_shift_eq (n % 1099511627776) 32 (n % 4294967296) (n / 4294967296 % 256) (by omega) (by omega) (by omega)
  have s5 := nat_lor_shift_eq (n % 281474976710656) 40 (n % 1099511627776) (n / 1099511627776 % 256) (by omega) (by omega) (by omega)
  have s6 := nat_lor_shift_eq (n % 72057594037927936) 48 (n % 281474976710656) (n / 281474976710656 % 256) (by omega) (by omega) (by omega)
  have s7 := nat_lor_shift_eq n 56 (n % 72057594037927936) (n / 72057594037927936 % 256) (by omega) (by omega) (by omega)
  rw [s1, s2, s3, s4, s5, s6, s7]

theorem readU32LE_pushU32LE (before : ByteArray) (v : UInt32) (after : ByteArray) :
    readU32LE (pushU32LE before v ++ after) before.size = v := by
  unfold readU32LE pushU32LE pushWord32
  have h0 : byteOrZero ((((before.push v.toUInt8).push (v >>> 8).toUInt8).push
      (v >>> 16).toUInt8).push (v >>> 24).toUInt8 ++ after) before.size = v.toUInt8 := by
    rw [byteOrZero_append_left _ _ _ (by simp [ByteArray.size_push]; omega)]
    rw [byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
      byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
      byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
      byteArray_getElem_push_eq]
  have h1 : byteOrZero ((((before.push v.toUInt8).push (v >>> 8).toUInt8).push
      (v >>> 16).toUInt8).push (v >>> 24).toUInt8 ++ after) (before.size + 1) = (v >>> 8).toUInt8 := by
    rw [byteOrZero_append_left _ _ _ (by simp [ByteArray.size_push])]
    rw [byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
      byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push])]
    simpa [ByteArray.size_push] using byteArray_getElem_push_eq (before.push v.toUInt8) (v >>> 8).toUInt8
  have h2 : byteOrZero ((((before.push v.toUInt8).push (v >>> 8).toUInt8).push
      (v >>> 16).toUInt8).push (v >>> 24).toUInt8 ++ after) (before.size + 2) = (v >>> 16).toUInt8 := by
    rw [byteOrZero_append_left _ _ _ (by simp [ByteArray.size_push])]
    rw [byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push])]
    simpa [ByteArray.size_push] using byteArray_getElem_push_eq ((before.push v.toUInt8).push (v >>> 8).toUInt8) (v >>> 16).toUInt8
  have h3 : byteOrZero ((((before.push v.toUInt8).push (v >>> 8).toUInt8).push
      (v >>> 16).toUInt8).push (v >>> 24).toUInt8 ++ after) (before.size + 3) = (v >>> 24).toUInt8 := by
    rw [byteOrZero_append_left _ _ _ (by simp [ByteArray.size_push])]
    simpa [ByteArray.size_push] using byteArray_getElem_push_eq (((before.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8) (v >>> 24).toUInt8
  rw [h0, h1, h2, h3]
  rw [← UInt32.toNat_inj]
  have hsh : ∀ x : UInt32, ∀ k : Nat, x.toNat =
      x.toNat := fun _ _ => rfl
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight,
    UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.reduceToNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]
  rw [Nat.mod_eq_of_lt (by have := v.toNat_lt; omega : (v.toNat / 256 % 256) * 256 < 4294967296),
    Nat.mod_eq_of_lt (by have := v.toNat_lt; omega : (v.toNat / 65536 % 256) * 65536 < 4294967296),
    Nat.mod_eq_of_lt (by have := v.toNat_lt; omega : (v.toNat / 16777216 % 256) * 16777216 < 4294967296)]
  exact u32_reassemble v.toNat v.toNat_lt

theorem readU64LE_pushU64LE (before : ByteArray) (v : UInt64) (after : ByteArray) :
    readU64LE (pushU64LE before v ++ after) before.size = v := by
  unfold readU64LE word64 pushU64LE pushWord64
  have hstep : ∀ k, k < 8 →
      byteOrZero ((((((((before.push v.toUInt8).push (v >>> 8).toUInt8).push
        (v >>> 16).toUInt8).push (v >>> 24).toUInt8).push (v >>> 32).toUInt8).push
        (v >>> 40).toUInt8).push (v >>> 48).toUInt8).push (v >>> 56).toUInt8 ++ after)
        (before.size + k) = (v >>> (k * 8).toUInt64).toUInt8 := by
    intro k hk
    rw [byteOrZero_append_left _ _ _ (by simp only [ByteArray.size_push]; omega)]
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      rw [byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteArray_getElem_push_eq]
      change v.toUInt8 = (v >>> (0 : UInt64)).toUInt8
      rw [UInt64.shiftRight_zero]
    | succ k => cases k with
      | zero =>
        rw [byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
          byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
          byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
          byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
          byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
          byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push])]
        simpa [ByteArray.size_push] using byteArray_getElem_push_eq (before.push v.toUInt8) (v >>> 8).toUInt8
      | succ k => cases k with
        | zero =>
          rw [byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
            byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
            byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
            byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
            byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push])]
          simpa [ByteArray.size_push] using byteArray_getElem_push_eq ((before.push v.toUInt8).push (v >>> 8).toUInt8) (v >>> 16).toUInt8
        | succ k => cases k with
          | zero =>
            rw [byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
              byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
              byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
              byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push])]
            simpa [ByteArray.size_push] using byteArray_getElem_push_eq (((before.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8) (v >>> 24).toUInt8
          | succ k => cases k with
            | zero =>
              rw [byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
                byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
                byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push])]
              simpa [ByteArray.size_push] using byteArray_getElem_push_eq ((((before.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8) (v >>> 32).toUInt8
            | succ k => cases k with
              | zero =>
                rw [byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push]),
                  byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push])]
                simpa [ByteArray.size_push] using byteArray_getElem_push_eq (((((before.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8).push (v >>> 32).toUInt8) (v >>> 40).toUInt8
              | succ k => cases k with
                | zero =>
                  rw [byteArray_getElem_push_lt _ _ _ (by simp [ByteArray.size_push])]
                  simpa [ByteArray.size_push] using byteArray_getElem_push_eq ((((((before.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8).push (v >>> 32).toUInt8).push (v >>> 40).toUInt8) (v >>> 48).toUInt8
                | succ k => cases k with
                  | zero =>
                    simpa [ByteArray.size_push] using byteArray_getElem_push_eq (((((((before.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8).push (v >>> 32).toUInt8).push (v >>> 40).toUInt8).push (v >>> 48).toUInt8) (v >>> 56).toUInt8
                  | succ _ => omega
  rw [show before.size = before.size + 0 by omega,
    hstep 0 (by decide), hstep 1 (by decide), hstep 2 (by decide), hstep 3 (by decide),
    hstep 4 (by decide), hstep 5 (by decide), hstep 6 (by decide), hstep 7 (by decide)]
  rw [← UInt64.toNat_inj]
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
    UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.reduceToNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (0 * 8).toUInt64.toNat % 64 = 0 by decide,
    show (1 * 8).toUInt64.toNat % 64 = 8 by decide,
    show (2 * 8).toUInt64.toNat % 64 = 16 by decide,
    show (3 * 8).toUInt64.toNat % 64 = 24 by decide,
    show (4 * 8).toUInt64.toNat % 64 = 32 by decide,
    show (5 * 8).toUInt64.toNat % 64 = 40 by decide,
    show (6 * 8).toUInt64.toNat % 64 = 48 by decide,
    show (7 * 8).toUInt64.toNat % 64 = 56 by decide,
    Nat.reduceMod, Nat.reducePow, Nat.div_one]
  have hv := v.toNat_lt
  rw [Nat.mod_eq_of_lt (by omega : (v.toNat / 256 % 256) * 256 < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : (v.toNat / 65536 % 256) * 65536 < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : (v.toNat / 16777216 % 256) * 16777216 < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : (v.toNat / 4294967296 % 256) * 4294967296 < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : (v.toNat / 1099511627776 % 256) * 1099511627776 < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : (v.toNat / 281474976710656 % 256) * 281474976710656 < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : (v.toNat / 72057594037927936 % 256) * 72057594037927936 < 18446744073709551616)]
  exact u64_reassemble v.toNat hv

theorem padTo64_size_mod (bs : ByteArray) : (padTo64 bs).size % 64 = 0 := by
  unfold padTo64 align64; dsimp only
  split
  · rw [ByteArray.size_append]; change (bs.size + (Array.replicate ((bs.size + 63) / 64 * 64 - bs.size) (0 : UInt8)).size) % 64 = 0
    rw [Array.size_replicate]; omega
  · omega

theorem padTo64_size_ge (bs : ByteArray) : bs.size ≤ (padTo64 bs).size := by
  unfold padTo64 align64; dsimp only
  split
  · rw [ByteArray.size_append]; change bs.size ≤ bs.size + (Array.replicate ((bs.size + 63) / 64 * 64 - bs.size) (0 : UInt8)).size
    rw [Array.size_replicate]; omega
  · omega

theorem padTo64_extract_prefix (bs : ByteArray) :
    (padTo64 bs).extract 0 bs.size = bs := by
  unfold padTo64; dsimp only
  split
  · exact ByteArray.extract_append_eq_left rfl
  · exact ByteArray.extract_zero_size

theorem b2m16Prefix32_size (bs : ByteArray) : (b2m16Prefix32 bs).size = 32 := by
  unfold b2m16Prefix32
  have hsz := AddressV1.b2m16Pure_size bs
  simp [ByteArray.size_extract, hsz]

theorem DirEntry64.encode_size (e : DirEntry64) (hp : e.b2m16Prefix32.size = 32) :
    e.encode.size = 64 := by
  unfold DirEntry64.encode
  simp [ByteArray.size_append, pushU32LE_size, pushU64LE_size, ByteArray.size_extract, hp,
    ByteArray.emptyWithCapacity, ByteArray.empty]

theorem DirEntry64.encode_decode (before : ByteArray) (e : DirEntry64) (after : ByteArray)
    (hp : e.b2m16Prefix32.size = 32) :
    DirEntry64.decode (before ++ e.encode ++ after) before.size = .ok e := by
  have hdecomp0 : DirEntry64.encode e =
      pushU64LE (pushU64LE (pushU64LE (pushU32LE (pushU32LE ByteArray.empty e.id)
        e.flags) e.off) e.len) e.count ++ e.b2m16Prefix32.extract 0 32 := rfl
  unfold DirEntry64.decode
  rw [hdecomp0]
  have hfit : ¬ (before.size + 64 >
      (before ++ (pushU64LE (pushU64LE (pushU64LE (pushU32LE (pushU32LE ByteArray.empty e.id)
        e.flags) e.off) e.len) e.count ++ e.b2m16Prefix32.extract 0 32) ++ after).size) := by
    simp only [ByteArray.size_append, pushU32LE_size, pushU64LE_size,
      ByteArray.size_extract, hp, ByteArray.size_empty]
    omega
  simp only [hfit, ↓reduceIte]
  have hpush32 : ∀ (a b : ByteArray) (v : UInt32),
      pushU32LE (a ++ b) v = a ++ pushU32LE b v := by
    intro a b v; simp [pushU32LE, pushWord32, byteArray_append_push]
  have hpush64 : ∀ (a b : ByteArray) (v : UInt64),
      pushU64LE (a ++ b) v = a ++ pushU64LE b v := by
    intro a b v; simp [pushU64LE, pushWord64, byteArray_append_push]
  have hread32 : ∀ (pre : ByteArray) (v : UInt32) (post : ByteArray),
      readU32LE (pre ++ pushU32LE ByteArray.empty v ++ post) pre.size = v := by
    intro pre v post
    have heq : pre ++ pushU32LE ByteArray.empty v = pushU32LE pre v := by
      rw [← hpush32, ByteArray.append_empty]
    rw [heq]; exact readU32LE_pushU32LE pre v post
  have hread64 : ∀ (pre : ByteArray) (v : UInt64) (post : ByteArray),
      readU64LE (pre ++ pushU64LE ByteArray.empty v ++ post) pre.size = v := by
    intro pre v post
    have heq : pre ++ pushU64LE ByteArray.empty v = pushU64LE pre v := by
      rw [← hpush64, ByteArray.append_empty]
    rw [heq]; exact readU64LE_pushU64LE pre v post
  let s0 := pushU32LE ByteArray.empty e.id
  let s1 := pushU32LE ByteArray.empty e.flags
  let s2 := pushU64LE ByteArray.empty e.off
  let s3 := pushU64LE ByteArray.empty e.len
  let s4 := pushU64LE ByteArray.empty e.count
  let s5 := e.b2m16Prefix32.extract 0 32
  have hdeq : before ++ (pushU64LE (pushU64LE (pushU64LE (pushU32LE (pushU32LE ByteArray.empty e.id)
      e.flags) e.off) e.len) e.count ++ e.b2m16Prefix32.extract 0 32) ++ after =
      before ++ s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ after := by
    have h1 : pushU32LE (pushU32LE ByteArray.empty e.id) e.flags = s0 ++ s1 := by
      simpa [s0, s1] using hpush32 s0 ByteArray.empty e.flags
    have h2 : pushU64LE (s0 ++ s1) e.off = s0 ++ s1 ++ s2 := by
      simpa [s2, ByteArray.append_assoc] using hpush64 (s0 ++ s1) ByteArray.empty e.off
    have h3 : pushU64LE (s0 ++ s1 ++ s2) e.len = s0 ++ s1 ++ s2 ++ s3 := by
      simpa [s3, ByteArray.append_assoc] using hpush64 (s0 ++ s1 ++ s2) ByteArray.empty e.len
    have h4 : pushU64LE (s0 ++ s1 ++ s2 ++ s3) e.count = s0 ++ s1 ++ s2 ++ s3 ++ s4 := by
      simpa [s4, ByteArray.append_assoc] using hpush64 (s0 ++ s1 ++ s2 ++ s3) ByteArray.empty e.count
    rw [h1, h2, h3, h4]
    simp [ByteArray.append_assoc, s5]
  rw [hdeq]
  have hs0 : s0.size = 4 := by simp [s0, pushU32LE_size]
  have hs1 : s1.size = 4 := by simp [s1, pushU32LE_size]
  have hs2 : s2.size = 8 := by simp [s2, pushU64LE_size]
  have hs3 : s3.size = 8 := by simp [s3, pushU64LE_size]
  have hs4 : s4.size = 8 := by simp [s4, pushU64LE_size]
  have hs5 : s5.size = 32 := by simp [s5, ByteArray.size_extract, hp]
  have hr0 : readU32LE (before ++ s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ after) before.size = e.id := by
    simpa [ByteArray.append_assoc] using hread32 before e.id (s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ after)
  have hr1 : readU32LE (before ++ s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ after) (before.size + 4) = e.flags := by
    simpa [ByteArray.size_append, hs0, ByteArray.append_assoc] using
      hread32 (before ++ s0) e.flags (s2 ++ s3 ++ s4 ++ s5 ++ after)
  have hr2 : readU64LE (before ++ s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ after) (before.size + 8) = e.off := by
    simpa [ByteArray.size_append, hs0, hs1, Nat.add_assoc, ByteArray.append_assoc] using
      hread64 (before ++ s0 ++ s1) e.off (s3 ++ s4 ++ s5 ++ after)
  have hr3 : readU64LE (before ++ s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ after) (before.size + 16) = e.len := by
    simpa [ByteArray.size_append, hs0, hs1, hs2, Nat.add_assoc, ByteArray.append_assoc] using
      hread64 (before ++ s0 ++ s1 ++ s2) e.len (s4 ++ s5 ++ after)
  have hr4 : readU64LE (before ++ s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ after) (before.size + 24) = e.count := by
    simpa [ByteArray.size_append, hs0, hs1, hs2, hs3, Nat.add_assoc, ByteArray.append_assoc] using
      hread64 (before ++ s0 ++ s1 ++ s2 ++ s3) e.count (s5 ++ after)
  have hr5 : (before ++ s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ after).extract
      (before.size + 32) (before.size + 64) = e.b2m16Prefix32 := by
    have hpre : (before ++ s0 ++ s1 ++ s2 ++ s3 ++ s4).size = before.size + 32 := by
      simp [ByteArray.size_append, hs0, hs1, hs2, hs3, hs4]
    have hmid : ((before ++ s0 ++ s1 ++ s2 ++ s3 ++ s4) ++ s5 ++ after).extract
        (before ++ s0 ++ s1 ++ s2 ++ s3 ++ s4).size
        ((before ++ s0 ++ s1 ++ s2 ++ s3 ++ s4).size + s5.size) = s5 := by
      calc ((before ++ s0 ++ s1 ++ s2 ++ s3 ++ s4) ++ s5 ++ after).extract _ _
          = (s5 ++ after).extract 0 s5.size := by
            rw [show (before ++ s0 ++ s1 ++ s2 ++ s3 ++ s4) ++ s5 ++ after =
              (before ++ s0 ++ s1 ++ s2 ++ s3 ++ s4) ++ (s5 ++ after) by simp [ByteArray.append_assoc]]
            simpa using ByteArray.extract_append_size_add
              (a := before ++ s0 ++ s1 ++ s2 ++ s3 ++ s4) (b := s5 ++ after) (i := 0) (j := s5.size)
        _ = s5 := ByteArray.extract_append_eq_left rfl
    have heq5 : s5 = e.b2m16Prefix32 := by
      simp [s5, ← hp, ByteArray.extract_zero_size]
    rw [hpre, hs5, show before.size + 32 + 32 = before.size + 64 by omega] at hmid
    rw [hmid, heq5]
  rw [hr0, hr1, hr2, hr3, hr4, hr5]
  cases e; rfl

theorem headerBytes_eq : headerBytes = ByteArray.mk #[0xE9, 0x00, 0x00, 0x06] := by
  decide

theorem peekHeader_ixeEnv (tail : ByteArray) :
    Ix.TagRegistry.peekHeader (headerBytes ++ tail) (allowTestOnly := false) =
      .ok ⟨.ixeEnv, some IxVersion.current, 4, none⟩ := by
  have hb0 : 0 < (headerBytes ++ tail).size := by
    rw [headerBytes_eq]; simp [ByteArray.size_append]; change 0 < 4 + tail.size; omega
  have hb1 : 1 < (headerBytes ++ tail).size := by
    rw [headerBytes_eq]; simp [ByteArray.size_append]; change 1 < 4 + tail.size; omega
  have hg0 : (headerBytes ++ tail)[0]'hb0 = 0xE9 := by
    simp only [headerBytes_eq] at hb0 ⊢
    rw [ByteArray.getElem_append_left (by decide)]; decide
  have hg1 : (headerBytes ++ tail)[1]'hb1 = 0x00 := by
    simp only [headerBytes_eq] at hb1 ⊢
    rw [ByteArray.getElem_append_left (by decide)]; decide
  have hv : IxVersion.ofBytesAt? (headerBytes ++ tail) 2 = .ok IxVersion.current := by
    unfold IxVersion.ofBytesAt?
    have h2 : 2 + 1 < (headerBytes ++ tail).size := by
      rw [headerBytes_eq]; simp [ByteArray.size_append]; change 3 < 4 + tail.size; omega
    simp only [headerBytes_eq] at h2 ⊢
    rw [dite_eq_left h2,
      ByteArray.getElem_append_left (by decide),
      ByteArray.getElem_append_left (by decide)]
    rfl
  unfold Ix.TagRegistry.peekHeader
  simp only [hb0, hb1, ↓reduceDIte, hg0, hg1, hv]
  rfl

/-- Exact 32/64-bit representability bounds for an `.ixe` v6 container. -/
structure ContainerBoundsV6 (c : IxeContainerV6) : Prop where
  blobs_size_lt : (c.blobs.foldl (fun acc r => acc + r.bytes.size) 0) < UInt64.size
  consts_size_lt : (c.consts.foldl (fun acc r => acc + r.bytes.size) 0) < UInt64.size
  blobs_count_lt : c.blobs.size * 81 < UInt64.size
  consts_count_lt : c.consts.size * 80 < UInt64.size
  assumptions_count_lt : c.assumptions.size * 64 < UInt64.size
  comms_count_lt : c.comms.size * 192 < UInt64.size
  total_lt : (padTo64 (pushU64LE (pushU32LE headerBytes 0) 0)).size +
    align64 (c.blobs.foldl (fun acc r => acc + r.bytes.size) 0) +
    align64 (c.consts.foldl (fun acc r => acc + r.bytes.size) 0) +
    align64 (c.blobs.size * 81) +
    align64 (c.consts.size * 80) +
    align64 (1 + c.consts.size * 8) +
    align64 (c.roleBinding.map (·.size) |>.getD 0) +
    align64 (c.assumptions.size * 64) +
    align64 (c.consts.size * 9) +
    align64 (c.comms.size * 192) +
    align64 (c.circuitMeta.map (·.size) |>.getD 0) +
    align64 (72 + 10 * 64) + FOOTER_SIZE < UInt64.size

private theorem hash64_size_of_toBytes (d : Digest64) : d.toBytes.size = 64 := by
  unfold Digest64.toBytes
  simp [pushWord64, ByteArray.size_push, ByteArray.emptyWithCapacity, ByteArray.empty]

private theorem leafHashV1_size (a : AddressV1) : (Ix.Merkle.leafHashV1 a).hash.size = 64 := by
  unfold Ix.Merkle.leafHashV1
  simp [hash64_size_of_toBytes]

private theorem nodeHashV1_size (l r : AddressV1) : (Ix.Merkle.nodeHashV1 l r).hash.size = 64 := by
  unfold Ix.Merkle.nodeHashV1
  split <;> simp [hash64_size_of_toBytes]

private theorem reduceLevelV1_all64 (level : Array AddressV1) :
    ∀ x ∈ (Ix.Merkle.reduceLevelV1 level).toList, x.hash.size = 64 := by
  intro x hx
  unfold Ix.Merkle.reduceLevelV1 at hx
  obtain ⟨⟨k, hk⟩, _, rfl⟩ := Array.mem_ofFn.mp (Array.mem_toList_iff.mp hx)
  exact nodeHashV1_size _ _

private theorem buildTreeV1_size : ∀ (level : Array AddressV1),
    0 < level.size → (∀ x ∈ level.toList, x.hash.size = 64) →
    (Ix.Merkle.buildTreeV1 level).hash.size = 64 := by
  intro level
  refine WellFounded.induction (C := fun n : Nat =>
    ∀ level : Array AddressV1, level.size = n → 0 < level.size →
      (∀ x ∈ level.toList, x.hash.size = 64) →
      (Ix.Merkle.buildTreeV1 level).hash.size = 64)
    Nat.lt_wfRel.wf level.size ?_ level rfl
  intro n ih lvl hsz hpos hall
  unfold Ix.Merkle.buildTreeV1
  by_cases h1 : lvl.size ≤ 1
  · simp only [h1, ↓reduceDIte, getElem!_pos lvl 0 hpos]
    exact hall (lvl[0]'hpos) (Array.getElem_mem_toList hpos)
  · simp only [h1, ↓reduceDIte]
    have hlt : (Ix.Merkle.reduceLevelV1 lvl).size < n := by
      simp [Ix.Merkle.reduceLevelV1]; omega
    have hrpos : 0 < (Ix.Merkle.reduceLevelV1 lvl).size := by
      simp [Ix.Merkle.reduceLevelV1]; omega
    exact ih _ hlt (Ix.Merkle.reduceLevelV1 lvl) rfl hrpos (reduceLevelV1_all64 lvl)

theorem merkleV1Root_size (addrs : Array Addr64) : (merkleV1Root addrs).hash.size = 64 := by
  unfold merkleV1Root
  dsimp only
  cases h : Ix.Merkle.merkleRootCanonicalV1 (addrs.map fun a => ⟨a.hash⟩) with
  | none =>
    change (Array.replicate 64 (0 : UInt8)).size = 64
    exact Array.size_replicate
  | some r =>
    dsimp only
    unfold Ix.Merkle.merkleRootCanonicalV1 at h
    dsimp only at h
    let raw := addrs.map fun a => (⟨a.hash⟩ : AddressV1)
    let sorted :=
      if Ix.Merkle.isStrictlySortedAddrsV1 raw then raw
      else Ix.Merkle.dedupSortedAddrsV1 (Ix.Merkle.sortAddrsV1 raw)
    change (if sorted.isEmpty then none
      else if sorted.size == 1 then some (Ix.Merkle.leafHashV1 sorted[0]!)
      else some (Ix.Merkle.buildTreeV1 (sorted.map Ix.Merkle.leafHashV1))) = some r at h
    by_cases hem : sorted.isEmpty = true
    · simp only [hem, ↓reduceIte] at h; cases h
    · simp only [hem, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : (sorted.size == 1) = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at h
        rw [← h]; exact leafHashV1_size _
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        rw [← h]
        refine buildTreeV1_size _ ?_ ?_
        · simp; have hne0 : sorted.size ≠ 0 := fun h0 => hem (Array.isEmpty_iff_size_eq_zero.mpr h0); omega
        · intro x hx
          rw [Array.toList_map, List.mem_map] at hx
          obtain ⟨a, _, rfl⟩ := hx
          exact leafHashV1_size a

private theorem foldl_concat_addr64_size (xs : List Addr64) (init : ByteArray) :
    (∀ a ∈ xs, a.hash.size = 64) →
    (xs.foldl (fun acc a => acc ++ a.hash) init).size = init.size + xs.length * 64 := by
  induction xs generalizing init with
  | nil => intro _; simp
  | cons a as ih =>
    intro h
    rw [List.foldl_cons, ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp only [ByteArray.size_append, h a List.mem_cons_self, List.length_cons]
    omega

private theorem foldl_concat_addr64_extract (xs : List Addr64) (init : ByteArray)
    (h64 : ∀ a ∈ xs, a.hash.size = 64) (j : Nat) (hj : j < xs.length) :
    (xs.foldl (fun acc a => acc ++ a.hash) init).extract
      (init.size + j * 64) (init.size + j * 64 + 64) = (xs[j]'hj).hash := by
  induction xs generalizing init j with
  | nil => cases hj
  | cons a as ih =>
    have ha : a.hash.size = 64 := h64 a List.mem_cons_self
    cases j with
    | zero =>
      simp only [List.foldl_cons, Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero]
      have hrest : ∃ post, (as.foldl (fun acc b => acc ++ b.hash) (init ++ a.hash)) =
          init ++ a.hash ++ post := by
        have : ∀ (ys : List Addr64) (b : ByteArray), ∃ post, ys.foldl (fun acc c => acc ++ c.hash) b = b ++ post := by
          intro ys; induction ys with
          | nil => intro b; exact ⟨ByteArray.empty, by simp⟩
          | cons y ys ihy =>
            intro b; obtain ⟨p, hp⟩ := ihy (b ++ y.hash)
            exact ⟨y.hash ++ p, by rw [List.foldl_cons, hp, ByteArray.append_assoc]⟩
        exact this as (init ++ a.hash)
      obtain ⟨post, hpost⟩ := hrest
      rw [hpost]
      calc (init ++ a.hash ++ post).extract init.size (init.size + 64)
          = (a.hash ++ post).extract 0 a.hash.size := by
            rw [show init ++ a.hash ++ post = init ++ (a.hash ++ post) by simp [ByteArray.append_assoc], ← ha]
            simpa using ByteArray.extract_append_size_add (a := init) (b := a.hash ++ post) (i := 0) (j := a.hash.size)
        _ = a.hash := ByteArray.extract_append_eq_left rfl
    | succ j =>
      simp only [List.foldl_cons, List.getElem_cons_succ]
      have h := ih (init ++ a.hash) (fun b hb => h64 b (List.mem_cons_of_mem _ hb)) j (by simpa using hj)
      have heq : (init ++ a.hash).size + j * 64 = init.size + (j + 1) * 64 := by
        simp only [ByteArray.size_append, ha]; omega
      rwa [heq] at h

private theorem foldl_pushU32LE_size (xs : List UInt32) (init : ByteArray) :
    (xs.foldl pushU32LE init).size = init.size + xs.length * 4 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, pushU32LE_size, List.length_cons]; omega

private theorem foldl_pushU32LE_split (xs : List UInt32) (init : ByteArray) :
    xs.foldl pushU32LE init = init ++ xs.foldl pushU32LE ByteArray.empty := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.foldl_cons, pushU32LE_cat init x,
      ih (pushU32LE ByteArray.empty x), ByteArray.append_assoc]

private theorem readU32LE_foldl_pushU32LE (xs : List UInt32) (pre post : ByteArray)
    (i : Nat) (hi : i < xs.length) :
    readU32LE (pre ++ xs.foldl pushU32LE ByteArray.empty ++ post) (pre.size + i * 4) = xs[i]'hi := by
  induction xs generalizing pre i with
  | nil => cases hi
  | cons x xs ih =>
    rw [List.foldl_cons, foldl_pushU32LE_split xs (pushU32LE ByteArray.empty x)]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero]
      have heq : pre ++ (pushU32LE ByteArray.empty x ++ xs.foldl pushU32LE ByteArray.empty) ++ post =
          pushU32LE pre x ++ (xs.foldl pushU32LE ByteArray.empty ++ post) := by
        rw [pushU32LE_cat pre x]; simp [ByteArray.append_assoc]
      rw [heq]; exact readU32LE_pushU32LE pre x _
    | succ i =>
      simp only [List.getElem_cons_succ]
      have hpre' : (pre ++ pushU32LE ByteArray.empty x).size = pre.size + 4 := by
        simp [ByteArray.size_append, pushU32LE_size]
      have heq : pre ++ (pushU32LE ByteArray.empty x ++ xs.foldl pushU32LE ByteArray.empty) ++ post =
          (pre ++ pushU32LE ByteArray.empty x) ++ xs.foldl pushU32LE ByteArray.empty ++ post := by
        simp [ByteArray.append_assoc]
      rw [heq, show pre.size + (i + 1) * 4 = (pre ++ pushU32LE ByteArray.empty x).size + i * 4 by omega]
      exact ih (pre ++ pushU32LE ByteArray.empty x) i (by simpa using hi)

private theorem foldl_pushU8_size (xs : List UInt8) (init : ByteArray) :
    (xs.foldl ByteArray.push init).size = init.size + xs.length := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, ByteArray.size_push, List.length_cons]; omega

private theorem foldl_pushU8_split (xs : List UInt8) (init : ByteArray) :
    xs.foldl ByteArray.push init = init ++ xs.foldl ByteArray.push ByteArray.empty := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.foldl_cons, byteArray_push_eq_append init x,
      byteArray_push_eq_append ByteArray.empty x, ByteArray.empty_append,
      ih (ByteArray.mk #[x]), ByteArray.append_assoc]

private theorem getElemBang_foldl_pushU8 (xs : List UInt8) (pre post : ByteArray)
    (i : Nat) (hi : i < xs.length) :
    (pre ++ xs.foldl ByteArray.push ByteArray.empty ++ post)[pre.size + i]! = xs[i]'hi := by
  induction xs generalizing pre i with
  | nil => cases hi
  | cons x xs ih =>
    rw [List.foldl_cons, foldl_pushU8_split xs (ByteArray.empty.push x)]
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      have hlt : pre.size < (pre ++ (ByteArray.empty.push x ++ xs.foldl ByteArray.push ByteArray.empty) ++ post).size := by
        simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]; omega
      rw [getElem!_pos (pre ++ (ByteArray.empty.push x ++ xs.foldl ByteArray.push ByteArray.empty) ++ post) pre.size hlt]
      have heq : pre ++ (ByteArray.empty.push x ++ xs.foldl ByteArray.push ByteArray.empty) ++ post =
          pre.push x ++ (xs.foldl ByteArray.push ByteArray.empty ++ post) := by
        rw [byteArray_push_eq_append pre x, byteArray_push_eq_append ByteArray.empty x,
          ByteArray.empty_append]; simp [ByteArray.append_assoc]
      have hlt' : pre.size < (pre.push x ++ (xs.foldl ByteArray.push ByteArray.empty ++ post)).size := by
        rw [← heq]; exact hlt
      calc (pre ++ (ByteArray.empty.push x ++ xs.foldl ByteArray.push ByteArray.empty) ++ post)[pre.size]'hlt
          = (pre.push x ++ (xs.foldl ByteArray.push ByteArray.empty ++ post))[pre.size]'hlt' := by
            congr 1
        _ = (pre.push x)[pre.size]'(by simp) :=
            ByteArray.getElem_append_left (by simp)
        _ = x := byteArray_getElem_push_eq pre x
    | succ i =>
      simp only [List.getElem_cons_succ]
      have hpre' : (pre ++ ByteArray.empty.push x).size = pre.size + 1 := by
        simp [ByteArray.size_append, ByteArray.size_push]
      have heq : pre ++ (ByteArray.empty.push x ++ xs.foldl ByteArray.push ByteArray.empty) ++ post =
          (pre ++ ByteArray.empty.push x) ++ xs.foldl ByteArray.push ByteArray.empty ++ post := by
        simp [ByteArray.append_assoc]
      rw [heq, show pre.size + (i + 1) = (pre ++ ByteArray.empty.push x).size + i by omega]
      exact ih (pre ++ ByteArray.empty.push x) i (by simpa using hi)

private def namePrefixLens : List NameRowV6 → Nat → List Nat
  | [], acc => [acc]
  | r :: rs, acc => acc :: namePrefixLens rs (acc + r.payload.size)

private theorem verifyNamesSection_encodeNamesSection (names : Array NameRowV6)
    (hne : names.size ≠ 0) (hv : namesValid names = true) :
    verifyNamesSection names.size (encodeNamesSection names) = true := by
  have hvalid := hv
  unfold namesValid at hvalid
  simp only [hne, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨hk0, hp0⟩, hpl0⟩, hnsz⟩, htot32⟩, hall⟩
  have hfor_id : ∀ {α β : Type} (xs : Array α) (init : β) (f : α → β → β),
      forIn (m := Id) xs init (fun a b => pure (ForInStep.yield (f a b))) =
        xs.foldl (fun b a => f a b) init := by
    intro α β xs init f
    rw [← Array.forIn_toList, ← Array.foldl_toList]
    induction xs.toList generalizing init with
    | nil => rfl
    | cons x xs ih => rw [List.forIn_cons, List.foldl_cons]; exact ih (f x init)
  -- Express `encodeNamesSection` as 4 independent components: parents, offs, kinds, payloads.
  let parentsList : List UInt32 := names.toList.map (·.parentRank)
  let kindsList : List UInt8 := names.toList.map (·.kind)
  have hpl_len : ∀ (xs : List NameRowV6) (acc : Nat), (namePrefixLens xs acc).length = xs.length + 1 := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons r rs ih => intro acc; simp [namePrefixLens, ih]
  have hpl_head : ∀ (xs : List NameRowV6) (acc : Nat), (namePrefixLens xs acc)[0]'(by rw [hpl_len]; omega) = acc := by
    intro xs; cases xs <;> intro acc <;> rfl
  have hpl_last : ∀ (xs : List NameRowV6) (acc : Nat),
      (namePrefixLens xs acc)[xs.length]'(by rw [hpl_len]; omega) =
        xs.foldl (fun a r => a + r.payload.size) acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons r rs ih => intro acc; simpa [namePrefixLens, List.foldl_cons] using ih (acc + r.payload.size)
  have hpl_step : ∀ (xs : List NameRowV6) (acc : Nat) (i : Nat) (hi : i < xs.length),
      (namePrefixLens xs acc)[i + 1]'(by rw [hpl_len]; omega) =
        (namePrefixLens xs acc)[i]'(by rw [hpl_len]; omega) + (xs[i]'hi).payload.size := by
    intro xs; induction xs with
    | nil => intro _ _ hi; cases hi
    | cons r rs ih =>
      intro acc i hi
      cases i with
      | zero =>
        simp only [namePrefixLens, List.getElem_cons_zero, List.getElem_cons_succ, hpl_head]
      | succ i =>
        simpa [namePrefixLens] using ih (acc + r.payload.size) i (by simpa using hi)
  have hpl_le_last : ∀ (xs : List NameRowV6) (acc : Nat) (i : Nat) (hi : i ≤ xs.length),
      (namePrefixLens xs acc)[i]'(by rw [hpl_len]; omega) ≤
        xs.foldl (fun a r => a + r.payload.size) acc := by
    intro xs; induction xs with
    | nil => intro acc i hi; simp at hi; subst hi; simp [namePrefixLens]
    | cons r rs ih =>
      intro acc i hi
      cases i with
      | zero =>
        simp only [namePrefixLens, List.getElem_cons_zero, List.foldl_cons]
        have h0 := ih (acc + r.payload.size) 0 (Nat.zero_le _)
        rw [hpl_head] at h0; omega
      | succ i =>
        simpa [namePrefixLens, List.foldl_cons] using ih (acc + r.payload.size) i (by simpa using hi)
  let offsList : List UInt32 := (namePrefixLens names.toList 0).map Nat.toUInt32
  let payloadsBA : ByteArray := names.toList.foldl (fun acc r => acc ++ r.payload) ByteArray.empty
  have hpay_sz : ∀ (xs : List NameRowV6) (init : ByteArray),
      (xs.foldl (fun acc r => acc ++ r.payload) init).size =
        xs.foldl (fun acc r => acc + r.payload.size) init.size := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons r rs ih => intro init; rw [List.foldl_cons, List.foldl_cons, ih, ByteArray.size_append]
  have henc_decomp : encodeNamesSection names =
      parentsList.foldl pushU32LE ByteArray.empty ++
      offsList.foldl pushU32LE ByteArray.empty ++
      kindsList.foldl ByteArray.push ByteArray.empty ++
      payloadsBA := by
    have hgen : ∀ (xs : List NameRowV6) (p o k d : ByteArray),
        let st := xs.foldl (fun (st : ByteArray × ByteArray × ByteArray × ByteArray) r =>
          (pushU32LE st.1 r.parentRank, pushU32LE st.2.1 st.2.2.2.size.toUInt32,
           st.2.2.1.push r.kind, st.2.2.2 ++ r.payload)) (p, o, k, d)
        st.1 = (xs.map (·.parentRank)).foldl pushU32LE p ∧
        pushU32LE st.2.1 st.2.2.2.size.toUInt32 = ((namePrefixLens xs d.size).map Nat.toUInt32).foldl pushU32LE o ∧
        st.2.2.1 = (xs.map (·.kind)).foldl ByteArray.push k ∧
        st.2.2.2 = xs.foldl (fun acc r => acc ++ r.payload) d := by
      intro xs; induction xs with
      | nil => intro p o k d; exact ⟨rfl, rfl, rfl, rfl⟩
      | cons r rs ih =>
        intro p o k d
        simp only [List.foldl_cons, List.map_cons, namePrefixLens]
        have h := ih (pushU32LE p r.parentRank) (pushU32LE o d.size.toUInt32)
          (k.push r.kind) (d ++ r.payload)
        rw [ByteArray.size_append] at h
        exact h
    unfold encodeNamesSection
    dsimp only
    rw [← Array.foldl_toList]
    have h := hgen names.toList ByteArray.empty ByteArray.empty ByteArray.empty ByteArray.empty
    rw [ByteArray.size_empty] at h
    change (let st := names.toList.foldl _ (ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty)
      st.1 ++ pushU32LE st.2.1 st.2.2.2.size.toUInt32 ++ st.2.2.1 ++ st.2.2.2) = _
    dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
  have hp_sz : (parentsList.foldl pushU32LE ByteArray.empty).size = names.size * 4 := by
    rw [foldl_pushU32LE_size]; simp [parentsList]
  have ho_sz : (offsList.foldl pushU32LE ByteArray.empty).size = (names.size + 1) * 4 := by
    rw [foldl_pushU32LE_size]; simp [offsList, hpl_len]
  have hk_sz : (kindsList.foldl ByteArray.push ByteArray.empty).size = names.size := by
    rw [foldl_pushU8_size]; simp [kindsList]
  have htot_eq : payloadsBA.size = names.foldl (fun acc r => acc + r.payload.size) 0 := by
    dsimp only [payloadsBA]; rw [hpay_sz, ByteArray.size_empty, ← Array.foldl_toList]
  have htotal_sz : (encodeNamesSection names).size = names.size * 9 + 4 + payloadsBA.size := by
    rw [henc_decomp]
    simp only [ByteArray.size_append, hp_sz, ho_sz, hk_sz]; omega
  have hread_pr : ∀ (i : Nat) (hi : i < names.size),
      readU32LE (encodeNamesSection names) (i * 4) = (names[i]'hi).parentRank := by
    intro i hi
    rw [henc_decomp]
    have h1 := readU32LE_foldl_pushU32LE parentsList ByteArray.empty
      (offsList.foldl pushU32LE ByteArray.empty ++ kindsList.foldl ByteArray.push ByteArray.empty ++ payloadsBA)
      i (by simpa [parentsList] using hi)
    simp only [ByteArray.size_empty, Nat.zero_add, ByteArray.empty_append, ByteArray.append_assoc] at h1 ⊢
    rw [h1]; simp [parentsList]
  have hread_off : ∀ (i : Nat) (hi : i ≤ names.size),
      (readU32LE (encodeNamesSection names) (names.size * 4 + i * 4)).toNat =
        (namePrefixLens names.toList 0)[i]'(by rw [hpl_len]; simp; omega) := by
    intro i hi
    rw [henc_decomp]
    have h1 := readU32LE_foldl_pushU32LE offsList (parentsList.foldl pushU32LE ByteArray.empty)
      (kindsList.foldl ByteArray.push ByteArray.empty ++ payloadsBA)
      i (by simp only [offsList, List.length_map, hpl_len, Array.length_toList]; omega)
    rw [hp_sz] at h1
    have hassoc : parentsList.foldl pushU32LE ByteArray.empty ++
        offsList.foldl pushU32LE ByteArray.empty ++
        kindsList.foldl ByteArray.push ByteArray.empty ++ payloadsBA =
        parentsList.foldl pushU32LE ByteArray.empty ++
        offsList.foldl pushU32LE ByteArray.empty ++
        (kindsList.foldl ByteArray.push ByteArray.empty ++ payloadsBA) := by
      simp [ByteArray.append_assoc]
    rw [hassoc, h1]
    simp only [offsList, List.getElem_map]
    have hlt32 : (namePrefixLens names.toList 0)[i]'(by rw [hpl_len]; simp; omega) < UInt32.size := by
      have hle := hpl_le_last names.toList 0 i (by simpa using hi)
      rw [← Array.foldl_toList] at htot32; omega
    exact Nat.mod_eq_of_lt hlt32
  have hread_k : ∀ (i : Nat) (hi : i < names.size),
      (encodeNamesSection names)[names.size * 8 + 4 + i]! = (names[i]'hi).kind := by
    intro i hi
    rw [henc_decomp]
    have hpre_sz : (parentsList.foldl pushU32LE ByteArray.empty ++
        offsList.foldl pushU32LE ByteArray.empty).size = names.size * 8 + 4 := by
      rw [ByteArray.size_append, hp_sz, ho_sz]; omega
    have h1 := getElemBang_foldl_pushU8 kindsList
      (parentsList.foldl pushU32LE ByteArray.empty ++ offsList.foldl pushU32LE ByteArray.empty)
      payloadsBA i (by simpa [kindsList] using hi)
    rw [hpre_sz] at h1
    rw [h1]; simp [kindsList]
  have hpos : 0 < names.size := Nat.pos_of_ne_zero hne
  unfold verifyNamesSection
  have hneB : (names.size == 0) = false := beq_false_of_ne hne
  have hnot_gt : ¬ (names.size * 9 + 4 > (encodeNamesSection names).size) := by rw [htotal_sz]; omega
  simp only [hneB, Bool.false_eq_true, ↓reduceIte, hnot_gt, Bool.and_eq_true, beq_iff_eq]
  have hdlen : (encodeNamesSection names).size - (names.size * 9 + 4) = payloadsBA.size := by
    rw [htotal_sz]; omega
  rw [hdlen]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa using (hread_pr 0 hpos).trans hp0
  · simpa using (hread_k 0 hpos).trans hk0
  · rw [← UInt32.toNat_inj]
    have h0 := hread_off 0 (Nat.zero_le _)
    simpa [hpl_head] using h0
  · rw [← UInt32.toNat_inj]
    have h1 := hread_off 1 (by omega)
    simp only [Nat.one_mul] at h1
    have hs := hpl_step names.toList 0 0 (by simpa using hpos)
    rw [hpl_head] at hs
    have hp0' : (names.toList[0]'(by simpa using hpos)).payload.size = 0 := by
      simpa using hpl0
    rw [hp0'] at hs
    rw [h1]; exact hs
  · rw [hread_off names.size (Nat.le_refl _)]
    have hlast := hpl_last names.toList 0
    simp only [Array.length_toList] at hlast
    rw [hlast, htot_eq, Array.foldl_toList]
  · rw [Array.all_eq_true]
    intro i hi
    simp only [Array.size_range] at hi
    simp only [Array.getElem_range]
    by_cases hi0 : i = 0
    · subst hi0; rfl
    · simp only [hi0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, beq_iff_eq]
      have hall_i := Array.all_eq_true.mp hall i (by simpa using hi)
      simp only [Array.getElem_range, hi0, ↓reduceIte,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
        getElem!_pos names i hi] at hall_i
      rw [hread_pr i hi, hread_k i hi, hread_off i (Nat.le_of_lt hi),
        hread_off (i + 1) hi, hpl_step names.toList 0 i (by simpa using hi)]
      have hle_last := hpl_le_last names.toList 0 (i + 1) (by simp; omega)
      rw [hpl_step names.toList 0 i (by simpa using hi)] at hle_last
      rw [htot_eq, ← Array.foldl_toList]
      exact ⟨⟨⟨hall_i.2, hall_i.1⟩, Nat.le_add_right _ _⟩, hle_last⟩

/-- A section entry recorded by `IxeContainerV6.encode` that remains intact
under subsequent appends. -/
private structure SectionInv (buf : ByteArray) (e : DirEntry64) : Prop where
  b2m_size : e.b2m16Prefix32.size = 32
  aligned : e.off.toNat % 64 = 0
  bound : e.off.toNat + e.len.toNat ≤ buf.size
  digest : b2m16Prefix32 (buf.extract e.off.toNat (e.off.toNat + e.len.toNat)) = e.b2m16Prefix32
  consts_ok : e.id = SEC_CONSTS_IDX →
    let payload := buf.extract e.off.toNat (e.off.toNat + e.len.toNat)
    e.count.toNat * 80 ≤ payload.size ∧
    Addr64.tableValid (Array.ofFn (n := e.count.toNat) fun ⟨j, _⟩ =>
      ⟨payload.extract (j * 64) (j * 64 + 64)⟩)
  names_ok : e.id = SEC_NAMES →
    verifyNamesSection e.count.toNat (buf.extract e.off.toNat (e.off.toNat + e.len.toNat)) = true

private theorem SectionInv.of_fields {buf : ByteArray} {e : DirEntry64}
    {off len cnt : Nat} {payload : ByteArray}
    (hoff : e.off.toNat = off) (hlen : e.len.toNat = len) (hcnt : e.count.toNat = cnt)
    (hb2m : e.b2m16Prefix32 = b2m16Prefix32 payload)
    (halign : off % 64 = 0) (hbnd : off + len ≤ buf.size)
    (hext : buf.extract off (off + len) = payload)
    (hcid : e.id = SEC_CONSTS_IDX → cnt * 80 ≤ payload.size ∧
      Addr64.tableValid (Array.ofFn (n := cnt) fun ⟨j, _⟩ =>
        ⟨payload.extract (j * 64) (j * 64 + 64)⟩))
    (hnid : e.id = SEC_NAMES → verifyNamesSection cnt payload = true) :
    SectionInv buf e := by
  subst off; subst len; subst cnt
  exact ⟨hb2m ▸ b2m16Prefix32_size payload, halign, hbnd, by rw [hext, hb2m],
    by intro hid; dsimp only; rw [hext]; exact hcid hid,
    by intro hid; rw [hext]; exact hnid hid⟩

private theorem SectionInv.mono {b₁ b₂ : ByteArray} {e : DirEntry64}
    (h : SectionInv b₁ e) (hsz : b₁.size ≤ b₂.size)
    (hpfx : b₂.extract 0 b₁.size = b₁) : SectionInv b₂ e := by
  have hext : b₂.extract e.off.toNat (e.off.toNat + e.len.toNat) =
      b₁.extract e.off.toNat (e.off.toNat + e.len.toNat) := by
    rw [← hpfx, ByteArray.extract_extract]
    simp [Nat.min_eq_left h.bound]
  exact ⟨h.b2m_size, h.aligned, Nat.le_trans h.bound hsz, by rw [hext]; exact h.digest,
    fun hid => by rw [hext]; exact h.consts_ok hid,
    fun hid => by rw [hext]; exact h.names_ok hid⟩

private theorem extract_append_self_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a :=
  ByteArray.extract_append_eq_left rfl

private theorem padTo64_preserves_extract (b : ByteArray) :
    (padTo64 b).extract 0 b.size = b :=
  padTo64_extract_prefix b

set_option maxHeartbeats 1600000 in
/-- **SoA `.ixe` v6 container framing round-trip**: every `IxeContainerV6`
accepted by `encode` (within 32/64-bit wire bounds and with valid sorted tables)
passes `verifyAndReadHeader` cleanly, recovering its exact header flags,
`128 B` single-block `MerkleV1` `stored_root`, and `§D` directory entries. -/
theorem encode_verifyAndReadHeader {c : IxeContainerV6} {bytes : ByteArray}
    (he : IxeContainerV6.encode c = .ok bytes)
    (hfit : bytes.size < UInt64.size) :
    ∃ flags dir,
      IxeContainerV6.verifyAndReadHeader bytes =
        .ok (flags, merkleV1Root (c.consts.map (·.addr)), dir) ∧
      bytes.extract 0 4 = headerBytes ∧
      Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) =
        .ok ⟨.ixeEnv, some IxVersion.current, 4, none⟩ := by
  unfold IxeContainerV6.encode at he
  by_cases hbv : (!Addr64.tableValid (c.blobs.map (·.addr))) = true
  · simp [hbv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at he
  by_cases hcv : (!Addr64.tableValid (c.consts.map (·.addr))) = true
  · simp [hbv, hcv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at he
  by_cases hav : (!Addr64.tableValid c.assumptions) = true
  · simp [hbv, hcv, hav, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at he
  have hconsts_valid : Addr64.tableValid (c.consts.map (·.addr)) = true :=
    by simpa [Bool.not_eq_true'] using hcv
  have hconsts_64 : ∀ a ∈ (c.consts.map (·.addr)).toList, a.hash.size = 64 := by
    unfold Addr64.tableValid at hconsts_valid
    simp only [Bool.and_eq_true] at hconsts_valid
    intro a ha
    have hi := Array.all_eq_true.mp hconsts_valid.1
    rw [Array.mem_toList_iff] at ha
    obtain ⟨i, hi_lt, rfl⟩ := Array.mem_iff_getElem.mp ha
    exact beq_iff_eq.mp (hi i hi_lt)
  -- Track the prefix invariant through each section append using `appendStep`.
  let appendStep (b : ByteArray) (d : Array DirEntry64) (id : UInt32)
      (count : Nat) (payload : ByteArray) : ByteArray × Array DirEntry64 :=
    let aligned := padTo64 b
    let off := aligned.size
    let entry : DirEntry64 := {
      id := id, flags := 0, off := off.toUInt64, len := payload.size.toUInt64,
      count := count.toUInt64, b2m16Prefix32 := b2m16Prefix32 payload
    }
    (padTo64 (aligned ++ payload), d.push entry)
  have hstep : ∀ (b : ByteArray) (d : Array DirEntry64) (id : UInt32)
      (count : Nat) (payload : ByteArray),
      (∀ e ∈ d.toList, SectionInv b e) →
      (id = SEC_CONSTS_IDX → count * 80 ≤ payload.size ∧
        Addr64.tableValid (Array.ofFn (n := count) fun ⟨j, _⟩ =>
          ⟨payload.extract (j * 64) (j * 64 + 64)⟩)) →
      (id = SEC_NAMES → verifyNamesSection count payload = true) →
      let (b', d') := appendStep b d id count payload
      b'.size < UInt64.size →
      count < UInt64.size →
      b.size ≤ b'.size ∧ b'.extract 0 b.size = b ∧
      b'.size % 64 = 0 ∧ (∀ e ∈ d'.toList, SectionInv b' e) := by
    intro b d id count payload hold hcid hnid hsz' hcnt
    let aligned := padTo64 b
    have h1 : b.size ≤ aligned.size := padTo64_size_ge b
    have h2 : aligned.size ≤ (aligned ++ payload).size := by simp [ByteArray.size_append]
    have h3 : (aligned ++ payload).size ≤ (padTo64 (aligned ++ payload)).size := padTo64_size_ge _
    have hle : b.size ≤ (padTo64 (aligned ++ payload)).size := Nat.le_trans h1 (Nat.le_trans h2 h3)
    have hpa : (padTo64 (aligned ++ payload)).extract 0 (aligned ++ payload).size = aligned ++ payload :=
      padTo64_extract_prefix _
    have hpfx : (padTo64 (aligned ++ payload)).extract 0 b.size = b := by
      have hx : ((padTo64 (aligned ++ payload)).extract 0 (aligned ++ payload).size).extract 0 b.size =
          (padTo64 (aligned ++ payload)).extract 0 (min b.size (aligned ++ payload).size) := by
        rw [ByteArray.extract_extract]; simp
      rw [hpa, Nat.min_eq_left (Nat.le_trans h1 h2)] at hx
      rw [← hx]
      have hx2 : ((aligned ++ payload).extract 0 aligned.size).extract 0 b.size =
          (aligned ++ payload).extract 0 (min b.size aligned.size) := by
        rw [ByteArray.extract_extract]; simp
      rw [ByteArray.extract_append_eq_left rfl, Nat.min_eq_left h1] at hx2
      rw [← hx2, padTo64_extract_prefix]
    have hpay_ext : (padTo64 (aligned ++ payload)).extract aligned.size (aligned.size + payload.size) = payload := by
      have hx : ((padTo64 (aligned ++ payload)).extract 0 (aligned ++ payload).size).extract
          aligned.size (aligned.size + payload.size) =
          (padTo64 (aligned ++ payload)).extract aligned.size
            (min (aligned.size + payload.size) (aligned ++ payload).size) := by
        rw [ByteArray.extract_extract]; simp
      rw [hpa, Nat.min_eq_left (by simp [ByteArray.size_append])] at hx
      rw [← hx]
      calc (aligned ++ payload).extract aligned.size (aligned.size + payload.size)
          = payload.extract 0 payload.size := by
            simpa using ByteArray.extract_append_size_add (a := aligned) (b := payload) (i := 0) (j := payload.size)
        _ = payload := ByteArray.extract_zero_size
    have hoff_lt : aligned.size < UInt64.size := Nat.lt_of_le_of_lt (Nat.le_trans h2 h3) hsz'
    have hlen_lt : payload.size < UInt64.size := by
      have : payload.size ≤ (aligned ++ payload).size := by simp [ByteArray.size_append]
      exact Nat.lt_of_le_of_lt (Nat.le_trans this h3) hsz'
    refine ⟨hle, hpfx, padTo64_size_mod _, ?_⟩
    intro e hemem
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hemem
    rcases hemem with heold | rfl
    · exact (hold e heold).mono hle hpfx
    · exact SectionInv.of_fields (Nat.mod_eq_of_lt hoff_lt) (Nat.mod_eq_of_lt hlen_lt)
        (Nat.mod_eq_of_lt hcnt) rfl (padTo64_size_mod b)
        (by change aligned.size + payload.size ≤ (padTo64 (aligned ++ payload)).size
            rw [← ByteArray.size_append]; exact h3)
        hpay_ext hcid hnid
  -- Unwrap the guard checks and apply `hstep` cleanly through the body.
  dsimp only at he
  rw [ite_eq_right (by simp [hbv]), ite_eq_right (by simp [hcv]), ite_eq_right (by simp [hav])] at he
  have he' :
      (let hasCost := c.consts.any (·.cost.isSome)
       let flags : UInt32 :=
         (if c.circuitMeta.isSome then FLAG_HAS_CIRCUIT_META else 0) |||
         (if hasCost then FLAG_HAS_COST_INDEX else 0) |||
         (if c.roleBinding.isSome then FLAG_ROLE_BOUND else 0)
       let buf := padTo64 (pushU64LE (pushU32LE headerBytes flags) 0)
       bytes = bytes) := rfl
  dsimp only [bind, Except.bind] at he
  split at he
  · cases he
  · rename_i u hfor_comms
    by_cases hcs : (!Addr64.strictlyAscending (c.comms.map (·.commit))) = true
    · simp only [hcs, ↓reduceIte] at he; cases he
    · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at he
      by_cases hhc : (c.consts.any (·.cost.isSome) && !c.consts.all (·.cost.isSome)) = true
      · simp only [hhc, ↓reduceIte] at he; cases he
      · simp only [hhc, Bool.false_eq_true, ↓reduceIte] at he
        by_cases hnv : (!namesValid c.names) = true
        · simp only [hnv, ↓reduceIte] at he; cases he
        simp only [hnv, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at he
        have hnames_valid : namesValid c.names = true := by
          simpa [Bool.not_eq_true'] using hnv
        clear he'
        -- Extract `bytes = buf_final ++ footer` where `buf_final` begins with `headerBytes`.
        let pfx0 := headerBytes ++ pushU32LE ByteArray.empty 0
        have hpfx_ok : ∀ (flags : UInt32) (dir : Array DirEntry64) (bufBody : ByteArray),
            let storedRoot := merkleV1Root (c.consts.map (·.addr))
            let buf0 := padTo64 (pushU64LE (pushU32LE headerBytes flags) 0)
            buf0.size ≤ bufBody.size →
            bufBody.extract 0 buf0.size = buf0 →
            (∀ e ∈ dir.toList, SectionInv bufBody e) →
            (∀ e ∈ dir.toList, e.id = SEC_CONSTS_IDX → e.count.toNat = c.consts.size ∧
              (Array.ofFn (n := e.count.toNat) fun ⟨j, _⟩ =>
                ⟨(bufBody.extract e.off.toNat (e.off.toNat + e.len.toNat)).extract (j * 64) (j * 64 + 64)⟩) =
                c.consts.map (·.addr)) →
            (dir.filter (fun e => e.id == SEC_CONSTS_IDX)).size = 1 →
            dir.size < UInt32.size →
            let dirBytes := (dir.foldl (fun acc e => acc ++ e.encode)
              (pushU32LE (pushU32LE ByteArray.empty dir.size.toUInt32) 0 ++ storedRoot.hash))
            let dirOff := (padTo64 bufBody).size
            let dirLen := dirBytes.size
            let bufFinal := padTo64 (padTo64 bufBody ++ dirBytes)
            let footerCore := pushU32LE (pushU32LE (pushU64LE (pushU64LE ByteArray.empty dirOff.toUInt64) dirLen.toUInt64) c.mainRank) flags
            let footer := footerCore ++ b2m16Prefix32 (footerCore ++ storedRoot.hash) ++ headerBytes ++ pushU32LE ByteArray.empty 0
            (bufFinal ++ footer).size < UInt64.size →
            IxeContainerV6.verifyAndReadHeader (bufFinal ++ footer) = .ok (flags, storedRoot, dir) ∧
              (bufFinal ++ footer).extract 0 4 = headerBytes ∧
              Ix.TagRegistry.peekHeader (bufFinal ++ footer) (allowTestOnly := false) =
                .ok ⟨.ixeEnv, some IxVersion.current, 4, none⟩ := by
          intro flags dir bufBody storedRoot buf0 hle0 hpfx0 hinv hci h1ci hdir32 dirBytes dirOff dirLen bufFinal footerCore footer htot
          have hsr64 : storedRoot.hash.size = 64 := merkleV1Root_size _
          have hdir_sz : dirBytes.size = 72 + dir.size * 64 := by
            have hf : ∀ (xs : List DirEntry64) (init : ByteArray),
                (∀ e ∈ xs, e.b2m16Prefix32.size = 32) →
                (xs.foldl (fun acc e => acc ++ e.encode) init).size = init.size + xs.length * 64 := by
              intro xs; induction xs with
              | nil => intro init _; simp
              | cons e es ih =>
                intro init h
                rw [List.foldl_cons, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
                simp only [ByteArray.size_append, DirEntry64.encode_size e (h e List.mem_cons_self), List.length_cons]; omega
            dsimp only [dirBytes]
            rw [← Array.foldl_toList, hf dir.toList _ (fun e he => (hinv e he).b2m_size)]
            simp [ByteArray.size_append, pushU32LE_size, hsr64, Array.length_toList]
          have hft_sz : footer.size = FOOTER_SIZE := by
            simp [footer, footerCore, FOOTER_SIZE, ByteArray.size_append, pushU64LE_size,
              pushU32LE_size, b2m16Prefix32_size, headerBytes_eq]; rfl
          have hbuf0_sz : buf0.size = 64 := by
            have hp : (pushU64LE (pushU32LE headerBytes flags) 0).size = 16 := by
              rw [pushU64LE_size, pushU32LE_size, headerBytes_eq]; rfl
            unfold buf0 padTo64 align64; dsimp only; rw [hp]
            rw [ite_eq_left (by decide), ByteArray.size_append, hp]
            change 16 + (Array.replicate ((16 + 63) / 64 * 64 - 16) (0 : UInt8)).size = 64
            rw [Array.size_replicate]
          have hdirOff_ge : bufBody.size ≤ dirOff := padTo64_size_ge bufBody
          have hdirOff_le : dirOff + dirLen ≤ bufFinal.size :=
            Nat.le_trans (by simp [dirOff, dirLen, ByteArray.size_append]) (padTo64_size_ge _)
          have hhdr_ext : (bufFinal ++ footer).extract 0 4 = headerBytes := by
            have h0 : 4 ≤ buf0.size := by omega
            have h1 : buf0.extract 0 4 = headerBytes := by
              have hpre : (pushU64LE (pushU32LE headerBytes flags) 0).size = 16 := by
                rw [pushU64LE_size, pushU32LE_size, headerBytes_eq]; rfl
              have hx := byteArray_extract_extract buf0 0 16 0 4
              simp only [Nat.add_zero, show min 4 16 = 4 by decide] at hx
              rw [show buf0.extract 0 16 = pushU64LE (pushU32LE headerBytes flags) 0 by
                simpa [hpre] using padTo64_extract_prefix (pushU64LE (pushU32LE headerBytes flags) 0)] at hx
              rw [← hx]
              have hp1 : pushU64LE (pushU32LE headerBytes flags) 0 =
                  headerBytes ++ (pushU32LE ByteArray.empty flags ++ pushU64LE ByteArray.empty 0) := by
                rw [pushU64LE_cat, pushU32LE_cat, ByteArray.append_assoc]
              rw [hp1]
              exact ByteArray.extract_append_eq_left (by rw [headerBytes_eq]; decide)
            have h2 : bufBody.extract 0 4 = buf0.extract 0 4 := by
              have hx := byteArray_extract_extract bufBody 0 buf0.size 0 4
              simp only [Nat.add_zero, show min 4 buf0.size = 4 by omega] at hx
              rw [hpfx0] at hx; exact hx.symm
            have h3 : (padTo64 bufBody).extract 0 4 = bufBody.extract 0 4 := by
              have hx := byteArray_extract_extract (padTo64 bufBody) 0 bufBody.size 0 4
              simp only [Nat.add_zero, show min 4 bufBody.size = 4 by omega] at hx
              rw [padTo64_extract_prefix] at hx; exact hx.symm
            have h4 : bufFinal.extract 0 4 = (padTo64 bufBody).extract 0 4 := by
              have hpa : bufFinal.extract 0 (dirOff + dirLen) = padTo64 bufBody ++ dirBytes := by
                simpa [bufFinal, dirOff, dirLen, ByteArray.size_append] using padTo64_extract_prefix (padTo64 bufBody ++ dirBytes)
              have hx := byteArray_extract_extract bufFinal 0 (dirOff + dirLen) 0 4
              simp only [Nat.add_zero, show min 4 (dirOff + dirLen) = 4 by omega] at hx
              rw [hpa] at hx
              rw [← hx]
              have hx2 := byteArray_extract_extract (padTo64 bufBody ++ dirBytes) 0 dirOff 0 4
              rw [Nat.zero_add, show min (0 + 4) dirOff = 4 by omega] at hx2
              rw [ByteArray.extract_append_eq_left rfl] at hx2
              exact hx2.symm
            have h5 : (bufFinal ++ footer).extract 0 4 = bufFinal.extract 0 4 := by
              have hx := byteArray_extract_extract (bufFinal ++ footer) 0 bufFinal.size 0 4
              simp only [Nat.add_zero, show min 4 bufFinal.size = 4 by omega] at hx
              rw [ByteArray.extract_append_eq_left rfl] at hx
              exact hx.symm
            rw [h5, h4, h3, h2, h1]
          have hpeek : Ix.TagRegistry.peekHeader (bufFinal ++ footer) (allowTestOnly := false) =
              .ok ⟨.ixeEnv, some IxVersion.current, 4, none⟩ := by
            have hsplit : bufFinal ++ footer = headerBytes ++ (bufFinal ++ footer).extract 4 (bufFinal ++ footer).size := by
              rw [← hhdr_ext]
              exact (byteArray_extract_split (bufFinal ++ footer) 4 (by simp [ByteArray.size_append]; omega)).symm
            rw [hsplit]
            exact peekHeader_ixeEnv _
          have hbuf_sz_ge : 64 + FOOTER_SIZE ≤ (bufFinal ++ footer).size := by
            simp only [ByteArray.size_append, hft_sz]; omega
          have hdirOff_lt : dirOff < UInt64.size := by
            have : dirOff ≤ (bufFinal ++ footer).size := by simp [ByteArray.size_append]; omega
            omega
          have hdirLen_lt : dirLen < UInt64.size := by
            have : dirLen ≤ (bufFinal ++ footer).size := by simp [ByteArray.size_append]; omega
            omega
          refine ⟨?_, hhdr_ext, hpeek⟩
          unfold IxeContainerV6.verifyAndReadHeader
          have hnot_small : ¬ ((bufFinal ++ footer).size < 64 + FOOTER_SIZE) := by omega
          simp only [hnot_small, ↓reduceIte, hpeek]
          -- Verify prefix fields (`flags`, `reserved = 0`), footer fields, `§D` directory header, and entries.
          have hpfx16 : (bufFinal ++ footer).extract 0 16 =
              headerBytes ++ pushU32LE ByteArray.empty flags ++ pushU64LE ByteArray.empty 0 := by
            have h1 : buf0.extract 0 16 =
                headerBytes ++ pushU32LE ByteArray.empty flags ++ pushU64LE ByteArray.empty 0 := by
              have hpre : (pushU64LE (pushU32LE headerBytes flags) 0).size = 16 := by
                simp [pushU64LE_size, pushU32LE_size, headerBytes_eq]; decide
              have hx : buf0.extract 0 16 = pushU64LE (pushU32LE headerBytes flags) 0 := by
                simpa [hpre] using padTo64_extract_prefix (pushU64LE (pushU32LE headerBytes flags) 0)
              rw [hx, pushU64LE_cat, pushU32LE_cat]
            have h2 : (bufFinal ++ footer).extract 0 16 = buf0.extract 0 16 := by
              have hx := byteArray_extract_extract (bufFinal ++ footer) 0 bufFinal.size 0 16
              simp only [Nat.add_zero, show min 16 bufFinal.size = 16 by omega] at hx
              rw [ByteArray.extract_append_eq_left rfl] at hx
              rw [← hx]
              have hx2 := byteArray_extract_extract bufFinal 0 (dirOff + dirLen) 0 16
              simp only [Nat.add_zero, show min 16 (dirOff + dirLen) = 16 by omega] at hx2
              rw [show bufFinal.extract 0 (dirOff + dirLen) = padTo64 bufBody ++ dirBytes by
                simpa [bufFinal, dirOff, dirLen, ByteArray.size_append] using padTo64_extract_prefix (padTo64 bufBody ++ dirBytes)] at hx2
              rw [← hx2]
              have hx3 := byteArray_extract_extract (padTo64 bufBody ++ dirBytes) 0 dirOff 0 16
              rw [Nat.zero_add, show min (0 + 16) dirOff = 16 by omega] at hx3
              rw [ByteArray.extract_append_eq_left rfl] at hx3
              rw [← hx3]
              have hx4 := byteArray_extract_extract (padTo64 bufBody) 0 bufBody.size 0 16
              simp only [Nat.add_zero, show min 16 bufBody.size = 16 by omega] at hx4
              rw [padTo64_extract_prefix] at hx4
              rw [← hx4]
              have hx5 := byteArray_extract_extract bufBody 0 buf0.size 0 16
              simp only [Nat.add_zero, show min 16 buf0.size = 16 by omega] at hx5
              rw [hpfx0] at hx5
              exact hx5.symm
            rw [h2, h1]
          have hfl_read : readU32LE (bufFinal ++ footer) 4 = flags := by
            have heq : (bufFinal ++ footer) =
                (headerBytes ++ pushU32LE ByteArray.empty flags) ++
                  (pushU64LE ByteArray.empty 0 ++ (bufFinal ++ footer).extract 16 (bufFinal ++ footer).size) := by
              have hfull := byteArray_extract_split (bufFinal ++ footer) 16 (by omega)
              rw [hpfx16] at hfull; simpa [ByteArray.append_assoc] using hfull.symm
            rw [heq]
            have h0 : headerBytes.size = 4 := by rw [headerBytes_eq]; rfl
            rw [← pushU32LE_cat headerBytes flags, ← h0]
            exact readU32LE_pushU32LE headerBytes flags _
          have hres_read : readU64LE (bufFinal ++ footer) 8 = 0 := by
            have heq : (bufFinal ++ footer) =
                pushU64LE (headerBytes ++ pushU32LE ByteArray.empty flags) 0 ++
                  (bufFinal ++ footer).extract 16 (bufFinal ++ footer).size := by
              have hfull := byteArray_extract_split (bufFinal ++ footer) 16 (by omega)
              rw [hpfx16, ← pushU64LE_cat] at hfull
              exact hfull.symm
            rw [heq]
            have hsz8 : (headerBytes ++ pushU32LE ByteArray.empty flags).size = 8 := by
              rw [ByteArray.size_append, pushU32LE_size, headerBytes_eq]; rfl
            rw [← hsz8]
            exact readU64LE_pushU64LE _ 0 _
          have hfOff : (bufFinal ++ footer).size - FOOTER_SIZE = bufFinal.size := by
            simp [ByteArray.size_append, hft_sz]
          have hfc_sz : footerCore.size = 24 := by
            simp [footerCore, pushU32LE_size, pushU64LE_size]
          have hfc_eq : footerCore = pushU64LE ByteArray.empty dirOff.toUInt64 ++
              pushU64LE ByteArray.empty dirLen.toUInt64 ++
              pushU32LE ByteArray.empty c.mainRank ++
              pushU32LE ByteArray.empty flags := by
            dsimp only [footerCore]
            rw [pushU32LE_cat _ flags, pushU32LE_cat _ c.mainRank, pushU64LE_cat _ dirLen.toUInt64]
          have hf_dirOff : readU64LE (bufFinal ++ footer) bufFinal.size = dirOff.toUInt64 := by
            have heq : bufFinal ++ footer = pushU64LE bufFinal dirOff.toUInt64 ++
                (pushU64LE ByteArray.empty dirLen.toUInt64 ++ pushU32LE ByteArray.empty c.mainRank ++
                  pushU32LE ByteArray.empty flags ++ b2m16Prefix32 (footerCore ++ storedRoot.hash) ++
                  headerBytes ++ pushU32LE ByteArray.empty 0) := by
              rw [pushU64LE_cat]; simp [footer, hfc_eq, ByteArray.append_assoc]
            rw [heq]; exact readU64LE_pushU64LE _ _ _
          have hf_dirLen : readU64LE (bufFinal ++ footer) (bufFinal.size + 8) = dirLen.toUInt64 := by
            let pre := bufFinal ++ pushU64LE ByteArray.empty dirOff.toUInt64
            have hpsz : pre.size = bufFinal.size + 8 := by simp [pre, ByteArray.size_append, pushU64LE_size]
            have heq : bufFinal ++ footer = pushU64LE pre dirLen.toUInt64 ++
                (pushU32LE ByteArray.empty c.mainRank ++ pushU32LE ByteArray.empty flags ++
                  b2m16Prefix32 (footerCore ++ storedRoot.hash) ++ headerBytes ++ pushU32LE ByteArray.empty 0) := by
              rw [pushU64LE_cat]; simp [pre, footer, hfc_eq, ByteArray.append_assoc]
            rw [← hpsz, heq]; exact readU64LE_pushU64LE _ _ _
          have hf_main : readU32LE (bufFinal ++ footer) (bufFinal.size + 16) = c.mainRank := by
            let pre := bufFinal ++ pushU64LE ByteArray.empty dirOff.toUInt64 ++ pushU64LE ByteArray.empty dirLen.toUInt64
            have hpsz : pre.size = bufFinal.size + 16 := by simp [pre, ByteArray.size_append, pushU64LE_size]
            have heq : bufFinal ++ footer = pushU32LE pre c.mainRank ++
                (pushU32LE ByteArray.empty flags ++ b2m16Prefix32 (footerCore ++ storedRoot.hash) ++
                  headerBytes ++ pushU32LE ByteArray.empty 0) := by
              rw [pushU32LE_cat]; simp [pre, footer, hfc_eq, ByteArray.append_assoc]
            rw [← hpsz, heq]; exact readU32LE_pushU32LE _ _ _
          have hf_flags : readU32LE (bufFinal ++ footer) (bufFinal.size + 20) = flags := by
            let pre := bufFinal ++ pushU64LE ByteArray.empty dirOff.toUInt64 ++
              pushU64LE ByteArray.empty dirLen.toUInt64 ++ pushU32LE ByteArray.empty c.mainRank
            have hpsz : pre.size = bufFinal.size + 20 := by
              simp [pre, ByteArray.size_append, pushU64LE_size, pushU32LE_size]
            have heq : bufFinal ++ footer = pushU32LE pre flags ++
                (b2m16Prefix32 (footerCore ++ storedRoot.hash) ++ headerBytes ++ pushU32LE ByteArray.empty 0) := by
              rw [pushU32LE_cat]; simp [pre, footer, hfc_eq, ByteArray.append_assoc]
            rw [← hpsz, heq]; exact readU32LE_pushU32LE _ _ _
          have hf_dig : (bufFinal ++ footer).extract (bufFinal.size + 24) (bufFinal.size + 56) =
              b2m16Prefix32 (footerCore ++ storedRoot.hash) := by
            have h32 : 32 = (b2m16Prefix32 (footerCore ++ storedRoot.hash)).size :=
              (b2m16Prefix32_size (footerCore ++ storedRoot.hash)).symm
            have hx := ByteArray.extract_append_size_add (a := bufFinal ++ footerCore)
              (b := b2m16Prefix32 (footerCore ++ storedRoot.hash) ++ (headerBytes ++ pushU32LE ByteArray.empty 0))
              (i := 0) (j := 32)
            rw [show bufFinal ++ footer = (bufFinal ++ footerCore) ++
              (b2m16Prefix32 (footerCore ++ storedRoot.hash) ++ (headerBytes ++ pushU32LE ByteArray.empty 0)) by
                simp [footer, ByteArray.append_assoc]]
            rw [show bufFinal.size + 24 = (bufFinal ++ footerCore).size + 0 by simp [ByteArray.size_append, hfc_sz]]
            rw [show bufFinal.size + 56 = (bufFinal ++ footerCore).size + 32 by simp [ByteArray.size_append, hfc_sz]]
            rw [hx, ByteArray.extract_append_eq_left h32]
          have hf_tag : (bufFinal ++ footer).extract (bufFinal.size + 56) (bufFinal.size + 60) = headerBytes := by
            have h4 : 4 = headerBytes.size := by rw [headerBytes_eq]; decide
            have h32 := b2m16Prefix32_size (footerCore ++ storedRoot.hash)
            have hx := ByteArray.extract_append_size_add
              (a := bufFinal ++ footerCore ++ b2m16Prefix32 (footerCore ++ storedRoot.hash))
              (b := headerBytes ++ pushU32LE ByteArray.empty 0) (i := 0) (j := 4)
            rw [show bufFinal ++ footer = (bufFinal ++ footerCore ++ b2m16Prefix32 (footerCore ++ storedRoot.hash)) ++
              (headerBytes ++ pushU32LE ByteArray.empty 0) by simp [footer, ByteArray.append_assoc]]
            rw [show bufFinal.size + 56 = (bufFinal ++ footerCore ++ b2m16Prefix32 (footerCore ++ storedRoot.hash)).size + 0 by
              simp [ByteArray.size_append, hfc_sz, h32]]
            rw [show bufFinal.size + 60 = (bufFinal ++ footerCore ++ b2m16Prefix32 (footerCore ++ storedRoot.hash)).size + 4 by
              simp [ByteArray.size_append, hfc_sz, h32]]
            rw [hx, ByteArray.extract_append_eq_left h4]
          have hf_res : readU32LE (bufFinal ++ footer) (bufFinal.size + 60) = 0 := by
            let pre := bufFinal ++ footerCore ++ b2m16Prefix32 (footerCore ++ storedRoot.hash) ++ headerBytes
            have hpsz : pre.size = bufFinal.size + 60 := by
              simp [pre, ByteArray.size_append, hfc_sz, b2m16Prefix32_size,
                show headerBytes.size = 4 by rw [headerBytes_eq]; decide]
            have heq : bufFinal ++ footer = pushU32LE pre 0 ++ ByteArray.empty := by
              rw [pushU32LE_cat, ByteArray.append_empty]; simp [pre, footer, ByteArray.append_assoc]
            rw [← hpsz, heq]; exact readU32LE_pushU32LE _ _ _
          have hf_core : (bufFinal ++ footer).extract bufFinal.size (bufFinal.size + 24) = footerCore := by
            have hx := ByteArray.extract_append_size_add (a := bufFinal)
              (b := footerCore ++ (b2m16Prefix32 (footerCore ++ storedRoot.hash) ++ headerBytes ++ pushU32LE ByteArray.empty 0))
              (i := 0) (j := 24)
            rw [show bufFinal ++ footer = bufFinal ++
              (footerCore ++ (b2m16Prefix32 (footerCore ++ storedRoot.hash) ++ headerBytes ++ pushU32LE ByteArray.empty 0)) by
                simp [footer, ByteArray.append_assoc]]
            rw [show bufFinal.size = bufFinal.size + 0 by omega, hx, ByteArray.extract_append_eq_left hfc_sz.symm]
          have hdir_ext : (bufFinal ++ footer).extract dirOff (dirOff + dirLen) = dirBytes := by
            have hpa : bufFinal.extract 0 (dirOff + dirLen) = padTo64 bufBody ++ dirBytes := by
              simpa [bufFinal, dirOff, dirLen, ByteArray.size_append] using padTo64_extract_prefix (padTo64 bufBody ++ dirBytes)
            have hx := byteArray_extract_extract (bufFinal ++ footer) 0 bufFinal.size dirOff (dirOff + dirLen)
            rw [ByteArray.extract_append_eq_left rfl, Nat.zero_add,
              show min (0 + (dirOff + dirLen)) bufFinal.size = dirOff + dirLen by omega] at hx
            rw [← hx]
            have hx2 := byteArray_extract_extract bufFinal 0 (dirOff + dirLen) dirOff (dirOff + dirLen)
            rw [hpa, Nat.zero_add, Nat.zero_add, Nat.min_self] at hx2
            rw [← hx2]
            have hdo : (padTo64 bufBody).size = dirOff := rfl
            have hdl : dirBytes.size = dirLen := rfl
            have ha := ByteArray.extract_append_size_add (a := padTo64 bufBody) (b := dirBytes) (i := 0) (j := dirLen)
            rw [hdo] at ha
            rw [show (padTo64 bufBody ++ dirBytes).extract dirOff (dirOff + dirLen) =
              (padTo64 bufBody ++ dirBytes).extract (dirOff + 0) (dirOff + dirLen) by rw [Nat.add_zero]]
            rw [ha, ← hdl, ByteArray.extract_zero_size]
          have hdir_rest : ∃ dTail, (bufFinal ++ footer).extract dirOff (bufFinal ++ footer).size = dirBytes ++ dTail := by
            refine ⟨(bufFinal ++ footer).extract (dirOff + dirLen) (bufFinal ++ footer).size, ?_⟩
            rw [← hdir_ext]
            exact (byteArray_extract_append_extract (bufFinal ++ footer) (by omega) (by omega) (Nat.le_refl _)).symm
          have hdir_hdr : readU32LE (bufFinal ++ footer) dirOff = dir.size.toUInt32 ∧
              readU32LE (bufFinal ++ footer) (dirOff + 4) = 0 ∧
              (bufFinal ++ footer).extract (dirOff + 8) (dirOff + 72) = storedRoot.hash := by
            have hsplit : ∃ entriesBytes, dirBytes =
                pushU32LE ByteArray.empty dir.size.toUInt32 ++ pushU32LE ByteArray.empty 0 ++
                  storedRoot.hash ++ entriesBytes := by
              have : ∀ (xs : List DirEntry64) (init : ByteArray),
                  ∃ t, xs.foldl (fun acc e => acc ++ e.encode) init = init ++ t := by
                intro xs; induction xs with
                | nil => intro init; exact ⟨ByteArray.empty, by simp⟩
                | cons e es ih =>
                  intro init; obtain ⟨t, ht⟩ := ih (init ++ e.encode)
                  exact ⟨e.encode ++ t, by rw [List.foldl_cons, ht, ByteArray.append_assoc]⟩
              obtain ⟨t, ht⟩ := this dir.toList _
              refine ⟨t, ?_⟩
              change dir.foldl (fun acc e => acc ++ e.encode) _ = _
              rw [← Array.foldl_toList, ht, pushU32LE_cat]
            obtain ⟨eb, heb⟩ := hsplit
            obtain ⟨dTail, hdt⟩ := hdir_rest
            let pre0 := (bufFinal ++ footer).extract 0 dirOff
            have hpre_sz : pre0.size = dirOff := by
              simp [pre0, ByteArray.size_extract]; omega
            have hfull : bufFinal ++ footer = pre0 ++ dirBytes ++ dTail := by
              have h := byteArray_extract_split (bufFinal ++ footer) dirOff (by simp [ByteArray.size_append]; omega)
              rw [hdt] at h; simpa [pre0, ByteArray.append_assoc] using h.symm
            rw [hfull, heb]
            refine ⟨?_, ?_, ?_⟩
            · have heq : pre0 ++ (pushU32LE ByteArray.empty dir.size.toUInt32 ++ pushU32LE ByteArray.empty 0 ++
                  storedRoot.hash ++ eb) ++ dTail =
                  pushU32LE pre0 dir.size.toUInt32 ++ (pushU32LE ByteArray.empty 0 ++ storedRoot.hash ++ eb ++ dTail) := by
                rw [pushU32LE_cat pre0 dir.size.toUInt32]; simp [ByteArray.append_assoc]
              rw [← hpre_sz, heq]; exact readU32LE_pushU32LE _ _ _
            · let pre1 := pre0 ++ pushU32LE ByteArray.empty dir.size.toUInt32
              have h1sz : pre1.size = dirOff + 4 := by simp [pre1, ByteArray.size_append, hpre_sz, pushU32LE_size]
              have heq : pre0 ++ (pushU32LE ByteArray.empty dir.size.toUInt32 ++ pushU32LE ByteArray.empty 0 ++
                  storedRoot.hash ++ eb) ++ dTail =
                  pushU32LE pre1 0 ++ (storedRoot.hash ++ eb ++ dTail) := by
                rw [pushU32LE_cat pre1 0]; simp [pre1, ByteArray.append_assoc]
              rw [← h1sz, heq]; exact readU32LE_pushU32LE _ _ _
            · let pre2 := pre0 ++ pushU32LE ByteArray.empty dir.size.toUInt32 ++ pushU32LE ByteArray.empty 0
              have h2sz : pre2.size = dirOff + 8 := by simp [pre2, ByteArray.size_append, hpre_sz, pushU32LE_size]
              have heq : pre0 ++ (pushU32LE ByteArray.empty dir.size.toUInt32 ++ pushU32LE ByteArray.empty 0 ++
                  storedRoot.hash ++ eb) ++ dTail = pre2 ++ (storedRoot.hash ++ (eb ++ dTail)) := by
                simp only [pre2, ByteArray.append_assoc]
              rw [heq, show dirOff + 8 = pre2.size + 0 by omega, show dirOff + 72 = pre2.size + 64 by omega,
                ByteArray.extract_append_size_add, ByteArray.extract_append_eq_left hsr64.symm]
          have hdir_off_eq : (dirOff.toUInt64).toNat = dirOff := Nat.mod_eq_of_lt hdirOff_lt
          have hdir_len_eq : (dirLen.toUInt64).toNat = dirLen := Nat.mod_eq_of_lt hdirLen_lt
          have hdir_cnt_eq : (dir.size.toUInt32).toNat = dir.size := Nat.mod_eq_of_lt hdir32
          have hdir_mod : dirOff % 64 = 0 := padTo64_size_mod bufBody
          have hdir_ge : ¬ (dirLen < 72) := by omega
          have hdir_align_ok : ¬ (dirOff % 64 != 0 || dirOff + dirLen > bufFinal.size || dirLen < 72) := by
            simp [hdir_mod, hdirOff_le, hdir_ge]
          -- Verify loop over `dir` entries matches `verifyAndReadHeader`'s loop.
          let bodyFnDef : Nat → Array DirEntry64 × Array Addr64 →
              Except String (ForInStep (Array DirEntry64 × Array Addr64)) :=
            fun i (entries, constAddrs) => do
              let e ← DirEntry64.decode (bufFinal ++ footer) (dirOff + 72 + i * 64)
              if e.off.toNat % 64 != 0 || e.off.toNat + e.len.toNat > dirOff then
                throw s!"IxeContainerV6: section {e.id} misaligned or out of bounds"
              let payload := (bufFinal ++ footer).extract e.off.toNat (e.off.toNat + e.len.toNat)
              if b2m16Prefix32 payload != e.b2m16Prefix32 then
                throw s!"IxeContainerV6: section {e.id} B2M16 digest mismatch"
              let mut ca := constAddrs
              if e.id == SEC_CONSTS_IDX then
                let nc := e.count.toNat
                if nc * 80 > payload.size then
                  throw "IxeContainerV6: truncated §2i consts_idx"
                for j in [0:nc] do
                  ca := ca.push ⟨payload.extract (j * 64) (j * 64 + 64)⟩
                if !Addr64.tableValid ca then
                  throw "IxeContainerV6: §2i consts_idx addrs not strictly ascending"
              if e.id == SEC_NAMES then
                if !verifyNamesSection e.count.toNat payload then
                  throw "IxeContainerV6: invalid §4 compact names section"
              pure (ForInStep.yield (entries.push e, ca))
          have hloop : forIn (m := Except String) (List.range' 0 dir.size)
              ((Array.mkEmpty dir.size : Array DirEntry64), (#[] : Array Addr64)) bodyFnDef =
              .ok (dir, c.consts.map (·.addr)) := by
            have hdec_i : ∀ (i : Nat) (hi : i < dir.size),
                DirEntry64.decode (bufFinal ++ footer) (dirOff + 72 + i * 64) = .ok (dir[i]'hi) := by
              intro i hi
              let pre := dir.toList.take i
              let post := dir.toList.drop (i + 1)
              have hsplit_l : dir.toList = pre ++ (dir[i]'hi) :: post := by
                have := List.take_append_drop i dir.toList
                rw [List.drop_eq_getElem_cons (by simpa using hi)] at this
                simpa [pre, post] using this.symm
              have hfold_split : ∀ (xs : List DirEntry64) (init : ByteArray),
                  xs.foldl (fun acc e => acc ++ e.encode) init =
                    init ++ xs.foldl (fun acc e => acc ++ e.encode) ByteArray.empty := by
                intro xs; induction xs with
                | nil => intro init; simp
                | cons e es ih =>
                  intro init
                  rw [List.foldl_cons, ih, List.foldl_cons, ByteArray.empty_append, ih e.encode, ByteArray.append_assoc]
              have hpre_sz : (pre.foldl (fun acc e => acc ++ e.encode) ByteArray.empty).size = i * 64 := by
                have hf : ∀ (xs : List DirEntry64) (init : ByteArray),
                    (∀ e ∈ xs, e.b2m16Prefix32.size = 32) →
                    (xs.foldl (fun acc e => acc ++ e.encode) init).size = init.size + xs.length * 64 := by
                  intro xs; induction xs with
                  | nil => intro init _; simp
                  | cons e es ih =>
                    intro init h; rw [List.foldl_cons, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
                    simp only [ByteArray.size_append, DirEntry64.encode_size e (h e List.mem_cons_self), List.length_cons]; omega
                rw [hf pre ByteArray.empty (fun e he => (hinv e (List.mem_of_mem_take he)).b2m_size)]
                simp [pre, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
              obtain ⟨dTail, hdt⟩ := hdir_rest
              have hfull : bufFinal ++ footer = (bufFinal ++ footer).extract 0 dirOff ++ dirBytes ++ dTail := by
                have h := byteArray_extract_split (a := bufFinal ++ footer) (i := dirOff) (by simp [ByteArray.size_append]; omega)
                rw [hdt] at h; simpa [ByteArray.append_assoc] using h.symm
              have hdb : dirBytes =
                  (pushU32LE (pushU32LE ByteArray.empty dir.size.toUInt32) 0 ++ storedRoot.hash ++
                    pre.foldl (fun acc e => acc ++ e.encode) ByteArray.empty) ++
                  (dir[i]'hi).encode ++
                  post.foldl (fun acc e => acc ++ e.encode) ByteArray.empty := by
                have h1 : dirBytes = dir.toList.foldl (fun acc e => acc ++ e.encode)
                    (pushU32LE (pushU32LE ByteArray.empty dir.size.toUInt32) 0 ++ storedRoot.hash) := by
                  simp [dirBytes, ← Array.foldl_toList]
                rw [h1, hsplit_l, List.foldl_append, List.foldl_cons, hfold_split pre, hfold_split post]
              have hoff_eq : ((bufFinal ++ footer).extract 0 dirOff ++
                  (pushU32LE (pushU32LE ByteArray.empty dir.size.toUInt32) 0 ++ storedRoot.hash ++
                    pre.foldl (fun acc e => acc ++ e.encode) ByteArray.empty)).size = dirOff + 72 + i * 64 := by
                simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_empty, pushU32LE_size, hsr64, hpre_sz]
                have hle_bf : dirOff ≤ bufFinal.size + footer.size := by omega
                rw [Nat.min_eq_left hle_bf]; omega
              rw [hfull, hdb, show (bufFinal ++ footer).extract 0 dirOff ++
                  ((pushU32LE (pushU32LE ByteArray.empty dir.size.toUInt32) 0 ++ storedRoot.hash ++
                    pre.foldl (fun acc e => acc ++ e.encode) ByteArray.empty) ++
                    (dir[i]'hi).encode ++ post.foldl (fun acc e => acc ++ e.encode) ByteArray.empty) ++ dTail =
                  ((bufFinal ++ footer).extract 0 dirOff ++
                    (pushU32LE (pushU32LE ByteArray.empty dir.size.toUInt32) 0 ++ storedRoot.hash ++
                      pre.foldl (fun acc e => acc ++ e.encode) ByteArray.empty)) ++
                    (dir[i]'hi).encode ++ (post.foldl (fun acc e => acc ++ e.encode) ByteArray.empty ++ dTail) by
                simp [ByteArray.append_assoc], ← hoff_eq]
              exact DirEntry64.encode_decode _ (dir[i]'hi) _ (hinv _ (Array.getElem_mem_toList hi)).b2m_size
            have hstep_ok : ∀ (bodyFn : Nat → Array DirEntry64 × Array Addr64 →
                  Except String (ForInStep (Array DirEntry64 × Array Addr64)))
                (hbf : bodyFn = bodyFnDef)
                (k : Nat) (hk : k ≤ dir.size) (accE : Array DirEntry64) (accC : Array Addr64),
                (if (dir.toList.drop k).any (fun e => e.id == SEC_CONSTS_IDX) then accC = #[]
                  else accC = c.consts.map (·.addr)) →
                forIn (m := Except String) (List.range' k (dir.size - k)) (accE, accC) bodyFn =
                  .ok (accE ++ (dir.toList.drop k).toArray, c.consts.map (·.addr)) := by
              intro bodyFn hbf k hk accE accC haccC
              -- Count how many `SEC_CONSTS_IDX` entries remain in `drop k`.
              have hrem : (dir.toList.drop k).filter (fun e => e.id == SEC_CONSTS_IDX) = [] ∨
                  ((dir.toList.drop k).filter (fun e => e.id == SEC_CONSTS_IDX)).length = 1 := by
                have hle : ((dir.toList.drop k).filter (fun e => e.id == SEC_CONSTS_IDX)).length ≤
                    (dir.toList.filter (fun e => e.id == SEC_CONSTS_IDX)).length := by
                  have hsp := congrArg (fun l => (l.filter (fun e => e.id == SEC_CONSTS_IDX)).length)
                    (List.take_append_drop k dir.toList)
                  simp only [List.filter_append, List.length_append] at hsp
                  omega
                have h1' : (dir.toList.filter (fun e => e.id == SEC_CONSTS_IDX)).length = 1 := by
                  rw [← Array.toList_filter, Array.length_toList]; exact h1ci
                cases hl : (dir.toList.drop k).filter (fun e => e.id == SEC_CONSTS_IDX) with
                | nil => exact .inl rfl
                | cons x xs =>
                  refine .inr ?_
                  rw [hl, List.length_cons] at hle
                  rw [h1'] at hle
                  simp only [List.length_cons]
                  omega
              generalize hm : dir.size - k = m
              induction m generalizing k accE accC with
              | zero =>
                have hk' : k = dir.size := by omega
                subst hk'
                have hdn : dir.toList.drop dir.size = [] := List.drop_eq_nil_of_le (Nat.le_of_eq Array.length_toList)
                rw [hdn] at haccC ⊢
                simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte] at haccC
                simp [haccC, pure, Except.pure]
              | succ m ih =>
                have hklt : k < dir.size := by omega
                have hlen : dir.size - (k + 1) = m := by omega
                have hdrop : dir.toList.drop k = (dir[k]'hklt) :: dir.toList.drop (k + 1) := by
                  rw [List.drop_eq_getElem_cons (by simpa using hklt)]; simp
                have hi := hinv (dir[k]'hklt) (Array.getElem_mem_toList hklt)
                have hb_le : (dir[k]'hklt).off.toNat + (dir[k]'hklt).len.toNat ≤ bufBody.size := hi.bound
                have hle_do : bufBody.size ≤ dirOff := padTo64_size_ge bufBody
                have hpay_eq : (bufFinal ++ footer).extract (dir[k]'hklt).off.toNat
                    ((dir[k]'hklt).off.toNat + (dir[k]'hklt).len.toNat) =
                    bufBody.extract (dir[k]'hklt).off.toNat
                    ((dir[k]'hklt).off.toNat + (dir[k]'hklt).len.toNat) := by
                  have hx := byteArray_extract_extract (bufFinal ++ footer) 0 bufFinal.size
                    (dir[k]'hklt).off.toNat ((dir[k]'hklt).off.toNat + (dir[k]'hklt).len.toNat)
                  rw [ByteArray.extract_append_eq_left rfl, Nat.zero_add, Nat.zero_add,
                    Nat.min_eq_left (Nat.le_trans hb_le (Nat.le_trans hle_do (Nat.le_trans (by simp [dirOff, ByteArray.size_append]) (padTo64_size_ge _))))] at hx
                  rw [← hx]
                  have hx2 := byteArray_extract_extract bufFinal 0 (dirOff + dirLen)
                    (dir[k]'hklt).off.toNat ((dir[k]'hklt).off.toNat + (dir[k]'hklt).len.toNat)
                  have hpa : bufFinal.extract 0 (dirOff + dirLen) = padTo64 bufBody ++ dirBytes := by
                    simpa [bufFinal, dirOff, ByteArray.size_append] using padTo64_extract_prefix (padTo64 bufBody ++ dirBytes)
                  rw [hpa, Nat.zero_add, Nat.zero_add, Nat.min_eq_left (by omega)] at hx2
                  rw [← hx2]
                  have hx3 := byteArray_extract_extract (padTo64 bufBody ++ dirBytes) 0 dirOff
                    (dir[k]'hklt).off.toNat ((dir[k]'hklt).off.toNat + (dir[k]'hklt).len.toNat)
                  rw [ByteArray.extract_append_eq_left rfl, Nat.zero_add, Nat.zero_add, Nat.min_eq_left (by omega)] at hx3
                  rw [← hx3]
                  have hx4 := byteArray_extract_extract (padTo64 bufBody) 0 bufBody.size
                    (dir[k]'hklt).off.toNat ((dir[k]'hklt).off.toNat + (dir[k]'hklt).len.toNat)
                  rw [padTo64_extract_prefix, Nat.zero_add, Nat.zero_add, Nat.min_eq_left hb_le] at hx4
                  exact hx4.symm
                have halign_e : ¬ ((dir[k]'hklt).off.toNat % 64 != 0 ||
                    (dir[k]'hklt).off.toNat + (dir[k]'hklt).len.toNat > dirOff) := by
                  simp [hi.aligned]; omega
                have hdig_e : ¬ (b2m16Prefix32 (bufBody.extract (dir[k]'hklt).off.toNat
                    ((dir[k]'hklt).off.toNat + (dir[k]'hklt).len.toNat)) != (dir[k]'hklt).b2m16Prefix32) := by
                  rw [hi.digest]
                  have hbeq : ((dir[k]'hklt).b2m16Prefix32 == (dir[k]'hklt).b2m16Prefix32) = true := by
                    change ((dir[k]'hklt).b2m16Prefix32.data == (dir[k]'hklt).b2m16Prefix32.data) = true
                    exact beq_self_eq_true _
                  simp [bne, hbeq]
                rw [show List.range' k (m + 1) = k :: List.range' (k + 1) m from List.range'_succ,
                  List.forIn_cons]
                have hbk : bodyFn k (accE, accC) = bodyFnDef k (accE, accC) := congrFun (congrFun hbf k) (accE, accC)
                rw [hbk]; dsimp only [bodyFnDef]
                rw [hdec_i k hklt]
                simp only [bind, Except.bind, halign_e, Bool.false_eq_true, ↓reduceIte, hpay_eq, hdig_e]
                have hpush : accE.push (dir[k]'hklt) ++ (dir.toList.drop (k + 1)).toArray =
                    accE ++ (dir.toList.drop k).toArray := by
                  rw [hdrop, Array.push_eq_append]; simp
                by_cases hcid : ((dir[k]'hklt).id == SEC_CONSTS_IDX) = true
                · have hid : (dir[k]'hklt).id = SEC_CONSTS_IDX := beq_iff_eq.mp hcid
                  rw [hdrop, List.any_cons, hcid, Bool.true_or, ite_eq_left rfl] at haccC
                  subst haccC
                  have htail_none : (dir.toList.drop (k + 1)).any (fun e => e.id == SEC_CONSTS_IDX) = false := by
                    have hf_len : (dir.toList.filter (fun e => e.id == SEC_CONSTS_IDX)).length = 1 := by
                      rw [← Array.toList_filter, Array.length_toList]; exact h1ci
                    have hdrop_f : ((dir.toList.drop k).filter (fun e => e.id == SEC_CONSTS_IDX)).length ≤ 1 := by
                      have hsp := List.take_append_drop k dir.toList
                      rw [← hsp, List.filter_append, List.length_append] at hf_len; omega
                    rw [hdrop, List.filter_cons_of_pos (by exact hcid), List.length_cons] at hdrop_f
                    have hnil : (dir.toList.drop (k + 1)).filter (fun e => e.id == SEC_CONSTS_IDX) = [] :=
                      List.eq_nil_of_length_eq_zero (by omega)
                    cases ha : (dir.toList.drop (k + 1)).any (fun e => e.id == SEC_CONSTS_IDX) with
                    | false => rfl
                    | true =>
                      obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp ha
                      have : x ∈ (dir.toList.drop (k + 1)).filter (fun e => e.id == SEC_CONSTS_IDX) :=
                        List.mem_filter.mpr ⟨hx, hpx⟩
                      rw [hnil] at this; cases this
                  obtain ⟨hnc_le, _⟩ := hi.consts_ok hid
                  obtain ⟨_, hca_eq⟩ := hci (dir[k]'hklt) (Array.getElem_mem_toList hklt) hid
                  have hca_loop : forIn (m := Except String) (List.range' 0 (dir[k]'hklt).count.toNat) (#[] : Array Addr64)
                      (fun j ca => Except.ok (ForInStep.yield (ca.push ⟨(bufBody.extract (dir[k]'hklt).off.toNat
                        ((dir[k]'hklt).off.toNat + (dir[k]'hklt).len.toNat)).extract (j * 64) (j * 64 + 64)⟩))) =
                      .ok (c.consts.map (·.addr)) := by
                    have hgen : ∀ (n start : Nat) (init : Array Addr64) (f : Nat → Addr64),
                        forIn (m := Except String) (List.range' start n) init (fun j ca => Except.ok (ForInStep.yield (ca.push (f j)))) =
                          .ok (init ++ Array.ofFn (n := n) fun ⟨j, _⟩ => f (start + j)) := by
                      intro n; induction n with
                      | zero => intro start init f; simp [pure, Except.pure]
                      | succ n ihn =>
                        intro start init f
                        rw [List.range'_succ, List.forIn_cons]
                        simp only [bind, Except.bind]
                        rw [ihn (start + 1) (init.push (f start)) f]
                        refine congrArg Except.ok (Array.ext ?_ ?_)
                        · simp only [Array.size_append, Array.size_push, Array.size_ofFn]; omega
                        · intro x hx1 hx2
                          by_cases hxi : x < init.size
                          · rw [Array.getElem_append_left (by simp only [Array.size_push]; omega),
                              Array.getElem_push_lt hxi,
                              Array.getElem_append_left hxi]
                          · rw [Array.getElem_append_right (Nat.le_of_not_lt hxi)]
                            by_cases hx0 : x = init.size
                            · subst hx0
                              rw [Array.getElem_append_left (by simp only [Array.size_push]; omega),
                                Array.getElem_push_eq, Array.getElem_ofFn]
                              simp only [Nat.sub_self, Nat.add_zero]
                            · have hge1 : init.size + 1 ≤ x := by omega
                              rw [Array.getElem_append_right (by simp only [Array.size_push]; exact hge1),
                                Array.getElem_ofFn, Array.getElem_ofFn]
                              simp only [Array.size_push]
                              exact congrArg f (by omega)
                    rw [hgen, Array.empty_append]
                    refine congrArg Except.ok ?_
                    rw [← hca_eq]
                    apply Array.ext
                    · simp only [Array.size_ofFn]
                    · intro j hj1 hj2
                      simp only [Array.getElem_ofFn, Nat.zero_add]
                  have hnot_trunc : ¬ ((dir[k]'hklt).count.toNat * 80 >
                      (bufBody.extract (dir[k]'hklt).off.toNat
                        ((dir[k]'hklt).off.toNat + (dir[k]'hklt).len.toNat)).size) := by omega
                  have hrng_sz : [:(dir[k]'hklt).count.toNat].size = (dir[k]'hklt).count.toNat := by
                    simp [Std.Legacy.Range.size]
                  simp only [hcid, ↓reduceIte, hnot_trunc, Std.Legacy.Range.forIn_eq_forIn_range', hrng_sz, pure, Except.pure]
                  rw [hca_loop]
                  have hne_nm : ((dir[k]'hklt).id == SEC_NAMES) = false := by
                    rw [hid]; decide
                  simp only [hconsts_valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne_nm]
                  have hnext := ih (k + 1) (by omega) (accE.push (dir[k]'hklt)) (c.consts.map (·.addr))
                    (by simp [htail_none]) (by
                      have hdrop_f : (dir.toList.drop (k + 1)).filter (fun e => e.id == SEC_CONSTS_IDX) = [] := by
                        cases ha : (dir.toList.drop (k + 1)).filter (fun e => e.id == SEC_CONSTS_IDX) with
                        | nil => rfl
                        | cons x xs =>
                          have hx := List.mem_filter.mp (show x ∈ _ by rw [ha]; simp)
                          have hany : (dir.toList.drop (k + 1)).any (fun e => e.id == SEC_CONSTS_IDX) = true :=
                            List.any_eq_true.mpr ⟨x, hx.1, hx.2⟩
                          rw [htail_none] at hany; cases hany
                      exact .inl hdrop_f) hlen
                  rw [hpush] at hnext
                  exact hnext
                · rw [hdrop, List.any_cons, Bool.eq_false_iff.mpr hcid, Bool.false_or] at haccC
                  simp only [Bool.eq_false_iff.mpr hcid, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
                  have hrem' : (dir.toList.drop (k + 1)).filter (fun e => e.id == SEC_CONSTS_IDX) = [] ∨
                      ((dir.toList.drop (k + 1)).filter (fun e => e.id == SEC_CONSTS_IDX)).length = 1 := by
                    rw [hdrop] at hrem
                    simp only [List.filter_cons, Bool.eq_false_iff.mpr hcid, Bool.false_eq_true, ↓reduceIte] at hrem
                    exact hrem
                  have hnext := ih (k + 1) (by omega) (accE.push (dir[k]'hklt)) accC haccC hrem' hlen
                  rw [hpush] at hnext
                  by_cases hnm : ((dir[k]'hklt).id == SEC_NAMES) = true
                  · have hv := hi.names_ok (beq_iff_eq.mp hnm)
                    simp only [hnm, ↓reduceIte, hv, Bool.not_true, Bool.false_eq_true]
                    exact hnext
                  · simp only [Bool.eq_false_iff.mpr hnm, Bool.false_eq_true, ↓reduceIte]
                    exact hnext
            have h0 := hstep_ok bodyFnDef rfl 0 (Nat.zero_le _) (Array.mkEmpty dir.size) #[] (by
              have : dir.toList.any (fun e => e.id == SEC_CONSTS_IDX) = true := by
                have hf : (dir.toList.filter (fun e => e.id == SEC_CONSTS_IDX)).length = 1 := by
                  rw [← Array.toList_filter, Array.length_toList]; exact h1ci
                cases hfl : dir.toList.filter (fun e => e.id == SEC_CONSTS_IDX) with
                | nil => rw [hfl] at hf; cases hf
                | cons x _ =>
                  have hx := List.mem_filter.mp (show x ∈ _ by rw [hfl]; simp)
                  exact List.any_eq_true.mpr ⟨x, hx.1, hx.2⟩
              simp only [List.drop_zero, this, ↓reduceIte])
            rw [Nat.sub_zero, List.drop_zero, Array.toArray_toList,
              show (Array.mkEmpty dir.size : Array DirEntry64) = #[] from rfl,
              Array.empty_append] at h0
            exact h0
          have hhb_neq : (headerBytes != headerBytes) = false := by
            change (!(headerBytes.data == headerBytes.data)) = false; simp
          have hdig_neq : (b2m16Prefix32 (footerCore ++ storedRoot.hash) !=
              b2m16Prefix32 (footerCore ++ storedRoot.hash)) = false := by
            change (!((b2m16Prefix32 (footerCore ++ storedRoot.hash)).data ==
              (b2m16Prefix32 (footerCore ++ storedRoot.hash)).data)) = false; simp
          have hdir_rng_sz : [:dir.size].size = dir.size := by simp [Std.Legacy.Range.size]
          have hdl_neq : (dirLen != 72 + dir.size * 64) = false := by
            dsimp only [dirLen]; rw [hdir_sz]; simp [bne]
          simp only [hfl_read, hres_read, ↓reduceIte, hfOff, hf_dirOff, hf_dirLen,
            hf_flags, hf_dig, hf_tag, hf_res, hf_core, hdir_off_eq, hdir_len_eq,
            hdir_align_ok, hdir_hdr.1, hdir_hdr.2.1, hdir_hdr.2.2, hdir_cnt_eq, hdir_rng_sz,
            show (TagRegistry.ObjectTag.ixeEnv != TagRegistry.ObjectTag.ixeEnv) = false by decide,
            show ((0 : UInt32) != 0) = false by decide,
            hhb_neq, hdig_neq, hdl_neq, bne_self_eq_false,
            Bool.false_eq_true, Std.Legacy.Range.forIn_eq_forIn_range']
          have hrm : (merkleV1Root (c.consts.map (·.addr)) != storedRoot) = false := by
            change (!((merkleV1Root (c.consts.map (·.addr))).hash.data == storedRoot.hash.data)) = false
            simp [storedRoot]
          refine Eq.trans (congrArg (fun f =>
            (forIn (m := Except String) (List.range' 0 dir.size)
              (Array.mkEmpty dir.size, (#[] : Array Addr64)) f >>= fun r =>
              if merkleV1Root r.2 != storedRoot then
                throw "IxeContainerV6: MerkleV1 stored_root mismatch"
              else pure (flags, storedRoot, r.1))) (show _ = bodyFnDef from by
            funext i __s
            dsimp only [bodyFnDef]
            cases hdec : DirEntry64.decode (bufFinal ++ footer) (dirOff + 72 + i * 64) with
            | error err => rfl
            | ok e =>
              dsimp only [bind, Except.bind, pure, Except.pure]
              by_cases ha : (e.off.toNat % 64 != 0 || decide (e.off.toNat + e.len.toNat > dirOff)) = true
              · simp only [ha, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
              · simp only [ha, Bool.false_eq_true, ↓reduceIte]
                by_cases hd : (b2m16Prefix32 ((bufFinal ++ footer).extract e.off.toNat (e.off.toNat + e.len.toNat)) !=
                    e.b2m16Prefix32) = true
                · simp only [hd, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
                · simp only [hd, Bool.false_eq_true, ↓reduceIte]
                  by_cases hc : (e.id == SEC_CONSTS_IDX) = true
                  · simp only [hc, ↓reduceIte]
                    by_cases ht : e.count.toNat * 80 >
                        ((bufFinal ++ footer).extract e.off.toNat (e.off.toNat + e.len.toNat)).size
                    · simp only [ht, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
                    · simp only [ht, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range']
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte])) ?_
          rw [hloop]
          simp only [bind, Except.bind, hrm, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
        -- Instantiate `hpfx_ok` with `encode`'s exact flag/section sequence.
        -- Let `buf0` be the 64B header, followed by §1, §2, §1i, §2i and the 7 optional sections.
        have hdir_lt11 : ∀ (n : Nat), n ≤ 11 → n < UInt32.size :=
          fun _ hn => Nat.lt_of_le_of_lt hn (by decide)
        have hconsts_idx_payload :
            let cAddrs := c.consts.foldl (fun acc row => acc ++ row.addr.hash) ByteArray.empty
            let cOffs := (c.consts.foldl (fun (off, bs) row =>
              (off + row.bytes.size.toUInt64, pushU64LE bs off)) (0, ByteArray.empty)).2
            let cLens := c.consts.foldl (fun acc row => pushU32LE acc row.bytes.size.toUInt32) ByteArray.empty
            let cFlags := c.consts.foldl (fun acc row => pushU32LE acc row.flags) ByteArray.empty
            (cAddrs ++ cOffs ++ cLens ++ cFlags).size = c.consts.size * 80 ∧
            (Array.ofFn (n := c.consts.size) fun ⟨j, _⟩ =>
              ⟨(cAddrs ++ cOffs ++ cLens ++ cFlags).extract (j * 64) (j * 64 + 64)⟩) =
              c.consts.map (·.addr) := by
          have ha_sz : (c.consts.foldl (fun acc row => acc ++ row.addr.hash) ByteArray.empty).size =
              c.consts.size * 64 := by
            have h := foldl_concat_addr64_size (c.consts.map (·.addr)).toList ByteArray.empty hconsts_64
            simpa [Array.toList_map, ← Array.foldl_toList, List.foldl_map] using h
          have ho_sz : ∀ (xs : List ConstRowV6) (off : UInt64) (bs : ByteArray),
              (xs.foldl (fun (o, b) r => (o + r.bytes.size.toUInt64, pushU64LE b o)) (off, bs)).2.size =
                bs.size + xs.length * 8 := by
            intro xs; induction xs with
            | nil => intro _ _; simp
            | cons r rs ih =>
              intro o b; rw [List.foldl_cons, ih]; simp [pushU64LE_size]; omega
          have hl_sz : ∀ (xs : List ConstRowV6) (bs : ByteArray),
              (xs.foldl (fun acc r => pushU32LE acc r.bytes.size.toUInt32) bs).size =
                bs.size + xs.length * 4 := by
            intro xs; induction xs with
            | nil => intro _; simp
            | cons r rs ih =>
              intro b; rw [List.foldl_cons, ih]; simp [pushU32LE_size]; omega
          have hf_sz : ∀ (xs : List ConstRowV6) (bs : ByteArray),
              (xs.foldl (fun acc r => pushU32LE acc r.flags) bs).size =
                bs.size + xs.length * 4 := by
            intro xs; induction xs with
            | nil => intro _; simp
            | cons r rs ih =>
              intro b; rw [List.foldl_cons, ih]; simp [pushU32LE_size]; omega
          refine ⟨?_, ?_⟩
          · rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append, ha_sz,
              ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
              ho_sz, hl_sz, hf_sz, ByteArray.size_empty, Array.length_toList]; omega
          · apply Array.ext
            · simp
            · intro j hj1 hj2
              simp only [Array.getElem_ofFn, Array.getElem_map]
              have hlt : j * 64 + 64 ≤ (c.consts.foldl (fun acc row => acc ++ row.addr.hash) ByteArray.empty).size := by
                rw [ha_sz]; simp at hj2; omega
              have hx := byteArray_extract_extract
                (c.consts.foldl (fun acc row => acc ++ row.addr.hash) ByteArray.empty ++
                  (c.consts.foldl (fun (o, b) r => (o + r.bytes.size.toUInt64, pushU64LE b o)) (0, ByteArray.empty)).2 ++
                  c.consts.foldl (fun acc r => pushU32LE acc r.bytes.size.toUInt32) ByteArray.empty ++
                  c.consts.foldl (fun acc r => pushU32LE acc r.flags) ByteArray.empty)
                0 (c.consts.foldl (fun acc row => acc ++ row.addr.hash) ByteArray.empty).size
                (j * 64) (j * 64 + 64)
              have hpfxA : (c.consts.foldl (fun acc row => acc ++ row.addr.hash) ByteArray.empty ++
                  (c.consts.foldl (fun (o, b) r => (o + r.bytes.size.toUInt64, pushU64LE b o)) (0, ByteArray.empty)).2 ++
                  c.consts.foldl (fun acc r => pushU32LE acc r.bytes.size.toUInt32) ByteArray.empty ++
                  c.consts.foldl (fun acc r => pushU32LE acc r.flags) ByteArray.empty).extract
                  0 (c.consts.foldl (fun acc row => acc ++ row.addr.hash) ByteArray.empty).size =
                  c.consts.foldl (fun acc row => acc ++ row.addr.hash) ByteArray.empty := by
                simpa [ByteArray.append_assoc] using ByteArray.extract_append_eq_left (a := c.consts.foldl (fun acc row => acc ++ row.addr.hash) ByteArray.empty) rfl
              rw [hpfxA, Nat.zero_add, Nat.zero_add, Nat.min_eq_left hlt] at hx
              rw [← hx]
              have hext := foldl_concat_addr64_extract (c.consts.map (·.addr)).toList ByteArray.empty
                hconsts_64 j (by simpa using hj2)
              simp only [Array.toList_map, List.foldl_map, ByteArray.size_empty, Nat.zero_add,
                List.getElem_map, Array.getElem_toList] at hext
              have hj2' : j < c.consts.size := by simpa only [Array.size_map] using hj2
              cases hcj : c.consts[j]'hj2' with
              | mk addr fl bs co hi =>
                simp only [hcj] at hext ⊢
                rw [← Array.foldl_toList]
                exact congrArg Addr64.mk hext
        -- Walk `encode`'s exact body using `hpfx_ok`.
        have hbuf_sz_mono : ∀ (b : ByteArray) (d : Array DirEntry64) (id : UInt32) (cnt : Nat) (p : ByteArray),
            b.size ≤ (appendStep b d id cnt p).1.size := by
          intro b d id cnt p
          exact Nat.le_trans (padTo64_size_ge b)
            (Nat.le_trans (by simp [ByteArray.size_append]) (padTo64_size_ge _))
        -- General step lemma for optional sections (id ≠ SEC_CONSTS_IDX).
        have hopt : ∀ (b : ByteArray) (d : Array DirEntry64) (id : UInt32) (cnt : Nat) (p : ByteArray)
            (b0sz : Nat) (b0 : ByteArray),
            id ≠ SEC_CONSTS_IDX →
            (id = SEC_NAMES → verifyNamesSection cnt p = true) →
            b0sz ≤ b.size → b.extract 0 b0sz = b0 →
            (∀ e ∈ d.toList, SectionInv b e) →
            (∀ e ∈ d.toList, e.id = SEC_CONSTS_IDX → e.count.toNat = c.consts.size ∧
              (Array.ofFn (n := e.count.toNat) fun ⟨j, _⟩ =>
                ⟨(b.extract e.off.toNat (e.off.toNat + e.len.toNat)).extract (j * 64) (j * 64 + 64)⟩) =
                c.consts.map (·.addr)) →
            (d.filter (fun e => e.id == SEC_CONSTS_IDX)).size = 1 →
            let (b', d') := appendStep b d id cnt p
            b'.size < UInt64.size → cnt < UInt64.size →
            b0sz ≤ b'.size ∧ b'.extract 0 b0sz = b0 ∧
            (∀ e ∈ d'.toList, SectionInv b' e) ∧
            (∀ e ∈ d'.toList, e.id = SEC_CONSTS_IDX → e.count.toNat = c.consts.size ∧
              (Array.ofFn (n := e.count.toNat) fun ⟨j, _⟩ =>
                ⟨(b'.extract e.off.toNat (e.off.toNat + e.len.toNat)).extract (j * 64) (j * 64 + 64)⟩) =
                c.consts.map (·.addr)) ∧
            (d'.filter (fun e => e.id == SEC_CONSTS_IDX)).size = 1 ∧
            d'.size = d.size + 1 := by
          intro b d id cnt p b0sz b0 hne hnid hle0 hpfx0 hinv hci h1ci hsz' hcnt
          have hst := hstep b d id cnt p hinv (fun h => absurd h hne) hnid hsz' hcnt
          refine ⟨Nat.le_trans hle0 hst.1, ?_, hst.2.2.2, ?_, ?_, by simp⟩
          · have hx := byteArray_extract_extract (appendStep b d id cnt p).1 0 b.size 0 b0sz
            rw [hst.2.1, Nat.zero_add, Nat.zero_add, Nat.min_eq_left hle0] at hx; rw [← hx, hpfx0]
          · intro e he hid
            have hne' : e ≠ DirEntry64.mk id 0 (padTo64 b).size.toUInt64
                p.size.toUInt64 cnt.toUInt64 (b2m16Prefix32 p) := by
              intro heq; rw [heq] at hid; exact hne hid
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
            have heold := he.resolve_right hne'
            have hsec := hinv e heold
            have hext : (appendStep b d id cnt p).1.extract e.off.toNat (e.off.toNat + e.len.toNat) =
                b.extract e.off.toNat (e.off.toNat + e.len.toNat) := by
              have hx := byteArray_extract_extract ((appendStep b d id cnt p).1) 0 b.size
                e.off.toNat (e.off.toNat + e.len.toNat)
              rw [hst.2.1, Nat.zero_add, Nat.zero_add, Nat.min_eq_left hsec.bound] at hx; exact hx.symm
            rw [hext]; exact hci e heold hid
          · have hneqB : (id == SEC_CONSTS_IDX) = false := beq_false_of_ne hne
            simp [hneqB, h1ci]
        -- Finish by chaining the 4 mandatory sections (§1, §2, §1i, §2i) and 6 optional sections.
        let hstep_opt (b : ByteArray) (d : Array DirEntry64) (cond : Bool)
            (id : UInt32) (cnt : Nat) (p : ByteArray) :=
          if cond then appendStep b d id cnt p else (b, d)
        have hopt_cond : ∀ (b : ByteArray) (d : Array DirEntry64) (cond : Bool)
            (id : UInt32) (cnt : Nat) (p : ByteArray) (b0sz : Nat) (b0 : ByteArray),
            id ≠ SEC_CONSTS_IDX →
            (cond = true → id = SEC_NAMES → verifyNamesSection cnt p = true) →
            b0sz ≤ b.size → b.extract 0 b0sz = b0 →
            (∀ e ∈ d.toList, SectionInv b e) →
            (∀ e ∈ d.toList, e.id = SEC_CONSTS_IDX → e.count.toNat = c.consts.size ∧
              (Array.ofFn (n := e.count.toNat) fun ⟨j, _⟩ =>
                ⟨(b.extract e.off.toNat (e.off.toNat + e.len.toNat)).extract (j * 64) (j * 64 + 64)⟩) =
                c.consts.map (·.addr)) →
            (d.filter (fun e => e.id == SEC_CONSTS_IDX)).size = 1 →
            let (b', d') := hstep_opt b d cond id cnt p
            b'.size < UInt64.size → cnt < UInt64.size →
            b0sz ≤ b'.size ∧ b'.extract 0 b0sz = b0 ∧
            (∀ e ∈ d'.toList, SectionInv b' e) ∧
            (∀ e ∈ d'.toList, e.id = SEC_CONSTS_IDX → e.count.toNat = c.consts.size ∧
              (Array.ofFn (n := e.count.toNat) fun ⟨j, _⟩ =>
                ⟨(b'.extract e.off.toNat (e.off.toNat + e.len.toNat)).extract (j * 64) (j * 64 + 64)⟩) =
                c.consts.map (·.addr)) ∧
            (d'.filter (fun e => e.id == SEC_CONSTS_IDX)).size = 1 ∧
            d'.size ≤ d.size + 1 := by
          intro b d cond id cnt p b0sz b0 hne hnid hle0 hpfx0 hinv hci h1ci hsz' hcnt
          cases cond with
          | false => exact ⟨hle0, hpfx0, hinv, hci, h1ci, Nat.le_succ _⟩
          | true =>
            have ho := hopt b d id cnt p b0sz b0 hne (hnid rfl) hle0 hpfx0 hinv hci h1ci hsz' hcnt
            exact ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1, Nat.le_of_eq ho.2.2.2.2.2⟩
        have hopt_mono : ∀ (b : ByteArray) (d : Array DirEntry64) (cond : Bool)
            (id : UInt32) (cnt : Nat) (p : ByteArray),
            b.size ≤ (hstep_opt b d cond id cnt p).1.size := by
          intro b d cond id cnt p
          cases cond with
          | false => exact Nat.le_refl _
          | true => exact hbuf_sz_mono b d id cnt p
        have hbody_bound : ∀ (flags : UInt32) (bBody : ByteArray) (d : Array DirEntry64),
            bBody.size ≤ (padTo64 (padTo64 bBody ++ d.foldl (fun acc e => acc ++ e.encode)
              (pushU32LE (pushU32LE ByteArray.empty d.size.toUInt32) 0 ++
                (merkleV1Root (c.consts.map (·.addr))).hash)) ++
              let fCore := pushU32LE (pushU32LE (pushU64LE (pushU64LE ByteArray.empty
                (padTo64 bBody).size.toUInt64)
                (d.foldl (fun acc e => acc ++ e.encode)
                  (pushU32LE (pushU32LE ByteArray.empty d.size.toUInt32) 0 ++
                    (merkleV1Root (c.consts.map (·.addr))).hash)).size.toUInt64) c.mainRank) flags
              fCore ++ b2m16Prefix32 (fCore ++ (merkleV1Root (c.consts.map (·.addr))).hash) ++
                headerBytes ++ pushU32LE ByteArray.empty 0).size := by
          intro flags bBody d
          simp only [ByteArray.size_append]
          have h1 := padTo64_size_ge bBody
          have h2 := padTo64_size_ge (padTo64 bBody ++ d.foldl (fun acc e => acc ++ e.encode)
            (pushU32LE (pushU32LE ByteArray.empty d.size.toUInt32) 0 ++
              (merkleV1Root (c.consts.map (·.addr))).hash))
          simp only [ByteArray.size_append] at h2
          omega
        -- Re-bind `he` and establish the 64B size facts from `encode`'s guards.
        have hbn : ∀ b : Bool, ¬(!b = true) → b = true := by decide
        have hblobs_valid : Addr64.tableValid (c.blobs.map (·.addr)) = true := hbn _ hbv
        have hblobs_64 : ∀ a ∈ (c.blobs.map (·.addr)).toList, a.hash.size = 64 := by
          unfold Addr64.tableValid at hblobs_valid
          simp only [Bool.and_eq_true] at hblobs_valid
          intro a ha
          have hi := Array.all_eq_true.mp hblobs_valid.1
          rw [Array.mem_toList_iff] at ha
          obtain ⟨i, hi_lt, rfl⟩ := Array.mem_iff_getElem.mp ha
          exact beq_iff_eq.mp (hi i hi_lt)
        have hass_valid : Addr64.tableValid c.assumptions = true := hbn _ hav
        have hass_64 : ∀ a ∈ c.assumptions.toList, a.hash.size = 64 := by
          unfold Addr64.tableValid at hass_valid
          simp only [Bool.and_eq_true] at hass_valid
          intro a ha
          have hi := Array.all_eq_true.mp hass_valid.1
          rw [Array.mem_toList_iff] at ha
          obtain ⟨i, hi_lt, rfl⟩ := Array.mem_iff_getElem.mp ha
          exact beq_iff_eq.mp (hi i hi_lt)
        -- Also extract `c.comms` validity (`isValid` => 192 B each).
        have hcomms_valid : ∀ cm ∈ c.comms.toList, cm.isValid = true := by
          have hwalk : ∀ (xs : List CommEntry192),
              forIn (m := Except String) xs PUnit.unit
                (fun cm _ => if (!decide (cm.isValid = true)) = true then
                    throw "IxeContainerV6.encode: §6 CommV1 entry must have three 64B addresses (192 B)"
                  else pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit →
              ∀ cm ∈ xs, cm.isValid = true := by
            intro xs
            induction xs with
            | nil => intro _ _ hm; cases hm
            | cons x xs ih =>
              intro hf cm hm
              rw [List.forIn_cons] at hf
              by_cases hv : (!decide (x.isValid = true)) = true
              · simp only [hv, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hf
                cases hf
              · rw [ite_eq_right hv] at hf
                change forIn (m := Except String) xs PUnit.unit _ = .ok PUnit.unit at hf
                rcases List.mem_cons.mp hm with rfl | hm'
                · cases hx : cm.isValid with | true => rfl | false => rw [hx] at hv; simp at hv
                · exact ih hf cm hm'
          exact hwalk c.comms.toList (by
            cases u
            rw [← Array.forIn_toList] at hfor_comms
            exact hfor_comms)
        have hfor_ok : ∀ {α β : Type} (xs : List α) (init : β) (f : α → β → β),
            forIn (m := Except String) xs init (fun a b => Except.ok (ForInStep.yield (f a b))) =
              Except.ok (xs.foldl (fun b a => f a b) init) := by
          intro α β xs; induction xs with
          | nil => intro init _; rfl
          | cons x xs ih =>
            intro init f; rw [List.forIn_cons, List.foldl_cons]; exact ih (f x init) f
        have hfor_ok_arr : ∀ {α β : Type} (xs : Array α) (init : β) (f : α → β → β),
            forIn (m := Except String) xs init (fun a b => Except.ok (ForInStep.yield (f a b))) =
              Except.ok (xs.foldl (fun b a => f a b) init) := by
          intro α β xs init f; rw [← Array.forIn_toList, ← Array.foldl_toList]; exact hfor_ok xs.toList init f
        have hfor_ok_m : ∀ {α β : Type} (xs : List α) (init : β) (f : α → β → β),
            forIn (m := Except String) xs init (fun a b =>
              match (match (none : Option Nat) with | _ => Except.ok (ForInStep.yield (f a b))) with
              | x => x) = Except.ok (xs.foldl (fun b a => f a b) init) := fun xs init f => hfor_ok xs init f
        have hfor_ok_opt : ∀ (xs : List Nat) (init : Array (UInt32 × UInt32)),
            forIn (m := Except String) xs init (fun i __s =>
              match c.consts[i]!.hint with
              | some h => Except.ok (ForInStep.yield (__s.push (i.toUInt32, h)))
              | _ => Except.ok (ForInStep.yield __s)) =
              Except.ok (xs.foldl (fun __s i =>
                match c.consts[i]!.hint with | some h => __s.push (i.toUInt32, h) | none => __s) init) := by
          intro xs; induction xs with
          | nil => intro init; rfl
          | cons x xs ih =>
            intro init; rw [List.forIn_cons, List.foldl_cons]
            cases hc : c.consts[x]!.hint <;> exact ih _
        rw [hfor_ok_arr] at he; dsimp only at he
        rw [hfor_ok_arr] at he; dsimp only at he
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at he
        have hsh_eq : forIn (m := Except String) (List.range' 0 c.consts.size) #[]
            (fun i __s => match c.consts[i]!.hint with
              | some h => Except.ok (ForInStep.yield (__s.push (i.toUInt32, h)))
              | _ => Except.ok (ForInStep.yield __s)) =
            Except.ok ((List.range' 0 c.consts.size).foldl (fun __s i =>
              match c.consts[i]!.hint with | some h => __s.push (i.toUInt32, h) | none => __s) #[]) := by
          generalize List.range' 0 c.consts.size = xs
          generalize (#[] : Array (UInt32 × UInt32)) = init
          induction xs generalizing init with
          | nil => rfl
          | cons x xs ih =>
            rw [List.forIn_cons, List.foldl_cons]
            cases hc : c.consts[x]!.hint <;> exact ih _
        let hasCost := c.consts.any (·.cost.isSome)
        let flags : UInt32 :=
          (if !c.names.isEmpty then FLAG_HAS_NAMES else 0) |||
          (if c.circuitMeta.isSome then FLAG_HAS_CIRCUIT_META else 0) |||
          (if hasCost then FLAG_HAS_COST_INDEX else 0) |||
          (if c.roleBinding.isSome then FLAG_ROLE_BOUND else 0)
        let buf0 := padTo64 (pushU64LE (pushU32LE headerBytes flags) 0)
        -- Name each of the 10 section payloads exactly as `encode` computes them.
        let blobsData := Id.run do
          let mut d := ByteArray.empty
          for r in c.blobs do d := d ++ r.bytes
          pure d
        let blobsIdx := Id.run do
          let mut bd := ByteArray.empty
          let mut ba := ByteArray.empty
          let mut bo := ByteArray.empty
          let mut bl := ByteArray.empty
          let mut bk := ByteArray.empty
          for r in c.blobs do
            let off := bd.size.toUInt64
            bd := bd ++ r.bytes
            ba := ba ++ r.addr.hash
            bo := pushU64LE bo off
            bl := pushU64LE bl r.bytes.size.toUInt64
            bk := bk.push r.kind
          pure (ba ++ bo ++ bl ++ bk)
        let constsData := Id.run do
          let mut d := ByteArray.empty
          for r in c.consts do d := d ++ r.bytes
          pure d
        let constsIdx := Id.run do
          let mut cd := ByteArray.empty
          let mut ca := ByteArray.empty
          let mut co := ByteArray.empty
          let mut cl := ByteArray.empty
          let mut cf := ByteArray.empty
          for r in c.consts do
            let off := cd.size.toUInt64
            cd := cd ++ r.bytes
            ca := ca ++ r.addr.hash
            co := pushU64LE co off
            cl := pushU32LE cl r.bytes.size.toUInt32
            cf := pushU32LE cf r.flags
          pure (ca ++ co ++ cl ++ cf)
        let sparseHints : Array (UInt32 × UInt32) := Id.run do
          let mut sh := #[]
          for i in [0:c.consts.size] do
            if let some h := c.consts[i]!.hint then sh := sh.push (i.toUInt32, h)
          pure sh
        let hintsBytes := Id.run do
          let useSparse := sparseHints.size * 5 < c.consts.size * 2
          let mut hb := ByteArray.empty.push (if useSparse then 1 else 0)
          if useSparse then
            for (rank, hv) in sparseHints do hb := pushU32LE (pushU32LE hb rank) hv
          else
            for r in c.consts do hb := pushU32LE hb (r.hint.getD 0)
          pure hb
        let assBytes := Id.run do
          let mut ab := ByteArray.emptyWithCapacity (c.assumptions.size * 64)
          for a in c.assumptions do ab := ab ++ a.hash
          pure ab
        let costBytes := Id.run do
          let mut dn := ByteArray.empty
          let mut ml := ByteArray.empty
          let mut el := ByteArray.empty
          for r in c.consts do
            let cr := r.cost.getD ⟨0, 0, 0⟩
            dn := pushU32LE dn cr.dagNodes
            ml := pushU32LE ml cr.maxNatLimbs
            el := el.push cr.estTraceLog2
          pure (dn ++ ml ++ el)
        let commsBytes := Id.run do
          let mut cb := ByteArray.emptyWithCapacity (c.comms.size * 192)
          for cm in c.comms do cb := cb ++ cm.commit.hash ++ cm.secret.hash ++ cm.payload.hash
          pure cb
        have hfor_id_list : ∀ {α β : Type} (xs : List α) (init : β) (f : α → β → β),
            forIn (m := Id) xs init (fun a b => pure (ForInStep.yield (f a b))) =
              xs.foldl (fun b a => f a b) init := by
          intro α β xs; induction xs with
          | nil => intro init _; rfl
          | cons x xs ih => intro init f; rw [List.forIn_cons, List.foldl_cons]; exact ih (f x init) f
        have hfor_id_arr : ∀ {α β : Type} (xs : Array α) (init : β) (f : α → β → β),
            forIn (m := Id) xs init (fun a b => pure (ForInStep.yield (f a b))) =
              xs.foldl (fun b a => f a b) init := by
          intro α β xs init f; rw [← Array.forIn_toList, ← Array.foldl_toList]; exact hfor_id_list xs.toList init f
        have hblobsIdx_eq : blobsIdx =
            let st := c.blobs.foldl (fun (st : ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) r =>
              (st.1 ++ r.bytes, st.2.1 ++ r.addr.hash, pushU64LE st.2.2.1 st.1.size.toUInt64,
               pushU64LE st.2.2.2.1 r.bytes.size.toUInt64, st.2.2.2.2.push r.kind))
              (ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty)
            st.2.1 ++ st.2.2.1 ++ st.2.2.2.1 ++ st.2.2.2.2 := by
          dsimp only [blobsIdx, Id.run]; rw [hfor_id_arr]; rfl
        have hconstsIdx_eq : constsIdx =
            let st := c.consts.foldl (fun (st : ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) r =>
              (st.1 ++ r.bytes, st.2.1 ++ r.addr.hash, pushU64LE st.2.2.1 st.1.size.toUInt64,
               pushU32LE st.2.2.2.1 r.bytes.size.toUInt32, pushU32LE st.2.2.2.2 r.flags))
              (ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty)
            st.2.1 ++ st.2.2.1 ++ st.2.2.2.1 ++ st.2.2.2.2 := by
          dsimp only [constsIdx, Id.run]; rw [hfor_id_arr]; rfl
        have hassBytes_eq : assBytes =
            c.assumptions.foldl (fun ab a => ab ++ a.hash) (ByteArray.emptyWithCapacity (c.assumptions.size * 64)) := by
          dsimp only [assBytes, Id.run]; rw [hfor_id_arr]; rfl
        have hcommsBytes_eq : commsBytes =
            c.comms.foldl (fun cb cm => cb ++ cm.commit.hash ++ cm.secret.hash ++ cm.payload.hash)
              (ByteArray.emptyWithCapacity (c.comms.size * 192)) := by
          dsimp only [commsBytes, Id.run]; rw [hfor_id_arr]; rfl
        have hsh_fold_eq : sparseHints =
            (List.range' 0 c.consts.size).foldl (fun __s i =>
              match c.consts[i]!.hint with | some h => __s.push (i.toUInt32, h) | none => __s) #[] := by
          have hrng : List.range' ([:c.consts.size].start) ([:c.consts.size].size) ([:c.consts.size].step) =
              List.range' 0 c.consts.size := by simp [Std.Legacy.Range.size]
          dsimp only [sparseHints, Id.run]
          rw [Std.Legacy.Range.forIn_eq_forIn_range', hrng]
          generalize List.range' 0 c.consts.size = xs
          generalize (#[] : Array (UInt32 × UInt32)) = init
          induction xs generalizing init with
          | nil => rfl
          | cons x xs ih =>
            rw [List.forIn_cons, List.foldl_cons]
            cases hc : c.consts[x]!.hint <;> exact ih _
        have hci_tuple_eq :
            let st := c.consts.foldl (fun (st : ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) r =>
              (st.1 ++ r.bytes, st.2.1 ++ r.addr.hash, pushU64LE st.2.2.1 st.1.size.toUInt64,
               pushU32LE st.2.2.2.1 r.bytes.size.toUInt32, pushU32LE st.2.2.2.2 r.flags))
              (ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty)
            st.2.1 = c.consts.foldl (fun acc row => acc ++ row.addr.hash) ByteArray.empty ∧
            st.2.2.1 = (c.consts.foldl (fun (off, bs) row =>
              (off + row.bytes.size.toUInt64, pushU64LE bs off)) (0, ByteArray.empty)).2 ∧
            st.2.2.2.1 = c.consts.foldl (fun acc row => pushU32LE acc row.bytes.size.toUInt32) ByteArray.empty ∧
            st.2.2.2.2 = c.consts.foldl (fun acc row => pushU32LE acc row.flags) ByteArray.empty := by
          have hgen : ∀ (xs : List ConstRowV6) (cd ca co cl cf : ByteArray) (off : UInt64),
              cd.size.toUInt64 = off →
              let st := xs.foldl (fun (st : ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) r =>
                (st.1 ++ r.bytes, st.2.1 ++ r.addr.hash, pushU64LE st.2.2.1 st.1.size.toUInt64,
                 pushU32LE st.2.2.2.1 r.bytes.size.toUInt32, pushU32LE st.2.2.2.2 r.flags))
                (cd, ca, co, cl, cf)
              st.2.1 = xs.foldl (fun acc row => acc ++ row.addr.hash) ca ∧
              st.2.2.1 = (xs.foldl (fun (o, bs) row => (o + row.bytes.size.toUInt64, pushU64LE bs o)) (off, co)).2 ∧
              st.2.2.2.1 = xs.foldl (fun acc row => pushU32LE acc row.bytes.size.toUInt32) cl ∧
              st.2.2.2.2 = xs.foldl (fun acc row => pushU32LE acc row.flags) cf := by
            intro xs; induction xs with
            | nil => intro _ _ _ _ _ _ _; exact ⟨rfl, rfl, rfl, rfl⟩
            | cons r rs ih =>
              intro cd ca co cl cf off hoff
              rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, hoff]
              exact ih _ _ _ _ _ _ (by
                rw [ByteArray.size_append, ← hoff]
                change (cd.size + r.bytes.size).toUInt64 = cd.size.toUInt64 + r.bytes.size.toUInt64
                exact UInt64.ofNat_add _ _)
          simpa only [← Array.foldl_toList] using
            hgen c.consts.toList ByteArray.empty ByteArray.empty ByteArray.empty ByteArray.empty ByteArray.empty 0 rfl
        have hconstsIdx_unfold : constsIdx =
            c.consts.foldl (fun acc row => acc ++ row.addr.hash) ByteArray.empty ++
            (c.consts.foldl (fun (off, bs) row =>
              (off + row.bytes.size.toUInt64, pushU64LE bs off)) (0, ByteArray.empty)).2 ++
            c.consts.foldl (fun acc row => pushU32LE acc row.bytes.size.toUInt32) ByteArray.empty ++
            c.consts.foldl (fun acc row => pushU32LE acc row.flags) ByteArray.empty := by
          rw [hconstsIdx_eq]; dsimp only
          rw [hci_tuple_eq.1, hci_tuple_eq.2.1, hci_tuple_eq.2.2.1, hci_tuple_eq.2.2.2]
        -- Build the 10-step body explicitly so every bound chains cleanly without `repeat`.
        let s1 := appendStep buf0 #[] SEC_BLOBS_DATA c.blobs.size blobsData
        let s2 := appendStep s1.1 s1.2 SEC_CONSTS_DATA c.consts.size constsData
        let s3 := appendStep s2.1 s2.2 SEC_BLOBS_IDX c.blobs.size blobsIdx
        let s4 := appendStep s3.1 s3.2 SEC_CONSTS_IDX c.consts.size constsIdx
        let s5 := hstep_opt s4.1 s4.2 (!sparseHints.isEmpty) SEC_ANON_HINTS sparseHints.size hintsBytes
        let s6 := hstep_opt s5.1 s5.2 c.roleBinding.isSome SEC_ROLE_BINDING 1 (c.roleBinding.getD ByteArray.empty)
        let s7 := hstep_opt s6.1 s6.2 (!c.assumptions.isEmpty) SEC_ASSUMPTIONS c.assumptions.size assBytes
        let s8 := hstep_opt s7.1 s7.2 hasCost SEC_COST_INDEX c.consts.size costBytes
        let s9 := hstep_opt s8.1 s8.2 (!c.comms.isEmpty) SEC_COMMS c.comms.size commsBytes
        let s10 := hstep_opt s9.1 s9.2 c.circuitMeta.isSome SEC_CIRCUIT_META 1 (c.circuitMeta.getD ByteArray.empty)
        let s11 := hstep_opt s10.1 s10.2 (!c.names.isEmpty) SEC_NAMES c.names.size (encodeNamesSection c.names)
        have he_bytes : (let storedRoot := merkleV1Root (c.consts.map (·.addr))
            let dirBytes := s11.2.foldl (fun acc e => acc ++ e.encode)
              (pushU32LE (pushU32LE ByteArray.empty s11.2.size.toUInt32) 0 ++ storedRoot.hash)
            let dirOff := (padTo64 s11.1).size
            let dirLen := dirBytes.size
            let bufFinal := padTo64 (padTo64 s11.1 ++ dirBytes)
            let footerCore := pushU32LE (pushU32LE (pushU64LE (pushU64LE ByteArray.empty dirOff.toUInt64) dirLen.toUInt64) c.mainRank) flags
            let footer := footerCore ++ b2m16Prefix32 (footerCore ++ storedRoot.hash) ++ headerBytes ++ pushU32LE ByteArray.empty 0
            bufFinal ++ footer) = bytes := by
          have hrng : List.range' [:c.consts.size].start [:c.consts.size].size [:c.consts.size].step =
              List.range' 0 c.consts.size := by simp [Std.Legacy.Range.size]
          have hsh_ex : forIn (m := Except String)
              (List.range' [:c.consts.size].start [:c.consts.size].size [:c.consts.size].step) #[]
              (fun i __s => IxeContainerV6.encode.match_1
                (fun _ => Except String (ForInStep (Array (UInt32 × UInt32))))
                c.consts[i]!.hint
                (fun h => Except.ok (ForInStep.yield (__s.push (i.toUInt32, h))))
                (fun _ => Except.ok (ForInStep.yield __s))) =
              Except.ok sparseHints := by
            rw [hrng, hsh_fold_eq]
            generalize List.range' 0 c.consts.size = xs
            generalize (#[] : Array (UInt32 × UInt32)) = init
            induction xs generalizing init with
            | nil => rfl
            | cons x xs ih =>
              rw [List.forIn_cons, List.foldl_cons]
              cases hc : c.consts[x]!.hint <;> exact ih _
          have hblobsData_eq : blobsData = c.blobs.foldl (fun d r => d ++ r.bytes) ByteArray.empty := by
            dsimp only [blobsData, Id.run]; rw [hfor_id_arr]; rfl
          have hconstsData_eq : constsData = c.consts.foldl (fun d r => d ++ r.bytes) ByteArray.empty := by
            dsimp only [constsData, Id.run]; rw [hfor_id_arr]; rfl
          have hhintsBytes_eq : hintsBytes =
              if sparseHints.size * 5 < c.consts.size * 2 then
                sparseHints.foldl (fun hb p => pushU32LE (pushU32LE hb p.1) p.2) (ByteArray.empty.push 1)
              else c.consts.foldl (fun hb r => pushU32LE hb (r.hint.getD 0)) (ByteArray.empty.push 0) := by
            dsimp only [hintsBytes, Id.run]
            by_cases hu : sparseHints.size * 5 < c.consts.size * 2
            · simp only [hu, ↓reduceIte]; rw [hfor_id_arr]; rfl
            · simp only [hu, ↓reduceIte]; rw [hfor_id_arr]; rfl
          have hcostBytes_eq : costBytes =
              let st := c.consts.foldl (fun (st : ByteArray × ByteArray × ByteArray) r =>
                let cr := r.cost.getD ⟨0, 0, 0⟩
                (pushU32LE st.1 cr.dagNodes, pushU32LE st.2.1 cr.maxNatLimbs, st.2.2.push cr.estTraceLog2))
                (ByteArray.empty, ByteArray.empty, ByteArray.empty)
              st.1 ++ st.2.1 ++ st.2.2 := by
            dsimp only [costBytes, Id.run]; rw [hfor_id_arr]; rfl
          -- Peel `sparseHints` cleanly without running `kabstract` over the full `he` term.
          have hpeel_sh : ∀ {α : Type} {a : Except String α}
              {k : α → Except String ByteArray} {b : ByteArray} {v : α},
              a = Except.ok v →
              Except.map.match_1 (fun _ => Except String ByteArray) a
                (fun err => Except.error err) k = Except.ok b →
              k v = Except.ok b := by
            intro _ _ _ _ _ ha hk; subst ha; exact hk
          have he1 := hpeel_sh hsh_ex he
          -- Build `s4r` matching `he1`'s exact `Array.foldl` expressions, then peel linearly via opaque continuations.
          have hblobs_fst : (c.blobs.foldl (fun (st : ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) r =>
              (st.1 ++ r.bytes, st.2.1 ++ r.addr.hash, pushU64LE st.2.2.1 st.1.size.toUInt64,
               pushU64LE st.2.2.2.1 r.bytes.size.toUInt64, st.2.2.2.2.push r.kind))
              (ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty)).1 = blobsData := by
            have hg : ∀ (xs : List BlobRowV6) (bd ba bo bl bk : ByteArray),
                (xs.foldl (fun (st : ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) r =>
                  (st.1 ++ r.bytes, st.2.1 ++ r.addr.hash, pushU64LE st.2.2.1 st.1.size.toUInt64,
                   pushU64LE st.2.2.2.1 r.bytes.size.toUInt64, st.2.2.2.2.push r.kind))
                  (bd, ba, bo, bl, bk)).1 = xs.foldl (fun d r => d ++ r.bytes) bd := by
              intro xs; induction xs with
              | nil => intros; rfl
              | cons r rs ih => intros; rw [List.foldl_cons, List.foldl_cons]; exact ih _ _ _ _ _
            rw [hblobsData_eq, ← Array.foldl_toList, ← Array.foldl_toList]
            exact hg c.blobs.toList ByteArray.empty ByteArray.empty ByteArray.empty ByteArray.empty ByteArray.empty
          have hconsts_fst : (c.consts.foldl (fun (st : ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) r =>
              (st.1 ++ r.bytes, st.2.1 ++ r.addr.hash, pushU64LE st.2.2.1 st.1.size.toUInt64,
               pushU32LE st.2.2.2.1 r.bytes.size.toUInt32, pushU32LE st.2.2.2.2 r.flags))
              (ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty)).1 = constsData := by
            have hg : ∀ (xs : List ConstRowV6) (cd ca co cl cf : ByteArray),
                (xs.foldl (fun (st : ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) r =>
                  (st.1 ++ r.bytes, st.2.1 ++ r.addr.hash, pushU64LE st.2.2.1 st.1.size.toUInt64,
                   pushU32LE st.2.2.2.1 r.bytes.size.toUInt32, pushU32LE st.2.2.2.2 r.flags))
                  (cd, ca, co, cl, cf)).1 = xs.foldl (fun d r => d ++ r.bytes) cd := by
              intro xs; induction xs with
              | nil => intros; rfl
              | cons r rs ih => intros; rw [List.foldl_cons, List.foldl_cons]; exact ih _ _ _ _ _
            rw [hconstsData_eq, ← Array.foldl_toList, ← Array.foldl_toList]
            exact hg c.consts.toList ByteArray.empty ByteArray.empty ByteArray.empty ByteArray.empty ByteArray.empty
          have hs4_raw_eq :
              let stB := c.blobs.foldl (fun (st : ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) r =>
                (st.1 ++ r.bytes, st.2.1 ++ r.addr.hash, pushU64LE st.2.2.1 st.1.size.toUInt64,
                 pushU64LE st.2.2.2.1 r.bytes.size.toUInt64, st.2.2.2.2.push r.kind))
                (ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty)
              let stC := c.consts.foldl (fun (st : ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) r =>
                (st.1 ++ r.bytes, st.2.1 ++ r.addr.hash, pushU64LE st.2.2.1 st.1.size.toUInt64,
                 pushU32LE st.2.2.2.1 r.bytes.size.toUInt32, pushU32LE st.2.2.2.2 r.flags))
                (ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty)
              let p1 := appendStep buf0 #[] SEC_BLOBS_DATA c.blobs.size stB.1
              let p2 := appendStep p1.1 p1.2 SEC_CONSTS_DATA c.consts.size stC.1
              let p3 := appendStep p2.1 p2.2 SEC_BLOBS_IDX c.blobs.size (stB.2.1 ++ stB.2.2.1 ++ stB.2.2.2.1 ++ stB.2.2.2.2)
              appendStep p3.1 p3.2 SEC_CONSTS_IDX c.consts.size (stC.2.1 ++ stC.2.2.1 ++ stC.2.2.2.1 ++ stC.2.2.2.2) = s4 := by
            dsimp only
            rw [hblobs_fst, hconsts_fst, ← hblobsIdx_eq, ← hconstsIdx_eq]
          -- Linear peel helper lemmas: ZERO matching on concrete continuations!
          have hpeel_hints : ∀ (k : ByteArray → Array DirEntry64 → Except String ByteArray)
              (p : ByteArray × Array DirEntry64),
              (if (!sparseHints.isEmpty) = true then
                if sparseHints.size * 5 < c.consts.size * 2 then
                  Except.map.match_1 (fun _ => Except String ByteArray)
                    (forIn (m := Except String) sparseHints
                      (ByteArray.empty.push (if sparseHints.size * 5 < c.consts.size * 2 then 1 else 0))
                      (fun x __s => Except.ok (ForInStep.yield (pushU32LE (pushU32LE __s x.1) x.2))))
                    (fun err => Except.error err)
                    (fun hb => k (appendStep p.1 p.2 SEC_ANON_HINTS sparseHints.size hb).1
                      (appendStep p.1 p.2 SEC_ANON_HINTS sparseHints.size hb).2)
                else
                  Except.map.match_1 (fun _ => Except String ByteArray)
                    (forIn (m := Except String) c.consts
                      (ByteArray.empty.push (if sparseHints.size * 5 < c.consts.size * 2 then 1 else 0))
                      (fun row __s => Except.ok (ForInStep.yield (pushU32LE __s (row.hint.getD 0)))))
                    (fun err => Except.error err)
                    (fun hb => k (appendStep p.1 p.2 SEC_ANON_HINTS sparseHints.size hb).1
                      (appendStep p.1 p.2 SEC_ANON_HINTS sparseHints.size hb).2)
               else k p.1 p.2) = Except.ok bytes →
              let p' := hstep_opt p.1 p.2 (!sparseHints.isEmpty) SEC_ANON_HINTS sparseHints.size hintsBytes
              k p'.1 p'.2 = Except.ok bytes := by
            intro k p h
            cases hsh : (!sparseHints.isEmpty) with
            | false => simp only [hsh, Bool.false_eq_true, ↓reduceIte, hstep_opt] at h ⊢; exact h
            | true =>
              simp only [hsh, ↓reduceIte, hstep_opt] at h ⊢
              by_cases hsp : sparseHints.size * 5 < c.consts.size * 2
              · simp only [hsp, ↓reduceIte] at h
                have hfp := hpeel_sh (hfor_ok_arr sparseHints (ByteArray.empty.push 1)
                  (fun x __s => pushU32LE (pushU32LE __s x.1) x.2)) h
                have hh : hintsBytes = sparseHints.foldl (fun __s x => pushU32LE (pushU32LE __s x.1) x.2) (ByteArray.empty.push 1) := by
                  rw [hhintsBytes_eq]; simp only [hsp, ↓reduceIte]
                rw [hh]; exact hfp
              · simp only [hsp, ↓reduceIte] at h
                have hfp := hpeel_sh (hfor_ok_arr c.consts (ByteArray.empty.push 0)
                  (fun row __s => pushU32LE __s (row.hint.getD 0))) h
                have hh : hintsBytes = c.consts.foldl (fun __s row => pushU32LE __s (row.hint.getD 0)) (ByteArray.empty.push 0) := by
                  rw [hhintsBytes_eq]; simp only [hsp, ↓reduceIte]
                rw [hh]; exact hfp
          have hpeel_ass : ∀ (k : ByteArray → Array DirEntry64 → Except String ByteArray)
              (p : ByteArray × Array DirEntry64),
              (if (!c.assumptions.isEmpty) = true then
                Except.map.match_1 (fun _ => Except String ByteArray)
                  (forIn (m := Except String) c.assumptions (ByteArray.emptyWithCapacity (c.assumptions.size * 64))
                    (fun a __s => Except.ok (ForInStep.yield (__s ++ a.hash))))
                  (fun err => Except.error err)
                  (fun ab => k (appendStep p.1 p.2 SEC_ASSUMPTIONS c.assumptions.size ab).1
                    (appendStep p.1 p.2 SEC_ASSUMPTIONS c.assumptions.size ab).2)
               else k p.1 p.2) = Except.ok bytes →
              let p' := hstep_opt p.1 p.2 (!c.assumptions.isEmpty) SEC_ASSUMPTIONS c.assumptions.size assBytes
              k p'.1 p'.2 = Except.ok bytes := by
            intro k p h
            cases has : (!c.assumptions.isEmpty) with
            | false => simp only [has, Bool.false_eq_true, ↓reduceIte, hstep_opt] at h ⊢; exact h
            | true =>
              simp only [has, ↓reduceIte, hstep_opt] at h ⊢
              have hfp := hpeel_sh (hfor_ok_arr c.assumptions (ByteArray.emptyWithCapacity (c.assumptions.size * 64))
                (fun a __s => __s ++ a.hash)) h
              rw [hassBytes_eq]; exact hfp
          have hpeel_cost : ∀ (k : ByteArray → Array DirEntry64 → Except String ByteArray)
              (p : ByteArray × Array DirEntry64),
              (if hasCost = true then
                Except.map.match_1 (fun _ => Except String ByteArray)
                  (forIn (m := Except String) c.consts (ByteArray.empty, ByteArray.empty, ByteArray.empty)
                    (fun row __s => Except.ok (ForInStep.yield
                      (pushU32LE __s.1 (row.cost.getD ⟨0, 0, 0⟩).dagNodes,
                       pushU32LE __s.2.1 (row.cost.getD ⟨0, 0, 0⟩).maxNatLimbs,
                       __s.2.2.push (row.cost.getD ⟨0, 0, 0⟩).estTraceLog2))))
                  (fun err => Except.error err)
                  (fun st => k (appendStep p.1 p.2 SEC_COST_INDEX c.consts.size (st.1 ++ st.2.1 ++ st.2.2)).1
                    (appendStep p.1 p.2 SEC_COST_INDEX c.consts.size (st.1 ++ st.2.1 ++ st.2.2)).2)
               else k p.1 p.2) = Except.ok bytes →
              let p' := hstep_opt p.1 p.2 hasCost SEC_COST_INDEX c.consts.size costBytes
              k p'.1 p'.2 = Except.ok bytes := by
            intro k p h
            cases hco : hasCost with
            | false => simp only [hco, Bool.false_eq_true, ↓reduceIte, hstep_opt] at h ⊢; exact h
            | true =>
              simp only [hco, ↓reduceIte, hstep_opt] at h ⊢
              have hfp := hpeel_sh (hfor_ok_arr c.consts (ByteArray.empty, ByteArray.empty, ByteArray.empty)
                (fun row __s =>
                  (pushU32LE __s.1 (row.cost.getD ⟨0, 0, 0⟩).dagNodes,
                   pushU32LE __s.2.1 (row.cost.getD ⟨0, 0, 0⟩).maxNatLimbs,
                   __s.2.2.push (row.cost.getD ⟨0, 0, 0⟩).estTraceLog2))) h
              rw [hcostBytes_eq]; exact hfp
          have hpeel_comms : ∀ (k : ByteArray → Array DirEntry64 → Except String ByteArray)
              (p : ByteArray × Array DirEntry64),
              (if (!c.comms.isEmpty) = true then
                Except.map.match_1 (fun _ => Except String ByteArray)
                  (forIn (m := Except String) c.comms (ByteArray.emptyWithCapacity (c.comms.size * 192))
                    (fun cm __s => Except.ok (ForInStep.yield (__s ++ cm.commit.hash ++ cm.secret.hash ++ cm.payload.hash))))
                  (fun err => Except.error err)
                  (fun cb => k (appendStep p.1 p.2 SEC_COMMS c.comms.size cb).1
                    (appendStep p.1 p.2 SEC_COMMS c.comms.size cb).2)
               else k p.1 p.2) = Except.ok bytes →
              let p' := hstep_opt p.1 p.2 (!c.comms.isEmpty) SEC_COMMS c.comms.size commsBytes
              k p'.1 p'.2 = Except.ok bytes := by
            intro k p h
            cases hcm : (!c.comms.isEmpty) with
            | false => simp only [hcm, Bool.false_eq_true, ↓reduceIte, hstep_opt] at h ⊢; exact h
            | true =>
              simp only [hcm, ↓reduceIte, hstep_opt] at h ⊢
              have hfp := hpeel_sh (hfor_ok_arr c.comms (ByteArray.emptyWithCapacity (c.comms.size * 192))
                (fun cm __s => __s ++ cm.commit.hash ++ cm.secret.hash ++ cm.payload.hash)) h
              rw [hcommsBytes_eq]; exact hfp
          have hpeel_rb : ∀ (k : ByteArray → Array DirEntry64 → Except String ByteArray)
              (p : ByteArray × Array DirEntry64),
              (match c.roleBinding with
                | some rb => k (appendStep p.1 p.2 SEC_ROLE_BINDING 1 rb).1
                    (appendStep p.1 p.2 SEC_ROLE_BINDING 1 rb).2
                | _ => k p.1 p.2) = Except.ok bytes →
              let p' := hstep_opt p.1 p.2 c.roleBinding.isSome SEC_ROLE_BINDING 1 (c.roleBinding.getD ByteArray.empty)
              k p'.1 p'.2 = Except.ok bytes := by
            intro k p h
            cases hrb : c.roleBinding <;> rw [hrb] at h <;> simpa only [hstep_opt, hrb, Option.isSome, Option.getD, Bool.false_eq_true, ↓reduceIte] using h
          have hpeel_cm : ∀ (k : ByteArray → Array DirEntry64 → Except String ByteArray)
              (p : ByteArray × Array DirEntry64),
              (match c.circuitMeta with
                | some cm => k (appendStep p.1 p.2 SEC_CIRCUIT_META 1 cm).1
                    (appendStep p.1 p.2 SEC_CIRCUIT_META 1 cm).2
                | _ => k p.1 p.2) = Except.ok bytes →
              let p' := hstep_opt p.1 p.2 c.circuitMeta.isSome SEC_CIRCUIT_META 1 (c.circuitMeta.getD ByteArray.empty)
              k p'.1 p'.2 = Except.ok bytes := by
            intro k p h
            cases hme : c.circuitMeta <;> rw [hme] at h <;> simpa only [hstep_opt, hme, Option.isSome, Option.getD, Bool.false_eq_true, ↓reduceIte] using h
          have hpeel_names : ∀ (k : ByteArray → Array DirEntry64 → Except String ByteArray)
              (p : ByteArray × Array DirEntry64),
              (if (!c.names.isEmpty) = true then
                k (appendStep p.1 p.2 SEC_NAMES c.names.size (encodeNamesSection c.names)).1
                  (appendStep p.1 p.2 SEC_NAMES c.names.size (encodeNamesSection c.names)).2
               else k p.1 p.2) = Except.ok bytes →
              let p' := hstep_opt p.1 p.2 (!c.names.isEmpty) SEC_NAMES c.names.size (encodeNamesSection c.names)
              k p'.1 p'.2 = Except.ok bytes := by
            intro k p h
            cases hnm : (!c.names.isEmpty) <;> rw [hnm] at h <;> simpa only [hstep_opt, hnm, Bool.false_eq_true, ↓reduceIte] using h
          let k11 (buf : ByteArray) (dir : Array DirEntry64) : Except String ByteArray :=
            let storedRoot := merkleV1Root (c.consts.map (·.addr))
            Except.map.match_1 (fun _ => Except String ByteArray)
              (forIn (m := Except String) dir
                (pushU32LE (pushU32LE ByteArray.empty dir.size.toUInt32) 0 ++ storedRoot.hash)
                (fun e __s => Except.ok (ForInStep.yield (__s ++ e.encode))))
              (fun err => Except.error err)
              (fun dirBytes =>
                let dirOff := (padTo64 buf).size
                let dirLen := dirBytes.size
                let bufFinal := padTo64 (padTo64 buf ++ dirBytes)
                let footerCore := pushU32LE (pushU32LE (pushU64LE (pushU64LE ByteArray.empty dirOff.toUInt64) dirLen.toUInt64) c.mainRank) flags
                let footer := footerCore ++ b2m16Prefix32 (footerCore ++ storedRoot.hash) ++ headerBytes ++ pushU32LE ByteArray.empty 0
                Except.ok (bufFinal ++ footer))
          let k10 (buf : ByteArray) (dir : Array DirEntry64) : Except String ByteArray :=
            if (!c.names.isEmpty) = true then
              k11 (appendStep buf dir SEC_NAMES c.names.size (encodeNamesSection c.names)).1
                (appendStep buf dir SEC_NAMES c.names.size (encodeNamesSection c.names)).2
            else k11 buf dir
          let k9 (buf : ByteArray) (dir : Array DirEntry64) : Except String ByteArray :=
            match c.circuitMeta with
            | some cm => k10 (appendStep buf dir SEC_CIRCUIT_META 1 cm).1 (appendStep buf dir SEC_CIRCUIT_META 1 cm).2
            | _ => k10 buf dir
          let k8 (buf : ByteArray) (dir : Array DirEntry64) : Except String ByteArray :=
            if (!c.comms.isEmpty) = true then
              Except.map.match_1 (fun _ => Except String ByteArray)
                (forIn (m := Except String) c.comms (ByteArray.emptyWithCapacity (c.comms.size * 192))
                  (fun cm __s => Except.ok (ForInStep.yield (__s ++ cm.commit.hash ++ cm.secret.hash ++ cm.payload.hash))))
                (fun err => Except.error err)
                (fun cb => k9 (appendStep buf dir SEC_COMMS c.comms.size cb).1 (appendStep buf dir SEC_COMMS c.comms.size cb).2)
            else k9 buf dir
          let k7 (buf : ByteArray) (dir : Array DirEntry64) : Except String ByteArray :=
            if hasCost = true then
              Except.map.match_1 (fun _ => Except String ByteArray)
                (forIn (m := Except String) c.consts (ByteArray.empty, ByteArray.empty, ByteArray.empty)
                  (fun row __s => Except.ok (ForInStep.yield
                    (pushU32LE __s.1 (row.cost.getD ⟨0, 0, 0⟩).dagNodes,
                     pushU32LE __s.2.1 (row.cost.getD ⟨0, 0, 0⟩).maxNatLimbs,
                     __s.2.2.push (row.cost.getD ⟨0, 0, 0⟩).estTraceLog2))))
                (fun err => Except.error err)
                (fun st => k8 (appendStep buf dir SEC_COST_INDEX c.consts.size (st.1 ++ st.2.1 ++ st.2.2)).1
                  (appendStep buf dir SEC_COST_INDEX c.consts.size (st.1 ++ st.2.1 ++ st.2.2)).2)
            else k8 buf dir
          let k6 (buf : ByteArray) (dir : Array DirEntry64) : Except String ByteArray :=
            if (!c.assumptions.isEmpty) = true then
              Except.map.match_1 (fun _ => Except String ByteArray)
                (forIn (m := Except String) c.assumptions (ByteArray.emptyWithCapacity (c.assumptions.size * 64))
                  (fun a __s => Except.ok (ForInStep.yield (__s ++ a.hash))))
                (fun err => Except.error err)
                (fun ab => k7 (appendStep buf dir SEC_ASSUMPTIONS c.assumptions.size ab).1
                  (appendStep buf dir SEC_ASSUMPTIONS c.assumptions.size ab).2)
            else k7 buf dir
          let k5 (buf : ByteArray) (dir : Array DirEntry64) : Except String ByteArray :=
            match c.roleBinding with
            | some rb => k6 (appendStep buf dir SEC_ROLE_BINDING 1 rb).1 (appendStep buf dir SEC_ROLE_BINDING 1 rb).2
            | _ => k6 buf dir
          let stB := c.blobs.foldl (fun (st : ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) r =>
            (st.1 ++ r.bytes, st.2.1 ++ r.addr.hash, pushU64LE st.2.2.1 st.1.size.toUInt64,
             pushU64LE st.2.2.2.1 r.bytes.size.toUInt64, st.2.2.2.2.push r.kind))
            (ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty)
          let stC := c.consts.foldl (fun (st : ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) r =>
            (st.1 ++ r.bytes, st.2.1 ++ r.addr.hash, pushU64LE st.2.2.1 st.1.size.toUInt64,
             pushU32LE st.2.2.2.1 r.bytes.size.toUInt32, pushU32LE st.2.2.2.2 r.flags))
            (ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty)
          let p1 := appendStep buf0 #[] SEC_BLOBS_DATA c.blobs.size stB.1
          let p2 := appendStep p1.1 p1.2 SEC_CONSTS_DATA c.consts.size stC.1
          let p3 := appendStep p2.1 p2.2 SEC_BLOBS_IDX c.blobs.size (stB.2.1 ++ stB.2.2.1 ++ stB.2.2.2.1 ++ stB.2.2.2.2)
          let s4r := appendStep p3.1 p3.2 SEC_CONSTS_IDX c.consts.size (stC.2.1 ++ stC.2.2.1 ++ stC.2.2.2.1 ++ stC.2.2.2.2)
          -- Now chain the 6 peels in exact `encode` order (0.01s total!).
          have h5 := hpeel_hints k5 s4r he1
          have h5' : let p' := hstep_opt s4.1 s4.2 (!sparseHints.isEmpty) SEC_ANON_HINTS sparseHints.size hintsBytes
              k5 p'.1 p'.2 = Except.ok bytes := by
            have heq : s4r = s4 := hs4_raw_eq
            rwa [heq] at h5
          have h6 := hpeel_rb k6 s5 h5'
          have h7 := hpeel_ass k7 s6 h6
          have h8 := hpeel_cost k8 s7 h7
          have h9 := hpeel_comms k9 s8 h8
          have h10 := hpeel_cm k10 s9 h9
          have h11 := hpeel_names k11 s10 h10
          have h11' := hpeel_sh (hfor_ok_arr s11.2
            (pushU32LE (pushU32LE ByteArray.empty s11.2.size.toUInt32) 0 ++ (merkleV1Root (c.consts.map (·.addr))).hash)
            (fun e __s => __s ++ e.encode)) h11
          exact Except.ok.inj h11'
        rw [← he_bytes] at hfit ⊢
        have h11_lt : s11.1.size < UInt64.size := Nat.lt_of_le_of_lt (hbody_bound flags s11.1 s11.2) hfit
        have h10_le : s10.1.size ≤ s11.1.size := hopt_mono s10.1 s10.2 _ _ _ _
        have h10_lt : s10.1.size < UInt64.size := Nat.lt_of_le_of_lt h10_le h11_lt
        have h9_le : s9.1.size ≤ s10.1.size := hopt_mono s9.1 s9.2 _ _ _ _
        have h8_le : s8.1.size ≤ s9.1.size := hopt_mono s8.1 s8.2 _ _ _ _
        have h7_le : s7.1.size ≤ s8.1.size := hopt_mono s7.1 s7.2 _ _ _ _
        have h6_le : s6.1.size ≤ s7.1.size := hopt_mono s6.1 s6.2 _ _ _ _
        have h5_le : s5.1.size ≤ s6.1.size := hopt_mono s5.1 s5.2 _ _ _ _
        have h4_le : s4.1.size ≤ s5.1.size := hopt_mono s4.1 s4.2 _ _ _ _
        have h3_le : s3.1.size ≤ s4.1.size := hbuf_sz_mono s3.1 s3.2 _ _ _
        have h2_le : s2.1.size ≤ s3.1.size := hbuf_sz_mono s2.1 s2.2 _ _ _
        have h1_le : s1.1.size ≤ s2.1.size := hbuf_sz_mono s1.1 s1.2 _ _ _
        have h0_le : buf0.size ≤ s1.1.size := hbuf_sz_mono buf0 #[] _ _ _
        have h9_lt : s9.1.size < UInt64.size := Nat.lt_of_le_of_lt h9_le h10_lt
        have h8_lt : s8.1.size < UInt64.size := Nat.lt_of_le_of_lt h8_le h9_lt
        have h7_lt : s7.1.size < UInt64.size := Nat.lt_of_le_of_lt h7_le h8_lt
        have h6_lt : s6.1.size < UInt64.size := Nat.lt_of_le_of_lt h6_le h7_lt
        have h5_lt : s5.1.size < UInt64.size := Nat.lt_of_le_of_lt h5_le h6_lt
        have h4_lt : s4.1.size < UInt64.size := Nat.lt_of_le_of_lt h4_le h5_lt
        have h3_lt : s3.1.size < UInt64.size := Nat.lt_of_le_of_lt h3_le h4_lt
        have h2_lt : s2.1.size < UInt64.size := Nat.lt_of_le_of_lt h2_le h3_lt
        have h1_lt : s1.1.size < UInt64.size := Nat.lt_of_le_of_lt h1_le h2_lt
        -- Count bounds derived directly from payload sizes inside `s10.1.size < UInt64.size`.
        have hblobs_cnt : c.blobs.size < UInt64.size := by
          have hba_eq : (c.blobs.foldl (fun (st : ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) r =>
              (st.1 ++ r.bytes, st.2.1 ++ r.addr.hash, pushU64LE st.2.2.1 st.1.size.toUInt64,
               pushU64LE st.2.2.2.1 r.bytes.size.toUInt64, st.2.2.2.2.push r.kind))
              (ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty)).2.1 =
              c.blobs.foldl (fun acc r => acc ++ r.addr.hash) ByteArray.empty := by
            have hg : ∀ (xs : List BlobRowV6) (bd ba bo bl : ByteArray) (bk : ByteArray),
                (xs.foldl (fun (st : ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) r =>
                  (st.1 ++ r.bytes, st.2.1 ++ r.addr.hash, pushU64LE st.2.2.1 st.1.size.toUInt64,
                   pushU64LE st.2.2.2.1 r.bytes.size.toUInt64, st.2.2.2.2.push r.kind))
                  (bd, ba, bo, bl, bk)).2.1 = xs.foldl (fun acc r => acc ++ r.addr.hash) ba := by
              intro xs; induction xs with
              | nil => intros; rfl
              | cons r rs ih => intros; rw [List.foldl_cons, List.foldl_cons]; exact ih _ _ _ _ _
            simpa only [← Array.foldl_toList] using
              hg c.blobs.toList ByteArray.empty ByteArray.empty ByteArray.empty ByteArray.empty ByteArray.empty
          have hb_ge : c.blobs.size * 64 ≤ blobsIdx.size := by
            have h1 := foldl_concat_addr64_size (c.blobs.map (·.addr)).toList ByteArray.empty hblobs_64
            simp only [Array.toList_map, List.foldl_map, ByteArray.size_empty, Nat.zero_add,
              List.length_map, Array.length_toList] at h1
            have hba_sz : (c.blobs.foldl (fun acc r => acc ++ r.addr.hash) ByteArray.empty).size =
                c.blobs.size * 64 := by
              rw [← Array.foldl_toList]; exact h1
            rw [hblobsIdx_eq]; dsimp only; rw [hba_eq]
            simp only [ByteArray.size_append, hba_sz]; omega
          have hpay_le : blobsIdx.size ≤ s3.1.size :=
            Nat.le_trans (by simp [ByteArray.size_append]) (padTo64_size_ge _)
          omega
        have hconsts_cnt : c.consts.size < UInt64.size := by
          have hpay_le : constsIdx.size ≤ s4.1.size :=
            Nat.le_trans (by simp [ByteArray.size_append]) (padTo64_size_ge _)
          have hc_ge : constsIdx.size = c.consts.size * 80 := by
            rw [hconstsIdx_unfold]; exact hconsts_idx_payload.1
          omega
        have hsh_cnt : sparseHints.size < UInt64.size := by
          have hsh_le : sparseHints.size ≤ c.consts.size := by
            have : ∀ (k start : Nat) (acc : Array (UInt32 × UInt32)),
                ((List.range' start k).foldl (fun s i =>
                  match c.consts[i]!.hint with | some h => s.push (i.toUInt32, h) | none => s) acc).size ≤ acc.size + k := by
              intro k; induction k with
              | zero => intro _ acc; simp
              | succ k ih =>
                intro start acc; rw [List.range'_succ, List.foldl_cons]
                have := ih (start + 1) (match c.consts[start]!.hint with | some h => acc.push (start.toUInt32, h) | none => acc)
                cases hc : c.consts[start]!.hint with
                | none => simp only [hc] at this ⊢; omega
                | some _ => simp only [hc, Array.size_push] at this ⊢; omega
            have h0 := this c.consts.size 0 #[]
            rw [hsh_fold_eq]
            simpa only [Array.size_empty, Nat.zero_add] using h0
          omega
        have hass_cnt : c.assumptions.size < UInt64.size := by
          cases hemp : c.assumptions.isEmpty with
          | true => have := Array.isEmpty_iff_size_eq_zero.mp hemp; rw [this]; decide
          | false =>
            have ha_sz : assBytes.size = c.assumptions.size * 64 := by
              have h := foldl_concat_addr64_size c.assumptions.toList (ByteArray.emptyWithCapacity (c.assumptions.size * 64)) hass_64
              rw [hassBytes_eq, ← Array.foldl_toList, h]
              simp [ByteArray.emptyWithCapacity, ByteArray.size]; rfl
            have hpay_le : assBytes.size ≤ s7.1.size := by
              simp only [s7, hstep_opt, hemp, Bool.not_false, ↓reduceIte, appendStep]
              exact Nat.le_trans (by simp [ByteArray.size_append]) (padTo64_size_ge _)
            omega
        have hcomms_cnt : c.comms.size < UInt64.size := by
          cases hemp : c.comms.isEmpty with
          | true => have := Array.isEmpty_iff_size_eq_zero.mp hemp; rw [this]; decide
          | false =>
            have hcm_sz : ∀ (xs : List CommEntry192) (init : ByteArray),
                (∀ cm ∈ xs, cm.isValid = true) →
                (xs.foldl (fun acc cm => acc ++ cm.commit.hash ++ cm.secret.hash ++ cm.payload.hash) init).size =
                  init.size + xs.length * 192 := by
              intro xs; induction xs with
              | nil => intro init _; simp
              | cons cm cms ih =>
                intro init h
                have hv := h cm List.mem_cons_self
                unfold CommEntry192.isValid Addr64.isValid at hv
                simp only [Bool.and_eq_true, beq_iff_eq] at hv
                rw [List.foldl_cons, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
                simp only [ByteArray.size_append, hv.1.1, hv.1.2, hv.2, List.length_cons]; omega
            have hc_sz : commsBytes.size = c.comms.size * 192 := by
              rw [hcommsBytes_eq, ← Array.foldl_toList, hcm_sz c.comms.toList _ hcomms_valid]
              simp [ByteArray.emptyWithCapacity, ByteArray.size]; rfl
            have hpay_le : commsBytes.size ≤ s9.1.size := by
              simp only [s9, hstep_opt, hemp, Bool.not_false, ↓reduceIte, appendStep]
              exact Nat.le_trans (by simp [ByteArray.size_append]) (padTo64_size_ge _)
            omega
        have hnames_cnt : c.names.size < UInt64.size := by
          cases hemp : c.names.isEmpty with
          | true => have := Array.isEmpty_iff_size_eq_zero.mp hemp; rw [this]; decide
          | false =>
            have hne : c.names.size ≠ 0 := fun h0 => by
              rw [Array.isEmpty_iff_size_eq_zero.mpr h0] at hemp; cases hemp
            have hv := hnames_valid
            unfold namesValid at hv
            simp only [hne, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hv
            have hlt32 : c.names.size < UInt32.size := hv.1.1.2
            exact Nat.lt_trans hlt32 (by decide)
        -- Step through §1, §2, §1i, §2i with `hstep`.
        have hs1 := hstep buf0 #[] SEC_BLOBS_DATA c.blobs.size blobsData
          (by simp) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) h1_lt hblobs_cnt
        have hs2 := hstep s1.1 s1.2 SEC_CONSTS_DATA c.consts.size constsData
          hs1.2.2.2 (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) h2_lt hconsts_cnt
        have hs3 := hstep s2.1 s2.2 SEC_BLOBS_IDX c.blobs.size blobsIdx
          hs2.2.2.2 (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) h3_lt hblobs_cnt
        have hs4 := hstep s3.1 s3.2 SEC_CONSTS_IDX c.consts.size constsIdx
          hs3.2.2.2 (fun _ => by
            rw [hconstsIdx_unfold, hconsts_idx_payload.1]
            exact ⟨Nat.le_refl _, by rw [hconsts_idx_payload.2]; exact hconsts_valid⟩)
          (fun h => absurd h (by decide))
          h4_lt hconsts_cnt
        have hs4_pfx : s4.1.extract 0 buf0.size = buf0 := by
          have h12 : s2.1.extract 0 s1.1.size = s1.1 := hs2.2.1
          have h23 : s3.1.extract 0 s2.1.size = s2.1 := hs3.2.1
          have h34 : s4.1.extract 0 s3.1.size = s3.1 := hs4.2.1
          have hx3 := byteArray_extract_extract s4.1 0 s3.1.size 0 s2.1.size
          rw [h34, Nat.zero_add, Nat.zero_add, Nat.min_eq_left h2_le] at hx3
          have hx2 := byteArray_extract_extract s4.1 0 s2.1.size 0 s1.1.size
          rw [← hx3, h23, Nat.zero_add, Nat.zero_add, Nat.min_eq_left h1_le] at hx2
          have hx1 := byteArray_extract_extract s4.1 0 s1.1.size 0 buf0.size
          rw [← hx2, h12, Nat.zero_add, Nat.zero_add, Nat.min_eq_left h0_le] at hx1
          rw [← hx1, hs1.2.1]
        have hs4_ci : ∀ e ∈ s4.2.toList, e.id = SEC_CONSTS_IDX → e.count.toNat = c.consts.size ∧
            (Array.ofFn (n := e.count.toNat) fun ⟨j, _⟩ =>
              ⟨(s4.1.extract e.off.toNat (e.off.toNat + e.len.toNat)).extract (j * 64) (j * 64 + 64)⟩) =
              c.consts.map (·.addr) := by
          intro e he hid
          simp only [s4, s3, s2, s1, appendStep, Array.toList_push, List.mem_append, List.mem_singleton] at he
          rcases he with (((h0 | rfl) | rfl) | rfl) | rfl
          · cases h0
          · simp [SEC_BLOBS_DATA, SEC_CONSTS_IDX] at hid
          · simp [SEC_CONSTS_DATA, SEC_CONSTS_IDX] at hid
          · simp [SEC_BLOBS_IDX, SEC_CONSTS_IDX] at hid
          · have hoff_lt : (padTo64 s3.1).size < UInt64.size :=
              Nat.lt_of_le_of_lt (Nat.le_trans (by simp [ByteArray.size_append]) (padTo64_size_ge _)) h4_lt
            have hlen_lt : constsIdx.size < UInt64.size :=
              Nat.lt_of_le_of_lt (Nat.le_trans (by simp [ByteArray.size_append]) (padTo64_size_ge _)) h4_lt
            have hpay : s4.1.extract (padTo64 s3.1).size ((padTo64 s3.1).size + constsIdx.size) = constsIdx := by
              have hx := byteArray_extract_extract s4.1 0 (padTo64 s3.1 ++ constsIdx).size
                (padTo64 s3.1).size ((padTo64 s3.1).size + constsIdx.size)
              rw [padTo64_extract_prefix, Nat.zero_add, Nat.zero_add, Nat.min_eq_left (by simp [ByteArray.size_append])] at hx
              rw [← hx]
              simpa [ByteArray.extract_zero_size] using
                ByteArray.extract_append_size_add (a := padTo64 s3.1) (b := constsIdx) (i := 0) (j := constsIdx.size)
            have hoff_eq : (padTo64 s3.1).size.toUInt64.toNat = (padTo64 s3.1).size := by
              rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hoff_lt
            have hlen_eq : constsIdx.size.toUInt64.toNat = constsIdx.size := by
              rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hlen_lt
            have hcnt_eq : c.consts.size.toUInt64.toNat = c.consts.size := by
              rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hconsts_cnt
            dsimp only
            rw [hoff_eq, hlen_eq, hcnt_eq, hpay]
            exact ⟨rfl, by rw [hconstsIdx_unfold]; exact hconsts_idx_payload.2⟩
        have hs4_1ci : (s4.2.filter (fun e => e.id == SEC_CONSTS_IDX)).size = 1 := by
          simp [s4, s3, s2, s1, appendStep,
            SEC_BLOBS_DATA, SEC_CONSTS_DATA, SEC_BLOBS_IDX, SEC_CONSTS_IDX]
        have hs4_dsz : s4.2.size = 4 := by simp [s4, s3, s2, s1, appendStep]
        -- Chain the 7 optional sections via `hopt_cond`.
        have hs5 := hopt_cond s4.1 s4.2 (!sparseHints.isEmpty) SEC_ANON_HINTS sparseHints.size hintsBytes
          buf0.size buf0 (by decide) (fun _ h => absurd h (by decide)) (by omega) hs4_pfx hs4.2.2.2 hs4_ci hs4_1ci h5_lt hsh_cnt
        have hs6 := hopt_cond s5.1 s5.2 c.roleBinding.isSome SEC_ROLE_BINDING 1 (c.roleBinding.getD ByteArray.empty)
          buf0.size buf0 (by decide) (fun _ h => absurd h (by decide)) hs5.1 hs5.2.1 hs5.2.2.1 hs5.2.2.2.1 hs5.2.2.2.2.1 h6_lt (by decide)
        have hs7 := hopt_cond s6.1 s6.2 (!c.assumptions.isEmpty) SEC_ASSUMPTIONS c.assumptions.size assBytes
          buf0.size buf0 (by decide) (fun _ h => absurd h (by decide)) hs6.1 hs6.2.1 hs6.2.2.1 hs6.2.2.2.1 hs6.2.2.2.2.1 h7_lt hass_cnt
        have hs8 := hopt_cond s7.1 s7.2 hasCost SEC_COST_INDEX c.consts.size costBytes
          buf0.size buf0 (by decide) (fun _ h => absurd h (by decide)) hs7.1 hs7.2.1 hs7.2.2.1 hs7.2.2.2.1 hs7.2.2.2.2.1 h8_lt hconsts_cnt
        have hs9 := hopt_cond s8.1 s8.2 (!c.comms.isEmpty) SEC_COMMS c.comms.size commsBytes
          buf0.size buf0 (by decide) (fun _ h => absurd h (by decide)) hs8.1 hs8.2.1 hs8.2.2.1 hs8.2.2.2.1 hs8.2.2.2.2.1 h9_lt hcomms_cnt
        have hs10 := hopt_cond s9.1 s9.2 c.circuitMeta.isSome SEC_CIRCUIT_META 1 (c.circuitMeta.getD ByteArray.empty)
          buf0.size buf0 (by decide) (fun _ h => absurd h (by decide)) hs9.1 hs9.2.1 hs9.2.2.1 hs9.2.2.2.1 hs9.2.2.2.2.1 h10_lt (by decide)
        have hs11 := hopt_cond s10.1 s10.2 (!c.names.isEmpty) SEC_NAMES c.names.size (encodeNamesSection c.names)
          buf0.size buf0 (by decide)
          (fun hcond _ => verifyNamesSection_encodeNamesSection c.names
            (fun h0 => by simp [Array.isEmpty_iff_size_eq_zero.mpr h0] at hcond) hnames_valid)
          hs10.1 hs10.2.1 hs10.2.2.1 hs10.2.2.2.1 hs10.2.2.2.2.1 h11_lt hnames_cnt
        have hdsz_le11 : s11.2.size ≤ 11 := by
          have h5d : s5.2.size ≤ s4.2.size + 1 := hs5.2.2.2.2.2
          have h6d : s6.2.size ≤ s5.2.size + 1 := hs6.2.2.2.2.2
          have h7d : s7.2.size ≤ s6.2.size + 1 := hs7.2.2.2.2.2
          have h8d : s8.2.size ≤ s7.2.size + 1 := hs8.2.2.2.2.2
          have h9d : s9.2.size ≤ s8.2.size + 1 := hs9.2.2.2.2.2
          have h10d : s10.2.size ≤ s9.2.size + 1 := hs10.2.2.2.2.2
          have h11d : s11.2.size ≤ s10.2.size + 1 := hs11.2.2.2.2.2
          omega
        refine ⟨flags, s11.2, ?_⟩
        exact hpfx_ok flags s11.2 s11.1 hs11.1 hs11.2.1 hs11.2.2.1
          hs11.2.2.2.1 hs11.2.2.2.2.1 (hdir_lt11 s11.2.size hdsz_le11) hfit


/-! ## 2. `--base` Incremental `CompileOverlay` -/

/-- Incremental compile overlay: a base `Ixon.Env` extended by a delta `Ixon.Env`. -/
structure CompileOverlay where
  base : Ixon.Env
  delta : Ixon.Env

/-- Compatibility contract for merging `delta` onto `base`: every overlapping
key carries identical content, and `roleBinding` / `main` agree when both set. -/
structure WellFormedOverlay (ov : CompileOverlay) : Prop where
  consts_agree : ∀ a lc₁ lc₂,
    ov.base.consts.get? a = some lc₁ → ov.delta.consts.get? a = some lc₂ →
    lc₂.rawBytes = lc₁.rawBytes ∧ lc₂.get? = lc₁.get?
  blobs_agree : ∀ a b₁ b₂,
    ov.base.blobs.get? a = some b₁ → ov.delta.blobs.get? a = some b₂ → b₂ = b₁
  hints_agree : ∀ a h₁ h₂,
    ov.base.anonHints.get? a = some h₁ → ov.delta.anonHints.get? a = some h₂ → h₂ = h₁
  names_agree : ∀ a n₁ n₂,
    ov.base.names.get? a = some n₁ → ov.delta.names.get? a = some n₂ → n₂ = n₁
  named_agree : ∀ n d₁ d₂,
    ov.base.named.get? n = some d₁ → ov.delta.named.get? n = some d₂ → d₂.addr = d₁.addr
  comms_agree : ∀ a c₁ c₂,
    ov.base.comms.get? a = some c₁ → ov.delta.comms.get? a = some c₂ → c₂ = c₁
  main_agree : ∀ m₁ m₂, ov.base.main = some m₁ → ov.delta.main = some m₂ → m₂ = m₁
  roleBinding_agree : ∀ r₁ r₂,
    ov.base.roleBinding = some r₁ → ov.delta.roleBinding = some r₂ → r₂ = r₁

/-- Apply an incremental overlay `delta` onto `base`, inserting delta entries
over `base` and taking the union of `assumptions`. -/
def applyOverlay (base delta : Ixon.Env) : Ixon.Env :=
  { consts := delta.consts.fold (init := base.consts) fun m a lc => m.insert a lc
    blobs := delta.blobs.fold (init := base.blobs) fun m a b => m.insert a b
    anonHints := delta.anonHints.fold (init := base.anonHints) fun m a h => m.insert a h
    names := delta.names.fold (init := base.names) fun m a n => m.insert a n
    named := delta.named.fold (init := base.named) fun m n d => m.insert n d
    addrToName := delta.addrToName.fold (init := base.addrToName) fun m a n => m.insert a n
    comms := delta.comms.fold (init := base.comms) fun m a c => m.insert a c
    main := delta.main <|> base.main
    assumptions := delta.assumptions.fold (init := base.assumptions) fun s a => s.insert a
    roleBinding := delta.roleBinding <|> base.roleBinding }

private local instance : EquivBEq Ix.Name where
  rfl := Address.beq_iff_eq.mpr rfl
  symm h := Address.beq_iff_eq.mpr (Address.beq_iff_eq.mp h).symm
  trans h₁ h₂ := Address.beq_iff_eq.mpr ((Address.beq_iff_eq.mp h₁).trans (Address.beq_iff_eq.mp h₂))

private local instance : LawfulHashable Ix.Name where
  hash_eq a b h := by
    show hash a.getHash = hash b.getHash
    rw [Address.beq_iff_eq.mp h]

private theorem hashMap_fold_insert_getElem? {κ ν : Type} [BEq κ] [Hashable κ]
    [EquivBEq κ] [LawfulHashable κ]
    (m₁ : Std.HashMap κ ν) (xs : List (κ × ν)) (k : κ) :
    (xs.foldl (fun m (p : κ × ν) => m.insert p.1 p.2) m₁)[k]? =
      match (xs.reverse.find? fun p => p.1 == k) with
      | some p => some p.2
      | none => m₁[k]? := by
  induction xs generalizing m₁ with
  | nil => simp
  | cons p xs ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, List.find?_append]
    cases hf : xs.reverse.find? fun q => q.1 == k with
    | some q => simp
    | none =>
      simp only [List.find?_cons]
      rw [Std.HashMap.getElem?_insert]
      cases hpk : p.1 == k <;> simp

private theorem hashMap_union_get?_right {κ ν : Type} [BEq κ] [Hashable κ]
    [EquivBEq κ] [LawfulHashable κ]
    (m₁ m₂ : Std.HashMap κ ν) (k : κ) (v : ν) (h : m₂.get? k = some v) :
    (m₂.fold (init := m₁) fun m a b => m.insert a b).get? k = some v := by
  rw [Std.HashMap.fold_eq_foldl_toList, Std.HashMap.get?_eq_getElem?,
    hashMap_fold_insert_getElem?]
  rw [Std.HashMap.get?_eq_getElem?] at h
  cases hf : m₂.toList.reverse.find? (fun p => p.1 == k) with
  | some p =>
    have hmem := List.mem_reverse.mp (List.mem_of_find?_eq_some hf)
    have hbeq : (p.1 == k) = true := List.find?_some (p := fun p : κ × ν => p.1 == k) hf
    have hget := (Std.HashMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some.mp hmem).2
    rw [Std.HashMap.getElem?_congr hbeq] at hget
    rw [hget] at h
    exact h
  | none =>
    obtain ⟨k', hk', hmem⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp h
    have hfn := List.find?_eq_none.mp hf (k', v) (List.mem_reverse.mpr hmem)
    exact absurd (BEq.symm hk') hfn

private theorem hashMap_union_get?_left {κ ν : Type} [BEq κ] [Hashable κ]
    [EquivBEq κ] [LawfulHashable κ]
    (m₁ m₂ : Std.HashMap κ ν) (k : κ) (v : ν)
    (h : m₁.get? k = some v) (hnone : m₂.get? k = none) :
    (m₂.fold (init := m₁) fun m a b => m.insert a b).get? k = some v := by
  rw [Std.HashMap.fold_eq_foldl_toList, Std.HashMap.get?_eq_getElem?,
    hashMap_fold_insert_getElem?]
  cases hf : m₂.toList.reverse.find? (fun p => p.1 == k) with
  | some p =>
    have hmem := List.mem_reverse.mp (List.mem_of_find?_eq_some hf)
    have hbeq : (p.1 == k) = true := List.find?_some (p := fun p : κ × ν => p.1 == k) hf
    have hget := (Std.HashMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some.mp hmem).2
    rw [Std.HashMap.getElem?_congr hbeq, ← Std.HashMap.get?_eq_getElem?, hnone] at hget
    cases hget
  | none =>
    rwa [← Std.HashMap.get?_eq_getElem?]

/-- **`compileOverlay_eq`**: applying a `WellFormedOverlay` produces the exact
union of `base` and `delta` — every constant (address, `rawBytes`, decoded
`get?`), blob, reducibility hint, name, named entry, comm, `main`, and
`roleBinding` from both `base` and `delta` is preserved, and the merged result
matches reversing the merge order on every lookup. -/
theorem compileOverlay_eq (ov : CompileOverlay) (hwf : WellFormedOverlay ov) :
    let merged := applyOverlay ov.base ov.delta
    (∀ a lc, ov.base.consts.get? a = some lc →
      ∃ lc', merged.consts.get? a = some lc' ∧ lc'.rawBytes = lc.rawBytes ∧ lc'.get? = lc.get?) ∧
    (∀ a lc, ov.delta.consts.get? a = some lc → merged.consts.get? a = some lc) ∧
    (∀ a b, ov.base.blobs.get? a = some b → merged.blobs.get? a = some b) ∧
    (∀ a b, ov.delta.blobs.get? a = some b → merged.blobs.get? a = some b) ∧
    (∀ a h, ov.base.anonHints.get? a = some h → merged.anonHints.get? a = some h) ∧
    (∀ a h, ov.delta.anonHints.get? a = some h → merged.anonHints.get? a = some h) ∧
    (∀ a n, ov.base.names.get? a = some n → merged.names.get? a = some n) ∧
    (∀ a n, ov.delta.names.get? a = some n → merged.names.get? a = some n) ∧
    (∀ n d, ov.base.named.get? n = some d →
      ∃ d', merged.named.get? n = some d' ∧ d'.addr = d.addr) ∧
    (∀ n d, ov.delta.named.get? n = some d → merged.named.get? n = some d) ∧
    (∀ a c, ov.base.comms.get? a = some c → merged.comms.get? a = some c) ∧
    (∀ a c, ov.delta.comms.get? a = some c → merged.comms.get? a = some c) ∧
    (∀ m, ov.base.main = some m → merged.main = some m) ∧
    (∀ m, ov.delta.main = some m → merged.main = some m) ∧
    (∀ r, ov.base.roleBinding = some r → merged.roleBinding = some r) ∧
    (∀ r, ov.delta.roleBinding = some r → merged.roleBinding = some r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a lc h
    cases hd : ov.delta.consts.get? a with
    | none => exact ⟨lc, hashMap_union_get?_left _ _ _ _ h hd, rfl, rfl⟩
    | some lc₂ =>
      exact ⟨lc₂, hashMap_union_get?_right _ _ _ _ hd, hwf.consts_agree a lc lc₂ h hd⟩
  · intro a lc h; exact hashMap_union_get?_right _ _ _ _ h
  · intro a b h
    cases hd : ov.delta.blobs.get? a with
    | none => exact hashMap_union_get?_left _ _ _ _ h hd
    | some b₂ => rw [← hwf.blobs_agree a b b₂ h hd]; exact hashMap_union_get?_right _ _ _ _ hd
  · intro a b h; exact hashMap_union_get?_right _ _ _ _ h
  · intro a h1 h
    cases hd : ov.delta.anonHints.get? a with
    | none => exact hashMap_union_get?_left _ _ _ _ h hd
    | some h2 => rw [← hwf.hints_agree a h1 h2 h hd]; exact hashMap_union_get?_right _ _ _ _ hd
  · intro a h1 h; exact hashMap_union_get?_right _ _ _ _ h
  · intro a n h
    cases hd : ov.delta.names.get? a with
    | none => exact hashMap_union_get?_left _ _ _ _ h hd
    | some n2 => rw [← hwf.names_agree a n n2 h hd]; exact hashMap_union_get?_right _ _ _ _ hd
  · intro a n h; exact hashMap_union_get?_right _ _ _ _ h
  · intro n d h
    cases hd : ov.delta.named.get? n with
    | none => exact ⟨d, hashMap_union_get?_left _ _ _ _ h hd, rfl⟩
    | some d2 => exact ⟨d2, hashMap_union_get?_right _ _ _ _ hd, hwf.named_agree n d d2 h hd⟩
  · intro n d h; exact hashMap_union_get?_right _ _ _ _ h
  · intro a c h
    cases hd : ov.delta.comms.get? a with
    | none => exact hashMap_union_get?_left _ _ _ _ h hd
    | some c2 => rw [← hwf.comms_agree a c c2 h hd]; exact hashMap_union_get?_right _ _ _ _ hd
  · intro a c h; exact hashMap_union_get?_right _ _ _ _ h
  · intro m hm
    dsimp only [applyOverlay]
    cases hd : ov.delta.main with
    | none => simpa using hm
    | some m2 => rw [← hwf.main_agree m m2 hm hd]; simp
  · intro m hm; dsimp only [applyOverlay]; simp [hm]
  · intro r hr
    dsimp only [applyOverlay]
    cases hd : ov.delta.roleBinding with
    | none => simpa using hr
    | some r2 => rw [← hwf.roleBinding_agree r r2 hr hd]; simp
  · intro r hr; dsimp only [applyOverlay]; simp [hr]

/-! ## 3. Online 18/21 `checkReportOnline_sound` Bridge -/

/-- The 18 online checks of `Ix.Cert.checkReport` (every check except the 3
cross-block recursor/family seal checks: `unownedRecursor`,
`strayFamilyMember`, `recursorShapeError`). -/
def checkReportOnline (env : Ix.Environment) (cenv : Ix.CompileM.CompileEnv)
    (out : Ixon.Env × Ix.Cert.Failures) : Except String Unit :=
  match Ix.Cert.uncovered env out.1 out.2, Ix.Cert.unauthentic out.1 with
  | [], [] =>
    match Ix.Cert.referenceCycle out.1,
          Ix.Cert.nameHashCollision env out.1,
          Ix.Cert.mutsMismatch out.1,
          Ix.Cert.resolutionMismatch cenv.nameToAddr out.1,
          Ix.Cert.unresolvedPublished env cenv.nameToAddr out.1,
          Ix.Cert.misnamedInput env,
          Ix.Cert.strayConstructor env,
          Ix.Cert.projectionCollision out.1,
          Ix.Cert.unreadablePublished env out.1,
          Ix.Cert.blobRecordCollision out.1,
          Ix.Cert.roleRecordKind out.1,
          Ix.Cert.literalRoleUnnamed env out.1,
          Ix.Cert.unstoredFamilyName env,
          Ix.Cert.misplacedConstructor env,
          Ix.Cert.strayLevelParams env,
          Ix.Cert.unhintedDefinition env out.1 with
    | none, none, none, none, none, none, none, none,
      none, none, none, none, none, none, none, none => .ok ()
    | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      .error "checkReportOnline: one of the 18 online checks failed"
  | _, _ => .error "checkReportOnline: coverage or authenticity check failed"

/-- The 3 cross-block recursor/family seal checks of `Ix.Cert.checkReport`
(run once all mutual blocks are sealed). -/
def checkReportSeal (env : Ix.Environment) (out : Ixon.Env × Ix.Cert.Failures)
    (blocks : Ix.CondensedBlocks) : Except String Unit :=
  match Ix.Cert.unownedRecursor env out.1,
        Ix.Cert.strayFamilyMember env blocks,
        Ix.Cert.recursorShapeError env out.1 with
  | none, none, none => .ok ()
  | _, _, _ => .error "checkReportSeal: one of the 3 global recursor/family checks failed"

/-- **`checkReportOnline_sound`**: passing the 18 online checks and the 3
cross-block seal checks implies exact acceptance of the full 21-check
`Ix.Cert.checkReport`. -/
theorem checkReportOnline_sound (env : Ix.Environment) (cenv : Ix.CompileM.CompileEnv)
    (out : Ixon.Env × Ix.Cert.Failures) (blocks : Ix.CondensedBlocks)
    (h18 : checkReportOnline env cenv out = .ok ())
    (h3 : checkReportSeal env out blocks = .ok ()) :
    Ix.Cert.checkReport env cenv out blocks = .ok () := by
  unfold checkReportOnline at h18
  unfold checkReportSeal at h3
  split at h18
  · rename_i hunc huna
    split at h18
    · rename_i hcyc hnhc hmut hres hunr hmis hstr hprj hured hblob hrole hlit hunst hmisp hlp hunh
      split at h3
      · rename_i huow hsfm hrec
        unfold Ix.Cert.checkReport
        simp [hunc, huna, hcyc, hnhc, hmut, hres, hunr, hmis, hstr, hprj, hured,
          hblob, huow, hrole, hlit, hunst, hmisp, hlp, hsfm, hrec, hunh]
      · cases h3
    · cases h18
  · cases h18

/-- Exact biconditional between `(checkReportOnline ∧ checkReportSeal)` and
`Ix.Cert.checkReport`. -/
theorem checkReportOnline_iff (env : Ix.Environment) (cenv : Ix.CompileM.CompileEnv)
    (out : Ixon.Env × Ix.Cert.Failures) (blocks : Ix.CondensedBlocks) :
    (checkReportOnline env cenv out = .ok () ∧ checkReportSeal env out blocks = .ok ()) ↔
      Ix.Cert.checkReport env cenv out blocks = .ok () := by
  refine ⟨fun ⟨h18, h3⟩ => checkReportOnline_sound env cenv out blocks h18 h3, fun h => ?_⟩
  unfold Ix.Cert.checkReport at h
  unfold checkReportOnline checkReportSeal
  cases hunc : Ix.Cert.uncovered env out.1 out.2 with
  | cons _ _ => simp [hunc] at h
  | nil =>
    cases huna : Ix.Cert.unauthentic out.1 with
    | cons _ _ => simp [hunc, huna] at h
    | nil =>
      simp only [hunc, huna] at h ⊢
      cases h1 : Ix.Cert.referenceCycle out.1 <;> simp only [h1] at h ⊢
      · cases h2 : Ix.Cert.nameHashCollision env out.1 <;> simp only [h2] at h ⊢
        · cases h3 : Ix.Cert.mutsMismatch out.1 <;> simp only [h3] at h ⊢
          · cases h4 : Ix.Cert.resolutionMismatch cenv.nameToAddr out.1 <;> simp only [h4] at h ⊢
            · cases h5 : Ix.Cert.unresolvedPublished env cenv.nameToAddr out.1 <;> simp only [h5] at h ⊢
              · cases h6 : Ix.Cert.misnamedInput env <;> simp only [h6] at h ⊢
                · cases h7 : Ix.Cert.strayConstructor env <;> simp only [h7] at h ⊢
                  · cases h8 : Ix.Cert.projectionCollision out.1 <;> simp only [h8] at h ⊢
                    · cases h9 : Ix.Cert.unreadablePublished env out.1 <;> simp only [h9] at h ⊢
                      · cases h10 : Ix.Cert.blobRecordCollision out.1 <;> simp only [h10] at h ⊢
                        · cases h11 : Ix.Cert.unownedRecursor env out.1 with
                          | some p =>
                            rcases p with ⟨b, x, _ | r⟩ <;> simp [h11] at h
                          | none =>
                            cases h12 : Ix.Cert.roleRecordKind out.1 with
                            | some p =>
                              rcases p with ⟨r, q⟩; simp [h11, h12] at h
                            | none =>
                              cases h13 : Ix.Cert.literalRoleUnnamed env out.1 with
                              | some p =>
                                rcases p with ⟨s, b⟩; simp [h11, h12, h13] at h
                              | none =>
                                simp only [h11, h12, h13] at h ⊢
                                cases h14 : Ix.Cert.unstoredFamilyName env with
                                | some p =>
                                  rcases p with ⟨n, a⟩; simp [h14] at h
                                | none =>
                                  cases h15 : Ix.Cert.misplacedConstructor env with
                                  | some _ => simp [h14, h15] at h
                                  | none =>
                                    cases h16 : Ix.Cert.strayLevelParams env with
                                    | some _ => simp [h14, h15, h16] at h
                                    | none =>
                                      cases h17 : Ix.Cert.strayFamilyMember env blocks with
                                      | some p =>
                                        rcases p with ⟨u, y⟩; simp [h14, h15, h16, h17] at h
                                      | none =>
                                        cases h18 : Ix.Cert.recursorShapeError env out.1 with
                                        | some _ => simp [h14, h15, h16, h17, h18] at h
                                        | none =>
                                          simp only [h14, h15, h16, h17, h18] at h ⊢
                                          cases h19 : Ix.Cert.unhintedDefinition env out.1 with
                                          | some _ => simp [h19] at h
                                          | none => simp only [h19] at h ⊢; exact ⟨by simp, by simp⟩
                        · cases h
                      · cases h
                    · cases h
                  · cases h
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h

end Ix.IxonV6.CompileOverlay
