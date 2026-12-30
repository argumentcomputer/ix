import IxVM_A.Obs.RBTreeMap
import IxVM_A_Refinement.Lib.Bytes64
import IxVM_A_Refinement.Lib.Words
import IxVM_A_Refinement.Core.Ctx

/-! # Red-black address maps (`RBTreeMap`), over observed derivations

`RBTreeMap::RBTreeMap<V>` is a search tree keyed by 32-byte `Bytes::AddressRef` pointers and
ordered lexicographically across all eight big-endian 32-bit chunks (`canon_addr_cmp`).

We map each 32-byte `Address64` injectively to its 256-bit big-endian natural rank
`addrRank : Address64 → Nat`, so strict key comparison reduces to `Nat` `<`. Separating the
structural in-order entry list (`RBTreeEntries`) from pairwise key sorting (`RBTreeBST`) makes
all four rotation arms of `rbtree_map_balance_fix` preserve the entry list up to `List.append_assoc`
with zero ordering casework. -/

namespace IxVM.Refinement.Claim

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxVM.Refinement.Core (addrTy addrMapEnum AddrMapAll ixAddr)
open IxVM.Refinement.Obs (W)
open IxVM_A (F)

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! ## Address injectivity and field-cast helpers -/

theorem ixAddr_injective : Function.Injective ixAddr := by
  intro a b h
  cases a with | mk arrA szA =>
  cases b with | mk arrB szB =>
  unfold ixAddr at h
  injection h with h1
  injection h1 with h2
  subst h2
  rfl

theorem val_of_lt_u32 {n : Nat} (hn : n < 4294967296) : ZMod.val (n : F) = n :=
  ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)

theorem natCast_inj_of_lt_u32 {m n : Nat} (hm : m < 4294967296) (hn : n < 4294967296)
    (h : (m : F) = (n : F)) : m = n := by
  have hv := congrArg ZMod.val h
  rwa [val_of_lt_u32 hm, val_of_lt_u32 hn] at hv

theorem loadValue_snoc_self (h : Heap F) (v : SourceValue F) :
    loadValue (h ++ [v]) (.ptr v.type h.length) = .ok v := by
  have cell : (h ++ [v])[h.length]? = some v := by simp
  simp [loadValue, cell, bind, Except.bind, pure, Except.pure]

theorem loadValue_snoc_construct (h : Heap F) (en ctor : String) (args : List (SourceValue F)) :
    loadValue (h ++ [.construct en ctor args]) (.ptr (.enum en) h.length) =
      .ok (.construct en ctor args) := by
  have h1 := loadValue_snoc_self h (.construct en ctor args)
  rwa [Value.type] at h1

theorem loadValue_eq_inj {h : Heap F} {p v₁ v₂ : SourceValue F}
    (h1 : loadValue h p = .ok v₁) (h2 : loadValue h p = .ok v₂) : v₁ = v₂ :=
  Except.ok.inj (h1.symm.trans h2)

/-! ## Three-way natural comparison and 256-bit address rank -/

/-- Three-way comparison code matching `canon_ord_cmp_g`: `0` (`<`), `1` (`=`), `2` (`>`). -/
def cmpNat (x y : Nat) : Nat :=
  if x < y then 0 else if x = y then 1 else 2

/-- Lexicographic combination matching `canon_ord_then`. -/
def thenCmp (c1 c2 : Nat) : Nat :=
  if c1 = 1 then c2 else c1

theorem cmpNat_values (x y : Nat) : cmpNat x y = 0 ∨ cmpNat x y = 1 ∨ cmpNat x y = 2 := by
  unfold cmpNat
  by_cases h1 : x < y
  · rw [ite_eq_left h1]; exact .inl rfl
  · rw [ite_eq_right h1]
    by_cases h2 : x = y
    · rw [ite_eq_left h2]; exact .inr (.inl rfl)
    · rw [ite_eq_right h2]; exact .inr (.inr rfl)

theorem cmpNat_lt_u32 (x y : Nat) : cmpNat x y < 4294967296 := by
  rcases cmpNat_values x y with h | h | h <;> omega

@[simp] theorem cmpNat_eq_zero_iff {x y : Nat} : cmpNat x y = 0 ↔ x < y := by
  unfold cmpNat
  by_cases h1 : x < y
  · rw [ite_eq_left h1]; omega
  · rw [ite_eq_right h1]
    by_cases h2 : x = y
    · rw [ite_eq_left h2]; omega
    · rw [ite_eq_right h2]; omega

@[simp] theorem cmpNat_eq_one_iff {x y : Nat} : cmpNat x y = 1 ↔ x = y := by
  unfold cmpNat
  by_cases h1 : x < y
  · rw [ite_eq_left h1]; omega
  · rw [ite_eq_right h1]
    by_cases h2 : x = y
    · rw [ite_eq_left h2]; omega
    · rw [ite_eq_right h2]; omega

@[simp] theorem cmpNat_eq_two_iff {x y : Nat} : cmpNat x y = 2 ↔ y < x := by
  unfold cmpNat
  by_cases h1 : x < y
  · rw [ite_eq_left h1]; omega
  · rw [ite_eq_right h1]
    by_cases h2 : x = y
    · rw [ite_eq_left h2]; omega
    · rw [ite_eq_right h2]; omega

theorem thenCmp_cmpNat {x y rx ry B : Nat} (hrx : rx < B) (hry : ry < B) :
    thenCmp (cmpNat x y) (cmpNat rx ry) = cmpNat (x * B + rx) (y * B + ry) := by
  unfold thenCmp cmpNat
  by_cases hxy : x < y
  · have hlt : x * B + rx < y * B + ry := by
      have hle : (x + 1) * B ≤ y * B := Nat.mul_le_mul_right B hxy
      have hexp : (x + 1) * B = x * B + B := (Nat.add_mul x 1 B).trans (by simp)
      omega
    rw [ite_eq_left hxy, ite_eq_left hlt]
    simp
  · rw [ite_eq_right hxy]
    by_cases heq : x = y
    · subst heq
      have hlt_iff : (x * B + rx < x * B + ry) ↔ (rx < ry) := by omega
      have heq_iff : (x * B + rx = x * B + ry) ↔ (rx = ry) := by omega
      simp [hlt_iff, heq_iff]
    · have hyx : y < x := by omega
      have hgt : y * B + ry < x * B + rx := by
        have hle : (y + 1) * B ≤ x * B := Nat.mul_le_mul_right B hyx
        have hexp : (y + 1) * B = y * B + B := (Nat.add_mul y 1 B).trans (by simp)
        omega
      have nlt : ¬ (x * B + rx < y * B + ry) := by omega
      have neq : ¬ (x * B + rx = y * B + ry) := by omega
      rw [ite_eq_right heq, ite_eq_right nlt, ite_eq_right neq]
      simp

/-- Big-endian 32-bit word from four bytes (`canon_addr_chunk`). -/
def packChunk (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat

theorem packChunk_lt (b0 b1 b2 b3 : UInt8) : packChunk b0 b1 b2 b3 < 4294967296 := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  unfold packChunk
  omega

theorem packChunk_inj {a0 a1 a2 a3 b0 b1 b2 b3 : UInt8}
    (h : packChunk a0 a1 a2 a3 = packChunk b0 b1 b2 b3) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have ha0 := a0.toNat_lt; have ha1 := a1.toNat_lt
  have ha2 := a2.toNat_lt; have ha3 := a3.toNat_lt
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
  have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  unfold packChunk at h
  have e0 : a0.toNat = b0.toNat := by omega
  have e1 : a1.toNat = b1.toNat := by omega
  have e2 : a2.toNat = b2.toNat := by omega
  have e3 : a3.toNat = b3.toNat := by omega
  exact ⟨UInt8.toNat_inj.mp e0, UInt8.toNat_inj.mp e1,
    UInt8.toNat_inj.mp e2, UInt8.toNat_inj.mp e3⟩

/-- Big-endian value of a non-empty list of 32-bit chunks. -/
def packChunks : List Nat → Nat
  | [] => 0
  | [c] => c
  | c :: cs => c * (4294967296 ^ cs.length) + packChunks cs

theorem packChunks_lt : ∀ {cs : List Nat}, cs ≠ [] → (∀ c ∈ cs, c < 4294967296) →
    packChunks cs < 4294967296 ^ cs.length
  | [], hne, _ => absurd rfl hne
  | [c], _, hbd => by
    simp only [packChunks, List.length_singleton, Nat.pow_one]
    exact hbd c (by simp)
  | c :: d :: cs, _, hbd => by
    simp only [packChunks, List.length_cons]
    have hc : c + 1 ≤ 4294967296 := hbd c (by simp)
    have hrest : packChunks (d :: cs) < 4294967296 ^ (cs.length + 1) :=
      packChunks_lt (by simp) (fun x hx => hbd x (by simp [hx]))
    set B := 4294967296 ^ (cs.length + 1)
    calc c * B + packChunks (d :: cs)
        < c * B + B := Nat.add_lt_add_left hrest (c * B)
      _ = (c + 1) * B := by ring
      _ ≤ 4294967296 * B := Nat.mul_le_mul_right B hc
      _ = 4294967296 ^ (cs.length + 1 + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem mul_add_inj {x y rx ry B : Nat} (hrx : rx < B) (hry : ry < B)
    (heq : x * B + rx = y * B + ry) : x = y ∧ rx = ry := by
  by_cases hlt : x < y
  · have hle : (x + 1) * B ≤ y * B := Nat.mul_le_mul_right B hlt
    have hexp : (x + 1) * B = x * B + B := (Nat.add_mul x 1 B).trans (by simp)
    omega
  · by_cases hgt : y < x
    · have hle : (y + 1) * B ≤ x * B := Nat.mul_le_mul_right B hgt
      have hexp : (y + 1) * B = y * B + B := (Nat.add_mul y 1 B).trans (by simp)
      omega
    · have hxy : x = y := by omega
      subst hxy
      exact ⟨rfl, by omega⟩

theorem packChunks_inj : ∀ {xs ys : List Nat},
    xs.length = ys.length →
    (∀ x ∈ xs, x < 4294967296) → (∀ y ∈ ys, y < 4294967296) →
    packChunks xs = packChunks ys → xs = ys
  | [], [], _, _, _, _ => rfl
  | [x], [y], _, _, _, heq => by
    simp only [packChunks] at heq
    exact congrArg (· :: []) heq
  | x :: x2 :: xs, y :: y2 :: ys, hlen, hx, hy, heq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hlen' : (x2 :: xs).length = (y2 :: ys).length := by simp [hlen]
    simp only [packChunks] at heq
    rw [hlen'] at heq
    have hrx : packChunks (x2 :: xs) < 4294967296 ^ (y2 :: ys).length := by
      rw [← hlen']
      exact packChunks_lt (by simp) (fun z hz => hx z (by simp [hz]))
    have hry : packChunks (y2 :: ys) < 4294967296 ^ (y2 :: ys).length :=
      packChunks_lt (by simp) (fun z hz => hy z (by simp [hz]))
    obtain ⟨hxy, hrest⟩ := mul_add_inj hrx hry heq
    subst hxy
    rw [packChunks_inj hlen' (fun z hz => hx z (by simp [hz]))
      (fun z hz => hy z (by simp [hz])) hrest]

theorem thenCmp_packChunks {x y : Nat} {xs ys : List Nat}
    (hne : xs ≠ []) (hlen : xs.length = ys.length)
    (hx : ∀ z ∈ xs, z < 4294967296) (hy : ∀ z ∈ ys, z < 4294967296) :
    thenCmp (cmpNat x y) (cmpNat (packChunks xs) (packChunks ys)) =
      cmpNat (packChunks (x :: xs)) (packChunks (y :: ys)) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x2 xs' =>
    cases ys with
    | nil => simp at hlen
    | cons y2 ys' =>
      have hrx : packChunks (x2 :: xs') < 4294967296 ^ (x2 :: xs').length :=
        packChunks_lt (by simp) hx
      have hry : packChunks (y2 :: ys') < 4294967296 ^ (x2 :: xs').length := by
        rw [hlen]
        exact packChunks_lt (by simp) hy
      have key := thenCmp_cmpNat (x := x) (y := y) hrx hry
      simpa [packChunks, hlen] using key

/-- Cascaded chunk comparison matching `canon_addr_cmp`'s eight `canon_ord_then` steps. -/
def cmpChunks : List Nat → List Nat → Nat
  | [x], [y] => cmpNat x y
  | x :: x2 :: xs, y :: y2 :: ys => thenCmp (cmpNat x y) (cmpChunks (x2 :: xs) (y2 :: ys))
  | _, _ => 1

theorem cmpChunks_eq_packChunks : ∀ {xs ys : List Nat},
    xs ≠ [] → xs.length = ys.length →
    (∀ z ∈ xs, z < 4294967296) → (∀ z ∈ ys, z < 4294967296) →
    cmpChunks xs ys = cmpNat (packChunks xs) (packChunks ys)
  | [], _, hne, _, _, _ => absurd rfl hne
  | [_], [], _, hlen, _, _ => by simp at hlen
  | [x], [y], _, _, _, _ => rfl
  | _ :: _ :: _, [], _, hlen, _, _ => by simp at hlen
  | _ :: _ :: _, [_], _, hlen, _, _ => by simp at hlen
  | x :: x2 :: xs, y :: y2 :: ys, _, hlen, hx, hy => by
    have hlen' : (x2 :: xs).length = (y2 :: ys).length := Nat.succ.inj hlen
    simp only [cmpChunks]
    rw [cmpChunks_eq_packChunks (xs := x2 :: xs) (ys := y2 :: ys) (by simp) hlen'
      (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz]))]
    exact thenCmp_packChunks (by simp) hlen'
      (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz]))

/-- The sixteen 32-bit chunks of a 64-byte address. -/
def addrChunks (a : Address64) : List Nat :=
  [packChunk a[0] a[1] a[2] a[3],
   packChunk a[4] a[5] a[6] a[7],
   packChunk a[8] a[9] a[10] a[11],
   packChunk a[12] a[13] a[14] a[15],
   packChunk a[16] a[17] a[18] a[19],
   packChunk a[20] a[21] a[22] a[23],
   packChunk a[24] a[25] a[26] a[27],
   packChunk a[28] a[29] a[30] a[31],
   packChunk a[32] a[33] a[34] a[35],
   packChunk a[36] a[37] a[38] a[39],
   packChunk a[40] a[41] a[42] a[43],
   packChunk a[44] a[45] a[46] a[47],
   packChunk a[48] a[49] a[50] a[51],
   packChunk a[52] a[53] a[54] a[55],
   packChunk a[56] a[57] a[58] a[59],
   packChunk a[60] a[61] a[62] a[63]]

/-- The 512-bit big-endian rank of an address. -/
def addrRank (a : Address64) : Nat :=
  packChunks (addrChunks a)

theorem addrRank_injective : Function.Injective addrRank := by
  intro a b h
  unfold addrRank at h
  have ha : ∀ c ∈ addrChunks a, c < 4294967296 := by
    intro c hc
    simp only [addrChunks, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact packChunk_lt _ _ _ _
  have hb : ∀ c ∈ addrChunks b, c < 4294967296 := by
    intro c hc
    simp only [addrChunks, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact packChunk_lt _ _ _ _
  have hcs := packChunks_inj (by simp [addrChunks]) ha hb h
  simp only [addrChunks, List.cons.injEq, and_true] at hcs
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := hcs
  obtain ⟨e0, e1, e2, e3⟩ := packChunk_inj c0
  obtain ⟨e4, e5, e6, e7⟩ := packChunk_inj c1
  obtain ⟨e8, e9, e10, e11⟩ := packChunk_inj c2
  obtain ⟨e12, e13, e14, e15⟩ := packChunk_inj c3
  obtain ⟨e16, e17, e18, e19⟩ := packChunk_inj c4
  obtain ⟨e20, e21, e22, e23⟩ := packChunk_inj c5
  obtain ⟨e24, e25, e26, e27⟩ := packChunk_inj c6
  obtain ⟨e28, e29, e30, e31⟩ := packChunk_inj c7
  obtain ⟨e32, e33, e34, e35⟩ := packChunk_inj c8
  obtain ⟨e36, e37, e38, e39⟩ := packChunk_inj c9
  obtain ⟨e40, e41, e42, e43⟩ := packChunk_inj c10
  obtain ⟨e44, e45, e46, e47⟩ := packChunk_inj c11
  obtain ⟨e48, e49, e50, e51⟩ := packChunk_inj c12
  obtain ⟨e52, e53, e54, e55⟩ := packChunk_inj c13
  obtain ⟨e56, e57, e58, e59⟩ := packChunk_inj c14
  obtain ⟨e60, e61, e62, e63⟩ := packChunk_inj c15
  apply Vector.ext
  intro i hi
  interval_cases i <;> assumption

/-! ## Specifications of `canon_ord_cmp_g`, `canon_ord_then`, `canon_addr_chunk`, `canon_addr_cmp` -/

theorem canon_ord_cmp_g_spec {m n : Nat} (hm : m < 4294967296) (hn : n < 4294967296)
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "RBTreeMap::canon_ord_cmp_g" [.field (m : F), .field (n : F)] h r h' cs) :
    r = .field (cmpNat m n : F) ∧ h' = h := by
  rcases Obs.«RBTreeMap::canon_ord_cmp_g».obs ev with
    ⟨op17, rfl, rfl, -⟩ |
    ⟨v1, m32, cs43, op17, hne27, ev45, rfl, rfl, -⟩ |
    ⟨v1, m32, cs43, op17, hne27, ev45, rfl, rfl, -⟩
  · simp only [evalBinOp, Except.ok.injEq, Value.field.injEq] at op17
    have hmn : m = n := natCast_inj_of_lt_u32 hm hn (sub_eq_zero.mp op17)
    subst hmn
    have hc : cmpNat m m = 1 := cmpNat_eq_one_iff.mpr rfl
    exact ⟨by simp [hc], rfl⟩
  · obtain ⟨_, _, hlt, _, hh⟩ := Lib.less_than_fields_field ev45
    have hmn : m < n := by
      have hv := hlt.mp rfl
      rwa [val_of_lt_u32 hm, val_of_lt_u32 hn] at hv
    have hc : cmpNat m n = 0 := cmpNat_eq_zero_iff.mpr hmn
    exact ⟨by simp [hc], hh⟩
  · obtain ⟨_, _, hlt, _, hh⟩ := Lib.less_than_fields_field ev45
    have nlt : ¬ m < n := by
      intro hmn
      have hv : ZMod.val (m : F) < ZMod.val (n : F) := by
        rwa [val_of_lt_u32 hm, val_of_lt_u32 hn]
      have e := hlt.mpr hv
      exact zero_ne_one (Value.field.inj e)
    have hne : m ≠ n := by
      intro e
      subst e
      simp only [evalBinOp, sub_self, Except.ok.injEq] at op17
      exact hne27 op17.symm
    have hnm : n < m := by omega
    have hc : cmpNat m n = 2 := cmpNat_eq_two_iff.mpr hnm
    exact ⟨by simp [hc], hh⟩

theorem canon_ord_then_spec {c1 c2 : Nat} (hc1 : c1 = 0 ∨ c1 = 1 ∨ c1 = 2)
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "RBTreeMap::canon_ord_then" [.field (c1 : F), .field (c2 : F)] h r h' cs) :
    r = .field (thenCmp c1 c2 : F) ∧ h' = h := by
  rcases Obs.«RBTreeMap::canon_ord_then».obs ev with
    ⟨hv, rfl, rfl, -⟩ | ⟨hne, rfl, rfl, -⟩
  · have hc1_lt : c1 < 4294967296 := by omega
    have he1 : c1 = 1 := natCast_inj_of_lt_u32 hc1_lt (by decide) (Value.field.inj hv)
    subst he1
    exact ⟨by simp [thenCmp], rfl⟩
  · have ne1 : c1 ≠ 1 := by
      intro e
      subst e
      exact hne rfl
    exact ⟨by simp [thenCmp, ne1], rfl⟩

theorem canon_addr_chunk_spec {a0 a1 a2 a3 b0 b1 b2 b3 : UInt8}
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "RBTreeMap::canon_addr_chunk"
      [.field (a0.toNat : F), .field (a1.toNat : F), .field (a2.toNat : F), .field (a3.toNat : F),
       .field (b0.toNat : F), .field (b1.toNat : F), .field (b2.toNat : F), .field (b3.toNat : F)]
      h r h' cs) :
    r = .field (cmpNat (packChunk a0 a1 a2 a3) (packChunk b0 b1 b2 b3) : F) ∧ h' = h := by
  obtain ⟨v1, x9, x17, y18, x25, y26, v61, x69, x77, y78, x85, y86, cs124,
    op40, op49, op32, op58, op24, op16, op100, op109, op92, op118, op84, op76, ev126, -⟩ :=
    Obs.«RBTreeMap::canon_addr_chunk».obs ev
  simp only [evalBinOp, Except.ok.injEq] at op40 op49 op58 op100 op109 op118
  subst op40 op49 op58 op100 op109 op118
  simp only [evalBinOp, Except.ok.injEq] at op32 op92
  subst op32 op92
  simp only [evalBinOp, Except.ok.injEq] at op24 op84
  subst op24 op84
  simp only [evalBinOp, Except.ok.injEq] at op16 op76
  subst op16 op76
  have hx : ((a0.toNat : F) * 16777216 + (a1.toNat : F) * 65536 +
      (a2.toNat : F) * 256 + (a3.toNat : F)) = (packChunk a0 a1 a2 a3 : F) := by
    unfold packChunk; push_cast; ring
  have hy : ((b0.toNat : F) * 16777216 + (b1.toNat : F) * 65536 +
      (b2.toNat : F) * 256 + (b3.toNat : F)) = (packChunk b0 b1 b2 b3 : F) := by
    unfold packChunk; push_cast; ring
  rw [hx, hy] at ev126
  exact canon_ord_cmp_g_spec (packChunk_lt _ _ _ _) (packChunk_lt _ _ _ _) ev126

section CanonAddrCmp

private theorem computes_idx_byte {h : Heap F} {locals : List (String × SourceValue F)}
    {n : String} {a : Address64} {i : Nat} (hi : i < 64)
    (hn : locals.find? (·.1 == n) = some (n, .tuple (Lib.addrCell64 a))) :
    Lib.Computes64 h locals
      (.call "UInt8::to_field" (some []) [.index (.var n) i]) (a[i].toNat : F) :=
  Lib.c64_toField (Lib.c64_idx i hi hn)

private theorem computes_chunk {h : Heap F} {locals : List (String × SourceValue F)}
    {e0 e1 e2 e3 f0 f1 f2 f3 : Generic.Expr F}
    {a0 a1 a2 a3 b0 b1 b2 b3 : UInt8}
    (ha0 : Lib.Computes64 h locals e0 (a0.toNat : F))
    (ha1 : Lib.Computes64 h locals e1 (a1.toNat : F))
    (ha2 : Lib.Computes64 h locals e2 (a2.toNat : F))
    (ha3 : Lib.Computes64 h locals e3 (a3.toNat : F))
    (hb0 : Lib.Computes64 h locals f0 (b0.toNat : F))
    (hb1 : Lib.Computes64 h locals f1 (b1.toNat : F))
    (hb2 : Lib.Computes64 h locals f2 (b2.toNat : F))
    (hb3 : Lib.Computes64 h locals f3 (b3.toNat : F)) :
    Lib.Computes64 h locals
      (.call "RBTreeMap::canon_addr_chunk" (some []) [e0, e1, e2, e3, f0, f1, f2, f3])
      (cmpNat (packChunk a0 a1 a2 a3) (packChunk b0 b1 b2 b3) : F) := by
  intro r h' cs d
  obtain ⟨vs, m, c1, c2, a0_args, ev, -⟩ := d.call_inv
  rw [instanceName_plain_some] at ev
  obtain ⟨v0, vs1, m0, _, _, rfl, d0, a1_args, -⟩ := a0_args.cons_inv
  obtain ⟨rfl, rfl⟩ := ha0 _ _ _ d0
  obtain ⟨v1, vs2, m1, _, _, rfl, d1, a2_args, -⟩ := a1_args.cons_inv
  obtain ⟨rfl, rfl⟩ := ha1 _ _ _ d1
  obtain ⟨v2, vs3, m2, _, _, rfl, d2, a3_args, -⟩ := a2_args.cons_inv
  obtain ⟨rfl, rfl⟩ := ha2 _ _ _ d2
  obtain ⟨v3, vs4, m3, _, _, rfl, d3, a4_args, -⟩ := a3_args.cons_inv
  obtain ⟨rfl, rfl⟩ := ha3 _ _ _ d3
  obtain ⟨w0, vs5, n0, _, _, rfl, g0, a5_args, -⟩ := a4_args.cons_inv
  obtain ⟨rfl, rfl⟩ := hb0 _ _ _ g0
  obtain ⟨w1, vs6, n1, _, _, rfl, g1, a6_args, -⟩ := a5_args.cons_inv
  obtain ⟨rfl, rfl⟩ := hb1 _ _ _ g1
  obtain ⟨w2, vs7, n2, _, _, rfl, g2, a7_args, -⟩ := a6_args.cons_inv
  obtain ⟨rfl, rfl⟩ := hb2 _ _ _ g2
  obtain ⟨w3, vs8, n3, _, _, rfl, g3, a8_args, -⟩ := a7_args.cons_inv
  obtain ⟨rfl, rfl⟩ := hb3 _ _ _ g3
  obtain ⟨rfl, rfl, -⟩ := a8_args.nil_inv
  exact canon_addr_chunk_spec ev

private theorem computes_then {h : Heap F} {locals : List (String × SourceValue F)}
    {e1 e2 : Generic.Expr F} {c1 c2 : Nat}
    (hc1 : c1 = 0 ∨ c1 = 1 ∨ c1 = 2)
    (h1 : Lib.Computes64 h locals e1 (c1 : F))
    (h2 : Lib.Computes64 h locals e2 (c2 : F)) :
    Lib.Computes64 h locals
      (.call "RBTreeMap::canon_ord_then" (some []) [e1, e2])
      (thenCmp c1 c2 : F) := by
  intro r h' cs d
  obtain ⟨vs, m, ca, cb, a0_args, ev, -⟩ := d.call_inv
  rw [instanceName_plain_some] at ev
  obtain ⟨v1, vs1, m1, _, _, rfl, d1, a1_args, -⟩ := a0_args.cons_inv
  obtain ⟨rfl, rfl⟩ := h1 _ _ _ d1
  obtain ⟨v2, vs2, m2, _, _, rfl, d2, a2_args, -⟩ := a1_args.cons_inv
  obtain ⟨rfl, rfl⟩ := h2 _ _ _ d2
  obtain ⟨rfl, rfl, -⟩ := a2_args.nil_inv
  exact canon_ord_then_spec hc1 ev

local macro "rbtree_lookup" : tactic =>
  `(tactic| repeat (first | exact Lib.find_here64 | refine Lib.find_skip64 (by decide) ?_ _))

local macro "rbtree_chunk" : tactic =>
  `(tactic| refine computes_chunk
      (computes_idx_byte (by decide) (by rbtree_lookup))
      (computes_idx_byte (by decide) (by rbtree_lookup))
      (computes_idx_byte (by decide) (by rbtree_lookup))
      (computes_idx_byte (by decide) (by rbtree_lookup))
      (computes_idx_byte (by decide) (by rbtree_lookup))
      (computes_idx_byte (by decide) (by rbtree_lookup))
      (computes_idx_byte (by decide) (by rbtree_lookup))
      (computes_idx_byte (by decide) (by rbtree_lookup)))

private theorem computes_pack4 {h : Heap F} {locals : List (String × SourceValue F)}
    {n : String} {a : Address64}
    (hn : locals.find? (·.1 == n) = some (n, .tuple (Lib.addrCell64 a))) :
    Lib.Computes64 h locals
      (.binary .add
        (.binary .add
          (.binary .add
            (.binary .mul (.call "UInt8::to_field" (some []) [.index (.var n) 0]) (.literal 16777216))
            (.binary .mul (.call "UInt8::to_field" (some []) [.index (.var n) 1]) (.literal 65536)))
          (.binary .mul (.call "UInt8::to_field" (some []) [.index (.var n) 2]) (.literal 256)))
        (.call "UInt8::to_field" (some []) [.index (.var n) 3]))
      (packChunk a[0] a[1] a[2] a[3] : F) := by
  have hcast :
      ((a[0].toNat : F) * (16777216 : F) + (a[1].toNat : F) * (65536 : F) +
        (a[2].toNat : F) * (256 : F) + (a[3].toNat : F)) =
      (packChunk a[0] a[1] a[2] a[3] : F) := by
    unfold packChunk; push_cast; ring
  rw [← hcast]
  exact Lib.c64_add
    (Lib.c64_add
      (Lib.c64_add
        (Lib.c64_mul (computes_idx_byte (by decide) hn) (Lib.c64_lit _))
        (Lib.c64_mul (computes_idx_byte (by decide) hn) (Lib.c64_lit _)))
      (Lib.c64_mul (computes_idx_byte (by decide) hn) (Lib.c64_lit _)))
    (computes_idx_byte (by decide) hn)

private theorem cmpChunks_addrChunks (a b : Address64) :
    thenCmp (cmpNat (packChunk a[0] a[1] a[2] a[3]) (packChunk b[0] b[1] b[2] b[3]))
      (cmpChunks (addrChunks a).tail (addrChunks b).tail) =
    cmpNat (addrRank a) (addrRank b) := by
  have ha : ∀ z ∈ addrChunks a, z < 4294967296 := by
    intro z hz
    simp only [addrChunks, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact packChunk_lt _ _ _ _
  have hb : ∀ z ∈ addrChunks b, z < 4294967296 := by
    intro z hz
    simp only [addrChunks, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact packChunk_lt _ _ _ _
  exact cmpChunks_eq_packChunks (xs := addrChunks a) (ys := addrChunks b)
    (by simp [addrChunks]) (by simp [addrChunks]) ha hb

set_option maxHeartbeats 2000000 in
/-- **`RBTreeMap::canon_addr_cmp_tail2`**: compares bytes 32..63 of two represented addresses as
`cmpChunks ((addrChunks a).drop 8) ((addrChunks b).drop 8)`, without allocating. -/
theorem canon_addr_cmp_tail2_spec {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {a b : Address64}
    (hx : RepAddress64Ref addrTy h a x) (hy : RepAddress64Ref addrTy h b y)
    (ev : ObsFn W "RBTreeMap::canon_addr_cmp_tail2" [x, y] h r h' cs) :
    r = .field (cmpChunks ((addrChunks a).drop 8) ((addrChunks b).drop 8) : F) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.RBTreeMap.canon_addr_cmp_tail2.lookup
    (by simp [IxVM_A.RBTreeMap.canon_addr_cmp_tail2, ControlLower.hasControl]) ev
  simp only [IxVM_A.RBTreeMap.canon_addr_cmp_tail2, List.map, List.zip, List.zipWith] at d0
  have comp : Lib.Computes64 h [("x", x), ("y", y)] IxVM_A.RBTreeMap.canon_addr_cmp_tail2.body
      (cmpChunks ((addrChunks a).drop 8) ((addrChunks b).drop 8) : F) := by
    simp only [IxVM_A.RBTreeMap.canon_addr_cmp_tail2, addrChunks, List.drop_succ_cons, List.drop_zero,
      cmpChunks]
    refine Lib.c64_let_load (by rbtree_lookup) (Lib.load_addr64 hx) ?_
    refine Lib.c64_let_load (by rbtree_lookup) (Lib.load_addr64 hy) ?_
    refine computes_then (cmpNat_values _ _) (by rbtree_chunk) ?_
    refine computes_then (cmpNat_values _ _) (by rbtree_chunk) ?_
    refine computes_then (cmpNat_values _ _) (by rbtree_chunk) ?_
    refine computes_then (cmpNat_values _ _) (by rbtree_chunk) ?_
    refine computes_then (cmpNat_values _ _) (by rbtree_chunk) ?_
    refine computes_then (cmpNat_values _ _) (by rbtree_chunk) ?_
    refine computes_then (cmpNat_values _ _) (by rbtree_chunk) ?_
    rbtree_chunk
  exact comp r h' cs d0

private theorem computes_call_tail2 {h : Heap F} {locals : List (String × SourceValue F)}
    {x y : SourceValue F} {a b : Address64}
    (hx : RepAddress64Ref addrTy h a x) (hy : RepAddress64Ref addrTy h b y)
    (lx : locals.find? (·.1 == "x") = some ("x", x))
    (ly : locals.find? (·.1 == "y") = some ("y", y)) :
    Lib.Computes64 h locals
      (.call "RBTreeMap::canon_addr_cmp_tail2" (some []) [.var "x", .var "y"])
      (cmpChunks ((addrChunks a).drop 8) ((addrChunks b).drop 8) : F) := by
  intro r h' cs d
  obtain ⟨vs, m, _, _, args0, ev, -⟩ := d.call_inv
  rw [instanceName_plain_some] at ev
  obtain ⟨vx, vs1, m1, _, _, rfl, dx, args1, -⟩ := args0.cons_inv
  obtain ⟨lx', rfl, -⟩ := dx.var_inv
  have hvx : vx = x := (Prod.mk.inj (Option.some.inj (lx'.symm.trans lx))).2
  subst hvx
  obtain ⟨vy, vs2, m2, _, _, rfl, dy, args2, -⟩ := args1.cons_inv
  obtain ⟨ly', rfl, -⟩ := dy.var_inv
  have hvy : vy = y := (Prod.mk.inj (Option.some.inj (ly'.symm.trans ly))).2
  subst hvy
  obtain ⟨rfl, rfl, -⟩ := args2.nil_inv
  exact canon_addr_cmp_tail2_spec hx hy ev

set_option maxHeartbeats 2000000 in
/-- **`RBTreeMap::canon_addr_cmp_tail`**: compares bytes 4..63 of two represented addresses as
`cmpChunks (addrChunks a).tail (addrChunks b).tail`, without allocating. -/
theorem canon_addr_cmp_tail_spec {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {a b : Address64}
    (hx : RepAddress64Ref addrTy h a x) (hy : RepAddress64Ref addrTy h b y)
    (ev : ObsFn W "RBTreeMap::canon_addr_cmp_tail" [x, y] h r h' cs) :
    r = .field (cmpChunks (addrChunks a).tail (addrChunks b).tail : F) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.RBTreeMap.canon_addr_cmp_tail.lookup
    (by simp [IxVM_A.RBTreeMap.canon_addr_cmp_tail, ControlLower.hasControl]) ev
  simp only [IxVM_A.RBTreeMap.canon_addr_cmp_tail, List.map, List.zip, List.zipWith] at d0
  have hsplit : cmpChunks (addrChunks a).tail (addrChunks b).tail =
      thenCmp (cmpNat (packChunk a[4] a[5] a[6] a[7]) (packChunk b[4] b[5] b[6] b[7]))
        (thenCmp (cmpNat (packChunk a[8] a[9] a[10] a[11]) (packChunk b[8] b[9] b[10] b[11]))
          (thenCmp (cmpNat (packChunk a[12] a[13] a[14] a[15]) (packChunk b[12] b[13] b[14] b[15]))
            (thenCmp (cmpNat (packChunk a[16] a[17] a[18] a[19]) (packChunk b[16] b[17] b[18] b[19]))
              (thenCmp (cmpNat (packChunk a[20] a[21] a[22] a[23]) (packChunk b[20] b[21] b[22] b[23]))
                (thenCmp (cmpNat (packChunk a[24] a[25] a[26] a[27]) (packChunk b[24] b[25] b[26] b[27]))
                  (thenCmp (cmpNat (packChunk a[28] a[29] a[30] a[31]) (packChunk b[28] b[29] b[30] b[31]))
                    (cmpChunks ((addrChunks a).drop 8) ((addrChunks b).drop 8)))))))) := rfl
  rw [hsplit]
  have comp : Lib.Computes64 h [("x", x), ("y", y)] IxVM_A.RBTreeMap.canon_addr_cmp_tail.body
      (thenCmp (cmpNat (packChunk a[4] a[5] a[6] a[7]) (packChunk b[4] b[5] b[6] b[7]))
        (thenCmp (cmpNat (packChunk a[8] a[9] a[10] a[11]) (packChunk b[8] b[9] b[10] b[11]))
          (thenCmp (cmpNat (packChunk a[12] a[13] a[14] a[15]) (packChunk b[12] b[13] b[14] b[15]))
            (thenCmp (cmpNat (packChunk a[16] a[17] a[18] a[19]) (packChunk b[16] b[17] b[18] b[19]))
              (thenCmp (cmpNat (packChunk a[20] a[21] a[22] a[23]) (packChunk b[20] b[21] b[22] b[23]))
                (thenCmp (cmpNat (packChunk a[24] a[25] a[26] a[27]) (packChunk b[24] b[25] b[26] b[27]))
                  (thenCmp (cmpNat (packChunk a[28] a[29] a[30] a[31]) (packChunk b[28] b[29] b[30] b[31]))
                    (cmpChunks ((addrChunks a).drop 8) ((addrChunks b).drop 8)))))))) : F) := by
    simp only [IxVM_A.RBTreeMap.canon_addr_cmp_tail]
    refine Lib.c64_let_load (by rbtree_lookup) (Lib.load_addr64 hx) ?_
    refine Lib.c64_let_load (by rbtree_lookup) (Lib.load_addr64 hy) ?_
    refine computes_then (cmpNat_values _ _) (by rbtree_chunk) ?_
    refine computes_then (cmpNat_values _ _) (by rbtree_chunk) ?_
    refine computes_then (cmpNat_values _ _) (by rbtree_chunk) ?_
    refine computes_then (cmpNat_values _ _) (by rbtree_chunk) ?_
    refine computes_then (cmpNat_values _ _) (by rbtree_chunk) ?_
    refine computes_then (cmpNat_values _ _) (by rbtree_chunk) ?_
    refine computes_then (cmpNat_values _ _) (by rbtree_chunk) ?_
    exact computes_call_tail2 hx hy (by rbtree_lookup) (by rbtree_lookup)
  exact comp r h' cs d0

private theorem computes_call_tail {h : Heap F} {locals : List (String × SourceValue F)}
    {x y : SourceValue F} {a b : Address64}
    (hx : RepAddress64Ref addrTy h a x) (hy : RepAddress64Ref addrTy h b y)
    (lx : locals.find? (·.1 == "x") = some ("x", x))
    (ly : locals.find? (·.1 == "y") = some ("y", y)) :
    Lib.Computes64 h locals
      (.call "RBTreeMap::canon_addr_cmp_tail" (some []) [.var "x", .var "y"])
      (cmpChunks (addrChunks a).tail (addrChunks b).tail : F) := by
  intro r h' cs d
  obtain ⟨vs, m, _, _, args0, ev, -⟩ := d.call_inv
  rw [instanceName_plain_some] at ev
  obtain ⟨vx, vs1, m1, _, _, rfl, dx, args1, -⟩ := args0.cons_inv
  obtain ⟨lx', rfl, -⟩ := dx.var_inv
  have hvx : vx = x := (Prod.mk.inj (Option.some.inj (lx'.symm.trans lx))).2
  subst hvx
  obtain ⟨vy, vs2, m2, _, _, rfl, dy, args2, -⟩ := args1.cons_inv
  obtain ⟨ly', rfl, -⟩ := dy.var_inv
  have hvy : vy = y := (Prod.mk.inj (Option.some.inj (ly'.symm.trans ly))).2
  subst hvy
  obtain ⟨rfl, rfl, -⟩ := args2.nil_inv
  exact canon_addr_cmp_tail_spec hx hy ev

private theorem computes_match_eq_tail {h : Heap F} {locals : List (String × SourceValue F)}
    {x y : SourceValue F} {a b : Address64}
    (hx : RepAddress64Ref addrTy h a x) (hy : RepAddress64Ref addrTy h b y)
    (hc0 : packChunk a[0] a[1] a[2] a[3] = packChunk b[0] b[1] b[2] b[3])
    (lx : locals.find? (·.1 == "x") = some ("x", x))
    (ly : locals.find? (·.1 == "y") = some ("y", y)) :
    Lib.Computes64 h locals
      (.matchValue (.call "Bytes::address_eq_tail" (some []) [.var "x", .var "y"])
        [(Generic.Pattern.literal 1, .literal 1),
         (Generic.Pattern.wildcard, .call "RBTreeMap::canon_addr_cmp_tail" (some []) [.var "x", .var "y"])])
      (cmpNat (addrRank a) (addrRank b) : F) := by
  intro r h' cs d
  obtain ⟨input, m, bs, body, _, _, ds, sel, db, -⟩ := d.matchValue_inv
  obtain ⟨vs, m0, _, _, args0, ev_eq, -⟩ := ds.call_inv
  rw [instanceName_plain_some] at ev_eq
  obtain ⟨vx, vs1, m1, _, _, rfl, dx, args1, -⟩ := args0.cons_inv
  obtain ⟨lx', rfl, -⟩ := dx.var_inv
  have hvx : vx = x := (Prod.mk.inj (Option.some.inj (lx'.symm.trans lx))).2
  subst hvx
  obtain ⟨vy, vs2, m2, _, _, rfl, dy, args2, -⟩ := args1.cons_inv
  obtain ⟨ly', rfl, -⟩ := dy.var_inv
  have hvy : vy = y := (Prod.mk.inj (Option.some.inj (ly'.symm.trans ly))).2
  subst hvy
  obtain ⟨rfl, rfl, -⟩ := args2.nil_inv
  obtain ⟨hin, hm⟩ := Lib.address_eq_tail64_spec (Lib.load_addr64 hx) (Lib.load_addr64 hy) ev_eq
  subst hm
  rw [hin] at sel
  rcases selectArm_cons_inv sel with ⟨mt, hbody⟩ | ⟨nm, sel2⟩
  · subst hbody
    obtain ⟨hv, hbs⟩ := MatchesConst.some_inv (MatchesConst.literal 1) mt
    subst hbs
    obtain ⟨hr, hh, -⟩ := db.literal_inv
    have hb0 : a[0] = b[0] := (packChunk_inj hc0).1
    have hab : a = b := Lib.eq_of_byte0_and_tail64 hb0 (Value.field.inj hv)
    have h1 : cmpNat (addrRank a) (addrRank b) = 1 :=
      cmpNat_eq_one_iff.mpr (congrArg addrRank hab)
    exact ⟨hr.trans (by rw [h1, Nat.cast_one]), hh⟩
  · rcases selectArm_cons_inv sel2 with ⟨mt2, hbody⟩ | ⟨nm2, _⟩
    · subst hbody
      have hbs := matchPattern_wildcard_inv mt2
      subst hbs
      simp only [List.nil_append] at db
      obtain ⟨hr, hh⟩ := computes_call_tail hx hy lx ly r h' _ db
      have hfold : cmpChunks (addrChunks a).tail (addrChunks b).tail =
          cmpNat (addrRank a) (addrRank b) := by
        rw [← cmpChunks_addrChunks a b, cmpNat_eq_one_iff.mpr hc0]
        simp only [thenCmp, ↓reduceIte]
      exact ⟨hr.trans (congrArg Value.field (congrArg Nat.cast hfold)), hh⟩
    · exact (matchPattern_wildcard_none nm2).elim

private theorem computes_match_lt0 {h : Heap F} {locals : List (String × SourceValue F)}
    {a b : Address64}
    (hne : packChunk a[0] a[1] a[2] a[3] ≠ packChunk b[0] b[1] b[2] b[3])
    (lxv : locals.find? (·.1 == "xv") = some ("xv", .field (packChunk a[0] a[1] a[2] a[3] : F)))
    (lyv : locals.find? (·.1 == "yv") = some ("yv", .field (packChunk b[0] b[1] b[2] b[3] : F))) :
    Lib.Computes64 h locals
      (.matchValue (.call "UInt32::less_than_fields" (some []) [.var "xv", .var "yv"])
        [(Generic.Pattern.literal 1, .literal 0),
         (Generic.Pattern.literal 0, .literal 2)])
      (cmpNat (addrRank a) (addrRank b) : F) := by
  intro r h' cs d
  obtain ⟨input, m, bs, body, _, _, ds, sel, db, -⟩ := d.matchValue_inv
  obtain ⟨vs, m0, _, _, args0, ev_lt, -⟩ := ds.call_inv
  rw [instanceName_plain_some] at ev_lt
  obtain ⟨vx, vs1, m1, _, _, rfl, dx, args1, -⟩ := args0.cons_inv
  obtain ⟨lx', rfl, -⟩ := dx.var_inv
  have hvx : vx = .field (packChunk a[0] a[1] a[2] a[3] : F) :=
    (Prod.mk.inj (Option.some.inj (lx'.symm.trans lxv))).2
  subst hvx
  obtain ⟨vy, vs2, m2, _, _, rfl, dy, args2, -⟩ := args1.cons_inv
  obtain ⟨ly', rfl, -⟩ := dy.var_inv
  have hvy : vy = .field (packChunk b[0] b[1] b[2] b[3] : F) :=
    (Prod.mk.inj (Option.some.inj (ly'.symm.trans lyv))).2
  subst hvy
  obtain ⟨rfl, rfl, -⟩ := args2.nil_inv
  obtain ⟨_, _, hlt_iff, h01, hm⟩ := Lib.less_than_fields_field ev_lt
  subst hm
  set pa := packChunk a[0] a[1] a[2] a[3]
  set pb := packChunk b[0] b[1] b[2] b[3]
  have hpa : pa < 4294967296 := packChunk_lt _ _ _ _
  have hpb : pb < 4294967296 := packChunk_lt _ _ _ _
  rcases selectArm_cons_inv sel with ⟨mt, hbody⟩ | ⟨nm, sel2⟩
  · subst hbody
    obtain ⟨hv, hbs⟩ := MatchesConst.some_inv (MatchesConst.literal 1) mt
    subst hbs
    obtain ⟨hr, hh, -⟩ := db.literal_inv
    have hlt : pa < pb := by
      have hv' := hlt_iff.mp hv
      rwa [val_of_lt_u32 hpa, val_of_lt_u32 hpb] at hv'
    have hfold : cmpNat (addrRank a) (addrRank b) = 0 := by
      rw [← cmpChunks_addrChunks a b, cmpNat_eq_zero_iff.mpr hlt]
      exact ite_eq_right (by decide)
    exact ⟨hr.trans (by rw [hfold, Nat.cast_zero]), hh⟩
  · rcases selectArm_cons_inv sel2 with ⟨mt2, hbody⟩ | ⟨nm2, sel3⟩
    · subst hbody
      obtain ⟨hv, hbs⟩ := MatchesConst.some_inv (MatchesConst.literal 0) mt2
      subst hbs
      obtain ⟨hr, hh, -⟩ := db.literal_inv
      have nlt : ¬ pa < pb := by
        intro hlt
        have hv' : ZMod.val (pa : F) < ZMod.val (pb : F) := by
          rwa [val_of_lt_u32 hpa, val_of_lt_u32 hpb]
        exact zero_ne_one (Value.field.inj (hv.symm.trans (hlt_iff.mpr hv')))
      have hgt : pb < pa := Nat.lt_of_le_of_ne (Nat.le_of_not_lt nlt) hne.symm
      have hfold : cmpNat (addrRank a) (addrRank b) = 2 := by
        rw [← cmpChunks_addrChunks a b, cmpNat_eq_two_iff.mpr hgt]
        exact ite_eq_right (by decide)
      exact ⟨hr.trans (by rw [hfold, Nat.cast_ofNat]), hh⟩
    · rcases h01 with h0 | h1
      · exact (MatchesConst.none_inv (MatchesConst.literal 0) nm2 h0).elim
      · exact (MatchesConst.none_inv (MatchesConst.literal 1) nm h1).elim

set_option maxHeartbeats 2000000 in
/-- **`RBTreeMap::canon_addr_cmp_ne`**: compares all 64 bytes of two represented addresses as
`cmpNat (addrRank a) (addrRank b)` (`0` if `<`, `1` if `=`, `2` if `>`), without allocating. -/
theorem canon_addr_cmp_ne_spec {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {a b : Address64}
    (hx : RepAddress64Ref addrTy h a x) (hy : RepAddress64Ref addrTy h b y)
    (ev : ObsFn W "RBTreeMap::canon_addr_cmp_ne" [x, y] h r h' cs) :
    r = .field (cmpNat (addrRank a) (addrRank b) : F) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.RBTreeMap.canon_addr_cmp_ne.lookup
    (by simp [IxVM_A.RBTreeMap.canon_addr_cmp_ne, ControlLower.hasControl]) ev
  simp only [IxVM_A.RBTreeMap.canon_addr_cmp_ne, List.map, List.zip, List.zipWith] at d0
  have comp : Lib.Computes64 h [("x", x), ("y", y)] IxVM_A.RBTreeMap.canon_addr_cmp_ne.body
      (cmpNat (addrRank a) (addrRank b) : F) := by
    simp only [IxVM_A.RBTreeMap.canon_addr_cmp_ne]
    refine Lib.c64_let_load (by rbtree_lookup) (Lib.load_addr64 hx) ?_
    refine Lib.c64_let_load (by rbtree_lookup) (Lib.load_addr64 hy) ?_
    refine Lib.c64_let (computes_pack4 (by rbtree_lookup)) ?_
    refine Lib.c64_let (computes_pack4 (by rbtree_lookup)) ?_
    have hite :
        (if ((packChunk a[0] a[1] a[2] a[3] : F) - (packChunk b[0] b[1] b[2] b[3] : F)) = 0
         then (cmpNat (addrRank a) (addrRank b) : F)
         else (cmpNat (addrRank a) (addrRank b) : F)) =
        (cmpNat (addrRank a) (addrRank b) : F) := ite_self _
    rw [← hite]
    refine Lib.c64_match0
      (Lib.c64_sub (Lib.c64_var (by rbtree_lookup)) (Lib.c64_var (by rbtree_lookup)))
      (fun h0 => ?_) (fun hne => ?_)
    · have hc0 : packChunk a[0] a[1] a[2] a[3] = packChunk b[0] b[1] b[2] b[3] :=
        natCast_inj_of_lt_u32 (packChunk_lt _ _ _ _) (packChunk_lt _ _ _ _) (sub_eq_zero.mp h0)
      exact computes_match_eq_tail hx hy hc0 (by rbtree_lookup) (by rbtree_lookup)
    · have hcne : packChunk a[0] a[1] a[2] a[3] ≠ packChunk b[0] b[1] b[2] b[3] := by
        intro heq; rw [heq, sub_self] at hne; exact hne rfl
      exact computes_match_lt0 hcne (by rbtree_lookup) (by rbtree_lookup)
  exact comp r h' cs d0

/-- **`RBTreeMap::canon_addr_cmp`**: compares all 64 bytes of two represented addresses as
`cmpNat (addrRank a) (addrRank b)` (`0` if `<`, `1` if `=`, `2` if `>`), without allocating
(with `ptr_eq` fast path). -/
theorem canon_addr_cmp_spec {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {a b : Address64}
    (hx : RepAddress64Ref addrTy h a x) (hy : RepAddress64Ref addrTy h b y)
    (ev : ObsFn W "RBTreeMap::canon_addr_cmp" [x, y] h r h' cs) :
    r = .field (cmpNat (addrRank a) (addrRank b) : F) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.RBTreeMap.canon_addr_cmp.lookup
    (by simp [IxVM_A.RBTreeMap.canon_addr_cmp, ControlLower.hasControl]) ev
  simp only [IxVM_A.RBTreeMap.canon_addr_cmp, List.map, List.zip, List.zipWith] at d0
  rcases Lib.obs_ptrEq_wrapper_inv (by decide) d0 with ⟨heq, rfl, rfl, -⟩ | ⟨_, evne, -⟩
  · have hab : a = b := Lib.repAddress64Ref_eq_of_heapValueEq hx hy heq
    subst hab
    have h1 : cmpNat (addrRank a) (addrRank a) = 1 := cmpNat_eq_one_iff.mpr rfl
    exact ⟨by simp [h1], rfl⟩
  · exact canon_addr_cmp_ne_spec hx hy evne

end CanonAddrCmp

/-! ## Structural in-order entries and BST invariant for `RBTreeMap` -/

/-- Enum name for `RBTreeMap::RBTreeMap<t_V>`. -/
abbrev rbtreeEnum (t_V : Generic.Ty) : String :=
  (Instance.mk "RBTreeMap::RBTreeMap" [t_V]).symbol

@[simp] theorem rbtreeEnum_field : rbtreeEnum .field = addrMapEnum := by decide +kernel

/-- Structural relation pairing an `RBTreeMap<t_V>` value with its in-order list of
`(address, value)` entries. -/
inductive RBTreeEntries (t_V : Generic.Ty) (h : Heap F) :
    List (Address64 × SourceValue F) → SourceValue F → Prop where
  | nil : RBTreeEntries t_V h [] (.construct (rbtreeEnum t_V) "Nil" [])
  | node {c : F} {kp v lp rp lv rv : SourceValue F} {a : Address64}
      {ls rs : List (Address64 × SourceValue F)}
      (hk : RepAddress64Ref addrTy h a kp)
      (hl : loadValue h lp = .ok lv) (hr : loadValue h rp = .ok rv)
      (rl : RBTreeEntries t_V h ls lv) (rr : RBTreeEntries t_V h rs rv) :
      RBTreeEntries t_V h (ls ++ [(a, v)] ++ rs)
        (.construct (rbtreeEnum t_V) "Node" [.field c, kp, v, lp, rp])

theorem RBTreeEntries.mono {t_V : Generic.Ty} {h₁ h₂ : Heap F}
    {es : List (Address64 × SourceValue F)} {tree : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (ht : RBTreeEntries t_V h₁ es tree) :
    RBTreeEntries t_V h₂ es tree := by
  induction ht with
  | nil => exact .nil
  | node hk hl hr _ _ ihl ihr =>
    exact .node (repAddress64Ref_heapMono₂ addrTy ext hk)
      (ext.loadValue_eq hl) (ext.loadValue_eq hr) ihl ihr

theorem RBTreeEntries.nil_inv {t_V : Generic.Ty} {h : Heap F}
    {es : List (Address64 × SourceValue F)}
    (ht : RBTreeEntries t_V h es (.construct (rbtreeEnum t_V) "Nil" [])) : es = [] := by
  generalize hv : (Value.construct (rbtreeEnum t_V) "Nil" [] : SourceValue F) = tree at ht
  cases ht with
  | nil => rfl
  | node _ _ _ _ _ => simp at hv

theorem RBTreeEntries.node_inv {t_V : Generic.Ty} {h : Heap F}
    {es : List (Address64 × SourceValue F)}
    {cv kp v lp rp : SourceValue F}
    (ht : RBTreeEntries t_V h es (.construct (rbtreeEnum t_V) "Node" [cv, kp, v, lp, rp])) :
    ∃ (c : F) (a : Address64) (lv rv : SourceValue F)
      (ls rs : List (Address64 × SourceValue F)),
      cv = .field c ∧ es = ls ++ [(a, v)] ++ rs ∧
      RepAddress64Ref addrTy h a kp ∧
      loadValue h lp = .ok lv ∧ loadValue h rp = .ok rv ∧
      RBTreeEntries t_V h ls lv ∧ RBTreeEntries t_V h rs rv := by
  generalize hv :
    (Value.construct (rbtreeEnum t_V) "Node" [cv, kp, v, lp, rp] : SourceValue F) = tree at ht
  cases ht with
  | nil => simp at hv
  | node hk hl hr rl rr =>
    injection hv with _ _ hargs
    simp only [List.cons.injEq, and_true] at hargs
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hargs
    exact ⟨_, _, _, _, _, _, rfl, rfl, hk, hl, hr, rl, rr⟩

/-- Every `RBTreeEntries .field` whose entries satisfy `P` yields `Core.AddrMapAll`. -/
theorem RBTreeEntries.toAddrMapAll {h : Heap F} {es : List (Address64 × SourceValue F)}
    {tree : SourceValue F} {P : Heap F → Address64 → SourceValue F → Prop}
    (ht : RBTreeEntries .field h es tree) (hP : ∀ p ∈ es, P h p.1 p.2) :
    AddrMapAll addrMapEnum P h tree := by
  induction ht with
  | nil =>
    rw [rbtreeEnum_field]
    exact .nil
  | @node _ kp v _ _ _ _ a ls rs hk hl hr _ _ ihl ihr =>
    rw [rbtreeEnum_field]
    exact .node hk (hP (a, v) (by simp)) hl hr
      (ihl (fun p hp => hP p (by simp [hp])))
      (ihr (fun p hp => hP p (by simp [hp])))

/-- BST-ordered `RBTreeMap<t_V>`: structural `RBTreeEntries` with strictly increasing `addrRank`. -/
def RBTreeBST (t_V : Generic.Ty) (h : Heap F)
    (es : List (Address64 × SourceValue F)) (tree : SourceValue F) : Prop :=
  RBTreeEntries t_V h es tree ∧ es.Pairwise (fun p q => addrRank p.1 < addrRank q.1)

theorem RBTreeBST.mono {t_V : Generic.Ty} {h₁ h₂ : Heap F}
    {es : List (Address64 × SourceValue F)} {tree : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (hb : RBTreeBST t_V h₁ es tree) :
    RBTreeBST t_V h₂ es tree :=
  ⟨hb.1.mono ext, hb.2⟩

theorem RBTreeBST.nil (t_V : Generic.Ty) (h : Heap F) :
    RBTreeBST t_V h [] (.construct (rbtreeEnum t_V) "Nil" []) :=
  ⟨.nil, List.Pairwise.nil⟩

/-! ## Pure model operations on sorted entry lists (`lookupEntries` and `insSorted`) -/

/-- Pure lookup in a sorted `(address, value)` association list. -/
def lookupEntries (a : Address64)
    (es : List (Address64 × SourceValue F)) (dflt : SourceValue F) : SourceValue F :=
  match es.find? (fun p => decide (p.1 = a)) with
  | some (_, v) => v
  | none => dflt

/-- Pure insertion/overwrite into a sorted `(address, value)` association list. -/
def insSorted (a : Address64) (v : SourceValue F) :
    List (Address64 × SourceValue F) → List (Address64 × SourceValue F)
  | [] => [(a, v)]
  | (k, w) :: es =>
    if addrRank a < addrRank k then (a, v) :: (k, w) :: es
    else if a = k then (a, v) :: es
    else (k, w) :: insSorted a v es

theorem mem_insSorted {a : Address64} {v : SourceValue F}
    {es : List (Address64 × SourceValue F)} {p : Address64 × SourceValue F} :
    p ∈ insSorted a v es → p = (a, v) ∨ p ∈ es := by
  induction es with
  | nil =>
    intro hp
    simp [insSorted] at hp
    exact .inl hp
  | cons kw rest ih =>
    intro hp
    rcases kw with ⟨k, w⟩
    unfold insSorted at hp
    by_cases hlt : addrRank a < addrRank k
    · rw [ite_eq_left hlt] at hp
      simp at hp
      rcases hp with rfl | rfl | hmem
      · exact .inl rfl
      · exact .inr (by simp)
      · exact .inr (by simp [hmem])
    · rw [ite_eq_right hlt] at hp
      by_cases heq : a = k
      · rw [ite_eq_left heq] at hp
        simp at hp
        rcases hp with rfl | hmem
        · exact .inl rfl
        · exact .inr (by simp [hmem])
      · rw [ite_eq_right heq] at hp
        simp at hp
        rcases hp with rfl | hmem
        · exact .inr (by simp)
        · rcases ih hmem with rfl | hmem'
          · exact .inl rfl
          · exact .inr (by simp [hmem'])

theorem mem_insSorted_self (a : Address64) (v : SourceValue F)
    (es : List (Address64 × SourceValue F)) : (a, v) ∈ insSorted a v es := by
  induction es with
  | nil => simp [insSorted]
  | cons kw rest ih =>
    rcases kw with ⟨k, w⟩
    unfold insSorted
    by_cases hlt : addrRank a < addrRank k
    · rw [ite_eq_left hlt]; simp
    · rw [ite_eq_right hlt]
      by_cases heq : a = k
      · rw [ite_eq_left heq]; simp
      · rw [ite_eq_right heq]; simp [ih]

theorem mem_fst_insSorted_iff {a k : Address64} {v : SourceValue F}
    {es : List (Address64 × SourceValue F)} :
    (∃ w, (k, w) ∈ insSorted a v es) ↔ (k = a ∨ ∃ w, (k, w) ∈ es) := by
  constructor
  · rintro ⟨w, hw⟩
    rcases mem_insSorted hw with heq | hmem
    · injection heq with hka _; exact .inl hka
    · exact .inr ⟨w, hmem⟩
  · rintro (rfl | ⟨w, hw⟩)
    · exact ⟨v, mem_insSorted_self k v es⟩
    · induction es with
      | nil => cases hw
      | cons kw rest ih =>
        rcases kw with ⟨k0, w0⟩
        unfold insSorted
        simp at hw
        by_cases hlt : addrRank a < addrRank k0
        · rw [ite_eq_left hlt]
          rcases hw with ⟨rfl, rfl⟩ | hrest
          · exact ⟨w, by simp⟩
          · exact ⟨w, by simp [hrest]⟩
        · rw [ite_eq_right hlt]
          by_cases heq : a = k0
          · rw [ite_eq_left heq]
            subst heq
            rcases hw with ⟨rfl, _⟩ | hrest
            · exact ⟨v, by simp⟩
            · exact ⟨w, by simp [hrest]⟩
          · rw [ite_eq_right heq]
            rcases hw with ⟨rfl, rfl⟩ | hrest
            · exact ⟨w, by simp⟩
            · obtain ⟨w', hw'⟩ := ih hrest
              exact ⟨w', by simp [hw']⟩

theorem insSorted_pairwise {a : Address64} {v : SourceValue F}
    {es : List (Address64 × SourceValue F)}
    (hpw : es.Pairwise (fun p q => addrRank p.1 < addrRank q.1)) :
    (insSorted a v es).Pairwise (fun p q => addrRank p.1 < addrRank q.1) := by
  induction es with
  | nil => simp [insSorted]
  | cons kw rest ih =>
    rcases kw with ⟨k, w⟩
    obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp hpw
    unfold insSorted
    by_cases hlt : addrRank a < addrRank k
    · rw [ite_eq_left hlt]
      refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro q hq
      simp at hq
      rcases hq with rfl | hq
      · exact hlt
      · exact Nat.lt_trans hlt (hhead q hq)
    · rw [ite_eq_right hlt]
      by_cases heq : a = k
      · rw [ite_eq_left heq]
        subst heq
        exact List.pairwise_cons.mpr ⟨hhead, hrest⟩
      · rw [ite_eq_right heq]
        have hklt : addrRank k < addrRank a := by
          have hne : addrRank a ≠ addrRank k := fun e => heq (addrRank_injective e)
          omega
        refine List.pairwise_cons.mpr ⟨?_, ih hrest⟩
        intro q hq
        rcases mem_insSorted hq with rfl | hq'
        · exact hklt
        · exact hhead q hq'

theorem pairwise_split {ls rs : List (Address64 × SourceValue F)}
    {ak : Address64} {vk : SourceValue F}
    (hpw : (ls ++ [(ak, vk)] ++ rs).Pairwise (fun p q => addrRank p.1 < addrRank q.1)) :
    ls.Pairwise (fun p q => addrRank p.1 < addrRank q.1) ∧
    rs.Pairwise (fun p q => addrRank p.1 < addrRank q.1) ∧
    (∀ p ∈ ls, addrRank p.1 < addrRank ak) ∧
    (∀ q ∈ rs, addrRank ak < addrRank q.1) := by
  rw [List.append_assoc, List.pairwise_append] at hpw
  obtain ⟨hpwL, hpwKR, hcross1⟩ := hpw
  simp only [List.singleton_append, List.pairwise_cons] at hpwKR
  obtain ⟨hkr, hpwR⟩ := hpwKR
  refine ⟨hpwL, hpwR, ?_, hkr⟩
  intro p hp
  exact hcross1 p hp (ak, vk) (by simp)

theorem find_append_left_of_not {α : Type} {p : α → Bool} {xs ys : List α}
    (hno : ∀ x ∈ xs, p x = false) : (xs ++ ys).find? p = ys.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.find?, hno x (by simp), ih (fun z hz => hno z (by simp [hz]))]

theorem find_append_right_of_not {α : Type} {p : α → Bool} {xs ys : List α}
    (hno : ∀ y ∈ ys, p y = false) : (xs ++ ys).find? p = xs.find? p := by
  induction xs with
  | nil =>
    simp only [List.nil_append]
    induction ys with
    | nil => rfl
    | cons y ys ihy =>
      simp only [List.find?, hno y (by simp)]
      exact ihy (fun z hz => hno z (by simp [hz]))
  | cons x xs ih =>
    simp only [List.cons_append, List.find?]
    cases p x
    · exact ih
    · rfl

theorem lookupEntries_split_lt {a ak : Address64} {vk dflt : SourceValue F}
    {ls rs : List (Address64 × SourceValue F)}
    (hpw : (ls ++ [(ak, vk)] ++ rs).Pairwise (fun p q => addrRank p.1 < addrRank q.1))
    (hlt : addrRank a < addrRank ak) :
    lookupEntries a (ls ++ [(ak, vk)] ++ rs) dflt = lookupEntries a ls dflt := by
  obtain ⟨_, _, _, hR⟩ := pairwise_split hpw
  unfold lookupEntries
  rw [List.append_assoc, find_append_right_of_not]
  intro q hq
  simp only [decide_eq_false_iff_not]
  intro heq
  subst heq
  simp at hq
  rcases hq with ⟨rfl, _⟩ | hq
  · dsimp only at *; omega
  · have := hR q hq; omega

theorem lookupEntries_split_eq {ak : Address64} {vk dflt : SourceValue F}
    {ls rs : List (Address64 × SourceValue F)}
    (hpw : (ls ++ [(ak, vk)] ++ rs).Pairwise (fun p q => addrRank p.1 < addrRank q.1)) :
    lookupEntries ak (ls ++ [(ak, vk)] ++ rs) dflt = vk := by
  obtain ⟨_, _, hL, _⟩ := pairwise_split hpw
  unfold lookupEntries
  rw [List.append_assoc, find_append_left_of_not]
  · simp [List.find?]
  · intro p hp
    simp only [decide_eq_false_iff_not]
    intro heq
    have := hL p hp
    rw [heq] at this
    omega

theorem lookupEntries_split_gt {a ak : Address64} {vk dflt : SourceValue F}
    {ls rs : List (Address64 × SourceValue F)}
    (hpw : (ls ++ [(ak, vk)] ++ rs).Pairwise (fun p q => addrRank p.1 < addrRank q.1))
    (hgt : addrRank ak < addrRank a) :
    lookupEntries a (ls ++ [(ak, vk)] ++ rs) dflt = lookupEntries a rs dflt := by
  obtain ⟨_, _, hL, _⟩ := pairwise_split hpw
  unfold lookupEntries
  rw [find_append_left_of_not]
  intro p hp
  simp only [decide_eq_false_iff_not]
  intro heq
  subst heq
  simp at hp
  rcases hp with hp | ⟨rfl, _⟩
  · have := hL p hp; omega
  · dsimp only at *; omega

theorem lookupEntries_eq_of_mem {a : Address64} {v dflt : SourceValue F}
    {es : List (Address64 × SourceValue F)}
    (hpw : es.Pairwise (fun p q => addrRank p.1 < addrRank q.1))
    (hmem : (a, v) ∈ es) : lookupEntries a es dflt = v := by
  obtain ⟨ls, rs, rfl⟩ := List.append_of_mem hmem
  have hpw' : (ls ++ [(a, v)] ++ rs).Pairwise (fun p q => addrRank p.1 < addrRank q.1) := by
    simpa [List.append_assoc] using hpw
  simpa [List.append_assoc] using lookupEntries_split_eq (dflt := dflt) hpw'

theorem lookupEntries_eq_dflt_of_not_mem {a : Address64} {dflt : SourceValue F}
    {es : List (Address64 × SourceValue F)}
    (hno : ∀ v, (a, v) ∉ es) : lookupEntries a es dflt = dflt := by
  unfold lookupEntries
  have hf : es.find? (fun p => decide (p.1 = a)) = none := by
    rw [← List.nil_append es, find_append_right_of_not]
    · rfl
    · intro p hp
      simp only [decide_eq_false_iff_not]
      intro heq
      subst heq
      exact hno p.2 hp
  rw [hf]

theorem insSorted_split_lt_aux {a ak : Address64} {v vk : SourceValue F}
    {ls rs : List (Address64 × SourceValue F)}
    (hlt : addrRank a < addrRank ak) :
    insSorted a v (ls ++ [(ak, vk)] ++ rs) = insSorted a v ls ++ [(ak, vk)] ++ rs := by
  induction ls with
  | nil =>
    simp only [List.nil_append, List.singleton_append, insSorted, ite_eq_left hlt]
    rfl
  | cons kw ls ih =>
    rcases kw with ⟨k, w⟩
    simp only [List.cons_append, insSorted]
    by_cases h1 : addrRank a < addrRank k
    · simp [h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : a = k
      · simp [h2]
      · rw [ite_eq_right h2, ite_eq_right h2]
        simp only [List.cons_append] at ih ⊢
        rw [ih]

theorem insSorted_split_eq_aux {ak : Address64} {v vk : SourceValue F}
    {ls rs : List (Address64 × SourceValue F)}
    (hL : ∀ p ∈ ls, addrRank p.1 < addrRank ak) :
    insSorted ak v (ls ++ [(ak, vk)] ++ rs) = ls ++ [(ak, v)] ++ rs := by
  induction ls with
  | nil =>
    simp [insSorted]
  | cons kw ls ih =>
    rcases kw with ⟨k, w⟩
    have hklt : addrRank k < addrRank ak := hL (k, w) (by simp)
    have nlt : ¬ addrRank ak < addrRank k := by omega
    have neq : ak ≠ k := by intro e; subst e; omega
    simp only [List.cons_append, insSorted, ite_eq_right nlt, ite_eq_right neq]
    rw [ih (fun p hp => hL p (by simp [hp]))]

theorem insSorted_append_prefix {a : Address64} {v : SourceValue F}
    {xs ys : List (Address64 × SourceValue F)}
    (hxs : ∀ p ∈ xs, addrRank p.1 < addrRank a) :
    insSorted a v (xs ++ ys) = xs ++ insSorted a v ys := by
  induction xs with
  | nil => rfl
  | cons kw xs ih =>
    rcases kw with ⟨k, w⟩
    have hklt : addrRank k < addrRank a := hxs (k, w) (by simp)
    have nlt : ¬ addrRank a < addrRank k := by omega
    have neq : a ≠ k := by intro e; subst e; omega
    simp only [List.cons_append, insSorted, ite_eq_right nlt, ite_eq_right neq]
    rw [ih (fun p hp => hxs p (by simp [hp]))]

theorem insSorted_split_gt_aux {a ak : Address64} {v vk : SourceValue F}
    {ls rs : List (Address64 × SourceValue F)}
    (hL : ∀ p ∈ ls, addrRank p.1 < addrRank ak)
    (hgt : addrRank ak < addrRank a) :
    insSorted a v (ls ++ [(ak, vk)] ++ rs) = ls ++ [(ak, vk)] ++ insSorted a v rs := by
  refine insSorted_append_prefix ?_
  intro p hp
  simp at hp
  rcases hp with hp | ⟨rfl, _⟩
  · exact Nat.lt_trans (hL p hp) hgt
  · exact hgt

/-! ## Branch-decoding helpers for `canon_addr_cmp` in `lookup_or_default` and `ins` -/

private theorem cmp_branch_lt {x_key x_k : SourceValue F} {h m1 : Heap F}
    {cs1 : List (Call F)} {a ak : Address64}
    (hk : RepAddress64Ref addrTy h a x_key)
    (hk_node : RepAddress64Ref addrTy h ak x_k)
    (ev_cmp : ObsFn W "RBTreeMap::canon_addr_cmp" [x_key, x_k] h (.field 0) m1 cs1) :
    m1 = h ∧ addrRank a < addrRank ak := by
  obtain ⟨hr, rfl⟩ := canon_addr_cmp_spec hk hk_node ev_cmp
  have hc0 : (cmpNat (addrRank a) (addrRank ak) : F) = 0 := (Value.field.inj hr).symm
  have hc_eq : cmpNat (addrRank a) (addrRank ak) = 0 :=
    natCast_inj_of_lt_u32 (cmpNat_lt_u32 _ _) (by decide) hc0
  exact ⟨rfl, cmpNat_eq_zero_iff.mp hc_eq⟩

private theorem cmp_branch_eq {x_key x_k : SourceValue F}
    {h m1 : Heap F} {cs1 : List (Call F)} {a ak : Address64}
    (hk : RepAddress64Ref addrTy h a x_key)
    (hk_node : RepAddress64Ref addrTy h ak x_k)
    (ev_cmp : ObsFn W "RBTreeMap::canon_addr_cmp" [x_key, x_k] h (.field 1) m1 cs1) :
    m1 = h ∧ a = ak := by
  obtain ⟨hr, rfl⟩ := canon_addr_cmp_spec hk hk_node ev_cmp
  have hc1 : (cmpNat (addrRank a) (addrRank ak) : F) = (1 : F) := (Value.field.inj hr).symm
  have hc_eq : cmpNat (addrRank a) (addrRank ak) = 1 :=
    natCast_inj_of_lt_u32 (cmpNat_lt_u32 _ _) (by decide) hc1
  exact ⟨rfl, addrRank_injective (cmpNat_eq_one_iff.mp hc_eq)⟩

private theorem cmp_branch_gt {x_key x_k v_cmp : SourceValue F}
    {h m1 : Heap F} {cs1 : List (Call F)} {a ak : Address64}
    (hk : RepAddress64Ref addrTy h a x_key)
    (hk_node : RepAddress64Ref addrTy h ak x_k)
    (ev_cmp : ObsFn W "RBTreeMap::canon_addr_cmp" [x_key, x_k] h v_cmp m1 cs1)
    (hne0 : v_cmp ≠ .field 0)
    (hne1 : v_cmp ≠ .field 1) :
    m1 = h ∧ addrRank ak < addrRank a := by
  obtain ⟨rfl, rfl⟩ := canon_addr_cmp_spec hk hk_node ev_cmp
  have nc0 : cmpNat (addrRank a) (addrRank ak) ≠ 0 := by
    intro e; rw [e] at hne0; exact hne0 (by simp)
  have nc1 : cmpNat (addrRank a) (addrRank ak) ≠ 1 := by
    intro e; rw [e] at hne1; exact hne1 (by simp)
  rcases cmpNat_values (addrRank a) (addrRank ak) with h0 | h1 | h2
  · exact absurd h0 nc0
  · exact absurd h1 nc1
  · exact ⟨rfl, cmpNat_eq_two_iff.mp h2⟩

/-! ## Specifications of `rbtree_map_balance_fix`, `rbtree_map_balance`, `rbtree_map_ins`,
`rbtree_map_insert`, and `rbtree_map_lookup_or_default` -/

theorem rbtree_map_balance_right_entries {t_V : Generic.Ty}
    {x_key x_value x_left x_right r : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
    {a : Address64} {ls rs : List (Address64 × SourceValue F)}
    (hk : RepAddress64Ref addrTy h a x_key)
    (hl : RBTreeEntries t_V h ls x_left)
    (hr : RBTreeEntries t_V h rs x_right)
    (ev : ObsFn W (Instance.mk "RBTreeMap::rbtree_map_balance_right" [t_V]).symbol
      [x_key, x_value, x_left, x_right] h r h' calls) :
    Heap.Extends h h' ∧ RBTreeEntries t_V h' (ls ++ [(a, x_value)] ++ rs) r := by
  have ext : Heap.Extends h h' := ObsFn.heap_extends ev
  rcases Obs.«RBTreeMap::rbtree_map_balance_right».obs ev with
    ⟨x_zk, x_zv, x_rl, x_rr, x_yk, x_yv, x_b, x_c, m2, m1, m3,
      hvR, ldRL, rfl, hm2, hm1, hm3, rfl, -⟩ |
    ⟨x_zk, x_zv, x_rl, x_rr, _, x_wk, x_wv, x_c, x_d, m2, m1, m3,
      hvR, _, ldRR, rfl, hm2, hm1, hm3, rfl, -⟩ |
    ⟨_, _, _, _, _, _, m1, m2, _, _, _, rfl, hm1, hm2, rfl, -⟩ |
    ⟨m1, m2, rfl, hm1, hm2, rfl, -⟩
  · -- Arm 1: `(a, Node(0, zk, zv, &Node(0, yk, yv, b, c), d))`
    subst hvR hm1 hm2 hm3
    obtain ⟨_, az, lv_w, rv_d, l_w, ld, _, rfl, hzk, hl_w, hl_d, rl_w, rl_d⟩ := hr.node_inv
    obtain rfl := loadValue_eq_inj ldRL hl_w
    obtain ⟨_, ay, lv_b, rv_c, lb, lc, _, rfl, hyk, hl_b, hl_c, rl_b, rl_c⟩ := rl_w.node_inv
    set m1' := h ++ [x_left]
    set nL := Value.construct (rbtreeEnum t_V) "Node"
      [.field 1, x_key, x_value, .ptr x_left.type h.length, x_b]
    set m2' := m1' ++ [nL]
    set nR := Value.construct (rbtreeEnum t_V) "Node" [.field 1, x_zk, x_zv, x_c, x_rr]
    set m3' := m2' ++ [nR]
    have e12 : Heap.Extends m1' m2' := Heap.Extends.snoc _ _
    have e23 : Heap.Extends m2' m3' := Heap.Extends.snoc _ _
    have e13 : Heap.Extends m1' m3' := e12.trans e23
    have ld_a : loadValue m3' (.ptr x_left.type h.length) = .ok x_left :=
      e13.loadValue_eq (loadValue_snoc_self h x_left)
    have ldL : loadValue m3' (.ptr (.enum (rbtreeEnum t_V)) m1'.length) = .ok nL :=
      e23.loadValue_eq (loadValue_snoc_construct m1' _ _ _)
    have ldR : loadValue m3' (.ptr (.enum (rbtreeEnum t_V)) m2'.length) = .ok nR :=
      loadValue_snoc_construct m2' _ _ _
    have tL : RBTreeEntries t_V m3' (ls ++ [(a, x_value)] ++ lb) nL :=
      .node (repAddress64Ref_heapMono₂ addrTy ext hk)
        ld_a (ext.loadValue_eq hl_b) (hl.mono ext) (rl_b.mono ext)
    have tR : RBTreeEntries t_V m3' (lc ++ [(az, x_zv)] ++ ld) nR :=
      .node (repAddress64Ref_heapMono₂ addrTy ext hzk)
        (ext.loadValue_eq hl_c) (ext.loadValue_eq hl_d) (rl_c.mono ext) (rl_d.mono ext)
    have tRoot := RBTreeEntries.node (c := 0) (v := x_yv)
      (repAddress64Ref_heapMono₂ addrTy ext hyk) ldL ldR tL tR
    exact ⟨ext, by simpa only [List.append_assoc] using tRoot⟩
  · -- Arm 2: `(a, Node(0, zk, zv, rl, &Node(0, wk, wv, c, d)))`
    subst hvR hm1 hm2 hm3
    obtain ⟨_, ay, lv_b, rv_w, lb, l_w, _, rfl, hyk, hl_b, hl_w, rl_b, rl_w⟩ := hr.node_inv
    obtain rfl := loadValue_eq_inj ldRR hl_w
    obtain ⟨_, az, lv_c, rv_d, lc, ld, _, rfl, hzk, hl_c, hl_d, rl_c, rl_d⟩ := rl_w.node_inv
    set m1' := h ++ [x_left]
    set nL := Value.construct (rbtreeEnum t_V) "Node"
      [.field 1, x_key, x_value, .ptr x_left.type h.length, x_rl]
    set m2' := m1' ++ [nL]
    set nR := Value.construct (rbtreeEnum t_V) "Node" [.field 1, x_wk, x_wv, x_c, x_d]
    set m3' := m2' ++ [nR]
    have e12 : Heap.Extends m1' m2' := Heap.Extends.snoc _ _
    have e23 : Heap.Extends m2' m3' := Heap.Extends.snoc _ _
    have e13 : Heap.Extends m1' m3' := e12.trans e23
    have ld_a : loadValue m3' (.ptr x_left.type h.length) = .ok x_left :=
      e13.loadValue_eq (loadValue_snoc_self h x_left)
    have ldL : loadValue m3' (.ptr (.enum (rbtreeEnum t_V)) m1'.length) = .ok nL :=
      e23.loadValue_eq (loadValue_snoc_construct m1' _ _ _)
    have ldR : loadValue m3' (.ptr (.enum (rbtreeEnum t_V)) m2'.length) = .ok nR :=
      loadValue_snoc_construct m2' _ _ _
    have tL : RBTreeEntries t_V m3' (ls ++ [(a, x_value)] ++ lb) nL :=
      .node (repAddress64Ref_heapMono₂ addrTy ext hk)
        ld_a (ext.loadValue_eq hl_b) (hl.mono ext) (rl_b.mono ext)
    have tR : RBTreeEntries t_V m3' (lc ++ [(az, x_wv)] ++ ld) nR :=
      .node (repAddress64Ref_heapMono₂ addrTy ext hzk)
        (ext.loadValue_eq hl_c) (ext.loadValue_eq hl_d) (rl_c.mono ext) (rl_d.mono ext)
    have tRoot := RBTreeEntries.node (c := 0) (v := x_zv)
      (repAddress64Ref_heapMono₂ addrTy ext hyk) ldL ldR tL tR
    exact ⟨ext, by simpa only [List.append_assoc] using tRoot⟩
  · -- Arm 3: right is red but neither child is red -> `Node(1, key, value, &left, &right)`
    subst hm1 hm2
    set m1' := h ++ [x_left]
    set m2' := m1' ++ [x_right]
    have e12 : Heap.Extends m1' m2' := Heap.Extends.snoc _ _
    have ldL : loadValue m2' (.ptr x_left.type h.length) = .ok x_left :=
      e12.loadValue_eq (loadValue_snoc_self h x_left)
    have ldR : loadValue m2' (.ptr x_right.type m1'.length) = .ok x_right :=
      loadValue_snoc_self m1' x_right
    exact ⟨ext, .node (repAddress64Ref_heapMono₂ addrTy ext hk)
      ldL ldR (hl.mono ext) (hr.mono ext)⟩
  · -- Arm 4 (`other`): `Node(1, key, value, &left, &right)`
    subst hm1 hm2
    set m1' := h ++ [x_left]
    set m2' := m1' ++ [x_right]
    have e12 : Heap.Extends m1' m2' := Heap.Extends.snoc _ _
    have ldL : loadValue m2' (.ptr x_left.type h.length) = .ok x_left :=
      e12.loadValue_eq (loadValue_snoc_self h x_left)
    have ldR : loadValue m2' (.ptr x_right.type m1'.length) = .ok x_right :=
      loadValue_snoc_self m1' x_right
    exact ⟨ext, .node (repAddress64Ref_heapMono₂ addrTy ext hk)
      ldL ldR (hl.mono ext) (hr.mono ext)⟩

theorem rbtree_map_balance_left_entries {t_V : Generic.Ty}
    {x_key x_value x_yk x_yv x_ll x_lr x_right r lv_ll lv_lr : SourceValue F}
    {h h' : Heap F} {calls : List (Call F)}
    {a ay : Address64} {l_ll l_lr rs : List (Address64 × SourceValue F)}
    (hk : RepAddress64Ref addrTy h a x_key)
    (hyk : RepAddress64Ref addrTy h ay x_yk)
    (hll : loadValue h x_ll = .ok lv_ll)
    (hlr : loadValue h x_lr = .ok lv_lr)
    (rll : RBTreeEntries t_V h l_ll lv_ll)
    (rlr : RBTreeEntries t_V h l_lr lv_lr)
    (hr : RBTreeEntries t_V h rs x_right)
    (ev : ObsFn W (Instance.mk "RBTreeMap::rbtree_map_balance_left" [t_V]).symbol
      [x_key, x_value, x_yk, x_yv, x_ll, x_lr, x_right] h r h' calls) :
    Heap.Extends h h' ∧
      RBTreeEntries t_V h' ((l_ll ++ [(ay, x_yv)] ++ l_lr) ++ [(a, x_value)] ++ rs) r := by
  have ext : Heap.Extends h h' := ObsFn.heap_extends ev
  rcases Obs.«RBTreeMap::rbtree_map_balance_left».obs ev with
    ⟨x_xk, x_xv, x_a, x_b, m1, m3, m2, ldLL, rfl, hm1, hm3, hm2, rfl, -⟩ |
    ⟨_, x_zk, x_zv, x_b, x_c, m1, m3, m2, _, ldLR, rfl, hm1, hm3, hm2, rfl, -⟩ |
    ⟨_, _, _, _, _, evRight, -⟩
  · -- Arm 1: `ll` is `Node(0, xk, xv, a, b)`
    subst hm1 hm2 hm3
    obtain rfl := loadValue_eq_inj ldLL hll
    obtain ⟨_, ax, lv_a, rv_b, la, lb, _, rfl, hxk, hl_a, hl_b, rl_a, rl_b⟩ := rll.node_inv
    set nL := Value.construct (rbtreeEnum t_V) "Node" [.field 1, x_xk, x_xv, x_a, x_b]
    set m1' := h ++ [nL]
    set m2' := m1' ++ [x_right]
    set nR := Value.construct (rbtreeEnum t_V) "Node"
      [.field 1, x_key, x_value, x_lr, .ptr x_right.type m1'.length]
    set m3' := m2' ++ [nR]
    have e12 : Heap.Extends m1' m2' := Heap.Extends.snoc _ _
    have e23 : Heap.Extends m2' m3' := Heap.Extends.snoc _ _
    have e13 : Heap.Extends m1' m3' := e12.trans e23
    have ldL : loadValue m3' (.ptr (.enum (rbtreeEnum t_V)) h.length) = .ok nL :=
      e13.loadValue_eq (loadValue_snoc_construct h _ _ _)
    have ld_d : loadValue m3' (.ptr x_right.type m1'.length) = .ok x_right :=
      e23.loadValue_eq (loadValue_snoc_self m1' x_right)
    have ldR : loadValue m3' (.ptr (.enum (rbtreeEnum t_V)) m2'.length) = .ok nR :=
      loadValue_snoc_construct m2' _ _ _
    have tL : RBTreeEntries t_V m3' (la ++ [(ax, x_xv)] ++ lb) nL :=
      .node (repAddress64Ref_heapMono₂ addrTy ext hxk)
        (ext.loadValue_eq hl_a) (ext.loadValue_eq hl_b) (rl_a.mono ext) (rl_b.mono ext)
    have tR : RBTreeEntries t_V m3' (l_lr ++ [(a, x_value)] ++ rs) nR :=
      .node (repAddress64Ref_heapMono₂ addrTy ext hk)
        (ext.loadValue_eq hlr) ld_d (rlr.mono ext) (hr.mono ext)
    have tRoot := RBTreeEntries.node (c := 0) (v := x_yv)
      (repAddress64Ref_heapMono₂ addrTy ext hyk) ldL ldR tL tR
    exact ⟨ext, by simpa only [List.append_assoc] using tRoot⟩
  · -- Arm 2: `lr` is `Node(0, zk, zv, b, c)`
    subst hm1 hm2 hm3
    obtain rfl := loadValue_eq_inj ldLR hlr
    obtain ⟨_, az, lv_b, rv_c, lb, lc, _, rfl, hzk, hl_b, hl_c, rl_b, rl_c⟩ := rlr.node_inv
    set nL := Value.construct (rbtreeEnum t_V) "Node" [.field 1, x_yk, x_yv, x_ll, x_b]
    set m1' := h ++ [nL]
    set m2' := m1' ++ [x_right]
    set nR := Value.construct (rbtreeEnum t_V) "Node"
      [.field 1, x_key, x_value, x_c, .ptr x_right.type m1'.length]
    set m3' := m2' ++ [nR]
    have e12 : Heap.Extends m1' m2' := Heap.Extends.snoc _ _
    have e23 : Heap.Extends m2' m3' := Heap.Extends.snoc _ _
    have e13 : Heap.Extends m1' m3' := e12.trans e23
    have ldL : loadValue m3' (.ptr (.enum (rbtreeEnum t_V)) h.length) = .ok nL :=
      e13.loadValue_eq (loadValue_snoc_construct h _ _ _)
    have ld_d : loadValue m3' (.ptr x_right.type m1'.length) = .ok x_right :=
      e23.loadValue_eq (loadValue_snoc_self m1' x_right)
    have ldR : loadValue m3' (.ptr (.enum (rbtreeEnum t_V)) m2'.length) = .ok nR :=
      loadValue_snoc_construct m2' _ _ _
    have tL : RBTreeEntries t_V m3' (l_ll ++ [(ay, x_yv)] ++ lb) nL :=
      .node (repAddress64Ref_heapMono₂ addrTy ext hyk)
        (ext.loadValue_eq hll) (ext.loadValue_eq hl_b) (rll.mono ext) (rl_b.mono ext)
    have tR : RBTreeEntries t_V m3' (lc ++ [(a, x_value)] ++ rs) nR :=
      .node (repAddress64Ref_heapMono₂ addrTy ext hk)
        (ext.loadValue_eq hl_c) ld_d (rl_c.mono ext) (hr.mono ext)
    have tRoot := RBTreeEntries.node (c := 0) (v := x_zv)
      (repAddress64Ref_heapMono₂ addrTy ext hzk) ldL ldR tL tR
    exact ⟨ext, by simpa only [List.append_assoc] using tRoot⟩
  · -- Arm 3: neither child of `left` is red -> delegate to `rbtree_map_balance_right`
    exact rbtree_map_balance_right_entries hk
      (RBTreeEntries.node (c := 0) hyk hll hlr rll rlr) hr evRight

theorem rbtree_map_balance_fix_entries {t_V : Generic.Ty}
    {x_key x_value x_left x_right r : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
    {a : Address64} {ls rs : List (Address64 × SourceValue F)}
    (hk : RepAddress64Ref addrTy h a x_key)
    (hl : RBTreeEntries t_V h ls x_left)
    (hr : RBTreeEntries t_V h rs x_right)
    (ev : ObsFn W (Instance.mk "RBTreeMap::rbtree_map_balance_fix" [t_V]).symbol
      [x_key, x_value, x_left, x_right] h r h' calls) :
    Heap.Extends h h' ∧ RBTreeEntries t_V h' (ls ++ [(a, x_value)] ++ rs) r := by
  rcases Obs.«RBTreeMap::rbtree_map_balance_fix».obs ev with
    ⟨x_yk, x_yv, x_ll, x_lr, _, hvL, evLeft, -⟩ | ⟨_, evRight, -⟩
  · subst hvL
    obtain ⟨_, ay, lv_ll, lv_lr, l_ll, l_lr, _, rfl, hyk, hll, hlr, rll, rlr⟩ := hl.node_inv
    exact rbtree_map_balance_left_entries hk hyk hll hlr rll rlr hr evLeft
  · exact rbtree_map_balance_right_entries hk hl hr evRight

theorem rbtree_map_balance_entries {t_V : Generic.Ty} {c : F}
    {x_key x_value x_left x_right r : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
    {a : Address64} {ls rs : List (Address64 × SourceValue F)}
    (hk : RepAddress64Ref addrTy h a x_key)
    (hl : RBTreeEntries t_V h ls x_left)
    (hr : RBTreeEntries t_V h rs x_right)
    (ev : ObsFn W (Instance.mk "RBTreeMap::rbtree_map_balance" [t_V]).symbol
      [.field c, x_key, x_value, x_left, x_right] h r h' calls) :
    Heap.Extends h h' ∧ RBTreeEntries t_V h' (ls ++ [(a, x_value)] ++ rs) r := by
  rcases Obs.«RBTreeMap::rbtree_map_balance».obs ev with
    ⟨cs18, _, ev20, -⟩ | ⟨m89, m100, _, rfl, hm97, hm108, rfl, -⟩
  · exact rbtree_map_balance_fix_entries hk hl hr ev20
  · subst hm97 hm108
    have ext : Heap.Extends h ((h ++ [x_left]) ++ [x_right]) :=
      (Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)
    have e12 : Heap.Extends (h ++ [x_left]) ((h ++ [x_left]) ++ [x_right]) :=
      Heap.Extends.snoc _ _
    have ldL : loadValue ((h ++ [x_left]) ++ [x_right]) (.ptr x_left.type h.length) = .ok x_left :=
      e12.loadValue_eq (loadValue_snoc_self h x_left)
    have ldR : loadValue ((h ++ [x_left]) ++ [x_right])
        (.ptr x_right.type (h ++ [x_left]).length) = .ok x_right :=
      loadValue_snoc_self (h ++ [x_left]) x_right
    exact ⟨ext, .node (repAddress64Ref_heapMono₂ addrTy ext hk)
      ldL ldR (hl.mono ext) (hr.mono ext)⟩

/-- **`RBTreeMap::rbtree_map_lookup_or_default`**: returns `lookupEntries a es x_default`
without allocating. -/
theorem rbtree_map_lookup_or_default_spec {t_V : Generic.Ty}
    {es : List (Address64 × SourceValue F)} :
    ∀ {x_key x_tree x_default r : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
      {a : Address64},
      RepAddress64Ref addrTy h a x_key →
      RBTreeBST t_V h es x_tree →
      ObsFn W (Instance.mk "RBTreeMap::rbtree_map_lookup_or_default" [t_V]).symbol
        [x_key, x_tree, x_default] h r h' calls →
      r = lookupEntries a es x_default ∧ h' = h := by
  intro x_key x_tree x_default r h h' calls a hk ⟨htree, hpw⟩ ev
  induction htree generalizing r h' calls with
  | nil =>
    match Obs.«RBTreeMap::rbtree_map_lookup_or_default».obs ev with
    | .Nil (he18 := hr) (he19 := hh) .. => exact ⟨hr, hh⟩
    | .Node_n0 (hv_yxogouup := hv26) .. => simp at hv26
    | .Node_n1 (hv_yxogouup := hv26) .. => simp at hv26
    | .Node_other (hv_yxogouup := hv26) .. => simp at hv26
  | node hk_node hl hr rl rr ihl ihr =>
    obtain ⟨hpwL, hpwR, _, _⟩ := pairwise_split hpw
    match Obs.«RBTreeMap::rbtree_map_lookup_or_default».obs ev with
    | .Nil (hv15 := hv15) .. => simp at hv15
    | .Node_n0 (hv_yxogouup := hv26) (ev_khiwzwox := ev_cmp) (ld_uxbvbmib := ld_l)
        (ev_rgfvjlxh := ev_rec) .. =>
      injection hv26 with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hargs
      obtain ⟨hm, hlt⟩ := cmp_branch_lt hk hk_node ev_cmp
      subst hm
      obtain rfl := loadValue_eq_inj ld_l hl
      rw [lookupEntries_split_lt hpw hlt]
      exact ihl hpwL ev_rec
    | .Node_n1 (hv_yxogouup := hv26) (ev_khiwzwox := ev_cmp) (he_xjcnykms := hr_eq)
        (he_yudkmufo := hh_eq) .. =>
      injection hv26 with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hargs
      obtain ⟨hm, rfl⟩ := cmp_branch_eq hk hk_node ev_cmp
      exact ⟨hr_eq.trans (lookupEntries_split_eq hpw).symm, hh_eq.trans hm⟩
    | .Node_other (hv_yxogouup := hv26) (ev_khiwzwox := ev_cmp) (hne_xnxwzifz := hne0)
        (hne_yiigmgjs := hne1) (ld_vukxxfzy := ld_r) (ev_ogagosff := ev_rec) .. =>
      injection hv26 with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hargs
      obtain ⟨hm, hgt⟩ := cmp_branch_gt hk hk_node ev_cmp hne0 hne1
      subst hm
      obtain rfl := loadValue_eq_inj ld_r hr
      rw [lookupEntries_split_gt hpw hgt]
      exact ihr hpwR ev_rec

/-- **`RBTreeMap::rbtree_map_ins`**: inserts/overwrites `(a, x_value)` in `es` while preserving
the structural entries invariant. -/
theorem rbtree_map_ins_entries {t_V : Generic.Ty}
    {es : List (Address64 × SourceValue F)} :
    ∀ {x_key x_value x_tree r : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
      {a : Address64},
      RepAddress64Ref addrTy h a x_key →
      RBTreeBST t_V h es x_tree →
      ObsFn W (Instance.mk "RBTreeMap::rbtree_map_ins" [t_V]).symbol
        [x_key, x_value, x_tree] h r h' calls →
      Heap.Extends h h' ∧ RBTreeEntries t_V h' (insSorted a x_value es) r := by
  intro x_key x_value x_tree r h h' calls a hk ⟨htree, hpw⟩ ev
  induction htree generalizing r h' calls with
  | nil =>
    match Obs.«RBTreeMap::rbtree_map_ins».obs ev with
    | .Nil (m47 := m47) (m60 := m60) (he25 := hr) (hm55 := hm55) (hm68 := hm68) (he72 := hh) .. =>
      subst hr hh hm55 hm68
      set nilVal := Value.construct (rbtreeEnum t_V) "Nil" []
      set m1 := h ++ [nilVal]
      set m2 := m1 ++ [nilVal]
      have e12 : Heap.Extends m1 m2 := Heap.Extends.snoc _ _
      have ext : Heap.Extends h m2 := (Heap.Extends.snoc _ _).trans e12
      have ldL : loadValue m2 (.ptr (.enum (rbtreeEnum t_V)) h.length) = .ok nilVal :=
        e12.loadValue_eq (loadValue_snoc_construct h _ _ _)
      have ldR : loadValue m2 (.ptr (.enum (rbtreeEnum t_V)) m1.length) = .ok nilVal :=
        loadValue_snoc_construct m1 _ _ _
      exact ⟨ext, .node (repAddress64Ref_heapMono₂ addrTy ext hk) ldL ldR .nil .nil⟩
    | .Node_n0 (hv_yxogouup := hv79) .. => simp at hv79
    | .Node_n1 (hv_yxogouup := hv79) .. => simp at hv79
    | .Node_other (hv_yxogouup := hv79) .. => simp at hv79
  | node hk_node hl hr rl rr ihl ihr =>
    obtain ⟨hpwL, hpwR, hL, _⟩ := pairwise_split hpw
    match Obs.«RBTreeMap::rbtree_map_ins».obs ev with
    | .Nil (hv15 := hv15) .. => simp at hv15
    | .Node_n0 (hv_yxogouup := hv79) (ev_khiwzwox := ev_cmp) (ld_ntcpyjql := ld_l)
        (ev_yrqpzaso := ev_ins) (ld_gfopccso := ld_r) (ev_ueayrilk := ev_bal) .. =>
      injection hv79 with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hargs
      obtain ⟨hm, hlt⟩ := cmp_branch_lt hk hk_node ev_cmp
      subst hm
      obtain rfl := loadValue_eq_inj ld_l hl
      obtain ⟨ext1, rl'⟩ := ihl hpwL ev_ins
      obtain rfl := loadValue_eq_inj ld_r (ext1.loadValue_eq hr)
      obtain ⟨ext2, rbal⟩ := rbtree_map_balance_entries
        (repAddress64Ref_heapMono₂ addrTy ext1 hk_node) rl' (rr.mono ext1) ev_bal
      rw [insSorted_split_lt_aux hlt]
      exact ⟨ext1.trans ext2, rbal⟩
    | .Node_n1 (hv_yxogouup := hv79) (ev_khiwzwox := ev_cmp) (he_pjwpkiht := hr_eq)
        (he_zhcposei := hh_eq) .. =>
      injection hv79 with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hargs
      obtain ⟨hm, rfl⟩ := cmp_branch_eq hk hk_node ev_cmp
      have hheq : h' = h := hh_eq.trans hm
      subst hheq hr_eq
      rw [insSorted_split_eq_aux hL]
      exact ⟨Heap.Extends.refl _, .node hk hl hr rl rr⟩
    | .Node_other (hv_yxogouup := hv79) (ev_khiwzwox := ev_cmp) (hne_xnxwzifz := hne0)
        (hne_yiigmgjs := hne1) (ld_soaidfau := ld_l) (ld_ihxnivmy := ld_r)
        (ev_avtjegwj := ev_ins) (ev_kdezdqmp := ev_bal) .. =>
      injection hv79 with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hargs
      obtain ⟨hm, hgt⟩ := cmp_branch_gt hk hk_node ev_cmp hne0 hne1
      subst hm
      obtain rfl := loadValue_eq_inj ld_l hl
      obtain rfl := loadValue_eq_inj ld_r hr
      obtain ⟨ext1, rr'⟩ := ihr hpwR ev_ins
      obtain ⟨ext2, rbal⟩ := rbtree_map_balance_entries
        (repAddress64Ref_heapMono₂ addrTy ext1 hk_node) (rl.mono ext1) rr' ev_bal
      rw [insSorted_split_gt_aux hL hgt]
      exact ⟨ext1.trans ext2, rbal⟩

/-- **`RBTreeMap::rbtree_map_insert`**: inserts/overwrites `(a, x_value)` in a `RBTreeBST`,
preserving the `RBTreeBST` invariant. -/
theorem rbtree_map_insert_spec {t_V : Generic.Ty}
    {es : List (Address64 × SourceValue F)}
    {x_key x_value x_tree r : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
    {a : Address64}
    (hk : RepAddress64Ref addrTy h a x_key)
    (hbst : RBTreeBST t_V h es x_tree)
    (ev : ObsFn W (Instance.mk "RBTreeMap::rbtree_map_insert" [t_V]).symbol
      [x_key, x_value, x_tree] h r h' calls) :
    Heap.Extends h h' ∧ RBTreeBST t_V h' (insSorted a x_value es) r := by
  obtain ⟨m2, cs12, w55, x_k, x_v, x_left, x_right, ev14, rfl, rfl, -⟩ :=
    Obs.«RBTreeMap::rbtree_map_insert».obs ev
  obtain ⟨ext, hent⟩ := rbtree_map_ins_entries hk hbst ev14
  obtain ⟨_, ak, lv, rv, ls, rs, _, heq, hk_root, hl, hr, rl, rr⟩ := hent.node_inv
  refine ⟨ext, ⟨?_, insSorted_pairwise hbst.2⟩⟩
  rw [heq]
  exact .node hk_root hl hr rl rr

/-! ## High-level address-set interface (`RBTreeMap<Field>` with `1` / `0`) -/

/-- `tree` (`RBTreeMap<Field>`) represents the finite set of addresses in `S`: every present
key maps to `.field 1`, and a key is present iff its `ixAddr` lies in `S`. -/
def RepAddrSet (h : Heap F) (S : List _root_.Address) (tree : SourceValue F) : Prop :=
  ∃ es, RBTreeBST .field h es tree ∧
    (∀ p ∈ es, p.2 = .field 1) ∧
    (∀ b : Address64, (∃ v, (b, v) ∈ es) ↔ ixAddr b ∈ S)

theorem RepAddrSet.nil (h : Heap F) :
    RepAddrSet h [] (.construct addrMapEnum "Nil" []) := by
  refine ⟨[], ?_, by simp, by simp⟩
  rw [← rbtreeEnum_field]
  exact RBTreeBST.nil .field h

theorem RepAddrSet.mono {h₁ h₂ : Heap F} {S : List _root_.Address} {tree : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (hs : RepAddrSet h₁ S tree) : RepAddrSet h₂ S tree := by
  obtain ⟨es, hbst, hval, hmem⟩ := hs
  exact ⟨es, hbst.mono ext, hval, hmem⟩

theorem rbtree_set_insert_spec {S : List _root_.Address}
    {x_key x_tree r : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
    {a : Address64}
    (hk : RepAddress64Ref addrTy h a x_key)
    (hs : RepAddrSet h S x_tree)
    (ev : ObsFn W (Instance.mk "RBTreeMap::rbtree_map_insert" [.field]).symbol
      [x_key, .field 1, x_tree] h r h' calls) :
    Heap.Extends h h' ∧ RepAddrSet h' (ixAddr a :: S) r := by
  obtain ⟨es, hbst, hval, hmem⟩ := hs
  obtain ⟨ext, hbst'⟩ := rbtree_map_insert_spec hk hbst ev
  refine ⟨ext, ⟨insSorted a (.field 1) es, hbst', ?_, ?_⟩⟩
  · intro p hp
    rcases mem_insSorted hp with rfl | hp'
    · rfl
    · exact hval p hp'
  · intro b
    rw [mem_fst_insSorted_iff, hmem b, List.mem_cons]
    constructor
    · rintro (rfl | hb)
      · exact .inl rfl
      · exact .inr hb
    · rintro (heq | hb)
      · exact .inl (ixAddr_injective heq)
      · exact .inr hb

theorem rbtree_set_lookup_spec {S : List _root_.Address}
    {x_key x_tree r : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
    {a : Address64}
    (hk : RepAddress64Ref addrTy h a x_key)
    (hs : RepAddrSet h S x_tree)
    (ev : ObsFn W (Instance.mk "RBTreeMap::rbtree_map_lookup_or_default" [.field]).symbol
      [x_key, x_tree, .field 0] h r h' calls) :
    r = .field (if ixAddr a ∈ S then 1 else 0) ∧ h' = h := by
  obtain ⟨es, hbst, hval, hmem⟩ := hs
  obtain ⟨rfl, rfl⟩ := rbtree_map_lookup_or_default_spec hk hbst ev
  by_cases hin : ixAddr a ∈ S
  · rw [ite_eq_left hin]
    obtain ⟨v, hv⟩ := (hmem a).mpr hin
    have hv1 : v = .field 1 := hval (a, v) hv
    subst hv1
    exact ⟨lookupEntries_eq_of_mem hbst.2 hv, rfl⟩
  · rw [ite_eq_right hin]
    have hno : ∀ v, (a, v) ∉ es := fun v hv => hin ((hmem a).mp ⟨v, hv⟩)
    exact ⟨lookupEntries_eq_dflt_of_not_mem hno, rfl⟩

end IxVM.Refinement.Claim
