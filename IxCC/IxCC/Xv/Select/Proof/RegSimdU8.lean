import IxCC.Xv.Select.RegSimdU8
import IxCC.Xv.Select.Proof.RegSimdCommon
import IxCC.Xv.Validate.Proof.Diagram
import IxCC.Xv.Validate.Proof.Fuel

/-!
# Soundness of Certified 16-Lane `u8` SSE2 SLP Vectorization (`Xv.Select.Proof.RegSimdU8`)

Proves:
1. 16-byte `Row16` / `Vec128` / `Memory` & `LaneDagU8` byte algebra (`vecByte_bin_apply`,
   `vecByte_read128`, `write128_bytes_in`, `vecMovMask8_vecEq8_eq_0xffff`, `mkBin_spec`,
   `isXorOrAll16_spec`).
2. `LayoutU8` invariants, wraparound non-overlap arithmetic (`dstSrcDisjointU8_of_guard`),
   and guard execution (`guardInstsU8_exec`, `guardTermU8_exec`).
3. Scalar `u8` instruction inversions & symbolic scalar/vector validation soundness
   (`validateU8Slice_sound`, `validateEq16Slice_sound`).
4. Whole-function & whole-program lockstep simulation (`optFunc_spec`,
   `optProgram_eval_eq`, `optProgram_sim` with `Sem.Sim Eq id`).
-/

set_option autoImplicit false

namespace IxCC.Xv.Select.Proof.RegSimdU8

open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.X86 (Width Memory Vec128 XMM)
open IxCC.X86.Table (vecByte vecAdd8 vecSub8 vecEq8 vecMovMask8 vecShuf32 pack16Bytes)
open IxCC.Xv
open IxCC.Xv.Select
open IxCC.Xv.Select.Proof
open IxCC.Xv.Select.Proof.RegSimd
open IxCC.Xv.Select.Proof.RegSimdMulti
open IxCC.Xv.Select.RegSimd hiding hasCandidate optFunc optProgram
open IxCC.Xv.Select.RegSimdMulti hiding hasCandidate optFunc optProgram
open IxCC.Xv.Select.RegSimdU8

/-! ## 1. `Row16`, `Vec128`, 16-byte memory & `LaneDagU8` byte algebra -/

theorem Row16.get_ofFn {α : Type} (f : Fin 16 → α) (i : Fin 16) :
    (Row16.ofFn f).get i = f i := by
  simp [Row16.ofFn, Row16.get]

theorem Row16.get_replicate {α : Type} (x : α) (i : Fin 16) :
    (Row16.replicate x).get i = x := by
  simp [Row16.replicate, Row16.get]

theorem Row16.get_set {α : Type} (r : Row16 α) (i j : Fin 16) (v : α) :
    (r.set i v).get j = if j = i then v else r.get j := by
  simp only [Row16.set, Row16.get]
  by_cases h : j = i
  · subst h; simp
  · have hne : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
    simp only [h, ↓reduceIte]
    exact Array.getElem_set_ne (by rw [r.hsz]; exact i.isLt) (by rw [r.hsz]; exact j.isLt) hne

private theorem array_get_set!_self {α : Type} [Inhabited α] (xs : Array α) (i : Nat) (v : α)
    (hi : i < xs.size) : (xs.set! i v)[i]'(by simp [hi]) = v := by
  simp [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self]

private theorem array_get_set!_ne {α : Type} [Inhabited α] (xs : Array α) (i j : Nat) (v : α)
    (hj : j < xs.size) (hne : i ≠ j) : (xs.set! i v)[j]'(by simp [hj]) = xs[j]'hj := by
  simp only [Array.set!_eq_setIfInBounds]
  exact Array.getElem_setIfInBounds_ne (by simp [hj]) hne

theorem Row16.allBool_iff (r : Row16 Bool) :
    r.allBool = true ↔ ∀ i : Fin 16, r.get i = true := by
  simp [Row16.allBool, List.all_eq_true, List.mem_finRange]

theorem Row16.anyBool_iff (r : Row16 Bool) :
    r.anyBool = true ↔ ∃ i : Fin 16, r.get i = true := by
  simp [Row16.anyBool, List.any_eq_true, List.mem_finRange]

theorem Row16.beq_iff {α : Type} [BEq α] [LawfulBEq α] (a b : Row16 α) :
    (a == b) = true ↔ ∀ i : Fin 16, a.get i = b.get i := by
  change a.beq b = true ↔ _
  simp [Row16.beq, List.all_eq_true, List.mem_finRange]

theorem u8_eq_of_testBit {a b : UInt8} (h : ∀ k < 8, a.toNat.testBit k = b.toNat.testBit k) : a = b := by
  apply u8_eq
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · exact h k hk
  · have ha : a.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u8_lt a) (Nat.pow_le_pow_right (by omega) (by omega)))
    have hb : b.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u8_lt b) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [ha, hb]

theorem vec128_eq_of_vecByte {u v : Vec128}
    (h : ∀ i : Fin 16, vecByte u i.val = vecByte v i.val) : u = v := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 128
  · have hdiv : k / 8 < 16 := by omega
    have hrem : k % 8 < 8 := Nat.mod_lt k (by decide)
    have hmul : k % 8 + 8 * (k / 8) = k := by omega
    have hu := congrArg (fun x : UInt8 => x.toNat.testBit (k % 8)) (h ⟨k / 8, hdiv⟩)
    simp only [vecByte, UInt8.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hu
    change ((u.toNat / 2 ^ (8 * (k / 8))) % 2 ^ 8).testBit (k % 8) =
      ((v.toNat / 2 ^ (8 * (k / 8))) % 2 ^ 8).testBit (k % 8) at hu
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at hu
    simp only [hrem, decide_true, Bool.true_and, hmul] at hu
    exact hu
  · have hu : u.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    have hv : v.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hu, hv]

private theorem pack16_go_div (f : Nat → UInt8) :
    ∀ (k acc : Nat) (i : Nat), i < k →
      (pack16Bytes.go f k acc / 2 ^ (8 * i)) % 256 = (f i).toNat
  | 0, _, _, hi => by omega
  | k + 1, acc, i, hi => by
      unfold pack16Bytes.go
      have hfk : (f k).toNat < 256 := u8_lt (f k)
      by_cases hlt : i < k
      · exact pack16_go_div f k (acc * 256 + (f k).toNat) i hlt
      · have heq : i = k := by omega
        subst heq
        have hstep : ∀ (m : Nat) (x : Nat),
            (pack16Bytes.go f m x / 2 ^ (8 * m)) = x := by
          intro m; induction m with
          | zero => intro x; simp [pack16Bytes.go]
          | succ m ih =>
              intro x
              unfold pack16Bytes.go
              have hfm : (f m).toNat < 256 := u8_lt (f m)
              have hpow : 2 ^ (8 * (m + 1)) = 2 ^ (8 * m) * 256 := by
                rw [Nat.mul_add, Nat.pow_add]
              rw [hpow, ← Nat.div_div_eq_div_mul, ih]
              omega
        rw [hstep i (acc * 256 + (f i).toNat)]
        omega

private theorem pack16_go_lt (f : Nat → UInt8) :
    ∀ (k acc : Nat), pack16Bytes.go f k acc < (acc + 1) * 2 ^ (8 * k)
  | 0, acc => by simp [pack16Bytes.go]
  | k + 1, acc => by
      unfold pack16Bytes.go
      have hfk : (f k).toNat < 256 := u8_lt (f k)
      have ih := pack16_go_lt f k (acc * 256 + (f k).toNat)
      have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
        rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
      rw [hpow]
      have hle : acc * 256 + (f k).toNat + 1 ≤ (acc + 1) * 256 := by omega
      have hmul := Nat.mul_le_mul_right (2 ^ (8 * k)) hle
      rw [Nat.mul_assoc] at hmul
      omega

theorem vecByte_pack16Bytes (f : Nat → UInt8) (i : Fin 16) :
    vecByte (pack16Bytes f) i.val = f i.val := by
  apply u8_eq
  unfold vecByte pack16Bytes
  rw [UInt8.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have hlt : pack16Bytes.go f 16 0 < 2 ^ 128 := by
    simpa using pack16_go_lt f 16 0
  rw [Nat.mod_eq_of_lt hlt]
  exact pack16_go_div f 16 0 i.val i.isLt

theorem vecByte_zero (i : Fin 16) : vecByte 0 i.val = 0 := by
  apply u8_eq
  simp [vecByte]

theorem vecByte_xor (a b : Vec128) (i : Fin 16) :
    vecByte (a ^^^ b) i.val = vecByte a i.val ^^^ vecByte b i.val := by
  apply u8_eq_of_testBit; intro k hk
  simp only [vecByte, UInt8.toNat_xor, UInt8.toNat_ofNat', BitVec.toNat_ushiftRight,
    BitVec.toNat_xor, Nat.shiftRight_eq_div_pow, Nat.testBit_xor]
  change ((a.toNat ^^^ b.toNat) / 2 ^ (8 * i.val) % 2 ^ 8).testBit k =
    ((a.toNat / 2 ^ (8 * i.val) % 2 ^ 8).testBit k ^^ (b.toNat / 2 ^ (8 * i.val) % 2 ^ 8).testBit k)
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor]
  simp [hk]

theorem vecByte_or (a b : Vec128) (i : Fin 16) :
    vecByte (a ||| b) i.val = vecByte a i.val ||| vecByte b i.val := by
  apply u8_eq_of_testBit; intro k hk
  simp only [vecByte, UInt8.toNat_or, UInt8.toNat_ofNat', BitVec.toNat_ushiftRight,
    BitVec.toNat_or, Nat.shiftRight_eq_div_pow, Nat.testBit_or]
  change ((a.toNat ||| b.toNat) / 2 ^ (8 * i.val) % 2 ^ 8).testBit k =
    ((a.toNat / 2 ^ (8 * i.val) % 2 ^ 8).testBit k || (b.toNat / 2 ^ (8 * i.val) % 2 ^ 8).testBit k)
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or]
  simp [hk]

theorem vecByte_and (a b : Vec128) (i : Fin 16) :
    vecByte (a &&& b) i.val = vecByte a i.val &&& vecByte b i.val := by
  apply u8_eq_of_testBit; intro k hk
  simp only [vecByte, UInt8.toNat_and, UInt8.toNat_ofNat', BitVec.toNat_ushiftRight,
    BitVec.toNat_and, Nat.shiftRight_eq_div_pow, Nat.testBit_and]
  change ((a.toNat &&& b.toNat) / 2 ^ (8 * i.val) % 2 ^ 8).testBit k =
    ((a.toNat / 2 ^ (8 * i.val) % 2 ^ 8).testBit k && (b.toNat / 2 ^ (8 * i.val) % 2 ^ 8).testBit k)
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and]
  simp [hk]

private theorem vecAdd8_eq_pack (a b : Vec128) :
    vecAdd8 a b = pack16Bytes fun k => vecByte a k + vecByte b k := by
  have hgo : ∀ k acc, vecAdd8.go a b k acc = pack16Bytes.go (fun j => vecByte a j + vecByte b j) k acc := by
    intro k; induction k with
    | zero => intro acc; rfl
    | succ k ih => intro acc; exact ih _
  simp [vecAdd8, pack16Bytes, hgo]

private theorem vecSub8_eq_pack (a b : Vec128) :
    vecSub8 a b = pack16Bytes fun k => vecByte a k - vecByte b k := by
  have hgo : ∀ k acc, vecSub8.go a b k acc = pack16Bytes.go (fun j => vecByte a j - vecByte b j) k acc := by
    intro k; induction k with
    | zero => intro acc; rfl
    | succ k ih => intro acc; exact ih _
  simp [vecSub8, pack16Bytes, hgo]

private theorem vecEq8_eq_pack (a b : Vec128) :
    vecEq8 a b = pack16Bytes fun k => if vecByte a k == vecByte b k then 0xff else 0x00 := by
  have hgo : ∀ k acc,
      vecEq8.go a b k acc =
        pack16Bytes.go (fun j => if vecByte a j == vecByte b j then 0xff else 0x00) k acc := by
    intro k; induction k with
    | zero => intro acc; rfl
    | succ k ih =>
        intro acc
        unfold vecEq8.go pack16Bytes.go
        cases vecByte a k == vecByte b k <;> exact ih _
  simp [vecEq8, pack16Bytes, hgo]

theorem vecByte_bin_apply {op : X86.VecBinOp} {bop : U8BinOp}
    (hop : U8BinOp.ofVecBinOp? op = some bop) (a b : Vec128) (i : Fin 16) :
    vecByte (op.apply a b) i.val = bop.eval (vecByte a i.val) (vecByte b i.val) := by
  cases op <;> simp only [U8BinOp.ofVecBinOp?, Option.some.injEq, reduceCtorEq] at hop
  all_goals subst hop
  · exact vecByte_xor a b i
  · exact vecByte_or a b i
  · exact vecByte_and a b i
  · change vecByte (vecAdd8 a b) i.val = _
    rw [vecAdd8_eq_pack, vecByte_pack16Bytes]; rfl
  · change vecByte (vecSub8 a b) i.val = _
    rw [vecSub8_eq_pack, vecByte_pack16Bytes]; rfl
  · change vecByte (vecEq8 a b) i.val = _
    rw [vecEq8_eq_pack, vecByte_pack16Bytes]; rfl

theorem vecByte_splat4_vmovd (b : UInt8) (i : Fin 16) :
    vecByte (BitVec.ofNat 128 (splat4Word b &&& 0xffffffff).toNat) i.val =
      if i.val < 4 then b else 0 := by
  have hb : b.toNat < 2 ^ 8 := u8_lt b
  apply u8_eq_of_testBit; intro k hk
  simp only [vecByte, UInt8.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  have hlt128 : (splat4Word b &&& 0xffffffff).toNat < 2 ^ 128 :=
    Nat.lt_trans (u64_lt _) (by decide)
  rw [Nat.mod_eq_of_lt hlt128]
  change ((splat4Word b &&& 0xffffffff).toNat / 2 ^ (8 * i.val) % 2 ^ 8).testBit k = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp only [hk, decide_true, Bool.true_and]
  have hm : (0xffffffff : Word).toNat = 2 ^ 32 - 1 := by decide
  simp only [splat4Word, UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt8.toNat_toUInt64, hm, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  have hsh : ∀ m : Nat, m < 64 →
      (b.toNat <<< m % 2 ^ 64).testBit (k + 8 * i.val) =
        if m ≤ k + 8 * i.val ∧ k + 8 * i.val < 64 then b.toNat.testBit (k + 8 * i.val - m) else false := by
    intro m _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases h64 : k + 8 * i.val < 64
    · by_cases hge : m ≤ k + 8 * i.val <;> simp [h64, hge]
    · simp [h64]
  have hzero : ∀ n : Nat, 8 ≤ n → b.toNat.testBit n = false := fun n hn =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) hn))
  rw [show (8 : Word).toNat % 64 = 8 by decide,
      show (16 : Word).toNat % 64 = 16 by decide,
      show (24 : Word).toNat % 64 = 24 by decide]
  rw [hsh 8 (by decide), hsh 16 (by decide), hsh 24 (by decide)]
  by_cases hi4 : i.val < 4
  · simp only [hi4, ↓reduceIte, show k + 8 * i.val < 32 by omega, decide_true, Bool.and_true]
    have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases hcases with hv | hv | hv | hv <;> rw [hv]
    · simp [show ¬ 8 ≤ k by omega, show ¬ 16 ≤ k by omega, show ¬ 24 ≤ k by omega]
    · simp only [Nat.mul_one, show k + 8 < 64 by omega, show 8 ≤ k + 8 by omega,
        show ¬ 16 ≤ k + 8 by omega, show ¬ 24 ≤ k + 8 by omega, and_self, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [hzero (k + 8) (by omega)]; simp
    · simp only [show k + 8 * 2 < 64 by omega, show 8 ≤ k + 8 * 2 by omega,
        show 16 ≤ k + 8 * 2 by omega, show ¬ 24 ≤ k + 8 * 2 by omega, and_self, ↓reduceIte,
        show k + 8 * 2 - 16 = k by omega]
      rw [hzero (k + 8 * 2) (by omega), hzero (k + 8 * 2 - 8) (by omega)]; simp
    · simp only [show k + 8 * 3 < 64 by omega, show 8 ≤ k + 8 * 3 by omega,
        show 16 ≤ k + 8 * 3 by omega, show 24 ≤ k + 8 * 3 by omega, and_self, ↓reduceIte,
        show k + 8 * 3 - 24 = k by omega]
      rw [hzero (k + 8 * 3) (by omega), hzero (k + 8 * 3 - 8) (by omega), hzero (k + 8 * 3 - 16) (by omega)]
      simp
  · simp [hi4, show ¬ k + 8 * i.val < 32 by omega]

theorem vecByte_vpshufd_zero (v : Vec128) (i : Fin 16) :
    vecByte (vecShuf32 v (X86.signExtend8 0)) i.val = vecByte v (i.val % 4) := by
  have h0 : X86.signExtend8 0 = 0 := by decide
  rw [h0]
  unfold vecShuf32
  have hz8 : (0 : Word).toUInt8.toNat = 0 := by decide
  simp only [hz8, Nat.zero_mod, Nat.zero_div]
  apply u8_eq_of_testBit; intro k hk
  simp only [vecByte, UInt8.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change ((X86.Table.pack4U32 (X86.Table.vecLane32 v 0) (X86.Table.vecLane32 v 0)
    (X86.Table.vecLane32 v 0) (X86.Table.vecLane32 v 0)).toNat / 2 ^ (8 * i.val) % 2 ^ 8).testBit k =
    (v.toNat / 2 ^ (8 * (i.val % 4)) % 2 ^ 8).testBit k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  simp only [hk, decide_true, Bool.true_and]
  have hlt128 : k + 8 * i.val < 128 := by omega
  rw [testBit_pack4U32 _ _ _ _ hlt128]
  have hrow : (Row4.mk (X86.Table.vecLane32 v 0) (X86.Table.vecLane32 v 0)
      (X86.Table.vecLane32 v 0) (X86.Table.vecLane32 v 0)).get ⟨(k + 8 * i.val) / 32, by omega⟩ =
      X86.Table.vecLane32 v 0 := by
    have hq : (k + 8 * i.val) / 32 = 0 ∨ (k + 8 * i.val) / 32 = 1 ∨
        (k + 8 * i.val) / 32 = 2 ∨ (k + 8 * i.val) / 32 = 3 := by omega
    rcases hq with hq | hq | hq | hq <;> simp [Row4.get, hq]
  rw [hrow]
  simp only [X86.Table.vecLane32, UInt32.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.mul_zero,
    Nat.shiftRight_zero]
  change (v.toNat % 2 ^ 32).testBit ((k + 8 * i.val) % 32) = _
  rw [Nat.testBit_mod_two_pow]
  have heq : (k + 8 * i.val) % 32 = k + 8 * (i.val % 4) := by omega
  simp [heq, show k + 8 * (i.val % 4) < 32 by omega]

private theorem vecMovMask8_go_spec (v : Vec128) :
    ∀ (k acc : Nat),
      (vecMovMask8.go v k acc = (acc + 1) * 2 ^ k - 1 ↔
        ∀ j < k, ((vecByte v j &&& 0x80) != 0) = true) := by
  have hgoBound : ∀ m x, x * 2 ^ m ≤ vecMovMask8.go v m x ∧
      vecMovMask8.go v m x ≤ (x + 1) * 2 ^ m - 1 := by
    intro m; induction m with
    | zero => intro x; simp [vecMovMask8.go]
    | succ m ihm =>
        intro x
        unfold vecMovMask8.go
        have hstep := ihm (x * 2 + if (vecByte v m &&& 0x80) != 0 then 1 else 0)
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
        have h1 : x * (2 * 2 ^ m) = (x * 2) * 2 ^ m := by ac_rfl
        have h2 : (x + 1) * (2 * 2 ^ m) = (x * 2 + 2) * 2 ^ m := by
          rw [← Nat.mul_assoc]; congr 1; omega
        have h3 : (x * 2 + 1) * 2 ^ m = (x * 2) * 2 ^ m + 2 ^ m := by rw [Nat.add_mul, Nat.one_mul]
        have h4 : (x * 2 + 2) * 2 ^ m = (x * 2 + 1) * 2 ^ m + 2 ^ m := by
          rw [show x * 2 + 2 = (x * 2 + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        rw [hpow, h1, h2]
        by_cases hc : ((vecByte v m &&& 0x80) != 0) = true
        · simp only [hc, ↓reduceIte] at hstep ⊢
          have hstep' : (x * 2 + 1) * 2 ^ m ≤ vecMovMask8.go v m (x * 2 + 1) ∧
              vecMovMask8.go v m (x * 2 + 1) ≤ (x * 2 + 2) * 2 ^ m - 1 := by
            simpa [show x * 2 + 1 + 1 = x * 2 + 2 by omega] using hstep
          omega
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hstep ⊢
          omega
  intro k; induction k with
  | zero => intro acc; simp [vecMovMask8.go]
  | succ k ih =>
      intro acc
      unfold vecMovMask8.go
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have h2 : (acc + 1) * (2 * 2 ^ k) = (acc * 2 + 1 + 1) * 2 ^ k := by
        rw [← Nat.mul_assoc]; congr 1; omega
      by_cases hk : ((vecByte v k &&& 0x80) != 0) = true
      · simp only [hk, ↓reduceIte]
        have h1 := ih (acc * 2 + 1)
        rw [hpow, h2]
        constructor
        · intro heq j hj
          by_cases hj' : j = k
          · subst hj'; exact hk
          · exact h1.1 heq j (by omega)
        · intro hall
          exact h1.2 fun j hj => hall j (by omega)
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hb := hgoBound k (acc * 2)
        have h3 : (acc * 2 + 1 + 1) * 2 ^ k = (acc * 2 + 1) * 2 ^ k + 2 ^ k := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hpow, h2, h3]
        have hpos2 : 0 < (acc * 2 + 1) * 2 ^ k := Nat.mul_pos (by omega) hpos
        constructor
        · intro heq; omega
        · intro hall
          exact absurd (hall k (by omega)) hk

theorem vecMovMask8_vecEq8_eq_0xffff (a b : Vec128) :
    (Width.w32.truncate (vecMovMask8 (vecEq8 a b)) == 0xffff) =
      decide (∀ i : Fin 16, vecByte a i.val = vecByte b i.val) := by
  have hbound : vecMovMask8.go (vecEq8 a b) 16 0 < 2 ^ 16 := by
    have hgo : ∀ m x, vecMovMask8.go (vecEq8 a b) m x < (x + 1) * 2 ^ m := by
      intro m; induction m with
      | zero => intro x; simp [vecMovMask8.go]
      | succ m ih =>
          intro x; unfold vecMovMask8.go
          have h1 := ih (x * 2 + if (vecByte (vecEq8 a b) m &&& 0x80) != 0 then 1 else 0)
          have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
          have h2 : (x + 1) * (2 * 2 ^ m) = (x * 2 + 2) * 2 ^ m := by
            rw [← Nat.mul_assoc]; congr 1; omega
          have h3 : (x * 2 + 2) * 2 ^ m = (x * 2 + 1) * 2 ^ m + 2 ^ m := by
            rw [show x * 2 + 2 = (x * 2 + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
          rw [hpow, h2]
          by_cases hc : ((vecByte (vecEq8 a b) m &&& 0x80) != 0) = true
          · simp only [hc, ↓reduceIte] at h1 ⊢
            have h1' : vecMovMask8.go (vecEq8 a b) m (x * 2 + 1) < (x * 2 + 2) * 2 ^ m := by
              simpa [show x * 2 + 1 + 1 = x * 2 + 2 by omega] using h1
            exact h1'
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 ⊢
            omega
    simpa using hgo 16 0
  have htr : Width.w32.truncate (vecMovMask8 (vecEq8 a b)) = vecMovMask8 (vecEq8 a b) := by
    apply u64_eq
    simp only [Width.truncate, Width.mask, vecMovMask8, UInt64.toNat_and, UInt64.toNat_ofNat']
    rw [show (0xffffffff : Word).toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [htr]
  have hiff : vecMovMask8 (vecEq8 a b) = 0xffff ↔ ∀ i : Fin 16, vecByte a i.val = vecByte b i.val := by
    constructor
    · intro h i
      have htoNat := congrArg UInt64.toNat h
      simp only [vecMovMask8, UInt64.toNat_ofNat'] at htoNat
      rw [Nat.mod_eq_of_lt (by omega)] at htoNat
      have hall := (vecMovMask8_go_spec (vecEq8 a b) 16 0).1 (by simpa using htoNat) i.val i.isLt
      rw [vecEq8_eq_pack, vecByte_pack16Bytes _ i] at hall
      by_cases he : vecByte a i.val == vecByte b i.val
      · exact beq_iff_eq.1 he
      · simp [he] at hall
    · intro hall
      apply u64_eq
      simp only [vecMovMask8, UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega)]
      have h16 : vecMovMask8.go (vecEq8 a b) 16 0 = (0 + 1) * 2 ^ 16 - 1 :=
        (vecMovMask8_go_spec (vecEq8 a b) 16 0).2 fun j hj => by
          have := hall ⟨j, hj⟩
          rw [vecEq8_eq_pack, vecByte_pack16Bytes _ ⟨j, hj⟩]
          simp only [this, beq_self_eq_true, ↓reduceIte]
          decide
      simpa using h16
  by_cases h : ∀ i : Fin 16, vecByte a i.val = vecByte b i.val
  · simp [h, hiff.2 h]
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq; exact h (hiff.1 heq)

/-! ### 16-byte & 1-byte `Memory` lemmas -/

theorem rangeAllowed_16_of_16x1 {P : Word → Bool} {a : Word}
    (h : ∀ i : Fin 16, P (a + UInt64.ofNat i.val) = true) :
    Memory.rangeAllowed P a 16 = true :=
  rangeAllowed_iff.2 fun i hi => h ⟨i, hi⟩

theorem read_w8_iff {mem : Memory} {a v : Word} :
    mem.read? .w8 a = .ok v ↔
      mem.readable a = true ∧ v = (mem.bytes a).toUInt64 := by
  have hrng : Memory.rangeAllowed mem.readable a Width.w8.bytes = mem.readable a := by
    simp [Memory.rangeAllowed, Width.bytes]
  have hrd : mem.read .w8 a = (mem.bytes a).toUInt64 := by
    simp [Memory.read, Memory.readLittle, Width.bytes]
  unfold Memory.read?
  rw [hrng, hrd]
  cases hr : mem.readable a <;> simp [eq_comm]

theorem write_w8_iff {mem mem' : Memory} {a v : Word} :
    mem.write? .w8 a v = .ok mem' ↔
      mem.writable a = true ∧ mem' = mem.writeByte a v.toUInt8 := by
  have hrng : Memory.rangeAllowed mem.writable a Width.w8.bytes = mem.writable a := by
    simp [Memory.rangeAllowed, Width.bytes]
  have hwr : mem.write .w8 a v = mem.writeByte a v.toUInt8 := by
    simp [Memory.write, Memory.writeLittle, Width.bytes]
  unfold Memory.write?
  rw [hrng, hwr]
  cases hw : mem.writable a <;> simp [eq_comm]

theorem vecByte_read128 (mem : Memory) (a : Word) (i : Fin 16) :
    vecByte (mem.read128 a) i.val = mem.bytes (a + UInt64.ofNat i.val) := by
  have h128 : (mem.read128 a).toNat = (mem.read64 a).toNat + (mem.read64 (a + 8)).toNat * 2 ^ 64 := by
    simp only [Memory.read128, X86.Vec128.ofWords, BitVec.toNat_ofNat]
    have hlo := u64_lt (mem.read64 a); have hhi := u64_lt (mem.read64 (a + 8))
    exact Nat.mod_eq_of_lt (by omega)
  have hlo := u64_lt (mem.read64 a); have hhi := u64_lt (mem.read64 (a + 8))
  apply u8_eq
  unfold vecByte
  rw [UInt8.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h128]
  by_cases h8 : i.val < 8
  · have hb := readLittle_byte mem a 8 (by omega) i.val h8
    have hpow : 2 ^ 64 = 2 ^ (64 - 8 * i.val) * 2 ^ (8 * i.val) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hmul256 : 2 ^ (64 - 8 * i.val) = 2 ^ (56 - 8 * i.val) * 256 := by
      have : 64 - 8 * i.val = (56 - 8 * i.val) + 8 := by omega
      rw [this, Nat.pow_add]
    have hdiv : ((mem.read64 a).toNat + (mem.read64 (a + 8)).toNat * 2 ^ 64) / 2 ^ (8 * i.val) =
        (mem.read64 a).toNat / 2 ^ (8 * i.val) + (mem.read64 (a + 8)).toNat * 2 ^ (64 - 8 * i.val) := by
      rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    rw [hdiv, hmul256, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    simpa [Memory.read64, Memory.read, Width.bytes] using hb
  · have hi' : i.val - 8 < 8 := by omega
    have hb := readLittle_byte mem (a + 8) 8 (by omega) (i.val - 8) hi'
    have haddr : a + 8 + UInt64.ofNat (i.val - 8) = a + UInt64.ofNat i.val := by
      rw [UInt64.add_assoc, show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_add]
      congr 2; omega
    rw [haddr] at hb
    have hpow : 2 ^ (8 * i.val) = 2 ^ 64 * 2 ^ (8 * (i.val - 8)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv64 : ((mem.read64 a).toNat + (mem.read64 (a + 8)).toNat * 2 ^ 64) / 2 ^ 64 =
        (mem.read64 (a + 8)).toNat := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hdiv64]
    simpa [Memory.read64, Memory.read, Width.bytes] using hb

theorem write128_bytes_in (mem : Memory) (a : Word) (v : Vec128) (i : Fin 16) :
    (mem.write128 a v).bytes (a + UInt64.ofNat i.val) = vecByte v i.val := by
  simp only [Memory.write128, Memory.write64, Memory.write, Width.bytes]
  by_cases h8 : i.val < 8
  · have hnotHi : ∀ j < 8, a + UInt64.ofNat i.val ≠ a + 8 + UInt64.ofNat j := by
      intro j hj heq
      have h1 : a + 8 + UInt64.ofNat j = a + UInt64.ofNat (8 + j) := by
        rw [UInt64.add_assoc, show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_add]
      rw [h1] at heq
      have ht := congrArg UInt64.toNat heq
      rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at ht
      have := u64_lt a; omega
    rw [writeLittle_bytes_other _ _ _ 8 hnotHi, writeLittle_bytes_in mem a v.lo (by omega) h8]
    apply u8_eq_of_testBit; intro k hk
    simp only [X86.Vec128.lo, vecByte, UInt64.toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      UInt8.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hshift : 8 * i.val % 64 = 8 * i.val := by omega
    rw [Nat.mod_eq_of_lt (by omega : 8 * i.val < 2 ^ 64), hshift]
    change ((v.toNat % 2 ^ 64) / 2 ^ (8 * i.val) % 2 ^ 8).testBit k =
      (v.toNat / 2 ^ (8 * i.val) % 2 ^ 8).testBit k
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
      Nat.testBit_mod_two_pow]
    simp [hk, show k + 8 * i.val < 64 by omega]
  · have hi' : i.val - 8 < 8 := by omega
    have haddr : a + UInt64.ofNat i.val = a + 8 + UInt64.ofNat (i.val - 8) := by
      rw [UInt64.add_assoc, show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_add]
      congr 2; omega
    rw [haddr, writeLittle_bytes_in _ (a + 8) v.hi (by omega) hi']
    apply u8_eq
    simp only [X86.Vec128.hi, vecByte, UInt64.toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      UInt8.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hshift : 8 * (i.val - 8) % 64 = 8 * (i.val - 8) := by omega
    rw [Nat.mod_eq_of_lt (by omega : 8 * (i.val - 8) < 2 ^ 64), hshift]
    have hhiLt : v.toNat / 2 ^ 64 < 2 ^ 64 := by
      have := v.isLt; exact Nat.div_lt_of_lt_mul (by simpa using this)
    rw [Nat.mod_eq_of_lt hhiLt, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    congr 2; congr 1; omega

/-! ### `LaneDagU8` evaluation & extension -/

def evalDagU8 (dag : LaneDagU8) (init : Nat → Fin 16 → UInt8) : Nat → UInt8 :=
  let rec go : Nat → Nat → UInt8
    | 0, _ => 0
    | fuel + 1, id =>
        match dag[id]? with
        | some (.row r l) => init r l
        | some (.const v) => v
        | some (.bin op a b) => op.eval (go fuel a) (go fuel b)
        | none => 0
  fun id => go (dag.size + 1) id

def DagWfU8 (dag : LaneDagU8) : Prop :=
  ∀ id, (h : id < dag.size) →
    match dag[id]'h with
    | .row _ _ | .const _ => True
    | .bin _ a b => a < id ∧ b < id

structure DagExtU8 (d1 d2 : LaneDagU8) : Prop where
  le : d1.size ≤ d2.size
  get : ∀ i (h : i < d1.size), d2[i]'(Nat.lt_of_lt_of_le h le) = d1[i]'h

theorem DagExtU8.refl (d : LaneDagU8) : DagExtU8 d d :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem DagExtU8.trans {d1 d2 d3 : LaneDagU8} (h12 : DagExtU8 d1 d2) (h23 : DagExtU8 d2 d3) :
    DagExtU8 d1 d3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun i hi => by
    rw [h23.2 i (Nat.lt_of_lt_of_le hi h12.1), h12.2 i hi]⟩

instance : LawfulBEq U8BinOp where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq LaneNodeU8 where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;>
      simp only [BEq.beq, instBEqLaneNodeU8.beq, Bool.and_eq_true, decide_eq_true_eq] at h
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · subst h; rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rename_i op1 a1 b1 op2 a2 b2
      obtain ⟨hop, ha, hb⟩ := h
      subst ha; subst hb
      cases op1 <;> cases op2 <;> first | rfl | exact absurd hop (by decide)
  rfl {a} := by
    cases a <;> simp [BEq.beq, instBEqLaneNodeU8.beq]
    exact beq_self_eq_true _

private theorem evalDagU8_go_indep {dag : LaneDagU8} (hwf : DagWfU8 dag)
    (init : Nat → Fin 16 → UInt8) :
    ∀ (id : Nat), id < dag.size → ∀ (f1 f2 : Nat), id < f1 → id < f2 →
      evalDagU8.go dag init f1 id = evalDagU8.go dag init f2 id := by
  intro id
  induction id using Nat.strongRecOn with
  | ind id ih =>
      intro hlt f1 f2 hf1 hf2
      cases f1 with
      | zero => omega
      | succ f1 =>
          cases f2 with
          | zero => omega
          | succ f2 =>
              unfold evalDagU8.go
              simp only [Array.getElem?_eq_getElem hlt]
              have hnd := hwf id hlt
              cases hd : dag[id]'hlt with
              | row r l => rfl
              | const v => rfl
              | bin op a b =>
                  rw [hd] at hnd
                  obtain ⟨ha, hb⟩ := hnd
                  dsimp only
                  rw [ih a ha (by omega) f1 f2 (by omega) (by omega),
                      ih b hb (by omega) f1 f2 (by omega) (by omega)]

theorem evalDagU8_eq_node {dag : LaneDagU8} (hwf : DagWfU8 dag)
    (init : Nat → Fin 16 → UInt8) {id : Nat} (hlt : id < dag.size) :
    evalDagU8 dag init id =
      match dag[id]'hlt with
      | .row r l => init r l
      | .const v => v
      | .bin op a b => op.eval (evalDagU8 dag init a) (evalDagU8 dag init b) := by
  have hnd := hwf id hlt
  have hstep : evalDagU8 dag init id =
      match dag[id]? with
      | some (.row r l) => init r l
      | some (.const v) => v
      | some (.bin op a b) => op.eval (evalDagU8.go dag init dag.size a) (evalDagU8.go dag init dag.size b)
      | none => 0 := rfl
  rw [hstep, Array.getElem?_eq_getElem hlt]
  cases hd : dag[id]'hlt with
  | row r l => rfl
  | const v => rfl
  | bin op a b =>
      rw [hd] at hnd
      obtain ⟨ha, hb⟩ := hnd
      dsimp only
      unfold evalDagU8
      rw [evalDagU8_go_indep hwf init a (by omega) dag.size (dag.size + 1) (by omega) (by omega),
          evalDagU8_go_indep hwf init b (by omega) dag.size (dag.size + 1) (by omega) (by omega)]

theorem evalDagU8_ext {d1 d2 : LaneDagU8} (hwf1 : DagWfU8 d1) (hwf2 : DagWfU8 d2)
    (hext : DagExtU8 d1 d2) (init : Nat → Fin 16 → UInt8) :
    ∀ id, id < d1.size → evalDagU8 d2 init id = evalDagU8 d1 init id := by
  intro id
  induction id using Nat.strongRecOn with
  | ind id ih =>
      intro hlt
      have hlt2 : id < d2.size := Nat.lt_of_lt_of_le hlt hext.le
      rw [evalDagU8_eq_node hwf2 init hlt2, evalDagU8_eq_node hwf1 init hlt]
      rw [hext.get id hlt]
      have hnd := hwf1 id hlt
      cases hd : d1[id]'hlt with
      | row r l => rfl
      | const v => rfl
      | bin op a b =>
          rw [hd] at hnd
          obtain ⟨ha, hb⟩ := hnd
          dsimp only
          rw [ih a ha (by omega), ih b hb (by omega)]

private theorem array_findIdx?_spec {α : Type} {xs : Array α} {p : α → Bool} {id : Nat}
    (h : xs.findIdx? p = some id) : ∃ hlt : id < xs.size, p (xs[id]'hlt) = true := by
  have h1 := Array.findIdx?_eq_some_iff_findIdx_eq.1 h
  have hlt : xs.findIdx p < xs.size := h1.2 ▸ h1.1
  have hg := Array.findIdx_getElem (xs := xs) (p := p) (w := hlt)
  refine ⟨h1.1, ?_⟩
  simpa [h1.2] using hg

theorem intern_spec {dag : LaneDagU8} (hwf : DagWfU8 dag) (nd : LaneNodeU8)
    (hnd : match nd with | .row _ _ | .const _ => True | .bin _ a b => a < dag.size ∧ b < dag.size) :
    ∃ hlt : (dag.intern nd).1 < (dag.intern nd).2.size,
      DagWfU8 (dag.intern nd).2 ∧ DagExtU8 dag (dag.intern nd).2 ∧
      (dag.intern nd).2[(dag.intern nd).1]'hlt = nd := by
  unfold LaneDagU8.intern
  cases hf : dag.findIdx? (· == nd) with
  | some id =>
      obtain ⟨hlt, hp⟩ := array_findIdx?_spec hf
      exact ⟨hlt, hwf, DagExtU8.refl dag, beq_iff_eq.1 hp⟩
  | none =>
      refine ⟨by simp, ?_, ?_, by simp⟩
      · intro i hi
        simp only [Array.size_push] at hi
        by_cases hlt : i < dag.size
        · rw [Array.getElem_push_lt hlt]
          exact hwf i hlt
        · have heq : i = dag.size := by omega
          subst heq
          rw [Array.getElem_push_eq]
          exact hnd
      · exact ⟨by simp, fun i hi => Array.getElem_push_lt hi⟩

theorem mkRow_spec {dag : LaneDagU8} (hwf : DagWfU8 dag) (r : Nat) (l : Fin 16)
    (init : Nat → Fin 16 → UInt8) :
    (dag.mkRow r l).1 < (dag.mkRow r l).2.size ∧
    DagWfU8 (dag.mkRow r l).2 ∧
    DagExtU8 dag (dag.mkRow r l).2 ∧
    evalDagU8 (dag.mkRow r l).2 init (dag.mkRow r l).1 = init r l := by
  obtain ⟨hlt, hwf', hext, hget⟩ := intern_spec hwf (.row r l) trivial
  refine ⟨hlt, hwf', hext, ?_⟩
  unfold LaneDagU8.mkRow
  rw [evalDagU8_eq_node hwf' init hlt, hget]

theorem mkConst_spec {dag : LaneDagU8} (hwf : DagWfU8 dag) (v : UInt8)
    (init : Nat → Fin 16 → UInt8) :
    (dag.mkConst v).1 < (dag.mkConst v).2.size ∧
    DagWfU8 (dag.mkConst v).2 ∧
    DagExtU8 dag (dag.mkConst v).2 ∧
    evalDagU8 (dag.mkConst v).2 init (dag.mkConst v).1 = v := by
  obtain ⟨hlt, hwf', hext, hget⟩ := intern_spec hwf (.const v) trivial
  refine ⟨hlt, hwf', hext, ?_⟩
  unfold LaneDagU8.mkConst
  rw [evalDagU8_eq_node hwf' init hlt, hget]

theorem U8BinOp.eval_comm {op : U8BinOp} (hc : op.isComm = true) (a b : UInt8) :
    op.eval a b = op.eval b a := by
  cases op with
  | xor => exact UInt8.xor_comm a b
  | or => exact UInt8.or_comm a b
  | and => exact UInt8.and_comm a b
  | add => exact UInt8.add_comm a b
  | sub => simp [U8BinOp.isComm] at hc
  | eqMask =>
      simp only [U8BinOp.eval]
      by_cases h : a = b
      · subst h; simp
      · have h1 : (a == b) = false := beq_false_of_ne h
        have h2 : (b == a) = false := beq_false_of_ne (Ne.symm h)
        simp [h1, h2]

theorem sub_zero_eqMask_and_one (x y : UInt8) :
    (0 : UInt8) - ((if x == y then (0xff : UInt8) else 0x00) &&& 1) =
      if x == y then 0xff else 0x00 := by
  cases x == y <;> decide

theorem mkBin_spec {dag : LaneDagU8} (hwf : DagWfU8 dag) (op : U8BinOp) {a b : Nat}
    (ha : a < dag.size) (hb : b < dag.size) (init : Nat → Fin 16 → UInt8) :
    (dag.mkBin op a b).1 < (dag.mkBin op a b).2.size ∧
    DagWfU8 (dag.mkBin op a b).2 ∧
    DagExtU8 dag (dag.mkBin op a b).2 ∧
    evalDagU8 (dag.mkBin op a b).2 init (dag.mkBin op a b).1 =
      op.eval (evalDagU8 dag init a) (evalDagU8 dag init b) := by
  have hswap :
      let p := if op.isComm && b < a then (b, a) else (a, b)
      p.1 < dag.size ∧ p.2 < dag.size ∧
      op.eval (evalDagU8 dag init p.1) (evalDagU8 dag init p.2) =
        op.eval (evalDagU8 dag init a) (evalDagU8 dag init b) := by
    by_cases h : (op.isComm && decide (b < a)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [h.1, h.2, decide_true, Bool.and_self, ↓reduceIte]
      exact ⟨hb, ha, U8BinOp.eval_comm h.1 _ _⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ha, hb, trivial⟩
  have hinternBin : ∀ (op0 : U8BinOp) (x y : Nat), x < dag.size → y < dag.size →
      (dag.intern (.bin op0 x y)).1 < (dag.intern (.bin op0 x y)).2.size ∧
      DagWfU8 (dag.intern (.bin op0 x y)).2 ∧
      DagExtU8 dag (dag.intern (.bin op0 x y)).2 ∧
      evalDagU8 (dag.intern (.bin op0 x y)).2 init (dag.intern (.bin op0 x y)).1 =
        op0.eval (evalDagU8 dag init x) (evalDagU8 dag init y) := by
    intro op0 x y hx hy
    obtain ⟨hlt, hwf', hext, hget⟩ := intern_spec hwf (.bin op0 x y) ⟨hx, hy⟩
    refine ⟨hlt, hwf', hext, ?_⟩
    rw [evalDagU8_eq_node hwf' init hlt, hget]
    dsimp only
    rw [evalDagU8_ext hwf hwf' hext init x hx, evalDagU8_ext hwf hwf' hext init y hy]
  have hfoldEq : ∀ (p q : Nat), p < dag.size → q < dag.size →
      let res := if p == q then dag.mkConst 0xff else dag.intern (.bin .eqMask (min p q) (max p q))
      res.1 < res.2.size ∧ DagWfU8 res.2 ∧ DagExtU8 dag res.2 ∧
      evalDagU8 res.2 init res.1 = U8BinOp.eqMask.eval (evalDagU8 dag init p) (evalDagU8 dag init q) := by
    intro p q hp hq
    by_cases hpq : p = q
    · subst hpq
      simp only [beq_self_eq_true, ↓reduceIte]
      obtain ⟨hlt, hwf', hext, hev⟩ := mkConst_spec hwf 0xff init
      exact ⟨hlt, hwf', hext, by rw [hev]; simp [U8BinOp.eval]⟩
    · have hne : (p == q) = false := beq_false_of_ne hpq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hlt, hwf', hext, hev⟩ := hinternBin .eqMask (min p q) (max p q) (by omega) (by omega)
      refine ⟨hlt, hwf', hext, ?_⟩
      rw [hev]
      by_cases hle : p ≤ q
      · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]
      · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
        exact U8BinOp.eval_comm rfl _ _
  unfold LaneDagU8.mkBin
  dsimp only
  generalize hpDef : (if op.isComm && decide (b < a) then (b, a) else (a, b)) = pr at hswap ⊢
  obtain ⟨ha', hb', hevSwap⟩ := hswap
  cases op with
  | xor | or | and | add =>
      obtain ⟨hlt, hwf', hext, hev⟩ := hinternBin _ pr.1 pr.2 ha' hb'
      exact ⟨hlt, hwf', hext, hev.trans hevSwap⟩
  | eqMask =>
      by_cases heq : pr.1 = pr.2
      · rw [heq]; simp only [beq_self_eq_true, ↓reduceIte]
        obtain ⟨hlt, hwf', hext, hev⟩ := mkConst_spec hwf 0xff init
        refine ⟨hlt, hwf', hext, ?_⟩
        rw [hev, ← hevSwap, heq]; simp [U8BinOp.eval]
      · have hne : (pr.1 == pr.2) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hlt, hwf', hext, hev⟩ := hinternBin .eqMask pr.1 pr.2 ha' hb'
        exact ⟨hlt, hwf', hext, hev.trans hevSwap⟩
  | sub =>
      have hSubFall :
          (dag.intern (.bin .sub pr.1 pr.2)).1 < (dag.intern (.bin .sub pr.1 pr.2)).2.size ∧
          DagWfU8 (dag.intern (.bin .sub pr.1 pr.2)).2 ∧
          DagExtU8 dag (dag.intern (.bin .sub pr.1 pr.2)).2 ∧
          evalDagU8 (dag.intern (.bin .sub pr.1 pr.2)).2 init (dag.intern (.bin .sub pr.1 pr.2)).1 =
            U8BinOp.sub.eval (evalDagU8 dag init a) (evalDagU8 dag init b) := by
        obtain ⟨hlt, hwf', hext, hev⟩ := hinternBin .sub pr.1 pr.2 ha' hb'
        exact ⟨hlt, hwf', hext, hev.trans hevSwap⟩
      simp only [Array.getElem?_eq_getElem ha', Array.getElem?_eq_getElem hb']
      cases hda : dag[pr.1]'ha' with
      | const v0 =>
          by_cases hv0 : v0 = 0
          · subst hv0
            cases hdb : dag[pr.2]'hb' with
            | bin bop2 x y =>
                cases bop2 with
                | and =>
                    have hwfB := hwf pr.2 hb'
                    rw [hdb] at hwfB
                    obtain ⟨hx, hy⟩ := hwfB
                    have hx' : x < dag.size := by omega
                    have hy' : y < dag.size := by omega
                    simp only [Array.getElem?_eq_getElem hx', Array.getElem?_eq_getElem hy']
                    have hevA : evalDagU8 dag init pr.1 = 0 := by
                      rw [evalDagU8_eq_node hwf init ha', hda]
                    have hevB : evalDagU8 dag init pr.2 =
                        evalDagU8 dag init x &&& evalDagU8 dag init y := by
                      rw [evalDagU8_eq_node hwf init hb', hdb]; rfl
                    cases hdx : dag[x]'hx' with
                    | bin bop3 p q =>
                        cases bop3 with
                        | eqMask =>
                            cases hdy : dag[y]'hy' with
                            | const v1 =>
                                by_cases hv1 : v1 = 1
                                · subst hv1
                                  have hwfX := hwf x hx'
                                  rw [hdx] at hwfX
                                  obtain ⟨hp, hq⟩ := hwfX
                                  obtain ⟨hlt, hwf', hext, hev⟩ := hfoldEq p q (by omega) (by omega)
                                  simp only []
                                  refine ⟨hlt, hwf', hext, ?_⟩
                                  rw [hev, ← hevSwap, hevA, hevB]
                                  rw [evalDagU8_eq_node hwf init hx', hdx,
                                      evalDagU8_eq_node hwf init hy', hdy]
                                  exact (sub_zero_eqMask_and_one _ _).symm
                                · split
                                  · rename_i h1 h2; injection h2 with h2; injection h2 with h2; exact absurd h2 hv1
                                  · rename_i h1 h2; injection h1 with h1; cases h1
                                  · exact hSubFall
                            | _ => exact hSubFall
                        | _ => exact hSubFall
                    | const v1 =>
                        by_cases hv1 : v1 = 1
                        · subst hv1
                          cases hdy : dag[y]'hy' with
                          | bin bop3 p q =>
                              cases bop3 with
                              | eqMask =>
                                  have hwfY := hwf y hy'
                                  rw [hdy] at hwfY
                                  obtain ⟨hp, hq⟩ := hwfY
                                  obtain ⟨hlt, hwf', hext, hev⟩ := hfoldEq p q (by omega) (by omega)
                                  simp only []
                                  refine ⟨hlt, hwf', hext, ?_⟩
                                  rw [hev, ← hevSwap, hevA, hevB]
                                  rw [evalDagU8_eq_node hwf init hx', hdx,
                                      evalDagU8_eq_node hwf init hy', hdy]
                                  rw [UInt8.and_comm]
                                  exact (sub_zero_eqMask_and_one _ _).symm
                              | _ => exact hSubFall
                          | _ => exact hSubFall
                        · split
                          · rename_i h1 h2; injection h1 with h1; cases h1
                          · rename_i h1 h2; injection h1 with h1; injection h1 with h1; exact absurd h1 hv1
                          · exact hSubFall
                    | row _ _ => exact hSubFall
                | _ => exact hSubFall
            | _ => exact hSubFall
          · split
            · rename_i h1 h2; injection h1 with h1; injection h1 with h1; exact absurd h1 hv0
            · exact hSubFall
      | _ => exact hSubFall

theorem initDagU8_spec (numDst srcCount src2Count : Nat) (init : Nat → Fin 16 → UInt8) :
    let res := initDagU8 numDst srcCount src2Count
    let dag := res.1
    let dstRows := res.2.1
    let srcNodes := res.2.2.1
    let src2Nodes := res.2.2.2
    DagWfU8 dag ∧
    dstRows.size = numDst ∧
    srcNodes.size = srcCount ∧
    src2Nodes.size = src2Count ∧
    (∀ r < numDst, ∀ l : Fin 16,
      (dstRows[r]!).get l < dag.size ∧
      evalDagU8 dag init ((dstRows[r]!).get l) = init r l) ∧
    (∀ k < srcCount,
      srcNodes[k]! < dag.size ∧
      evalDagU8 dag init srcNodes[k]! = init (numDst + k) ⟨0, by decide⟩) ∧
    (∀ k < src2Count,
      src2Nodes[k]! < dag.size ∧
      evalDagU8 dag init src2Nodes[k]! = init (numDst + srcCount + k) ⟨0, by decide⟩) := by
  have hRowFold : ∀ (r : Nat) (dag : LaneDagU8), DagWfU8 dag →
      let p := (List.finRange 16).foldl (init := (dag, (#[] : Array Nat))) fun (d, acc) i =>
        let (nid, d') := LaneDagU8.mkRow d r i
        (d', acc.push nid)
      DagWfU8 p.1 ∧ DagExtU8 dag p.1 ∧ p.2.size = 16 ∧
      ∀ (i : Fin 16), p.2.getD i.val 0 < p.1.size ∧
        evalDagU8 p.1 init (p.2.getD i.val 0) = init r i := by
    intro r dag0 hwf0
    suffices ∀ (xs : List (Fin 16)) (d : LaneDagU8) (acc : Array Nat),
        DagWfU8 d →
        (∀ j (hj : j < acc.size), acc[j]'hj < d.size) →
        (∀ j (hj : j < acc.size) (f : Fin 16), f.val = j → evalDagU8 d init (acc[j]'hj) = init r f) →
        xs = (List.finRange 16).drop acc.size →
        let p := xs.foldl (init := (d, acc)) fun (d, acc) i =>
          let (nid, d') := LaneDagU8.mkRow d r i
          (d', acc.push nid)
        DagWfU8 p.1 ∧ DagExtU8 d p.1 ∧ p.2.size = acc.size + xs.length ∧
        ∀ (i : Fin 16), i.val < acc.size + xs.length →
          p.2.getD i.val 0 < p.1.size ∧ evalDagU8 p.1 init (p.2.getD i.val 0) = init r i by
      have h := this (List.finRange 16) dag0 #[] hwf0 (fun _ h => by simp at h)
        (fun _ h => by simp at h) (by simp)
      simpa using h
    intro xs; induction xs with
    | nil =>
        intro d acc hwf hlt hev _
        refine ⟨hwf, DagExtU8.refl d, by simp, fun i hi => ?_⟩
        have hi' : i.val < acc.size := by simpa using hi
        simp only [List.foldl_nil, Array.getD, hi', ↓reduceDIte]
        exact ⟨hlt i.val hi', hev i.val hi' i rfl⟩
    | cons x rest ih =>
        intro d acc hwf hlt hev hdrop
        have hszLt : acc.size < 16 := by
          have := congrArg List.length hdrop
          simp only [List.length_cons, List.length_drop, List.length_finRange] at this
          omega
        have hxVal : x.val = acc.size := by
          have hget : (x :: rest)[0]? = ((List.finRange 16).drop acc.size)[0]? := congrArg (·[0]?) hdrop
          simp [hszLt] at hget
          exact congrArg Fin.val hget
        have hdrop' : rest = (List.finRange 16).drop (acc.size + 1) := by
          have htl := congrArg List.tail hdrop
          simpa [List.tail_drop] using htl
        obtain ⟨hnlt, hwf1, hext1, hnev⟩ := mkRow_spec hwf r x init
        have hlt1 : ∀ j (hj : j < (acc.push (LaneDagU8.mkRow d r x).1).size),
            (acc.push (LaneDagU8.mkRow d r x).1)[j]'hj < (LaneDagU8.mkRow d r x).2.size := by
          intro j hj
          simp only [Array.size_push] at hj
          by_cases hja : j < acc.size
          · rw [Array.getElem_push_lt hja]; exact Nat.lt_of_lt_of_le (hlt j hja) hext1.le
          · have : j = acc.size := by omega
            subst this; rw [Array.getElem_push_eq]; exact hnlt
        have hev1 : ∀ j (hj : j < (acc.push (LaneDagU8.mkRow d r x).1).size) (f : Fin 16), f.val = j →
            evalDagU8 (LaneDagU8.mkRow d r x).2 init ((acc.push (LaneDagU8.mkRow d r x).1)[j]'hj) = init r f := by
          intro j hj f hf
          simp only [Array.size_push] at hj
          by_cases hja : j < acc.size
          · rw [Array.getElem_push_lt hja, evalDagU8_ext hwf hwf1 hext1 init _ (hlt j hja)]
            exact hev j hja f hf
          · have hjeq : j = acc.size := by omega
            subst hjeq
            have hfx : f = x := Fin.ext (hf.trans hxVal.symm)
            subst hfx
            rw [Array.getElem_push_eq]; exact hnev
        have hrec := ih (LaneDagU8.mkRow d r x).2 (acc.push (LaneDagU8.mkRow d r x).1)
          hwf1 hlt1 hev1 (by simpa [Array.size_push] using hdrop')
        simp only [List.foldl_cons, Array.size_push, List.length_cons] at hrec ⊢
        refine ⟨hrec.1, hext1.trans hrec.2.1, by omega, fun i hi => hrec.2.2.2 i (by omega)⟩
  have hDstFold : ∀ (n : Nat),
      let p := (List.range n).foldl (init := ((#[] : LaneDagU8), (#[] : Array (Row16 Nat)))) fun (dag, rows) r =>
        let (dag', ids) :=
          (List.finRange 16).foldl (init := (dag, (#[] : Array Nat))) fun (d, acc) i =>
            let (nid, d') := LaneDagU8.mkRow d r i
            (d', acc.push nid)
        let row : Row16 Nat := Row16.ofFn fun i => ids.getD i.val 0
        (dag', rows.push row)
      DagWfU8 p.1 ∧ p.2.size = n ∧
      ∀ r < n, ∀ l : Fin 16,
        (p.2[r]!).get l < p.1.size ∧
        evalDagU8 p.1 init ((p.2[r]!).get l) = init r l := by
    intro n; induction n with
    | zero =>
        refine ⟨fun _ h => by simp at h, by simp, fun _ hr => by omega⟩
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hwfM, hszM, hevM⟩ := ih
        let prev := (List.range m).foldl (init := ((#[] : LaneDagU8), (#[] : Array (Row16 Nat))))
          fun (dag, rows) r =>
            let (dag', ids) :=
              (List.finRange 16).foldl (init := (dag, (#[] : Array Nat))) fun (d, acc) i =>
                let (nid, d') := LaneDagU8.mkRow d r i
                (d', acc.push nid)
            (dag', rows.push (Row16.ofFn fun i => ids.getD i.val 0))
        change DagWfU8 prev.1 at hwfM
        change prev.2.size = m at hszM
        change ∀ r < m, ∀ l : Fin 16, (prev.2[r]!).get l < prev.1.size ∧ evalDagU8 prev.1 init ((prev.2[r]!).get l) = init r l at hevM
        obtain ⟨hwf1, hext1, _, hrow1⟩ := hRowFold m prev.1 hwfM
        refine ⟨hwf1, ?_, fun r hr l => ?_⟩
        · dsimp only; rw [Array.size_push]; exact congrArg (· + 1) hszM
        · by_cases hrm : r < m
          · have hrp : r < prev.2.size := by omega
            have hget : ∀ v : Row16 Nat, (prev.2.push v)[r]! = prev.2[r]! := fun v => by
              simp only [getElem!_pos, Array.size_push, show r < prev.2.size + 1 by omega, hrp]
              exact Array.getElem_push_lt hrp
            rw [hget]
            obtain ⟨hlt0, hev0⟩ := hevM r hrm l
            exact ⟨Nat.lt_of_lt_of_le hlt0 hext1.le, (evalDagU8_ext hwfM hwf1 hext1 init _ hlt0).trans hev0⟩
          · have hreq : r = m := by omega
            subst r
            have hget : ∀ v : Row16 Nat, (prev.2.push v)[m]! = v := fun v => by
              rw [getElem!_pos _ _ (by simp [hszM])]
              have := Array.getElem_push_eq (xs := prev.2) (x := v)
              simpa [hszM] using this
            rw [hget, Row16.get_ofFn]
            exact hrow1 l
  have hSrcFold : ∀ (base : Nat) (n : Nat) (dag : LaneDagU8), DagWfU8 dag →
      let p := (List.range n).foldl (init := (dag, (#[] : Array Nat))) fun (d, sn) k =>
        let (nid, d') := LaneDagU8.mkRow d (base + k) ⟨0, by decide⟩
        (d', sn.push nid)
      DagWfU8 p.1 ∧ DagExtU8 dag p.1 ∧ p.2.size = n ∧
      ∀ k < n, p.2[k]! < p.1.size ∧ evalDagU8 p.1 init p.2[k]! = init (base + k) ⟨0, by decide⟩ := by
    intro base n; induction n with
    | zero =>
        intro dag hwf
        exact ⟨hwf, DagExtU8.refl dag, by simp, fun _ hk => by omega⟩
    | succ m ih =>
        intro dag hwf
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hwfM, hextM, hszM, hevM⟩ := ih dag hwf
        let prev := (List.range m).foldl (init := (dag, (#[] : Array Nat))) fun (d, sn) k =>
          let (nid, d') := LaneDagU8.mkRow d (base + k) ⟨0, by decide⟩
          (d', sn.push nid)
        change DagWfU8 prev.1 at hwfM
        change DagExtU8 dag prev.1 at hextM
        change prev.2.size = m at hszM
        change ∀ k < m, prev.2[k]! < prev.1.size ∧ evalDagU8 prev.1 init prev.2[k]! = init (base + k) ⟨0, by decide⟩ at hevM
        obtain ⟨hnlt, hwf1, hext1, hnev⟩ := mkRow_spec hwfM (base + m) ⟨0, by decide⟩ init
        refine ⟨hwf1, hextM.trans hext1, ?_, fun k hk => ?_⟩
        · dsimp only; rw [Array.size_push]; exact congrArg (· + 1) hszM
        · by_cases hkm : k < m
          · have hkp : k < prev.2.size := by omega
            have hget : ∀ v : Nat, (prev.2.push v)[k]! = prev.2[k]! := fun v => by
              simp only [getElem!_pos, Array.size_push, show k < prev.2.size + 1 by omega, hkp]
              exact Array.getElem_push_lt hkp
            rw [hget]
            obtain ⟨hlt0, hev0⟩ := hevM k hkm
            exact ⟨Nat.lt_of_lt_of_le hlt0 hext1.le, (evalDagU8_ext hwfM hwf1 hext1 init _ hlt0).trans hev0⟩
          · have hkeq : k = m := by omega
            subst k
            have hget : (prev.2.push (LaneDagU8.mkRow prev.1 (base + m) ⟨0, by decide⟩).1)[m]! =
                (LaneDagU8.mkRow prev.1 (base + m) ⟨0, by decide⟩).1 := by
              rw [getElem!_pos _ _ (by simp [hszM])]
              have := Array.getElem_push_eq (xs := prev.2)
                (x := (LaneDagU8.mkRow prev.1 (base + m) ⟨0, by decide⟩).1)
              simpa [hszM] using this
            rw [hget]
            exact ⟨hnlt, hnev⟩
  unfold initDagU8
  dsimp only
  obtain ⟨hwf0, hsz0, hev0⟩ := hDstFold numDst
  let p0 := (List.range numDst).foldl (init := ((#[] : LaneDagU8), (#[] : Array (Row16 Nat))))
    fun (dag, rows) r =>
      let (dag', ids) :=
        (List.finRange 16).foldl (init := (dag, (#[] : Array Nat))) fun (d, acc) i =>
          let (nid, d') := LaneDagU8.mkRow d r i
          (d', acc.push nid)
      (dag', rows.push (Row16.ofFn fun i => ids.getD i.val 0))
  obtain ⟨hwf1, hext1, hsz1, hev1⟩ := hSrcFold numDst srcCount p0.1 hwf0
  let p1 := (List.range srcCount).foldl (init := (p0.1, (#[] : Array Nat))) fun (d, sn) k =>
    let (nid, d') := LaneDagU8.mkRow d (numDst + k) ⟨0, by decide⟩
    (d', sn.push nid)
  obtain ⟨hwf2, hext2, hsz2, hev2⟩ := hSrcFold (numDst + srcCount) src2Count p1.1 hwf1
  refine ⟨hwf2, hsz0, hsz1, hsz2, ?_, ?_, hev2⟩
  · intro r hr l
    obtain ⟨hlt, hev⟩ := hev0 r hr l
    have hext12 := hext1.trans hext2
    exact ⟨Nat.lt_of_lt_of_le hlt hext12.le, (evalDagU8_ext hwf0 hwf2 hext12 init _ hlt).trans hev⟩
  · intro k hk
    obtain ⟨hlt, hev⟩ := hev1 k hk
    exact ⟨Nat.lt_of_lt_of_le hlt hext2.le, (evalDagU8_ext hwf1 hwf2 hext2 init _ hlt).trans hev⟩

/-! ### `bytesEq16` OR-of-XORs completeness lemma -/

private theorem intern_fresh {dag : LaneDagU8} {nd : LaneNodeU8}
    (hfresh : ∀ i (hi : i < dag.size), dag[i]'hi ≠ nd) :
    dag.intern nd = (dag.size, dag.push nd) := by
  unfold LaneDagU8.intern
  cases hf : dag.findIdx? (· == nd) with
  | none => rfl
  | some idx =>
      obtain ⟨hlt, hp⟩ := array_findIdx?_spec hf
      exact absurd (beq_iff_eq.1 hp) (hfresh idx hlt)

theorem initDagU8_eq16_nodes (init : Nat → Fin 16 → UInt8) :
    let res := initDagU8 0 16 16
    (∀ i < 16, i < res.1.size ∧ evalDagU8 res.1 init i = init i ⟨0, by decide⟩) ∧
    (∀ i < 16, 16 + i < res.1.size ∧ evalDagU8 res.1 init (16 + i) = init (16 + i) ⟨0, by decide⟩) := by
  have hwfAll := (initDagU8_spec 0 16 16 init).1
  have hseq : ∀ (base n : Nat) (dag : LaneDagU8),
      dag.size = base →
      (∀ i (hi : i < dag.size), dag[i]'hi = .row i ⟨0, by decide⟩) →
      let p := (List.range n).foldl (init := (dag, (#[] : Array Nat))) fun (d, sn) k =>
        let (nid, d') := LaneDagU8.mkRow d (base + k) ⟨0, by decide⟩
        (d', sn.push nid)
      p.1.size = base + n ∧ ∀ i (hi : i < p.1.size), p.1[i]'hi = .row i ⟨0, by decide⟩ := by
    intro base n; induction n with
    | zero => intro dag hsz hget; exact ⟨by simpa using hsz, hget⟩
    | succ m ih =>
        intro dag hsz hget
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hszM, hgetM⟩ := ih dag hsz hget
        dsimp only at hszM hgetM ⊢
        generalize hprev : (List.range m).foldl (init := (dag, (#[] : Array Nat)))
          (fun x k => ((x.1.mkRow (base + k) ⟨0, by decide⟩).2, x.2.push (x.1.mkRow (base + k) ⟨0, by decide⟩).1)) = prev at hszM hgetM ⊢
        have hfresh : ∀ i (hi : i < prev.1.size), prev.1[i]'hi ≠ .row (base + m) ⟨0, by decide⟩ := by
          intro i hi heq
          rw [hgetM i hi] at heq
          injection heq with hr _; omega
        have hmk : LaneDagU8.mkRow prev.1 (base + m) ⟨0, by decide⟩ =
            (prev.1.size, prev.1.push (.row (base + m) ⟨0, by decide⟩)) :=
          intern_fresh hfresh
        rw [hmk]
        refine ⟨by simp [hszM]; omega, fun i hi => ?_⟩
        simp only [Array.size_push] at hi
        by_cases hlt : i < prev.1.size
        · rw [Array.getElem_push_lt hlt]; exact hgetM i hlt
        · have heq : i = base + m := by omega
          subst heq
          have : (prev.1.push (.row (base + m) ⟨0, by decide⟩))[prev.1.size]'(by simp) =
              .row (base + m) ⟨0, by decide⟩ := Array.getElem_push_eq
          simpa [hszM] using this
  have h1 := hseq 0 16 #[] rfl (fun _ hi => by simp at hi)
  have h2 := hseq 16 16 _ (by simpa using h1.1) h1.2
  have hdagEq : (initDagU8 0 16 16).1.size = 32 ∧
      ∀ i (hi : i < (initDagU8 0 16 16).1.size), (initDagU8 0 16 16).1[i]'hi = .row i ⟨0, by decide⟩ := by
    unfold initDagU8
    simpa using h2
  constructor
  · intro i hi
    have hlt : i < (initDagU8 0 16 16).1.size := by omega
    refine ⟨hlt, ?_⟩
    rw [evalDagU8_eq_node hwfAll init hlt, hdagEq.2 i hlt]
  · intro i hi
    have hlt : 16 + i < (initDagU8 0 16 16).1.size := by omega
    refine ⟨hlt, ?_⟩
    rw [evalDagU8_eq_node hwfAll init hlt, hdagEq.2 (16 + i) hlt]

private theorem u8_or_eq_zero_iff (a b : UInt8) :
    (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor
    · apply u8_eq_of_testBit; intro k hk
      have ht := congrArg (fun x : UInt8 => x.toNat.testBit k) h
      simp only [UInt8.toNat_or, UInt8.toNat_zero, Nat.testBit_or, Nat.zero_testBit,
        Bool.or_eq_false_iff] at ht
      rw [UInt8.toNat_zero, Nat.zero_testBit]; exact ht.1
    · apply u8_eq_of_testBit; intro k hk
      have ht := congrArg (fun x : UInt8 => x.toNat.testBit k) h
      simp only [UInt8.toNat_or, UInt8.toNat_zero, Nat.testBit_or, Nat.zero_testBit,
        Bool.or_eq_false_iff] at ht
      rw [UInt8.toNat_zero, Nat.zero_testBit]; exact ht.2
  · rintro ⟨rfl, rfl⟩; decide

private theorem u8_xor_eq_zero_iff (a b : UInt8) :
    (a ^^^ b) = 0 ↔ a = b := by
  constructor
  · intro h
    apply u8_eq_of_testBit; intro k hk
    have ht := congrArg (fun x : UInt8 => x.toNat.testBit k) h
    simp only [UInt8.toNat_xor, UInt8.toNat_zero, Nat.testBit_xor, Nat.zero_testBit] at ht
    cases ha : a.toNat.testBit k <;> cases hb : b.toNat.testBit k <;> simp [ha, hb] at ht ⊢
  · intro rfl
    apply u8_eq_of_testBit; intro k hk
    simp

theorem collectOrLeaves_zero_iff {dag : LaneDagU8} (hwf : DagWfU8 dag)
    (init : Nat → Fin 16 → UInt8) :
    ∀ (fuel id : Nat), id < dag.size →
      (evalDagU8 dag init id = 0 ↔ ∀ leaf ∈ collectOrLeaves dag fuel id, evalDagU8 dag init leaf = 0) := by
  intro fuel; induction fuel with
  | zero => intro id _; simp [collectOrLeaves]
  | succ fuel ih =>
      intro id hlt
      unfold collectOrLeaves
      simp only [Array.getElem?_eq_getElem hlt]
      have hnd := hwf id hlt
      cases hd : dag[id]'hlt with
      | bin op a b =>
          rw [hd] at hnd
          cases op with
          | or =>
              dsimp only
              rw [evalDagU8_eq_node hwf init hlt, hd]
              change (evalDagU8 dag init a ||| evalDagU8 dag init b) = 0 ↔ _
              rw [u8_or_eq_zero_iff, ih a (by omega), ih b (by omega)]
              simp only [List.mem_append]
              exact ⟨fun ⟨ha, hb⟩ leaf hm => hm.elim (ha leaf) (hb leaf),
                     fun h => ⟨fun leaf hm => h leaf (.inl hm), fun leaf hm => h leaf (.inr hm)⟩⟩
          | _ => simp
      | _ => simp

theorem isXorOrAll16_spec {dag : LaneDagU8} (hwf : DagWfU8 dag)
    (hext : DagExtU8 (initDagU8 0 16 16).1 dag)
    {accId : Nat} (hacc : accId < dag.size)
    (hok : isXorOrAll16 dag accId = true) (init : Nat → Fin 16 → UInt8) :
    evalDagU8 dag init accId = 0 ↔
      ∀ i : Fin 16, init i.val ⟨0, by decide⟩ = init (16 + i.val) ⟨0, by decide⟩ := by
  unfold isXorOrAll16 at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, List.contains_iff_mem] at hok
  obtain ⟨hlen, hall⟩ := hok
  have h0wf := (initDagU8_spec 0 16 16 init).1
  obtain ⟨hsrc0, hsrc20⟩ := initDagU8_eq16_nodes init
  have hleafSpec : ∀ leaf ∈ collectOrLeaves dag (dag.size + 1) accId,
      ∃ k < 16, xorPairIdx? dag leaf = some k ∧
        (evalDagU8 dag init leaf = 0 ↔ init k ⟨0, by decide⟩ = init (16 + k) ⟨0, by decide⟩) := by
    have hAllSome : ∀ (xs : List Nat),
        (xs.filterMap (xorPairIdx? dag)).length = xs.length →
        ∀ x ∈ xs, ∃ k, xorPairIdx? dag x = some k := by
      intro xs; induction xs with
      | nil => intro _ _ h; cases h
      | cons x rest ih =>
          intro hl y hy
          cases hx : xorPairIdx? dag x with
          | none =>
              simp only [List.filterMap_cons, hx, List.length_cons] at hl
              have hle : (rest.filterMap (xorPairIdx? dag)).length ≤ rest.length :=
                List.length_filterMap_le ..
              omega
          | some k =>
              simp only [List.filterMap_cons, hx, List.length_cons, Nat.add_right_cancel_iff] at hl
              rcases List.mem_cons.1 hy with rfl | hy
              · exact ⟨k, hx⟩
              · exact ih hl y hy
    intro leaf hmem
    obtain ⟨k, hk⟩ := hAllSome _ hlen leaf hmem
    unfold xorPairIdx? at hk
    cases hget : dag[leaf]? with
    | none => simp [hget] at hk
    | some nd =>
        cases nd with
        | row _ _ | const _ => simp [hget] at hk
        | bin op a b =>
            cases op with
            | xor =>
                simp only [hget] at hk
                have hltLeaf : leaf < dag.size := by
                  cases h : decide (leaf < dag.size) with
                  | true => exact of_decide_eq_true h
                  | false => rw [Array.getElem?_eq_none (by simpa using h)] at hget; cases hget
                have hleafEq : dag[leaf]'hltLeaf = .bin .xor a b := by
                  rw [Array.getElem?_eq_getElem hltLeaf] at hget; exact Option.some.inj hget
                by_cases hc1 : (decide (a < 16) && (b == 16 + a)) = true
                · simp only [hc1, ↓reduceIte, Option.some.injEq] at hk
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc1
                  obtain ⟨ha16, rfl⟩ := hc1; subst hk
                  refine ⟨a, ha16, by simp [xorPairIdx?, hget, ha16], ?_⟩
                  rw [evalDagU8_eq_node hwf init hltLeaf, hleafEq]
                  change (evalDagU8 dag init a ^^^ evalDagU8 dag init (16 + a)) = 0 ↔ _
                  rw [evalDagU8_ext h0wf hwf hext init a (hsrc0 a ha16).1, (hsrc0 a ha16).2,
                      evalDagU8_ext h0wf hwf hext init (16 + a) (hsrc20 a ha16).1, (hsrc20 a ha16).2,
                      u8_xor_eq_zero_iff]
                · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hk
                  by_cases hc2 : (decide (b < 16) && (a == 16 + b)) = true
                  · simp only [hc2, ↓reduceIte, Option.some.injEq] at hk
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc2
                    obtain ⟨hb16, rfl⟩ := hc2; subst hk
                    refine ⟨b, hb16, by simp [xorPairIdx?, hget, hc1, hb16], ?_⟩
                    rw [evalDagU8_eq_node hwf init hltLeaf, hleafEq]
                    change (evalDagU8 dag init (16 + b) ^^^ evalDagU8 dag init b) = 0 ↔ _
                    rw [evalDagU8_ext h0wf hwf hext init b (hsrc0 b hb16).1, (hsrc0 b hb16).2,
                        evalDagU8_ext h0wf hwf hext init (16 + b) (hsrc20 b hb16).1, (hsrc20 b hb16).2,
                        u8_xor_eq_zero_iff, eq_comm]
                  · simp [hc2] at hk
            | _ => simp [hget] at hk
  rw [collectOrLeaves_zero_iff hwf init (dag.size + 1) accId hacc]
  constructor
  · intro hzero i
    have hmemIdx := hall i.val i.isLt
    simp only [List.mem_filterMap] at hmemIdx
    obtain ⟨leaf, hleafMem, hleafK⟩ := hmemIdx
    obtain ⟨k, _, hk, hiff⟩ := hleafSpec leaf hleafMem
    rw [hk, Option.some.injEq] at hleafK; subst hleafK
    exact hiff.1 (hzero leaf hleafMem)
  · intro heqAll leaf hleafMem
    obtain ⟨k, hk16, _, hiff⟩ := hleafSpec leaf hleafMem
    exact hiff.2 (heqAll ⟨k, hk16⟩)

/-! ## 2. `LayoutU8` invariants, wraparound non-overlap & guard execution -/

def DstSrcDisjointU8 (L : LayoutU8) (dstP srcP : Word) : Prop :=
  ∀ r < L.dstRows.size, ∀ b < 16, ∀ k < L.srcCount,
    dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b ≠
      srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat k

theorem LayoutU8.ok_mem_props {L : LayoutU8} (hok : L.ok = true) (hne : L.dstRows.isEmpty = false) :
    rowOffsOk L.dstRows = true ∧
    0 < L.dstSpan ∧
    L.dstDisp0.toInt + L.dstSpan - 1 ≤ 2147483647 ∧
    (L.srcCount = 0 ∨
      (16 ≤ L.srcCount ∧ L.srcCount ≤ 128 ∧
       L.srcDisp0.toInt + L.srcCount ≤ 2147483647 ∧
       L.dstSpan + L.srcSpan < 2147483648)) ∧
    (L.src2Count = 0 ∨
      (16 ≤ L.src2Count ∧ L.src2Count ≤ 128 ∧
       L.src2Disp0.toInt + L.src2Count ≤ 2147483647)) := by
  unfold LayoutU8.ok at hok
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hro, hsp⟩, hhi⟩, hsrc⟩, hsrc2⟩ := hok
  refine ⟨hro, hsp, hhi, ?_, ?_⟩
  · rcases hsrc with h0 | ⟨⟨⟨h16, h128⟩, hshi⟩, hsum⟩
    · exact .inl h0
    · exact .inr ⟨h16, h128, hshi, hsum⟩
  · rcases hsrc2 with h0 | ⟨⟨h16, h128⟩, hshi⟩
    · exact .inl h0
    · exact .inr ⟨h16, h128, hshi⟩

theorem LayoutU8.ok_eq16_props {L : LayoutU8} (hok : L.ok = true) (hem : L.dstRows.isEmpty = true) :
    L.srcCount = 16 ∧ L.src2Count = 16 ∧
    L.srcDisp0.toInt + 16 ≤ 2147483647 ∧
    L.src2Disp0.toInt + 16 ≤ 2147483647 := by
  unfold LayoutU8.ok at hok
  simp only [hem, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩

theorem dstRow_offset_in_span_u8 {L : LayoutU8} (hok : L.ok = true) (hne : L.dstRows.isEmpty = false)
    {r : Nat} (hr : r < L.dstRows.size) :
    L.dstDisp0.toInt ≤ (L.dstRows[r]!).toInt ∧
    (L.dstRows[r]!).toInt - L.dstDisp0.toInt + 16 ≤ L.dstSpan ∧
    L.dstSpan ≤ 2147483647 + 16 := by
  obtain ⟨hro, _, _, _, _⟩ := LayoutU8.ok_mem_props hok hne
  obtain ⟨hpos, _, _, hspan⟩ := rowOffsOk_step hro
  have h0lt : 0 < L.dstRows.size := hpos
  have hlastLt : L.dstRows.size - 1 < L.dstRows.size := by omega
  have hd0 : L.dstDisp0 = L.dstRows[0]! := by simp [LayoutU8.dstDisp0, Array.getD, h0lt]
  have hdspan : L.dstSpan = ((L.dstRows[L.dstRows.size - 1]!).toInt - (L.dstRows[0]!).toInt).toNat + 16 := by
    simp [LayoutU8.dstSpan, h0lt, hlastLt]
  have h0r : (L.dstRows[0]!).toInt ≤ (L.dstRows[r]!).toInt := by
    by_cases h : r = 0
    · subst h; exact Int.le_refl _
    · have := (rowOffsOk_mono hro (i := 0) (j := r) (by omega) hr).1; omega
  have hrl : (L.dstRows[r]!).toInt ≤ (L.dstRows[L.dstRows.size - 1]!).toInt := by
    by_cases h : r = L.dstRows.size - 1
    · subst h; exact Int.le_refl _
    · have := (rowOffsOk_mono hro (i := r) (j := L.dstRows.size - 1) (by omega) hlastLt).1; omega
  rw [hd0, hdspan]; omega

theorem dstSrcDisjointU8_of_guard {L : LayoutU8} (hok : L.ok = true) (hne : L.dstRows.isEmpty = false)
    (hsrcPos : L.srcCount ≠ 0) {dstP srcP : Word}
    (hguard : L.dstSpan + L.srcSpan - 1 ≤
      (dstP + X86.signExtend32 L.guardDstEndAmode.disp.toUInt32 -
        (srcP + X86.signExtend32 L.guardSrcStartAmode.disp.toUInt32)).toNat) :
    DstSrcDisjointU8 L dstP srcP := by
  obtain ⟨_, hdstPos, hdstHi, hsrcCase, _⟩ := LayoutU8.ok_mem_props hok hne
  rcases hsrcCase with h0 | ⟨h16, _, _, hsum⟩
  · exact absurd h0 hsrcPos
  have hsrcSpanPos : 0 < L.srcSpan := by simp [LayoutU8.srcSpan]; omega
  have hdispEnd : L.guardDstEndAmode.disp.toInt = L.dstDisp0.toInt + L.dstSpan - 1 := by
    simp only [LayoutU8.guardDstEndAmode, AddrPrefix.amode]
    have hlo : -2147483648 ≤ L.dstDisp0.toInt := L.dstDisp0.le_toInt
    exact int32_ofInt_toInt (by omega) (by omega)
  have hseEnd : X86.signExtend32 L.guardDstEndAmode.disp.toUInt32 =
      X86.signExtend32 L.dstDisp0.toUInt32 + UInt64.ofNat (L.dstSpan - 1) :=
    signExtend32_add_nat_gen (k := L.dstSpan - 1) (by omega) (by omega)
  have hguard' : L.dstSpan + L.srcSpan - 1 ≤
      ((dstP + X86.signExtend32 L.dstDisp0.toUInt32) + UInt64.ofNat (L.dstSpan - 1) -
        (srcP + X86.signExtend32 L.srcDisp0.toUInt32)).toNat := by
    have hsrcG : L.guardSrcStartAmode.disp = L.srcDisp0 := rfl
    rw [hseEnd, hsrcG, ← UInt64.add_assoc] at hguard
    exact hguard
  have hdisj := range_disjoint_of_guard hdstPos hsrcSpanPos (by omega) hguard'
  intro r hr b hb k hk
  obtain ⟨hloR, hhiR, hspLe⟩ := dstRow_offset_in_span_u8 hok hne hr
  have hdiff : ((L.dstRows[r]!).toInt - L.dstDisp0.toInt).toNat < 2 ^ 32 := by omega
  have hseR : X86.signExtend32 (L.dstRows[r]!).toUInt32 =
      X86.signExtend32 L.dstDisp0.toUInt32 + UInt64.ofNat ((L.dstRows[r]!).toInt - L.dstDisp0.toInt).toNat :=
    signExtend32_add_nat_gen hdiff (by omega)
  rw [hseR, ← UInt64.add_assoc, UInt64.add_assoc (dstP + _), ← UInt64.ofNat_add]
  exact hdisj (((L.dstRows[r]!).toInt - L.dstDisp0.toInt).toNat + b) (by omega) k (by simp [LayoutU8.srcSpan]; omega)

theorem lookupDstLaneU8_spec {L : LayoutU8} {am : Amode VReg} {r : Nat} {l : Fin 16}
    (h : L.lookupDstLane am = some (r, l)) :
    am.base = L.dst.base ∧ am.index = L.dst.index ∧ r < L.dstRows.size ∧
    am.disp.toInt = (L.dstRows[r]!).toInt + (l.val : Int) := by
  unfold LayoutU8.lookupDstLane at h
  by_cases hbi : am.base != L.dst.base || am.index != L.dst.index
  · simp [hbi] at h
  · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at h
    have hbi' : am.base = L.dst.base ∧ am.index = L.dst.index := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hbi; exact hbi
    refine ⟨hbi'.1, hbi'.2, ?_⟩
    suffices ∀ n ≤ L.dstRows.size,
        LayoutU8.lookupDstLane.go L am n = some (r, l) →
        r < L.dstRows.size ∧ am.disp.toInt = (L.dstRows[r]!).toInt + (l.val : Int) from
      this L.dstRows.size (Nat.le_refl _) h
    intro n hn hgo
    induction n with
    | zero => simp [LayoutU8.lookupDstLane.go] at hgo
    | succ m ih =>
        unfold LayoutU8.lookupDstLane.go at hgo
        have hidx : L.dstRows.size - (m + 1) < L.dstRows.size := by omega
        simp only [Array.getElem?_eq_getElem hidx] at hgo
        by_cases hrng : 0 ≤ am.disp.toInt - (L.dstRows[L.dstRows.size - (m + 1)]'hidx).toInt ∧
            am.disp.toInt - (L.dstRows[L.dstRows.size - (m + 1)]'hidx).toInt < 16
        · simp only [hrng, and_self, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hgo
          obtain ⟨rfl, rfl⟩ := hgo
          have hbang : L.dstRows[L.dstRows.size - (m + 1)]! = L.dstRows[L.dstRows.size - (m + 1)]'hidx := by
            simp [getElem!_pos, hidx]
          rw [hbang]
          refine ⟨hidx, ?_⟩
          change am.disp.toInt = (L.dstRows[L.dstRows.size - (m + 1)]'hidx).toInt +
            (((am.disp.toInt - (L.dstRows[L.dstRows.size - (m + 1)]'hidx).toInt).toNat : Nat) : Int)
          omega
        · simp only [hrng, ↓reduceDIte] at hgo
          exact ih (by omega) hgo

theorem lookupDstRowU8_spec {L : LayoutU8} {am : Amode VReg} {r : Nat}
    (h : L.lookupDstRow am = some r) :
    am.base = L.dst.base ∧ am.index = L.dst.index ∧ r < L.dstRows.size ∧ am.disp = L.dstRows[r]! := by
  unfold LayoutU8.lookupDstRow at h
  by_cases hbi : am.base != L.dst.base || am.index != L.dst.index
  · simp [hbi] at h
  · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at h
    have hbi' : am.base = L.dst.base ∧ am.index = L.dst.index := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hbi; exact hbi
    refine ⟨hbi'.1, hbi'.2, ?_⟩
    suffices ∀ n ≤ L.dstRows.size,
        LayoutU8.lookupDstRow.go L am n = some r → r < L.dstRows.size ∧ am.disp = L.dstRows[r]! from
      this L.dstRows.size (Nat.le_refl _) h
    intro n hn hgo
    induction n with
    | zero => simp [LayoutU8.lookupDstRow.go] at hgo
    | succ m ih =>
        unfold LayoutU8.lookupDstRow.go at hgo
        have hidx : L.dstRows.size - (m + 1) < L.dstRows.size := by omega
        simp only [Array.getElem?_eq_getElem hidx] at hgo
        by_cases heq : am.disp == L.dstRows[L.dstRows.size - (m + 1)]'hidx
        · simp only [heq, ↓reduceIte, Option.some.injEq] at hgo
          subst hgo
          have hbang : L.dstRows[L.dstRows.size - (m + 1)]! = L.dstRows[L.dstRows.size - (m + 1)]'hidx := by
            simp [getElem!_pos, hidx]
          rw [hbang]; exact ⟨hidx, beq_iff_eq.1 heq⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hgo
          exact ih (by omega) hgo

theorem lookupSrcByte_spec {L : LayoutU8} {am : Amode VReg} {k : Nat}
    (h : L.lookupSrcByte am = some k) :
    L.srcCount ≠ 0 ∧ am.base = L.src.base ∧ am.index = L.src.index ∧ k < L.srcCount ∧
    am.disp.toInt = L.srcDisp0.toInt + (k : Int) := by
  unfold LayoutU8.lookupSrcByte at h
  by_cases hbi : L.srcCount == 0 || am.base != L.src.base || am.index != L.src.index
  · simp [hbi] at h
  · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, Decidable.not_not] at hbi
    split at h
    · split at h
      · injection h with hk; subst hk
        rename_i hnonneg hlt
        simp only [decide_eq_true_eq] at hnonneg
        exact ⟨hbi.1.1, hbi.1.2, hbi.2, hlt, by omega⟩
      · cases h
    · cases h

theorem lookupSrcRowU8_spec {L : LayoutU8} {am : Amode VReg} {k : Nat}
    (h : L.lookupSrcRow am = some k) :
    L.srcCount ≠ 0 ∧ am.base = L.src.base ∧ am.index = L.src.index ∧ k + 16 ≤ L.srcCount ∧
    am.disp.toInt = L.srcDisp0.toInt + (k : Int) := by
  unfold LayoutU8.lookupSrcRow at h
  cases hl : L.lookupSrcByte am with
  | none => simp [hl] at h
  | some k0 =>
      simp only [hl] at h
      split at h
      · injection h with hk; subst hk
        obtain ⟨h1, h2, h3, _, h5⟩ := lookupSrcByte_spec hl
        exact ⟨h1, h2, h3, ‹_›, h5⟩
      · cases h

theorem lookupSrc2Byte_spec {L : LayoutU8} {am : Amode VReg} {k : Nat}
    (h : L.lookupSrc2Byte am = some k) :
    L.src2Count ≠ 0 ∧ am.base = L.src2.base ∧ am.index = L.src2.index ∧ k < L.src2Count ∧
    am.disp.toInt = L.src2Disp0.toInt + (k : Int) := by
  unfold LayoutU8.lookupSrc2Byte at h
  by_cases hbi : L.src2Count == 0 || am.base != L.src2.base || am.index != L.src2.index
  · simp [hbi] at h
  · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, Decidable.not_not] at hbi
    split at h
    · split at h
      · injection h with hk; subst hk
        rename_i hnonneg hlt
        simp only [decide_eq_true_eq] at hnonneg
        exact ⟨hbi.1.1, hbi.1.2, hbi.2, hlt, by omega⟩
      · cases h
    · cases h

theorem lookupSrc2RowU8_spec {L : LayoutU8} {am : Amode VReg} {k : Nat}
    (h : L.lookupSrc2Row am = some k) :
    L.src2Count ≠ 0 ∧ am.base = L.src2.base ∧ am.index = L.src2.index ∧ k + 16 ≤ L.src2Count ∧
    am.disp.toInt = L.src2Disp0.toInt + (k : Int) := by
  unfold LayoutU8.lookupSrc2Row at h
  cases hl : L.lookupSrc2Byte am with
  | none => simp [hl] at h
  | some k0 =>
      simp only [hl] at h
      split at h
      · injection h with hk; subst hk
        obtain ⟨h1, h2, h3, _, h5⟩ := lookupSrc2Byte_spec hl
        exact ⟨h1, h2, h3, ‹_›, h5⟩
      · cases h

theorem guardInstsU8_exec {L : LayoutU8} {t1 t2 t3 : VReg}
    {ρ : Env} {mem : Memory} {ctx : Word} {dstP srcP : Word}
    (hdst : evalPrefix ρ ctx L.dst = some dstP)
    (hsrc : evalPrefix ρ ctx L.src = some srcP)
    (ht1Src : t1 ∉ L.src.uses) (ht12 : t1 ≠ t2) :
    let dstEnd := dstP + X86.signExtend32 L.guardDstEndAmode.disp.toUInt32
    let srcStart := srcP + X86.signExtend32 L.guardSrcStartAmode.disp.toUInt32
    execSeq ρ mem ctx (guardInstsU8 L t1 t2 t3) =
      some (((ρ.insert t1 dstEnd).insert t2 srcStart).insert t3 (dstEnd - srcStart), mem) := by
  intro dstEnd srcStart
  have h1 : evalAmode ρ ctx L.guardDstEndAmode = some dstEnd :=
    evalAmode_prefix_amode hdst L.guardDstEndAmode.disp
  have hlea1 : Inst.exec ρ mem ctx (.op leaRow [t1] [.m L.guardDstEndAmode]) =
      some (ρ.insert t1 dstEnd, mem) := exec_lea h1
  have hsrc1 : evalPrefix (ρ.insert t1 dstEnd) ctx L.src = some srcP := by
    rw [evalPrefix_insert_ne ht1Src]; exact hsrc
  have h2 : evalAmode (ρ.insert t1 dstEnd) ctx L.guardSrcStartAmode = some srcStart :=
    evalAmode_prefix_amode hsrc1 L.guardSrcStartAmode.disp
  have hlea2 : Inst.exec (ρ.insert t1 dstEnd) mem ctx (.op leaRow [t2] [.m L.guardSrcStartAmode]) =
      some ((ρ.insert t1 dstEnd).insert t2 srcStart, mem) := exec_lea h2
  have ht1v : ((ρ.insert t1 dstEnd).insert t2 srcStart)[t1]? = some dstEnd := by
    rw [env_insert_ne (Ne.symm ht12)]; simp
  have ht2v : ((ρ.insert t1 dstEnd).insert t2 srcStart)[t2]? = some srcStart := by simp
  have hsub : Inst.exec ((ρ.insert t1 dstEnd).insert t2 srcStart) mem ctx
      (.op (row .sub .w64 .MR) [t3] [.r t1, .r t2]) =
      some (((ρ.insert t1 dstEnd).insert t2 srcStart).insert t3 (dstEnd - srcStart), mem) := by
    have htr : Width.w64.truncate (dstEnd - srcStart) = dstEnd - srcStart := by
      apply u64_eq
      simp only [Width.truncate, Width.mask, UInt64.toNat_and]
      rw [show (0xffffffffffffffff : Word).toNat = 2 ^ 64 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (u64_lt _)]
    have h := exec_aluR .sub (w := .w64) (.inr rfl) (x := t3) (mem := mem) (ctx := ctx) ht1v ht2v
    simpa [X86.AluOp.eval, X86.AluOp.mnemonic, row, htr] using h
  simp [guardInstsU8, execSeq, hlea1, hlea2, hsub]

theorem guardTermU8_exec {L : LayoutU8} {t3 : VReg}
    {ρ : Env} {mem : Memory} {ctx : Word} {diff : Word}
    (hok : L.ok = true) (hne : L.dstRows.isEmpty = false) (hsrcPos : L.srcCount ≠ 0)
    (ht3 : ρ[t3]? = some diff) :
    execJcc (row .cmp .w64 .MI) [.r t3, .i (UInt64.ofNat (L.dstSpan + L.srcSpan - 1))] []
      .unsignedGe ρ mem ctx =
      some (ρ, mem, decide (L.dstSpan + L.srcSpan - 1 ≤ diff.toNat)) := by
  obtain ⟨_, hdstPos, _, hsrcCase, _⟩ := LayoutU8.ok_mem_props hok hne
  rcases hsrcCase with h0 | ⟨h16, _, _, hsum⟩
  · exact absurd h0 hsrcPos
  have hcf : (X86.ByteEval.aluFlags .sub .w64 diff (UInt64.ofNat (L.dstSpan + L.srcSpan - 1))).carry =
      some (decide (diff.toNat < L.dstSpan + L.srcSpan - 1)) := by
    have h : (X86.ByteEval.aluFlags .sub .w64 diff (UInt64.ofNat (L.dstSpan + L.srcSpan - 1))).carry =
        some (decide (diff.toNat < (UInt64.ofNat (L.dstSpan + L.srcSpan - 1)).toNat)) := by
      simp [X86.ByteEval.aluFlags, X86.ByteEval.subFlags, X86.ByteEval.resultFlags, X86.Width.bits,
        BitVec.usubOverflow]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : L.dstSpan + L.srcSpan - 1 < 2 ^ 64)] at h
    exact h
  have hfl : (Prod.cmp.flags .w64 diff (UInt64.ofNat (L.dstSpan + L.srcSpan - 1))).test .unsignedGe =
      some (decide (L.dstSpan + L.srcSpan - 1 ≤ diff.toNat)) := by
    simp only [Prod.flags, X86.ByteEval.Flags.test, hcf, Option.map_some, Option.some.injEq]
    by_cases h : L.dstSpan + L.srcSpan - 1 ≤ diff.toNat
    · simp [h, show ¬ diff.toNat < L.dstSpan + L.srcSpan - 1 by omega]
    · simp [h, show diff.toNat < L.dstSpan + L.srcSpan - 1 by omega]
  exact execJcc_prod .cmp (w := .w64) (form := .MI) (.inr (.inr rfl))
    (a₁ := .r t3) (a₂ := .i (UInt64.ofNat (L.dstSpan + L.srcSpan - 1)))
    (v₁ := diff) (v₂ := UInt64.ofNat (L.dstSpan + L.srcSpan - 1))
    (by simp [XArg.valIn, ht3]) rfl hfl

/-! ## 3. Scalar `u8` instruction inversions & `symExecScalarU8_sound` -/

theorem exec_movzx8Load_inv {x : VReg} {am : Amode VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op movzx8Row [x] [.m am]) = some (ρ', mem')) :
    ∃ addr v, evalAmode ρ ctx am = some addr ∧ mem.read? .w8 addr = .ok v ∧
      ρ' = ρ.insert x (Width.w8.truncate v) ∧ mem' = mem := by
  have hb : bindRow movzx8Row [x] [.m am] =
      some [.output (X86.Table.regSlot .w32 .write) x, .input (X86.Table.rmSlot .w8 .read) (.m am)] := rfl
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
  have hdef := execBound_uses_defined hex
  obtain ⟨addr, ha⟩ := evalAmode_of_defined (am := am) (ctx := ctx) (fun u hu =>
    hdef u ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simpa [Bound.uses, XArg.regs] using hu⟩)
  cases hr : mem.read? .w8 addr with
  | ok v =>
      have hrun : Inst.exec ρ mem ctx (.op movzx8Row [x] [.m am]) = some (ρ.insert x (Width.w8.truncate v), mem) :=
        exec_movzxLoad (src := .w8) (x := x) (.inl rfl) ha hr
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
      rw [hex] at hrun; cases hrun
      exact ⟨addr, v, ha, hr, rfl, rfl⟩
  | error e =>
      obtain ⟨rx, m, core, hmem, hev, hrun⟩ := out_in_mem (o := movzx8Row) (ctx := ctx)
        (x := x) (s₁ := X86.Table.regSlot .w32 .write) (s₂ := X86.Table.rmSlot .w8 .read) rfl ha
      have hnone : Inst.exec ρ mem ctx (.op movzx8Row [x] [.m am]) = none := by
        rw [hrun]; row_simp [movzx8Row, hmem, hev, hr]
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, hex] at hnone
      cases hnone

theorem exec_movzx8Reg_inv {x y : VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op movzx8Row [x] [.r y]) = some (ρ', mem')) :
    ∃ vy, ρ[y]? = some vy ∧ ρ' = ρ.insert x (Width.w8.truncate vy) ∧ mem' = mem := by
  have hb : bindRow movzx8Row [x] [.r y] =
      some [.output (X86.Table.regSlot .w32 .write) x, .input (X86.Table.rmSlot .w8 .read) (.r y)] := rfl
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
  have hdef := execBound_uses_defined hex
  obtain ⟨vy, hy⟩ := hdef y ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
  have hrun : Inst.exec ρ mem ctx (.op movzx8Row [x] [.r y]) = some (ρ.insert x (Width.w8.truncate vy), mem) :=
    exec_movzxR (src := .w8) (x := x) (y := y) (mem := mem) (ctx := ctx) (.inl rfl) hy
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
  rw [hex] at hrun; cases hrun
  exact ⟨vy, hy, rfl, rfl⟩

theorem exec_mov8MR_store_inv {am : Amode VReg} {y : VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op mov8StoreR [] [.m am, .r y]) = some (ρ', mem')) :
    ∃ addr vy, evalAmode ρ ctx am = some addr ∧ ρ[y]? = some vy ∧
      mem.write? .w8 addr vy = .ok mem' ∧ ρ' = ρ := by
  have hb : bindRow mov8StoreR [] [.m am, .r y] =
      some [.memory (X86.Table.rmSlot .w8 .write) am, .input (X86.Table.regSlot .w8 .read) (.r y)] := rfl
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
  have hdef := execBound_uses_defined hex
  obtain ⟨addr, ha⟩ := evalAmode_of_defined (am := am) (ctx := ctx) (fun u hu =>
    hdef u ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simpa [Bound.uses] using hu⟩)
  obtain ⟨vy, hy⟩ := hdef y ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
  cases hw : mem.write? .w8 addr vy with
  | ok m' =>
      have hrun : Inst.exec ρ mem ctx (.op mov8StoreR [] [.m am, .r y]) = some (ρ, m') :=
        exec_storeR .w8 ha hy hw
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
      rw [hex] at hrun; cases hrun
      exact ⟨addr, vy, ha, hy, hw, rfl⟩
  | error e =>
      obtain ⟨m, arg, core, hmem, hev, hr, -, hrun⟩ :=
        mem_store (o := mov8StoreR) (ctx := ctx) (am := am) (b := .r y)
          (s₁ := X86.Table.rmSlot .w8 .write) (s₂ := X86.Table.regSlot .w8 .read)
          rfl ha (by simp) (by simp [XArg.regs, hy])
      obtain ⟨ry, rfl, hry⟩ := hr y vy rfl hy
      have hnone : Inst.exec ρ mem ctx (.op mov8StoreR [] [.m am, .r y]) = none := by
        rw [hrun]; row_simp [mov8StoreR, hmem, hev, hry, hw]
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, hex] at hnone
      cases hnone

theorem exec_mov8MI_store_inv {am : Amode VReg} {c : Word} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op mov8StoreI [] [.m am, .i c]) = some (ρ', mem')) :
    ∃ addr, evalAmode ρ ctx am = some addr ∧ mem.write? .w8 addr c = .ok mem' ∧ ρ' = ρ := by
  have hb : bindRow mov8StoreI [] [.m am, .i c] =
      some [.memory (X86.Table.rmSlot .w8 .write) am, .input (X86.Table.immSlot .imm8 .w8) (.i c)] := rfl
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
  have hdef := execBound_uses_defined hex
  obtain ⟨addr, ha⟩ := evalAmode_of_defined (am := am) (ctx := ctx) (fun u hu =>
    hdef u ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simpa [Bound.uses] using hu⟩)
  cases hw : mem.write? .w8 addr c with
  | ok m' =>
      have hrun : Inst.exec ρ mem ctx (.op mov8StoreI [] [.m am, .i c]) = some (ρ, m') :=
        exec_storeI .w8 c ha hw
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some] at hrun
      rw [hex] at hrun; cases hrun
      exact ⟨addr, ha, hw, rfl⟩
  | error e =>
      obtain ⟨m, arg, core, hmem, hev, -, hi, hrun⟩ :=
        mem_store (o := mov8StoreI) (ctx := ctx) (am := am) (b := .i c)
          (s₁ := X86.Table.rmSlot .w8 .write) (s₂ := X86.Table.immSlot .imm8 .w8)
          rfl ha (by simp) (by simp [XArg.regs])
      have harg : arg = .imm c := hi c rfl
      subst harg
      have hnone : Inst.exec ρ mem ctx (.op mov8StoreI [] [.m am, .i c]) = none := by
        rw [hrun]; row_simp [mov8StoreI, hmem, hev, hw]
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, hex] at hnone
      cases hnone

private theorem width_truncate_toNat (w : Width) (x : Word) :
    (w.truncate x).toNat = x.toNat % 2 ^ w.bits := by
  cases w <;> simp only [Width.truncate, Width.mask, Width.bits, UInt64.toNat_and]
  · rw [show (0xff : Word).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  · rw [show (0xffff : Word).toNat = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  · rw [show (0xffffffff : Word).toNat = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  · rw [show (0xffffffffffffffff : Word).toNat = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem cmp_flags_eq (w : Width) (v₁ v₂ : Word) :
    (Prod.cmp.flags w v₁ v₂).test .eq = some (w.truncate v₁ == w.truncate v₂) := by
  simp only [Prod.flags, X86.ByteEval.Flags.test, X86.ByteEval.aluFlags, X86.ByteEval.subFlags,
    X86.ByteEval.resultFlags, Option.some.injEq]
  have htr : ∀ x : Word, x.toBitVec.setWidth w.bits = (w.truncate x).toBitVec.setWidth w.bits := by
    intro x; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, UInt64.toNat_toBitVec, width_truncate_toNat]
  have hdiff : ((w.truncate v₁).toBitVec.setWidth w.bits - (w.truncate v₂).toBitVec.setWidth w.bits == 0) =
      (w.truncate v₁ == w.truncate v₂) := by
    have hlt1 : (w.truncate v₁).toNat < 2 ^ w.bits := by
      rw [width_truncate_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hlt2 : (w.truncate v₂).toNat < 2 ^ w.bits := by
      rw [width_truncate_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    by_cases he : w.truncate v₁ = w.truncate v₂
    · simp [he]
    · have hne : (w.truncate v₁).toNat ≠ (w.truncate v₂).toNat := fun e => he (u64_eq e)
      have hneBv : (w.truncate v₁).toBitVec.setWidth w.bits ≠ (w.truncate v₂).toBitVec.setWidth w.bits := by
        intro ebv
        have := congrArg BitVec.toNat ebv
        simp only [BitVec.toNat_setWidth, UInt64.toNat_toBitVec, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at this
        exact hne this
      have hsubNe : (w.truncate v₁).toBitVec.setWidth w.bits - (w.truncate v₂).toBitVec.setWidth w.bits ≠ 0 := by
        intro h0
        have := congrArg (· + (w.truncate v₂).toBitVec.setWidth w.bits) h0
        simp only [BitVec.sub_add_cancel] at this
        rw [show (0 : BitVec w.bits) = 0#w.bits from rfl, BitVec.zero_add] at this
        exact hneBv this
      rw [beq_false_of_ne he, beq_false_of_ne hsubNe]
  rw [htr v₁, htr v₂]
  simpa using hdiff

private theorem test_flags_zero (w : Width) (v : Word) :
    (Prod.test.flags w v v).test .eq = some (w.truncate v == 0) := by
  simp only [Prod.flags, X86.ByteEval.Flags.test, X86.ByteEval.aluFlags, X86.ByteEval.resultFlags,
    Option.some.injEq, BitVec.and_self]
  have htr : v.toBitVec.setWidth w.bits = (w.truncate v).toBitVec.setWidth w.bits := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, UInt64.toNat_toBitVec, width_truncate_toNat]
  have hlt : (w.truncate v).toNat < 2 ^ w.bits := by
    rw [width_truncate_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [htr]
  by_cases hz : w.truncate v = 0
  · simp [hz]
  · have hne : (w.truncate v).toNat ≠ 0 := fun e => hz (u64_eq e)
    have hneBv : (w.truncate v).toBitVec.setWidth w.bits ≠ 0 := by
      intro ebv
      have := congrArg BitVec.toNat ebv
      simp only [BitVec.toNat_setWidth, UInt64.toNat_toBitVec, Nat.mod_eq_of_lt hlt] at this
      exact hne this
    rw [beq_false_of_ne hz, beq_false_of_ne hneBv]

private theorem flags_test_ne_of_eq {fl : X86.ByteEval.Flags} {b : Bool}
    (h : fl.test .eq = some b) : fl.test .ne = some (!b) := by
  simp only [X86.ByteEval.Flags.test] at h ⊢
  cases hz : fl.zero with
  | none => simp [hz] at h
  | some z => simp [hz] at h; subst h; simp

private theorem exec_fusedSetcc_inv_helper {p : Prod} {w : Width} {form : X86.OpEn}
    {a₁ a₂ : XArg VReg} {v₁ v₂ : Word} {cond : X86.Condition} {dst : VReg}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word} {b : Bool}
    (hform : p.FormOk form)
    (h1 : a₁.valIn ρ mem ctx w = some v₁) (h2 : a₂.valIn ρ mem ctx w = some v₂)
    (hfl : (p.flags w v₁ v₂).test cond = some b)
    (h : Inst.exec ρ mem ctx (.fused (row p.mnemonic w form) [a₁, a₂] (X86.Op.setccM cond) [dst] []) = some (ρ', mem')) :
    ρ' = ρ.insert dst (if b then 1 else 0) ∧ mem' = mem := by
  have hrun := exec_fusedSetcc p (w := w) (form := form) hform (a₁ := a₁) (a₂ := a₂)
    (v₁ := v₁) (v₂ := v₂) (mem := mem) (ctx := ctx) h1 h2 hfl dst
  change Inst.exec ρ mem ctx (.fused (row p.mnemonic w form) [a₁, a₂] (X86.Op.setccM cond) [dst] []) = _ at hrun
  rw [h] at hrun
  injection hrun with hpair
  injection hpair with hρ hm
  exact ⟨hρ, hm⟩

private theorem exec_fused_uses_first_reg {p c : X86.Op} {r1 : VReg} {a2 : XArg VReg} {dst : VReg}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {s1 s2 s3 : X86.Slot}
    (hpb : bindRow p [] [.r r1, a2] = some [.input s1 (.r r1), .input s2 a2])
    (hcb : bindRow c [dst] [] = some [.output s3 dst])
    (h : Inst.exec ρ mem ctx (.fused p [.r r1, a2] c [dst] []) = some (ρ', mem')) :
    ∃ v1, ρ[r1]? = some v1 := by
  simp only [Inst.exec, hpb, hcb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, _, _⟩, hex, _⟩ := h
  exact execBound_uses_defined hex r1 ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩

theorem exec_fusedCmpMR_sete_inv {w : Width} {a b dst : VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.fused (row .cmp w .MR) [.r a, .r b] (X86.Op.setccM .eq) [dst] []) = some (ρ', mem')) :
    ∃ va vb, ρ[a]? = some va ∧ ρ[b]? = some vb ∧
      ρ' = ρ.insert dst (if w.truncate va == w.truncate vb then 1 else 0) ∧ mem' = mem := by
  have hpb : bindRow (row .cmp w .MR) [] [.r a, .r b] =
      some [.input (X86.Table.rmSlot w .read) (.r a), .input (X86.Table.regSlot w .read) (.r b)] := by
    cases w <;> rfl
  have hcb : bindRow (X86.Op.setccM .eq) [dst] [] = some [.output (X86.Table.rmSlot .w8 .write) dst] := rfl
  have hex : ∃ va vb, ρ[a]? = some va ∧ ρ[b]? = some vb := by
    simp only [Inst.exec, hpb, hcb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, _, _⟩, hx, _⟩ := h
    have hdef := execBound_uses_defined hx
    obtain ⟨va, ha⟩ := hdef a ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
    obtain ⟨vb, hb⟩ := hdef b ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
    exact ⟨va, vb, ha, hb⟩
  obtain ⟨va, vb, ha, hb⟩ := hex
  obtain ⟨hρ, hmem⟩ := exec_fusedSetcc_inv_helper (p := Prod.cmp) (w := w) (form := .MR)
    (.inl rfl) (by change ρ[a]? = some va; exact ha) (by change ρ[b]? = some vb; exact hb)
    (cmp_flags_eq w va vb) h
  exact ⟨va, vb, ha, hb, hρ, hmem⟩

theorem exec_matchZeroTest_inv {inst : Inst VReg} {acc res : VReg} {cond : X86.Condition} {needsU8 : Bool}
    (hm : matchZeroTest? inst = some (acc, res, cond, needsU8))
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx inst = some (ρ', mem')) :
    ∃ va, ρ[acc]? = some va ∧ mem' = mem ∧
      let isZero := if needsU8 then (Width.w32.truncate va == 0) else (Width.w8.truncate va == 0)
      let b := match cond with | .eq => isZero | _ => !isZero
      ρ' = ρ.insert res (if b then 1 else 0) := by
  have hcond : ∀ (fl : X86.ByteEval.Flags) (z : Bool) (c : X86.Condition),
      (c = .eq ∨ c = .ne) → fl.test .eq = some z →
      fl.test c = some (match c with | .eq => z | _ => !z) := by
    intro fl z c hc hfl
    rcases hc with rfl | rfl
    · exact hfl
    · exact flags_test_ne_of_eq hfl
  have hneEq : (X86.Op.setccM .ne == X86.Op.setccM .eq) = false := by decide
  cases inst with
  | fused p pargs c defs cargs =>
      cases pargs with
      | cons a1 rest1 =>
          cases a1 with
          | r r1 =>
              cases rest1 with
              | cons a2 rest2 =>
                  cases rest2 with
                  | nil =>
                      cases defs with
                      | cons d defsRest =>
                          cases defsRest with
                          | nil =>
                              cases cargs with
                              | nil =>
                                  cases a2 with
                                  | i c0 =>
                                      unfold matchZeroTest? at hm
                                      by_cases hcond0 : (c0 == 0 && (c == X86.Op.setccM .eq || c == X86.Op.setccM .ne)) = true
                                      · simp only [hcond0, ↓reduceIte] at hm
                                        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond0
                                        obtain ⟨rfl, hcOp⟩ := hcond0
                                        have hcf : (if c == X86.Op.setccM .eq then X86.Condition.eq else .ne) = .eq ∨
                                            (if c == X86.Op.setccM .eq then X86.Condition.eq else .ne) = .ne := by
                                          rcases hcOp with rfl | rfl
                                          · left; simp
                                          · right; simp [hneEq]
                                        have hcEq : c = X86.Op.setccM (if c == X86.Op.setccM .eq then .eq else .ne) := by
                                          rcases hcOp with rfl | rfl
                                          · simp
                                          · simp [hneEq]
                                        by_cases hp1 : (p == row .cmp .w8 .MI) = true
                                        · simp only [hp1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
                                          obtain ⟨hacc, hres, hcondEq, hneeds⟩ := hm
                                          subst hacc hres hneeds
                                          rw [beq_iff_eq] at hp1; subst hp1
                                          rw [hcEq, hcondEq] at h
                                          rw [hcondEq] at hcf
                                          have hcb : bindRow (X86.Op.setccM cond) [d] [] =
                                              some [.output (X86.Table.rmSlot .w8 .write) d] := by
                                            rcases hcf with h' | h' <;> rw [h'] <;> rfl
                                          obtain ⟨va, ha⟩ := exec_fused_uses_first_reg (p := row .cmp .w8 .MI) rfl hcb h
                                          obtain ⟨hρ, hmem⟩ := exec_fusedSetcc_inv_helper (p := Prod.cmp) (w := .w8) (form := .MI)
                                            (.inr (.inr rfl)) (by change ρ[r1]? = some va; exact ha) rfl
                                            (hcond _ _ cond hcf (by simpa [Width.truncate] using cmp_flags_eq .w8 va 0)) h
                                          exact ⟨va, ha, hmem, hρ⟩
                                        · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hm
                                          by_cases hp2 : (p == row .cmp .w32 .MI8 || p == row .cmp .w32 .MI) = true
                                          · simp only [hp2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
                                            obtain ⟨hacc, hres, hcondEq, hneeds⟩ := hm
                                            subst hacc hres hneeds
                                            simp only [Bool.or_eq_true, beq_iff_eq] at hp2
                                            rw [hcEq, hcondEq] at h
                                            rw [hcondEq] at hcf
                                            have hcb : bindRow (X86.Op.setccM cond) [d] [] =
                                                some [.output (X86.Table.rmSlot .w8 .write) d] := by
                                              rcases hcf with h' | h' <;> rw [h'] <;> rfl
                                            rcases hp2 with rfl | rfl
                                            · obtain ⟨va, ha⟩ := exec_fused_uses_first_reg (p := row .cmp .w32 .MI8) rfl hcb h
                                              obtain ⟨hρ, hmem⟩ := exec_fusedSetcc_inv_helper (p := Prod.cmp) (w := .w32) (form := .MI8)
                                                (.inr (.inl rfl)) (by change ρ[r1]? = some va; exact ha) rfl
                                                (hcond _ _ cond hcf (by simpa [Width.truncate] using cmp_flags_eq .w32 va 0)) h
                                              exact ⟨va, ha, hmem, hρ⟩
                                            · obtain ⟨va, ha⟩ := exec_fused_uses_first_reg (p := row .cmp .w32 .MI) rfl hcb h
                                              obtain ⟨hρ, hmem⟩ := exec_fusedSetcc_inv_helper (p := Prod.cmp) (w := .w32) (form := .MI)
                                                (.inr (.inr rfl)) (by change ρ[r1]? = some va; exact ha) rfl
                                                (hcond _ _ cond hcf (by simpa [Width.truncate] using cmp_flags_eq .w32 va 0)) h
                                              exact ⟨va, ha, hmem, hρ⟩
                                          · simp [hp2] at hm
                                      · simp [hcond0] at hm
                                  | r r2 =>
                                      unfold matchZeroTest? at hm
                                      by_cases hcond0 : (r1 == r2 && (c == X86.Op.setccM .eq || c == X86.Op.setccM .ne)) = true
                                      · simp only [hcond0, ↓reduceIte] at hm
                                        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond0
                                        obtain ⟨rfl, hcOp⟩ := hcond0
                                        have hcf : (if c == X86.Op.setccM .eq then X86.Condition.eq else .ne) = .eq ∨
                                            (if c == X86.Op.setccM .eq then X86.Condition.eq else .ne) = .ne := by
                                          rcases hcOp with rfl | rfl
                                          · left; simp
                                          · right; simp [hneEq]
                                        have hcEq : c = X86.Op.setccM (if c == X86.Op.setccM .eq then .eq else .ne) := by
                                          rcases hcOp with rfl | rfl
                                          · simp
                                          · simp [hneEq]
                                        by_cases hp1 : (p == row .test .w8 .MR) = true
                                        · simp only [hp1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
                                          obtain ⟨hacc, hres, hcondEq, hneeds⟩ := hm
                                          subst hacc hres hneeds
                                          rw [beq_iff_eq] at hp1; subst hp1
                                          rw [hcEq, hcondEq] at h
                                          rw [hcondEq] at hcf
                                          have hcb : bindRow (X86.Op.setccM cond) [d] [] =
                                              some [.output (X86.Table.rmSlot .w8 .write) d] := by
                                            rcases hcf with h' | h' <;> rw [h'] <;> rfl
                                          obtain ⟨va, ha⟩ := exec_fused_uses_first_reg (p := row .test .w8 .MR) rfl hcb h
                                          obtain ⟨hρ, hmem⟩ := exec_fusedSetcc_inv_helper (p := Prod.test) (w := .w8) (form := .MR)
                                            (.inl rfl) (by change ρ[r1]? = some va; exact ha)
                                            (by change ρ[r1]? = some va; exact ha)
                                            (hcond _ _ cond hcf (test_flags_zero .w8 va)) h
                                          exact ⟨va, ha, hmem, hρ⟩
                                        · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hm
                                          by_cases hp2 : (p == row .test .w32 .MR) = true
                                          · simp only [hp2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
                                            obtain ⟨hacc, hres, hcondEq, hneeds⟩ := hm
                                            subst hacc hres hneeds
                                            rw [beq_iff_eq] at hp2; subst hp2
                                            rw [hcEq, hcondEq] at h
                                            rw [hcondEq] at hcf
                                            have hcb : bindRow (X86.Op.setccM cond) [d] [] =
                                                some [.output (X86.Table.rmSlot .w8 .write) d] := by
                                              rcases hcf with h' | h' <;> rw [h'] <;> rfl
                                            obtain ⟨va, ha⟩ := exec_fused_uses_first_reg (p := row .test .w32 .MR) rfl hcb h
                                            obtain ⟨hρ, hmem⟩ := exec_fusedSetcc_inv_helper (p := Prod.test) (w := .w32) (form := .MR)
                                              (.inl rfl) (by change ρ[r1]? = some va; exact ha)
                                              (by change ρ[r1]? = some va; exact ha)
                                              (hcond _ _ cond hcf (test_flags_zero .w32 va)) h
                                            exact ⟨va, ha, hmem, hρ⟩
                                          · simp [hp2] at hm
                                      · simp [hcond0] at hm
                                  | m _ => simp [matchZeroTest?] at hm
                              | cons _ _ => simp [matchZeroTest?] at hm
                          | cons _ _ => simp [matchZeroTest?] at hm
                      | nil => simp [matchZeroTest?] at hm
                  | cons _ _ => simp [matchZeroTest?] at hm
              | nil => simp [matchZeroTest?] at hm
          | _ => simp [matchZeroTest?] at hm
      | nil => simp [matchZeroTest?] at hm
  | _ => simp [matchZeroTest?] at hm

/-! ### Low-8-bit ALU homomorphisms -/

private theorem toU8AluOp {mn : X86.Mnemonic} {bop : U8BinOp}
    (h : U8BinOp.ofMnemonic? mn = some bop) :
    ∃ aop : X86.AluOp, mn = aop.mnemonic ∧
      (∀ x y : Word, (Width.w32.truncate (aop.eval x y)).toUInt8 = bop.eval x.toUInt8 y.toUInt8) ∧
      (∀ x y : Word, (bop = .xor ∨ bop = .or ∨ bop = .and) → x.toNat < 256 → y.toNat < 256 →
        (Width.w32.truncate (aop.eval x y)).toNat < 256) ∧
      (∀ x y : Word, bop = .and → y.toNat < 256 →
        (Width.w32.truncate (aop.eval x y)).toNat < 256) := by
  have htr8 : ∀ w : Word, (Width.w32.truncate w).toUInt8 = w.toUInt8 := by
    intro w; apply u8_eq
    rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8]
    simp only [Width.truncate, Width.mask, UInt64.toNat_and]
    rw [show (0xffffffff : Word).toNat = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have htrLt : ∀ w : Word, w.toNat < 256 → (Width.w32.truncate w).toNat < 256 := by
    intro w hw
    simp only [Width.truncate, Width.mask, UInt64.toNat_and]
    rw [show (0xffffffff : Word).toNat = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  cases mn <;> simp only [U8BinOp.ofMnemonic?, Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  · -- add
    refine ⟨.add, rfl, ?_, fun _ _ hc => by simp at hc, fun _ _ hc => by simp at hc⟩
    intro x y; rw [htr8]; apply u8_eq
    simp only [X86.AluOp.eval, U8BinOp.eval, UInt64.toNat_toUInt8, UInt64.toNat_add, UInt8.toNat_add]
    omega
  · -- or
    refine ⟨.or, rfl, ?_, ?_, fun _ _ hc => by simp at hc⟩
    · intro x y; rw [htr8]; apply u8_eq_of_testBit; intro k hk
      simp only [X86.AluOp.eval, U8BinOp.eval, UInt64.toNat_toUInt8, UInt64.toNat_or, UInt8.toNat_or]
      change ((x.toNat ||| y.toNat) % 2 ^ 8).testBit k = ((x.toNat % 2 ^ 8) ||| (y.toNat % 2 ^ 8)).testBit k
      rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      simp [hk]
    · intro x y _ hx hy
      apply htrLt
      simp only [X86.AluOp.eval, UInt64.toNat_or]
      exact Nat.or_lt_two_pow (show x.toNat < 2 ^ 8 from hx) (show y.toNat < 2 ^ 8 from hy)
  · -- and
    refine ⟨.and, rfl, ?_, ?_, ?_⟩
    · intro x y; rw [htr8]; apply u8_eq_of_testBit; intro k hk
      simp only [X86.AluOp.eval, U8BinOp.eval, UInt64.toNat_toUInt8, UInt64.toNat_and, UInt8.toNat_and]
      change ((x.toNat &&& y.toNat) % 2 ^ 8).testBit k = ((x.toNat % 2 ^ 8) &&& (y.toNat % 2 ^ 8)).testBit k
      rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      simp [hk]
    · intro x y _ _ hy
      apply htrLt
      simp only [X86.AluOp.eval, UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt (Nat.and_le_right) hy
    · intro x y _ hy
      apply htrLt
      simp only [X86.AluOp.eval, UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt (Nat.and_le_right) hy
  · -- sub
    refine ⟨.sub, rfl, ?_, fun _ _ hc => by simp at hc, fun _ _ hc => by simp at hc⟩
    intro x y; rw [htr8]; apply u8_eq
    simp only [X86.AluOp.eval, U8BinOp.eval, UInt64.toNat_toUInt8, UInt64.toNat_sub, UInt8.toNat_sub]
    have hx := u64_lt x; have hy := u64_lt y; omega
  · -- xor
    refine ⟨.xor, rfl, ?_, ?_, fun _ _ hc => by simp at hc⟩
    · intro x y; rw [htr8]; apply u8_eq_of_testBit; intro k hk
      simp only [X86.AluOp.eval, U8BinOp.eval, UInt64.toNat_toUInt8, UInt64.toNat_xor, UInt8.toNat_xor]
      change ((x.toNat ^^^ y.toNat) % 2 ^ 8).testBit k = ((x.toNat % 2 ^ 8) ^^^ (y.toNat % 2 ^ 8)).testBit k
      rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      simp [hk]
    · intro x y _ hx hy
      apply htrLt
      simp only [X86.AluOp.eval, UInt64.toNat_xor]
      exact Nat.xor_lt_two_pow (show x.toNat < 2 ^ 8 from hx) (show y.toNat < 2 ^ 8 from hy)

private theorem u8_truncate_spec (w : Word) :
    (Width.w8.truncate w).toUInt8 = w.toUInt8 ∧ (Width.w8.truncate w).toNat < 256 := by
  have h : (Width.w8.truncate w).toNat = w.toNat % 256 := by
    simp only [Width.truncate, Width.mask, UInt64.toNat_and]
    rw [show (0xff : Word).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨u8_eq ?_, by omega⟩
  rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, h, Nat.mod_mod]

private theorem u32_truncate_spec (w : Word) :
    (Width.w32.truncate w).toUInt8 = w.toUInt8 ∧ (w.toNat < 256 → (Width.w32.truncate w).toNat < 256) := by
  have h : (Width.w32.truncate w).toNat = w.toNat % 2 ^ 32 := by
    simp only [Width.truncate, Width.mask, UInt64.toNat_and]
    rw [show (0xffffffff : Word).toNat = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨u8_eq ?_, fun hw => by omega⟩
  rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, h]; omega

private theorem u8_eq_of_u32_eq {x y : Word} (hx : x.toNat < 256) (hy : y.toNat < 256) :
    (Width.w32.truncate x == Width.w32.truncate y) = (x.toUInt8 == y.toUInt8) := by
  have h1 : (Width.w32.truncate x).toNat = x.toNat := by
    simp only [Width.truncate, Width.mask, UInt64.toNat_and]
    rw [show (0xffffffff : Word).toNat = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega
  have h2 : (Width.w32.truncate y).toNat = y.toNat := by
    simp only [Width.truncate, Width.mask, UInt64.toNat_and]
    rw [show (0xffffffff : Word).toNat = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hx8 : x.toUInt8.toNat = x.toNat := by rw [UInt64.toNat_toUInt8]; omega
  have hy8 : y.toUInt8.toNat = y.toNat := by rw [UInt64.toNat_toUInt8]; omega
  by_cases h : x.toNat = y.toNat
  · have he1 : Width.w32.truncate x = Width.w32.truncate y := u64_eq (by omega)
    have he2 : x.toUInt8 = y.toUInt8 := u8_eq (by omega)
    simp [he1, he2]
  · have hne1 : Width.w32.truncate x ≠ Width.w32.truncate y := fun e => h (by have := congrArg UInt64.toNat e; omega)
    have hne2 : x.toUInt8 ≠ y.toUInt8 := fun e => h (by have := congrArg UInt8.toNat e; omega)
    rw [beq_false_of_ne hne1, beq_false_of_ne hne2]

private theorem u8_truncate_eq_u8_eq (x y : Word) :
    (Width.w8.truncate x == Width.w8.truncate y) = (x.toUInt8 == y.toUInt8) := by
  have h1 : (Width.w8.truncate x).toNat = x.toNat % 256 := by
    simp only [Width.truncate, Width.mask, UInt64.toNat_and]
    rw [show (0xff : Word).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (Width.w8.truncate y).toNat = y.toNat % 256 := by
    simp only [Width.truncate, Width.mask, UInt64.toNat_and]
    rw [show (0xff : Word).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  by_cases h : x.toNat % 256 = y.toNat % 256
  · have he1 : Width.w8.truncate x = Width.w8.truncate y := u64_eq (by omega)
    have he2 : x.toUInt8 = y.toUInt8 := u8_eq (by rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8]; exact h)
    simp [he1, he2]
  · have hne1 : Width.w8.truncate x ≠ Width.w8.truncate y := fun e => h (by have := congrArg UInt64.toNat e; omega)
    have hne2 : x.toUInt8 ≠ y.toUInt8 := fun e => h (by have := congrArg UInt8.toNat e; rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8] at this; exact this)
    rw [beq_false_of_ne hne1, beq_false_of_ne hne2]

/-! ### `ScalarInvU8` and `symExecScalarU8_sound` -/

/-- Initial byte map for `LayoutU8` on `(mem₀, dstP, srcP, src2P)`. -/
def layoutInitU8 (L : LayoutU8) (mem₀ : Memory) (dstP srcP src2P : Word) : Nat → Fin 16 → UInt8 :=
  fun r l =>
    if r < L.dstRows.size then
      mem₀.bytes (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat l.val)
    else if r < L.dstRows.size + L.srcCount then
      mem₀.bytes (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (r - L.dstRows.size))
    else
      mem₀.bytes (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat (r - L.dstRows.size - L.srcCount))

/-- Invariant linking concrete scalar state `(ρ, mem)` to symbolic state `st : SymScalarU8`. -/
structure ScalarInvU8 (L : LayoutU8) (dead : List VReg) (ρ₀ : Env) (mem₀ : Memory) (ctx : Word)
    (dstP srcP src2P : Word) (disj : Prop)
    (st : SymScalarU8) (ρ : Env) (mem : Memory) : Prop where
  dagWf : DagWfU8 st.dag
  dagExt : DagExtU8 (initDagU8 L.dstRows.size L.srcCount L.src2Count).1 st.dag
  dstMemSz : st.dstMem.size = L.dstRows.size
  srcNodesSz : st.srcNodes.size = L.srcCount
  src2NodesSz : st.src2Nodes.size = L.src2Count
  dstReadSz : st.dstReadMask.size = L.dstRows.size
  dstWriteSz : st.dstWriteMask.size = L.dstRows.size
  srcReadSz : st.srcReadMask.size = L.srcCount
  src2ReadSz : st.src2ReadMask.size = L.src2Count
  dstPre : L.dstRows.isEmpty = true ∨ ∀ r ∈ L.dst.uses, ρ[r]? = ρ₀[r]?
  srcPre : L.srcCount = 0 ∨ ∀ r ∈ L.src.uses, ρ[r]? = ρ₀[r]?
  src2Pre : L.src2Count = 0 ∨ ∀ r ∈ L.src2.uses, ρ[r]? = ρ₀[r]?
  envDead : ∀ r, r ∉ dead → ρ[r]? = ρ₀[r]?
  perms : mem.readable = mem₀.readable ∧ mem.writable = mem₀.writable
  srcNodesVal : ∀ k (hk : k < L.srcCount),
    st.srcNodes[k]'(by omega) < st.dag.size ∧
    evalDagU8 st.dag (layoutInitU8 L mem₀ dstP srcP src2P) (st.srcNodes[k]'(by omega)) =
      mem₀.bytes (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat k)
  src2NodesVal : ∀ k (hk : k < L.src2Count),
    st.src2Nodes[k]'(by omega) < st.dag.size ∧
    evalDagU8 st.dag (layoutInitU8 L mem₀ dstP srcP src2P) (st.src2Nodes[k]'(by omega)) =
      mem₀.bytes (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat k)
  regsVal : ∀ r id isU8, st.regs.get? r = some (id, isU8) →
    id < st.dag.size ∧
    ∃ w, ρ[r]? = some w ∧
      w.toUInt8 = evalDagU8 st.dag (layoutInitU8 L mem₀ dstP srcP src2P) id ∧
      (isU8 = true → w.toNat < 256)
  dstMemVal : ∀ r (hr : r < L.dstRows.size) (l : Fin 16),
    (st.dstMem[r]'(by omega)).get l < st.dag.size ∧
    mem.bytes (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat l.val) =
      evalDagU8 st.dag (layoutInitU8 L mem₀ dstP srcP src2P) ((st.dstMem[r]'(by omega)).get l)
  memOutside : ∀ p,
    (∀ r < L.dstRows.size, ∀ b < 16, p ≠ dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) →
    mem.bytes p = mem₀.bytes p
  memUnwritten : st.seenDstWrite = false → mem = mem₀
  dstReadPerm : ∀ r (hr : r < L.dstRows.size) (l : Fin 16),
    (st.dstReadMask[r]'(by omega)).get l = true →
    mem₀.readable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat l.val) = true
  dstWritePerm : ∀ r (hr : r < L.dstRows.size) (l : Fin 16),
    (st.dstWriteMask[r]'(by omega)).get l = true →
    mem₀.writable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat l.val) = true
  srcReadPerm : ∀ k (hk : k < L.srcCount),
    st.srcReadMask[k]'(by omega) = true →
    mem₀.readable (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat k) = true
  src2ReadPerm : ∀ k (hk : k < L.src2Count),
    st.src2ReadMask[k]'(by omega) = true →
    mem₀.readable (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat k) = true
  -- When `srcReadAfterDstWrite = true`, `disj` ensures `DstSrcDisjointU8` so `mem` agrees with `mem₀` on `src`
  srcDisjOfAfter : st.srcReadAfterDstWrite = true → disj → DstSrcDisjointU8 L dstP srcP
  -- When `src2ReadAfterDstWrite = false`, every `src2` read happened before any `dst` write!

theorem SymRegsU8.get_set (regs : SymRegsU8) (r r' : VReg) (id : Nat) (isU8 : Bool) :
    (regs.set r id isU8).get? r' = if r' = r then some (id, isU8) else regs.get? r' := by
  unfold SymRegsU8.set SymRegsU8.get?
  by_cases h : r' = r
  · subst h; simp
  · have hne : (r == r') = false := beq_false_of_ne (Ne.symm h)
    simp only [List.find?_cons, hne, h, ↓reduceIte]
    have hfilt : (regs.filter (·.1 != r)).find? (·.1 == r') = regs.find? (·.1 == r') := by
      induction regs with
      | nil => rfl
      | cons p ps ih =>
          by_cases hp : p.1 = r
          · subst hp
            have h2 : (p.1 == r') = false := beq_false_of_ne (Ne.symm h)
            simp [h2, ih]
          · have h1 : (p.1 != r) = true := bne_iff_ne.2 hp
            simp only [List.filter_cons, h1, ↓reduceIte, List.find?_cons]
            cases p.1 == r'
            · exact ih
            · rfl
    rw [hfilt]

theorem symReadMem8_sound {L : LayoutU8} {dead : List VReg} {ρ₀ : Env} {mem₀ : Memory} {ctx : Word}
    {dstP srcP src2P : Word} {disj : Prop}
    {st st1 : SymScalarU8} {ρ : Env} {mem : Memory} {am : Amode VReg} {nid : Nat} {addr v : Word}
    (hok : L.ok = true)
    (hdstP : L.dstRows.isEmpty = true ∨ evalPrefix ρ₀ ctx L.dst = some dstP)
    (hsrcP : L.srcCount = 0 ∨ evalPrefix ρ₀ ctx L.src = some srcP)
    (hsrc2P : L.src2Count = 0 ∨ evalPrefix ρ₀ ctx L.src2 = some src2P)
    (hdisj : disj → DstSrcDisjointU8 L dstP srcP)
    (hinv : ScalarInvU8 L dead ρ₀ mem₀ ctx dstP srcP src2P disj st ρ mem)
    (hread : symReadMem8 L st am = some (nid, st1))
    (ha : evalAmode ρ ctx am = some addr)
    (hm : mem.read? .w8 addr = .ok v)
    (hsrcGuard : st1.srcReadAfterDstWrite = true → disj)
    (hsrc2NoAfter : st1.src2ReadAfterDstWrite = false) :
    nid < st1.dag.size ∧
    v.toUInt8 = evalDagU8 st1.dag (layoutInitU8 L mem₀ dstP srcP src2P) nid ∧
    ScalarInvU8 L dead ρ₀ mem₀ ctx dstP srcP src2P disj st1 ρ mem := by
  have hdstMemSz := hinv.dstMemSz
  have hsrcNodesSz := hinv.srcNodesSz
  have hsrc2NodesSz := hinv.src2NodesSz
  have hdstReadSz := hinv.dstReadSz
  have hsrcReadSz := hinv.srcReadSz
  have hsrc2ReadSz := hinv.src2ReadSz
  obtain ⟨hreadable, rfl⟩ := read_w8_iff.1 hm
  have hreadable0 : mem₀.readable addr = true := by rwa [hinv.perms.1] at hreadable
  unfold symReadMem8 at hread
  cases hdl : L.lookupDstLane am with
  | some rl =>
      rcases rl with ⟨r, lane⟩
      simp only [hdl, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hread
      obtain ⟨id0, hget, hidEq, rfl⟩ := hread
      subst hidEq
      obtain ⟨hamb, hami, hrLt, hdisp⟩ := lookupDstLaneU8_spec hdl
      have hneDst : L.dstRows.isEmpty = false := by
        cases h : L.dstRows.isEmpty with
        | false => rfl
        | true => simp [Array.isEmpty] at h; rw [h] at hrLt; simp at hrLt
      have hdstP0 : evalPrefix ρ₀ ctx L.dst = some dstP := hdstP.resolve_left (by simp [hneDst])
      have hdstPr : evalPrefix ρ ctx L.dst = some dstP :=
        (evalPrefix_congr (hinv.dstPre.resolve_left (by simp [hneDst]))).trans hdstP0
      have haddr : addr = dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat lane.val := by
        rw [evalAmode_eq_evalPrefix, addrPrefix_eq hamb hami, hdstPr] at ha
        simp only [Option.map_some, Option.some.injEq] at ha
        have hse := signExtend32_add_nat_gen (d := am.disp) (oi := L.dstRows[r]!) (k := lane.val)
          (by omega) hdisp
        rw [← ha, hse, UInt64.add_assoc]
      have hget' : (st.dstMem[r]'(by omega)).get lane = id0 := by
        simp only [getRow16Mem?, Array.getElem?_eq_getElem (by omega : r < st.dstMem.size),
          Option.map_some, Option.some.injEq] at hget
        exact hget
      obtain ⟨hidLt, hmemVal⟩ := hinv.dstMemVal r hrLt lane
      rw [hget'] at hidLt hmemVal
      refine ⟨hidLt, ?_, ?_⟩
      · rw [haddr, hmemVal]
        apply u8_eq; rw [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (u8_lt _)]
      · refine { hinv with
          dstReadSz := by
            simp only [markMask16, Array.getElem?_eq_getElem (by omega : r < st.dstReadMask.size)]
            simp [hdstReadSz]
          dstReadPerm := ?_ }
        intro r' hr' l' hl'
        simp only [markMask16, Array.getElem?_eq_getElem (by omega : r < st.dstReadMask.size)] at hl'
        by_cases hrr' : r' = r
        · subst hrr'
          rw [array_get_set!_self st.dstReadMask r' _ (by omega), Row16.get_set] at hl'
          by_cases hll' : l' = lane
          · subst hll'; rwa [← haddr]
          · simp only [hll', ↓reduceIte] at hl'
            exact hinv.dstReadPerm r' hr' l' hl'
        · rw [array_get_set!_ne st.dstReadMask r r' _ (by omega) (Ne.symm hrr')] at hl'
          exact hinv.dstReadPerm r' hr' l' hl'
  | none =>
      simp only [hdl] at hread
      cases hsl : L.lookupSrcByte am with
      | some k =>
          simp only [hsl, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hread
          obtain ⟨id0, hget, hidEq, rfl⟩ := hread
          subst hidEq
          obtain ⟨hsrcNe, hamb, hami, hkLt, hdisp⟩ := lookupSrcByte_spec hsl
          have hsrcP0 : evalPrefix ρ₀ ctx L.src = some srcP := hsrcP.resolve_left hsrcNe
          have hsrcPr : evalPrefix ρ ctx L.src = some srcP :=
            (evalPrefix_congr (hinv.srcPre.resolve_left hsrcNe)).trans hsrcP0
          have haddr : addr = srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat k := by
            rw [evalAmode_eq_evalPrefix, addrPrefix_eq hamb hami, hsrcPr] at ha
            simp only [Option.map_some, Option.some.injEq] at ha
            have hk32 : k < 2 ^ 32 := by
              cases hem : L.dstRows.isEmpty with
              | true => have := (LayoutU8.ok_eq16_props hok hem).1; omega
              | false =>
                  have := (LayoutU8.ok_mem_props hok hem).2.2.2.1.resolve_left hsrcNe; omega
            have hse := signExtend32_add_nat_gen (d := am.disp) (oi := L.srcDisp0) (k := k) hk32 hdisp
            rw [← ha, hse, UInt64.add_assoc]
          have hget' : st.srcNodes[k]'(by omega) = id0 := by
            rw [Array.getElem?_eq_getElem (by omega : k < st.srcNodes.size)] at hget
            exact Option.some.inj hget
          obtain ⟨hidLt, hsrcVal⟩ := hinv.srcNodesVal k hkLt
          rw [hget'] at hidLt hsrcVal
          have hmemEq : mem.bytes addr = mem₀.bytes addr := by
            by_cases hseen : st.seenDstWrite = true
            · have hafter : (st.srcReadAfterDstWrite || st.seenDstWrite) = true := by simp [hseen]
              have hd := hdisj (hsrcGuard hafter)
              exact hinv.memOutside addr (fun r hr b hb => by
                intro heq; rw [haddr] at heq; exact hd r hr b hb k hkLt heq.symm)
            · have hseenF : st.seenDstWrite = false := Bool.eq_false_iff.2 hseen
              rw [hinv.memUnwritten hseenF]
          refine ⟨hidLt, ?_, ?_⟩
          · rw [hmemEq, haddr, hsrcVal]
            apply u8_eq; rw [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (u8_lt _)]
          · refine { hinv with
              srcReadSz := by simp [hsrcReadSz]
              srcReadPerm := ?_
              srcDisjOfAfter := fun _ hd => hdisj hd }
            intro k' hk' hmk'
            dsimp only at hmk'
            by_cases hkk' : k' = k
            · subst hkk'; rwa [← haddr]
            · rw [array_get_set!_ne st.srcReadMask k k' true (by omega) (Ne.symm hkk')] at hmk'
              exact hinv.srcReadPerm k' hk' hmk'
      | none =>
          simp only [hsl] at hread
          cases hs2l : L.lookupSrc2Byte am with
          | none => simp [hs2l] at hread
          | some k =>
              simp only [hs2l, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hread
              obtain ⟨id0, hget, hidEq, rfl⟩ := hread
              subst hidEq
              obtain ⟨hsrc2Ne, hamb, hami, hkLt, hdisp⟩ := lookupSrc2Byte_spec hs2l
              have hsrc2P0 : evalPrefix ρ₀ ctx L.src2 = some src2P := hsrc2P.resolve_left hsrc2Ne
              have hsrc2Pr : evalPrefix ρ ctx L.src2 = some src2P :=
                (evalPrefix_congr (hinv.src2Pre.resolve_left hsrc2Ne)).trans hsrc2P0
              have haddr : addr = src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat k := by
                rw [evalAmode_eq_evalPrefix, addrPrefix_eq hamb hami, hsrc2Pr] at ha
                simp only [Option.map_some, Option.some.injEq] at ha
                have hk32 : k < 2 ^ 32 := by
                  cases hem : L.dstRows.isEmpty with
                  | true => have := (LayoutU8.ok_eq16_props hok hem).2.1; omega
                  | false =>
                      have := (LayoutU8.ok_mem_props hok hem).2.2.2.2.resolve_left hsrc2Ne; omega
                have hse := signExtend32_add_nat_gen (d := am.disp) (oi := L.src2Disp0) (k := k) hk32 hdisp
                rw [← ha, hse, UInt64.add_assoc]
              have hget' : st.src2Nodes[k]'(by omega) = id0 := by
                rw [Array.getElem?_eq_getElem (by omega : k < st.src2Nodes.size)] at hget
                exact Option.some.inj hget
              obtain ⟨hidLt, hsrc2Val⟩ := hinv.src2NodesVal k hkLt
              rw [hget'] at hidLt hsrc2Val
              have hseenF : st.seenDstWrite = false := by
                simp only [Bool.or_eq_false_iff] at hsrc2NoAfter
                exact hsrc2NoAfter.2
              have hmemEq : mem = mem₀ := hinv.memUnwritten hseenF
              refine ⟨hidLt, ?_, ?_⟩
              · rw [hmemEq, haddr, hsrc2Val]
                apply u8_eq; rw [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (u8_lt _)]
              · refine { hinv with
                  src2ReadSz := by simp [hsrc2ReadSz]
                  src2ReadPerm := ?_ }
                intro k' hk' hmk'
                dsimp only at hmk'
                by_cases hkk' : k' = k
                · subst hkk'; rwa [← haddr]
                · rw [array_get_set!_ne st.src2ReadMask k k' true (by omega) (Ne.symm hkk')] at hmk'
                  exact hinv.src2ReadPerm k' hk' hmk'

/-! ### Additional scalar inversion lemmas for `mov32` and `alu32` -/

private theorem exec_mov32RM_reg_inv {x y : VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op mov32RM [x] [.r y]) = some (ρ', mem')) :
    ∃ vy, ρ[y]? = some vy ∧ ρ' = ρ.insert x (Width.w32.truncate vy) ∧ mem' = mem := by
  have hb : bindRow mov32RM [x] [.r y] =
      some [.output (X86.Table.regSlot .w32 .write) x, .input (X86.Table.rmSlot .w32 .read) (.r y)] := rfl
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, _, _⟩, hex, hret⟩ := h; cases hret
  obtain ⟨vy, hy⟩ := execBound_uses_defined hex y
    ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
  have hrun := exec_mov32R (x := x) (y := y) (mem := mem) (ctx := ctx) hy
  change Inst.exec ρ mem ctx (.op mov32RM [x] [.r y]) = _ at hrun
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, hex] at hrun
  cases hrun
  exact ⟨vy, hy, rfl, rfl⟩

private theorem exec_mov32MR_reg {ρ : Env} {mem : Memory} {ctx : Word} {x y : VReg} {vy : Word}
    (hy : ρ[y]? = some vy) :
    Inst.exec ρ mem ctx (.op mov32MR [x] [.r y]) = some (ρ.insert x (Width.w32.truncate vy), mem) := by
  obtain ⟨rx, ry, core, hmem, hry, h⟩ := out_in_reg (o := mov32MR) (ctx := ctx) (mem := mem) (x := x)
    (s₁ := X86.Table.rmSlot .w32 .write) (s₂ := X86.Table.regSlot .w32 .read) rfl hy
  rw [h]
  row_simp [mov32MR, hmem, hry]

private theorem exec_mov32MR_reg_inv {x y : VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op mov32MR [x] [.r y]) = some (ρ', mem')) :
    ∃ vy, ρ[y]? = some vy ∧ ρ' = ρ.insert x (Width.w32.truncate vy) ∧ mem' = mem := by
  have hb : bindRow mov32MR [x] [.r y] =
      some [.output (X86.Table.rmSlot .w32 .write) x, .input (X86.Table.regSlot .w32 .read) (.r y)] := rfl
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, _, _⟩, hex, hret⟩ := h; cases hret
  obtain ⟨vy, hy⟩ := execBound_uses_defined hex y
    ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
  have hrun := exec_mov32MR_reg (x := x) (y := y) (mem := mem) (ctx := ctx) hy
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, hex] at hrun
  cases hrun
  exact ⟨vy, hy, rfl, rfl⟩

private theorem exec_mov32MI_imm {ρ : Env} {mem : Memory} {ctx : Word} (x : VReg) (c : Word) :
    Inst.exec ρ mem ctx (.op mov32MI [x] [.i c]) = some (ρ.insert x (Width.w32.truncate c), mem) := by
  have hb : bindRow mov32MI [x] [.i c] =
      some [.output (X86.Table.rmSlot .w32 .write) x, .input (X86.Table.immSlot .imm32 .w32) (.i c)] := rfl
  obtain ⟨bR, margs, core, hmap, hass, hsl, hmem, hctx, htk, htkm, huse, hout, hrun⟩ :=
    op_run (ρ := ρ) (mem := mem) (ctx := ctx) hb (by simp [Bound.need, Bound.fixed?, scratch, XArg.regs])
      (by simp [Bound.uses, XArg.regs]) List.nodup_nil (by simp [Bound.fixed?])
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_output, Bound.map_fst_eq_input_i] at hmap
  obtain ⟨_, _, rfl, ⟨rx, rfl⟩, _, _, rfl, rfl, rfl⟩ := hmap
  simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at hsl
  subst hsl
  rw [hrun]
  row_simp [mov32MI, hmem, X86.Table.moveImm, X86.Table.fullImm, X86.Table.ImmKind.argKind]

private theorem exec_alu32MR_inv {aop : X86.AluOp} {x a b : VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op { mn := aop.mnemonic, w := .w32, form := .MR } [x] [.r a, .r b]) = some (ρ', mem')) :
    ∃ va vb, ρ[a]? = some va ∧ ρ[b]? = some vb ∧
      ρ' = ρ.insert x (Width.w32.truncate (aop.eval va vb)) ∧ mem' = mem := by
  have hb : bindRow { mn := aop.mnemonic, w := .w32, form := .MR } [x] [.r a, .r b] =
      some [.tied (X86.Table.rmSlot .w32 .readWrite) a x, .input (X86.Table.regSlot .w32 .read) (.r b)] :=
    (aluBind aop .w32 .MR _ _).trans rfl
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, _, _⟩, hex, hret⟩ := h; cases hret
  have hdef := execBound_uses_defined hex
  obtain ⟨va, ha⟩ := hdef a ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simp [Bound.uses]⟩
  obtain ⟨vb, hb'⟩ := hdef b ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
  have hrun := exec_aluR aop (.inl rfl) (x := x) (mem := mem) (ctx := ctx) ha hb'
  simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, hex] at hrun
  cases hrun
  exact ⟨va, vb, ha, hb', rfl, rfl⟩

private theorem exec_alu32MI_inv {aop : X86.AluOp} {form : X86.OpEn} (hf : form = .MI8 ∨ form = .MI)
    {x a : VReg} {c : Word} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op { mn := aop.mnemonic, w := .w32, form } [x] [.r a, .i c]) = some (ρ', mem')) :
    ∃ va, ρ[a]? = some va ∧
      ρ' = ρ.insert x (Width.w32.truncate (aop.eval va c)) ∧ mem' = mem := by
  have hdef : ∃ va, ρ[a]? = some va := by
    rcases hf with rfl | rfl
    · have hb : bindRow { mn := aop.mnemonic, w := .w32, form := .MI8 } [x] [.r a, .i c] =
          some [.tied (X86.Table.rmSlot .w32 .readWrite) a x, .input (X86.Table.immSlot .imm8 .w32) (.i c)] :=
        (aluBind aop .w32 .MI8 _ _).trans rfl
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
      obtain ⟨⟨_, _, _⟩, hex, _⟩ := h
      exact execBound_uses_defined hex a ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simp [Bound.uses]⟩
    · have hb : bindRow { mn := aop.mnemonic, w := .w32, form := .MI } [x] [.r a, .i c] =
          some [.tied (X86.Table.rmSlot .w32 .readWrite) a x, .input (X86.Table.immSlot .imm32 .w32) (.i c)] :=
        (aluBind aop .w32 .MI _ _).trans rfl
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
      obtain ⟨⟨_, _, _⟩, hex, _⟩ := h
      exact execBound_uses_defined hex a ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simp [Bound.uses]⟩
  obtain ⟨va, ha⟩ := hdef
  have hrun := exec_aluI aop (.inl rfl) hf (x := x) (mem := mem) (ctx := ctx) c ha
  rw [h] at hrun
  injection hrun with hp; injection hp with hρ hm
  exact ⟨va, ha, hρ, hm⟩

/-! ### `ScalarInvU8` preservation helpers & `symStepScalarU8_sound` -/

private theorem scalarInv_extend_dag {L : LayoutU8} {dead : List VReg} {ρ₀ : Env} {mem₀ : Memory} {ctx : Word}
    {dstP srcP src2P : Word} {disj : Prop} {st : SymScalarU8} {ρ : Env} {mem : Memory}
    (hinv : ScalarInvU8 L dead ρ₀ mem₀ ctx dstP srcP src2P disj st ρ mem)
    {dag' : LaneDagU8} (hwf' : DagWfU8 dag') (hext : DagExtU8 st.dag dag') :
    ScalarInvU8 L dead ρ₀ mem₀ ctx dstP srcP src2P disj { st with dag := dag' } ρ mem :=
  { hinv with
    dagWf := hwf'
    dagExt := hinv.dagExt.trans hext
    srcNodesVal := fun k hk =>
      let ⟨hlt, hev⟩ := hinv.srcNodesVal k hk
      ⟨Nat.lt_of_lt_of_le hlt hext.le, (evalDagU8_ext hinv.dagWf hwf' hext _ _ hlt).trans hev⟩
    src2NodesVal := fun k hk =>
      let ⟨hlt, hev⟩ := hinv.src2NodesVal k hk
      ⟨Nat.lt_of_lt_of_le hlt hext.le, (evalDagU8_ext hinv.dagWf hwf' hext _ _ hlt).trans hev⟩
    regsVal := fun r nid isU8 hg =>
      let ⟨hlt, w, hr, hv, hu8⟩ := hinv.regsVal r nid isU8 hg
      ⟨Nat.lt_of_lt_of_le hlt hext.le, w, hr, hv.trans (evalDagU8_ext hinv.dagWf hwf' hext _ _ hlt).symm, hu8⟩
    dstMemVal := fun r hr l =>
      let ⟨hlt, hev⟩ := hinv.dstMemVal r hr l
      ⟨Nat.lt_of_lt_of_le hlt hext.le, hev.trans (evalDagU8_ext hinv.dagWf hwf' hext _ _ hlt).symm⟩ }

private theorem scalarInv_set_reg {L : LayoutU8} {dead : List VReg} {ρ₀ : Env} {mem₀ : Memory} {ctx : Word}
    {dstP srcP src2P : Word} {disj : Prop} {st : SymScalarU8} {ρ : Env} {mem : Memory}
    (hinv : ScalarInvU8 L dead ρ₀ mem₀ ctx dstP srcP src2P disj st ρ mem)
    {dst : VReg} {nid : Nat} {isU8 : Bool} {w : Word}
    (hdstDead : dst ∈ dead)
    (hdstPre : L.dstRows.isEmpty = true ∨ dst ∉ L.dst.uses)
    (hsrcPre : L.srcCount = 0 ∨ dst ∉ L.src.uses)
    (hsrc2Pre : L.src2Count = 0 ∨ dst ∉ L.src2.uses)
    (hnid : nid < st.dag.size)
    (hw : w.toUInt8 = evalDagU8 st.dag (layoutInitU8 L mem₀ dstP srcP src2P) nid)
    (hu8 : isU8 = true → w.toNat < 256) :
    ScalarInvU8 L dead ρ₀ mem₀ ctx dstP srcP src2P disj
      { st with regs := st.regs.set dst nid isU8 } (ρ.insert dst w) mem :=
  { hinv with
    dstPre := by
      by_cases h0 : L.dstRows.isEmpty = true
      · exact .inl h0
      · exact .inr fun r hr => by
          rw [env_insert_ne (fun e => by subst e; exact (hdstPre.resolve_left h0) hr)]
          exact (hinv.dstPre.resolve_left h0) r hr
    srcPre := by
      by_cases h0 : L.srcCount = 0
      · exact .inl h0
      · exact .inr fun r hr => by
          rw [env_insert_ne (fun e => by subst e; exact (hsrcPre.resolve_left h0) hr)]
          exact (hinv.srcPre.resolve_left h0) r hr
    src2Pre := by
      by_cases h0 : L.src2Count = 0
      · exact .inl h0
      · exact .inr fun r hr => by
          rw [env_insert_ne (fun e => by subst e; exact (hsrc2Pre.resolve_left h0) hr)]
          exact (hinv.src2Pre.resolve_left h0) r hr
    envDead := envDead_insert hinv.envDead hdstDead
    regsVal := fun r id' u8' hg => by
      rw [SymRegsU8.get_set] at hg
      by_cases hrd : r = dst
      · subst hrd
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        exact ⟨hnid, w, by simp, hw, hu8⟩
      · simp only [hrd, ↓reduceIte] at hg
        obtain ⟨hlt, w', hr', hw', hu8'⟩ := hinv.regsVal r id' u8' hg
        exact ⟨hlt, w', by rw [env_insert_ne (Ne.symm hrd)]; exact hr', hw', hu8'⟩ }

private theorem scalarInv_write_dst {L : LayoutU8} {dead : List VReg} {ρ₀ : Env} {mem₀ : Memory} {ctx : Word}
    {dstP srcP src2P : Word} {disj : Prop} {st : SymScalarU8} {ρ : Env} {mem mem' : Memory}
    (hok : L.ok = true)
    (hdstP : L.dstRows.isEmpty = true ∨ evalPrefix ρ₀ ctx L.dst = some dstP)
    (hinv : ScalarInvU8 L dead ρ₀ mem₀ ctx dstP srcP src2P disj st ρ mem)
    {am : Amode VReg} {r : Nat} {lane : Fin 16} {nid : Nat} {addr val : Word}
    (hdl : L.lookupDstLane am = some (r, lane))
    (ha : evalAmode ρ ctx am = some addr)
    (hw : mem.write? .w8 addr val = .ok mem')
    (hnid : nid < st.dag.size)
    (hval : val.toUInt8 = evalDagU8 st.dag (layoutInitU8 L mem₀ dstP srcP src2P) nid) :
    ScalarInvU8 L dead ρ₀ mem₀ ctx dstP srcP src2P disj
      { st with
        dstMem := setRow16Mem st.dstMem r lane nid
        dstWriteMask := markMask16 st.dstWriteMask r lane
        seenDstWrite := true } ρ mem' := by
  have hdstMemSz := hinv.dstMemSz
  have hdstWriteSz := hinv.dstWriteSz
  obtain ⟨hamb, hami, hrLt, hdisp⟩ := lookupDstLaneU8_spec hdl
  have hneDst : L.dstRows.isEmpty = false := by
    cases h : L.dstRows.isEmpty with
    | false => rfl
    | true => simp [Array.isEmpty] at h; rw [h] at hrLt; simp at hrLt
  have hdstP0 : evalPrefix ρ₀ ctx L.dst = some dstP := hdstP.resolve_left (by simp [hneDst])
  have hdstPr : evalPrefix ρ ctx L.dst = some dstP :=
    (evalPrefix_congr (hinv.dstPre.resolve_left (by simp [hneDst]))).trans hdstP0
  have haddr : addr = dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat lane.val := by
    rw [evalAmode_eq_evalPrefix, addrPrefix_eq hamb hami, hdstPr] at ha
    simp only [Option.map_some, Option.some.injEq] at ha
    have hse := signExtend32_add_nat_gen (d := am.disp) (oi := L.dstRows[r]!) (k := lane.val) (by omega) hdisp
    rw [← ha, hse, UInt64.add_assoc]
  obtain ⟨hwrit, rfl⟩ := write_w8_iff.1 hw
  have hwrit0 : mem₀.writable addr = true := by rwa [hinv.perms.2] at hwrit
  have hro : rowOffsOk L.dstRows = true := (LayoutU8.ok_mem_props hok hneDst).1
  have hbAt : (mem.writeByte addr val.toUInt8).bytes addr = val.toUInt8 := by
    simp [X86.Memory.writeByte]
  have hbOther : ∀ p, p ≠ addr → (mem.writeByte addr val.toUInt8).bytes p = mem.bytes p := fun p hne => by
    simp [X86.Memory.writeByte, hne]
  refine { hinv with
    dstMemSz := by
      simp only [setRow16Mem, Array.getElem?_eq_getElem (by omega : r < st.dstMem.size)]
      simp [hdstMemSz]
    dstWriteSz := by
      simp only [markMask16, Array.getElem?_eq_getElem (by omega : r < st.dstWriteMask.size)]
      simp [hdstWriteSz]
    perms := hinv.perms
    dstMemVal := ?_
    memOutside := ?_
    memUnwritten := fun h => by cases h
    dstWritePerm := ?_ }
  · intro r' hr' l'
    simp only [setRow16Mem, Array.getElem?_eq_getElem (by omega : r < st.dstMem.size)]
    by_cases hrr' : r' = r
    · subst hrr'
      rw [array_get_set!_self st.dstMem r' _ (by omega), Row16.get_set]
      by_cases hll' : l' = lane
      · subst hll'
        simp only [↓reduceIte]
        exact ⟨hnid, by rw [← haddr, hbAt, hval]⟩
      · simp only [hll', ↓reduceIte]
        have hneAddr : dstP + X86.signExtend32 (L.dstRows[r']!).toUInt32 + UInt64.ofNat l'.val ≠ addr := by
          rw [haddr]
          intro heq
          have hsub := congrArg (· - (dstP + X86.signExtend32 (L.dstRows[r']!).toUInt32)) heq
          rw [UInt64.add_comm _ (UInt64.ofNat l'.val), UInt64.add_comm _ (UInt64.ofNat lane.val),
              UInt64.add_sub_cancel, UInt64.add_sub_cancel] at hsub
          have hnat := congrArg UInt64.toNat hsub
          simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : l'.val < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : lane.val < 2 ^ 64)] at hnat
          exact hll' (Fin.ext hnat)
        rw [hbOther _ hneAddr]
        exact hinv.dstMemVal r' hr' l'
    · rw [array_get_set!_ne st.dstMem r r' _ (by omega) (Ne.symm hrr')]
      have hneAddr : dstP + X86.signExtend32 (L.dstRows[r']!).toUInt32 + UInt64.ofNat l'.val ≠ addr := by
        rw [haddr]
        exact rowOffsOk_disjoint hro dstP hr' hrLt hrr' l'.isLt lane.isLt
      rw [hbOther _ hneAddr]
      exact hinv.dstMemVal r' hr' l'
  · intro p hp
    have hne : p ≠ addr := by
      rw [haddr]; exact hp r hrLt lane.val lane.isLt
    rw [hbOther p hne]
    exact hinv.memOutside p hp
  · intro r' hr' l' hl'
    simp only [markMask16, Array.getElem?_eq_getElem (by omega : r < st.dstWriteMask.size)] at hl'
    by_cases hrr' : r' = r
    · subst hrr'
      rw [array_get_set!_self st.dstWriteMask r' _ (by omega), Row16.get_set] at hl'
      by_cases hll' : l' = lane
      · subst hll'; rwa [← haddr]
      · simp only [hll', ↓reduceIte] at hl'
        exact hinv.dstWritePerm r' hr' l' hl'
    · rw [array_get_set!_ne st.dstWriteMask r r' _ (by omega) (Ne.symm hrr')] at hl'
      exact hinv.dstWritePerm r' hr' l' hl'

theorem symStepScalarU8_sound {L : LayoutU8} {dead : List VReg} {ρ₀ : Env} {mem₀ : Memory} {ctx : Word}
    {dstP srcP src2P : Word} {disj : Prop}
    {st st' : SymScalarU8} {inst : Inst VReg} {ρ ρ' : Env} {mem mem' : Memory}
    (hok : L.ok = true)
    (hdstP : L.dstRows.isEmpty = true ∨ evalPrefix ρ₀ ctx L.dst = some dstP)
    (hsrcP : L.srcCount = 0 ∨ evalPrefix ρ₀ ctx L.src = some srcP)
    (hsrc2P : L.src2Count = 0 ∨ evalPrefix ρ₀ ctx L.src2 = some src2P)
    (hdisj : disj → DstSrcDisjointU8 L dstP srcP)
    (hdead : ∀ d ∈ inst.defs, d ∈ dead)
    (hdstSafe : L.dstRows.isEmpty = true ∨ ∀ r ∈ L.dst.uses, r ∉ inst.defs)
    (hsrcSafe : L.srcCount = 0 ∨ ∀ r ∈ L.src.uses, r ∉ inst.defs)
    (hsrc2Safe : L.src2Count = 0 ∨ ∀ r ∈ L.src2.uses, r ∉ inst.defs)
    (hinv : ScalarInvU8 L dead ρ₀ mem₀ ctx dstP srcP src2P disj st ρ mem)
    (hsym : symStepScalarU8 L st inst = some st')
    (hex : inst.exec ρ mem ctx = some (ρ', mem'))
    (hsrcGuard : st'.srcReadAfterDstWrite = true → disj)
    (hsrc2NoAfter : st'.src2ReadAfterDstWrite = false) :
    ScalarInvU8 L dead ρ₀ mem₀ ctx dstP srcP src2P disj st' ρ' mem' := by
  have hdefSafe : ∀ (d : VReg), d ∈ inst.defs →
      d ∈ dead ∧ (L.dstRows.isEmpty = true ∨ d ∉ L.dst.uses) ∧
      (L.srcCount = 0 ∨ d ∉ L.src.uses) ∧ (L.src2Count = 0 ∨ d ∉ L.src2.uses) := by
    intro d hd
    exact ⟨hdead d hd,
           hdstSafe.imp_right fun hs h => hs d h hd,
           hsrcSafe.imp_right fun hs h => hs d h hd,
           hsrc2Safe.imp_right fun hs h => hs d h hd⟩
  cases inst with
  | zero dst =>
      simp only [symStepScalarU8, Option.some.injEq] at hsym
      subst hsym
      rw [exec_zero] at hex; injection hex with hp; injection hp with hρ hm; subst hρ hm
      obtain ⟨hd1, hd2, hd3, hd4⟩ := hdefSafe dst (by simp [Inst.defs])
      obtain ⟨hlt, hwf', hext, hev⟩ := mkConst_spec hinv.dagWf 0 (layoutInitU8 L mem₀ dstP srcP src2P)
      have hinv1 := scalarInv_extend_dag hinv hwf' hext
      exact scalarInv_set_reg hinv1 hd1 hd2 hd3 hd4 hlt (by rw [hev]; rfl) (fun _ => by decide)
  | move dst src =>
      simp only [symStepScalarU8, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨⟨nid, isU8⟩, hget, rfl⟩ := hsym
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨v, hv, rfl, rfl⟩ := hex
      obtain ⟨hd1, hd2, hd3, hd4⟩ := hdefSafe dst (by simp [Inst.defs])
      obtain ⟨hlt, w, hr, hw, hu8⟩ := hinv.regsVal src nid isU8 hget
      rw [hv] at hr; injection hr with hr; subst hr
      exact scalarInv_set_reg hinv hd1 hd2 hd3 hd4 hlt hw hu8
  | op o defs args =>
      cases defs with
      | nil =>
          cases args with
          | cons a1 rest1 =>
              cases a1 with
              | m am =>
                  cases rest1 with
                  | cons a2 rest2 =>
                      cases rest2 with
                      | nil =>
                          cases a2 with
                          | r src =>
                              simp only [symStepScalarU8] at hsym
                              by_cases ho : (o == mov8StoreR) = true
                              · simp only [ho, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                rw [beq_iff_eq] at ho; subst ho
                                obtain ⟨⟨r, lane⟩, hdl, ⟨nid, u8⟩, hget, rfl⟩ := hsym
                                obtain ⟨addr, vy, ha, hy, hw, rfl⟩ := exec_mov8MR_store_inv hex
                                obtain ⟨hlt, w, hr, hval, _⟩ := hinv.regsVal src nid u8 hget
                                rw [hy] at hr; injection hr with hr; subst hr
                                exact scalarInv_write_dst hok hdstP hinv hdl ha hw hlt hval
                              · simp [ho] at hsym
                          | i c =>
                              simp only [symStepScalarU8] at hsym
                              by_cases ho : (o == mov8StoreI) = true
                              · simp only [ho, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                rw [beq_iff_eq] at ho; subst ho
                                obtain ⟨⟨r, lane⟩, hdl, rfl⟩ := hsym
                                obtain ⟨addr, ha, hw, rfl⟩ := exec_mov8MI_store_inv hex
                                obtain ⟨hlt, hwf', hext, hev⟩ := mkConst_spec hinv.dagWf c.toUInt8 (layoutInitU8 L mem₀ dstP srcP src2P)
                                have hinv1 := scalarInv_extend_dag hinv hwf' hext
                                exact scalarInv_write_dst hok hdstP hinv1 hdl ha hw hlt hev.symm
                              · simp [ho] at hsym
                          | m _ => simp [symStepScalarU8] at hsym
                      | cons _ _ => simp [symStepScalarU8] at hsym
                  | nil => simp [symStepScalarU8] at hsym
              | _ => simp [symStepScalarU8] at hsym
          | nil => simp [symStepScalarU8] at hsym
      | cons dst drest =>
          cases drest with
          | cons _ _ => simp [symStepScalarU8] at hsym
          | nil =>
              cases args with
              | nil => simp [symStepScalarU8] at hsym
              | cons a1 rest1 =>
                  cases rest1 with
                  | nil =>
                      cases a1 with
                      | r src =>
                          simp only [symStepScalarU8] at hsym
                          obtain ⟨hd1, hd2, hd3, hd4⟩ := hdefSafe dst (by simp [Inst.defs])
                          by_cases ho1 : (o == movzx8Row) = true
                          · simp only [ho1, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                            rw [beq_iff_eq] at ho1; subst ho1
                            obtain ⟨⟨nid, u8⟩, hget, rfl⟩ := hsym
                            obtain ⟨vy, hy, rfl, rfl⟩ := exec_movzx8Reg_inv hex
                            obtain ⟨hlt, w, hr, hw, _⟩ := hinv.regsVal src nid u8 hget
                            rw [hy] at hr; injection hr with hr; subst hr
                            obtain ⟨htr8, htrLt⟩ := u8_truncate_spec vy
                            exact scalarInv_set_reg hinv hd1 hd2 hd3 hd4 hlt (htr8.trans hw) (fun _ => htrLt)
                          · simp only [ho1, Bool.false_eq_true, ↓reduceIte] at hsym
                            by_cases ho2 : (o == mov32RM || o == mov32MR) = true
                            · simp only [ho2, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                              obtain ⟨⟨nid, u8⟩, hget, rfl⟩ := hsym
                              simp only [Bool.or_eq_true, beq_iff_eq] at ho2
                              obtain ⟨hlt, w, hr, hw, hu8⟩ := hinv.regsVal src nid u8 hget
                              rcases ho2 with rfl | rfl
                              · obtain ⟨vy, hy, rfl, rfl⟩ := exec_mov32RM_reg_inv hex
                                rw [hy] at hr; injection hr with hr; subst hr
                                obtain ⟨htr8, htrLt⟩ := u32_truncate_spec vy
                                exact scalarInv_set_reg hinv hd1 hd2 hd3 hd4 hlt (htr8.trans hw) (fun h => htrLt (hu8 h))
                              · obtain ⟨vy, hy, rfl, rfl⟩ := exec_mov32MR_reg_inv hex
                                rw [hy] at hr; injection hr with hr; subst hr
                                obtain ⟨htr8, htrLt⟩ := u32_truncate_spec vy
                                exact scalarInv_set_reg hinv hd1 hd2 hd3 hd4 hlt (htr8.trans hw) (fun h => htrLt (hu8 h))
                            · simp [ho2] at hsym
                      | i c =>
                          simp only [symStepScalarU8] at hsym
                          obtain ⟨hd1, hd2, hd3, hd4⟩ := hdefSafe dst (by simp [Inst.defs])
                          by_cases ho : (o == mov32OI || o == mov32MI) = true
                          · simp only [ho, ↓reduceIte, Option.some.injEq] at hsym
                            subst hsym
                            simp only [Bool.or_eq_true, beq_iff_eq] at ho
                            have hres : ρ' = ρ.insert dst (Width.w32.truncate c) ∧ mem' = mem := by
                              rcases ho with rfl | rfl
                              · have hrun := exec_movImm (w := .w32) (form := .OI) (.inl ⟨rfl, rfl⟩) (ρ := ρ) (mem := mem) (ctx := ctx) dst c
                                change Inst.exec ρ mem ctx (.op mov32OI [dst] [.i c]) = _ at hrun
                                rw [hex] at hrun; injection hrun with hp; injection hp with h1 h2; exact ⟨h1, h2⟩
                              · have hrun := exec_mov32MI_imm (ρ := ρ) (mem := mem) (ctx := ctx) dst c
                                rw [hex] at hrun; injection hrun with hp; injection hp with h1 h2; exact ⟨h1, h2⟩
                            obtain ⟨rfl, rfl⟩ := hres
                            obtain ⟨hlt, hwf', hext, hev⟩ := mkConst_spec hinv.dagWf c.toUInt8 (layoutInitU8 L mem₀ dstP srcP src2P)
                            have hinv1 := scalarInv_extend_dag hinv hwf' hext
                            obtain ⟨htr8, htrLt⟩ := u32_truncate_spec c
                            exact scalarInv_set_reg hinv1 hd1 hd2 hd3 hd4 hlt (htr8.trans hev.symm)
                              (fun hc => htrLt (of_decide_eq_true hc))
                          · simp [ho] at hsym
                      | m am =>
                          simp only [symStepScalarU8] at hsym
                          obtain ⟨hd1, hd2, hd3, hd4⟩ := hdefSafe dst (by simp [Inst.defs])
                          by_cases ho : (o == movzx8Row) = true
                          · simp only [ho, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                            rw [beq_iff_eq] at ho; subst ho
                            obtain ⟨⟨nid, st1⟩, hread, rfl⟩ := hsym
                            obtain ⟨addr, v, ha, hm, rfl, rfl⟩ := exec_movzx8Load_inv hex
                            obtain ⟨hlt, hv, hinv1⟩ := symReadMem8_sound hok hdstP hsrcP hsrc2P hdisj hinv hread ha hm
                              hsrcGuard hsrc2NoAfter
                            obtain ⟨htr8, htrLt⟩ := u8_truncate_spec v
                            exact scalarInv_set_reg hinv1 hd1 hd2 hd3 hd4 hlt (htr8.trans hv) (fun _ => htrLt)
                          · simp [ho] at hsym
                  | cons a2 rest2 =>
                      cases rest2 with
                      | cons _ _ => simp [symStepScalarU8] at hsym
                      | nil =>
                          cases a1 with
                          | r a =>
                              cases a2 with
                              | r b =>
                                  simp only [symStepScalarU8] at hsym
                                  obtain ⟨hd1, hd2, hd3, hd4⟩ := hdefSafe dst (by simp [Inst.defs])
                                  by_cases ho : (o.w == .w32 && o.src == .w32 && o.form == .MR) = true
                                  · simp only [ho, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                    simp only [Bool.and_eq_true, beq_iff_eq] at ho
                                    obtain ⟨⟨hw32, hsrc32⟩, hmr⟩ := ho
                                    obtain ⟨bop, hbop, ⟨ia, u8a⟩, hga, ⟨ib, u8b⟩, hgb, rfl⟩ := hsym
                                    obtain ⟨aop, hmn, heval8, hu8Bin, _⟩ := toU8AluOp hbop
                                    have hoEq : o = { mn := aop.mnemonic, w := .w32, form := .MR } := by
                                      cases o; simp only at hw32 hsrc32 hmr hmn; subst hw32 hsrc32 hmr hmn; rfl
                                    rw [hoEq] at hex
                                    obtain ⟨va, vb, ha, hb, rfl, rfl⟩ := exec_alu32MR_inv hex
                                    obtain ⟨hlta, wa, hra, hwa, hu8a⟩ := hinv.regsVal a ia u8a hga
                                    obtain ⟨hltb, wb, hrb, hwb, hu8b⟩ := hinv.regsVal b ib u8b hgb
                                    rw [ha] at hra; injection hra with hra; subst hra
                                    rw [hb] at hrb; injection hrb with hrb; subst hrb
                                    obtain ⟨hlt, hwf', hext, hev⟩ := mkBin_spec hinv.dagWf bop hlta hltb (layoutInitU8 L mem₀ dstP srcP src2P)
                                    have hinv1 := scalarInv_extend_dag hinv hwf' hext
                                    refine scalarInv_set_reg hinv1 hd1 hd2 hd3 hd4 hlt ?_ ?_
                                    · rw [heval8, hwa, hwb, hev]
                                    · intro hflag
                                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hflag
                                      obtain ⟨⟨hbopCases, hua⟩, hub⟩ := hflag
                                      have hcases : bop = .xor ∨ bop = .or ∨ bop = .and := by
                                        rcases hbopCases with (h | h) | h
                                        · exact .inl h
                                        · exact .inr (.inl h)
                                        · exact .inr (.inr h)
                                      exact hu8Bin va vb hcases (hu8a hua) (hu8b hub)
                                  · simp [ho] at hsym
                              | i c =>
                                  simp only [symStepScalarU8] at hsym
                                  obtain ⟨hd1, hd2, hd3, hd4⟩ := hdefSafe dst (by simp [Inst.defs])
                                  by_cases ho : (o.w == .w32 && o.src == .w32 && (o.form == .MI8 || o.form == .MI)) = true
                                  · simp only [ho, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ho
                                    obtain ⟨⟨hw32, hsrc32⟩, hform⟩ := ho
                                    obtain ⟨bop, hbop, ⟨ia, u8a⟩, hga, rfl⟩ := hsym
                                    obtain ⟨aop, hmn, heval8, hu8Bin, hu8And⟩ := toU8AluOp hbop
                                    have hoEq : o = { mn := aop.mnemonic, w := .w32, form := o.form } := by
                                      cases o; simp only at hw32 hsrc32 hmn; subst hw32 hsrc32 hmn; rfl
                                    rw [hoEq] at hex
                                    obtain ⟨va, ha, rfl, rfl⟩ := exec_alu32MI_inv hform hex
                                    obtain ⟨hlta, wa, hra, hwa, hu8a⟩ := hinv.regsVal a ia u8a hga
                                    rw [ha] at hra; injection hra with hra; subst hra
                                    obtain ⟨hltc, hwf1, hext1, hevc⟩ := mkConst_spec hinv.dagWf c.toUInt8 (layoutInitU8 L mem₀ dstP srcP src2P)
                                    have hlta1 : ia < (st.dag.mkConst c.toUInt8).2.size := Nat.lt_of_lt_of_le hlta hext1.le
                                    obtain ⟨hlt, hwf2, hext2, hev⟩ := mkBin_spec hwf1 bop hlta1 hltc (layoutInitU8 L mem₀ dstP srcP src2P)
                                    have hinv2 := scalarInv_extend_dag hinv hwf2 (hext1.trans hext2)
                                    refine scalarInv_set_reg hinv2 hd1 hd2 hd3 hd4 hlt ?_ ?_
                                    · rw [heval8, hwa, hev, evalDagU8_ext hinv.dagWf hwf1 hext1 _ _ hlta, hevc]
                                    · intro hflag
                                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hflag
                                      rcases hflag with ⟨rfl, hcLt⟩ | ⟨⟨hbopCases, hua⟩, hcLt⟩
                                      · exact hu8And va c rfl hcLt
                                      · rcases hbopCases with rfl | rfl
                                        · exact hu8Bin va c (.inl rfl) (hu8a hua) hcLt
                                        · exact hu8Bin va c (.inr (.inl rfl)) (hu8a hua) hcLt
                                  · simp [ho] at hsym
                              | m _ => simp [symStepScalarU8] at hsym
                          | _ => simp [symStepScalarU8] at hsym
  | fused p pargs c defs cargs =>
      cases pargs with
      | cons a1 rest1 =>
          cases a1 with
          | r a =>
              cases rest1 with
              | cons a2 rest2 =>
                  cases a2 with
                  | r b =>
                      cases rest2 with
                      | nil =>
                          cases defs with
                          | cons dst drest =>
                              cases drest with
                              | nil =>
                                  cases cargs with
                                  | nil =>
                                      simp only [symStepScalarU8] at hsym
                                      obtain ⟨hd1, hd2, hd3, hd4⟩ := hdefSafe dst (by simp [Inst.defs])
                                      by_cases hpc : ((p == row .cmp .w8 .MR || p == row .cmp .w32 .MR) && c == X86.Op.setccM .eq) = true
                                      · simp only [hpc, ↓reduceIte, bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpc
                                        obtain ⟨hpCases, rfl⟩ := hpc
                                        obtain ⟨⟨ia, u8a⟩, hga, ⟨ib, u8b⟩, hgb, _, hguard, rfl⟩ := hsym
                                        obtain ⟨hlta, wa, hra, hwa, hu8a⟩ := hinv.regsVal a ia u8a hga
                                        obtain ⟨hltb, wb, hrb, hwb, hu8b⟩ := hinv.regsVal b ib u8b hgb
                                        obtain ⟨hlteq, hwf1, hext1, heveq⟩ := mkBin_spec hinv.dagWf .eqMask hlta hltb (layoutInitU8 L mem₀ dstP srcP src2P)
                                        obtain ⟨hlt1, hwf2, hext2, hev1⟩ := mkConst_spec hwf1 1 (layoutInitU8 L mem₀ dstP srcP src2P)
                                        have hlteq2 : (st.dag.mkBin .eqMask ia ib).1 < ((st.dag.mkBin .eqMask ia ib).2.mkConst 1).2.size :=
                                          Nat.lt_of_lt_of_le hlteq hext2.le
                                        obtain ⟨hlt, hwf3, hext3, hev⟩ := mkBin_spec hwf2 .and hlteq2 hlt1 (layoutInitU8 L mem₀ dstP srcP src2P)
                                        have hinv3 := scalarInv_extend_dag hinv hwf3 ((hext1.trans hext2).trans hext3)
                                        have hmaskAnd : ∀ flg : Bool,
                                            (if flg then (1 : Word) else 0).toUInt8 = (if flg then (0xff : UInt8) else 0x00) &&& 1 ∧
                                            (if flg then (1 : Word) else 0).toNat < 256 := by
                                          intro flg; cases flg <;> decide
                                        rcases hpCases with rfl | rfl
                                        · obtain ⟨va, vb, ha, hb, rfl, rfl⟩ := exec_fusedCmpMR_sete_inv hex
                                          rw [ha] at hra; injection hra with hra; subst hra
                                          rw [hb] at hrb; injection hrb with hrb; subst hrb
                                          rw [u8_truncate_eq_u8_eq]
                                          obtain ⟨hm1, hm2⟩ := hmaskAnd (va.toUInt8 == vb.toUInt8)
                                          refine scalarInv_set_reg hinv3 hd1 hd2 hd3 hd4 hlt ?_ (fun _ => hm2)
                                          rw [hm1, hev, evalDagU8_ext hwf1 hwf2 hext2 _ _ hlteq, heveq, hev1, ← hwa, ← hwb]; rfl
                                        · have hu8both : u8a = true ∧ u8b = true := by
                                            have hne : (row .cmp .w32 .MR == row .cmp .w8 .MR) = false := by decide
                                            simp only [hne, Bool.false_or, Bool.and_eq_true] at hguard
                                            split at hguard
                                            · rename_i hboth; exact hboth
                                            · cases hguard
                                          obtain ⟨va, vb, ha, hb, rfl, rfl⟩ := exec_fusedCmpMR_sete_inv hex
                                          rw [ha] at hra; injection hra with hra; subst hra
                                          rw [hb] at hrb; injection hrb with hrb; subst hrb
                                          rw [u8_eq_of_u32_eq (hu8a hu8both.1) (hu8b hu8both.2)]
                                          obtain ⟨hm1, hm2⟩ := hmaskAnd (va.toUInt8 == vb.toUInt8)
                                          refine scalarInv_set_reg hinv3 hd1 hd2 hd3 hd4 hlt ?_ (fun _ => hm2)
                                          rw [hm1, hev, evalDagU8_ext hwf1 hwf2 hext2 _ _ hlteq, heveq, hev1, ← hwa, ← hwb]; rfl
                                      · simp [hpc] at hsym
                                  | cons _ _ => simp [symStepScalarU8] at hsym
                              | cons _ _ => simp [symStepScalarU8] at hsym
                          | nil => simp [symStepScalarU8] at hsym
                      | cons _ _ => simp [symStepScalarU8] at hsym
                  | _ => simp [symStepScalarU8] at hsym
              | nil => simp [symStepScalarU8] at hsym
          | _ => simp [symStepScalarU8] at hsym
      | nil => simp [symStepScalarU8] at hsym
  | chain _ => simp [symStepScalarU8] at hsym
  | vec16 _ _ _ _ => simp [symStepScalarU8] at hsym
  | vec _ => simp [symStepScalarU8] at hsym
  | call _ _ _ => simp [symStepScalarU8] at hsym
  | externCall _ _ _ => simp [symStepScalarU8] at hsym

/-- Single-pass classification of `symStepScalarU8`: captures flag monotonicity,
non-def register preservation, and mask/prefix activity in one proof! -/
private theorem symStepScalarU8_props {L : LayoutU8} {st st' : SymScalarU8} {inst : Inst VReg}
    (hsym : symStepScalarU8 L st inst = some st') :
    (st.srcReadAfterDstWrite = true → st'.srcReadAfterDstWrite = true) ∧
    (st.src2ReadAfterDstWrite = true → st'.src2ReadAfterDstWrite = true) ∧
    (∀ {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word},
      inst.exec ρ mem ctx = some (ρ', mem') →
      (∀ u, u ∉ inst.defs → ρ'[u]? = ρ[u]?) ∧
      (∀ r l, (st.dstReadMask.getD r (Row16.replicate false)).get l = false →
              (st'.dstReadMask.getD r (Row16.replicate false)).get l = true →
              ∃ dstP, evalPrefix ρ ctx L.dst = some dstP) ∧
      (∀ r l, (st.dstWriteMask.getD r (Row16.replicate false)).get l = false →
              (st'.dstWriteMask.getD r (Row16.replicate false)).get l = true →
              ∃ dstP, evalPrefix ρ ctx L.dst = some dstP) ∧
      (∀ k, k < L.srcCount → st.srcReadMask.getD k false = false → st'.srcReadMask.getD k false = true →
              ∃ srcP, evalPrefix ρ ctx L.src = some srcP) ∧
      (∀ k, k < L.src2Count → st.src2ReadMask.getD k false = false → st'.src2ReadMask.getD k false = true →
              ∃ src2P, evalPrefix ρ ctx L.src2 = some src2P)) := by
  have hnoMask : ∀ (stx : SymScalarU8),
      stx.dstReadMask = st.dstReadMask → stx.dstWriteMask = st.dstWriteMask →
      stx.srcReadMask = st.srcReadMask → stx.src2ReadMask = st.src2ReadMask →
      ∀ (ρ : Env) (ctx : Word),
      (∀ r l, (st.dstReadMask.getD r (Row16.replicate false)).get l = false →
              (stx.dstReadMask.getD r (Row16.replicate false)).get l = true →
              ∃ dstP, evalPrefix ρ ctx L.dst = some dstP) ∧
      (∀ r l, (st.dstWriteMask.getD r (Row16.replicate false)).get l = false →
              (stx.dstWriteMask.getD r (Row16.replicate false)).get l = true →
              ∃ dstP, evalPrefix ρ ctx L.dst = some dstP) ∧
      (∀ k, k < L.srcCount → st.srcReadMask.getD k false = false → stx.srcReadMask.getD k false = true →
              ∃ srcP, evalPrefix ρ ctx L.src = some srcP) ∧
      (∀ k, k < L.src2Count → st.src2ReadMask.getD k false = false → stx.src2ReadMask.getD k false = true →
              ∃ src2P, evalPrefix ρ ctx L.src2 = some src2P) := by
    intro stx e1 e2 e3 e4 _ _
    rw [e1, e2, e3, e4]
    exact ⟨fun _ _ h0 h1 => ((by rw [h0] at h1; cases h1)),
           fun _ _ h0 h1 => ((by rw [h0] at h1; cases h1)),
           fun _ _ h0 h1 => ((by rw [h0] at h1; cases h1)),
           fun _ _ h0 h1 => ((by rw [h0] at h1; cases h1))⟩
  cases inst with
  | zero dst =>
      simp only [symStepScalarU8, Option.some.injEq] at hsym; subst hsym
      refine ⟨id, id, fun {ρ ρ' mem mem' ctx} hex => ?_⟩
      rw [exec_zero] at hex; injection hex with hp; injection hp with hρ _; subst hρ
      exact ⟨fun u hu => env_insert_ne (fun e => hu (by simp [Inst.defs, e])), hnoMask _ rfl rfl rfl rfl ρ ctx⟩
  | move dst src =>
      simp only [symStepScalarU8, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨_, _, rfl⟩ := hsym
      refine ⟨id, id, fun {ρ ρ' mem mem' ctx} hex => ?_⟩
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨_, _, rfl, _⟩ := hex
      exact ⟨fun u hu => env_insert_ne (fun e => hu (by simp [Inst.defs, e])), hnoMask _ rfl rfl rfl rfl ρ ctx⟩
  | op o defs args =>
      cases defs with
      | nil =>
          cases args with
          | cons a1 rest1 =>
              cases a1 with
              | m am =>
                  cases rest1 with
                  | cons a2 rest2 =>
                      cases rest2 with
                      | nil =>
                          cases a2 with
                          | r src =>
                              simp only [symStepScalarU8] at hsym
                              by_cases ho : (o == mov8StoreR) = true
                              · simp only [ho, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                rw [beq_iff_eq] at ho; subst ho
                                obtain ⟨⟨_, _⟩, hdl, _, _, rfl⟩ := hsym
                                refine ⟨id, id, fun {ρ ρ' mem mem' ctx} hex => ?_⟩
                                obtain ⟨addr, _, ha, _, _, rfl⟩ := exec_mov8MR_store_inv hex
                                obtain ⟨hb, hi, _, _⟩ := lookupDstLaneU8_spec hdl
                                obtain ⟨p, hp⟩ := evalPrefix_of_amode ha
                                rw [addrPrefix_eq hb hi] at hp
                                exact ⟨fun _ _ => rfl,
                                       fun _ _ h0 h1 => (by rw [h0] at h1; cases h1),
                                       fun _ _ _ _ => ⟨p, hp.1⟩,
                                       fun _ _ h0 h1 => (by rw [h0] at h1; cases h1),
                                       fun _ _ h0 h1 => (by rw [h0] at h1; cases h1)⟩
                              · simp [ho] at hsym
                          | i c =>
                              simp only [symStepScalarU8] at hsym
                              by_cases ho : (o == mov8StoreI) = true
                              · simp only [ho, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                rw [beq_iff_eq] at ho; subst ho
                                obtain ⟨⟨_, _⟩, hdl, rfl⟩ := hsym
                                refine ⟨id, id, fun {ρ ρ' mem mem' ctx} hex => ?_⟩
                                obtain ⟨addr, ha, _, rfl⟩ := exec_mov8MI_store_inv hex
                                obtain ⟨hb, hi, _, _⟩ := lookupDstLaneU8_spec hdl
                                obtain ⟨p, hp⟩ := evalPrefix_of_amode ha
                                rw [addrPrefix_eq hb hi] at hp
                                exact ⟨fun _ _ => rfl,
                                       fun _ _ h0 h1 => (by rw [h0] at h1; cases h1),
                                       fun _ _ _ _ => ⟨p, hp.1⟩,
                                       fun _ _ h0 h1 => (by rw [h0] at h1; cases h1),
                                       fun _ _ h0 h1 => (by rw [h0] at h1; cases h1)⟩
                              · simp [ho] at hsym
                          | m _ => simp [symStepScalarU8] at hsym
                      | cons _ _ => simp [symStepScalarU8] at hsym
                  | nil => simp [symStepScalarU8] at hsym
              | _ => simp [symStepScalarU8] at hsym
          | nil => simp [symStepScalarU8] at hsym
      | cons dst drest =>
          cases drest with
          | cons _ _ => simp [symStepScalarU8] at hsym
          | nil =>
              cases args with
              | nil => simp [symStepScalarU8] at hsym
              | cons a1 rest1 =>
                  cases rest1 with
                  | nil =>
                      cases a1 with
                      | r src =>
                          simp only [symStepScalarU8] at hsym
                          by_cases ho1 : (o == movzx8Row) = true
                          · simp only [ho1, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                            rw [beq_iff_eq] at ho1; subst ho1
                            obtain ⟨_, _, rfl⟩ := hsym
                            refine ⟨id, id, fun {ρ ρ' mem mem' ctx} hex => ?_⟩
                            obtain ⟨_, _, rfl, _⟩ := exec_movzx8Reg_inv hex
                            exact ⟨fun u hu => env_insert_ne (fun e => hu (by simp [Inst.defs, e])), hnoMask _ rfl rfl rfl rfl ρ ctx⟩
                          · simp only [ho1, Bool.false_eq_true, ↓reduceIte] at hsym
                            by_cases ho2 : (o == mov32RM || o == mov32MR) = true
                            · simp only [ho2, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                              obtain ⟨_, _, rfl⟩ := hsym
                              simp only [Bool.or_eq_true, beq_iff_eq] at ho2
                              refine ⟨id, id, fun {ρ ρ' mem mem' ctx} hex => ?_⟩
                              rcases ho2 with rfl | rfl
                              · obtain ⟨_, _, rfl, _⟩ := exec_mov32RM_reg_inv hex
                                exact ⟨fun u hu => env_insert_ne (fun e => hu (by simp [Inst.defs, e])), hnoMask _ rfl rfl rfl rfl ρ ctx⟩
                              · obtain ⟨_, _, rfl, _⟩ := exec_mov32MR_reg_inv hex
                                exact ⟨fun u hu => env_insert_ne (fun e => hu (by simp [Inst.defs, e])), hnoMask _ rfl rfl rfl rfl ρ ctx⟩
                            · simp [ho2] at hsym
                      | i c =>
                          simp only [symStepScalarU8] at hsym
                          by_cases ho : (o == mov32OI || o == mov32MI) = true
                          · simp only [ho, ↓reduceIte, Option.some.injEq] at hsym; subst hsym
                            simp only [Bool.or_eq_true, beq_iff_eq] at ho
                            refine ⟨id, id, fun {ρ ρ' mem mem' ctx} hex => ?_⟩
                            rcases ho with rfl | rfl
                            · have hrun := exec_movImm (w := .w32) (form := .OI) (.inl ⟨rfl, rfl⟩) (ρ := ρ) (mem := mem) (ctx := ctx) dst c
                              change Inst.exec ρ mem ctx (.op mov32OI [dst] [.i c]) = _ at hrun
                              rw [hex] at hrun; injection hrun with hp; injection hp with hρ _; subst hρ
                              exact ⟨fun u hu => env_insert_ne (fun e => hu (by simp [Inst.defs, e])), hnoMask _ rfl rfl rfl rfl ρ ctx⟩
                            · have hrun := exec_mov32MI_imm (ρ := ρ) (mem := mem) (ctx := ctx) dst c
                              rw [hex] at hrun; injection hrun with hp; injection hp with hρ _; subst hρ
                              exact ⟨fun u hu => env_insert_ne (fun e => hu (by simp [Inst.defs, e])), hnoMask _ rfl rfl rfl rfl ρ ctx⟩
                          · simp [ho] at hsym
                      | m am =>
                          simp only [symStepScalarU8] at hsym
                          by_cases ho : (o == movzx8Row) = true
                          · simp only [ho, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                            rw [beq_iff_eq] at ho; subst ho
                            obtain ⟨⟨_, st1⟩, hrm, rfl⟩ := hsym
                            unfold symReadMem8 at hrm
                            cases hdl : L.lookupDstLane am with
                            | some rl =>
                                simp only [hdl, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
                                obtain ⟨_, _, _, rfl⟩ := hrm
                                obtain ⟨hb, hi, _, _⟩ := lookupDstLaneU8_spec hdl
                                refine ⟨id, id, fun {ρ ρ' mem mem' ctx} hex => ?_⟩
                                obtain ⟨addr, _, ha, _, rfl, _⟩ := exec_movzx8Load_inv hex
                                obtain ⟨p, hp⟩ := evalPrefix_of_amode ha
                                rw [addrPrefix_eq hb hi] at hp
                                exact ⟨fun u hu => env_insert_ne (fun e => hu (by simp [Inst.defs, e])),
                                       fun _ _ _ _ => ⟨p, hp.1⟩,
                                       fun _ _ h0 h1 => (by rw [h0] at h1; cases h1),
                                       fun _ _ h0 h1 => (by rw [h0] at h1; cases h1),
                                       fun _ _ h0 h1 => (by rw [h0] at h1; cases h1)⟩
                            | none =>
                                simp only [hdl] at hrm
                                cases hsl : L.lookupSrcByte am with
                                | some k =>
                                    simp only [hsl, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
                                    obtain ⟨_, _, _, rfl⟩ := hrm
                                    obtain ⟨_, hb, hi, _, _⟩ := lookupSrcByte_spec hsl
                                    refine ⟨fun h => by simp [h], id, fun {ρ ρ' mem mem' ctx} hex => ?_⟩
                                    obtain ⟨addr, _, ha, _, rfl, _⟩ := exec_movzx8Load_inv hex
                                    obtain ⟨p, hp⟩ := evalPrefix_of_amode ha
                                    rw [addrPrefix_eq hb hi] at hp
                                    exact ⟨fun u hu => env_insert_ne (fun e => hu (by simp [Inst.defs, e])),
                                           fun _ _ h0 h1 => (by rw [h0] at h1; cases h1),
                                           fun _ _ h0 h1 => (by rw [h0] at h1; cases h1),
                                           fun _ _ _ _ => ⟨p, hp.1⟩,
                                           fun _ _ h0 h1 => (by rw [h0] at h1; cases h1)⟩
                                | none =>
                                    simp only [hsl] at hrm
                                    cases hs2l : L.lookupSrc2Byte am with
                                    | none => simp [hs2l] at hrm
                                    | some k =>
                                        simp only [hs2l, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
                                        obtain ⟨_, _, _, rfl⟩ := hrm
                                        obtain ⟨_, hb, hi, _, _⟩ := lookupSrc2Byte_spec hs2l
                                        refine ⟨id, fun h => by simp [h], fun {ρ ρ' mem mem' ctx} hex => ?_⟩
                                        obtain ⟨addr, _, ha, _, rfl, _⟩ := exec_movzx8Load_inv hex
                                        obtain ⟨p, hp⟩ := evalPrefix_of_amode ha
                                        rw [addrPrefix_eq hb hi] at hp
                                        exact ⟨fun u hu => env_insert_ne (fun e => hu (by simp [Inst.defs, e])),
                                               fun _ _ h0 h1 => (by rw [h0] at h1; cases h1),
                                               fun _ _ h0 h1 => (by rw [h0] at h1; cases h1),
                                               fun _ _ h0 h1 => (by rw [h0] at h1; cases h1),
                                               fun _ _ _ _ => ⟨p, hp.1⟩⟩
                          · simp [ho] at hsym
                  | cons a2 rest2 =>
                      cases rest2 with
                      | cons _ _ => simp [symStepScalarU8] at hsym
                      | nil =>
                          cases a1 with
                          | r a =>
                              cases a2 with
                              | r b =>
                                  simp only [symStepScalarU8] at hsym
                                  by_cases ho : (o.w == .w32 && o.src == .w32 && o.form == .MR) = true
                                  · simp only [ho, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                    simp only [Bool.and_eq_true, beq_iff_eq] at ho
                                    obtain ⟨⟨hw32, hsrc32⟩, hmr⟩ := ho
                                    obtain ⟨bop, hbop, _, _, _, _, rfl⟩ := hsym
                                    obtain ⟨aop, hmn, _, _, _⟩ := toU8AluOp hbop
                                    have hoEq : o = { mn := aop.mnemonic, w := .w32, form := .MR } := by
                                      cases o; simp only at hw32 hsrc32 hmr hmn; subst hw32 hsrc32 hmr hmn; rfl
                                    refine ⟨id, id, fun {ρ ρ' mem mem' ctx} hex => ?_⟩
                                    rw [hoEq] at hex
                                    obtain ⟨_, _, _, _, rfl, _⟩ := exec_alu32MR_inv hex
                                    exact ⟨fun u hu => env_insert_ne (fun e => hu (by simp [Inst.defs, e])), hnoMask _ rfl rfl rfl rfl ρ ctx⟩
                                  · simp [ho] at hsym
                              | i c =>
                                  simp only [symStepScalarU8] at hsym
                                  by_cases ho : (o.w == .w32 && o.src == .w32 && (o.form == .MI8 || o.form == .MI)) = true
                                  · simp only [ho, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ho
                                    obtain ⟨⟨hw32, hsrc32⟩, hform⟩ := ho
                                    obtain ⟨bop, hbop, _, _, rfl⟩ := hsym
                                    obtain ⟨aop, hmn, _, _, _⟩ := toU8AluOp hbop
                                    have hoEq : o = { mn := aop.mnemonic, w := .w32, form := o.form } := by
                                      cases o; simp only at hw32 hsrc32 hmn; subst hw32 hsrc32 hmn; rfl
                                    refine ⟨id, id, fun {ρ ρ' mem mem' ctx} hex => ?_⟩
                                    rw [hoEq] at hex
                                    obtain ⟨_, _, rfl, _⟩ := exec_alu32MI_inv hform hex
                                    exact ⟨fun u hu => env_insert_ne (fun e => hu (by simp [Inst.defs, e])), hnoMask _ rfl rfl rfl rfl ρ ctx⟩
                                  · simp [ho] at hsym
                              | m _ => simp [symStepScalarU8] at hsym
                          | _ => simp [symStepScalarU8] at hsym
  | fused p pargs c defs cargs =>
      cases pargs with
      | cons a1 rest1 =>
          cases a1 with
          | r a =>
              cases rest1 with
              | cons a2 rest2 =>
                  cases a2 with
                  | r b =>
                      cases rest2 with
                      | nil =>
                          cases defs with
                          | cons dst drest =>
                              cases drest with
                              | nil =>
                                  cases cargs with
                                  | nil =>
                                      simp only [symStepScalarU8] at hsym
                                      by_cases hpc : ((p == row .cmp .w8 .MR || p == row .cmp .w32 .MR) && c == X86.Op.setccM .eq) = true
                                      · simp only [hpc, ↓reduceIte, bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpc
                                        obtain ⟨hp, rfl⟩ := hpc
                                        obtain ⟨_, _, _, _, _, _, rfl⟩ := hsym
                                        refine ⟨id, id, fun {ρ ρ' mem mem' ctx} hex => ?_⟩
                                        rcases hp with rfl | rfl
                                        · obtain ⟨_, _, _, _, rfl, _⟩ := exec_fusedCmpMR_sete_inv hex
                                          exact ⟨fun u hu => env_insert_ne (fun e => hu (by simp [Inst.defs, e])), hnoMask _ rfl rfl rfl rfl ρ ctx⟩
                                        · obtain ⟨_, _, _, _, rfl, _⟩ := exec_fusedCmpMR_sete_inv hex
                                          exact ⟨fun u hu => env_insert_ne (fun e => hu (by simp [Inst.defs, e])), hnoMask _ rfl rfl rfl rfl ρ ctx⟩
                                      · simp [hpc] at hsym
                                  | cons _ _ => simp [symStepScalarU8] at hsym
                              | cons _ _ => simp [symStepScalarU8] at hsym
                          | nil => simp [symStepScalarU8] at hsym
                      | cons _ _ => simp [symStepScalarU8] at hsym
                  | _ => simp [symStepScalarU8] at hsym
              | nil => simp [symStepScalarU8] at hsym
          | _ => simp [symStepScalarU8] at hsym
      | nil => simp [symStepScalarU8] at hsym
  | chain _ => simp [symStepScalarU8] at hsym
  | vec16 _ _ _ _ => simp [symStepScalarU8] at hsym
  | vec _ => simp [symStepScalarU8] at hsym
  | call _ _ _ => simp [symStepScalarU8] at hsym
  | externCall _ _ _ => simp [symStepScalarU8] at hsym

private theorem symStepScalarU8_mono_flags {L : LayoutU8} {st st' : SymScalarU8} {inst : Inst VReg}
    (h : symStepScalarU8 L st inst = some st') :
    (st.srcReadAfterDstWrite = true → st'.srcReadAfterDstWrite = true) ∧
    (st.src2ReadAfterDstWrite = true → st'.src2ReadAfterDstWrite = true) :=
  let ⟨h1, h2, _⟩ := symStepScalarU8_props h
  ⟨h1, h2⟩

private theorem foldlM_symStepScalarU8_mono {L : LayoutU8} :
    ∀ {xs : List (Inst VReg)} {st st' : SymScalarU8},
      xs.foldlM (symStepScalarU8 L) st = some st' →
      (st.srcReadAfterDstWrite = true → st'.srcReadAfterDstWrite = true) ∧
      (st.src2ReadAfterDstWrite = true → st'.src2ReadAfterDstWrite = true)
  | [], _, _, h => by simp only [List.foldlM_nil, pure, Option.some.injEq] at h; subst h; exact ⟨id, id⟩
  | i :: rest, st, st', h => by
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
      obtain ⟨st1, h1, h2⟩ := h
      have m1 := symStepScalarU8_mono_flags h1
      have m2 := foldlM_symStepScalarU8_mono h2
      exact ⟨fun ha => m2.1 (m1.1 ha), fun ha => m2.2 (m1.2 ha)⟩

private theorem foldlM_symStepScalarU8_sound {L : LayoutU8} {dead : List VReg} {ρ₀ : Env} {mem₀ : Memory} {ctx : Word}
    {dstP srcP src2P : Word} {disj : Prop}
    (hok : L.ok = true)
    (hdstP : L.dstRows.isEmpty = true ∨ evalPrefix ρ₀ ctx L.dst = some dstP)
    (hsrcP : L.srcCount = 0 ∨ evalPrefix ρ₀ ctx L.src = some srcP)
    (hsrc2P : L.src2Count = 0 ∨ evalPrefix ρ₀ ctx L.src2 = some src2P)
    (hdisj : disj → DstSrcDisjointU8 L dstP srcP) :
    ∀ {xs : List (Inst VReg)} {st st' : SymScalarU8} {ρ ρ' : Env} {mem mem' : Memory},
      (∀ i ∈ xs, ∀ d ∈ i.defs, d ∈ dead) →
      (L.dstRows.isEmpty = true ∨ ∀ i ∈ xs, ∀ r ∈ L.dst.uses, r ∉ i.defs) →
      (L.srcCount = 0 ∨ ∀ i ∈ xs, ∀ r ∈ L.src.uses, r ∉ i.defs) →
      (L.src2Count = 0 ∨ ∀ i ∈ xs, ∀ r ∈ L.src2.uses, r ∉ i.defs) →
      ScalarInvU8 L dead ρ₀ mem₀ ctx dstP srcP src2P disj st ρ mem →
      xs.foldlM (symStepScalarU8 L) st = some st' →
      execSeq ρ mem ctx xs = some (ρ', mem') →
      (st'.srcReadAfterDstWrite = true → disj) →
      st'.src2ReadAfterDstWrite = false →
      ScalarInvU8 L dead ρ₀ mem₀ ctx dstP srcP src2P disj st' ρ' mem'
  | [], _, _, _, _, _, _, _, _, _, _, hinv, hsym, hex, _, _ => by
      simp only [List.foldlM_nil, pure, Option.some.injEq] at hsym
      simp only [execSeq, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex; subst hsym; exact hinv
  | i :: rest, st, st', ρ, ρ', mem, mem', hdead, hdstS, hsrcS, hsrc2S, hinv, hsym, hex, hsg, hs2 => by
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hsym
      obtain ⟨st1, hs1, hs2m⟩ := hsym
      simp only [execSeq, bind, Option.bind_eq_some_iff] at hex
      obtain ⟨⟨ρ1, mem1⟩, hx1, hx2⟩ := hex
      have hmono := foldlM_symStepScalarU8_mono hs2m
      have hsg1 : st1.srcReadAfterDstWrite = true → disj := fun h => hsg (hmono.1 h)
      have hs2_1 : st1.src2ReadAfterDstWrite = false := by
        cases h : st1.src2ReadAfterDstWrite with
        | false => rfl
        | true => rw [hmono.2 h] at hs2; cases hs2
      have hinv1 := symStepScalarU8_sound hok hdstP hsrcP hsrc2P hdisj
        (hdead i List.mem_cons_self)
        (hdstS.imp_right fun hs => hs i List.mem_cons_self)
        (hsrcS.imp_right fun hs => hs i List.mem_cons_self)
        (hsrc2S.imp_right fun hs => hs i List.mem_cons_self)
        hinv hs1 hx1 hsg1 hs2_1
      exact foldlM_symStepScalarU8_sound hok hdstP hsrcP hsrc2P hdisj
        (fun j hj => hdead j (List.mem_cons_of_mem _ hj))
        (hdstS.imp_right fun hs j hj => hs j (List.mem_cons_of_mem _ hj))
        (hsrcS.imp_right fun hs j hj => hs j (List.mem_cons_of_mem _ hj))
        (hsrc2S.imp_right fun hs j hj => hs j (List.mem_cons_of_mem _ hj))
        hinv1 hs2m hx2 hsg hs2

theorem symExecScalarU8_sound {L : LayoutU8} {slice : List (Inst VReg)} {dead : List VReg}
    {ρ₀ ρ' : Env} {mem₀ mem' : Memory} {ctx dstP srcP src2P : Word} {disj : Prop} {sc : SymScalarU8}
    (hok : L.ok = true)
    (hdstP : L.dstRows.isEmpty = true ∨ evalPrefix ρ₀ ctx L.dst = some dstP)
    (hsrcP : L.srcCount = 0 ∨ evalPrefix ρ₀ ctx L.src = some srcP)
    (hsrc2P : L.src2Count = 0 ∨ evalPrefix ρ₀ ctx L.src2 = some src2P)
    (hdisj : disj → DstSrcDisjointU8 L dstP srcP)
    (hdead : ∀ i ∈ slice, ∀ d ∈ i.defs, d ∈ dead)
    (hdstS : L.dstRows.isEmpty = true ∨ ∀ i ∈ slice, ∀ r ∈ L.dst.uses, r ∉ i.defs)
    (hsrcS : L.srcCount = 0 ∨ ∀ i ∈ slice, ∀ r ∈ L.src.uses, r ∉ i.defs)
    (hsrc2S : L.src2Count = 0 ∨ ∀ i ∈ slice, ∀ r ∈ L.src2.uses, r ∉ i.defs)
    (hsc : symExecScalarU8 L slice = some sc)
    (hex : execSeq ρ₀ mem₀ ctx slice = some (ρ', mem'))
    (hsrcGuard : sc.srcReadAfterDstWrite = true → disj)
    (hsrc2NoAfter : sc.src2ReadAfterDstWrite = false) :
    ScalarInvU8 L dead ρ₀ mem₀ ctx dstP srcP src2P disj sc ρ' mem' := by
  unfold symExecScalarU8 at hsc
  obtain ⟨hwf0, hdstSz0, hsrcSz0, hsrc2Sz0, hdstEv0, hsrcEv0, hsrc2Ev0⟩ :=
    initDagU8_spec L.dstRows.size L.srcCount L.src2Count (layoutInitU8 L mem₀ dstP srcP src2P)
  have hinv0 : ScalarInvU8 L dead ρ₀ mem₀ ctx dstP srcP src2P disj
      { dag := (initDagU8 L.dstRows.size L.srcCount L.src2Count).1
        regs := []
        dstMem := (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.1
        srcNodes := (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.2.1
        src2Nodes := (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.2.2
        dstReadMask := Array.replicate L.dstRows.size (Row16.replicate false)
        dstWriteMask := Array.replicate L.dstRows.size (Row16.replicate false)
        srcReadMask := Array.replicate L.srcCount false
        src2ReadMask := Array.replicate L.src2Count false
        seenDstWrite := false, srcReadAfterDstWrite := false, src2ReadAfterDstWrite := false } ρ₀ mem₀ :=
    { dagWf := hwf0
      dagExt := DagExtU8.refl _
      dstMemSz := hdstSz0
      srcNodesSz := hsrcSz0
      src2NodesSz := hsrc2Sz0
      dstReadSz := by simp
      dstWriteSz := by simp
      srcReadSz := by simp
      src2ReadSz := by simp
      dstPre := .inr fun _ _ => rfl
      srcPre := .inr fun _ _ => rfl
      src2Pre := .inr fun _ _ => rfl
      envDead := fun _ _ => rfl
      perms := ⟨rfl, rfl⟩
      srcNodesVal := fun k hk => by
        obtain ⟨hlt, hev⟩ := hsrcEv0 k hk
        have hget : (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.2.1[k]'(by omega) =
            (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.2.1[k]! := (getElem!_pos _ k (by omega)).symm
        rw [hget]; refine ⟨hlt, hev.trans ?_⟩
        simp only [layoutInitU8, show ¬ L.dstRows.size + k < L.dstRows.size by omega,
          show L.dstRows.size + k < L.dstRows.size + L.srcCount by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      src2NodesVal := fun k hk => by
        obtain ⟨hlt, hev⟩ := hsrc2Ev0 k hk
        have hget : (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.2.2[k]'(by omega) =
            (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.2.2[k]! := (getElem!_pos _ k (by omega)).symm
        rw [hget]; refine ⟨hlt, hev.trans ?_⟩
        simp only [layoutInitU8,
          show ¬ L.dstRows.size + L.srcCount + k < L.dstRows.size by omega,
          show ¬ L.dstRows.size + L.srcCount + k < L.dstRows.size + L.srcCount by omega, ↓reduceIte,
          show L.dstRows.size + L.srcCount + k - L.dstRows.size - L.srcCount = k by omega]
      regsVal := fun _ _ _ hg => by simp [SymRegsU8.get?] at hg
      dstMemVal := fun r hr l => by
        obtain ⟨hlt, hev⟩ := hdstEv0 r hr l
        have hget : (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.1[r]'(by omega) =
            (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.1[r]! := (getElem!_pos _ r (by omega)).symm
        rw [hget]; refine ⟨hlt, ?_⟩
        rw [hev]; simp [layoutInitU8, hr]
      memOutside := fun _ _ => rfl
      memUnwritten := fun _ => rfl
      dstReadPerm := fun r hr l h => by simp [Row16.get_replicate] at h
      dstWritePerm := fun r hr l h => by simp [Row16.get_replicate] at h
      srcReadPerm := fun k hk h => by simp at h
      src2ReadPerm := fun k hk h => by simp at h
      srcDisjOfAfter := fun h => by cases h }
  exact foldlM_symStepScalarU8_sound hok hdstP hsrcP hsrc2P hdisj hdead hdstS hsrcS hsrc2S hinv0 hsc hex hsrcGuard hsrc2NoAfter

/-! ### Prefix definedness extracted from scalar mask activity -/

theorem prefixes_defined_of_scalar_u8 {L : LayoutU8} {slice : List (Inst VReg)} {sc : SymScalarU8}
    {ρ₀ ρ' : Env} {mem₀ mem' : Memory} {ctx : Word}
    (hdstS : L.dstRows.isEmpty = true ∨ ∀ i ∈ slice, ∀ r ∈ L.dst.uses, r ∉ i.defs)
    (hsrcS : L.srcCount = 0 ∨ ∀ i ∈ slice, ∀ r ∈ L.src.uses, r ∉ i.defs)
    (hsrc2S : L.src2Count = 0 ∨ ∀ i ∈ slice, ∀ r ∈ L.src2.uses, r ∉ i.defs)
    (hsc : symExecScalarU8 L slice = some sc)
    (hex : execSeq ρ₀ mem₀ ctx slice = some (ρ', mem')) :
    ((∃ r < L.dstRows.size,
        (sc.dstReadMask.getD r (Row16.replicate false)).anyBool = true ∨
        (sc.dstWriteMask.getD r (Row16.replicate false)).anyBool = true) →
      ∃ dstP, evalPrefix ρ₀ ctx L.dst = some dstP) ∧
    ((∃ k < L.srcCount, sc.srcReadMask.getD k false = true) →
      ∃ srcP, evalPrefix ρ₀ ctx L.src = some srcP) ∧
    ((∃ k < L.src2Count, sc.src2ReadMask.getD k false = true) →
      ∃ src2P, evalPrefix ρ₀ ctx L.src2 = some src2P) := by
  have hstep : ∀ (xs : List (Inst VReg)) (st st' : SymScalarU8) (ρ ρ' : Env) (mem mem' : Memory),
      (L.dstRows.isEmpty = true ∨ ∀ i ∈ xs, ∀ r ∈ L.dst.uses, r ∉ i.defs) →
      (L.srcCount = 0 ∨ ∀ i ∈ xs, ∀ r ∈ L.src.uses, r ∉ i.defs) →
      (L.src2Count = 0 ∨ ∀ i ∈ xs, ∀ r ∈ L.src2.uses, r ∉ i.defs) →
      xs.foldlM (symStepScalarU8 L) st = some st' →
      execSeq ρ mem ctx xs = some (ρ', mem') →
      (∀ r l, r < L.dstRows.size →
              (st.dstReadMask.getD r (Row16.replicate false)).get l = false →
              (st'.dstReadMask.getD r (Row16.replicate false)).get l = true →
              ∃ dstP, evalPrefix ρ ctx L.dst = some dstP) ∧
      (∀ r l, r < L.dstRows.size →
              (st.dstWriteMask.getD r (Row16.replicate false)).get l = false →
              (st'.dstWriteMask.getD r (Row16.replicate false)).get l = true →
              ∃ dstP, evalPrefix ρ ctx L.dst = some dstP) ∧
      (∀ k, k < L.srcCount → st.srcReadMask.getD k false = false → st'.srcReadMask.getD k false = true →
              ∃ srcP, evalPrefix ρ ctx L.src = some srcP) ∧
      (∀ k, k < L.src2Count → st.src2ReadMask.getD k false = false → st'.src2ReadMask.getD k false = true →
              ∃ src2P, evalPrefix ρ ctx L.src2 = some src2P) := by
    intro xs; induction xs with
    | nil =>
        intro st st' _ _ _ _ _ _ _ hs _
        simp only [List.foldlM_nil, pure, Option.some.injEq] at hs; subst hs
        exact ⟨fun _ _ _ h0 h1 => (by rw [h0] at h1; cases h1),
               fun _ _ _ h0 h1 => (by rw [h0] at h1; cases h1),
               fun _ _ h0 h1 => (by rw [h0] at h1; cases h1),
               fun _ _ h0 h1 => (by rw [h0] at h1; cases h1)⟩
    | cons i rest ih =>
        intro st st' ρ ρ' mem mem' hdS hsS hs2S hs hx
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hs
        obtain ⟨st1, h1, h2⟩ := hs
        simp only [execSeq, bind, Option.bind_eq_some_iff] at hx
        obtain ⟨⟨ρ1, mem1⟩, hx1, hx2⟩ := hx
        obtain ⟨ihDR, ihDW, ihSR, ihS2R⟩ := ih st1 st' ρ1 ρ' mem1 mem'
          (hdS.imp_right fun h j hj => h j (List.mem_cons_of_mem _ hj))
          (hsS.imp_right fun h j hj => h j (List.mem_cons_of_mem _ hj))
          (hs2S.imp_right fun h j hj => h j (List.mem_cons_of_mem _ hj)) h2 hx2
        obtain ⟨hpres, h1DR, h1DW, h1SR, h1S2R⟩ := (symStepScalarU8_props h1).2.2 hx1
        have hdstEq : L.dstRows.isEmpty = false → evalPrefix ρ1 ctx L.dst = evalPrefix ρ ctx L.dst := fun hne =>
          evalPrefix_congr fun r hr => hpres r ((hdS.resolve_left (by simp [hne])) i List.mem_cons_self r hr)
        have hsrcEq : L.srcCount ≠ 0 → evalPrefix ρ1 ctx L.src = evalPrefix ρ ctx L.src := fun hnz =>
          evalPrefix_congr fun r hr => hpres r ((hsS.resolve_left hnz) i List.mem_cons_self r hr)
        have hsrc2Eq : L.src2Count ≠ 0 → evalPrefix ρ1 ctx L.src2 = evalPrefix ρ ctx L.src2 := fun hnz =>
          evalPrefix_congr fun r hr => hpres r ((hs2S.resolve_left hnz) i List.mem_cons_self r hr)
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro r l hr h0 h2'
          cases hm : (st1.dstReadMask.getD r (Row16.replicate false)).get l with
          | true => exact h1DR r l h0 hm
          | false =>
              have hne : L.dstRows.isEmpty = false := by
                cases h : L.dstRows.isEmpty with
                | false => rfl
                | true => simp [Array.isEmpty] at h; rw [h] at hr; simp at hr
              obtain ⟨p, hp⟩ := ihDR r l hr hm h2'; rw [hdstEq hne] at hp; exact ⟨p, hp⟩
        · intro r l hr h0 h2'
          cases hm : (st1.dstWriteMask.getD r (Row16.replicate false)).get l with
          | true => exact h1DW r l h0 hm
          | false =>
              have hne : L.dstRows.isEmpty = false := by
                cases h : L.dstRows.isEmpty with
                | false => rfl
                | true => simp [Array.isEmpty] at h; rw [h] at hr; simp at hr
              obtain ⟨p, hp⟩ := ihDW r l hr hm h2'; rw [hdstEq hne] at hp; exact ⟨p, hp⟩
        · intro k hk h0 h2'
          cases hm : st1.srcReadMask.getD k false with
          | true => exact h1SR k hk h0 hm
          | false =>
              obtain ⟨p, hp⟩ := ihSR k hk hm h2'
              rw [hsrcEq (by omega)] at hp; exact ⟨p, hp⟩
        · intro k hk h0 h2'
          cases hm : st1.src2ReadMask.getD k false with
          | true => exact h1S2R k hk h0 hm
          | false =>
              obtain ⟨p, hp⟩ := ihS2R k hk hm h2'
              rw [hsrc2Eq (by omega)] at hp; exact ⟨p, hp⟩
  unfold symExecScalarU8 at hsc
  obtain ⟨hDR, hDW, hSR, hS2R⟩ := hstep slice _ sc ρ₀ ρ' mem₀ mem' hdstS hsrcS hsrc2S hsc hex
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, hr, hact⟩
    have h0r : ((Array.replicate L.dstRows.size (Row16.replicate false)).getD r (Row16.replicate false)) =
        Row16.replicate false := by
      simp [Array.getD, hr]
    rcases hact with hact | hact
    · obtain ⟨l, hl⟩ := (Row16.anyBool_iff _).1 hact
      exact hDR r l hr (by rw [h0r, Row16.get_replicate]) hl
    · obtain ⟨l, hl⟩ := (Row16.anyBool_iff _).1 hact
      exact hDW r l hr (by rw [h0r, Row16.get_replicate]) hl
  · rintro ⟨k, hk, hact⟩
    exact hSR k hk (by simp [Array.getD, hk]) hact
  · rintro ⟨k, hk, hact⟩
    exact hS2R k hk (by simp [Array.getD, hk]) hact

/-! ## 4. Vector symbolic execution, `validateU8Slice_sound`, and `validateEq16Slice_sound` -/

/-- Execute a straight-line sequence of non-call Xv instructions (including `.vec` and scalar ops). -/
def execInstSeqXmm (ρ : Env) (xmms : X86.Xmms) (mem : Memory) (ctx : Word) :
    List (Inst VReg) → Option (Env × X86.Xmms × Memory)
  | [] => some (ρ, xmms, mem)
  | i :: rest => do
      let (ρ', xmms', mem') ← i.execXmm ρ xmms mem ctx
      execInstSeqXmm ρ' xmms' mem' ctx rest

theorem execInstSeqXmm_append (ρ : Env) (xmms : X86.Xmms) (mem : Memory) (ctx : Word)
    (xs ys : List (Inst VReg)) :
    execInstSeqXmm ρ xmms mem ctx (xs ++ ys) =
      (execInstSeqXmm ρ xmms mem ctx xs).bind fun (ρ1, xmms1, mem1) =>
        execInstSeqXmm ρ1 xmms1 mem1 ctx ys := by
  induction xs generalizing ρ xmms mem with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.cons_append, execInstSeqXmm, bind]
      cases i.execXmm ρ xmms mem ctx with
      | none => rfl
      | some res => exact ih res.1 res.2.1 res.2.2

theorem execSeq_append (ρ : Env) (mem : Memory) (ctx : Word) (xs ys : List (Inst VReg)) :
    execSeq ρ mem ctx (xs ++ ys) =
      (execSeq ρ mem ctx xs).bind fun (ρ1, mem1) => execSeq ρ1 mem1 ctx ys := by
  induction xs generalizing ρ mem with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.cons_append, execSeq, bind]
      cases i.exec ρ mem ctx with
      | none => rfl
      | some res => exact ih res.1 res.2

private theorem unsplat4Byte?_spec {w : Word} {b : UInt8}
    (h : unsplat4Byte? w = some b) : Width.w32.truncate w = splat4Word b := by
  unfold unsplat4Byte? at h
  by_cases heq : (Width.w32.truncate w == splat4Word w.toUInt8) = true
  · simp only [heq, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact beq_iff_eq.1 heq
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem xmmIndex_inj {a b : X86.XMM} (h : X86.xmmIndex a = X86.xmmIndex b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem symXmm16Get_set {xmms : Array (Option (Row16 Nat))} (hsz : xmms.size = 16)
    (d r : X86.XMM) (v : Row16 Nat) :
    symXmm16Get (symXmm16Set xmms d v) r = if r = d then some v else symXmm16Get xmms r := by
  unfold symXmm16Get symXmm16Set
  have hd : X86.xmmIndex d < xmms.size := by rw [hsz]; exact X86.xmmIndex_lt d
  have hr : X86.xmmIndex r < xmms.size := by rw [hsz]; exact X86.xmmIndex_lt r
  have hsz' : (xmms.set! (X86.xmmIndex d) (some v)).size = 16 := by simp [hsz]
  rw [Array.getElem?_eq_getElem (by rw [hsz']; exact X86.xmmIndex_lt r)]
  by_cases hrd : r = d
  · subst hrd
    rw [array_get_set!_self xmms (X86.xmmIndex r) (some v) hr]
    simp
  · have hne : X86.xmmIndex d ≠ X86.xmmIndex r := fun e => hrd (xmmIndex_inj e.symm)
    rw [array_get_set!_ne xmms (X86.xmmIndex d) (X86.xmmIndex r) (some v) hr hne]
    simp only [hrd, ↓reduceIte, Array.getElem?_eq_getElem hr]

private theorem read128_of_readable {mem : Memory} {a : Word}
    (h : ∀ k < 16, mem.readable (a + UInt64.ofNat k) = true) :
    mem.read128? a = .ok (mem.read128 a) := by
  unfold X86.Memory.read128?
  have hr : X86.Memory.rangeAllowed mem.readable a 16 = true :=
    rangeAllowed_16_of_16x1 (fun i => h i.val i.isLt)
  simp [hr]

private theorem write128_of_writable {mem : Memory} {a : Word} {v : Vec128}
    (h : ∀ k < 16, mem.writable (a + UInt64.ofNat k) = true) :
    mem.write128? a v = .ok (mem.write128 a v) := by
  unfold X86.Memory.write128?
  have hw : X86.Memory.rangeAllowed mem.writable a 16 = true :=
    rangeAllowed_16_of_16x1 (fun i => h i.val i.isLt)
  simp [hw]

private theorem array_getD_set!_self (a : Array Bool) (i : Nat) (v : Bool) (hi : i < a.size) :
    (a.set! i v).getD i false = v := by
  simp only [Array.getD, Array.size_set!, hi, ↓reduceDIte]
  exact array_get_set!_self a i v hi

private theorem array_getD_set!_ne (a : Array Bool) (i j : Nat) (v : Bool) (hne : i ≠ j) :
    (a.set! i v).getD j false = a.getD j false := by
  by_cases hj : j < a.size
  · simp only [Array.getD, Array.size_set!, hj, ↓reduceDIte]
    exact array_get_set!_ne a i j v hj hne
  · simp only [Array.getD, Array.size_set!, hj, ↓reduceDIte]

private theorem array_lt_of_getD_true {a : Array Bool} {j : Nat} (h : a.getD j false = true) :
    j < a.size := by
  by_cases hj : j < a.size
  · exact hj
  · simp only [Array.getD, hj, ↓reduceDIte] at h; cases h

private theorem markRange16_size (arr : Array Bool) (k : Nat) :
    (markRange16 arr k).size = arr.size := by
  unfold markRange16
  suffices ∀ (xs : List Nat) (a : Array Bool),
      (xs.foldl (init := a) fun a i => a.set! (k + i) true).size = a.size from this _ arr
  intro xs; induction xs with
  | nil => intro a; rfl
  | cons x rest ih => intro a; simp only [List.foldl_cons]; rw [ih]; simp

private theorem markRange16_getD (arr : Array Bool) (k j : Nat) (hj : j < arr.size) :
    (markRange16 arr k).getD j false = (arr.getD j false || decide (k ≤ j ∧ j < k + 16)) := by
  have hgen : ∀ (n : Nat) (a : Array Bool), j < a.size →
      ((List.range n).foldl (init := a) fun a i => a.set! (k + i) true).getD j false =
        (a.getD j false || decide (k ≤ j ∧ j < k + n)) := by
    intro n; induction n with
    | zero =>
        intro a _
        simp only [List.range_zero, List.foldl_nil, Nat.add_zero, show ¬(k ≤ j ∧ j < k) by omega,
          decide_false, Bool.or_false]
    | succ m ih =>
        intro a hja
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hsM : ((List.range m).foldl (init := a) fun a i => a.set! (k + i) true).size = a.size := by
          have hs : ∀ (xs : List Nat) (b : Array Bool),
              (xs.foldl (init := b) fun b i => b.set! (k + i) true).size = b.size := by
            intro xs; induction xs with
            | nil => intro b; rfl
            | cons _ r ih' => intro b; simp only [List.foldl_cons]; rw [ih']; simp
          exact hs _ a
        by_cases hjm : j = k + m
        · subst hjm
          rw [array_getD_set!_self _ (k + m) true (by rw [hsM]; exact hja)]
          simp [show k ≤ k + m ∧ k + m < k + (m + 1) by omega]
        · rw [array_getD_set!_ne _ (k + m) j true (Ne.symm hjm), ih a hja]
          by_cases hlt : k ≤ j ∧ j < k + m
          · simp [hlt, show k ≤ j ∧ j < k + (m + 1) by omega]
          · simp [hlt, show ¬ (k ≤ j ∧ j < k + (m + 1)) by omega]
  exact hgen 16 arr hj

private theorem markRange16_getD_in (arr : Array Bool) (k j : Nat)
    (hj : j < arr.size) (hlo : k ≤ j) (hhi : j < k + 16) :
    (markRange16 arr k).getD j false = true := by
  rw [markRange16_getD arr k j hj]; simp [hlo, hhi]

private theorem markRange16_getD_mono (arr : Array Bool) (k j : Nat)
    (h : arr.getD j false = true) : (markRange16 arr k).getD j false = true := by
  rw [markRange16_getD arr k j (array_lt_of_getD_true h), h]; rfl

private theorem applyBinRow16_spec {dag : LaneDagU8} (hwf : DagWfU8 dag)
    (bop : U8BinOp) {a b : Row16 Nat}
    (ha : ∀ i : Fin 16, a.get i < dag.size)
    (hb : ∀ i : Fin 16, b.get i < dag.size)
    (init : Nat → Fin 16 → UInt8) :
    let res := applyBinRow16 dag bop a b
    DagWfU8 res.2 ∧ DagExtU8 dag res.2 ∧
    ∀ i : Fin 16, res.1.get i < res.2.size ∧
      evalDagU8 res.2 init (res.1.get i) =
        bop.eval (evalDagU8 dag init (a.get i)) (evalDagU8 dag init (b.get i)) := by
  have hfold : ∀ (n : Nat) (hn : n ≤ 16),
      let p := ((List.finRange 16).take n).foldl (init := (dag, (#[] : Array Nat))) fun (d, acc) i =>
        let (nid, d1) := d.mkBin bop (a.get i) (b.get i)
        (d1, acc.push nid)
      DagWfU8 p.1 ∧ DagExtU8 dag p.1 ∧ p.2.size = n ∧
      ∀ (i : Fin 16), i.val < n →
        p.2.getD i.val 0 < p.1.size ∧
        evalDagU8 p.1 init (p.2.getD i.val 0) =
          bop.eval (evalDagU8 dag init (a.get i)) (evalDagU8 dag init (b.get i)) := by
    intro n; induction n with
    | zero =>
        intro _
        exact ⟨hwf, DagExtU8.refl dag, by simp, fun i hi => by omega⟩
    | succ m ih =>
        intro hm
        have hlt : m < (List.finRange 16).length := by simp; omega
        have htake : (List.finRange 16).take (m + 1) = (List.finRange 16).take m ++ [(List.finRange 16)[m]'hlt] :=
          List.take_succ_eq_append_getElem hlt
        have helem : (List.finRange 16)[m]'hlt = ⟨m, by omega⟩ := by simp
        rw [htake, helem, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hwfM, hextM, hszM, hevM⟩ := ih (by omega)
        dsimp only at hwfM hextM hszM hevM ⊢
        generalize hprev : ((List.finRange 16).take m).foldl (init := (dag, (#[] : Array Nat)))
          (fun x i => ((x.1.mkBin bop (a.get i) (b.get i)).2, x.2.push (x.1.mkBin bop (a.get i) (b.get i)).1)) = prev
          at hwfM hextM hszM hevM ⊢
        have ham : a.get ⟨m, by omega⟩ < prev.1.size := Nat.lt_of_lt_of_le (ha _) hextM.le
        have hbm : b.get ⟨m, by omega⟩ < prev.1.size := Nat.lt_of_lt_of_le (hb _) hextM.le
        obtain ⟨hnlt, hwf1, hext1, hnev⟩ := mkBin_spec hwfM bop ham hbm init
        refine ⟨hwf1, hextM.trans hext1, by simp [hszM], fun i hi => ?_⟩
        by_cases him : i.val < m
        · have hip : i.val < prev.2.size := by omega
          have hget : (prev.2.push (prev.1.mkBin bop (a.get ⟨m, by omega⟩) (b.get ⟨m, by omega⟩)).1).getD i.val 0 =
              prev.2.getD i.val 0 := by
            simp only [Array.getD, Array.size_push, show i.val < prev.2.size + 1 by omega, hip, ↓reduceDIte]
            exact Array.getElem_push_lt hip
          rw [hget]
          obtain ⟨hlt0, hev0⟩ := hevM i him
          exact ⟨Nat.lt_of_lt_of_le hlt0 hext1.le, (evalDagU8_ext hwfM hwf1 hext1 init _ hlt0).trans hev0⟩
        · have hieq : i = ⟨m, by omega⟩ := Fin.ext (show i.val = m by omega)
          rw [hieq]
          have hget : (prev.2.push (prev.1.mkBin bop (a.get ⟨m, by omega⟩) (b.get ⟨m, by omega⟩)).1).getD m 0 =
              (prev.1.mkBin bop (a.get ⟨m, by omega⟩) (b.get ⟨m, by omega⟩)).1 := by
            have hltP : m < (prev.2.push (prev.1.mkBin bop (a.get ⟨m, by omega⟩) (b.get ⟨m, by omega⟩)).1).size := by
              rw [Array.size_push, hszM]; omega
            simp only [Array.getD, hltP, ↓reduceDIte]
            have := Array.getElem_push_eq (xs := prev.2)
              (x := (prev.1.mkBin bop (a.get ⟨m, by omega⟩) (b.get ⟨m, by omega⟩)).1)
            simpa [hszM] using this
          rw [show (⟨m, by omega⟩ : Fin 16).val = m from rfl, hget]
          refine ⟨hnlt, hnev.trans ?_⟩
          rw [evalDagU8_ext hwf hwfM hextM init _ (ha _), evalDagU8_ext hwf hwfM hextM init _ (hb _)]
  have h16 := hfold 16 (Nat.le_refl 16)
  have htake16 : (List.finRange 16).take 16 = List.finRange 16 := List.take_of_length_le (by simp)
  rw [htake16] at h16
  obtain ⟨hwf', hext', _, hev'⟩ := h16
  unfold applyBinRow16
  refine ⟨hwf', hext', fun i => ?_⟩
  rw [Row16.get_ofFn]
  exact hev' i i.isLt

/-- Invariant linking concrete vector execution `(σ, xmms, mem)` to symbolic vector state `st : SymVecU8`. -/
structure VecInvU8 (L : LayoutU8) (dead D : List VReg) (σ₀ : Env) (mem₀ : Memory) (ctx : Word)
    (dstP srcP src2P : Word) (dagStart : LaneDagU8)
    (st : SymVecU8) (σ : Env) (xmms : X86.Xmms) (mem : Memory) : Prop where
  dagWf : DagWfU8 st.dag
  dagExt : DagExtU8 dagStart st.dag
  xmmsSize : xmms.size = 16
  symXmmsSize : st.xmms.size = 16
  dstMemSz : st.dstMem.size = L.dstRows.size
  srcNodesSz : st.srcNodes.size = L.srcCount
  src2NodesSz : st.src2Nodes.size = L.src2Count
  dstReadSz : st.dstReadRows.size = L.dstRows.size
  dstWriteSz : st.dstWriteRows.size = L.dstRows.size
  srcReadSz : st.srcReadMask.size = L.srcCount
  src2ReadSz : st.src2ReadMask.size = L.src2Count
  envEq : EnvEq D σ₀ σ
  dstPre : ∀ r ∈ L.dst.uses, σ[r]? = σ₀[r]?
  srcPre : L.srcCount = 0 ∨ ∀ r ∈ L.src.uses, σ[r]? = σ₀[r]?
  src2Pre : L.src2Count = 0 ∨ ∀ r ∈ L.src2.uses, σ[r]? = σ₀[r]?
  splatGprsVal : ∀ t b, st.splatGprs.find? (·.1 == t) = some (t, b) →
    σ[t]? = some (Width.w32.truncate (splat4Word b))
  perms : mem.readable = mem₀.readable ∧ mem.writable = mem₀.writable
  srcNodesVal : ∀ k (hk : k < L.srcCount),
    st.srcNodes[k]'(by omega) < st.dag.size ∧
    evalDagU8 st.dag (layoutInitU8 L mem₀ dstP srcP src2P) (st.srcNodes[k]'(by omega)) =
      mem₀.bytes (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat k)
  src2NodesVal : ∀ k (hk : k < L.src2Count),
    st.src2Nodes[k]'(by omega) < st.dag.size ∧
    evalDagU8 st.dag (layoutInitU8 L mem₀ dstP srcP src2P) (st.src2Nodes[k]'(by omega)) =
      mem₀.bytes (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat k)
  xmmsVal : ∀ (x : X86.XMM) (row : Row16 Nat),
    symXmm16Get st.xmms x = some row →
    ∃ v : Vec128, xmms.get x = some v ∧
      ∀ l : Fin 16, row.get l < st.dag.size ∧
        vecByte v l.val = evalDagU8 st.dag (layoutInitU8 L mem₀ dstP srcP src2P) (row.get l)
  dstMemVal : ∀ r (hr : r < L.dstRows.size) (l : Fin 16),
    (st.dstMem[r]'(by omega)).get l < st.dag.size ∧
    mem.bytes (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat l.val) =
      evalDagU8 st.dag (layoutInitU8 L mem₀ dstP srcP src2P) ((st.dstMem[r]'(by omega)).get l)
  memOutside : ∀ p,
    (∀ r < L.dstRows.size, ∀ b < 16, p ≠ dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) →
    mem.bytes p = mem₀.bytes p
  memUnwritten : st.seenDstStore = false → mem = mem₀

private theorem vecInv_extend_dag {L : LayoutU8} {dead D : List VReg} {σ₀ : Env} {mem₀ : Memory} {ctx : Word}
    {dstP srcP src2P : Word} {dagStart : LaneDagU8} {st : SymVecU8} {σ : Env} {xmms : X86.Xmms} {mem : Memory}
    (hinv : VecInvU8 L dead D σ₀ mem₀ ctx dstP srcP src2P dagStart st σ xmms mem)
    {dag' : LaneDagU8} (hwf' : DagWfU8 dag') (hext : DagExtU8 st.dag dag') :
    VecInvU8 L dead D σ₀ mem₀ ctx dstP srcP src2P dagStart { st with dag := dag' } σ xmms mem :=
  { hinv with
    dagWf := hwf'
    dagExt := hinv.dagExt.trans hext
    srcNodesVal := fun k hk =>
      let ⟨hlt, hev⟩ := hinv.srcNodesVal k hk
      ⟨Nat.lt_of_lt_of_le hlt hext.le, (evalDagU8_ext hinv.dagWf hwf' hext _ _ hlt).trans hev⟩
    src2NodesVal := fun k hk =>
      let ⟨hlt, hev⟩ := hinv.src2NodesVal k hk
      ⟨Nat.lt_of_lt_of_le hlt hext.le, (evalDagU8_ext hinv.dagWf hwf' hext _ _ hlt).trans hev⟩
    xmmsVal := fun x row hg =>
      let ⟨v, hv, hl⟩ := hinv.xmmsVal x row hg
      ⟨v, hv, fun l =>
        let ⟨hlt, hev⟩ := hl l
        ⟨Nat.lt_of_lt_of_le hlt hext.le, hev.trans (evalDagU8_ext hinv.dagWf hwf' hext _ _ hlt).symm⟩⟩
    dstMemVal := fun r hr l =>
      let ⟨hlt, hev⟩ := hinv.dstMemVal r hr l
      ⟨Nat.lt_of_lt_of_le hlt hext.le, hev.trans (evalDagU8_ext hinv.dagWf hwf' hext _ _ hlt).symm⟩ }

private theorem vecInv_set_xmm {L : LayoutU8} {dead D : List VReg} {σ₀ : Env} {mem₀ : Memory} {ctx : Word}
    {dstP srcP src2P : Word} {dagStart : LaneDagU8} {st : SymVecU8} {σ : Env} {xmms : X86.Xmms} {mem : Memory}
    (hinv : VecInvU8 L dead D σ₀ mem₀ ctx dstP srcP src2P dagStart st σ xmms mem)
    (d : X86.XMM) (row : Row16 Nat) (v : Vec128)
    (hrow : ∀ l : Fin 16, row.get l < st.dag.size ∧
      vecByte v l.val = evalDagU8 st.dag (layoutInitU8 L mem₀ dstP srcP src2P) (row.get l)) :
    VecInvU8 L dead D σ₀ mem₀ ctx dstP srcP src2P dagStart
      { st with xmms := symXmm16Set st.xmms d row } σ (xmms.set d (some v)) mem :=
  { hinv with
    xmmsSize := by rw [X86.Xmms.size_set]; exact hinv.xmmsSize
    symXmmsSize := by simp [symXmm16Set, hinv.symXmmsSize]
    xmmsVal := fun x row' hg => by
      rw [symXmm16Get_set hinv.symXmmsSize] at hg
      rw [X86.Xmms.get_set _ hinv.xmmsSize]
      by_cases hxd : x = d
      · subst hxd
        simp only [↓reduceIte, Option.some.injEq] at hg ⊢; subst hg
        exact ⟨v, rfl, hrow⟩
      · simp only [hxd, ↓reduceIte] at hg ⊢
        exact hinv.xmmsVal x row' hg }

private theorem symStepVecU8_mono {L : LayoutU8} {dead : List VReg} {st st' : SymVecU8} {inst : Inst VReg}
    (h : symStepVecU8 L dead st inst = some st') :
    (∀ r, st.dstReadRows.getD r false = true → st'.dstReadRows.getD r false = true) ∧
    (∀ r, st.dstWriteRows.getD r false = true → st'.dstWriteRows.getD r false = true) ∧
    (∀ k, st.srcReadMask.getD k false = true → st'.srcReadMask.getD k false = true) ∧
    (∀ k, st.src2ReadMask.getD k false = true → st'.src2ReadMask.getD k false = true) ∧
    (st.srcLoadAfterDstStore = true → st'.srcLoadAfterDstStore = true) ∧
    (st.src2LoadAfterDstStore = true → st'.src2LoadAfterDstStore = true) := by
  have hsetT : ∀ (a : Array Bool) (idx j : Nat), a.getD j false = true → (a.set! idx true).getD j false = true := by
    intro a idx j hj
    have hlt : j < a.size := array_lt_of_getD_true hj
    by_cases hij : j = idx
    · subst hij; exact array_getD_set!_self a j true hlt
    · rw [array_getD_set!_ne a idx j true (Ne.symm hij)]; exact hj
  have hmarkT : ∀ (a : Array Bool) (k j : Nat), a.getD j false = true → (markRange16 a k).getD j false = true :=
    fun a k j hj => markRange16_getD_mono a k j hj
  cases inst with
  | op o defs args =>
      cases defs with
      | cons t drest =>
          cases drest with
          | nil =>
              cases args with
              | cons a1 arest =>
                  cases a1 with
                  | i w =>
                      cases arest with
                      | nil =>
                          simp only [symStepVecU8, bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
                          obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
                          exact ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, id, id⟩
                      | cons _ _ => simp [symStepVecU8] at h
                  | _ => simp [symStepVecU8] at h
              | nil => simp [symStepVecU8] at h
          | cons _ _ => simp [symStepVecU8] at h
      | nil => simp [symStepVecU8] at h
  | vec vi =>
      cases vi with
      | vmovdFromGpr dst t =>
          simp only [symStepVecU8, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          exact ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, id, id⟩
      | vpshufd dst src imm =>
          simp only [symStepVecU8, bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨_, _, _, _, rfl⟩ := h
          exact ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, id, id⟩
      | vload128 dst src =>
          simp only [symStepVecU8] at h
          cases hdr : L.lookupDstRow src with
          | some r =>
              simp only [hdr, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
              obtain ⟨_, _, rfl⟩ := h
              exact ⟨fun j => hsetT st.dstReadRows r j, fun _ => id, fun _ => id, fun _ => id, id, id⟩
          | none =>
              simp only [hdr] at h
              cases hsr : L.lookupSrcRow src with
              | some k =>
                  simp only [hsr, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                  obtain ⟨_, _, rfl⟩ := h
                  dsimp only
                  exact ⟨fun _ => id, fun _ => id, fun j => hmarkT st.srcReadMask k j, fun _ => id,
                         fun hs => by simp [hs], id⟩
              | none =>
                  simp only [hsr] at h
                  cases hs2r : L.lookupSrc2Row src with
                  | none => simp [hs2r] at h
                  | some k =>
                      simp only [hs2r, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                      obtain ⟨_, _, rfl⟩ := h
                      dsimp only
                      exact ⟨fun _ => id, fun _ => id, fun _ => id, fun j => hmarkT st.src2ReadMask k j,
                             id, fun hs => by simp [hs]⟩
      | vstore128 dst src =>
          simp only [symStepVecU8, bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨_, _, r, _, _, _, rfl⟩ := h
          exact ⟨fun _ => id, fun j => hsetT st.dstWriteRows r j, fun _ => id, fun _ => id, id, id⟩
      | vmov dst src =>
          simp only [symStepVecU8, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          exact ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, id, id⟩
      | vzero dst =>
          simp only [symStepVecU8, Option.some.injEq] at h; subst h
          exact ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, id, id⟩
      | vbin op dst src =>
          simp only [symStepVecU8, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨_, _, _, _, _, _, rfl⟩ := h
          exact ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, id, id⟩
      | vshift _ _ _ | vmovdToGpr _ _ | vmovqFromGpr _ _ | vmovqToGpr _ _ | vpmovmskb _ _ =>
          simp [symStepVecU8] at h
  | zero _ | move _ _ | fused _ _ _ _ _ | chain _ | vec16 _ _ _ _ | call _ _ _ | externCall _ _ _ =>
      simp [symStepVecU8] at h

private theorem foldlM_symStepVecU8_mono {L : LayoutU8} {dead : List VReg} :
    ∀ {xs : List (Inst VReg)} {st st' : SymVecU8},
      xs.foldlM (symStepVecU8 L dead) st = some st' →
      (∀ r, st.dstReadRows.getD r false = true → st'.dstReadRows.getD r false = true) ∧
      (∀ r, st.dstWriteRows.getD r false = true → st'.dstWriteRows.getD r false = true) ∧
      (∀ k, st.srcReadMask.getD k false = true → st'.srcReadMask.getD k false = true) ∧
      (∀ k, st.src2ReadMask.getD k false = true → st'.src2ReadMask.getD k false = true) ∧
      (st.srcLoadAfterDstStore = true → st'.srcLoadAfterDstStore = true) ∧
      (st.src2LoadAfterDstStore = true → st'.src2LoadAfterDstStore = true)
  | [], _, _, h => by
      simp only [List.foldlM_nil, pure, Option.some.injEq] at h; subst h
      exact ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, id, id⟩
  | i :: rest, st, st', h => by
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
      obtain ⟨st1, h1, h2⟩ := h
      obtain ⟨a1, b1, c1, d1, e1, f1⟩ := symStepVecU8_mono h1
      obtain ⟨a2, b2, c2, d2, e2, f2⟩ := foldlM_symStepVecU8_mono h2
      exact ⟨fun r h => a2 r (a1 r h), fun r h => b2 r (b1 r h),
             fun k h => c2 k (c1 k h), fun k h => d2 k (d1 k h),
             fun h => e2 (e1 h), fun h => f2 (f1 h)⟩

private theorem symStepVecU8_sound {L : LayoutU8} {dead D : List VReg} {σ₀ : Env} {mem₀ : Memory} {ctx : Word}
    {dstP srcP src2P : Word} {dagStart : LaneDagU8} {disj : Prop}
    {st st' : SymVecU8} {inst : Inst VReg} {σ : Env} {xmms : X86.Xmms} {mem : Memory}
    (hok : L.ok = true) (hne : L.dstRows.isEmpty = false)
    (hsub : ∀ d ∈ dead, d ∈ D)
    (hdstP : evalPrefix σ₀ ctx L.dst = some dstP)
    (hsrcP : L.srcCount = 0 ∨ evalPrefix σ₀ ctx L.src = some srcP)
    (hsrc2P : L.src2Count = 0 ∨ evalPrefix σ₀ ctx L.src2 = some src2P)
    (hdisj : disj → DstSrcDisjointU8 L dstP srcP)
    (hinv : VecInvU8 L dead D σ₀ mem₀ ctx dstP srcP src2P dagStart st σ xmms mem)
    (hsym : symStepVecU8 L dead st inst = some st')
    (hdstR : ∀ r < L.dstRows.size, st'.dstReadRows.getD r false = true →
      ∀ b < 16, mem₀.readable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) = true)
    (hdstW : ∀ r < L.dstRows.size, st'.dstWriteRows.getD r false = true →
      ∀ b < 16, mem₀.writable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) = true)
    (hsrcR : ∀ k < L.srcCount, st'.srcReadMask.getD k false = true →
      mem₀.readable (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat k) = true)
    (hsrc2R : ∀ k < L.src2Count, st'.src2ReadMask.getD k false = true →
      mem₀.readable (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat k) = true)
    (hsrcGuard : st'.srcLoadAfterDstStore = true → disj)
    (hsrc2NoAfter : st'.src2LoadAfterDstStore = false) :
    ∃ σ' xmms' mem', inst.execXmm σ xmms mem ctx = some (σ', xmms', mem') ∧
      VecInvU8 L dead D σ₀ mem₀ ctx dstP srcP src2P dagStart st' σ' xmms' mem' := by
  have hdstMemSz := hinv.dstMemSz
  have hsrcNodesSz := hinv.srcNodesSz
  have hsrc2NodesSz := hinv.src2NodesSz
  have hdstReadSz := hinv.dstReadSz
  have hdstWriteSz := hinv.dstWriteSz
  have hsrcReadSz := hinv.srcReadSz
  have hsrc2ReadSz := hinv.src2ReadSz
  have hro : rowOffsOk L.dstRows = true := (LayoutU8.ok_mem_props hok hne).1
  cases inst with
  | op o defs args =>
      cases defs with
      | cons t drest =>
          cases drest with
          | nil =>
              cases args with
              | cons a1 arest =>
                  cases a1 with
                  | i w =>
                      cases arest with
                      | nil =>
                          simp only [symStepVecU8, bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                          obtain ⟨_, ho, _, hdeadT, _, hsafeT, b, hunspl, rfl⟩ := hsym
                          have hoEq : o = mov32OI := by
                            cases h : (o == mov32OI)
                            · simp [h] at ho
                            · exact beq_iff_eq.1 h
                          subst hoEq
                          have htDead : t ∈ dead := by
                            split at hdeadT
                            · rename_i ht; exact List.contains_iff_mem.1 ht
                            · cases hdeadT
                          have hsafeT' : (!L.dst.uses.contains t &&
                              (L.srcCount == 0 || !L.src.uses.contains t) &&
                              (L.src2Count == 0 || !L.src2.uses.contains t)) = true := by
                            split at hsafeT
                            · assumption
                            · cases hsafeT
                          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hsafeT'
                          obtain ⟨⟨htNotDst, htNotSrc⟩, htNotSrc2⟩ := hsafeT'
                          have hwEq : Width.w32.truncate w = splat4Word b := unsplat4Byte?_spec hunspl
                          have htrSplat : Width.w32.truncate (splat4Word b) = splat4Word b := by
                            rw [← hwEq]
                            simp only [Width.truncate, Width.mask, UInt64.and_assoc]
                            congr 1
                          have hexOp : Inst.exec σ mem ctx (.op mov32OI [t] [.i w]) =
                              some (σ.insert t (Width.w32.truncate (splat4Word b)), mem) := by
                            rw [htrSplat, ← hwEq]
                            exact exec_movImm (w := .w32) (form := .OI) (.inl ⟨rfl, rfl⟩) t w
                          have hexXmm : Inst.execXmm σ xmms mem ctx (.op mov32OI [t] [.i w]) =
                              some (σ.insert t (Width.w32.truncate (splat4Word b)), xmms, mem) := by
                            simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hexOp
                            obtain ⟨bs, hbs, ⟨r', m', fl'⟩, hxb, rfl, rfl⟩ := hexOp
                            simp [Inst.execXmm, hbs, hxb]
                          refine ⟨σ.insert t (Width.w32.truncate (splat4Word b)), xmms, mem, hexXmm, ?_⟩
                          refine { hinv with
                            envEq := fun r hr => by
                              rw [env_insert_ne (fun e => hr (by subst e; exact hsub t htDead))]; exact hinv.envEq r hr
                            dstPre := fun r hr => by
                              rw [env_insert_ne (fun e => by subst e; rw [List.contains_iff_mem.2 hr] at htNotDst; cases htNotDst)]
                              exact hinv.dstPre r hr
                            srcPre := by
                              by_cases h0 : L.srcCount = 0
                              · exact .inl h0
                              · exact .inr fun r hr => by
                                  have hnt := htNotSrc.resolve_left h0
                                  rw [env_insert_ne (fun e => by subst e; rw [List.contains_iff_mem.2 hr] at hnt; cases hnt)]
                                  exact (hinv.srcPre.resolve_left h0) r hr
                            src2Pre := by
                              by_cases h0 : L.src2Count = 0
                              · exact .inl h0
                              · exact .inr fun r hr => by
                                  have hnt := htNotSrc2.resolve_left h0
                                  rw [env_insert_ne (fun e => by subst e; rw [List.contains_iff_mem.2 hr] at hnt; cases hnt)]
                                  exact (hinv.src2Pre.resolve_left h0) r hr
                            splatGprsVal := ?_ }
                          intro t' b' hf
                          by_cases htt' : t' = t
                          · subst htt'
                            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hf
                            obtain ⟨_, rfl⟩ := hf; simp
                          · have hne : (t == t') = false := beq_false_of_ne (Ne.symm htt')
                            simp only [List.find?_cons, hne] at hf
                            have hfilt : (st.splatGprs.filter (·.1 != t)).find? (·.1 == t') = st.splatGprs.find? (·.1 == t') := by
                              induction st.splatGprs with
                              | nil => rfl
                              | cons p ps ih =>
                                  by_cases hp : p.1 = t
                                  · subst hp; simp [beq_false_of_ne (Ne.symm htt'), ih]
                                  · have h1 : (p.1 != t) = true := bne_iff_ne.2 hp
                                    simp only [List.filter_cons, h1, ↓reduceIte, List.find?_cons]
                                    cases p.1 == t'
                                    · exact ih
                                    · rfl
                            rw [hfilt] at hf
                            rw [env_insert_ne (Ne.symm htt')]
                            exact hinv.splatGprsVal t' b' hf
                      | cons _ _ => simp [symStepVecU8] at hsym
                  | _ => simp [symStepVecU8] at hsym
              | nil => simp [symStepVecU8] at hsym
          | cons _ _ => simp [symStepVecU8] at hsym
      | nil => simp [symStepVecU8] at hsym
  | vec vi =>
      cases vi with
      | vmovdFromGpr dst t =>
          simp only [symStepVecU8, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
          obtain ⟨⟨t', b⟩, hfind, rfl⟩ := hsym
          have htEq : t' = t := by
            have h1 := List.find?_some hfind
            exact beq_iff_eq.1 h1
          subst t'
          have hσt : σ[t]? = some (Width.w32.truncate (splat4Word b)) := hinv.splatGprsVal t b hfind
          have hbvEq : BitVec.ofNat 128 (Width.w32.truncate (splat4Word b)).toNat &&& 0xffffffff#128 =
              BitVec.ofNat 128 (splat4Word b &&& 0xffffffff).toNat := by
            apply BitVec.eq_of_toNat_eq
            have hlt2 : (splat4Word b &&& 0xffffffff).toNat < 2 ^ 128 := Nat.lt_trans (u64_lt _) (by decide)
            have hmod : ((splat4Word b).toNat &&& (0xffffffff : Word).toNat) % 2 ^ 128 =
                (splat4Word b).toNat &&& (0xffffffff : Word).toNat := by
              simpa [UInt64.toNat_and] using Nat.mod_eq_of_lt hlt2
            simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Width.truncate, Width.mask, UInt64.toNat_and]
            rw [hmod, show (0xffffffff : Word).toNat = 4294967295 by decide,
                show (4294967295 : Nat) % 2 ^ 128 = 4294967295 by decide,
                Nat.and_assoc, Nat.and_self]
          have hexXmm : Inst.execXmm σ xmms mem ctx (.vec (.vmovdFromGpr dst t)) =
              some (σ, xmms.set dst (some (BitVec.ofNat 128 (splat4Word b &&& 0xffffffff).toNat)), mem) := by
            simp [Inst.execXmm, VecInst.exec, hσt, hbvEq]
          obtain ⟨hltb, hwf1, hext1, hevb⟩ := mkConst_spec hinv.dagWf b (layoutInitU8 L mem₀ dstP srcP src2P)
          obtain ⟨hltz, hwf2, hext2, hevz⟩ := mkConst_spec hwf1 0 (layoutInitU8 L mem₀ dstP srcP src2P)
          have hinv2 := vecInv_extend_dag hinv hwf2 (hext1.trans hext2)
          refine ⟨σ, xmms.set dst (some (BitVec.ofNat 128 (splat4Word b &&& 0xffffffff).toNat)), mem, hexXmm, ?_⟩
          refine vecInv_set_xmm hinv2 dst _ _ fun l => ?_
          rw [Row16.get_ofFn, vecByte_splat4_vmovd]
          by_cases hl4 : l.val < 4
          · simp only [hl4, ↓reduceIte]
            exact ⟨Nat.lt_of_lt_of_le hltb hext2.le,
                   by rw [evalDagU8_ext hwf1 hwf2 hext2 _ _ hltb, hevb]⟩
          · simp only [hl4, ↓reduceIte]
            exact ⟨hltz, hevz.symm⟩
      | vpshufd dst src imm =>
          simp only [symStepVecU8, bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at hsym
          obtain ⟨_, himm, a, hget, rfl⟩ := hsym
          have himm0 : imm = 0 := by
            cases h : (imm == 0) <;> simp [h] at himm; exact beq_iff_eq.1 h
          subst himm0
          obtain ⟨va, hva, hlanes⟩ := hinv.xmmsVal src a hget
          have hexXmm : Inst.execXmm σ xmms mem ctx (.vec (.vpshufd dst src 0)) =
              some (σ, xmms.set dst (some (vecShuf32 va (X86.signExtend8 0))), mem) := by
            simp [Inst.execXmm, VecInst.exec, hva]
          refine ⟨σ, xmms.set dst (some (vecShuf32 va (X86.signExtend8 0))), mem, hexXmm, ?_⟩
          refine vecInv_set_xmm hinv dst _ _ fun l => ?_
          rw [Row16.get_ofFn, vecByte_vpshufd_zero]
          exact hlanes ⟨l.val % 4, by omega⟩
      | vload128 dst src =>
          simp only [symStepVecU8] at hsym
          cases hdr : L.lookupDstRow src with
          | some r =>
              simp only [hdr, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
              obtain ⟨row, hget, rfl⟩ := hsym
              obtain ⟨hamb, hami, hrLt, hdisp⟩ := lookupDstRowU8_spec hdr
              have hdstPr : evalPrefix σ ctx L.dst = some dstP := (evalPrefix_congr hinv.dstPre).trans hdstP
              have haddr : evalAmode σ ctx src = some (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) := by
                rw [evalAmode_eq_evalPrefix, addrPrefix_eq hamb hami, hdstPr, hdisp]; rfl
              have hrowEq : st.dstMem[r]'(by omega) = row := by
                rw [Array.getElem?_eq_getElem (by omega : r < st.dstMem.size)] at hget
                exact Option.some.inj hget
              have hreadMask : (st.dstReadRows.set! r true).getD r false = true :=
                array_getD_set!_self st.dstReadRows r true (by omega)
              have hreadable : ∀ b < 16, mem.readable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) = true := by
                intro b hb; rw [hinv.perms.1]; exact hdstR r hrLt hreadMask b hb
              have hread128 := read128_of_readable hreadable
              have hexXmm : Inst.execXmm σ xmms mem ctx (.vec (.vload128 dst src)) =
                  some (σ, xmms.set dst (some (mem.read128 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32))), mem) := by
                simp [Inst.execXmm, VecInst.exec, haddr, hread128]
              refine ⟨σ, xmms.set dst (some (mem.read128 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32))), mem, hexXmm, ?_⟩
              have hinv1 : VecInvU8 L dead D σ₀ mem₀ ctx dstP srcP src2P dagStart
                  { st with dstReadRows := st.dstReadRows.set! r true } σ xmms mem :=
                { hinv with dstReadSz := by simp [hdstReadSz] }
              refine vecInv_set_xmm hinv1 dst row _ fun l => ?_
              rw [vecByte_read128, ← hrowEq]
              exact hinv.dstMemVal r hrLt l
          | none =>
              simp only [hdr] at hsym
              cases hsr : L.lookupSrcRow src with
              | some k =>
                  simp only [hsr, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                  obtain ⟨row, hget, rfl⟩ := hsym
                  obtain ⟨hsrcNe, hamb, hami, hk16, hdisp⟩ := lookupSrcRowU8_spec hsr
                  have hsrcP0 : evalPrefix σ₀ ctx L.src = some srcP := hsrcP.resolve_left hsrcNe
                  have hsrcPr : evalPrefix σ ctx L.src = some srcP :=
                    (evalPrefix_congr (hinv.srcPre.resolve_left hsrcNe)).trans hsrcP0
                  have hk32 : k < 2 ^ 32 := by
                    have := (LayoutU8.ok_mem_props hok hne).2.2.2.1.resolve_left hsrcNe; omega
                  have haddr : evalAmode σ ctx src = some (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat k) := by
                    rw [evalAmode_eq_evalPrefix, addrPrefix_eq hamb hami, hsrcPr]
                    simp only [Option.map_some, Option.some.injEq]
                    rw [signExtend32_add_nat_gen hk32 hdisp, UInt64.add_assoc]
                  have hreadable : ∀ b < 16, mem.readable (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat k + UInt64.ofNat b) = true := by
                    intro b hb
                    rw [hinv.perms.1, UInt64.add_assoc, ← UInt64.ofNat_add]
                    dsimp only at hsrcR
                    exact hsrcR (k + b) (by omega) (markRange16_getD_in st.srcReadMask k (k + b) (by omega) (by omega) (by omega))
                  have hread128 := read128_of_readable hreadable
                  have hexXmm : Inst.execXmm σ xmms mem ctx (.vec (.vload128 dst src)) =
                      some (σ, xmms.set dst (some (mem.read128 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat k))), mem) := by
                    simp [Inst.execXmm, VecInst.exec, haddr, hread128]
                  have hrowEq : ∀ l : Fin 16, row.get l = st.srcNodes[k + l.val]'(by omega) := by
                    intro l
                    unfold readNodes16? at hget
                    simp only [show k + 16 ≤ st.srcNodes.size by omega, ↓reduceDIte, Option.some.injEq] at hget
                    rw [← hget, Row16.get_ofFn]
                  have hmemSrc : ∀ b < 16,
                      mem.bytes (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat k + UInt64.ofNat b) =
                        mem₀.bytes (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (k + b)) := by
                    intro b hb
                    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
                    by_cases hseen : st.seenDstStore = true
                    · have hafter : (st.srcLoadAfterDstStore || st.seenDstStore) = true := by simp [hseen]
                      have hd := hdisj (hsrcGuard hafter)
                      exact hinv.memOutside _ (fun r hr j hj heq => hd r hr j hj (k + b) (by omega) heq.symm)
                    · rw [hinv.memUnwritten (Bool.eq_false_iff.2 hseen)]
                  refine ⟨σ, xmms.set dst (some (mem.read128 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat k))), mem, hexXmm, ?_⟩
                  have hmSz : (markRange16 st.srcReadMask k).size = L.srcCount := by
                    rw [markRange16_size]; exact hsrcReadSz
                  generalize markRange16 st.srcReadMask k = mMask at hmSz ⊢
                  have hinv1 : VecInvU8 L dead D σ₀ mem₀ ctx dstP srcP src2P dagStart
                      { st with
                        srcReadMask := mMask
                        srcLoadAfterDstStore := st.srcLoadAfterDstStore || st.seenDstStore } σ xmms mem :=
                    { hinv with srcReadSz := hmSz }
                  refine vecInv_set_xmm hinv1 dst row _ fun l => ?_
                  rw [vecByte_read128, hmemSrc l.val l.isLt, hrowEq l]
                  obtain ⟨hlt, hev⟩ := hinv.srcNodesVal (k + l.val) (by omega)
                  exact ⟨hlt, hev.symm⟩
              | none =>
                  simp only [hsr] at hsym
                  cases hs2r : L.lookupSrc2Row src with
                  | none => simp [hs2r] at hsym
                  | some k =>
                      simp only [hs2r, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                      obtain ⟨row, hget, rfl⟩ := hsym
                      obtain ⟨hsrc2Ne, hamb, hami, hk16, hdisp⟩ := lookupSrc2RowU8_spec hs2r
                      have hsrc2P0 : evalPrefix σ₀ ctx L.src2 = some src2P := hsrc2P.resolve_left hsrc2Ne
                      have hsrc2Pr : evalPrefix σ ctx L.src2 = some src2P :=
                        (evalPrefix_congr (hinv.src2Pre.resolve_left hsrc2Ne)).trans hsrc2P0
                      have hk32 : k < 2 ^ 32 := by
                        have := (LayoutU8.ok_mem_props hok hne).2.2.2.2.resolve_left hsrc2Ne; omega
                      have haddr : evalAmode σ ctx src = some (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat k) := by
                        rw [evalAmode_eq_evalPrefix, addrPrefix_eq hamb hami, hsrc2Pr]
                        simp only [Option.map_some, Option.some.injEq]
                        rw [signExtend32_add_nat_gen hk32 hdisp, UInt64.add_assoc]
                      have hreadable : ∀ b < 16, mem.readable (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat k + UInt64.ofNat b) = true := by
                        intro b hb
                        rw [hinv.perms.1, UInt64.add_assoc, ← UInt64.ofNat_add]
                        dsimp only at hsrc2R
                        exact hsrc2R (k + b) (by omega) (markRange16_getD_in st.src2ReadMask k (k + b) (by omega) (by omega) (by omega))
                      have hread128 := read128_of_readable hreadable
                      have hexXmm : Inst.execXmm σ xmms mem ctx (.vec (.vload128 dst src)) =
                          some (σ, xmms.set dst (some (mem.read128 (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat k))), mem) := by
                        simp [Inst.execXmm, VecInst.exec, haddr, hread128]
                      have hrowEq : ∀ l : Fin 16, row.get l = st.src2Nodes[k + l.val]'(by omega) := by
                        intro l
                        unfold readNodes16? at hget
                        simp only [show k + 16 ≤ st.src2Nodes.size by omega, ↓reduceDIte, Option.some.injEq] at hget
                        rw [← hget, Row16.get_ofFn]
                      have hseenF : st.seenDstStore = false := by
                        simp only [Bool.or_eq_false_iff] at hsrc2NoAfter; exact hsrc2NoAfter.2
                      have hmemEq : mem = mem₀ := hinv.memUnwritten hseenF
                      refine ⟨σ, xmms.set dst (some (mem.read128 (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat k))), mem, hexXmm, ?_⟩
                      have hmSz : (markRange16 st.src2ReadMask k).size = L.src2Count := by
                        rw [markRange16_size]; exact hsrc2ReadSz
                      generalize markRange16 st.src2ReadMask k = mMask at hmSz ⊢
                      have hinv1 : VecInvU8 L dead D σ₀ mem₀ ctx dstP srcP src2P dagStart
                          { st with
                            src2ReadMask := mMask
                            src2LoadAfterDstStore := st.src2LoadAfterDstStore || st.seenDstStore } σ xmms mem :=
                        { hinv with src2ReadSz := hmSz }
                      refine vecInv_set_xmm hinv1 dst row _ fun l => ?_
                      rw [vecByte_read128, hmemEq, UInt64.add_assoc, ← UInt64.ofNat_add, hrowEq l]
                      obtain ⟨hlt, hev⟩ := hinv.src2NodesVal (k + l.val) (by omega)
                      exact ⟨hlt, hev.symm⟩
      | vstore128 dst src =>
          simp only [symStepVecU8, bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at hsym
          obtain ⟨_, _, r, hdr, row, hget, rfl⟩ := hsym
          obtain ⟨hamb, hami, hrLt, hdisp⟩ := lookupDstRowU8_spec hdr
          obtain ⟨v, hv, hlanes⟩ := hinv.xmmsVal src row hget
          have hdstPr : evalPrefix σ ctx L.dst = some dstP := (evalPrefix_congr hinv.dstPre).trans hdstP
          have haddr : evalAmode σ ctx dst = some (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) := by
            rw [evalAmode_eq_evalPrefix, addrPrefix_eq hamb hami, hdstPr, hdisp]; rfl
          have hwriteMask : (st.dstWriteRows.set! r true).getD r false = true :=
            array_getD_set!_self st.dstWriteRows r true (by omega)
          have hwritable : ∀ b < 16, mem.writable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) = true := by
            intro b hb; rw [hinv.perms.2]; exact hdstW r hrLt hwriteMask b hb
          have hwrite128 := write128_of_writable (v := v) hwritable
          have hexXmm : Inst.execXmm σ xmms mem ctx (.vec (.vstore128 dst src)) =
              some (σ, xmms, mem.write128 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) v) := by
            simp [Inst.execXmm, VecInst.exec, haddr, hv, hwrite128]
          refine ⟨σ, xmms, mem.write128 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) v, hexXmm, ?_⟩
          refine { hinv with
            dstMemSz := by simp [hdstMemSz]
            dstWriteSz := by simp [hdstWriteSz]
            perms := ⟨(write128_perms mem _ v).1.trans hinv.perms.1, (write128_perms mem _ v).2.trans hinv.perms.2⟩
            dstMemVal := ?_
            memOutside := ?_
            memUnwritten := fun h => by cases h }
          · intro r' hr' l'
            by_cases hrr' : r' = r
            · subst hrr'
              rw [array_get_set!_self st.dstMem r' row (by omega), write128_bytes_in]
              exact hlanes l'
            · rw [array_get_set!_ne st.dstMem r r' row (by omega) (Ne.symm hrr')]
              rw [write128_bytes_other _ _ _ fun b hb =>
                rowOffsOk_disjoint hro dstP hr' hrLt hrr' l'.isLt hb]
              exact hinv.dstMemVal r' hr' l'
          · intro p hp
            rw [write128_bytes_other _ _ _ fun b hb => hp r hrLt b hb]
            exact hinv.memOutside p hp
      | vmov dst src =>
          simp only [symStepVecU8, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
          obtain ⟨row, hget, rfl⟩ := hsym
          obtain ⟨v, hv, hlanes⟩ := hinv.xmmsVal src row hget
          have hexXmm : Inst.execXmm σ xmms mem ctx (.vec (.vmov dst src)) =
              some (σ, xmms.set dst (some v), mem) := by
            simp [Inst.execXmm, VecInst.exec, hv]
          exact ⟨σ, xmms.set dst (some v), mem, hexXmm, vecInv_set_xmm hinv dst row v hlanes⟩
      | vzero dst =>
          simp only [symStepVecU8, Option.some.injEq] at hsym; subst hsym
          have hexXmm : Inst.execXmm σ xmms mem ctx (.vec (.vzero dst)) =
              some (σ, xmms.set dst (some 0), mem) := by
            simp [Inst.execXmm, VecInst.exec]
          obtain ⟨hlt, hwf1, hext1, hev⟩ := mkConst_spec hinv.dagWf 0 (layoutInitU8 L mem₀ dstP srcP src2P)
          have hinv1 := vecInv_extend_dag hinv hwf1 hext1
          refine ⟨σ, xmms.set dst (some 0), mem, hexXmm, vecInv_set_xmm hinv1 dst _ 0 fun l => ?_⟩
          rw [Row16.get_replicate, vecByte_zero]
          exact ⟨hlt, hev.symm⟩
      | vbin op dst src =>
          simp only [symStepVecU8, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
          obtain ⟨bop, hbop, a, hga, b, hgb, rfl⟩ := hsym
          obtain ⟨va, hva, hla⟩ := hinv.xmmsVal dst a hga
          obtain ⟨vb, hvb, hlb⟩ := hinv.xmmsVal src b hgb
          have hexXmm : Inst.execXmm σ xmms mem ctx (.vec (.vbin op dst src)) =
              some (σ, xmms.set dst (some (op.apply va vb)), mem) := by
            simp [Inst.execXmm, VecInst.exec, hva, hvb]
          obtain ⟨hwf1, hext1, hres⟩ := applyBinRow16_spec hinv.dagWf bop
            (fun l => (hla l).1) (fun l => (hlb l).1) (layoutInitU8 L mem₀ dstP srcP src2P)
          have hinv1 := vecInv_extend_dag hinv hwf1 hext1
          refine ⟨σ, xmms.set dst (some (op.apply va vb)), mem, hexXmm, vecInv_set_xmm hinv1 dst _ _ fun l => ?_⟩
          obtain ⟨hltl, hevl⟩ := hres l
          refine ⟨hltl, ?_⟩
          rw [vecByte_bin_apply hbop va vb l, (hla l).2, (hlb l).2, hevl]
      | vshift _ _ _ | vmovdToGpr _ _ | vmovqFromGpr _ _ | vmovqToGpr _ _ | vpmovmskb _ _ =>
          simp [symStepVecU8] at hsym
  | zero _ | move _ _ | fused _ _ _ _ _ | chain _ | vec16 _ _ _ _ | call _ _ _ | externCall _ _ _ =>
      simp [symStepVecU8] at hsym

private theorem foldlM_symStepVecU8_sound {L : LayoutU8} {dead D : List VReg} {σ₀ : Env} {mem₀ : Memory} {ctx : Word}
    {dstP srcP src2P : Word} {dagStart : LaneDagU8} {disj : Prop}
    (hok : L.ok = true) (hne : L.dstRows.isEmpty = false)
    (hsub : ∀ d ∈ dead, d ∈ D)
    (hdstP : evalPrefix σ₀ ctx L.dst = some dstP)
    (hsrcP : L.srcCount = 0 ∨ evalPrefix σ₀ ctx L.src = some srcP)
    (hsrc2P : L.src2Count = 0 ∨ evalPrefix σ₀ ctx L.src2 = some src2P)
    (hdisj : disj → DstSrcDisjointU8 L dstP srcP) :
    ∀ {xs : List (Inst VReg)} {st st' : SymVecU8} {σ : Env} {xmms : X86.Xmms} {mem : Memory},
      VecInvU8 L dead D σ₀ mem₀ ctx dstP srcP src2P dagStart st σ xmms mem →
      xs.foldlM (symStepVecU8 L dead) st = some st' →
      (∀ r < L.dstRows.size, st'.dstReadRows.getD r false = true →
        ∀ b < 16, mem₀.readable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) = true) →
      (∀ r < L.dstRows.size, st'.dstWriteRows.getD r false = true →
        ∀ b < 16, mem₀.writable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) = true) →
      (∀ k < L.srcCount, st'.srcReadMask.getD k false = true →
        mem₀.readable (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat k) = true) →
      (∀ k < L.src2Count, st'.src2ReadMask.getD k false = true →
        mem₀.readable (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat k) = true) →
      (st'.srcLoadAfterDstStore = true → disj) →
      st'.src2LoadAfterDstStore = false →
      ∃ σ' xmms' mem', execInstSeqXmm σ xmms mem ctx xs = some (σ', xmms', mem') ∧
        VecInvU8 L dead D σ₀ mem₀ ctx dstP srcP src2P dagStart st' σ' xmms' mem'
  | [], _, _, σ, xmms, mem, hinv, hsym, _, _, _, _, _, _ => by
      simp only [List.foldlM_nil, pure, Option.some.injEq] at hsym; subst hsym
      exact ⟨σ, xmms, mem, rfl, hinv⟩
  | i :: rest, st, st', σ, xmms, mem, hinv, hsym, hdR, hdW, hsR, hs2R, hsg, hs2 => by
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hsym
      obtain ⟨st1, h1, h2⟩ := hsym
      obtain ⟨mdR, mdW, msR, ms2R, msrc, msrc2⟩ := foldlM_symStepVecU8_mono h2
      have hs2_1 : st1.src2LoadAfterDstStore = false := by
        cases h : st1.src2LoadAfterDstStore with
        | false => rfl
        | true => rw [msrc2 h] at hs2; cases hs2
      obtain ⟨σ1, xmms1, mem1, hx1, hinv1⟩ := symStepVecU8_sound hok hne hsub hdstP hsrcP hsrc2P hdisj hinv h1
        (fun r hr h => hdR r hr (mdR r h))
        (fun r hr h => hdW r hr (mdW r h))
        (fun k hk h => hsR k hk (msR k h))
        (fun k hk h => hs2R k hk (ms2R k h))
        (fun h => hsg (msrc h)) hs2_1
      obtain ⟨σ2, xmms2, mem2, hx2, hinv2⟩ := foldlM_symStepVecU8_sound hok hne hsub hdstP hsrcP hsrc2P hdisj
        hinv1 h2 hdR hdW hsR hs2R hsg hs2
      exact ⟨σ2, xmms2, mem2, by simp [execInstSeqXmm, hx1, hx2], hinv2⟩

private theorem memory_eq_of_u8_rows {m1 m2 : Memory} {rowOffs : Array Int32} {dstP : Word}
    (hr : m1.readable = m2.readable) (hw : m1.writable = m2.writable)
    (hout : ∀ p,
      (∀ r < rowOffs.size, ∀ b < 16, p ≠ dstP + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat b) →
      m1.bytes p = m2.bytes p)
    (hrows : ∀ r < rowOffs.size, ∀ l : Fin 16,
      m1.bytes (dstP + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat l.val) =
      m2.bytes (dstP + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat l.val)) :
    m1 = m2 := by
  cases m1; cases m2; simp only at hr hw; subst hr hw; congr 1; funext p
  by_cases hin : ∃ r < rowOffs.size, ∃ b < 16, p = dstP + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat b
  · obtain ⟨r, hr', b, hb, rfl⟩ := hin
    exact hrows r hr' ⟨b, hb⟩
  · exact hout p fun r hr' b hb heq => hin ⟨r, hr', b, hb, heq⟩

/-- **Main 16-lane `u8` memory-SLP translation-validation soundness theorem**:
If `validateU8Slice L slice vec dead = some needsGuard` and `slice` succeeds
on `(ρ₀, mem₀, ctx)` producing `(ρ', mem')`, then:
1. `L.dst` (and `L.src` when `L.srcCount ≠ 0`, `L.src2` when `L.src2Count ≠ 0`) evaluate cleanly
   in `ρ₀` and `σ₀` to the same base addresses `dstP`, `srcP`, `src2P`.
2. Whenever `needsGuard = false` OR `DstSrcDisjointU8 L dstP srcP`, executing `vec`
   via `execInstSeqXmm` on `(σ₀, xmms₀, mem₀, ctx)` succeeds with exact memory `mem'`,
   `xmms'.size = 16`, and `EnvEq D ρ' σ'`. -/
theorem validateU8Slice_sound {L : LayoutU8} {slice vec : List (Inst VReg)}
    {dead D : List VReg} {needsGuard : Bool}
    (hval : validateU8Slice L slice vec dead = some needsGuard)
    (hsub : ∀ d ∈ dead, d ∈ D)
    (hdstAv : ∀ r ∈ L.dst.uses, r ∉ D)
    (hsrcAv : L.srcCount ≠ 0 → ∀ r ∈ L.src.uses, r ∉ D)
    (hsrc2Av : L.src2Count ≠ 0 → ∀ r ∈ L.src2.uses, r ∉ D)
    {ρ₀ σ₀ ρ' : Env} {mem₀ mem' : Memory} {ctx : Word} {xmms₀ : X86.Xmms}
    (hxmSz : xmms₀.size = 16)
    (heq : EnvEq D ρ₀ σ₀)
    (hex : execSeq ρ₀ mem₀ ctx slice = some (ρ', mem')) :
    ∃ dstP srcP src2P,
      evalPrefix ρ₀ ctx L.dst = some dstP ∧ evalPrefix σ₀ ctx L.dst = some dstP ∧
      (L.srcCount ≠ 0 → evalPrefix ρ₀ ctx L.src = some srcP ∧ evalPrefix σ₀ ctx L.src = some srcP) ∧
      (L.src2Count ≠ 0 → evalPrefix ρ₀ ctx L.src2 = some src2P ∧ evalPrefix σ₀ ctx L.src2 = some src2P) ∧
      ((needsGuard = false ∨ DstSrcDisjointU8 L dstP srcP) →
        ∃ σ' xmms', execInstSeqXmm σ₀ xmms₀ mem₀ ctx vec = some (σ', xmms', mem') ∧
          xmms'.size = 16 ∧ EnvEq D ρ' σ') := by
  unfold validateU8Slice at hval
  simp only [bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at hval
  obtain ⟨_, hok, _, hneDst, _, hdstS, _, hsrcS, _, hsrc2S, _, hdIn, _, _, _, _,
          sc, hsc, vc, hvc, _, hdstU, _, hsrcU, _, hsrc2U, _, hsrc2Ord,
          _, hdstOk, _, hsrcOk, _, hsrc2Ok, rfl⟩ := hval
  have hok' : L.ok = true := by cases h : L.ok <;> simp [h] at hok ⊢
  have hne' : L.dstRows.isEmpty = false := by cases h : L.dstRows.isEmpty <;> simp [h] at hneDst ⊢
  have hdstSafe : ∀ i ∈ slice, ∀ r ∈ L.dst.uses, r ∉ i.defs := by
    have h1 : L.dst.safe slice dead = true := by cases h : L.dst.safe slice dead <;> simp [h] at hdstS ⊢
    simp only [AddrPrefix.safe, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
    intro i hi r hr hmem
    have h2 := (h1 r hr).2 i hi; rw [List.contains_iff_mem.2 hmem] at h2; cases h2
  have hsrcSafe : L.srcCount = 0 ∨ ∀ i ∈ slice, ∀ r ∈ L.src.uses, r ∉ i.defs := by
    by_cases h0 : L.srcCount = 0
    · exact .inl h0
    · right
      have h1 : (L.srcCount == 0 || L.src.safe slice dead) = true := by
        cases h : (L.srcCount == 0 || L.src.safe slice dead) <;> simp [h] at hsrcS ⊢
      simp only [Bool.or_eq_true, beq_iff_eq, h0, false_or, AddrPrefix.safe, List.all_eq_true,
        Bool.and_eq_true, Bool.not_eq_true'] at h1
      intro i hi r hr hmem
      have h2 := (h1 r hr).2 i hi; rw [List.contains_iff_mem.2 hmem] at h2; cases h2
  have hsrc2Safe : L.src2Count = 0 ∨ ∀ i ∈ slice, ∀ r ∈ L.src2.uses, r ∉ i.defs := by
    by_cases h0 : L.src2Count = 0
    · exact .inl h0
    · right
      have h1 : (L.src2Count == 0 || L.src2.safe slice dead) = true := by
        cases h : (L.src2Count == 0 || L.src2.safe slice dead) <;> simp [h] at hsrc2S ⊢
      simp only [Bool.or_eq_true, beq_iff_eq, h0, false_or, AddrPrefix.safe, List.all_eq_true,
        Bool.and_eq_true, Bool.not_eq_true'] at h1
      intro i hi r hr hmem
      have h2 := (h1 r hr).2 i hi; rw [List.contains_iff_mem.2 hmem] at h2; cases h2
  have hdIn' : ∀ i ∈ slice, ∀ d ∈ i.defs, d ∈ dead := by
    have h1 : defsInDead slice dead = true := by cases h : defsInDead slice dead <;> simp [h] at hdIn ⊢
    simp only [defsInDead, List.all_eq_true] at h1
    intro i hi d hd; exact List.contains_iff_mem.1 ((h1 i hi) d hd)
  obtain ⟨hPrefDst, hPrefSrc, hPrefSrc2⟩ := prefixes_defined_of_scalar_u8 (.inr hdstSafe) hsrcSafe hsrc2Safe hsc hex
  have hdstEx : ∃ dstP, evalPrefix ρ₀ ctx L.dst = some dstP := by
    apply hPrefDst
    have h1 : ((List.range L.dstRows.size).any fun r =>
        (sc.dstReadMask.getD r (Row16.replicate false)).anyBool ||
        (sc.dstWriteMask.getD r (Row16.replicate false)).anyBool) = true := by
      split at hdstU
      · assumption
      · cases hdstU
    simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true] at h1
    exact h1
  obtain ⟨dstP, hdstP0⟩ := hdstEx
  have hdstPσ : evalPrefix σ₀ ctx L.dst = some dstP :=
    (evalPrefix_congr fun r hr => (heq r (hdstAv r hr)).symm).trans hdstP0
  have hsrcEx : L.srcCount = 0 ∨ ∃ srcP, evalPrefix ρ₀ ctx L.src = some srcP := by
    by_cases h0 : L.srcCount = 0
    · exact .inl h0
    · right; apply hPrefSrc
      have h1 : (L.srcCount == 0 || (List.range L.srcCount).any fun k => sc.srcReadMask.getD k false) = true := by
        split at hsrcU
        · assumption
        · cases hsrcU
      simp only [Bool.or_eq_true, beq_iff_eq, h0, false_or, List.any_eq_true, List.mem_range] at h1
      exact h1
  have hsrc2Ex : L.src2Count = 0 ∨ ∃ src2P, evalPrefix ρ₀ ctx L.src2 = some src2P := by
    by_cases h0 : L.src2Count = 0
    · exact .inl h0
    · right; apply hPrefSrc2
      have h1 : (L.src2Count == 0 || (List.range L.src2Count).any fun k => sc.src2ReadMask.getD k false) = true := by
        split at hsrc2U
        · assumption
        · cases hsrc2U
      simp only [Bool.or_eq_true, beq_iff_eq, h0, false_or, List.any_eq_true, List.mem_range] at h1
      exact h1
  let srcP : Word := match evalPrefix ρ₀ ctx L.src with | some p => p | none => 0
  let src2P : Word := match evalPrefix ρ₀ ctx L.src2 with | some p => p | none => 0
  have hsrcP0 : L.srcCount = 0 ∨ evalPrefix ρ₀ ctx L.src = some srcP := by
    rcases hsrcEx with h0 | ⟨p, hp⟩
    · exact .inl h0
    · right; simp [srcP, hp]
  have hsrc2P0 : L.src2Count = 0 ∨ evalPrefix ρ₀ ctx L.src2 = some src2P := by
    rcases hsrc2Ex with h0 | ⟨p, hp⟩
    · exact .inl h0
    · right; simp [src2P, hp]
  have hsrcPσ : L.srcCount = 0 ∨ evalPrefix σ₀ ctx L.src = some srcP := by
    by_cases h0 : L.srcCount = 0
    · exact .inl h0
    · right; exact (evalPrefix_congr fun r hr => (heq r (hsrcAv h0 r hr)).symm).trans (hsrcP0.resolve_left h0)
  have hsrc2Pσ : L.src2Count = 0 ∨ evalPrefix σ₀ ctx L.src2 = some src2P := by
    by_cases h0 : L.src2Count = 0
    · exact .inl h0
    · right; exact (evalPrefix_congr fun r hr => (heq r (hsrc2Av h0 r hr)).symm).trans (hsrc2P0.resolve_left h0)
  refine ⟨dstP, srcP, src2P, hdstP0, hdstPσ,
    fun hnz => ⟨hsrcP0.resolve_left hnz, hsrcPσ.resolve_left hnz⟩,
    fun hnz => ⟨hsrc2P0.resolve_left hnz, hsrc2Pσ.resolve_left hnz⟩, ?_⟩
  intro hguardOrDisj
  have hscSrc2False : sc.src2ReadAfterDstWrite = false := by
    by_cases h0 : L.src2Count = 0
    · -- If src2Count = 0, lookupSrc2Byte always returns none, so src2ReadAfterDstWrite stays false!
      have hstay : ∀ (xs : List (Inst VReg)) (st st' : SymScalarU8),
          st.src2ReadAfterDstWrite = false → xs.foldlM (symStepScalarU8 L) st = some st' →
          st'.src2ReadAfterDstWrite = false := by
        intro xs; induction xs with
        | nil => intro st st' hf hs; simp only [List.foldlM_nil, pure, Option.some.injEq] at hs; subst hs; exact hf
        | cons i rest ih =>
            intro st st' hf hs
            simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hs
            obtain ⟨st1, h1, h2⟩ := hs
            apply ih st1 st' _ h2
            cases i with
            | zero _ => simp only [symStepScalarU8, Option.some.injEq] at h1; subst h1; exact hf
            | move _ _ =>
                simp only [symStepScalarU8, bind, Option.bind_eq_some_iff, Option.some.injEq] at h1
                obtain ⟨_, _, rfl⟩ := h1; exact hf
            | op o defs args =>
                cases defs with
                | nil =>
                    cases args with
                    | cons a1 rest1 =>
                        cases a1 with
                        | m am =>
                            cases rest1 with
                            | cons a2 rest2 =>
                                cases rest2 with
                                | nil =>
                                    cases a2 with
                                    | r _ =>
                                        simp only [symStepScalarU8] at h1
                                        split at h1
                                        · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h1
                                          obtain ⟨_, _, _, _, rfl⟩ := h1; exact hf
                                        · cases h1
                                    | i _ =>
                                        simp only [symStepScalarU8] at h1
                                        split at h1
                                        · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h1
                                          obtain ⟨_, _, rfl⟩ := h1; exact hf
                                        · cases h1
                                    | m _ => simp [symStepScalarU8] at h1
                                | cons _ _ => simp [symStepScalarU8] at h1
                            | nil => simp [symStepScalarU8] at h1
                        | _ => simp [symStepScalarU8] at h1
                    | nil => simp [symStepScalarU8] at h1
                | cons dst drest =>
                    cases drest with
                    | cons _ _ => simp [symStepScalarU8] at h1
                    | nil =>
                        cases args with
                        | nil => simp [symStepScalarU8] at h1
                        | cons a1 rest1 =>
                            cases rest1 with
                            | nil =>
                                cases a1 with
                                | r _ =>
                                    simp only [symStepScalarU8] at h1
                                    split at h1
                                    · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h1
                                      obtain ⟨_, _, rfl⟩ := h1; exact hf
                                    · split at h1
                                      · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h1
                                        obtain ⟨_, _, rfl⟩ := h1; exact hf
                                      · cases h1
                                | i _ =>
                                    simp only [symStepScalarU8] at h1
                                    split at h1
                                    · injection h1 with h1; subst h1; exact hf
                                    · cases h1
                                | m am =>
                                    simp only [symStepScalarU8] at h1
                                    split at h1
                                    · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h1
                                      obtain ⟨⟨_, st1'⟩, hrm, rfl⟩ := h1
                                      unfold symReadMem8 at hrm
                                      cases hdl : L.lookupDstLane am with
                                      | some _ =>
                                          simp only [hdl, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
                                          obtain ⟨_, _, _, rfl⟩ := hrm; exact hf
                                      | none =>
                                          simp only [hdl] at hrm
                                          cases hsl : L.lookupSrcByte am with
                                          | some _ =>
                                              simp only [hsl, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
                                              obtain ⟨_, _, _, rfl⟩ := hrm; exact hf
                                          | none =>
                                              simp only [hsl] at hrm
                                              have hs2none : L.lookupSrc2Byte am = none := by simp [LayoutU8.lookupSrc2Byte, h0]
                                              simp [hs2none] at hrm
                                    · cases h1
                            | cons a2 rest2 =>
                                cases rest2 with
                                | cons _ _ => simp [symStepScalarU8] at h1
                                | nil =>
                                    cases a1 with
                                    | r _ =>
                                        cases a2 with
                                        | r _ =>
                                            simp only [symStepScalarU8] at h1
                                            split at h1
                                            · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h1
                                              obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; exact hf
                                            · cases h1
                                        | i _ =>
                                            simp only [symStepScalarU8] at h1
                                            split at h1
                                            · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h1
                                              obtain ⟨_, _, _, _, rfl⟩ := h1; exact hf
                                            · cases h1
                                        | m _ => simp [symStepScalarU8] at h1
                                    | _ => simp [symStepScalarU8] at h1
            | fused _ pargs _ defs cargs =>
                cases pargs with
                | cons a1 rest1 =>
                    cases a1 with
                    | r _ =>
                        cases rest1 with
                        | cons a2 rest2 =>
                            cases a2 with
                            | r _ =>
                                cases rest2 with
                                | nil =>
                                    cases defs with
                                    | cons _ drest =>
                                        cases drest with
                                        | nil =>
                                            cases cargs with
                                            | nil =>
                                                simp only [symStepScalarU8] at h1
                                                split at h1
                                                · simp only [bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at h1
                                                  obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; exact hf
                                                · cases h1
                                            | cons _ _ => simp [symStepScalarU8] at h1
                                        | cons _ _ => simp [symStepScalarU8] at h1
                                    | nil => simp [symStepScalarU8] at h1
                                | cons _ _ => simp [symStepScalarU8] at h1
                            | _ => simp [symStepScalarU8] at h1
                        | nil => simp [symStepScalarU8] at h1
                    | _ => simp [symStepScalarU8] at h1
                | nil => simp [symStepScalarU8] at h1
            | chain _ | vec16 _ _ _ _ | vec _ | call _ _ _ | externCall _ _ _ => simp [symStepScalarU8] at h1
      exact hstay slice _ sc rfl hsc
    · have h1 : (L.src2Count == 0 || (!sc.src2ReadAfterDstWrite && !vc.src2LoadAfterDstStore)) = true := by
        split at hsrc2Ord
        · assumption
        · cases hsrc2Ord
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, h0, false_or] at h1
      exact h1.1
  have hvcSrc2False : vc.src2LoadAfterDstStore = false := by
    by_cases h0 : L.src2Count = 0
    · have hstay : ∀ (xs : List (Inst VReg)) (st st' : SymVecU8),
          st.src2LoadAfterDstStore = false → xs.foldlM (symStepVecU8 L dead) st = some st' →
          st'.src2LoadAfterDstStore = false := by
        intro xs; induction xs with
        | nil => intro st st' hf hs; simp only [List.foldlM_nil, pure, Option.some.injEq] at hs; subst hs; exact hf
        | cons i rest ih =>
            intro st st' hf hs
            simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hs
            obtain ⟨st1, h1, h2⟩ := hs
            apply ih st1 st' _ h2
            cases i with
            | op _ defs args =>
                cases defs with
                | cons _ drest =>
                    cases drest with
                    | nil =>
                        cases args with
                        | cons a1 arest =>
                            cases a1 with
                            | i _ =>
                                cases arest with
                                | nil =>
                                    simp only [symStepVecU8, bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at h1
                                    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h1; exact hf
                                | cons _ _ => simp [symStepVecU8] at h1
                            | _ => simp [symStepVecU8] at h1
                        | nil => simp [symStepVecU8] at h1
                    | cons _ _ => simp [symStepVecU8] at h1
                | nil => simp [symStepVecU8] at h1
            | vec vi =>
                cases vi with
                | vmovdFromGpr _ _ =>
                    simp only [symStepVecU8, bind, Option.bind_eq_some_iff, Option.some.injEq] at h1
                    obtain ⟨_, _, rfl⟩ := h1; exact hf
                | vpshufd _ _ _ =>
                    simp only [symStepVecU8, bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at h1
                    obtain ⟨_, _, _, _, rfl⟩ := h1; exact hf
                | vload128 _ src =>
                    simp only [symStepVecU8] at h1
                    cases hdr : L.lookupDstRow src with
                    | some _ =>
                        simp only [hdr, bind, Option.bind_eq_some_iff, Option.some.injEq] at h1
                        obtain ⟨_, _, rfl⟩ := h1; exact hf
                    | none =>
                        simp only [hdr] at h1
                        cases hsr : L.lookupSrcRow src with
                        | some _ =>
                            simp only [hsr, bind, Option.bind_eq_some_iff, Option.some.injEq] at h1
                            obtain ⟨_, _, rfl⟩ := h1; exact hf
                        | none =>
                            simp only [hsr] at h1
                            have hs2none : L.lookupSrc2Row src = none := by simp [LayoutU8.lookupSrc2Row, LayoutU8.lookupSrc2Byte, h0]
                            simp [hs2none] at h1
                | vstore128 _ _ =>
                    simp only [symStepVecU8, bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at h1
                    obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; exact hf
                | vmov _ _ =>
                    simp only [symStepVecU8, bind, Option.bind_eq_some_iff, Option.some.injEq] at h1
                    obtain ⟨_, _, rfl⟩ := h1; exact hf
                | vzero _ => simp only [symStepVecU8, Option.some.injEq] at h1; subst h1; exact hf
                | vbin _ _ _ =>
                    simp only [symStepVecU8, bind, Option.bind_eq_some_iff, Option.some.injEq] at h1
                    obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; exact hf
                | vshift _ _ _ | vmovdToGpr _ _ | vmovqFromGpr _ _ | vmovqToGpr _ _ | vpmovmskb _ _ =>
                    simp [symStepVecU8] at h1
            | zero _ | move _ _ | fused _ _ _ _ _ | chain _ | vec16 _ _ _ _ | call _ _ _ | externCall _ _ _ =>
                simp [symStepVecU8] at h1
      exact hstay vec _ vc rfl hvc
    · have h1 : (L.src2Count == 0 || (!sc.src2ReadAfterDstWrite && !vc.src2LoadAfterDstStore)) = true := by
        split at hsrc2Ord
        · assumption
        · cases hsrc2Ord
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, h0, false_or] at h1
      exact h1.2
  have hscDisj : sc.srcReadAfterDstWrite = true → DstSrcDisjointU8 L dstP srcP := by
    intro ha
    rcases hguardOrDisj with hng | hd
    · by_cases h0 : L.srcCount = 0
      · intro r _ b _ k hk; omega
      · simp [h0, ha] at hng
    · exact hd
  have hvcDisj : vc.srcLoadAfterDstStore = true → DstSrcDisjointU8 L dstP srcP := by
    intro ha
    rcases hguardOrDisj with hng | hd
    · by_cases h0 : L.srcCount = 0
      · intro r _ b _ k hk; omega
      · simp [h0, ha] at hng
    · exact hd
  have hscInv := symExecScalarU8_sound (disj := DstSrcDisjointU8 L dstP srcP)
    hok' (.inr hdstP0) hsrcP0 hsrc2P0 id hdIn' (.inr hdstSafe) hsrcSafe hsrc2Safe hsc hex hscDisj hscSrc2False
  have hdstOk' : ∀ r < L.dstRows.size,
      (!vc.dstReadRows.getD r false || (sc.dstReadMask.getD r (Row16.replicate false)).allBool) = true ∧
      (!vc.dstWriteRows.getD r false || (sc.dstWriteMask.getD r (Row16.replicate false)).allBool) = true ∧
      (match sc.dstMem[r]?, vc.dstMem[r]? with | some sr, some vr => sr == vr | _, _ => false) = true := by
    have h1 : ((List.range L.dstRows.size).all fun r =>
        (!vc.dstReadRows.getD r false || (sc.dstReadMask.getD r (Row16.replicate false)).allBool) &&
        (!vc.dstWriteRows.getD r false || (sc.dstWriteMask.getD r (Row16.replicate false)).allBool) &&
        match sc.dstMem[r]?, vc.dstMem[r]? with | some sr, some vr => sr == vr | _, _ => false) = true := by
      split at hdstOk
      · assumption
      · cases hdstOk
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at h1
    intro r hr; obtain ⟨⟨a, b⟩, c⟩ := h1 r hr; exact ⟨a, b, c⟩
  have hsrcOk' : ∀ k < L.srcCount, (!vc.srcReadMask.getD k false) = true ∨ sc.srcReadMask.getD k false = true := by
    have h1 : ((List.range L.srcCount).all fun k => !vc.srcReadMask.getD k false || sc.srcReadMask.getD k false) = true := by
      split at hsrcOk
      · assumption
      · cases hsrcOk
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true] at h1
    exact h1
  have hsrc2Ok' : ∀ k < L.src2Count, (!vc.src2ReadMask.getD k false) = true ∨ sc.src2ReadMask.getD k false = true := by
    have h1 : ((List.range L.src2Count).all fun k => !vc.src2ReadMask.getD k false || sc.src2ReadMask.getD k false) = true := by
      split at hsrc2Ok
      · assumption
      · cases hsrc2Ok
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true] at h1
    exact h1
  obtain ⟨hwf0, hdstSz0, hsrcSz0, hsrc2Sz0, hdstEv0, hsrcEv0, hsrc2Ev0⟩ :=
    initDagU8_spec L.dstRows.size L.srcCount L.src2Count (layoutInitU8 L mem₀ dstP srcP src2P)
  have hvcInit : VecInvU8 L dead D σ₀ mem₀ ctx dstP srcP src2P sc.dag
      { dag := sc.dag
        xmms := Array.replicate 16 none
        splatGprs := []
        dstMem := (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.1
        srcNodes := (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.2.1
        src2Nodes := (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.2.2
        dstReadRows := Array.replicate L.dstRows.size false
        dstWriteRows := Array.replicate L.dstRows.size false
        srcReadMask := Array.replicate L.srcCount false
        src2ReadMask := Array.replicate L.src2Count false
        seenDstStore := false, srcLoadAfterDstStore := false, src2LoadAfterDstStore := false }
      σ₀ xmms₀ mem₀ :=
    { dagWf := hscInv.dagWf
      dagExt := DagExtU8.refl sc.dag
      xmmsSize := hxmSz
      symXmmsSize := by simp
      dstMemSz := hdstSz0
      srcNodesSz := hsrcSz0
      src2NodesSz := hsrc2Sz0
      dstReadSz := by simp
      dstWriteSz := by simp
      srcReadSz := by simp
      src2ReadSz := by simp
      envEq := EnvEq.refl D σ₀
      dstPre := fun _ _ => rfl
      srcPre := .inr fun _ _ => rfl
      src2Pre := .inr fun _ _ => rfl
      splatGprsVal := fun _ _ hf => by simp at hf
      perms := ⟨rfl, rfl⟩
      srcNodesVal := fun k hk => by
        obtain ⟨hlt, hev⟩ := hsrcEv0 k hk
        have hget : (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.2.1[k]'(by omega) =
            (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.2.1[k]! := (getElem!_pos _ k (by omega)).symm
        rw [hget]
        refine ⟨Nat.lt_of_lt_of_le hlt hscInv.dagExt.le,
                (evalDagU8_ext hwf0 hscInv.dagWf hscInv.dagExt _ _ hlt).trans (hev.trans ?_)⟩
        simp only [layoutInitU8, show ¬ L.dstRows.size + k < L.dstRows.size by omega,
          show L.dstRows.size + k < L.dstRows.size + L.srcCount by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      src2NodesVal := fun k hk => by
        obtain ⟨hlt, hev⟩ := hsrc2Ev0 k hk
        have hget : (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.2.2[k]'(by omega) =
            (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.2.2[k]! := (getElem!_pos _ k (by omega)).symm
        rw [hget]
        refine ⟨Nat.lt_of_lt_of_le hlt hscInv.dagExt.le,
                (evalDagU8_ext hwf0 hscInv.dagWf hscInv.dagExt _ _ hlt).trans (hev.trans ?_)⟩
        simp only [layoutInitU8,
          show ¬ L.dstRows.size + L.srcCount + k < L.dstRows.size by omega,
          show ¬ L.dstRows.size + L.srcCount + k < L.dstRows.size + L.srcCount by omega, ↓reduceIte,
          show L.dstRows.size + L.srcCount + k - L.dstRows.size - L.srcCount = k by omega]
      xmmsVal := fun x _ hg => by
        unfold symXmm16Get at hg
        have hidx : X86.xmmIndex x < (Array.replicate 16 (none : Option (Row16 Nat))).size := by
          simp; exact X86.xmmIndex_lt x
        rw [Array.getElem?_eq_getElem hidx, Array.getElem_replicate] at hg
        cases hg
      dstMemVal := fun r hr l => by
        obtain ⟨hlt, hev⟩ := hdstEv0 r hr l
        have hget : (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.1[r]'(by omega) =
            (initDagU8 L.dstRows.size L.srcCount L.src2Count).2.1[r]! := (getElem!_pos _ r (by omega)).symm
        rw [hget]
        refine ⟨Nat.lt_of_lt_of_le hlt hscInv.dagExt.le, ?_⟩
        rw [evalDagU8_ext hwf0 hscInv.dagWf hscInv.dagExt _ _ hlt, hev]
        simp [layoutInitU8, hr]
      memOutside := fun _ _ => rfl
      memUnwritten := fun _ => rfl }
  have hdstReadPerm : ∀ r < L.dstRows.size, vc.dstReadRows.getD r false = true →
      ∀ b < 16, mem₀.readable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) = true := by
    intro r hr hvr b hb
    have h1 := (hdstOk' r hr).1
    rw [hvr] at h1
    simp only [Bool.not_true, Bool.false_or] at h1
    have hall := (Row16.allBool_iff _).1 h1 ⟨b, hb⟩
    have hszR := hscInv.dstReadSz
    simp only [Array.getD, show r < sc.dstReadMask.size by omega, ↓reduceDIte] at hall
    exact hscInv.dstReadPerm r hr ⟨b, hb⟩ hall
  have hdstWritePerm : ∀ r < L.dstRows.size, vc.dstWriteRows.getD r false = true →
      ∀ b < 16, mem₀.writable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) = true := by
    intro r hr hvw b hb
    have h1 := (hdstOk' r hr).2.1
    rw [hvw] at h1
    simp only [Bool.not_true, Bool.false_or] at h1
    have hall := (Row16.allBool_iff _).1 h1 ⟨b, hb⟩
    have hszW := hscInv.dstWriteSz
    simp only [Array.getD, show r < sc.dstWriteMask.size by omega, ↓reduceDIte] at hall
    exact hscInv.dstWritePerm r hr ⟨b, hb⟩ hall
  have hsrcReadPerm : ∀ k < L.srcCount, vc.srcReadMask.getD k false = true →
      mem₀.readable (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat k) = true := by
    intro k hk hvk
    have h1 := hsrcOk' k hk
    rw [hvk] at h1
    have hscK : sc.srcReadMask.getD k false = true := h1.resolve_left (by decide)
    have hszS := hscInv.srcReadSz
    simp only [Array.getD, show k < sc.srcReadMask.size by omega, ↓reduceDIte] at hscK
    exact hscInv.srcReadPerm k hk hscK
  have hsrc2ReadPerm : ∀ k < L.src2Count, vc.src2ReadMask.getD k false = true →
      mem₀.readable (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat k) = true := by
    intro k hk hvk
    have h1 := hsrc2Ok' k hk
    rw [hvk] at h1
    have hscK : sc.src2ReadMask.getD k false = true := h1.resolve_left (by decide)
    have hszS := hscInv.src2ReadSz
    simp only [Array.getD, show k < sc.src2ReadMask.size by omega, ↓reduceDIte] at hscK
    exact hscInv.src2ReadPerm k hk hscK
  obtain ⟨σ', xmms', memV, hexVec, hvcInv⟩ :=
    foldlM_symStepVecU8_sound (disj := DstSrcDisjointU8 L dstP srcP)
      hok' hne' hsub hdstPσ hsrcPσ hsrc2Pσ id hvcInit hvc
      hdstReadPerm hdstWritePerm hsrcReadPerm hsrc2ReadPerm hvcDisj hvcSrc2False
  have hmemEq : memV = mem' := by
    apply memory_eq_of_u8_rows
    · exact hvcInv.perms.1.trans hscInv.perms.1.symm
    · exact hvcInv.perms.2.trans hscInv.perms.2.symm
    · intro p hp
      exact (hvcInv.memOutside p hp).trans (hscInv.memOutside p hp).symm
    · intro r hr l
      have hmOk := (hdstOk' r hr).2.2
      have hscSz := hscInv.dstMemSz
      have hvcSz := hvcInv.dstMemSz
      simp only [Array.getElem?_eq_getElem (by omega : r < sc.dstMem.size),
        Array.getElem?_eq_getElem (by omega : r < vc.dstMem.size)] at hmOk
      have hlaneEq := (Row16.beq_iff _ _).1 hmOk l
      obtain ⟨hltS, hevS⟩ := hscInv.dstMemVal r hr l
      obtain ⟨_, hevV⟩ := hvcInv.dstMemVal r hr l
      rw [hevV, hevS, ← hlaneEq]
      exact evalDagU8_ext hscInv.dagWf hvcInv.dagWf hvcInv.dagExt _ _ hltS
  subst hmemEq
  have hEnvFinal : EnvEq D ρ' σ' := by
    intro r hr
    have hnotDead : r ∉ dead := fun hm => hr (hsub r hm)
    rw [hscInv.envDead r hnotDead, heq r hr, hvcInv.envEq r hr]
  exact ⟨σ', xmms', hexVec, hvcInv.xmmsSize, hEnvFinal⟩

/-- **Soundness of certified 16-byte horizontal equality (`bytesEq16`)**:
If `validateEq16Slice L slice vec dead = true` and `slice` succeeds on `(ρ₀, mem₀, ctx)`
producing `(ρ', mem')`, then `mem' = mem₀` and executing the 5-instruction SSE2 sequence
`vec` via `execInstSeqXmm` on `(σ₀, xmms₀, mem₀, ctx)` succeeds with exact memory `mem₀`,
`xmms'.size = 16`, and `EnvEq D ρ' σ'`. -/
theorem validateEq16Slice_sound {L : LayoutU8} {slice vec : List (Inst VReg)}
    {dead D : List VReg}
    (hval : validateEq16Slice L slice vec dead = true)
    (hsub : ∀ d ∈ dead, d ∈ D)
    (hsrcAv : ∀ r ∈ L.src.uses, r ∉ D)
    (hsrc2Av : ∀ r ∈ L.src2.uses, r ∉ D)
    {ρ₀ σ₀ ρ' : Env} {mem₀ mem' : Memory} {ctx : Word} {xmms₀ : X86.Xmms}
    (hxmSz : xmms₀.size = 16)
    (heq : EnvEq D ρ₀ σ₀)
    (hex : execSeq ρ₀ mem₀ ctx slice = some (ρ', mem')) :
    ∃ σ' xmms', execInstSeqXmm σ₀ xmms₀ mem₀ ctx vec = some (σ', xmms', mem') ∧
      xmms'.size = 16 ∧ EnvEq D ρ' σ' := by
  unfold validateEq16Slice at hval
  by_cases hcond1 : (!L.ok || !L.dstRows.isEmpty) = true
  · simp [hcond1] at hval
  simp only [hcond1, Bool.false_eq_true, ↓reduceIte] at hval
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hcond1
  obtain ⟨hok, hem⟩ := hcond1
  obtain ⟨hsrc16, hsrc216, _, _⟩ := LayoutU8.ok_eq16_props hok hem
  by_cases hcond2 : (!L.src.safe slice dead || !L.src2.safe slice dead) = true
  · simp [hcond2] at hval
  simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hval
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hcond2
  obtain ⟨hsrcSafeAll, hsrc2SafeAll⟩ := hcond2
  cases hrev : slice.reverse with
  | nil => simp [hrev] at hval
  | cons lastInst revBody =>
      simp only [hrev] at hval
      cases hmz : matchZeroTest? lastInst with
      | none => simp [hmz] at hval
      | some mz =>
          rcases mz with ⟨acc, res, cond, needsU8⟩
          simp only [hmz] at hval
          let body := revBody.reverse
          have hsliceEq : slice = body ++ [lastInst] := by
            have := congrArg List.reverse hrev
            simpa [body] using this
          by_cases hcond3 : (!defsInDead revBody.reverse dead || dead.contains res) = true
          · simp only [hcond3, ↓reduceIte] at hval; cases hval
          simp only [hcond3, Bool.false_eq_true, ↓reduceIte] at hval
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hcond3
          obtain ⟨hbodyDead, _⟩ := hcond3
          cases hsc : symExecScalarU8 L revBody.reverse with
          | none => simp only [hsc] at hval; cases hval
          | some sc =>
              simp only [hsc] at hval
              by_cases hseen : sc.seenDstWrite = true
              · simp only [hseen, ↓reduceIte] at hval; cases hval
              simp only [hseen, Bool.false_eq_true, ↓reduceIte] at hval
              have hseenF : sc.seenDstWrite = false := Bool.eq_false_iff.2 hseen
              by_cases hsrcAll : (!((List.range 16).all fun k => sc.srcReadMask.getD k false)) = true
              · simp only [hsrcAll, ↓reduceIte] at hval; cases hval
              simp only [hsrcAll, Bool.false_eq_true, ↓reduceIte] at hval
              have hsrcAll' : ∀ k < 16, sc.srcReadMask.getD k false = true := by
                have h1 : ((List.range 16).all fun k => sc.srcReadMask.getD k false) = true := by
                  cases h : ((List.range 16).all fun k => sc.srcReadMask.getD k false)
                  · rw [h] at hsrcAll; exact absurd rfl hsrcAll
                  · rfl
                exact fun k hk => List.all_eq_true.1 h1 k (List.mem_range.2 hk)
              by_cases hsrc2All : (!((List.range 16).all fun k => sc.src2ReadMask.getD k false)) = true
              · simp only [hsrc2All, ↓reduceIte] at hval; cases hval
              simp only [hsrc2All, Bool.false_eq_true, ↓reduceIte] at hval
              have hsrc2All' : ∀ k < 16, sc.src2ReadMask.getD k false = true := by
                have h1 : ((List.range 16).all fun k => sc.src2ReadMask.getD k false) = true := by
                  cases h : ((List.range 16).all fun k => sc.src2ReadMask.getD k false)
                  · rw [h] at hsrc2All; exact absurd rfl hsrc2All
                  · rfl
                exact fun k hk => List.all_eq_true.1 h1 k (List.mem_range.2 hk)
              cases hacc : sc.regs.get? acc with
              | none => simp only [hacc] at hval; cases hval
              | some accPair =>
                  rcases accPair with ⟨accId, isU8⟩
                  simp only [hacc] at hval
                  by_cases hcond4 : ((needsU8 && !isU8) || !isXorOrAll16 sc.dag accId) = true
                  · simp only [hcond4, ↓reduceIte] at hval; cases hval
                  simp only [hcond4, Bool.false_eq_true, ↓reduceIte] at hval
                  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', not_or] at hcond4
                  obtain ⟨hu8Ok, hxorAll⟩ := hcond4
                  have hxorAll' : isXorOrAll16 sc.dag accId = true := by
                    cases h : isXorOrAll16 sc.dag accId
                    · exact absurd h hxorAll
                    · rfl
                  have hu8Imp : needsU8 = true → isU8 = true := by
                    intro hn
                    cases hu : isU8 with
                    | true => rfl
                    | false => exact absurd ⟨hn, hu⟩ hu8Ok
                  -- Extract `tmp` and `vec = eq16VecSeq L tmp res cond`
                  have hvecMatch : ∃ tmp, dead.contains tmp = true ∧ tmp ≠ res ∧
                      (!L.src.uses.contains tmp) = true ∧ (!L.src2.uses.contains tmp) = true ∧
                      vec = eq16VecSeq L tmp res cond := by
                    cases vec with
                    | nil => simp at hval
                    | cons v0 vr1 =>
                        cases vr1 with
                        | nil => simp at hval
                        | cons v1 vr2 =>
                            cases vr2 with
                            | nil => simp at hval
                            | cons v2 vr3 =>
                                cases vr3 with
                                | nil => simp at hval
                                | cons v3 vr4 =>
                                    cases vr4 with
                                    | nil => simp at hval
                                    | cons v4 vr5 =>
                                        cases vr5 with
                                        | cons _ _ => simp at hval
                                        | nil =>
                                            cases v3 with
                                            | vec vi3 =>
                                                cases vi3 with
                                                | vpmovmskb tmp xreg =>
                                                    cases xreg with
                                                    | xmm0 =>
                                                        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hval
                                                        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hval
                                                        exact ⟨tmp, h1, h2, h3, h4, h5⟩
                                                    | _ => simp at hval
                                                | _ => simp at hval
                                            | _ => simp at hval
                  obtain ⟨tmp, htmpDead, htmpNeRes, htmpNotSrc, htmpNotSrc2, rfl⟩ := hvecMatch
                  -- Split scalar execution `slice = body ++ [lastInst]`
                  rw [hsliceEq, execSeq_append] at hex
                  simp only [Option.bind_eq_some_iff] at hex
                  obtain ⟨⟨ρ1, mem1⟩, hbodyEx, hlastEx⟩ := hex
                  simp only [execSeq, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hlastEx
                  obtain ⟨⟨ρ2, mem2⟩, hlastStep, rfl, rfl⟩ := hlastEx
                  -- Prefix safety on `body`
                  have hbodyInSlice : ∀ i ∈ body, i ∈ slice := fun i hi => by
                    rw [hsliceEq]; exact List.mem_append_left _ hi
                  have hsrcSafeBody : ∀ i ∈ body, ∀ r ∈ L.src.uses, r ∉ i.defs := by
                    simp only [AddrPrefix.safe, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hsrcSafeAll
                    intro i hi r hr hmem
                    have h2 := (hsrcSafeAll r hr).2 i (hbodyInSlice i hi)
                    rw [List.contains_iff_mem.2 hmem] at h2; cases h2
                  have hsrc2SafeBody : ∀ i ∈ body, ∀ r ∈ L.src2.uses, r ∉ i.defs := by
                    simp only [AddrPrefix.safe, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hsrc2SafeAll
                    intro i hi r hr hmem
                    have h2 := (hsrc2SafeAll r hr).2 i (hbodyInSlice i hi)
                    rw [List.contains_iff_mem.2 hmem] at h2; cases h2
                  have hbodyDead' : ∀ i ∈ body, ∀ d ∈ i.defs, d ∈ dead := by
                    simp only [defsInDead, List.all_eq_true] at hbodyDead
                    intro i hi d hd; exact List.contains_iff_mem.1 ((hbodyDead i hi) d hd)
                  -- Prefix definedness for `L.src` and `L.src2`
                  obtain ⟨_, hPrefSrc, hPrefSrc2⟩ :=
                    prefixes_defined_of_scalar_u8 (.inl hem) (.inr hsrcSafeBody) (.inr hsrc2SafeBody) hsc hbodyEx
                  obtain ⟨srcP, hsrcP0⟩ := hPrefSrc ⟨0, by omega, hsrcAll' 0 (by decide)⟩
                  obtain ⟨src2P, hsrc2P0⟩ := hPrefSrc2 ⟨0, by omega, hsrc2All' 0 (by decide)⟩
                  have hsrcPσ : evalPrefix σ₀ ctx L.src = some srcP :=
                    (evalPrefix_congr fun r hr => (heq r (hsrcAv r hr)).symm).trans hsrcP0
                  have hsrc2Pσ : evalPrefix σ₀ ctx L.src2 = some src2P :=
                    (evalPrefix_congr fun r hr => (heq r (hsrc2Av r hr)).symm).trans hsrc2P0
                  -- Since `L.dstRows.isEmpty = true`, `DstSrcDisjointU8` is vacuous and `seenDstWrite = false`
                  have hdstEmptySize : L.dstRows.size = 0 := by
                    simp [Array.isEmpty] at hem; rw [hem]; rfl
                  have hvacDisj : DstSrcDisjointU8 L 0 srcP := fun r hr => by omega
                  have hsrc2NoAfter : sc.src2ReadAfterDstWrite = false := by
                    have hstay : ∀ (xs : List (Inst VReg)) (st st' : SymScalarU8),
                        st.seenDstWrite = false → st.src2ReadAfterDstWrite = false →
                        xs.foldlM (symStepScalarU8 L) st = some st' →
                        st'.seenDstWrite = false ∧ st'.src2ReadAfterDstWrite = false := by
                      intro xs; induction xs with
                      | nil =>
                          intro st st' h1 h2 hs
                          simp only [List.foldlM_nil, pure, Option.some.injEq] at hs; subst hs; exact ⟨h1, h2⟩
                      | cons i rest ih =>
                          intro st st' h1 h2 hs
                          simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hs
                          obtain ⟨st1, ha, hb⟩ := hs
                          have hstep : st1.seenDstWrite = false ∧ st1.src2ReadAfterDstWrite = false := by
                            have hnoDst : ∀ am : Amode VReg, L.lookupDstLane am = none := fun am => by
                              unfold LayoutU8.lookupDstLane
                              split
                              · rfl
                              · simp [hdstEmptySize, LayoutU8.lookupDstLane.go]
                            cases i with
                            | zero _ => simp only [symStepScalarU8, Option.some.injEq] at ha; subst ha; exact ⟨h1, h2⟩
                            | move _ _ =>
                                simp only [symStepScalarU8, bind, Option.bind_eq_some_iff, Option.some.injEq] at ha
                                obtain ⟨_, _, rfl⟩ := ha; exact ⟨h1, h2⟩
                            | op o defs args =>
                                cases defs with
                                | nil =>
                                    cases args with
                                    | cons a1 r1 =>
                                        cases a1 with
                                        | m am =>
                                            cases r1 with
                                            | cons a2 r2 =>
                                                cases r2 with
                                                | nil =>
                                                    cases a2 with
                                                    | r _ =>
                                                        simp only [symStepScalarU8] at ha
                                                        split at ha
                                                        · simp [hnoDst am] at ha
                                                        · cases ha
                                                    | i _ =>
                                                        simp only [symStepScalarU8] at ha
                                                        split at ha
                                                        · simp [hnoDst am] at ha
                                                        · cases ha
                                                    | m _ => simp [symStepScalarU8] at ha
                                                | cons _ _ => simp [symStepScalarU8] at ha
                                            | nil => simp [symStepScalarU8] at ha
                                        | _ => simp [symStepScalarU8] at ha
                                    | nil => simp [symStepScalarU8] at ha
                                | cons dst drest =>
                                    cases drest with
                                    | cons _ _ => simp [symStepScalarU8] at ha
                                    | nil =>
                                        cases args with
                                        | nil => simp [symStepScalarU8] at ha
                                        | cons a1 r1 =>
                                            cases r1 with
                                            | nil =>
                                                cases a1 with
                                                | r _ =>
                                                    simp only [symStepScalarU8] at ha
                                                    split at ha
                                                    · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at ha
                                                      obtain ⟨_, _, rfl⟩ := ha; exact ⟨h1, h2⟩
                                                    · split at ha
                                                      · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at ha
                                                        obtain ⟨_, _, rfl⟩ := ha; exact ⟨h1, h2⟩
                                                      · cases ha
                                                | i _ =>
                                                    simp only [symStepScalarU8] at ha
                                                    split at ha
                                                    · injection ha with ha; subst ha; exact ⟨h1, h2⟩
                                                    · cases ha
                                                | m am =>
                                                    simp only [symStepScalarU8] at ha
                                                    split at ha
                                                    · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at ha
                                                      obtain ⟨⟨_, st1'⟩, hrm, rfl⟩ := ha
                                                      unfold symReadMem8 at hrm
                                                      rw [hnoDst am] at hrm
                                                      cases hsl : L.lookupSrcByte am with
                                                      | some _ =>
                                                          simp only [hsl, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
                                                          obtain ⟨_, _, _, rfl⟩ := hrm; exact ⟨h1, h2⟩
                                                      | none =>
                                                          simp only [hsl] at hrm
                                                          cases hs2 : L.lookupSrc2Byte am with
                                                          | none => simp [hs2] at hrm
                                                          | some _ =>
                                                              simp only [hs2, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrm
                                                              obtain ⟨_, _, _, rfl⟩ := hrm
                                                              exact ⟨h1, by simp [h1, h2]⟩
                                                    · cases ha
                                            | cons a2 r2 =>
                                                cases r2 with
                                                | cons _ _ => simp [symStepScalarU8] at ha
                                                | nil =>
                                                    cases a1 with
                                                    | r _ =>
                                                        cases a2 with
                                                        | r _ =>
                                                            simp only [symStepScalarU8] at ha
                                                            split at ha
                                                            · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at ha
                                                              obtain ⟨_, _, _, _, _, _, rfl⟩ := ha; exact ⟨h1, h2⟩
                                                            · cases ha
                                                        | i _ =>
                                                            simp only [symStepScalarU8] at ha
                                                            split at ha
                                                            · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at ha
                                                              obtain ⟨_, _, _, _, rfl⟩ := ha; exact ⟨h1, h2⟩
                                                            · cases ha
                                                        | m _ => simp [symStepScalarU8] at ha
                                                    | _ => simp [symStepScalarU8] at ha
                            | fused _ pargs _ defs cargs =>
                                cases pargs with
                                | cons a1 r1 =>
                                    cases a1 with
                                    | r _ =>
                                        cases r1 with
                                        | cons a2 r2 =>
                                            cases a2 with
                                            | r _ =>
                                                cases r2 with
                                                | nil =>
                                                    cases defs with
                                                    | cons _ dr =>
                                                        cases dr with
                                                        | nil =>
                                                            cases cargs with
                                                            | nil =>
                                                                simp only [symStepScalarU8] at ha
                                                                split at ha
                                                                · simp only [bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at ha
                                                                  obtain ⟨_, _, _, _, _, _, rfl⟩ := ha; exact ⟨h1, h2⟩
                                                                · cases ha
                                                            | cons _ _ => simp [symStepScalarU8] at ha
                                                        | cons _ _ => simp [symStepScalarU8] at ha
                                                    | nil => simp [symStepScalarU8] at ha
                                                | cons _ _ => simp [symStepScalarU8] at ha
                                            | _ => simp [symStepScalarU8] at ha
                                        | nil => simp [symStepScalarU8] at ha
                                    | _ => simp [symStepScalarU8] at ha
                                | nil => simp [symStepScalarU8] at ha
                            | chain _ | vec16 _ _ _ _ | vec _ | call _ _ _ | externCall _ _ _ => simp [symStepScalarU8] at ha
                          exact ih st1 st' hstep.1 hstep.2 hb
                    exact (hstay body _ sc rfl rfl hsc).2
                  -- Run `symExecScalarU8_sound` on `body`
                  have hscInv := symExecScalarU8_sound (disj := DstSrcDisjointU8 L 0 srcP)
                    hok (.inl hem) (.inr hsrcP0) (.inr hsrc2P0) id
                    hbodyDead' (.inl hem) (.inr hsrcSafeBody) (.inr hsrc2SafeBody)
                    hsc hbodyEx (fun _ => hvacDisj) hsrc2NoAfter
                  have hmem1Eq : mem1 = mem₀ := hscInv.memUnwritten hseenF
                  subst mem1
                  -- Extract final zero-test result from `lastInst`
                  obtain ⟨va, hva, hmem2Eq, hρ2Eq⟩ := exec_matchZeroTest_inv hmz hlastStep
                  subst mem2; subst hρ2Eq
                  obtain ⟨haccLt, wa, hwa, hva8, hvaU8⟩ := hscInv.regsVal acc accId isU8 hacc
                  rw [hva] at hwa; injection hwa with hwa; subst hwa
                  -- Connect `va.toUInt8 == 0` to 16-byte equality of `src` and `src2`
                  have hext0 : DagExtU8 (initDagU8 0 16 16).1 sc.dag := by
                    simpa [hdstEmptySize, hsrc16, hsrc216] using hscInv.dagExt
                  have hxorIff := isXorOrAll16_spec hscInv.dagWf hext0 haccLt hxorAll'
                    (layoutInitU8 L mem₀ 0 srcP src2P)
                  have hbytesIff : va.toUInt8 = 0 ↔
                      ∀ i : Fin 16,
                        mem₀.bytes (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat i.val) =
                        mem₀.bytes (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat i.val) := by
                    rw [hva8, hxorIff]
                    constructor
                    · intro h i; have hi := h i
                      simpa [layoutInitU8, hdstEmptySize, hsrc16, show i.val < 16 by omega,
                        show ¬ (16 + i.val < 16) by omega] using hi
                    · intro h i; have hi := h i
                      simpa [layoutInitU8, hdstEmptySize, hsrc16, show i.val < 16 by omega,
                        show ¬ (16 + i.val < 16) by omega] using hi
                  -- Both 16-byte loads from `mem₀` succeed!
                  have hsrcAddr : evalAmode σ₀ ctx (L.src.amode L.srcDisp0) =
                      some (srcP + X86.signExtend32 L.srcDisp0.toUInt32) :=
                    evalAmode_prefix_amode hsrcPσ L.srcDisp0
                  have hsrc2Addr : evalAmode σ₀ ctx (L.src2.amode L.src2Disp0) =
                      some (src2P + X86.signExtend32 L.src2Disp0.toUInt32) :=
                    evalAmode_prefix_amode hsrc2Pσ L.src2Disp0
                  have hsrcReadable : ∀ k < 16,
                      mem₀.readable (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat k) = true := by
                    intro k hk
                    have hmk := hsrcAll' k hk
                    have hszS := hscInv.srcReadSz
                    simp only [Array.getD, show k < sc.srcReadMask.size by omega, ↓reduceDIte] at hmk
                    exact hscInv.srcReadPerm k (by omega) hmk
                  have hsrc2Readable : ∀ k < 16,
                      mem₀.readable (src2P + X86.signExtend32 L.src2Disp0.toUInt32 + UInt64.ofNat k) = true := by
                    intro k hk
                    have hmk := hsrc2All' k hk
                    have hszS := hscInv.src2ReadSz
                    simp only [Array.getD, show k < sc.src2ReadMask.size by omega, ↓reduceDIte] at hmk
                    exact hscInv.src2ReadPerm k (by omega) hmk
                  have hr1 := read128_of_readable hsrcReadable
                  have hr2 := read128_of_readable hsrc2Readable
                  let v1 := mem₀.read128 (srcP + X86.signExtend32 L.srcDisp0.toUInt32)
                  let v2 := mem₀.read128 (src2P + X86.signExtend32 L.src2Disp0.toUInt32)
                  let x1 := xmms₀.set .xmm0 (some v1)
                  let x2 := x1.set .xmm1 (some v2)
                  let x3 := x2.set .xmm0 (some (vecEq8 v1 v2))
                  have hx1Sz : x1.size = 16 := by simp [x1, X86.Xmms.size_set, hxmSz]
                  have hx2Sz : x2.size = 16 := by simp [x2, X86.Xmms.size_set, hx1Sz]
                  have hx3Sz : x3.size = 16 := by simp [x3, X86.Xmms.size_set, hx2Sz]
                  have hx2get0 : x2.get .xmm0 = some v1 := by
                    change (x1.set .xmm1 (some v2)).get .xmm0 = some v1
                    rw [X86.Xmms.get_set _ hx1Sz]
                    simp only [show XMM.xmm0 ≠ XMM.xmm1 by decide, ↓reduceIte]
                    change (xmms₀.set .xmm0 (some v1)).get .xmm0 = some v1
                    rw [X86.Xmms.get_set _ hxmSz]; simp
                  have hx2get1 : x2.get .xmm1 = some v2 := by
                    change (x1.set .xmm1 (some v2)).get .xmm1 = some v2
                    rw [X86.Xmms.get_set _ hx1Sz]; simp
                  have hx3get0 : x3.get .xmm0 = some (vecEq8 v1 v2) := by
                    change (x2.set .xmm0 (some (vecEq8 v1 v2))).get .xmm0 = some (vecEq8 v1 v2)
                    rw [X86.Xmms.get_set _ hx2Sz]; simp
                  let mask := Width.w32.truncate (vecMovMask8 (vecEq8 v1 v2))
                  -- Compute condition value for `cmp tmp, 0xffff` + `setccM cond`
                  have hcondCases : cond = .eq ∨ cond = .ne := by
                    unfold matchZeroTest? at hmz
                    split at hmz
                    · split at hmz
                      · dsimp only at hmz
                        split at hmz
                        · simp only [Option.some.injEq, Prod.mk.injEq] at hmz
                          obtain ⟨_, _, rfl, _⟩ := hmz; split <;> simp
                        · split at hmz
                          · simp only [Option.some.injEq, Prod.mk.injEq] at hmz
                            obtain ⟨_, _, rfl, _⟩ := hmz; split <;> simp
                          · cases hmz
                      · cases hmz
                    · split at hmz
                      · dsimp only at hmz
                        split at hmz
                        · simp only [Option.some.injEq, Prod.mk.injEq] at hmz
                          obtain ⟨_, _, rfl, _⟩ := hmz; split <;> simp
                        · split at hmz
                          · simp only [Option.some.injEq, Prod.mk.injEq] at hmz
                            obtain ⟨_, _, rfl, _⟩ := hmz; split <;> simp
                          · cases hmz
                      · cases hmz
                    · cases hmz
                  have hmaskEqIff : (Width.w32.truncate mask == Width.w32.truncate 0xffff) =
                      (if needsU8 then (Width.w32.truncate va == 0) else (Width.w8.truncate va == 0)) := by
                    have htrMask : Width.w32.truncate mask = Width.w32.truncate (vecMovMask8 (vecEq8 v1 v2)) := by
                      simp only [mask, Width.truncate, Width.mask, UInt64.and_assoc]
                      rw [show (0xffffffff : Word) &&& 0xffffffff = 0xffffffff by decide]
                    have htrFF : Width.w32.truncate 0xffff = 0xffff := by decide
                    rw [htrMask, htrFF, vecMovMask8_vecEq8_eq_0xffff]
                    have hiff2 : (if needsU8 then (Width.w32.truncate va == 0) else (Width.w8.truncate va == 0)) =
                        (va.toUInt8 == 0) := by
                      cases hn : needsU8 with
                      | false =>
                          have h := u8_truncate_eq_u8_eq va 0
                          simpa [Width.truncate] using h
                      | true =>
                          have h := u8_eq_of_u32_eq (hvaU8 (hu8Imp hn)) (by decide : (0 : Word).toNat < 256)
                          simpa [Width.truncate] using h
                    rw [hiff2]
                    have hbytesIff' : (∀ i : Fin 16, vecByte v1 i.val = vecByte v2 i.val) ↔ va.toUInt8 = 0 := by
                      rw [hbytesIff]
                      constructor <;> (intro h i; have hi := h i; simpa [v1, v2, vecByte_read128] using hi)
                    by_cases hv0 : va.toUInt8 = 0
                    · have hmEq : ∀ i : Fin 16, vecByte v1 i.val = vecByte v2 i.val := hbytesIff'.2 hv0
                      simp [hmEq, hv0]
                    · have hmNe : ¬ (∀ i : Fin 16, vecByte v1 i.val = vecByte v2 i.val) := fun e => hv0 (hbytesIff'.1 e)
                      simp only [hmNe, decide_false, beq_false_of_ne hv0]
                  let isZero := if needsU8 then (Width.w32.truncate va == 0) else (Width.w8.truncate va == 0)
                  let b := match cond with | .eq => isZero | _ => !isZero
                  have hfl : (Prod.cmp.flags .w32 mask 0xffff).test cond = some b := by
                    have heqFl := cmp_flags_eq .w32 mask 0xffff
                    rw [hmaskEqIff] at heqFl
                    rcases hcondCases with rfl | rfl
                    · exact heqFl
                    · exact flags_test_ne_of_eq heqFl
                  have hfusedExec : Inst.exec (σ₀.insert tmp mask) mem₀ ctx
                      (.fused (row .cmp .w32 .MI) [.r tmp, .i 0xffff] (X86.Op.setccM cond) [res] []) =
                      some (((σ₀.insert tmp mask).insert res (if b then 1 else 0)), mem₀) :=
                    exec_fusedSetcc Prod.cmp (w := .w32) (form := .MI) (.inr (.inr rfl))
                      (a₁ := .r tmp) (a₂ := .i 0xffff) (v₁ := mask) (v₂ := 0xffff) (mem := mem₀) (ctx := ctx)
                      (by change (σ₀.insert tmp mask)[tmp]? = some mask; simp) rfl hfl res
                  have hfusedXmm : Inst.execXmm (σ₀.insert tmp mask) x3 mem₀ ctx
                      (.fused (row .cmp .w32 .MI) [.r tmp, .i 0xffff] (X86.Op.setccM cond) [res] []) =
                      some (((σ₀.insert tmp mask).insert res (if b then 1 else 0)), x3, mem₀) :=
                    Inst.execXmm_of_exec (xmms := x3) hfusedExec
                  have hexVec : execInstSeqXmm σ₀ xmms₀ mem₀ ctx (eq16VecSeq L tmp res cond) =
                      some (((σ₀.insert tmp mask).insert res (if b then 1 else 0)), x3, mem₀) := by
                    have hs1 : Inst.execXmm σ₀ xmms₀ mem₀ ctx (.vec (.vload128 .xmm0 (L.src.amode L.srcDisp0))) =
                        some (σ₀, x1, mem₀) := by
                      simp [Inst.execXmm, VecInst.exec, hsrcAddr, hr1, x1, v1]
                    have hs2 : Inst.execXmm σ₀ x1 mem₀ ctx (.vec (.vload128 .xmm1 (L.src2.amode L.src2Disp0))) =
                        some (σ₀, x2, mem₀) := by
                      simp [Inst.execXmm, VecInst.exec, hsrc2Addr, hr2, x2, v2]
                    have hs3 : Inst.execXmm σ₀ x2 mem₀ ctx (.vec (.vbin .pcmpeqb .xmm0 .xmm1)) =
                        some (σ₀, x3, mem₀) := by
                      simp [Inst.execXmm, VecInst.exec, hx2get0, hx2get1, x3, X86.VecBinOp.apply]
                    have hs4 : Inst.execXmm σ₀ x3 mem₀ ctx (.vec (.vpmovmskb tmp .xmm0)) =
                        some (σ₀.insert tmp mask, x3, mem₀) := by
                      simp [Inst.execXmm, VecInst.exec, hx3get0, mask]
                    simp only [eq16VecSeq, execInstSeqXmm, hs1, hs2, hs3, hs4, hfusedXmm,
                      bind, Option.bind_some]
                  refine ⟨(σ₀.insert tmp mask).insert res (if b then 1 else 0), x3, hexVec, hx3Sz, ?_⟩
                  intro r hr
                  by_cases hrr : r = res
                  · subst hrr; simp [b, isZero]
                  · rw [env_insert_ne (Ne.symm hrr), env_insert_ne (Ne.symm hrr)]
                    have htmpInD : tmp ∈ D := hsub tmp (List.contains_iff_mem.1 htmpDead)
                    have hrtmp : tmp ≠ r := fun e => hr (e ▸ htmpInD)
                    rw [env_insert_ne hrtmp]
                    have hnotDead : r ∉ dead := fun hm => hr (hsub r hm)
                    rw [hscInv.envDead r hnotDead, heq r hr]

/-! ## 5. Whole-function & whole-program lockstep simulation (`optFunc_spec`, `optProgram_sim`) -/

/-! ### 5.1 Generalized `execBound` / `Inst.exec` / `execJcc` congruence & slow-path `execSeq` -/

private theorem readBack_agree {core : X86.Core} :
    ∀ {reads : List (VReg × X86.GPR)} {ρ₁ ρ₂ : Env} {u : VReg},
      (u ∈ reads.map Prod.fst ∨ ρ₁[u]? = ρ₂[u]?) →
      (readBack core ρ₁ reads)[u]? = (readBack core ρ₂ reads)[u]?
  | [], _, _, _, h => by simp at h; exact h
  | (x, r) :: rest, ρ₁, ρ₂, u, h => by
      change (readBack core (ρ₁.insert x (core.readReg r)) rest)[u]? =
        (readBack core (ρ₂.insert x (core.readReg r)) rest)[u]?
      apply readBack_agree
      by_cases hmem : u ∈ rest.map Prod.fst
      · exact .inl hmem
      · right
        by_cases hxu : x = u
        · subst hxu; simp
        · rw [env_insert_ne hxu, env_insert_ne hxu]
          rcases h with hm | heq
          · simp only [List.map_cons, List.mem_cons] at hm
            rcases hm with rfl | hm'
            · exact absurd rfl hxu
            · exact absurd hm' hmem
          · exact heq

private theorem readBack_congr {D : List VReg} (core : X86.Core) {ρ σ : Env}
    (heq : EnvEq D ρ σ) (reads : List (VReg × X86.GPR)) :
    EnvEq D (readBack core ρ reads) (readBack core σ reads) := by
  induction reads generalizing ρ σ with
  | nil => exact heq
  | cons r rs ih => exact ih (heq.insert r.1 (core.readReg r.2))

private theorem execBound_congr_uses {D : List VReg} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {fl : X86.ByteEval.Flags} {parts : List (X86.Op × List (Bound VReg))}
    (heq : EnvEq D ρ σ)
    (huses : ∀ p ∈ parts, ∀ b ∈ p.2, ∀ u ∈ b.uses, ρ[u]? = σ[u]?)
    (hx : execBound parts ρ mem ctx = some (ρ', mem', fl)) :
    ∃ σ', execBound parts σ mem ctx = some (σ', mem', fl) ∧
      EnvEq D ρ' σ' ∧
      (∀ (u : VReg), ρ[u]? = σ[u]? → ρ'[u]? = σ'[u]?) ∧
      (∀ (d : VReg), (∃ p ∈ parts, ∃ b ∈ p.2, d ∈ b.defs) → ρ'[d]? = σ'[d]?) := by
  unfold execBound at hx ⊢
  simp only [bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hx ⊢
  obtain ⟨⟨margs, pl⟩, hfold, vals, hvals, u, hguard, ⟨core, fl'⟩, hrun, rfl, rfl, rfl⟩ := hx
  have htake : ∀ {q0 : Placer} {r : X86.GPR} {q1 : Placer},
      q0.take = some (r, q1) → q1.loads = q0.loads ∧ q1.reads = q0.reads := by
    intro q0 r q1 ht; unfold Placer.take at ht; split at ht <;> cases ht; exact ⟨rfl, rfl⟩
  have huse : ∀ {q0 : Placer} {x : VReg} {r : X86.GPR} {q1 : Placer},
      q0.use x = some (r, q1) → q1.loads = (r, x) :: q0.loads ∧ q1.reads = q0.reads := by
    intro q0 x r q1 hu
    simp only [Placer.use, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨⟨r', q'⟩, ht, rfl, rfl⟩ := hu
    exact ⟨by simp [(htake (q1 := q') ht).1], (htake (q1 := q') ht).2⟩
  have ham : ∀ {q0 : Placer} {am : Amode VReg} {m : X86.MemAddr} {q1 : Placer},
      (∀ p ∈ q0.loads, ρ[p.2]? = σ[p.2]?) → (∀ u ∈ am.regs, ρ[u]? = σ[u]?) →
      q0.amode am = some (m, q1) →
      (∀ p ∈ q1.loads, ρ[p.2]? = σ[p.2]?) ∧ q1.reads = q0.reads := by
    intro q0 am m q1 hq ha h
    rcases am with ⟨base, index, disp⟩
    cases base with
    | none =>
        cases index with
        | none =>
            simp only [Placer.amode, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h; exact ⟨hq, rfl⟩
        | some iv =>
            rcases iv with ⟨ix, sc⟩
            simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨_, _⟩, hu, _, _, _, rfl⟩ := h
            obtain ⟨hl, hr⟩ := huse hu
            refine ⟨fun p hp => ?_, hr⟩
            rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | hp
            · exact ha ix (by simp [Amode.regs])
            · exact hq p hp
    | some bv =>
        cases bv with
        | ctx =>
            cases index with
            | none =>
                simp only [Placer.amode, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl⟩ := h; exact ⟨hq, rfl⟩
            | some iv =>
                rcases iv with ⟨ix, sc⟩
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨_, _⟩, hu, _, _, _, rfl⟩ := h
                obtain ⟨hl, hr⟩ := huse hu
                refine ⟨fun p hp => ?_, hr⟩
                rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | hp
                · exact ha ix (by simp [Amode.regs])
                · exact hq p hp
        | r br =>
            cases index with
            | none =>
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨_, _⟩, hu1, _, rfl⟩ := h
                obtain ⟨hl, hr⟩ := huse hu1
                refine ⟨fun p hp => ?_, hr⟩
                rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | hp
                · exact ha br (by simp [Amode.regs])
                · exact hq p hp
            | some iv =>
                rcases iv with ⟨ix, sc⟩
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨_, _⟩, hu1, ⟨_, _⟩, hu2, _, _, _, rfl⟩ := h
                obtain ⟨hl1, hr1⟩ := huse hu1
                obtain ⟨hl2, hr2⟩ := huse hu2
                refine ⟨fun p hp => ?_, hr2.trans hr1⟩
                rw [hl2] at hp; rcases List.mem_cons.1 hp with rfl | hp
                · exact ha ix (by simp [Amode.regs])
                · rw [hl1] at hp; rcases List.mem_cons.1 hp with rfl | hp
                  · exact ha br (by simp [Amode.regs])
                  · exact hq p hp
  have hbnd : ∀ {q0 : Placer} {b : Bound VReg} {a : Option X86.Arg} {q1 : Placer},
      (∀ p ∈ q0.loads, ρ[p.2]? = σ[p.2]?) → (∀ u ∈ b.uses, ρ[u]? = σ[u]?) →
      q0.bound b = some (a, q1) →
      (∀ p ∈ q1.loads, ρ[p.2]? = σ[p.2]?) ∧
      (∀ d, d ∈ q0.reads.map Prod.fst → d ∈ q1.reads.map Prod.fst) ∧
      (∀ d ∈ b.defs, d ∈ q1.reads.map Prod.fst) := by
    intro q0 b a q1 hq hbu h
    cases b with
    | input _ x =>
        cases x with
        | r v =>
            simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨_, _⟩, hu, _, rfl⟩ := h
            obtain ⟨hl, hr⟩ := huse hu
            refine ⟨fun p hp => ?_, fun d hd => hr ▸ hd, fun _ hd => by simp [Bound.defs] at hd⟩
            rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | hp
            · exact hbu v (by simp [Bound.uses, XArg.regs])
            · exact hq p hp
        | m am =>
            simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨_, _⟩, ha, _, rfl⟩ := h
            obtain ⟨hl, hr⟩ := ham hq (fun u hu => hbu u (by simpa [Bound.uses, XArg.regs] using hu)) ha
            exact ⟨hl, fun d hd => hr ▸ hd, fun _ hd => by simp [Bound.defs] at hd⟩
        | i _ =>
            simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
            exact ⟨hq, fun _ => id, fun _ hd => by simp [Bound.defs] at hd⟩
    | output _ y =>
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, _⟩, ht, _, rfl⟩ := h
        obtain ⟨hl, hr⟩ := htake ht
        refine ⟨fun p hp => hq p (hl ▸ hp), fun d hd => List.mem_cons_of_mem _ (hr ▸ hd), fun d hd => ?_⟩
        simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
    | tied _ x y =>
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, _⟩, hu, _, rfl⟩ := h
        obtain ⟨hl, hr⟩ := huse hu
        refine ⟨fun p hp => ?_, fun d hd => List.mem_cons_of_mem _ (hr ▸ hd), fun d hd => ?_⟩
        · rw [hl] at hp; rcases List.mem_cons.1 hp with rfl | hp
          · exact hbu x (by simp [Bound.uses])
          · exact hq p hp
        · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
    | memory _ am =>
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, _⟩, ha, _, rfl⟩ := h
        obtain ⟨hl, hr⟩ := ham hq (fun u hu => hbu u (by simpa [Bound.uses] using hu)) ha
        exact ⟨hl, fun d hd => hr ▸ hd, fun _ hd => by simp [Bound.defs] at hd⟩
    | fixedUse _ x =>
        simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
        refine ⟨fun p hp => ?_, fun _ => id, fun _ hd => by simp [Bound.defs] at hd⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hbu x (by simp [Bound.uses])
        · exact hq p hp
    | fixedDef _ y =>
        simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
        refine ⟨hq, fun d hd => List.mem_cons_of_mem _ hd, fun d hd => ?_⟩
        simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
    | fixedTied _ x y =>
        simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
        refine ⟨fun p hp => ?_, fun d hd => List.mem_cons_of_mem _ hd, fun d hd => ?_⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact hbu x (by simp [Bound.uses])
          · exact hq p hp
        · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
  have hbnds : ∀ (bs : List (Bound VReg)) (q0 q1 : Placer) (as1 : List X86.Arg),
      (∀ p ∈ q0.loads, ρ[p.2]? = σ[p.2]?) → (∀ b ∈ bs, ∀ u ∈ b.uses, ρ[u]? = σ[u]?) →
      q0.bounds bs = some (as1, q1) →
      (∀ p ∈ q1.loads, ρ[p.2]? = σ[p.2]?) ∧
      (∀ d, d ∈ q0.reads.map Prod.fst → d ∈ q1.reads.map Prod.fst) ∧
      (∀ d, (∃ b ∈ bs, d ∈ b.defs) → d ∈ q1.reads.map Prod.fst) := by
    intro bs; induction bs with
    | nil =>
        intro q0 q1 _ hq _ h; simp only [Placer.bounds, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h; exact ⟨hq, fun _ => id, fun _ ⟨_, hb, _⟩ => by cases hb⟩
    | cons b bs ih =>
        intro q0 q1 _ hq hbu h
        simp only [Placer.bounds, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, qm⟩, hpb, ⟨_, q2⟩, hpbs, _, rfl⟩ := h
        obtain ⟨hl1, hr1, hd1⟩ := hbnd hq (hbu b List.mem_cons_self) hpb
        obtain ⟨hl2, hr2, hd2⟩ := ih qm q2 _ hl1 (fun b' hb' => hbu b' (List.mem_cons_of_mem _ hb')) hpbs
        refine ⟨hl2, fun d h => hr2 d (hr1 d h), fun d ⟨b', hb', hdef⟩ => ?_⟩
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact hr2 d (hd1 d hdef)
        · exact hd2 d ⟨b', hb', hdef⟩
  have hpart : ∀ (ps : List (X86.Op × List (Bound VReg))) (ms ms' : List (X86.Op × List X86.Arg)) (q0 q1 : Placer),
      (∀ p ∈ q0.loads, ρ[p.2]? = σ[p.2]?) → (∀ p ∈ ps, ∀ b ∈ p.2, ∀ u ∈ b.uses, ρ[u]? = σ[u]?) →
      ps.foldlM placePart (ms, q0) = some (ms', q1) →
      (∀ p ∈ q1.loads, ρ[p.2]? = σ[p.2]?) ∧
      (∀ d, d ∈ q0.reads.map Prod.fst → d ∈ q1.reads.map Prod.fst) ∧
      (∀ d, (∃ p ∈ ps, ∃ b ∈ p.2, d ∈ b.defs) → d ∈ q1.reads.map Prod.fst) := by
    intro ps; induction ps with
    | nil =>
        intro _ _ q0 q1 hq _ hf
        simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨_, rfl⟩ := hf; exact ⟨hq, fun _ => id, fun _ ⟨_, hp, _⟩ => by cases hp⟩
    | cons pt pts ih =>
        intro ms ms' q0 q1 hq hu hf
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
        obtain ⟨⟨ms1, qm⟩, hp1, hfr⟩ := hf
        simp only [placePart, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hp1
        obtain ⟨⟨as1, qm'⟩, hbf, _, rfl⟩ := hp1
        obtain ⟨hl1, hr1, hd1⟩ := hbnds pt.2 q0 qm' as1 hq (hu pt List.mem_cons_self) hbf
        obtain ⟨hl2, hr2, hd2⟩ := ih _ ms' qm' q1 hl1 (fun p hp => hu p (List.mem_cons_of_mem _ hp)) hfr
        refine ⟨hl2, fun d h => hr2 d (hr1 d h), fun d ⟨p, hp, b, hb, hdef⟩ => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hr2 d (hd1 d ⟨b, hb, hdef⟩)
        · exact hd2 d ⟨p, hp, b, hb, hdef⟩
  obtain ⟨hloads, _, hreads⟩ := hpart parts [] margs _ pl (fun _ h => by cases h) huses hfold
  have hvalsEq : pl.loads.mapM (loadValue σ) = some vals := by
    rw [← hvals]
    have hcongr : ∀ ls : List (X86.GPR × VReg), (∀ p ∈ ls, ρ[p.2]? = σ[p.2]?) →
        ls.mapM (loadValue σ) = ls.mapM (loadValue ρ) := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons p ps ih =>
          intro hp
          simp only [List.mapM_cons, loadValue, (hp p List.mem_cons_self).symm,
            ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
    exact hcongr pl.loads hloads
  refine ⟨readBack core σ pl.reads.reverse,
    ⟨(margs, pl), hfold, vals, hvalsEq, u, hguard, (core, fl'), hrun, rfl, rfl, rfl⟩,
    readBack_congr core heq pl.reads.reverse,
    fun v hv => readBack_agree (.inr hv),
    fun d hd => readBack_agree (.inl (by simpa [List.map_reverse, List.mem_reverse] using hreads d hd))⟩

private theorem bindRow_uses_sub' {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    {bs : List (Bound VReg)} (hb : bindRow o defs args = some bs) :
    ∀ b ∈ bs, ∀ u ∈ b.uses, u ∈ args.flatMap XArg.regs := by
  have hslots : ∀ (ss : List X86.Slot) (ds : List VReg) (as : List (XArg VReg))
      (out : List (Bound VReg)) (ds' : List VReg) (as' : List (XArg VReg)),
      bindSlots ss ds as = some (out, ds', as') →
      (∀ b ∈ out, ∀ u ∈ b.uses, u ∈ as.flatMap XArg.regs) ∧
      (∀ u ∈ as'.flatMap XArg.regs, u ∈ as.flatMap XArg.regs) := by
    intro ss; induction ss with
    | nil =>
        intro ds as out ds' as' h; simp [bindSlots] at h; obtain ⟨rfl, _, rfl⟩ := h
        exact ⟨(fun _ hb' => by cases hb'), fun _ hu => hu⟩
    | cons s ss ih =>
        intro ds as out ds' as' h
        unfold bindSlots at h
        cases hrole : s.role <;> simp only [hrole] at h
        · cases as with
          | nil => cases h
          | cons a as1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨rest, ds1, as2⟩, hr, h'⟩ := h; cases h'
              obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
              refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
              rcases List.mem_cons.1 hb' with rfl | hb'
              · exact List.mem_append_left _ hu
              · exact List.mem_append_right _ (h1 b hb' u hu)
        · cases as with
          | nil =>
              cases ds with
              | nil => cases h
              | cons d ds1 =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                  obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                  refine ⟨fun b hb' u hu => ?_, h2⟩
                  rcases List.mem_cons.1 hb' with rfl | hb'
                  · simp [Bound.uses] at hu
                  · exact h1 b hb' u hu
          | cons a as1 =>
              cases a with
              | m am =>
                  by_cases hmem : s.kinds.contains .mem
                  · simp only [hmem, ↓reduceIte, Functor.map, Option.map_eq_some_iff] at h
                    obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                    obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                    refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
                    rcases List.mem_cons.1 hb' with rfl | hb'
                    · exact List.mem_append_left _ (by simpa [Bound.uses, XArg.regs] using hu)
                    · exact List.mem_append_right _ (h1 b hb' u hu)
                  · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at h
                    cases ds with
                    | nil => cases h
                    | cons d ds1 =>
                        simp only [Functor.map, Option.map_eq_some_iff] at h
                        obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                        obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                        refine ⟨fun b hb' u hu => ?_, h2⟩
                        rcases List.mem_cons.1 hb' with rfl | hb'
                        · simp [Bound.uses] at hu
                        · exact h1 b hb' u hu
              | _ =>
                  cases ds with
                  | nil => cases h
                  | cons d ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                      obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                      refine ⟨fun b hb' u hu => ?_, h2⟩
                      rcases List.mem_cons.1 hb' with rfl | hb'
                      · simp [Bound.uses] at hu
                      · exact h1 b hb' u hu
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r v =>
                  cases ds with
                  | nil => cases h
                  | cons d ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                      obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                      refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
                      rcases List.mem_cons.1 hb' with rfl | hb'
                      · simp only [Bound.uses, List.mem_singleton] at hu; subst hu
                        exact List.mem_append_left _ (by simp [XArg.regs])
                      · exact List.mem_append_right _ (h1 b hb' u hu)
              | m am =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                  obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                  refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
                  rcases List.mem_cons.1 hb' with rfl | hb'
                  · exact List.mem_append_left _ (by simpa [Bound.uses, XArg.regs] using hu)
                  · exact List.mem_append_right _ (h1 b hb' u hu)
              | i _ => cases h
        · cases as with
          | nil => cases h
          | cons a as1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨rest, ds1, as2⟩, hr, h'⟩ := h; cases h'
              obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
              refine ⟨fun b hb' u hu => ?_, fun u hu => List.mem_append_right _ (h2 u hu)⟩
              rcases List.mem_cons.1 hb' with rfl | hb'
              · exact List.mem_append_left _ hu
              · exact List.mem_append_right _ (h1 b hb' u hu)
  have himp : ∀ (is : List X86.Implicit) (ds : List VReg) (as : List (XArg VReg))
      (out : List (Bound VReg)),
      bindImplicits is ds as = some out → ∀ b ∈ out, ∀ u ∈ b.uses, u ∈ as.flatMap XArg.regs := by
    intro is; induction is with
    | nil =>
        intro ds as out h; cases ds <;> cases as <;> simp [bindImplicits] at h
        subst h; intro _ hb'; cases hb'
    | cons imp is ih =>
        intro ds as out h
        unfold bindImplicits at h
        cases hr : imp.role.reads <;> cases hw : imp.role.writes <;> simp only [hr, hw] at h
        · cases h
        · cases ds with
          | nil => cases h
          | cons _ ds1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨rest, h1, rfl⟩ := h
              intro b hb' u hu; rcases List.mem_cons.1 hb' with rfl | hb'
              · simp [Bound.uses] at hu
              · exact ih _ _ _ h1 b hb' u hu
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r v =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨rest, h1, rfl⟩ := h
                  intro b hb' u hu; rcases List.mem_cons.1 hb' with rfl | hb'
                  · simp only [Bound.uses, List.mem_singleton] at hu; subst hu; simp [XArg.regs]
                  · exact List.mem_append_right _ (ih _ _ _ h1 b hb' u hu)
              | _ => cases h
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r v =>
                  cases ds with
                  | nil => cases h
                  | cons _ ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨rest, h1, rfl⟩ := h
                      intro b hb' u hu; rcases List.mem_cons.1 hb' with rfl | hb'
                      · simp only [Bound.uses, List.mem_singleton] at hu; subst hu; simp [XArg.regs]
                      · exact List.mem_append_right _ (ih _ _ _ h1 b hb' u hu)
              | _ => cases h
  simp only [bindRow, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
  obtain ⟨⟨bs1, ds', as'⟩, hs, bs2, hi, rfl⟩ := hb
  obtain ⟨h1, h2⟩ := hslots _ _ _ _ _ _ hs
  have h3 := himp _ _ _ _ hi
  intro b hb' u hu
  rcases List.mem_append.1 hb' with hb1 | hb2
  · exact h1 b hb1 u hu
  · exact h2 u (h3 b hb2 u hu)

private theorem bindRow_defs_mem {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    {bs : List (Bound VReg)} (hb : bindRow o defs args = some bs) :
    ∀ d ∈ defs, ∃ b ∈ bs, d ∈ b.defs := by
  have hslots : ∀ (ss : List X86.Slot) (ds : List VReg) (as : List (XArg VReg))
      (out : List (Bound VReg)) (ds' : List VReg) (as' : List (XArg VReg)),
      bindSlots ss ds as = some (out, ds', as') →
      ∀ d ∈ ds, (∃ b ∈ out, d ∈ b.defs) ∨ d ∈ ds' := by
    intro ss; induction ss with
    | nil =>
        intro ds as out ds' as' h; simp [bindSlots] at h; obtain ⟨rfl, rfl, _⟩ := h
        exact fun _ hd => .inr hd
    | cons s ss ih =>
        intro ds as out ds' as' h
        unfold bindSlots at h
        cases hrole : s.role <;> simp only [hrole] at h
        · cases as with
          | nil => cases h
          | cons _ as1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨rest, ds1, as2⟩, hr, h'⟩ := h; cases h'
              intro d hd; rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
              · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
              · exact .inr hd'
        · cases as with
          | nil =>
              cases ds with
              | nil => cases h
              | cons d0 ds1 =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                  intro d hd; rcases List.mem_cons.1 hd with rfl | hd
                  · exact .inl ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
                  · rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                    · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                    · exact .inr hd'
          | cons a as1 =>
              cases a with
              | m _ =>
                  by_cases hmem : s.kinds.contains .mem
                  · simp only [hmem, ↓reduceIte, Functor.map, Option.map_eq_some_iff] at h
                    obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                    intro d hd; rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                    · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                    · exact .inr hd'
                  · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at h
                    cases ds with
                    | nil => cases h
                    | cons d0 ds1 =>
                        simp only [Functor.map, Option.map_eq_some_iff] at h
                        obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                        intro d hd; rcases List.mem_cons.1 hd with rfl | hd
                        · exact .inl ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
                        · rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                          · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                          · exact .inr hd'
              | _ =>
                  cases ds with
                  | nil => cases h
                  | cons d0 ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                      intro d hd; rcases List.mem_cons.1 hd with rfl | hd
                      · exact .inl ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
                      · rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                        · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                        · exact .inr hd'
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r _ =>
                  cases ds with
                  | nil => cases h
                  | cons d0 ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                      intro d hd; rcases List.mem_cons.1 hd with rfl | hd
                      · exact .inl ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
                      · rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                        · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                        · exact .inr hd'
              | m _ =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                  intro d hd; rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
                  · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
                  · exact .inr hd'
              | i _ => cases h
        · cases as with
          | nil => cases h
          | cons _ as1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨rest, ds1, as2⟩, hr, h'⟩ := h; cases h'
              intro d hd; rcases ih _ _ _ _ _ hr d hd with ⟨b, hb', hbd⟩ | hd'
              · exact .inl ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
              · exact .inr hd'
  have himp : ∀ (is : List X86.Implicit) (ds : List VReg) (as : List (XArg VReg))
      (out : List (Bound VReg)),
      bindImplicits is ds as = some out → ∀ d ∈ ds, ∃ b ∈ out, d ∈ b.defs := by
    intro is; induction is with
    | nil =>
        intro ds as out h; cases ds <;> cases as <;> simp [bindImplicits] at h
        intro _ hd; cases hd
    | cons imp is ih =>
        intro ds as out h
        unfold bindImplicits at h
        cases hr : imp.role.reads <;> cases hw : imp.role.writes <;> simp only [hr, hw] at h
        · cases h
        · cases ds with
          | nil => cases h
          | cons d0 ds1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨rest, h1, rfl⟩ := h
              intro d hd; rcases List.mem_cons.1 hd with rfl | hd
              · exact ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
              · obtain ⟨b, hb', hbd⟩ := ih _ _ _ h1 d hd; exact ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r _ =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨rest, h1, rfl⟩ := h
                  intro d hd; obtain ⟨b, hb', hbd⟩ := ih _ _ _ h1 d hd
                  exact ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
              | _ => cases h
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r _ =>
                  cases ds with
                  | nil => cases h
                  | cons d0 ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨rest, h1, rfl⟩ := h
                      intro d hd; rcases List.mem_cons.1 hd with rfl | hd
                      · exact ⟨_, List.mem_cons_self, by simp [Bound.defs]⟩
                      · obtain ⟨b, hb', hbd⟩ := ih _ _ _ h1 d hd; exact ⟨b, List.mem_cons_of_mem _ hb', hbd⟩
              | _ => cases h
  simp only [bindRow, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
  obtain ⟨⟨bs1, ds', as'⟩, hs, bs2, hi, rfl⟩ := hb
  intro d hd
  rcases hslots _ _ _ _ _ _ hs d hd with ⟨b, hb1, hbd⟩ | hd'
  · exact ⟨b, List.mem_append_left _ hb1, hbd⟩
  · obtain ⟨b, hb2, hbd⟩ := himp _ _ _ _ hi d hd'
    exact ⟨b, List.mem_append_right _ hb2, hbd⟩

private theorem evalAmode_congr' {ρ σ : Env} {ctx : Word} {am : Amode VReg}
    (h : ∀ u ∈ am.regs, ρ[u]? = σ[u]?) :
    evalAmode ρ ctx am = evalAmode σ ctx am := by
  rw [evalAmode_eq_evalPrefix, evalAmode_eq_evalPrefix]
  congr 1
  apply evalPrefix_congr
  intro r hr
  apply h r
  simp only [Amode.regs, AddrPrefix.uses, List.mem_append] at hr ⊢
  rcases hr with hr | hr
  · left; cases hbase : am.base <;> simp [hbase] at hr ⊢
    rename_i b; cases b <;> simp at hr ⊢; exact hr
  · right; cases hidx : am.index <;> simp [hidx] at hr ⊢; exact hr

private theorem inst_exec_congr {D : List VReg} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} (heq : EnvEq D ρ σ) (hav : ∀ u ∈ i.uses, u ∉ D)
    {ext : ExternSpec.ExternEnv} (hx : i.exec ρ mem ctx ext = some (ρ', mem')) :
    ∃ σ', i.exec σ mem ctx ext = some (σ', mem') ∧ EnvEq D ρ' σ' := by
  have huEq : ∀ u ∈ i.uses, ρ[u]? = σ[u]? := fun u hu => heq u (hav u hu)
  cases i with
  | op o defs args =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨bs, hb, ⟨r1, m1, fl⟩, hex, rfl, rfl⟩ := hx
      obtain ⟨σ', hex', heq', _, _⟩ := execBound_congr_uses heq
        (fun p hp b hb' u hu => by
          simp at hp; subst hp
          exact huEq u (by simpa [Inst.uses, xargsRegs] using bindRow_uses_sub' hb b hb' u hu)) hex
      exact ⟨σ', ⟨bs, hb, (σ', m1, fl), hex', rfl, rfl⟩, heq'⟩
  | fused p pargs c defs cargs =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨pb, hpb, cb, hcb, ⟨r1, m1, fl⟩, hex, rfl, rfl⟩ := hx
      obtain ⟨σ', hex', heq', _, _⟩ := execBound_congr_uses heq
        (fun q hq b hb' u hu => by
          rcases List.mem_cons.1 hq with rfl | hq
          · exact huEq u (by simp only [Inst.uses, xargsRegs, List.mem_append]; exact .inl (bindRow_uses_sub' hpb b hb' u hu))
          · simp at hq; subst hq
            exact huEq u (by simp only [Inst.uses, xargsRegs, List.mem_append]; exact .inr (bindRow_uses_sub' hcb b hb' u hu))) hex
      exact ⟨σ', ⟨pb, hpb, cb, hcb, (σ', m1, fl), hex', rfl, rfl⟩, heq'⟩
  | chain parts =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨bss, hbp, ⟨r1, m1, fl⟩, hex, rfl, rfl⟩ := hx
      have hbpSub : ∀ (ps : List (X86.Op × List VReg × List (XArg VReg))) (bs : List (X86.Op × List (Bound VReg))),
          bindParts ps = some bs →
          ∀ q ∈ bs, ∀ b ∈ q.2, ∀ u ∈ b.uses, u ∈ ps.flatMap fun p => xargsRegs p.2.2 := by
        intro ps; induction ps with
        | nil => intro bs h; simp [bindParts] at h; subst h; intro _ hq; cases hq
        | cons pt pts ih =>
            intro bs h
            simp only [bindParts, List.mapM_cons, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, pure, Option.some.injEq] at h
            obtain ⟨⟨_, b0⟩, ⟨b0', hb0, hpair⟩, bs', hbs', rfl⟩ := h; cases hpair
            intro q hq b hb' u hu
            rcases List.mem_cons.1 hq with rfl | hq
            · exact List.mem_append_left _ (by simpa [xargsRegs] using bindRow_uses_sub' hb0 b hb' u hu)
            · exact List.mem_append_right _ (ih bs' hbs' q hq b hb' u hu)
      obtain ⟨σ', hex', heq', _, _⟩ := execBound_congr_uses heq
        (fun q hq b hb' u hu => huEq u (by simpa [Inst.uses] using hbpSub parts bss hbp q hq b hb' u hu)) hex
      exact ⟨σ', ⟨bss, hbp, (σ', m1, fl), hex', rfl, rfl⟩, heq'⟩
  | move dst src =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨v, hv, rfl, rfl⟩ := hx
      exact ⟨σ.insert dst v, ⟨v, (huEq src (by simp [Inst.uses])).symm.trans hv, rfl, rfl⟩, heq.insert dst v⟩
  | zero x =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨⟨core, fl⟩, hr, rfl, rfl⟩ := hx
      exact ⟨σ.insert x (core.readReg .rax), ⟨(core, fl), hr, rfl, rfl⟩, heq.insert x (core.readReg .rax)⟩
  | vec16 vop dst src1 src2 =>
      have hd : evalAmode σ ctx dst = evalAmode ρ ctx dst :=
        (evalAmode_congr' fun u hu => huEq u (by simp [Inst.uses, hu])).symm
      have hs1 : src1.mapM (evalAmode σ ctx) = src1.mapM (evalAmode ρ ctx) := by
        cases h1 : src1 with
        | none => rfl
        | some a =>
            show (evalAmode σ ctx a).map some = (evalAmode ρ ctx a).map some
            rw [(evalAmode_congr' fun u hu => huEq u (by simp [Inst.uses, h1, hu])).symm]
      have hs2 : src2.mapM (evalAmode σ ctx) = src2.mapM (evalAmode ρ ctx) := by
        cases h2 : src2 with
        | none => rfl
        | some a =>
            show (evalAmode σ ctx a).map some = (evalAmode ρ ctx a).map some
            rw [(evalAmode_congr' fun u hu => huEq u (by simp [Inst.uses, h2, hu])).symm]
      simp only [Inst.exec, hd, hs1, hs2, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨d, hd', s1, hs1', s2, hs2', m', hm', rfl, rfl⟩ := hx
      exact ⟨σ, ⟨d, hd', s1, hs1', s2, hs2', m', hm', rfl, rfl⟩, heq⟩
  | vec _ => simp [Inst.exec] at hx
  | call _ _ _ => simp [Inst.exec] at hx
  | externCall k args rets =>
      have hread : ∀ (xs : List VReg), (∀ u ∈ xs, u ∉ D) → xs.mapM (fun x => σ[x]?) = xs.mapM (fun x => ρ[x]?) := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons x xs ih =>
            intro hxs
            have hx0 : σ[x]? = ρ[x]? := (heq x (hxs x List.mem_cons_self)).symm
            have htl := ih (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
            simp only [List.mapM_cons, hx0, bind] at htl ⊢
            cases ρ[x]? <;> simp [htl]
      have hbpCon : ∀ ps vs (r1 r2 r1' : Env), EnvEq D r1 r2 → Lir.bindParams r1 ps vs = some r1' →
          ∃ r2', Lir.bindParams r2 ps vs = some r2' ∧ EnvEq D r1' r2' := by
        intro ps; induction ps with
        | nil =>
            intro vs r1 r2 r1' hr hb
            cases vs with
            | nil => simp only [Lir.bindParams, Option.some.injEq] at hb; subst hb; exact ⟨r2, rfl, hr⟩
            | cons _ _ => simp [Lir.bindParams] at hb
        | cons p ps ih =>
            intro vs r1 r2 r1' hr hb
            cases vs with
            | nil => simp [Lir.bindParams] at hb
            | cons v vs => exact ih vs (r1.insert p v) (r2.insert p v) r1' (hr.insert p v) hb
      have hrEq := hread args (fun u hu => hav u (by simpa [Inst.uses] using hu))
      simp only [Inst.exec, hrEq, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨op, hop, u, hguard, argVals, hargs, ⟨retVals, m'⟩, hk, ρ1, hbp, rfl, rfl⟩ := hx
      obtain ⟨σ1, hbp2, heq'⟩ := hbpCon rets retVals ρ σ ρ1 heq hbp
      exact ⟨σ1, ⟨op, hop, u, hguard, argVals, hargs, (retVals, m'), hk, σ1, hbp2, rfl, rfl⟩, heq'⟩

private theorem execJcc_congr {D : List VReg} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {p : X86.Op} {pargs : List (XArg VReg)} {defs : List VReg} {c : X86.Condition} {taken : Bool}
    (heq : EnvEq D ρ σ) (hav : ∀ u ∈ (Term.jcc p pargs defs c ⟨0, []⟩ ⟨0, []⟩).uses, u ∉ D)
    (hx : execJcc p pargs defs c ρ mem ctx = some (ρ', mem', taken)) :
    ∃ σ', execJcc p pargs defs c σ mem ctx = some (σ', mem', taken) ∧ EnvEq D ρ' σ' := by
  unfold execJcc at hx ⊢
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
  obtain ⟨bs, hb, ⟨r1, m1, fl⟩, hex, t, ht, rfl, rfl, rfl⟩ := hx
  obtain ⟨σ', hex', heq', _, _⟩ := execBound_congr_uses heq
    (fun q hq b hb' u hu => by
      simp at hq; subst hq
      exact heq u (hav u (by simpa [Term.uses, xargsRegs] using bindRow_uses_sub' hb b hb' u hu))) hex
  exact ⟨σ', ⟨bs, hb, (σ', m1, fl), hex', t, ht, rfl, rfl, rfl⟩, heq'⟩

private theorem symStepScalarU8_uses_defs {L : LayoutU8} {st st' : SymScalarU8} {i : Inst VReg}
    (h : symStepScalarU8 L st i = some st') :
    (∀ u ∈ i.uses, (st.regs.get? u).isSome ∨
        (L.dstRows.isEmpty = false ∧ u ∈ L.dst.uses) ∨
        (L.srcCount ≠ 0 ∧ u ∈ L.src.uses) ∨
        (L.src2Count ≠ 0 ∧ u ∈ L.src2.uses)) ∧
    (∀ u, (st'.regs.get? u).isSome → (st.regs.get? u).isSome ∨ u ∈ i.defs) := by
  have hregsIn : ∀ (am : Amode VReg) (p : AddrPrefix), am.base = p.base → am.index = p.index →
      ∀ u ∈ am.regs, u ∈ p.uses := by
    intro am p hb hi u hu
    simp only [Amode.regs, AddrPrefix.uses, hb, hi, List.mem_append] at hu ⊢
    rcases hu with hu | hu
    · left; cases hpb : p.base <;> simp [hpb] at hu ⊢
      rename_i b; cases b <;> simp at hu ⊢; exact hu
    · right; cases hpi : p.index <;> simp [hpi] at hu ⊢; exact hu
  have hdstNeOfLt : ∀ r, r < L.dstRows.size → L.dstRows.isEmpty = false := by
    intro r hr
    cases hem : L.dstRows.isEmpty with
    | false => rfl
    | true => simp [Array.isEmpty] at hem; rw [hem] at hr; simp at hr
  have hsrU : ∀ am nid st1, symReadMem8 L st am = some (nid, st1) →
      st1.regs = st.regs ∧ ∀ u ∈ am.regs,
        (L.dstRows.isEmpty = false ∧ u ∈ L.dst.uses) ∨
        (L.srcCount ≠ 0 ∧ u ∈ L.src.uses) ∨
        (L.src2Count ≠ 0 ∧ u ∈ L.src2.uses) := by
    intro am nid st1 hsr
    unfold symReadMem8 at hsr
    cases hdl : L.lookupDstLane am with
    | some _ =>
        simp only [hdl, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hsr
        obtain ⟨_, _, _, rfl⟩ := hsr
        obtain ⟨hb, hi, hrLt, _⟩ := lookupDstLaneU8_spec hdl
        exact ⟨rfl, fun u hu => .inl ⟨hdstNeOfLt _ hrLt, hregsIn am L.dst hb hi u hu⟩⟩
    | none =>
        simp only [hdl] at hsr
        cases hsl : L.lookupSrcByte am with
        | some _ =>
            simp only [hsl, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hsr
            obtain ⟨_, _, _, rfl⟩ := hsr
            obtain ⟨hnz, hb, hi, _, _⟩ := lookupSrcByte_spec hsl
            exact ⟨rfl, fun u hu => .inr (.inl ⟨hnz, hregsIn am L.src hb hi u hu⟩)⟩
        | none =>
            simp only [hsl] at hsr
            cases hs2 : L.lookupSrc2Byte am with
            | none => simp [hs2] at hsr
            | some _ =>
                simp only [hs2, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hsr
                obtain ⟨_, _, _, rfl⟩ := hsr
                obtain ⟨hnz, hb, hi, _, _⟩ := lookupSrc2Byte_spec hs2
                exact ⟨rfl, fun u hu => .inr (.inr ⟨hnz, hregsIn am L.src2 hb hi u hu⟩)⟩
  have hregsSet : ∀ (dst : VReg) (nid : Nat) (isU8 : Bool) (u : VReg),
      ((st.regs.set dst nid isU8).get? u).isSome → (st.regs.get? u).isSome ∨ u = dst := by
    intro dst nid isU8 u hu; rw [SymRegsU8.get_set] at hu
    by_cases hdu : u = dst
    · exact .inr hdu
    · simp only [hdu, ↓reduceIte] at hu; exact .inl hu
  cases i with
  | zero dst =>
      simp only [symStepScalarU8, Option.some.injEq] at h; subst h
      exact ⟨fun _ hu => by simp [Inst.uses] at hu, fun u hu => by simpa [Inst.defs] using hregsSet dst _ _ u hu⟩
  | move dst src =>
      simp only [symStepScalarU8, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨nid, isU8⟩, hget, rfl⟩ := h
      exact ⟨fun u hu => by simp [Inst.uses] at hu; subst hu; exact .inl (by simp [hget]),
             fun u hu => by simpa [Inst.defs] using hregsSet dst nid isU8 u hu⟩
  | op o defs args =>
      cases defs with
      | nil =>
          cases args with
          | cons a1 rest =>
              cases rest with
              | cons a2 rest2 =>
                  cases rest2 with
                  | nil =>
                      cases a1 with
                      | m am =>
                          cases a2 with
                          | r src =>
                              simp only [symStepScalarU8] at h; split at h
                              · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                obtain ⟨_, hdl, _, hget, rfl⟩ := h
                                obtain ⟨hb, hi, hrLt, _⟩ := lookupDstLaneU8_spec hdl
                                refine ⟨fun u hu => ?_, fun _ hu => .inl hu⟩
                                simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil,
                                  List.append_nil, XArg.regs, List.mem_append, List.mem_singleton] at hu
                                rcases hu with hu | rfl
                                · exact .inr (.inl ⟨hdstNeOfLt _ hrLt, hregsIn am L.dst hb hi u hu⟩)
                                · exact .inl (by simp [hget])
                              · cases h
                          | i _ =>
                              simp only [symStepScalarU8] at h; split at h
                              · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                obtain ⟨_, hdl, rfl⟩ := h
                                obtain ⟨hb, hi, hrLt, _⟩ := lookupDstLaneU8_spec hdl
                                refine ⟨fun u hu => ?_, fun _ hu => .inl hu⟩
                                simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil,
                                  List.append_nil, XArg.regs] at hu
                                exact .inr (.inl ⟨hdstNeOfLt _ hrLt, hregsIn am L.dst hb hi u hu⟩)
                              · cases h
                          | m _ => simp [symStepScalarU8] at h
                      | _ => simp [symStepScalarU8] at h
                  | cons _ _ => simp [symStepScalarU8] at h
              | nil => simp [symStepScalarU8] at h
          | nil => simp [symStepScalarU8] at h
      | cons dst drest =>
          cases drest with
          | cons _ _ => simp [symStepScalarU8] at h
          | nil =>
              cases args with
              | nil => simp [symStepScalarU8] at h
              | cons a1 rest =>
                  cases rest with
                  | nil =>
                      cases a1 with
                      | r src =>
                          simp only [symStepScalarU8] at h; split at h
                          · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                            obtain ⟨⟨nid, _⟩, hget, rfl⟩ := h
                            exact ⟨fun u hu => by simp [Inst.uses, xargsRegs, XArg.regs] at hu; subst hu; exact .inl (by simp [hget]),
                                   fun u hu => by simpa [Inst.defs] using hregsSet dst nid true u hu⟩
                          · split at h
                            · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                              obtain ⟨⟨nid, isU8⟩, hget, rfl⟩ := h
                              exact ⟨fun u hu => by simp [Inst.uses, xargsRegs, XArg.regs] at hu; subst hu; exact .inl (by simp [hget]),
                                     fun u hu => by simpa [Inst.defs] using hregsSet dst nid isU8 u hu⟩
                            · cases h
                      | i _ =>
                          simp only [symStepScalarU8] at h; split at h
                          · simp only [Option.some.injEq] at h; subst h
                            exact ⟨fun _ hu => by simp [Inst.uses, xargsRegs, XArg.regs] at hu,
                                   fun u hu => by simpa [Inst.defs] using hregsSet dst _ _ u hu⟩
                          · cases h
                      | m am =>
                          simp only [symStepScalarU8] at h; split at h
                          · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                            obtain ⟨⟨nid, st1⟩, hsr, rfl⟩ := h
                            obtain ⟨hr1, hsu⟩ := hsrU am nid st1 hsr
                            refine ⟨fun u hu => ?_, fun u hu => by rw [hr1] at hu; simpa [Inst.defs] using hregsSet dst nid true u hu⟩
                            simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, XArg.regs] at hu
                            exact .inr (hsu u hu)
                          · cases h
                  | cons a2 rest2 =>
                      cases rest2 with
                      | cons _ _ => simp [symStepScalarU8] at h
                      | nil =>
                          cases a1 with
                          | r a =>
                              cases a2 with
                              | r b =>
                                  simp only [symStepScalarU8] at h; split at h
                                  · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                    obtain ⟨_, _, _, hia, _, hib, rfl⟩ := h
                                    refine ⟨fun u hu => ?_, fun u hu => by simpa [Inst.defs] using hregsSet dst _ _ u hu⟩
                                    simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil,
                                      List.append_nil, XArg.regs, List.mem_append, List.mem_singleton] at hu
                                    rcases hu with rfl | rfl
                                    · exact .inl (by simp [hia])
                                    · exact .inl (by simp [hib])
                                  · cases h
                              | i _ =>
                                  simp only [symStepScalarU8] at h; split at h
                                  · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                    obtain ⟨_, _, _, hia, rfl⟩ := h
                                    exact ⟨fun u hu => by simp [Inst.uses, xargsRegs, XArg.regs] at hu; subst hu; exact .inl (by simp [hia]),
                                           fun u hu => by simpa [Inst.defs] using hregsSet dst _ _ u hu⟩
                                  · cases h
                              | m _ => simp [symStepScalarU8] at h
                          | _ => simp [symStepScalarU8] at h
  | fused p pargs c defs cargs =>
      cases pargs with
      | cons a1 r1 =>
          cases a1 with
          | r a =>
              cases r1 with
              | cons a2 r2 =>
                  cases a2 with
                  | r b =>
                      cases r2 with
                      | nil =>
                          cases defs with
                          | cons dst dr =>
                              cases dr with
                              | nil =>
                                  cases cargs with
                                  | nil =>
                                      simp only [symStepScalarU8] at h; split at h
                                      · simp only [bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
                                        obtain ⟨_, hia, _, hib, _, _, rfl⟩ := h
                                        refine ⟨fun u hu => ?_, fun u hu => by simpa [Inst.defs] using hregsSet dst _ _ u hu⟩
                                        simp only [Inst.uses, xargsRegs, List.flatMap_cons, List.flatMap_nil,
                                          List.append_nil, XArg.regs, List.mem_append, List.mem_singleton] at hu
                                        rcases hu with rfl | rfl
                                        · exact .inl (by simp [hia])
                                        · exact .inl (by simp [hib])
                                      · cases h
                                  | cons _ _ => simp [symStepScalarU8] at h
                              | cons _ _ => simp [symStepScalarU8] at h
                          | nil => simp [symStepScalarU8] at h
                      | cons _ _ => simp [symStepScalarU8] at h
                  | _ => simp [symStepScalarU8] at h
              | nil => simp [symStepScalarU8] at h
          | _ => simp [symStepScalarU8] at h
      | nil => simp [symStepScalarU8] at h
  | chain _ | vec16 _ _ _ _ | vec _ | call _ _ _ | externCall _ _ _ => simp [symStepScalarU8] at h

/-- Slow-path congruence: when `validateU8Slice` succeeded and `slice` succeeded on
`(ρ₀, mem₀)`, executing `slice` on `(σ₀, mem₀)` with `EnvEq D ρ₀ σ₀` (and `D` avoiding
active layout prefix uses) produces exact same `mem'` and `EnvEq D ρ' σ'`. -/
private theorem execSeq_slow_congr {L : LayoutU8} {slice vec : List (Inst VReg)}
    {dead D : List VReg} {needsGuard : Bool}
    (hval : validateU8Slice L slice vec dead = some needsGuard)
    (hdstAv : L.dstRows.isEmpty = false → ∀ r ∈ L.dst.uses, r ∉ D)
    (hsrcAv : L.srcCount ≠ 0 → ∀ r ∈ L.src.uses, r ∉ D)
    (hsrc2Av : L.src2Count ≠ 0 → ∀ r ∈ L.src2.uses, r ∉ D)
    {ρ₀ σ₀ ρ' : Env} {mem₀ mem' : Memory} {ctx : Word}
    (heq : EnvEq D ρ₀ σ₀)
    (hex : execSeq ρ₀ mem₀ ctx slice = some (ρ', mem')) :
    ∃ σ', execSeq σ₀ mem₀ ctx slice = some (σ', mem') ∧ EnvEq D ρ' σ' := by
  have hsym : ∃ sc, symExecScalarU8 L slice = some sc := by
    unfold validateU8Slice at hval
    simp only [bind, guard, pure, Option.bind_eq_some_iff] at hval
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sc, hsc, _⟩ := hval
    exact ⟨sc, hsc⟩
  obtain ⟨sc, hsym⟩ := hsym
  have hstep : ∀ (i : Inst VReg) (st st' : SymScalarU8) (ρ σ ρ1 : Env) (mem mem1 : Memory),
      (∀ u, (st.regs.get? u).isSome → ρ[u]? = σ[u]?) →
      EnvEq D ρ σ →
      symStepScalarU8 L st i = some st' →
      Inst.exec ρ mem ctx i = some (ρ1, mem1) →
      ∃ σ1, Inst.exec σ mem ctx i = some (σ1, mem1) ∧
        (∀ u, (st'.regs.get? u).isSome → ρ1[u]? = σ1[u]?) ∧
        EnvEq D ρ1 σ1 := by
    intro i st st' ρ σ ρ1 mem mem1 hregs henv hst hex1
    obtain ⟨huses, hdefs⟩ := symStepScalarU8_uses_defs hst
    have huseEq : ∀ u ∈ i.uses, ρ[u]? = σ[u]? := fun u hu => by
      rcases huses u hu with h1 | ⟨hne, h2⟩ | ⟨hnz, h3⟩ | ⟨hnz2, h4⟩
      · exact hregs u h1
      · exact henv u (hdstAv hne u h2)
      · exact henv u (hsrcAv hnz u h3)
      · exact henv u (hsrc2Av hnz2 u h4)
    cases i with
    | zero dst =>
        rw [exec_zero] at hex1; cases hex1
        refine ⟨σ.insert dst 0, exec_zero σ mem ctx dst, fun u hu => ?_, henv.insert dst 0⟩
        rcases hdefs u hu with h1 | h2
        · by_cases he : dst = u
          · subst he; simp
          · rw [env_insert_ne he, env_insert_ne he]; exact hregs u h1
        · simp only [Inst.defs, List.mem_singleton] at h2; subst h2; simp
    | move dst src =>
        have hsrc : ρ[src]? = σ[src]? := huseEq src (by simp [Inst.uses])
        cases hw : ρ[src]? with
        | none => simp [Inst.exec, hw] at hex1
        | some w =>
            rw [exec_move hw] at hex1; cases hex1
            refine ⟨σ.insert dst w, exec_move (hsrc.symm.trans hw), fun u hu => ?_, henv.insert dst w⟩
            rcases hdefs u hu with h1 | h2
            · by_cases he : dst = u
              · subst he; simp
              · rw [env_insert_ne he, env_insert_ne he]; exact hregs u h1
            · simp only [Inst.defs, List.mem_singleton] at h2; subst h2; simp
    | op o defs args =>
        simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex1
        obtain ⟨bs, hbs, ⟨_, _, fl⟩, hexB, rfl, rfl⟩ := hex1
        obtain ⟨σ1, hexB', henv', hpres, hdefEq⟩ := execBound_congr_uses henv
          (fun p hp b hb u hu => by
            simp only [List.mem_singleton] at hp; subst hp
            exact huseEq u (by simpa [Inst.uses, xargsRegs] using bindRow_uses_sub' hbs b hb u hu)) hexB
        refine ⟨σ1, by simp [Inst.exec, hbs, hexB'], fun u hu => ?_, henv'⟩
        rcases hdefs u hu with h1 | h2
        · exact hpres u (hregs u h1)
        · exact hdefEq u ⟨(o, bs), List.mem_cons_self, bindRow_defs_mem hbs u (by simpa [Inst.defs] using h2)⟩
    | fused p pargs c defs cargs =>
        simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hex1
        obtain ⟨pb, hpb, cb, hcb, ⟨_, _, fl⟩, hexB, rfl, rfl⟩ := hex1
        obtain ⟨σ1, hexB', henv', hpres, hdefEq⟩ := execBound_congr_uses henv
          (fun q hq b hb u hu => by
            rcases List.mem_cons.1 hq with rfl | hq
            · exact huseEq u (by simp only [Inst.uses, xargsRegs, List.mem_append]; exact .inl (bindRow_uses_sub' hpb b hb u hu))
            · simp only [List.mem_singleton] at hq; subst hq
              exact huseEq u (by simp only [Inst.uses, xargsRegs, List.mem_append]; exact .inr (bindRow_uses_sub' hcb b hb u hu))) hexB
        refine ⟨σ1, by simp [Inst.exec, hpb, hcb, hexB'], fun u hu => ?_, henv'⟩
        rcases hdefs u hu with h1 | h2
        · exact hpres u (hregs u h1)
        · exact hdefEq u ⟨(c, cb), List.mem_cons_of_mem _ List.mem_cons_self,
            bindRow_defs_mem hcb u (by simpa [Inst.defs] using h2)⟩
    | chain _ | vec16 _ _ _ _ | vec _ | call _ _ _ | externCall _ _ _ => simp [symStepScalarU8] at hst
  have hfold : ∀ (is : List (Inst VReg)) (st st' : SymScalarU8) (ρ σ ρ'' : Env) (mem mem'' : Memory),
      (∀ u, (st.regs.get? u).isSome → ρ[u]? = σ[u]?) →
      EnvEq D ρ σ →
      is.foldlM (symStepScalarU8 L) st = some st' →
      execSeq ρ mem ctx is = some (ρ'', mem'') →
      ∃ σ'', execSeq σ mem ctx is = some (σ'', mem'') ∧ EnvEq D ρ'' σ'' := by
    intro is; induction is with
    | nil =>
        intro _ _ ρ σ ρ'' mem mem'' _ henv _ he
        simp only [execSeq, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he; exact ⟨σ, rfl, henv⟩
    | cons x xs ih =>
        intro st st' ρ σ ρ'' mem mem'' hregs henv hs he
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hs
        obtain ⟨stm, hm, hrest⟩ := hs
        simp only [execSeq, bind, Option.bind_eq_some_iff] at he
        obtain ⟨⟨ρ1, m1⟩, hex1, hexRest⟩ := he
        obtain ⟨σ1, hexσ1, hregs1, henv1⟩ := hstep x st stm ρ σ ρ1 mem m1 hregs henv hm hex1
        obtain ⟨σ'', hexσRest, henv''⟩ := ih stm st' ρ1 σ1 ρ'' m1 mem'' hregs1 henv1 hrest hexRest
        exact ⟨σ'', by simp [execSeq, hexσ1, hexσRest], henv''⟩
  unfold symExecScalarU8 at hsym
  exact hfold slice _ sc ρ₀ σ₀ ρ' mem₀ mem' (fun _ h => by cases h) heq hsym hex

/-! ### 5.2 `shiftLabel`, `mapTerm`, `findBlockPlanU8_spec`, and `FuncOptU8` invariants -/

private theorem shiftLabel_zero (l0 : Label) : shiftLabel l0 0 = 0 := by
  simp [shiftLabel]

private theorem shiftLabel_le_iff (l0 t k : Label) :
    decide (shiftLabel l0 t ≤ shiftLabel l0 k) = decide (t ≤ k) := by
  unfold shiftLabel
  by_cases ht : t ≤ l0 <;> by_cases hk : k ≤ l0
  · simp only [ht, hk, ↓reduceIte]
  · simp only [ht, hk, ↓reduceIte]
    have hlt : t < k := Nat.lt_of_le_of_lt ht (Nat.lt_of_not_le hk)
    have h1 : t ≤ k + 3 := Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_add_right k 3)
    have h2 : t ≤ k := Nat.le_of_lt hlt
    simp [h1, h2]
  · simp only [ht, hk, ↓reduceIte]
    have hlt : k < t := Nat.lt_of_le_of_lt hk (Nat.lt_of_not_le ht)
    have h1 : ¬ t + 3 ≤ k := Nat.not_le_of_gt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right t 3))
    have h2 : ¬ t ≤ k := Nat.not_le_of_gt hlt
    simp [h1, h2]
  · simp only [ht, hk, ↓reduceIte]
    by_cases htk : t ≤ k
    · have h1 : t + 3 ≤ k + 3 := Nat.add_le_add_right htk 3
      simp [htk, h1]
    · have h1 : ¬ t + 3 ≤ k + 3 := fun h => htk (Nat.le_of_add_le_add_right h)
      simp [htk, h1]

private theorem shiftLabel_le_join_iff (l0 t : Label) :
    decide (shiftLabel l0 t ≤ l0 + 3) = decide (t ≤ l0) := by
  unfold shiftLabel
  by_cases ht : t ≤ l0
  · simp only [ht, ↓reduceIte]
    have h1 : t ≤ l0 + 3 := Nat.le_trans ht (Nat.le_add_right l0 3)
    simp [h1]
  · simp only [ht, ↓reduceIte]
    have h1 : ¬ t + 3 ≤ l0 + 3 := fun h => ht (Nat.le_of_add_le_add_right h)
    simp [h1]

private theorem mapTerm_id (t : Term VReg) : mapTerm id t = t := by
  cases t <;> rfl

private theorem validateU8Slice_props {L : LayoutU8} {slice vec : List (Inst VReg)}
    {dead : List VReg} {needsGuard : Bool}
    (h : validateU8Slice L slice vec dead = some needsGuard) :
    L.ok = true ∧ L.dstRows.isEmpty = false ∧ (needsGuard = true → L.srcCount ≠ 0) := by
  unfold validateU8Slice at h
  simp only [bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, hok, _, hne, _, _, _, _, _, _, _, _, _, _, _, _, sc, _, vc, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, hng⟩ := h
  refine ⟨by cases hk : L.ok <;> simp [hk] at hok ⊢,
          by cases he : L.dstRows.isEmpty <;> simp [he] at hne ⊢, ?_⟩
  intro htr h0; rw [htr] at hng; simp [h0] at hng

private theorem validateEq16Slice_props {L : LayoutU8} {slice vec : List (Inst VReg)}
    {dead : List VReg}
    (h : validateEq16Slice L slice vec dead = true) :
    L.ok = true ∧ L.dstRows.isEmpty = true ∧ L.srcCount = 16 ∧ L.src2Count = 16 := by
  unfold validateEq16Slice at h
  by_cases hc : (!L.ok || !L.dstRows.isEmpty) = true
  · simp [hc] at h
  · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
    obtain ⟨hok, hem⟩ := hc
    obtain ⟨hs1, hs2, _, _⟩ := LayoutU8.ok_eq16_props hok hem
    exact ⟨hok, hem, hs1, hs2⟩

private theorem findBlockPlanU8_spec {b : Block VReg} {nxt nxt' : VReg} {sp : PlanU8}
    (h : findBlockPlanU8 b nxt = some (sp, nxt')) :
    b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx ∧
    16 ≤ sp.slice.length ∧
    ((validateU8Slice sp.layout sp.slice sp.vec sp.dead = some sp.needsGuard ∧ sp.layout.dstRows.isEmpty = false) ∨
     (sp.needsGuard = false ∧ validateEq16Slice sp.layout sp.slice sp.vec sp.dead = true ∧
      sp.layout.dstRows.isEmpty = true ∧ sp.layout.srcCount = 16 ∧ sp.layout.src2Count = 16)) := by
  unfold findBlockPlanU8 at h
  obtain ⟨_, ⟨rawStart, rawRun⟩, _, _, hsome, _⟩ := List.findSome?_eq_some_iff.1 h
  dsimp only at hsome
  by_cases hlt : (trimRunToMem8 rawStart rawRun).2.length < 16
  · simp [hlt] at hsome
  · simp only [hlt, ↓reduceIte] at hsome
    split at hsome
    · rename_i p hmem
      simp only [Option.some.injEq] at hsome; subst hsome
      simp only [bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at hmem
      obtain ⟨L, _, ⟨vec, usedTmps⟩, _, needsGuard, hval, _, _, _, hbeq, hpair⟩ := hmem
      cases hpair
      have hne := (validateU8Slice_props hval).2.1
      exact ⟨by simpa [beq_iff_eq] using hbeq, by dsimp only; omega, .inl ⟨hval, hne⟩⟩
    · simp only [bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at hsome
      obtain ⟨⟨L, res, cond⟩, _, _, hveq, _, _, _, hbeq, hpair⟩ := hsome
      cases hpair
      have hvalEq : validateEq16Slice L (trimRunToMem8 rawStart rawRun).2
          (eq16VecSeq L nxt res cond) (nxt :: (sliceDefs (trimRunToMem8 rawStart rawRun).2).filter (· != res)) = true := by
        cases hv : validateEq16Slice L (trimRunToMem8 rawStart rawRun).2
            (eq16VecSeq L nxt res cond) (nxt :: (sliceDefs (trimRunToMem8 rawStart rawRun).2).filter (· != res)) <;>
          simp [hv] at hveq ⊢
      obtain ⟨_, hem, hs1, hs2⟩ := validateEq16Slice_props hvalEq
      exact ⟨by simpa [beq_iff_eq] using hbeq, by dsimp only; omega, .inr ⟨rfl, hvalEq, hem, hs1, hs2⟩⟩

private theorem foldl_plans_spec (bs : List (Block VReg)) (nxt0 : VReg)
    (acc0 : List (Block VReg × Option PlanU8)) :
    let step : VReg × List (Block VReg × Option PlanU8) → Block VReg →
        VReg × List (Block VReg × Option PlanU8) := fun (nxt, acc) b =>
      match findBlockPlanU8 b nxt with
      | some (sp, nxt') => (nxt', (b, some sp) :: acc)
      | none => (nxt, (b, none) :: acc)
    let res := (bs.foldl (init := (nxt0, acc0)) step).2.reverse
    res.length = acc0.length + bs.length ∧
    (∀ i < acc0.length, res[i]? = acc0.reverse[i]?) ∧
    (∀ i (hi : i < bs.length), ∃ sp?, res[acc0.length + i]? = some (bs[i]'hi, sp?) ∧
      ∀ sp, sp? = some sp → ∃ nxt nxt', findBlockPlanU8 (bs[i]'hi) nxt = some (sp, nxt')) := by
  induction bs generalizing nxt0 acc0 with
  | nil =>
      refine ⟨by simp, fun i _ => rfl, fun i hi => by cases hi⟩
  | cons b bs ih =>
      dsimp only [List.foldl_cons]
      cases hfp : findBlockPlanU8 b nxt0 with
      | none =>
          obtain ⟨hlen, hpre, hpost⟩ := ih nxt0 ((b, none) :: acc0)
          refine ⟨by simp [hlen]; omega, ?_, ?_⟩
          · intro i hi
            have h1 := hpre i (by simp; omega)
            rw [h1, List.reverse_cons, List.getElem?_append_left (by simp [hi])]
          · intro i hi
            cases i with
            | zero =>
                refine ⟨none, ?_, fun _ hc => by cases hc⟩
                have h1 := hpre acc0.length (by simp)
                rw [Nat.add_zero, h1, List.reverse_cons, List.getElem?_append_right (by simp),
                    List.length_reverse, Nat.sub_self]; rfl
            | succ i' =>
                obtain ⟨sp?, hget, hsp⟩ := hpost i' (by simpa using hi)
                have hidx : acc0.length + (i' + 1) = ((b, none) :: acc0).length + i' := by simp; omega
                exact ⟨sp?, hidx ▸ hget, hsp⟩
      | some p =>
          rcases p with ⟨sp0, nxt1⟩
          obtain ⟨hlen, hpre, hpost⟩ := ih nxt1 ((b, some sp0) :: acc0)
          refine ⟨by simp [hlen]; omega, ?_, ?_⟩
          · intro i hi
            have h1 := hpre i (by simp; omega)
            rw [h1, List.reverse_cons, List.getElem?_append_left (by simp [hi])]
          · intro i hi
            cases i with
            | zero =>
                refine ⟨some sp0, ?_, fun sp hsp => ?_⟩
                · have h1 := hpre acc0.length (by simp)
                  rw [Nat.add_zero, h1, List.reverse_cons, List.getElem?_append_right (by simp),
                      List.length_reverse, Nat.sub_self]; rfl
                · injection hsp with hsp; subst hsp; exact ⟨nxt0, nxt1, hfp⟩
            | succ i' =>
                obtain ⟨sp?, hget, hsp⟩ := hpost i' (by simpa using hi)
                have hidx : acc0.length + (i' + 1) = ((b, some sp0) :: acc0).length + i' := by simp; omega
                exact ⟨sp?, hidx ▸ hget, hsp⟩

private theorem flatMap_split_at {α : Type} (n l0 : Nat) (hl0 : l0 < n)
    (g : Nat → List α) (a b c d : α)
    (hAt : g l0 = [a, b, c, d])
    (hOther : ∀ i < n, i ≠ l0 → ∃ x, g i = [x]) :
    let out := (List.range n).flatMap g
    out[l0]? = some a ∧
    out[l0 + 1]? = some b ∧
    out[l0 + 2]? = some c ∧
    out[l0 + 3]? = some d ∧
    (∀ i < l0, ∀ x, g i = [x] → out[i]? = some x) ∧
    (∀ i, l0 < i → i < n → ∀ x, g i = [x] → out[i + 3]? = some x) := by
  intro out
  have hrange : List.range n = List.range l0 ++ [l0] ++ (List.range (n - l0 - 1)).map (· + (l0 + 1)) := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · rw [List.getElem?_range hi, List.append_assoc]
      by_cases hi1 : i < l0
      · rw [List.getElem?_append_left (by simp [hi1]), List.getElem?_range hi1]
      · rw [List.getElem?_append_right (by simp; omega), List.length_range]
        by_cases hi2 : i = l0
        · subst hi2; simp only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero]
        · have hpos : i - l0 = (i - l0 - 1) + 1 := by omega
          rw [hpos]
          simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_map,
            List.getElem?_range (show i - l0 - 1 < n - l0 - 1 by omega), Option.map_some, Option.some.injEq]
          omega
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have hsingleLen : ∀ (xs : List Nat), (∀ i ∈ xs, i < n ∧ i ≠ l0) →
      (xs.flatMap g).length = xs.length := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons y ys ih =>
        intro h
        obtain ⟨hy1, hy2⟩ := h y List.mem_cons_self
        obtain ⟨x, hx⟩ := hOther y hy1 hy2
        simp [List.flatMap_cons, hx, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
  have hsingleGet : ∀ (xs : List Nat), (∀ i ∈ xs, i < n ∧ i ≠ l0) →
      ∀ (k : Nat) (hk : k < xs.length) (x : α), g (xs[k]'hk) = [x] →
      (xs.flatMap g)[k]? = some x := by
    intro xs; induction xs with
    | nil => intro _ k hk; cases hk
    | cons y ys ih =>
        intro h k hk x hx
        obtain ⟨hy1, hy2⟩ := h y List.mem_cons_self
        obtain ⟨x0, hx0⟩ := hOther y hy1 hy2
        cases k with
        | zero =>
            simp only [List.getElem_cons_zero] at hx
            rw [hx] at hx0; cases hx0
            simp [List.flatMap_cons, hx]
        | succ k' =>
            simp only [List.getElem_cons_succ] at hx
            simp only [List.flatMap_cons, hx0, List.singleton_append, List.getElem?_cons_succ]
            exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) k' (by simpa using hk) x hx
  have hpreLen : ((List.range l0).flatMap g).length = l0 := by
    rw [hsingleLen (List.range l0) (fun i hi => by simp only [List.mem_range] at hi; exact ⟨by omega, by omega⟩),
        List.length_range]
  have houtEq : out = (List.range l0).flatMap g ++ [a, b, c, d] ++
      ((List.range (n - l0 - 1)).map (· + (l0 + 1))).flatMap g := by
    show (List.range n).flatMap g = _
    rw [hrange, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hAt]
  rw [houtEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hpreLen, Nat.sub_self]; rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hpreLen, show l0 + 1 - l0 = 1 by omega]; rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hpreLen, show l0 + 2 - l0 = 2 by omega]; rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hpreLen, show l0 + 3 - l0 = 3 by omega]; rfl
  · intro i hi x hx
    rw [List.append_assoc, List.getElem?_append_left (by omega)]
    exact hsingleGet (List.range l0)
      (fun j hj => by simp only [List.mem_range] at hj; exact ⟨by omega, by omega⟩)
      i (by simpa using hi) x (by simpa using hx)
  · intro i hgt hlt x hx
    have hlen4 : ((List.range l0).flatMap g ++ [a, b, c, d]).length = l0 + 4 := by
      simp [hpreLen]
    rw [List.getElem?_append_right (by omega), hlen4]
    have hidx : i + 3 - (l0 + 4) = i - (l0 + 1) := by omega
    rw [hidx]
    have hmem : ∀ j ∈ (List.range (n - l0 - 1)).map (· + (l0 + 1)), j < n ∧ j ≠ l0 := by
      intro j hj; simp only [List.mem_map, List.mem_range] at hj
      obtain ⟨k, hk, rfl⟩ := hj; exact ⟨by omega, by omega⟩
    have hlt' : i - (l0 + 1) < ((List.range (n - l0 - 1)).map (· + (l0 + 1))).length := by
      simp; omega
    exact hsingleGet _ hmem (i - (l0 + 1)) hlt' x (by
      have heq : ((List.range (n - l0 - 1)).map (· + (l0 + 1)))[i - (l0 + 1)]'hlt' = i := by
        simp; omega
      rwa [heq])

/-- Validation witness for an unguarded `PlanU8` (either memory-writing SLP or read-only `bytesEq16`). -/
private def NoGuardValU8 (sp : PlanU8) : Prop :=
  (validateU8Slice sp.layout sp.slice sp.vec sp.dead = some false ∧ sp.layout.dstRows.isEmpty = false) ∨
  (validateEq16Slice sp.layout sp.slice sp.vec sp.dead = true ∧
   sp.layout.dstRows.isEmpty = true ∧ sp.layout.srcCount = 16 ∧ sp.layout.src2Count = 16)

/-- Per-block proof witness for `RegSimdU8.optFunc`. -/
private inductive BlockOptU8 (dead : List VReg) (remap : Label → Label)
    (f' : Func VReg) (l : Label) (b : Block VReg) : Prop where
  | same (b' : Block VReg)
      (hb' : f'.blocks[remap l]? = some b')
      (hpar : b'.params = b.params)
      (hbody : b'.body = b.body)
      (hterm : b'.term = mapTerm remap b.term)
      (havB : ∀ i ∈ b.body.toList, ∀ u ∈ i.uses, u ∉ dead)
      (havT : ∀ u ∈ b.term.uses, u ∉ dead)
      (havE : ∀ u ∈ b.term.edgeUses, u ∉ dead)
  | noGuard (b' : Block VReg) (sp : PlanU8)
      (hb' : f'.blocks[remap l]? = some b')
      (hpar : b'.params = b.params)
      (hterm : b'.term = mapTerm remap b.term)
      (hbody1 : b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx)
      (hbody2 : b'.body.toList = sp.pfx ++ sp.vec ++ sp.sfx)
      (hlen : 16 ≤ sp.slice.length)
      (hval : NoGuardValU8 sp)
      (hdeadSub : ∀ d ∈ sp.dead, d ∈ dead)
      (havP : ∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead)
      (havD : sp.layout.dstRows.isEmpty = false → ∀ r ∈ sp.layout.dst.uses, r ∉ dead)
      (havSr : sp.layout.srcCount ≠ 0 → ∀ r ∈ sp.layout.src.uses, r ∉ dead)
      (havSr2 : sp.layout.src2Count ≠ 0 → ∀ r ∈ sp.layout.src2.uses, r ∉ dead)
      (havS : ∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead)
      (havT : ∀ u ∈ b.term.uses, u ∉ dead)
      (havE : ∀ u ∈ b.term.edgeUses, u ∉ dead)
  | guarded (sp : PlanU8) (t1 t2 t3 : VReg) (bGuard bFast bSlow bJoin : Block VReg)
      (hremapSelf : remap l = l)
      (hremapJoin : ∀ t, decide (remap t ≤ l + 3) = decide (t ≤ l))
      (hbG : f'.blocks[l]? = some bGuard)
      (hbF : f'.blocks[l + 1]? = some bFast)
      (hbS : f'.blocks[l + 2]? = some bSlow)
      (hbJ : f'.blocks[l + 3]? = some bJoin)
      (hparG : bGuard.params = b.params)
      (hparF : bFast.params = [])
      (hparS : bSlow.params = [])
      (hparJ : bJoin.params = [])
      (hbody1 : b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx)
      (hbodyG : bGuard.body.toList = sp.pfx ++ guardInstsU8 sp.layout t1 t2 t3)
      (hbodyF : bFast.body.toList = sp.vec)
      (hbodyS : bSlow.body.toList = sp.slice)
      (hbodyJ : bJoin.body.toList = sp.sfx)
      (htermG : bGuard.term = guardTermU8 sp.layout t3 (l + 1) (l + 2))
      (htermF : bFast.term = .jmp { target := l + 3 })
      (htermS : bSlow.term = .jmp { target := l + 3 })
      (htermJ : bJoin.term = mapTerm remap b.term)
      (hlen : 16 ≤ sp.slice.length)
      (hval : validateU8Slice sp.layout sp.slice sp.vec sp.dead = some true)
      (hdeadSub : ∀ d ∈ sp.dead, d ∈ dead)
      (ht1 : t1 ∈ dead) (ht2 : t2 ∈ dead) (ht3 : t3 ∈ dead)
      (ht12 : t1 ≠ t2) (ht13 : t1 ≠ t3) (ht23 : t2 ≠ t3)
      (havP : ∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead)
      (havD : sp.layout.dstRows.isEmpty = false → ∀ r ∈ sp.layout.dst.uses, r ∉ dead)
      (havSr : sp.layout.srcCount ≠ 0 → ∀ r ∈ sp.layout.src.uses, r ∉ dead)
      (havSr2 : sp.layout.src2Count ≠ 0 → ∀ r ∈ sp.layout.src2.uses, r ∉ dead)
      (havS : ∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead)
      (havT : ∀ u ∈ b.term.uses, u ∉ dead)
      (havE : ∀ u ∈ b.term.edgeUses, u ∉ dead)

private inductive FuncOptU8 (f f' : Func VReg) : Prop where
  | same (h : f' = f)
  | opt (hpar : f'.params = f.params) (hres : f'.results = f.results) (hconv : f'.conv = f.conv)
        (hnoVec : funcHasVec f = false) (hnonEmpty : 0 < f.blocks.size)
        (dead : List VReg) (remap : Label → Label)
        (hzero : remap 0 = 0)
        (hmono : ∀ t k, decide (remap t ≤ remap k) = decide (t ≤ k))
        (hblocks : ∀ (l : Label) (b : Block VReg), f.blocks[l]? = some b → BlockOptU8 dead remap f' l b)

private theorem planAvoidsU8_none {dead : List VReg} {b : Block VReg}
    (h : planAvoidsU8 dead (b, none) = true) :
    (∀ i ∈ b.body.toList, ∀ u ∈ i.uses, u ∉ dead) ∧
    (∀ u ∈ b.term.uses, u ∉ dead) ∧
    (∀ u ∈ b.term.edgeUses, u ∉ dead) := by
  simp only [planAvoidsU8, blockAvoids, instsAvoid, termAvoids, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true', List.mem_append] at h
  exact ⟨fun i hi u hu => by simpa [List.contains_iff_mem] using h.1 i hi u hu,
         fun u hu => by simpa [List.contains_iff_mem] using h.2 u (.inl hu),
         fun u hu => by simpa [List.contains_iff_mem] using h.2 u (.inr hu)⟩

private theorem planAvoidsU8_some {dead : List VReg} {b : Block VReg} {sp : PlanU8}
    (h : planAvoidsU8 dead (b, some sp) = true) :
    (∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead) ∧
    (sp.layout.dstRows.isEmpty = false → ∀ r ∈ sp.layout.dst.uses, r ∉ dead) ∧
    (sp.layout.srcCount ≠ 0 → ∀ r ∈ sp.layout.src.uses, r ∉ dead) ∧
    (sp.layout.src2Count ≠ 0 → ∀ r ∈ sp.layout.src2.uses, r ∉ dead) ∧
    (∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead) ∧
    (∀ u ∈ b.term.uses, u ∉ dead) ∧
    (∀ u ∈ b.term.edgeUses, u ∉ dead) := by
  simp only [planAvoidsU8, instsAvoid, termAvoids, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, List.all_eq_true, Bool.not_eq_true', List.mem_append] at h
  refine ⟨fun i hi u hu => by simpa [List.contains_iff_mem] using h.1.1.1.1.1 i hi u hu,
          fun hne r hr => by
            rcases h.1.1.1.1.2 with hem | hd
            · rw [hem] at hne; cases hne
            · simpa [List.contains_iff_mem] using hd r hr,
          fun hnz r hr => by
            rcases h.1.1.1.2 with h0 | hsr
            · exact absurd h0 hnz
            · simpa [List.contains_iff_mem] using hsr r hr,
          fun hnz2 r hr => by
            rcases h.1.1.2 with h0 | hsr2
            · exact absurd h0 hnz2
            · simpa [List.contains_iff_mem] using hsr2 r hr,
          fun i hi u hu => by simpa [List.contains_iff_mem] using h.1.2 i hi u hu,
          fun u hu => by simpa [List.contains_iff_mem] using h.2 u (.inl hu),
          fun u hu => by simpa [List.contains_iff_mem] using h.2 u (.inr hu)⟩

private theorem funcOptU8_of_optFunc (f : Func VReg) : FuncOptU8 f (optFunc f) := by
  unfold optFunc
  by_cases hpre : funcHasVec f || !hasCandidate f
  · simp only [hpre, ↓reduceIte]; exact .same rfl
  · simp only [hpre, Bool.false_eq_true, ↓reduceIte]
    have hnoVec : funcHasVec f = false := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hpre
      cases hv : funcHasVec f <;> simp_all
    have hnonEmpty : 0 < f.blocks.size := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hpre
      have hc : hasCandidate f = true := by cases h : hasCandidate f <;> simp_all
      unfold hasCandidate at hc
      obtain ⟨b, hb, _⟩ := List.any_eq_true.1 hc
      have hne : f.blocks.toList ≠ [] := fun h => by rw [h] at hb; cases hb
      have : 0 < f.blocks.toList.length := by
        cases hbl : f.blocks.toList with
        | nil => exact absurd hbl hne
        | cons _ _ => simp
      simpa using this
    let maxV := maxVRegFunc f
    let t1 : VReg := maxV + 1
    let t2 : VReg := maxV + 2
    let t3 : VReg := maxV + 3
    let stepFn : VReg × List (Block VReg × Option PlanU8) → Block VReg →
        VReg × List (Block VReg × Option PlanU8) := fun (nxt, acc) b =>
      match findBlockPlanU8 b nxt with
      | some (sp, nxt') => (nxt', (b, some sp) :: acc)
      | none => (nxt, (b, none) :: acc)
    let foldRes := f.blocks.toList.foldl (init := (maxV + 4, [])) stepFn
    let plans := foldRes.2.reverse
    have hfoldSpec := foldl_plans_spec f.blocks.toList (maxV + 4) []
    have hplansLen : plans.length = f.blocks.size := by simpa [plans, foldRes, stepFn] using hfoldSpec.1
    have hplansGet : ∀ (i : Nat) (b : Block VReg), f.blocks[i]? = some b →
        ∃ sp?, plans[i]? = some (b, sp?) ∧
          (∀ sp, sp? = some sp → ∃ nxt nxt', findBlockPlanU8 b nxt = some (sp, nxt')) := by
      intro i b hb
      have hi : i < f.blocks.size := (Array.getElem?_eq_some_iff.1 hb).1
      have hbEq : f.blocks[i]'hi = b := (Array.getElem?_eq_some_iff.1 hb).2
      have hiL : i < f.blocks.toList.length := by simpa using hi
      obtain ⟨sp?, hget, hsp⟩ := hfoldSpec.2.2 i hiL
      have hblEq : f.blocks.toList[i]'hiL = b := by simpa using hbEq
      rw [hblEq] at hget hsp
      exact ⟨sp?, by simpa [plans, foldRes, stepFn] using hget, hsp⟩
    by_cases hallNone : plans.all (fun p => p.2.isNone)
    · change FuncOptU8 f (if plans.all (fun p => p.2.isNone) then f else _)
      simp only [hallNone, ↓reduceIte]; exact .same rfl
    · change FuncOptU8 f (if plans.all (fun p => p.2.isNone) then f else _)
      simp only [hallNone, Bool.false_eq_true, ↓reduceIte]
      let guardIdx? : Option Nat :=
        plans.findIdx? fun p => match p.2 with | some sp => sp.needsGuard | none => false
      let effPlans := (List.range plans.length).map fun i =>
        match plans[i]? with
        | none => (({ params := [], body := #[], term := .trap } : Block VReg), none)
        | some (b, none) => (b, none)
        | some (b, some sp) =>
            if sp.needsGuard then
              if guardIdx? == some i then (b, some sp) else (b, none)
            else (b, some sp)
      let deadBase := effPlans.flatMap fun p => match p.2 with | some sp => sp.dead | none => []
      let dead := match guardIdx? with | some _ => t1 :: t2 :: t3 :: deadBase | none => deadBase
      change FuncOptU8 f (if !effPlans.all (planAvoidsU8 dead) then f else
        match guardIdx? with
        | none => { f with blocks := (effPlans.map (applyNoGuardU8 id)).toArray }
        | some l0 =>
            let remap := shiftLabel l0
            let newBlocks : List (Block VReg) :=
              (List.range effPlans.length).flatMap fun i =>
                match effPlans[i]? with
                | none => []
                | some (b, some sp) =>
                    if i == l0 && sp.needsGuard then
                      [ { params := b.params, body := (sp.pfx ++ guardInstsU8 sp.layout t1 t2 t3).toArray,
                          term := guardTermU8 sp.layout t3 (l0 + 1) (l0 + 2), cold := b.cold },
                        { params := [], body := sp.vec.toArray,
                          term := .jmp { target := l0 + 3 }, cold := b.cold },
                        { params := [], body := sp.slice.toArray,
                          term := .jmp { target := l0 + 3 }, cold := true },
                        { params := [], body := sp.sfx.toArray,
                          term := mapTerm remap b.term, cold := b.cold } ]
                    else [applyNoGuardU8 remap (b, some sp)]
                | some (b, none) => [applyNoGuardU8 remap (b, none)]
            { f with blocks := newBlocks.toArray })
      by_cases hav : effPlans.all (planAvoidsU8 dead)
      · simp only [hav, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have heffLen : effPlans.length = f.blocks.size := by simp [effPlans, hplansLen]
        have heffGet : ∀ (i : Nat) (b : Block VReg) (sp? : Option PlanU8),
            f.blocks[i]? = some b → plans[i]? = some (b, sp?) →
            effPlans[i]? = some (b, match sp? with
              | none => none
              | some sp => if sp.needsGuard then (if guardIdx? == some i then some sp else none) else some sp) := by
          intro i b sp? hb hpi
          have hilt : i < plans.length := by rw [hplansLen]; exact (Array.getElem?_eq_some_iff.1 hb).1
          simp only [effPlans, List.getElem?_map, List.getElem?_range hilt, hpi, Option.map_some, Option.some.injEq]
          cases sp? with
          | none => rfl
          | some sp => by_cases hng : sp.needsGuard <;> by_cases hg : (guardIdx? == some i) <;> simp [hng, hg]
        have hpaOf : ∀ (i : Nat) (b : Block VReg) (sp? : Option PlanU8),
            effPlans[i]? = some (b, sp?) → planAvoidsU8 dead (b, sp?) = true := fun _ b sp? hget =>
          List.all_eq_true.1 hav (b, sp?) (List.mem_of_getElem? hget)
        have hdeadMem : ∀ (i : Nat) (b : Block VReg) (sp : PlanU8),
            effPlans[i]? = some (b, some sp) → ∀ d ∈ sp.dead, d ∈ dead := by
          intro i b sp hget d hd
          have hdb : d ∈ deadBase := List.mem_flatMap.2 ⟨(b, some sp), List.mem_of_getElem? hget, hd⟩
          dsimp only [dead]
          cases guardIdx? with
          | none => exact hdb
          | some _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hdb))
        cases hgi : guardIdx? with
        | none =>
            refine .opt rfl rfl rfl hnoVec hnonEmpty dead id rfl (fun _ _ => rfl) fun l b hb => ?_
            obtain ⟨sp?, hpi, hspFind⟩ := hplansGet l b hb
            have heff := heffGet l b sp? hb hpi
            have hpa := hpaOf l b _ heff
            cases sp? with
            | none =>
                have hb' : ({ f with blocks := (effPlans.map (applyNoGuardU8 id)).toArray }.blocks)[l]? =
                    some (applyNoGuardU8 id (b, none)) := by simp [List.getElem?_map, heff]
                obtain ⟨havB, havT, havE⟩ := planAvoidsU8_none hpa
                exact .same _ hb' rfl rfl rfl havB havT havE
            | some sp =>
                simp only [hgi] at heff hpa
                by_cases hng : sp.needsGuard
                · simp only [hng, ↓reduceIte, beq_iff_eq, reduceCtorEq] at heff hpa
                  have hb' : ({ f with blocks := (effPlans.map (applyNoGuardU8 id)).toArray }.blocks)[l]? =
                      some (applyNoGuardU8 id (b, none)) := by simp [List.getElem?_map, heff]
                  obtain ⟨havB, havT, havE⟩ := planAvoidsU8_none hpa
                  exact .same _ hb' rfl rfl rfl havB havT havE
                · have hngF : sp.needsGuard = false := Bool.eq_false_iff.2 hng
                  simp only [hngF, Bool.false_eq_true, ↓reduceIte] at heff hpa
                  have hb' : ({ f with blocks := (effPlans.map (applyNoGuardU8 id)).toArray }.blocks)[l]? =
                      some (applyNoGuardU8 id (b, some sp)) := by simp [List.getElem?_map, heff]
                  obtain ⟨nxt, nxt', hfp⟩ := hspFind sp rfl
                  obtain ⟨hbody1, hlen, hvalCase⟩ := findBlockPlanU8_spec hfp
                  have hvalNG : NoGuardValU8 sp := by
                    rcases hvalCase with ⟨h1, h2⟩ | ⟨_, h1, h2, h3, h4⟩
                    · rw [hngF] at h1; exact .inl ⟨h1, h2⟩
                    · exact .inr ⟨h1, h2, h3, h4⟩
                  obtain ⟨havP, havD, havSr, havSr2, havS, havT, havE⟩ := planAvoidsU8_some hpa
                  exact .noGuard _ sp hb' (by simp [applyNoGuardU8, hngF]) (by simp [applyNoGuardU8, hngF])
                    hbody1 (by simp [applyNoGuardU8, hngF]) hlen hvalNG
                    (hdeadMem l b sp heff) havP havD havSr havSr2 havS havT havE
        | some l0 =>
            let remap := shiftLabel l0
            let mkBlocks : Nat → List (Block VReg) := fun i =>
              match effPlans[i]? with
              | none => []
              | some (b, some sp) =>
                  if i == l0 && sp.needsGuard then
                    [ { params := b.params, body := (sp.pfx ++ guardInstsU8 sp.layout t1 t2 t3).toArray,
                        term := guardTermU8 sp.layout t3 (l0 + 1) (l0 + 2), cold := b.cold },
                      { params := [], body := sp.vec.toArray,
                        term := .jmp { target := l0 + 3 }, cold := b.cold },
                      { params := [], body := sp.slice.toArray,
                        term := .jmp { target := l0 + 3 }, cold := true },
                      { params := [], body := sp.sfx.toArray,
                        term := mapTerm remap b.term, cold := b.cold } ]
                  else [applyNoGuardU8 remap (b, some sp)]
              | some (b, none) => [applyNoGuardU8 remap (b, none)]
            change FuncOptU8 f { f with blocks := ((List.range effPlans.length).flatMap mkBlocks).toArray }
            have hfind := List.findIdx?_eq_some_iff_getElem.1 hgi
            obtain ⟨hl0Lt, hl0Pred, _⟩ := hfind
            have hl0Fb : l0 < f.blocks.size := hplansLen ▸ hl0Lt
            have hb0Eq : f.blocks[l0]? = some (f.blocks[l0]'hl0Fb) := Array.getElem?_eq_getElem hl0Fb
            obtain ⟨sp0?, hp0Eq, hsp0Find⟩ := hplansGet l0 (f.blocks[l0]'hl0Fb) hb0Eq
            have hp0Get : plans[l0]'hl0Lt = (f.blocks[l0]'hl0Fb, sp0?) := by
              rw [List.getElem?_eq_getElem hl0Lt, Option.some.injEq] at hp0Eq; exact hp0Eq
            rw [hp0Get] at hl0Pred
            cases sp0? with
            | none => simp at hl0Pred
            | some sp0 =>
                simp only at hl0Pred
                have heff0 : effPlans[l0]? = some (f.blocks[l0]'hl0Fb, some sp0) := by
                  have h := heffGet l0 (f.blocks[l0]'hl0Fb) (some sp0) hb0Eq hp0Eq
                  simpa [hl0Pred, hgi] using h
                have hAt : mkBlocks l0 =
                    [ { params := (f.blocks[l0]'hl0Fb).params,
                        body := (sp0.pfx ++ guardInstsU8 sp0.layout t1 t2 t3).toArray,
                        term := guardTermU8 sp0.layout t3 (l0 + 1) (l0 + 2),
                        cold := (f.blocks[l0]'hl0Fb).cold },
                      { params := [], body := sp0.vec.toArray,
                        term := .jmp { target := l0 + 3 }, cold := (f.blocks[l0]'hl0Fb).cold },
                      { params := [], body := sp0.slice.toArray,
                        term := .jmp { target := l0 + 3 }, cold := true },
                      { params := [], body := sp0.sfx.toArray,
                        term := mapTerm remap (f.blocks[l0]'hl0Fb).term,
                        cold := (f.blocks[l0]'hl0Fb).cold } ] := by
                  simp [mkBlocks, heff0, hl0Pred]
                have hOther : ∀ i < effPlans.length, i ≠ l0 →
                    ∃ x, mkBlocks i = [x] := by
                  intro i hi hne
                  have hi' : i < f.blocks.size := heffLen ▸ hi
                  have hbi : f.blocks[i]? = some (f.blocks[i]'hi') := Array.getElem?_eq_getElem hi'
                  obtain ⟨spi?, hpi, _⟩ := hplansGet i (f.blocks[i]'hi') hbi
                  have heffi := heffGet i (f.blocks[i]'hi') spi? hbi hpi
                  cases spi? with
                  | none =>
                      exact ⟨applyNoGuardU8 remap (f.blocks[i]'hi', none), by simp [mkBlocks, heffi]⟩
                  | some sp =>
                      by_cases hng : sp.needsGuard
                      · have hgiNe : (guardIdx? == some i) = false := by rw [hgi]; simp [Ne.symm hne]
                        simp only [hng, ↓reduceIte, hgiNe, Bool.false_eq_true] at heffi
                        exact ⟨applyNoGuardU8 remap (f.blocks[i]'hi', none), by simp [mkBlocks, heffi]⟩
                      · have hngF : sp.needsGuard = false := Bool.eq_false_iff.2 hng
                        simp only [hngF, Bool.false_eq_true, ↓reduceIte] at heffi
                        exact ⟨applyNoGuardU8 remap (f.blocks[i]'hi', some sp), by simp [mkBlocks, heffi, hngF]⟩
                obtain ⟨hG, hF, hS, hJ, hBefore, hAfter⟩ :=
                  flatMap_split_at effPlans.length l0 (heffLen.symm ▸ hl0Fb) mkBlocks _ _ _ _ hAt hOther
                refine .opt rfl rfl rfl hnoVec hnonEmpty dead remap (shiftLabel_zero l0) (shiftLabel_le_iff l0) fun l b hb => ?_
                by_cases hll0 : l = l0
                · subst hll0
                  rw [hb0Eq] at hb; cases hb
                  have hpa := hpaOf l _ _ heff0
                  obtain ⟨nxt0, nxt0', hfp0⟩ := hsp0Find sp0 rfl
                  obtain ⟨hbody1, hlen, hvalCase⟩ := findBlockPlanU8_spec hfp0
                  have hvalT : validateU8Slice sp0.layout sp0.slice sp0.vec sp0.dead = some true := by
                    rcases hvalCase with ⟨h1, _⟩ | ⟨hngF, _⟩
                    · rwa [hl0Pred] at h1
                    · rw [hl0Pred] at hngF; cases hngF
                  obtain ⟨havP, havD, havSr, havSr2, havS, havT, havE⟩ := planAvoidsU8_some hpa
                  exact .guarded sp0 t1 t2 t3
                    { params := (f.blocks[l]'hl0Fb).params,
                      body := (sp0.pfx ++ guardInstsU8 sp0.layout t1 t2 t3).toArray,
                      term := guardTermU8 sp0.layout t3 (l + 1) (l + 2),
                      cold := (f.blocks[l]'hl0Fb).cold }
                    { params := [], body := sp0.vec.toArray,
                      term := .jmp { target := l + 3 }, cold := (f.blocks[l]'hl0Fb).cold }
                    { params := [], body := sp0.slice.toArray,
                      term := .jmp { target := l + 3 }, cold := true }
                    { params := [], body := sp0.sfx.toArray,
                      term := mapTerm remap (f.blocks[l]'hl0Fb).term,
                      cold := (f.blocks[l]'hl0Fb).cold }
                    (by simp [remap, shiftLabel]) (shiftLabel_le_join_iff l)
                    (by rw [← Array.getElem?_toList]; exact hG)
                    (by rw [← Array.getElem?_toList]; exact hF)
                    (by rw [← Array.getElem?_toList]; exact hS)
                    (by rw [← Array.getElem?_toList]; exact hJ)
                    rfl rfl rfl rfl hbody1 rfl rfl rfl rfl
                    rfl rfl rfl rfl hlen hvalT (hdeadMem l _ sp0 heff0)
                    (by simp [dead, hgi]) (by simp [dead, hgi]) (by simp [dead, hgi])
                    (show maxV + 1 ≠ maxV + 2 by omega) (show maxV + 1 ≠ maxV + 3 by omega) (show maxV + 2 ≠ maxV + 3 by omega)
                    havP havD havSr havSr2 havS havT havE
                · have hblt : l < f.blocks.size := (Array.getElem?_eq_some_iff.1 hb).1
                  have hmk : ∀ x, mkBlocks l = [x] →
                      ({ f with blocks := ((List.range effPlans.length).flatMap mkBlocks).toArray }.blocks)[remap l]? = some x := by
                    intro x hx
                    rw [← Array.getElem?_toList]
                    change ((List.range effPlans.length).flatMap mkBlocks)[shiftLabel l0 l]? = some x
                    unfold shiftLabel
                    by_cases hle : l ≤ l0
                    · simp only [hle, ↓reduceIte]
                      exact hBefore l (Nat.lt_of_le_of_ne hle hll0) x hx
                    · simp only [hle, ↓reduceIte]
                      exact hAfter l (Nat.lt_of_not_le hle) (heffLen.symm ▸ hblt) x hx
                  obtain ⟨sp?, hpi, hspFind⟩ := hplansGet l b hb
                  have heff := heffGet l b sp? hb hpi
                  have hpa := hpaOf l b _ heff
                  cases sp? with
                  | none =>
                      have hb' := hmk (applyNoGuardU8 remap (b, none)) (by simp [mkBlocks, heff])
                      obtain ⟨havB, havT, havE⟩ := planAvoidsU8_none hpa
                      exact .same _ hb' rfl rfl rfl havB havT havE
                  | some sp =>
                      by_cases hng : sp.needsGuard
                      · have hgiNe : (guardIdx? == some l) = false := by rw [hgi]; simp [Ne.symm hll0]
                        simp only [hng, ↓reduceIte, hgiNe, Bool.false_eq_true] at heff hpa
                        have hb' := hmk (applyNoGuardU8 remap (b, none)) (by simp [mkBlocks, heff])
                        obtain ⟨havB, havT, havE⟩ := planAvoidsU8_none hpa
                        exact .same _ hb' rfl rfl rfl havB havT havE
                      · have hngF : sp.needsGuard = false := Bool.eq_false_iff.2 hng
                        simp only [hngF, Bool.false_eq_true, ↓reduceIte] at heff hpa
                        have hb' := hmk (applyNoGuardU8 remap (b, some sp)) (by simp [mkBlocks, heff, hngF])
                        obtain ⟨nxt, nxt', hfp⟩ := hspFind sp rfl
                        obtain ⟨hbody1, hlen, hvalCase⟩ := findBlockPlanU8_spec hfp
                        have hvalNG : NoGuardValU8 sp := by
                          rcases hvalCase with ⟨h1, h2⟩ | ⟨_, h1, h2, h3, h4⟩
                          · rw [hngF] at h1; exact .inl ⟨h1, h2⟩
                          · exact .inr ⟨h1, h2, h3, h4⟩
                        obtain ⟨havP, havD, havSr, havSr2, havS, havT, havE⟩ := planAvoidsU8_some hpa
                        exact .noGuard _ sp hb' (by simp [applyNoGuardU8, hngF]) (by simp [applyNoGuardU8, hngF])
                          hbody1 (by simp [applyNoGuardU8, hngF]) hlen hvalNG
                          (hdeadMem l b sp heff) havP havD havSr havSr2 havS havT havE
      · simp only [hav, Bool.not_false, ↓reduceIte]
        exact .same rfl

/-! ### 5.3 Lockstep step helpers -/

private def xmmAfter (i : Inst VReg) (xmms : X86.Xmms) : X86.Xmms :=
  match i with
  | .vec16 _ _ _ _ => (xmms.clear .xmm0).clear .xmm1
  | .externCall _ _ _ => X86.Xmms.empty
  | _ => xmms

private theorem xmmAfter_size (i : Inst VReg) {xmms : X86.Xmms} (h : xmms.size = 16) :
    (xmmAfter i xmms).size = 16 := by
  cases i <;> simp [xmmAfter, X86.Xmms.size_clear, X86.Xmms.size_empty, h]

private theorem execXmm_of_exec' {ρ ρ' : Env} {xmms : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (hx : i.exec ρ mem ctx ext = some (ρ', mem')) :
    i.execXmm ρ xmms mem ctx ext = some (ρ', xmmAfter i xmms, mem') := by
  cases i <;> simpa [xmmAfter] using Inst.execXmm_of_exec (xmms := xmms) hx

private theorem funcHasVec_of_vec {f : Func VReg} {l : Label} {b : Block VReg} {pos : Nat} {vi : VecInst VReg}
    (hb : f.blocks[l]? = some b) (hlt : pos < b.body.size) (heq : b.body[pos]'hlt = .vec vi) :
    funcHasVec f = true := by
  unfold funcHasVec
  have hl : l < f.blocks.size := (Array.getElem?_eq_some_iff.1 hb).1
  have hbEq : f.blocks[l]'hl = b := (Array.getElem?_eq_some_iff.1 hb).2
  rw [List.any_eq_true]
  refine ⟨b, ?_, ?_⟩
  · rw [← hbEq]; exact Array.mem_toList_iff.2 (Array.getElem_mem hl)
  · rw [List.any_eq_true]
    exact ⟨b.body[pos]'hlt, Array.mem_toList_iff.2 (Array.getElem_mem hlt), by simp [heq]⟩

private theorem execXmm_to_exec {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (hnv : ∀ vi, i ≠ .vec vi)
    (hx : i.execXmm ρ xmms mem ctx ext = some (ρ', xmms', mem')) :
    i.exec ρ mem ctx ext = some (ρ', mem') ∧ xmms' = xmmAfter i xmms := by
  cases h : i.exec ρ mem ctx ext with
  | some rm =>
      have h1 := execXmm_of_exec' (xmms := xmms) h
      rw [h1] at hx; cases hx; exact ⟨rfl, rfl⟩
  | none =>
      have h1 := Inst.execXmm_none_of_exec_none (xmms := xmms) hnv h
      rw [h1] at hx; cases hx

private theorem exec_of_empty {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (h : i.exec ρ mem ctx = some (ρ', mem')) :
    i.exec ρ mem ctx ext = some (ρ', mem') := by
  cases i with
  | externCall _ _ _ => simp [Inst.exec, ExternSpec.ExternEnv.empty] at h
  | _ => exact h

private theorem execXmm_of_empty {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (h : i.execXmm ρ xmms mem ctx = some (ρ', xmms', mem')) :
    i.execXmm ρ xmms mem ctx ext = some (ρ', xmms', mem') := by
  cases i with
  | externCall _ _ _ => simp [Inst.execXmm, ExternSpec.ExternEnv.empty] at h
  | _ => exact h

private theorem exec_to_empty {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (hne : ∀ id a r, i ≠ .externCall id a r)
    (h : i.exec ρ mem ctx ext = some (ρ', mem')) : i.exec ρ mem ctx = some (ρ', mem') := by
  cases i with
  | externCall _ _ _ => exact absurd rfl (hne _ _ _)
  | _ => exact h

private theorem execXmm_preserves_size {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (hsz : xmms.size = 16)
    (hx : i.execXmm ρ xmms mem ctx ext = some (ρ', xmms', mem')) : xmms'.size = 16 := by
  cases i with
  | vec vi =>
      cases vi <;>
        simp only [Inst.execXmm, VecInst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx
      · obtain ⟨a, _, h1⟩ := hx
        cases h1' : mem.read128? a with
        | ok v => simp only [h1', Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨_, rfl, _⟩ := h1; rw [X86.Xmms.size_set]; exact hsz
        | error _ => simp [h1'] at h1
      · obtain ⟨a, _, v, _, h1⟩ := hx
        cases h1' : mem.write128? a v with
        | ok m => simp only [h1', Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨_, rfl, _⟩ := h1; exact hsz
        | error _ => simp [h1'] at h1
      · obtain ⟨_, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; rw [X86.Xmms.size_set]; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; exact hsz
      · obtain ⟨_, _, _, rfl, _⟩ := hx; exact hsz
  | call _ _ _ => simp [Inst.execXmm] at hx
  | _ =>
      obtain ⟨_, hxm'⟩ := execXmm_to_exec (fun vi h => by cases h) hx
      rw [hxm']; exact xmmAfter_size _ hsz

private theorem optProgramWith_externs (isa : IsaTarget) (q : VProgram) : (optProgramWith isa q).externs = q.externs := rfl
private theorem optProgram_externs (q : VProgram) : (optProgram q).externs = q.externs := rfl

private theorem step_noncall_eq {p : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {b : Block VReg}
    (hf : p.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) (hlt : fr.pos < b.body.size)
    (hnc : ∀ g args dsts, b.body[fr.pos]'hlt ≠ .call g args dsts) :
    Xv.step p { mem, ctx, xmms, stack := fr :: rest } =
      match (b.body[fr.pos]'hlt).execXmm fr.env xmms mem ctx (ExternSpec.defaultEnv p.externs) with
      | some (ρ', xmms', mem') =>
          .next { mem := mem', ctx, xmms := xmms', stack := { fr with pos := fr.pos + 1, env := ρ' } :: rest } false
      | none => .stuck := by
  unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte]
  cases hi : b.body[fr.pos]'hlt with
  | call g args dsts => exact absurd hi (hnc g args dsts)
  | _ => rfl

/-- Star execution of any call-free `List (Inst VReg)` executed via `execInstSeqXmm` (`0` clock ticks). -/
private theorem star_execInstSeqXmm {p : VProgram} {f : Func VReg} {b : Block VReg} {fr : Frame} {rest : List Frame}
    {ctx : Word} {is : List (Inst VReg)}
    (hf : p.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) :
    ∀ (k : Nat) (pre : List (Inst VReg)) (ρ ρ' : Env) (xmms xmms' : X86.Xmms) (mem mem' : Memory),
      b.body.toList = pre ++ is ++ (b.body.toList.drop (pre.length + is.length)) →
      k = pre.length →
      (∀ i ∈ is, ∀ g args dsts, i ≠ .call g args dsts) →
      execInstSeqXmm ρ xmms mem ctx is = some (ρ', xmms', mem') →
      Sem.Star (Xv.step p) { mem, ctx, xmms, stack := { fr with pos := k, env := ρ } :: rest } 0
        { mem := mem', ctx, xmms := xmms', stack := { fr with pos := k + is.length, env := ρ' } :: rest } := by
  induction is with
  | nil =>
      intro k _ ρ ρ' xmms xmms' mem mem' _ _ _ hex
      simp only [execInstSeqXmm, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl, rfl⟩ := hex
      simpa using Sem.Star.refl _
  | cons x xs ih =>
      intro k pre ρ ρ' xmms xmms' mem mem' hbody hk hnc hex
      simp only [execInstSeqXmm, bind, Option.bind_eq_some_iff] at hex
      obtain ⟨⟨ρ1, xmms1, mem1⟩, hx1, hrest⟩ := hex
      have hlt : k < b.body.size := by
        have := congrArg List.length hbody; simp at this; omega
      have hget : b.body[k]'hlt = x := by
        have h1 : b.body.toList[k]? = some x := by
          rw [hbody, List.append_assoc, List.getElem?_append_right (by omega),
              hk, Nat.sub_self, List.getElem?_append_left (by simp)]
          simp
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1
        exact h1
      have hstep : Xv.step p { mem, ctx, xmms, stack := { fr with pos := k, env := ρ } :: rest } =
          .next { mem := mem1, ctx, xmms := xmms1, stack := { fr with pos := k + 1, env := ρ1 } :: rest } false := by
        rw [step_noncall_eq (fr := { fr with pos := k, env := ρ }) hf hb hlt
              (fun g a d h => hnc x List.mem_cons_self g a d (hget.symm.trans h)),
            hget, execXmm_of_empty hx1]
      have hbody' : b.body.toList = (pre ++ [x]) ++ xs ++
          b.body.toList.drop ((pre ++ [x]).length + xs.length) := by
        simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbody
      have htail := ih (k + 1) (pre ++ [x]) ρ1 ρ' xmms1 xmms' mem1 mem' hbody' (by simp [hk])
        (fun i hi => hnc i (List.mem_cons_of_mem _ hi)) hrest
      have hfin : k + 1 + xs.length = k + (x :: xs).length := by simp; omega
      rw [hfin] at htail
      exact Sem.Star.free hstep htail

/-- Star execution of a scalar `List (Inst VReg)` with no `.call` instructions (`0` clock ticks). -/
private theorem star_execSeq {p : VProgram} {f : Func VReg} {b : Block VReg} {fr : Frame} {rest : List Frame}
    {ctx : Word} {is : List (Inst VReg)}
    (hf : p.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) :
    ∀ (k : Nat) (pre : List (Inst VReg)) (ρ ρ' : Env) (xmms : X86.Xmms) (mem mem' : Memory),
      xmms.size = 16 →
      b.body.toList = pre ++ is ++ (b.body.toList.drop (pre.length + is.length)) →
      k = pre.length →
      (∀ i ∈ is, ∀ g args dsts, i ≠ .call g args dsts) →
      execSeq ρ mem ctx is = some (ρ', mem') →
      ∃ xmms', xmms'.size = 16 ∧
        Sem.Star (Xv.step p) { mem, ctx, xmms, stack := { fr with pos := k, env := ρ } :: rest } 0
          { mem := mem', ctx, xmms := xmms', stack := { fr with pos := k + is.length, env := ρ' } :: rest } := by
  induction is with
  | nil =>
      intro k _ ρ ρ' xmms mem mem' hsz _ _ _ hex
      simp only [execSeq, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      exact ⟨xmms, hsz, by simpa using Sem.Star.refl _⟩
  | cons x xs ih =>
      intro k pre ρ ρ' xmms mem mem' hsz hbody hk hnc hex
      simp only [execSeq, bind, Option.bind_eq_some_iff] at hex
      obtain ⟨⟨ρ1, mem1⟩, hx1, hrest⟩ := hex
      have hlt : k < b.body.size := by
        have := congrArg List.length hbody; simp at this; omega
      have hget : b.body[k]'hlt = x := by
        have h1 : b.body.toList[k]? = some x := by
          rw [hbody, List.append_assoc, List.getElem?_append_right (by omega),
              hk, Nat.sub_self, List.getElem?_append_left (by simp)]
          simp
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1
        exact h1
      have hxmm1 := execXmm_of_exec' (xmms := xmms) (exec_of_empty (ext := ExternSpec.defaultEnv p.externs) hx1)
      have hstep : Xv.step p { mem, ctx, xmms, stack := { fr with pos := k, env := ρ } :: rest } =
          .next { mem := mem1, ctx, xmms := xmmAfter x xmms, stack := { fr with pos := k + 1, env := ρ1 } :: rest } false := by
        rw [step_noncall_eq (fr := { fr with pos := k, env := ρ }) hf hb hlt
              (fun g a d h => hnc x List.mem_cons_self g a d (hget.symm.trans h)),
            hget, hxmm1]
      have hbody' : b.body.toList = (pre ++ [x]) ++ xs ++
          b.body.toList.drop ((pre ++ [x]).length + xs.length) := by
        simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbody
      obtain ⟨xmms', hsz', htail⟩ := ih (k + 1) (pre ++ [x]) ρ1 ρ' (xmmAfter x xmms) mem1 mem'
        (xmmAfter_size x hsz) hbody' (by simp [hk]) (fun i hi => hnc i (List.mem_cons_of_mem _ hi)) hrest
      have hfin : k + 1 + xs.length = k + (x :: xs).length := by simp; omega
      rw [hfin] at htail
      exact ⟨xmms', hsz', Sem.Star.free hstep htail⟩

private theorem execSeq_take_succ {ρ ρ1 ρ2 : Env} {mem mem1 mem2 : Memory} {ctx : Word}
    {xs : List (Inst VReg)} {k : Nat} (hlt : k < xs.length)
    (h1 : execSeq ρ mem ctx (xs.take k) = some (ρ1, mem1))
    (h2 : Inst.exec ρ1 mem1 ctx (xs[k]'hlt) = some (ρ2, mem2)) :
    execSeq ρ mem ctx (xs.take (k + 1)) = some (ρ2, mem2) := by
  have htake : xs.take (k + 1) = xs.take k ++ [xs[k]'hlt] := by
    rw [List.take_succ_eq_append_getElem hlt]
  rw [htake, execSeq_append, h1]; simp [execSeq, h2]

private theorem no_call_in_symScalarU8 {L : LayoutU8} :
    ∀ (is : List (Inst VReg)) (st st' : SymScalarU8),
      is.foldlM (symStepScalarU8 L) st = some st' →
      ∀ i ∈ is, ∀ g args dsts, i ≠ .call g args dsts
  | [], _, _, _, _, h, _, _, _, _ => by cases h
  | x :: xs, st, st', hf, i, hi, g, args, dsts, heq => by
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
      obtain ⟨stm, hm, hrest⟩ := hf
      rcases List.mem_cons.1 hi with rfl | hi
      · subst heq; simp [symStepScalarU8] at hm
      · exact no_call_in_symScalarU8 xs stm st' hrest i hi g args dsts heq

private theorem no_call_in_u8_slice {L : LayoutU8} {slice vec : List (Inst VReg)}
    {dead : List VReg} {needsGuard : Bool}
    (hval : validateU8Slice L slice vec dead = some needsGuard) :
    ∀ i ∈ slice, ∀ g args dsts, i ≠ .call g args dsts := by
  unfold validateU8Slice at hval
  simp only [bind, guard, pure, Option.bind_eq_some_iff] at hval
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sc, hsc, _⟩ := hval
  exact no_call_in_symScalarU8 slice _ sc hsc

private theorem no_call_in_u8_vec {L : LayoutU8} {slice vec : List (Inst VReg)}
    {dead : List VReg} {needsGuard : Bool}
    (hval : validateU8Slice L slice vec dead = some needsGuard) :
    ∀ i ∈ vec, ∀ g args dsts, i ≠ .call g args dsts := by
  unfold validateU8Slice at hval
  simp only [bind, guard, pure, Option.bind_eq_some_iff] at hval
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sc, _, vc, hvc, _⟩ := hval
  suffices ∀ (is : List (Inst VReg)) (st st' : SymVecU8),
      is.foldlM (symStepVecU8 L dead) st = some st' →
      ∀ i ∈ is, ∀ g args dsts, i ≠ .call g args dsts from this vec _ vc hvc
  intro is; induction is with
  | nil => intro _ _ _ _ h; cases h
  | cons x xs ih =>
      intro st st' hf i hi g args dsts heq
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
      obtain ⟨stm, hm, hrest⟩ := hf
      rcases List.mem_cons.1 hi with rfl | hi
      · subst heq; simp [symStepVecU8] at hm
      · exact ih stm st' hrest i hi g args dsts heq

private theorem no_call_in_eq16_slice {L : LayoutU8} {slice vec : List (Inst VReg)}
    {dead : List VReg}
    (hval : validateEq16Slice L slice vec dead = true) :
    ∀ i ∈ slice, ∀ g args dsts, i ≠ .call g args dsts := by
  unfold validateEq16Slice at hval
  by_cases h1 : (!L.ok || !L.dstRows.isEmpty) = true
  · simp [h1] at hval
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hval
  by_cases h2 : (!L.src.safe slice dead || !L.src2.safe slice dead) = true
  · simp [h2] at hval
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hval
  cases hrev : slice.reverse with
  | nil => simp [hrev] at hval
  | cons lastInst revBody =>
      simp only [hrev] at hval
      cases hmz : matchZeroTest? lastInst with
      | none => simp [hmz] at hval
      | some mz =>
          rcases mz with ⟨acc, res, cond, needsU8⟩
          simp only [hmz] at hval
          by_cases h3 : (!defsInDead revBody.reverse dead || dead.contains res) = true
          · simp only [h3, ↓reduceIte] at hval; cases hval
          simp only [h3, Bool.false_eq_true, ↓reduceIte] at hval
          cases hsc : symExecScalarU8 L revBody.reverse with
          | none => simp only [hsc] at hval; cases hval
          | some sc =>
              have hsliceEq : slice = revBody.reverse ++ [lastInst] := by
                have := congrArg List.reverse hrev; simpa using this
              intro i hi g args dsts heq
              rw [hsliceEq, List.mem_append, List.mem_singleton] at hi
              rcases hi with hbody | rfl
              · exact no_call_in_symScalarU8 revBody.reverse _ sc hsc i hbody g args dsts heq
              · subst heq; simp [matchZeroTest?] at hmz

private theorem no_extern_in_symScalarU8 {L : LayoutU8} :
    ∀ (is : List (Inst VReg)) (st st' : SymScalarU8),
      is.foldlM (symStepScalarU8 L) st = some st' →
      ∀ i ∈ is, ∀ id args dsts, i ≠ .externCall id args dsts
  | [], _, _, _, _, h, _, _, _, _ => by cases h
  | x :: xs, st, st', hf, i, hi, id, args, dsts, heq => by
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
      obtain ⟨stm, hm, hrest⟩ := hf
      rcases List.mem_cons.1 hi with rfl | hi
      · subst heq; simp [symStepScalarU8] at hm
      · exact no_extern_in_symScalarU8 xs stm st' hrest i hi id args dsts heq

private theorem no_extern_in_u8_slice {L : LayoutU8} {slice vec : List (Inst VReg)}
    {dead : List VReg} {needsGuard : Bool}
    (hval : validateU8Slice L slice vec dead = some needsGuard) :
    ∀ i ∈ slice, ∀ id args dsts, i ≠ .externCall id args dsts := by
  unfold validateU8Slice at hval
  simp only [bind, guard, pure, Option.bind_eq_some_iff] at hval
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sc, hsc, _⟩ := hval
  exact no_extern_in_symScalarU8 slice _ sc hsc

private theorem no_extern_in_eq16_slice {L : LayoutU8} {slice vec : List (Inst VReg)}
    {dead : List VReg}
    (hval : validateEq16Slice L slice vec dead = true) :
    ∀ i ∈ slice, ∀ id args dsts, i ≠ .externCall id args dsts := by
  unfold validateEq16Slice at hval
  by_cases h1 : (!L.ok || !L.dstRows.isEmpty) = true
  · simp [h1] at hval
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hval
  by_cases h2 : (!L.src.safe slice dead || !L.src2.safe slice dead) = true
  · simp [h2] at hval
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hval
  cases hrev : slice.reverse with
  | nil => simp [hrev] at hval
  | cons lastInst revBody =>
      simp only [hrev] at hval
      cases hmz : matchZeroTest? lastInst with
      | none => simp [hmz] at hval
      | some mz =>
          rcases mz with ⟨acc, res, cond, needsU8⟩
          simp only [hmz] at hval
          by_cases h3 : (!defsInDead revBody.reverse dead || dead.contains res) = true
          · simp only [h3, ↓reduceIte] at hval; cases hval
          simp only [h3, Bool.false_eq_true, ↓reduceIte] at hval
          cases hsc : symExecScalarU8 L revBody.reverse with
          | none => simp only [hsc] at hval; cases hval
          | some sc =>
              have hsliceEq : slice = revBody.reverse ++ [lastInst] := by
                have := congrArg List.reverse hrev; simpa using this
              intro i hi id args dsts heq
              rw [hsliceEq, List.mem_append, List.mem_singleton] at hi
              rcases hi with hbody | rfl
              · exact no_extern_in_symScalarU8 revBody.reverse _ sc hsc i hbody id args dsts heq
              · subst heq; simp [matchZeroTest?] at hmz

private theorem no_call_in_eq16_vec {L : LayoutU8} {slice vec : List (Inst VReg)}
    {dead : List VReg}
    (hval : validateEq16Slice L slice vec dead = true) :
    ∀ i ∈ vec, ∀ g args dsts, i ≠ .call g args dsts := by
  unfold validateEq16Slice at hval
  by_cases h1 : (!L.ok || !L.dstRows.isEmpty) = true
  · simp [h1] at hval
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hval
  by_cases h2 : (!L.src.safe slice dead || !L.src2.safe slice dead) = true
  · simp [h2] at hval
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hval
  cases hrev : slice.reverse with
  | nil => simp [hrev] at hval
  | cons lastInst revBody =>
      simp only [hrev] at hval
      cases hmz : matchZeroTest? lastInst with
      | none => simp [hmz] at hval
      | some mz =>
          rcases mz with ⟨acc, res, cond, needsU8⟩
          simp only [hmz] at hval
          by_cases h3 : (!defsInDead revBody.reverse dead || dead.contains res) = true
          · simp only [h3, ↓reduceIte] at hval; cases hval
          simp only [h3, Bool.false_eq_true, ↓reduceIte] at hval
          cases hsc : symExecScalarU8 L revBody.reverse with
          | none => simp only [hsc] at hval; cases hval
          | some sc =>
              simp only [hsc] at hval
              by_cases h4 : sc.seenDstWrite = true
              · simp only [h4, ↓reduceIte] at hval; cases hval
              simp only [h4, Bool.false_eq_true, ↓reduceIte] at hval
              by_cases h5 : (!((List.range 16).all fun k => sc.srcReadMask.getD k false)) = true
              · simp only [h5, ↓reduceIte] at hval; cases hval
              simp only [h5, Bool.false_eq_true, ↓reduceIte] at hval
              by_cases h6 : (!((List.range 16).all fun k => sc.src2ReadMask.getD k false)) = true
              · simp only [h6, ↓reduceIte] at hval; cases hval
              simp only [h6, Bool.false_eq_true, ↓reduceIte] at hval
              cases hacc : sc.regs.get? acc with
              | none => simp only [hacc] at hval; cases hval
              | some accPair =>
                  rcases accPair with ⟨accId, isU8⟩
                  simp only [hacc] at hval
                  by_cases h7 : ((needsU8 && !isU8) || !isXorOrAll16 sc.dag accId) = true
                  · simp only [h7, ↓reduceIte] at hval; cases hval
                  simp only [h7, Bool.false_eq_true, ↓reduceIte] at hval
                  cases vec with
                  | nil => simp at hval
                  | cons v0 r1 =>
                      cases r1 with
                      | nil => simp at hval
                      | cons v1 r2 =>
                          cases r2 with
                          | nil => simp at hval
                          | cons v2 r3 =>
                              cases r3 with
                              | nil => simp at hval
                              | cons v3 r4 =>
                                  cases r4 with
                                  | nil => simp at hval
                                  | cons v4 r5 =>
                                      cases r5 with
                                      | cons _ _ => simp at hval
                                      | nil =>
                                          cases v3 with
                                          | vec vi3 =>
                                              cases vi3 with
                                              | vpmovmskb tmp xr =>
                                                  cases xr with
                                                  | xmm0 =>
                                                      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hval
                                                      have hveq : [v0, v1, v2, .vec (.vpmovmskb tmp .xmm0), v4] =
                                                          eq16VecSeq L tmp res cond := hval.2
                                                      rw [hveq]
                                                      intro i hi g args dsts heq
                                                      simp only [eq16VecSeq, List.mem_cons, List.not_mem_nil, or_false] at hi
                                                      rcases hi with rfl | rfl | rfl | rfl | rfl <;> cases heq
                                                  | _ => simp at hval
                                              | _ => simp at hval
                                          | _ => simp at hval

/-! ### 5.4 `FrameRel`, `StackRel`, `StateRel`, and `LockStep` simulation -/

private inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

private theorem ListRel.imp {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (f : ∀ a b, R a b → S a b) : ListRel S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (f _ _ hab) ih

private def XmmSync (q : VProgram) (fn : FunId) (xmms₁ xmms₂ : X86.Xmms) : Prop :=
  (q.funcs[fn]?.map funcHasVec == some true) = true → xmms₁ = xmms₂

private structure GuardedBlkU8 (dead : List VReg) (remap : Label → Label) (f' : Func VReg) (l : Label)
    (b : Block VReg) (sp : PlanU8) (t1 t2 t3 : VReg) (bGuard bFast bSlow bJoin : Block VReg) : Prop where
  hr0 : remap l = l
  hrJ : ∀ t, decide (remap t ≤ l + 3) = decide (t ≤ l)
  hG : f'.blocks[l]? = some bGuard
  hF : f'.blocks[l + 1]? = some bFast
  hS : f'.blocks[l + 2]? = some bSlow
  hJ : f'.blocks[l + 3]? = some bJoin
  hpG : bGuard.params = b.params
  hpF : bFast.params = []
  hpS : bSlow.params = []
  hpJ : bJoin.params = []
  h1 : b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx
  h2G : bGuard.body.toList = sp.pfx ++ guardInstsU8 sp.layout t1 t2 t3
  h2F : bFast.body.toList = sp.vec
  h2S : bSlow.body.toList = sp.slice
  h2J : bJoin.body.toList = sp.sfx
  htG : bGuard.term = guardTermU8 sp.layout t3 (l + 1) (l + 2)
  htF : bFast.term = .jmp { target := l + 3 }
  htS : bSlow.term = .jmp { target := l + 3 }
  htJ : bJoin.term = mapTerm remap b.term
  hlen : 16 ≤ sp.slice.length
  hval : validateU8Slice sp.layout sp.slice sp.vec sp.dead = some true
  hds : ∀ d ∈ sp.dead, d ∈ dead
  ht1 : t1 ∈ dead
  ht2 : t2 ∈ dead
  ht3 : t3 ∈ dead
  h12 : t1 ≠ t2
  h13 : t1 ≠ t3
  h23 : t2 ≠ t3
  havP : ∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead
  havD : sp.layout.dstRows.isEmpty = false → ∀ r ∈ sp.layout.dst.uses, r ∉ dead
  havSr : sp.layout.srcCount ≠ 0 → ∀ r ∈ sp.layout.src.uses, r ∉ dead
  havSr2 : sp.layout.src2Count ≠ 0 → ∀ r ∈ sp.layout.src2.uses, r ∉ dead
  havS : ∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead
  havT : ∀ u ∈ b.term.uses, u ∉ dead
  havE : ∀ u ∈ b.term.edgeUses, u ∉ dead

private def FrameRel (q : VProgram) (isTop : Bool) (mem₁ mem₂ : Memory) (ctx : Word)
    (fr fr' : Frame) : Prop :=
  fr'.fn = fr.fn ∧ fr'.dsts = fr.dsts ∧
  ∃ (f f' : Func VReg), q.funcs[fr.fn]? = some f ∧ (optProgram q).funcs[fr'.fn]? = some f' ∧
    ((f' = f ∧ fr' = fr ∧ (isTop = true → mem₁ = mem₂)) ∨
     (∃ (_ : funcHasVec f = false) (dead : List VReg) (remap : Label → Label)
        (_ : remap 0 = 0) (_ : ∀ t k, decide (remap t ≤ remap k) = decide (t ≤ k))
        (_ : ∀ l b, f.blocks[l]? = some b → BlockOptU8 dead remap f' l b)
        (b : Block VReg),
        f.blocks[fr.label]? = some b ∧
        ((∃ (b' : Block VReg), f'.blocks[remap fr.label]? = some b' ∧ fr'.label = remap fr.label ∧
            b'.params = b.params ∧ b'.body = b.body ∧ b'.term = mapTerm remap b.term ∧
            (∀ i ∈ b.body.toList, ∀ u ∈ i.uses, u ∉ dead) ∧
            (∀ u ∈ b.term.uses, u ∉ dead) ∧ (∀ u ∈ b.term.edgeUses, u ∉ dead) ∧
            fr'.pos = fr.pos ∧ EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)) ∨
         (∃ (b' : Block VReg) (sp : PlanU8), f'.blocks[remap fr.label]? = some b' ∧ fr'.label = remap fr.label ∧
            b'.params = b.params ∧ b'.term = mapTerm remap b.term ∧
            b.body.toList = sp.pfx ++ sp.slice ++ sp.sfx ∧
            b'.body.toList = sp.pfx ++ sp.vec ++ sp.sfx ∧
            16 ≤ sp.slice.length ∧
            NoGuardValU8 sp ∧
            (∀ d ∈ sp.dead, d ∈ dead) ∧
            (∀ i ∈ sp.pfx, ∀ u ∈ i.uses, u ∉ dead) ∧
            (sp.layout.dstRows.isEmpty = false → ∀ r ∈ sp.layout.dst.uses, r ∉ dead) ∧
            (sp.layout.srcCount ≠ 0 → ∀ r ∈ sp.layout.src.uses, r ∉ dead) ∧
            (sp.layout.src2Count ≠ 0 → ∀ r ∈ sp.layout.src2.uses, r ∉ dead) ∧
            (∀ i ∈ sp.sfx, ∀ u ∈ i.uses, u ∉ dead) ∧
            (∀ u ∈ b.term.uses, u ∉ dead) ∧ (∀ u ∈ b.term.edgeUses, u ∉ dead) ∧
            (((isTop = true → fr.pos < sp.pfx.length) ∧ fr.pos ≤ sp.pfx.length ∧
              fr'.pos = fr.pos ∧ EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)) ∨
             (isTop = true ∧ sp.pfx.length ≤ fr.pos ∧ fr.pos < sp.pfx.length + sp.slice.length ∧
              fr'.pos = sp.pfx.length ∧
              ∃ (ρ₀ : Env), EnvEq dead ρ₀ fr'.env ∧
                execSeq ρ₀ mem₂ ctx (sp.slice.take (fr.pos - sp.pfx.length)) = some (fr.env, mem₁)) ∨
             (sp.pfx.length + sp.slice.length ≤ fr.pos ∧
              fr'.pos = fr.pos - sp.slice.length + sp.vec.length ∧
              EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)))) ∨
         (∃ (sp : PlanU8) (t1 t2 t3 : VReg) (bGuard bFast bSlow bJoin : Block VReg),
            GuardedBlkU8 dead remap f' fr.label b sp t1 t2 t3 bGuard bFast bSlow bJoin ∧
            (((isTop = true → fr.pos < sp.pfx.length) ∧ fr.pos ≤ sp.pfx.length ∧
              fr'.label = fr.label ∧ fr'.pos = fr.pos ∧ EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)) ∨
             (isTop = true ∧ sp.pfx.length ≤ fr.pos ∧ fr.pos < sp.pfx.length + sp.slice.length ∧
              fr'.label = fr.label ∧ fr'.pos = sp.pfx.length ∧
              ∃ (ρ₀ : Env), EnvEq dead ρ₀ fr'.env ∧
                execSeq ρ₀ mem₂ ctx (sp.slice.take (fr.pos - sp.pfx.length)) = some (fr.env, mem₁)) ∨
             (sp.pfx.length + sp.slice.length ≤ fr.pos ∧
              fr'.label = fr.label + 3 ∧ fr'.pos = fr.pos - (sp.pfx.length + sp.slice.length) ∧
              EnvEq dead fr.env fr'.env ∧ (isTop = true → mem₁ = mem₂)))))))

private def StackRel (q : VProgram) (mem₁ mem₂ : Memory) (ctx : Word) : List Frame → List Frame → Prop
  | [], [] => True
  | fr :: rest, fr' :: rest' =>
      FrameRel q true mem₁ mem₂ ctx fr fr' ∧ ListRel (FrameRel q false mem₁ mem₂ ctx) rest rest'
  | _, _ => False

private def StateRel (q : VProgram) (s₁ s₂ : Xv.State) : Prop :=
  s₂.ctx = s₁.ctx ∧ s₂.xmms.size = 16 ∧
  (match s₁.stack with
   | [] => s₂.stack = [] ∧ s₁.mem = s₂.mem
   | fr :: _ => XmmSync q fr.fn s₁.xmms s₂.xmms) ∧
  StackRel q s₁.mem s₂.mem s₁.ctx s₁.stack s₂.stack

private theorem frameRel_false_mem_irrel {q : VProgram} {m1 m2 m1' m2' : Memory} {ctx : Word}
    {fr fr' : Frame} (h : FrameRel q false m1 m2 ctx fr fr') :
    FrameRel q false m1' m2' ctx fr fr' := by
  obtain ⟨hfn, hd, f, f', hfq, hfq', hcases⟩ := h
  refine ⟨hfn, hd, f, f', hfq, hfq', ?_⟩
  rcases hcases with ⟨heq, hfr, _⟩ | ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, hbcase⟩
  · exact .inl ⟨heq, hfr, fun hc => by cases hc⟩
  · refine .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, ?_⟩
    rcases hbcase with ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, hpos, henv, _⟩ |
      ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havSr2, havS, havT, havE, hpos⟩ |
      ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb, hpos⟩
    · exact .inl ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, hpos, henv, fun hc => by cases hc⟩
    · refine .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havSr2, havS, havT, havE, ?_⟩)
      rcases hpos with ⟨_, hle, h2', h3', _⟩ | ⟨hc, _⟩ | ⟨h1', h2', h3', _⟩
      · exact .inl ⟨(fun hc => nomatch hc), hle, h2', h3', (fun hc => nomatch hc)⟩
      · cases hc
      · exact .inr (.inr ⟨h1', h2', h3', (fun hc => nomatch hc)⟩)
    · refine .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb, ?_⟩)
      rcases hpos with ⟨_, hle, hl', hp', he', _⟩ | ⟨hc, _⟩ | ⟨h1', hl', hp', he', _⟩
      · exact .inl ⟨(fun hc => nomatch hc), hle, hl', hp', he', (fun hc => nomatch hc)⟩
      · cases hc
      · exact .inr (.inr ⟨h1', hl', hp', he', (fun hc => nomatch hc)⟩)

private theorem stackRel_false_mem_irrel {q : VProgram} {m1 m2 m1' m2' : Memory} {ctx : Word}
    {rest rest' : List Frame} (h : ListRel (FrameRel q false m1 m2 ctx) rest rest') :
    ListRel (FrameRel q false m1' m2' ctx) rest rest' :=
  h.imp fun _ _ hfr => frameRel_false_mem_irrel hfr

private theorem enter_block_frameRel {q : VProgram} {mem : Memory} {ctx : Word}
    {f f' : Func VReg} {fn : FunId} {l : Label} {b : Block VReg} {ρ σ : Env} {dsts : List VReg}
    {hnv : funcHasVec f = false} {dead : List VReg} {remap : Label → Label}
    {hz : remap 0 = 0} {hmo : ∀ t k, decide (remap t ≤ remap k) = decide (t ≤ k)}
    {hblks : ∀ l b, f.blocks[l]? = some b → BlockOptU8 dead remap f' l b}
    (hfq : q.funcs[fn]? = some f) (hfq' : (optProgram q).funcs[fn]? = some f')
    (hb : f.blocks[l]? = some b) (henv : EnvEq dead ρ σ) :
    FrameRel q true mem mem ctx { fn, label := l, pos := 0, env := ρ, dsts }
      { fn, label := remap l, pos := 0, env := σ, dsts } := by
  refine ⟨rfl, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, ?_⟩⟩
  cases hblks l b hb with
  | same b' hb' hpar hbody hterm havB havT havE =>
      exact .inl ⟨b', hb', rfl, hpar, hbody, hterm, havB, havT, havE, rfl, henv, fun _ => rfl⟩
  | noGuard b' sp hb' hpar hterm h1 h2 hlen hval hds havP havD havSr havSr2 havS havT havE =>
      refine .inr (.inl ⟨b', sp, hb', rfl, hpar, hterm, h1, h2, hlen, hval, hds, havP, havD, havSr, havSr2, havS, havT, havE, ?_⟩)
      by_cases hp0 : 0 < sp.pfx.length
      · exact .inl ⟨fun _ => hp0, Nat.zero_le _, rfl, henv, fun _ => rfl⟩
      · exact .inr (.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ρ, henv, by simp⟩)
  | guarded sp t1 t2 t3 bG bF bS bJ hr0 hrJ hG hF hS hJ hpG hpF hpS hpJ h1 h2G h2F h2S h2J
      htG htF htS htJ hlen hval hds ht1 ht2 ht3 h12 h13 h23 havP havD havSr havSr2 havS havT havE =>
      refine .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ,
        ⟨hr0, hrJ, hG, hF, hS, hJ, hpG, hpF, hpS, hpJ,
         h1, h2G, h2F, h2S, h2J, htG, htF, htS, htJ, hlen, hval, hds, ht1, ht2, ht3, h12, h13, h23,
         havP, havD, havSr, havSr2, havS, havT, havE⟩, ?_⟩)
      by_cases hp0 : 0 < sp.pfx.length
      · exact .inl ⟨fun _ => hp0, Nat.zero_le _, hr0, rfl, henv, fun _ => rfl⟩
      · exact .inr (.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, hr0, by dsimp only; omega, ρ, henv, by simp⟩)

private theorem enter_rel {q : VProgram} (mem : Memory) (ctx : Word) {g : FunId} {vals : List Word} {fr : Frame}
    (he : Xv.enter q g vals = some fr) :
    Xv.enter (optProgram q) g vals = some fr ∧ FrameRel q true mem mem ctx fr fr := by
  simp only [Xv.enter, bind, Option.bind_eq_some_iff, Option.some.injEq] at he
  obtain ⟨f, hfq, ρ, hbp, rfl⟩ := he
  have hfq' : (optProgram q).funcs[g]? = some (optFunc f) := by
    simp only [optProgram] at *
    have hl : g < q.funcs.size := (Array.getElem?_eq_some_iff.1 hfq).1
    have hfEq : q.funcs[g]'hl = f := (Array.getElem?_eq_some_iff.1 hfq).2
    have hlt : g < (q.funcs.toList.map optFunc).toArray.size := by simpa using hl
    rw [Array.getElem?_eq_getElem hlt]; simp [hfEq]
  cases funcOptU8_of_optFunc f with
  | same hsame =>
      have hpar : (optFunc f).params = f.params := by rw [hsame]
      refine ⟨by simp [Xv.enter, hfq', hpar, hbp],
        ⟨rfl, rfl, f, optFunc f, hfq, hfq', .inl ⟨hsame, rfl, fun _ => rfl⟩⟩⟩
  | opt hpar _ _ hnv hne dead remap hz hmo hblks =>
      refine ⟨by simp [Xv.enter, hfq', hpar, hbp], ?_⟩
      have hb0 : f.blocks[0]? = some (f.blocks[0]'hne) := Array.getElem?_eq_getElem hne
      have hfr := enter_block_frameRel (q := q) (mem := mem) (ctx := ctx)
        (fn := g) (l := 0) (b := f.blocks[0]'hne) (ρ := ρ) (σ := ρ) (dsts := [])
        (hnv := hnv) (dead := dead) (remap := remap) (hz := hz) (hmo := hmo) (hblks := hblks)
        hfq hfq' hb0 (EnvEq.refl dead ρ)
      simpa [hz] using hfr

private theorem readAll_congr {D : List VReg} {ρ σ : Env} (heq : EnvEq D ρ σ) {vs : List VReg}
    (hav : ∀ u ∈ vs, u ∉ D) : readAll ρ vs = readAll σ vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [readAll, List.mapM_cons, heq v (hav v List.mem_cons_self)]
      cases σ[v]? with
      | none => rfl
      | some w =>
          change (readAll ρ vs).bind (fun rest => some (w :: rest)) =
                 (readAll σ vs).bind (fun rest => some (w :: rest))
          rw [ih fun u hu => hav u (List.mem_cons_of_mem _ hu)]

private theorem bindParams_congr {D : List VReg} {ρ σ ρ' : Env} {ps : List VReg} {vals : List Word}
    (heq : EnvEq D ρ σ) (hb : Lir.bindParams ρ ps vals = some ρ') :
    ∃ σ', Lir.bindParams σ ps vals = some σ' ∧ EnvEq D ρ' σ' := by
  induction ps generalizing ρ σ vals with
  | nil =>
      cases vals with
      | nil => simp only [Lir.bindParams, Option.some.injEq] at hb; subst hb; exact ⟨σ, rfl, heq⟩
      | cons _ _ => simp [Lir.bindParams] at hb
  | cons p ps ih =>
      cases vals with
      | nil => simp [Lir.bindParams] at hb
      | cons v vs => exact ih (heq.insert p v) hb

private theorem resume_caller_rel {q : VProgram} {m0 m0' mem : Memory} {ctx : Word}
    {c c' : Frame} {vals : List Word} {ρ : Env}
    (hc : FrameRel q false m0 m0' ctx c c')
    (hbp : Lir.bindParams c.env c.dsts vals = some ρ) :
    ∃ σ, Lir.bindParams c'.env c'.dsts vals = some σ ∧
      FrameRel q true mem mem ctx { c with env := ρ, dsts := [] } { c' with env := σ, dsts := [] } := by
  obtain ⟨hfn, hd, f, f', hfq, hfq', hcases⟩ := hc
  rcases hcases with ⟨hfeq, rfl, _⟩ | ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, hbcase⟩
  · exact ⟨ρ, hbp, rfl, rfl, f, f', hfq, hfq', .inl ⟨hfeq, rfl, fun _ => rfl⟩⟩
  · rcases hbcase with ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, hpos, henv, _⟩ |
      ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havSr2, havS, havT, havE, hpos⟩ |
      ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb, hpos⟩
    · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv (hd ▸ hbp)
      exact ⟨σ, hbp', hfn, rfl, f, f', hfq, hfq',
        .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
          .inl ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, hpos, henv', fun _ => rfl⟩⟩⟩
    · rcases hpos with ⟨_, hle, hposEq, henv, _⟩ | ⟨hc, _⟩ | ⟨hge, hposEq, henv, _⟩
      · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv (hd ▸ hbp)
        refine ⟨σ, hbp', hfn, rfl, f, f', hfq, hfq',
          .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
            .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havSr2, havS, havT, havE, ?_⟩)⟩⟩
        by_cases hlt : c.pos < sp.pfx.length
        · exact .inl ⟨fun _ => hlt, hle, hposEq, henv', fun _ => rfl⟩
        · have heqP : c.pos = sp.pfx.length := by omega
          exact .inr (.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ρ, henv', by simp [heqP]⟩)
      · cases hc
      · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv (hd ▸ hbp)
        exact ⟨σ, hbp', hfn, rfl, f, f', hfq, hfq',
          .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
            .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havSr2, havS, havT, havE,
              .inr (.inr ⟨hge, hposEq, henv', fun _ => rfl⟩)⟩)⟩⟩
    · have hlen := hgb.hlen
      rcases hpos with ⟨_, hle, hl', hposEq, henv, _⟩ | ⟨hc, _⟩ | ⟨hge, hl', hposEq, henv, _⟩
      · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv (hd ▸ hbp)
        refine ⟨σ, hbp', hfn, rfl, f, f', hfq, hfq',
          .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
            .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb, ?_⟩)⟩⟩
        by_cases hlt : c.pos < sp.pfx.length
        · exact .inl ⟨fun _ => hlt, hle, hl', hposEq, henv', fun _ => rfl⟩
        · have heqP : c.pos = sp.pfx.length := by omega
          exact .inr (.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, hl', by dsimp only; omega, ρ, henv', by simp [heqP]⟩)
      · cases hc
      · obtain ⟨σ, hbp', henv'⟩ := bindParams_congr henv (hd ▸ hbp)
        exact ⟨σ, hbp', hfn, rfl, f, f', hfq, hfq',
          .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
            .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
              .inr (.inr ⟨hge, hl', hposEq, henv', fun _ => rfl⟩)⟩)⟩⟩

private theorem takeEdge_same {q : VProgram} {f f' : Func VReg} {s₁ s₂ s₁' : Xv.State}
    {fr : Frame} {rest rest' : List Frame} {ρ : Env} {e : Edge VReg} {c : Bool}
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgram q).funcs[fr.fn]? = some f') (hfeq : f' = f)
    (hctx : s₂.ctx = s₁.ctx) (hmem : s₂.mem = s₁.mem) (hxmSz : s₂.xmms.size = 16)
    (hxm : XmmSync q fr.fn s₁.xmms s₂.xmms)
    (hrest : ListRel (FrameRel q false s₁.mem s₂.mem s₁.ctx) rest rest')
    (hte : Xv.takeEdge f s₁ fr rest ρ e = .next s₁' c) :
    ∃ s₂', Xv.takeEdge f' s₂ fr rest' ρ e = .next s₂' c ∧ StateRel q s₁' s₂' := by
  subst f'
  unfold Xv.takeEdge at hte ⊢
  cases hr : readAll ρ e.args with
  | none => simp [hr] at hte
  | some vals =>
      cases htb : f.blocks[e.target]? with
      | none => simp [hr, htb] at hte
      | some tb =>
          simp only [hr, htb] at hte ⊢
          cases hbp : Lir.bindParams ρ tb.params vals with
          | none => simp [hbp] at hte
          | some ρ' =>
              simp only [hbp, Sem.Step.next.injEq] at hte
              obtain ⟨rfl, rfl⟩ := hte
              exact ⟨_, rfl, hctx, hxmSz, hxm,
                ⟨rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun _ => hmem.symm⟩⟩, hrest⟩

private theorem takeEdge_opt {q : VProgram} {f f' : Func VReg} {mem : Memory} {ctx : Word}
    {xmms₁ xmms₂ : X86.Xmms} {fr fr' : Frame} {rest rest' : List Frame} {ρ σ : Env}
    {e : Edge VReg} {s₁' : Xv.State} {c : Bool}
    {hnv : funcHasVec f = false} {dead : List VReg} {remap : Label → Label}
    {hz : remap 0 = 0} {hmo : ∀ t k, decide (remap t ≤ remap k) = decide (t ≤ k)}
    {hblks : ∀ l b, f.blocks[l]? = some b → BlockOptU8 dead remap f' l b}
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgram q).funcs[fr'.fn]? = some f')
    (hfn : fr'.fn = fr.fn) (hd : fr'.dsts = fr.dsts) (hxmSz : xmms₂.size = 16)
    (henv : EnvEq dead ρ σ) (havE : ∀ u ∈ e.args, u ∉ dead)
    (hclk : decide (remap e.target ≤ fr'.label) = decide (e.target ≤ fr.label))
    (hrest : ListRel (FrameRel q false mem mem ctx) rest rest')
    (hte : Xv.takeEdge f { mem, ctx, xmms := xmms₁, stack := fr :: rest } fr rest ρ e = .next s₁' c) :
    ∃ s₂', Xv.takeEdge f' { mem, ctx, xmms := xmms₂, stack := fr' :: rest' } fr' rest' σ (mapEdge remap e) = .next s₂' c ∧
      StateRel q s₁' s₂' := by
  unfold Xv.takeEdge at hte ⊢
  cases hr : readAll ρ e.args with
  | none => simp [hr] at hte
  | some vals =>
      have hr' : readAll σ e.args = some vals :=
        (readAll_congr henv havE).symm.trans hr
      cases htb : f.blocks[e.target]? with
      | none => simp [hr, htb] at hte
      | some tb =>
          simp only [hr, htb] at hte
          cases hbp : Lir.bindParams ρ tb.params vals with
          | none => simp [hbp] at hte
          | some ρ' =>
              simp only [hbp, Sem.Step.next.injEq] at hte
              obtain ⟨rfl, rfl⟩ := hte
              have htb' : ∃ tb', f'.blocks[remap e.target]? = some tb' ∧ tb'.params = tb.params := by
                cases hblks e.target tb htb with
                | same b' hb' hpar _ _ _ _ _ => exact ⟨b', hb', hpar⟩
                | noGuard b' _ hb' hpar _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨b', hb', hpar⟩
                | guarded _ _ _ _ bG _ _ _ hr0 _ hG _ _ _ hpG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                    exact ⟨bG, hr0.symm ▸ hG, hpG⟩
              obtain ⟨tb', htb'', hparEq⟩ := htb'
              obtain ⟨σ', hbp', henv'⟩ := bindParams_congr henv hbp
              have hte' : Xv.takeEdge f' { mem, ctx, xmms := xmms₂, stack := fr' :: rest' } fr' rest' σ (mapEdge remap e) =
                  .next { mem, ctx, xmms := xmms₂, stack := { fr' with label := remap e.target, pos := 0, env := σ' } :: rest' }
                    (decide (e.target ≤ fr.label)) := by
                unfold Xv.takeEdge
                dsimp only [mapEdge]
                rw [hr', htb'']; dsimp only; rw [hparEq, hbp']; dsimp only
                congr 1
              have hfr' : FrameRel q true mem mem ctx
                  { fr with label := e.target, pos := 0, env := ρ' }
                  { fr' with label := remap e.target, pos := 0, env := σ' } := by
                rcases fr with ⟨fn1, l1, p1, e1, d1⟩
                rcases fr' with ⟨fn2, l2, p2, e2, d2⟩
                simp only at hfn hd hfq hfq' ⊢
                subst fn2; subst d2
                exact enter_block_frameRel (q := q) (mem := mem) (ctx := ctx)
                  (fn := fn1) (l := e.target) (b := tb) (ρ := ρ') (σ := σ') (dsts := d1)
                  (hnv := hnv) (dead := dead) (remap := remap) (hz := hz) (hmo := hmo) (hblks := hblks)
                  hfq hfq' htb henv'
              refine ⟨_, hte', rfl, hxmSz, ?_, hfr', hrest⟩
              intro hhv; simp [hfq, hnv] at hhv

private theorem takeEdge_ne_final (f : Func VReg) (s : Xv.State) (fr : Frame) (rest : List Frame) (ρ : Env) (e : Edge VReg) :
    (∀ v, Xv.takeEdge f s fr rest ρ e ≠ .done v) ∧
    (∀ c, Xv.takeEdge f s fr rest ρ e ≠ .fail c) ∧
    Xv.takeEdge f s fr rest ρ e ≠ .trap := by
  unfold Xv.takeEdge
  cases readAll ρ e.args with
  | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
  | some vals =>
      cases f.blocks[e.target]? with
      | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
      | some tb =>
          dsimp only
          cases Lir.bindParams ρ tb.params vals with
          | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
          | some _ => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩

private theorem step_notLt_final_term {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {b : Block VReg}
    (hf : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) (hnotLt : ¬ fr.pos < b.body.size) :
    (∀ v, Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .done v →
      ∃ vs vals, b.term = .ret vs ∧ readAll fr.env vs = some vals ∧ rest = [] ∧ v = (vals, mem)) ∧
    (∀ code, Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .fail code → b.term = .fail code) ∧
    (Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .trap → b.term = .trap) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hs
    unfold Xv.step at hs; simp only [hf, hb, hnotLt, ↓reduceDIte] at hs
    cases ht : b.term with
    | jmp e => simp only [ht] at hs; exact absurd hs ((takeEdge_ne_final f _ fr rest fr.env e).1 v)
    | jcc p args defs c t e =>
        simp only [ht] at hs
        cases hj : execJcc p args defs c fr.env mem ctx with
        | none => simp [hj] at hs
        | some res =>
            simp only [hj] at hs
            exact absurd hs ((takeEdge_ne_final f _ fr rest res.1 (if res.2.2 then t else e)).1 v)
    | ret vs =>
        simp only [ht] at hs
        cases hr : readAll fr.env vs with
        | none => simp [hr] at hs
        | some vals =>
            simp only [hr] at hs
            cases rest with
            | nil => simp only [Sem.Step.done.injEq] at hs; exact ⟨vs, vals, rfl, hr, rfl, hs.symm⟩
            | cons c rs =>
                cases hbp : Lir.bindParams c.env c.dsts vals <;> simp [hbp] at hs
    | tail g args =>
        simp only [ht] at hs
        cases hopt : (readAll fr.env args >>= Xv.enter q g) <;> simp [hopt] at hs
    | fail _ => simp [ht] at hs
    | trap => simp [ht] at hs
  · intro code hs
    unfold Xv.step at hs; simp only [hf, hb, hnotLt, ↓reduceDIte] at hs
    cases ht : b.term with
    | jmp e => simp only [ht] at hs; exact absurd hs ((takeEdge_ne_final f _ fr rest fr.env e).2.1 code)
    | jcc p args defs c t e =>
        simp only [ht] at hs
        cases hj : execJcc p args defs c fr.env mem ctx with
        | none => simp [hj] at hs
        | some res =>
            simp only [hj] at hs
            exact absurd hs ((takeEdge_ne_final f _ fr rest res.1 (if res.2.2 then t else e)).2.1 code)
    | ret vs =>
        simp only [ht] at hs
        cases hr : readAll fr.env vs with
        | none => simp [hr] at hs
        | some vals =>
            simp only [hr] at hs
            cases rest with
            | nil => simp at hs
            | cons c rs =>
                cases hbp : Lir.bindParams c.env c.dsts vals <;> simp [hbp] at hs
    | tail g args =>
        simp only [ht] at hs
        cases hopt : (readAll fr.env args >>= Xv.enter q g) <;> simp [hopt] at hs
    | fail c => simp only [ht, Sem.Step.fail.injEq] at hs; exact congrArg Term.fail hs
    | trap => simp [ht] at hs
  · intro hs
    unfold Xv.step at hs; simp only [hf, hb, hnotLt, ↓reduceDIte] at hs
    cases ht : b.term with
    | jmp e => simp only [ht] at hs; exact absurd hs ((takeEdge_ne_final f _ fr rest fr.env e).2.2)
    | jcc p args defs c t e =>
        simp only [ht] at hs
        cases hj : execJcc p args defs c fr.env mem ctx with
        | none => simp [hj] at hs
        | some res =>
            simp only [hj] at hs
            exact absurd hs ((takeEdge_ne_final f _ fr rest res.1 (if res.2.2 then t else e)).2.2)
    | ret vs =>
        simp only [ht] at hs
        cases hr : readAll fr.env vs with
        | none => simp [hr] at hs
        | some vals =>
            simp only [hr] at hs
            cases rest with
            | nil => simp at hs
            | cons c rs =>
                cases hbp : Lir.bindParams c.env c.dsts vals <;> simp [hbp] at hs
    | tail g args =>
        simp only [ht] at hs
        cases hopt : (readAll fr.env args >>= Xv.enter q g) <;> simp [hopt] at hs
    | fail _ => simp [ht] at hs
    | trap => rfl

private theorem step_lt_ne_final {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms}
    {fr : Frame} {rest : List Frame} {f : Func VReg} {b : Block VReg}
    (hf : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) (hlt : fr.pos < b.body.size) :
    (∀ v, Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .done v) ∧
    (∀ code, Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .fail code) ∧
    (Xv.step q { mem, ctx, xmms, stack := fr :: rest } ≠ .trap) := by
  have hopt : ∀ (x : Option (Env × X86.Xmms × Memory)),
      (∀ (v : List Word × Memory), (match x with
        | some (ρ, xmms, mem) => (Sem.Step.next ({ mem, ctx, xmms, stack := { fr with pos := fr.pos + 1, env := ρ } :: rest } : Xv.State) false : Xv.XStep)
        | none => .stuck) ≠ .done v) ∧
      (∀ (c : Sem.Resource), (match x with
        | some (ρ, xmms, mem) => (Sem.Step.next ({ mem, ctx, xmms, stack := { fr with pos := fr.pos + 1, env := ρ } :: rest } : Xv.State) false : Xv.XStep)
        | none => .stuck) ≠ .fail c) ∧
      ((match x with
        | some (ρ, xmms, mem) => (Sem.Step.next ({ mem, ctx, xmms, stack := { fr with pos := fr.pos + 1, env := ρ } :: rest } : Xv.State) false : Xv.XStep)
        | none => .stuck) ≠ .trap) := by
    intro x; cases x with
    | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
    | some r => rcases r with ⟨_, _, _⟩; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
  by_cases hcall : ∃ g args dsts, b.body[fr.pos]'hlt = .call g args dsts
  · obtain ⟨g, args, dsts, hi⟩ := hcall
    unfold Xv.step; simp only [hf, hb, hlt, ↓reduceDIte, hi]
    cases hr : readAll fr.env args with
    | none =>
        simp only [bind, Option.bind_none]
        exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
    | some vals =>
        simp only [bind, Option.bind_some]
        cases Xv.enter q g vals <;>
          exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
  · have hnc : ∀ g args dsts, b.body[fr.pos]'hlt ≠ .call g args dsts := fun g args dsts h => hcall ⟨g, args, dsts, h⟩
    rw [step_noncall_eq hf hb hlt hnc]
    exact hopt _

private theorem term_step_opt {q : VProgram} {f f' : Func VReg} {b b' : Block VReg}
    {mem : Memory} {ctx : Word} {xmms₁ xmms₂ : X86.Xmms}
    {fr fr' : Frame} {rest rest' : List Frame} {s₁' : Xv.State} {c : Bool}
    {hnv : funcHasVec f = false} {dead : List VReg} {remap : Label → Label}
    {hz : remap 0 = 0} {hmo : ∀ t k, decide (remap t ≤ remap k) = decide (t ≤ k)}
    {hblks : ∀ l b, f.blocks[l]? = some b → BlockOptU8 dead remap f' l b}
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgram q).funcs[fr'.fn]? = some f')
    (hfn : fr'.fn = fr.fn) (hd : fr'.dsts = fr.dsts) (hxmSz : xmms₂.size = 16)
    (hb : f.blocks[fr.label]? = some b) (hb' : f'.blocks[fr'.label]? = some b')
    (hnotLt : ¬ fr.pos < b.body.size) (hnotLt' : ¬ fr'.pos < b'.body.size)
    (hterm : b'.term = mapTerm remap b.term)
    (havT : ∀ u ∈ b.term.uses, u ∉ dead) (havE : ∀ u ∈ b.term.edgeUses, u ∉ dead)
    (henv : EnvEq dead fr.env fr'.env)
    (hclk : ∀ t, decide (remap t ≤ fr'.label) = decide (t ≤ fr.label))
    (hrest : ListRel (FrameRel q false mem mem ctx) rest rest')
    (hs : Xv.step q { mem, ctx, xmms := xmms₁, stack := fr :: rest } = .next s₁' c) :
    ∃ s₂', Sem.Star (Xv.step (optProgram q)) { mem, ctx, xmms := xmms₂, stack := fr' :: rest' } c.toNat s₂' ∧
      StateRel q s₁' s₂' := by
  unfold Xv.step at hs; simp only [hfq, hb, hnotLt, ↓reduceDIte] at hs
  cases ht : b.term with
  | jmp e =>
      simp only [ht] at hs
      have havEdge : ∀ u ∈ e.args, u ∉ dead := fun u hu => havE u (by simp [ht, Term.edgeUses, Term.edges, hu])
      obtain ⟨s₂', hte', hrel'⟩ := takeEdge_opt (hnv := hnv) (hz := hz) (hmo := hmo) (hblks := hblks)
        hfq hfq' hfn hd hxmSz henv havEdge (hclk e.target) hrest hs
      refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
      unfold Xv.step; simp only [hfq', hb', hnotLt', ↓reduceDIte, hterm, ht, mapTerm]; exact hte'
  | jcc p pargs defs cond t e =>
      simp only [ht] at hs
      cases hj : execJcc p pargs defs cond fr.env mem ctx with
      | none => simp [hj] at hs
      | some res =>
          rcases res with ⟨ρ₁, mem₁', taken⟩
          simp only [hj] at hs
          have havP : ∀ u ∈ (Term.jcc p pargs defs cond ⟨0, []⟩ ⟨0, []⟩).uses, u ∉ dead := fun u hu =>
            havT u (by simpa [ht, Term.uses] using hu)
          obtain ⟨σ₁, hj', henv'⟩ := execJcc_congr henv havP hj
          cases taken with
          | true =>
              simp only [↓reduceIte] at hs
              have havEdge : ∀ u ∈ t.args, u ∉ dead := fun u hu => havE u (by simp [ht, Term.edgeUses, Term.edges, hu])
              obtain ⟨s₂', hte', hrel'⟩ := takeEdge_opt (hnv := hnv) (hz := hz) (hmo := hmo) (hblks := hblks)
                hfq hfq' hfn hd hxmSz henv' havEdge (hclk t.target)
                (stackRel_false_mem_irrel hrest) hs
              refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
              unfold Xv.step; simp only [hfq', hb', hnotLt', ↓reduceDIte, hterm, ht, mapTerm, hj', ↓reduceIte]; exact hte'
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs
              have havEdge : ∀ u ∈ e.args, u ∉ dead := fun u hu => havE u (by simp [ht, Term.edgeUses, Term.edges, hu])
              obtain ⟨s₂', hte', hrel'⟩ := takeEdge_opt (hnv := hnv) (hz := hz) (hmo := hmo) (hblks := hblks)
                hfq hfq' hfn hd hxmSz henv' havEdge (hclk e.target)
                (stackRel_false_mem_irrel hrest) hs
              refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
              unfold Xv.step; simp only [hfq', hb', hnotLt', ↓reduceDIte, hterm, ht, mapTerm, hj', Bool.false_eq_true, ↓reduceIte]; exact hte'
  | ret vs =>
      simp only [ht] at hs
      cases hr : readAll fr.env vs with
      | none => simp [hr] at hs
      | some vals =>
          have hr' : readAll fr'.env vs = some vals :=
            (readAll_congr henv fun u hu => havT u (by simp [ht, Term.uses, hu])).symm.trans hr
          simp only [hr] at hs
          cases rest with
          | nil => simp at hs
          | cons cl rs =>
              cases rest' with
              | nil => cases hrest
              | cons cl' rs' =>
                  cases hrest with
                  | cons hcl hrs =>
                      cases hbp : Lir.bindParams cl.env cl.dsts vals with
                      | none => simp [hbp] at hs
                      | some ρc =>
                          simp only [hbp, Sem.Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          obtain ⟨σc, hbp', hcl'⟩ := resume_caller_rel (mem := mem) hcl hbp
                          refine ⟨{ mem, ctx, xmms := X86.Xmms.empty, stack := { cl' with env := σc, dsts := [] } :: rs' },
                            Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcl', hrs⟩
                          unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, mapTerm, hr', hbp']
  | tail g args =>
      simp only [ht] at hs
      cases hr : readAll fr.env args with
      | none => simp [hr] at hs
      | some vals =>
          have hr' : readAll fr'.env args = some vals :=
            (readAll_congr henv fun u hu => havT u (by simp [ht, Term.uses, hu])).symm.trans hr
          simp only [hr, bind, Option.bind_some] at hs
          cases he : Xv.enter q g vals with
          | none => simp [he] at hs
          | some callee =>
              simp only [he, Sem.Step.next.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              obtain ⟨he', hcal⟩ := enter_rel mem ctx he
              refine ⟨{ mem, ctx, xmms := X86.Xmms.empty, stack := callee :: rest' },
                Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal, hrest⟩
              unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, mapTerm, hr', he']
  | fail _ => simp [ht] at hs
  | trap => simp [ht] at hs

private theorem inst_step_opt {q : VProgram} {f f' : Func VReg} {b b' : Block VReg}
    {mem : Memory} {ctx : Word} {xmms₁ xmms₂ : X86.Xmms}
    {fr fr' : Frame} {rest rest' : List Frame} {s₁' : Xv.State} {c : Bool}
    {hnv : funcHasVec f = false} {dead : List VReg}
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgram q).funcs[fr'.fn]? = some f')
    (hb : f.blocks[fr.label]? = some b) (hb' : f'.blocks[fr'.label]? = some b')
    (hlt : fr.pos < b.body.size) (hlt' : fr'.pos < b'.body.size)
    (hiEq : b'.body[fr'.pos]'hlt' = b.body[fr.pos]'hlt)
    (havI : ∀ u ∈ (b.body[fr.pos]'hlt).uses, u ∉ dead)
    (hxmSz : xmms₂.size = 16) (henv : EnvEq dead fr.env fr'.env)
    (hrest : ListRel (FrameRel q false mem mem ctx) rest rest')
    (hpostCall : ∀ g args dsts, b.body[fr.pos]'hlt = .call g args dsts →
      FrameRel q false mem mem ctx { fr with pos := fr.pos + 1, dsts } { fr' with pos := fr'.pos + 1, dsts })
    (hpostInst : ∀ ρ₁ σ₁ mem₁', EnvEq dead ρ₁ σ₁ →
      FrameRel q true mem₁' mem₁' ctx { fr with pos := fr.pos + 1, env := ρ₁ } { fr' with pos := fr'.pos + 1, env := σ₁ })
    (hs : Xv.step q { mem, ctx, xmms := xmms₁, stack := fr :: rest } = .next s₁' c) :
    ∃ s₂', Sem.Star (Xv.step (optProgram q)) { mem, ctx, xmms := xmms₂, stack := fr' :: rest' } c.toNat s₂' ∧
      StateRel q s₁' s₂' := by
  by_cases hcall : ∃ g args dsts, b.body[fr.pos]'hlt = .call g args dsts
  · obtain ⟨g, args, dsts, hi⟩ := hcall
    unfold Xv.step at hs; simp only [hfq, hb, hlt, ↓reduceDIte, hi] at hs
    cases hr : readAll fr.env args with
    | none => simp [hr] at hs
    | some vals =>
        have hr' : readAll fr'.env args = some vals :=
          (readAll_congr henv fun u hu => havI u (by simp [hi, Inst.uses, hu])).symm.trans hr
        simp only [hr, bind, Option.bind_some] at hs
        cases he : Xv.enter q g vals with
        | none => simp [he] at hs
        | some callee =>
            simp only [he, Sem.Step.next.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            obtain ⟨he', hcal⟩ := enter_rel mem ctx he
            refine ⟨{ mem, ctx, xmms := X86.Xmms.empty, stack := callee :: { fr' with pos := fr'.pos + 1, dsts } :: rest' },
              Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal,
              ListRel.cons (hpostCall g args dsts hi) hrest⟩
            unfold Xv.step; simp [hfq', hb', hlt', hiEq, hi, hr', he']
  · have hnc : ∀ g vs rs, b.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h => hcall ⟨g, vs, rs, h⟩
    have hnvI : ∀ vi, b.body[fr.pos]'hlt ≠ .vec vi := fun vi h => by
      have := funcHasVec_of_vec hb hlt h; rw [hnv] at this; cases this
    rw [step_noncall_eq hfq hb hlt hnc] at hs
    cases hx : (b.body[fr.pos]'hlt).execXmm fr.env xmms₁ mem ctx (ExternSpec.defaultEnv q.externs) with
    | none => simp [hx] at hs
    | some res =>
        rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
        simp only [hx, Sem.Step.next.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        obtain ⟨hex, _⟩ := execXmm_to_exec hnvI hx
        obtain ⟨σ₁, hex', henv'⟩ := inst_exec_congr henv havI hex
        have hx2 := execXmm_of_exec' (xmms := xmms₂) hex'
        refine ⟨{ mem := mem₁', ctx, xmms := xmmAfter (b.body[fr.pos]'hlt) xmms₂,
                  stack := { fr' with pos := fr'.pos + 1, env := σ₁ } :: rest' },
          Sem.Star.single ?_, rfl, xmmAfter_size _ hxmSz,
          (fun hhv => by simp [hfq, hnv] at hhv), hpostInst ρ₁ σ₁ mem₁' henv',
          stackRel_false_mem_irrel hrest⟩
        rw [step_noncall_eq hfq' hb' hlt' (fun g a d h => hnc g a d (hiEq.symm.trans h)), hiEq, optProgram_externs, hx2]

private theorem optProgram_lockstep_next (q : VProgram) :
    ∀ {s₁ s₂ s₁' c}, StateRel q s₁ s₂ → Xv.step q s₁ = .next s₁' c →
      ∃ s₂', Sem.Star (Xv.step (optProgram q)) s₂ c.toNat s₂' ∧ StateRel q s₁' s₂' := by
  intro s₁ s₂ s₁' c hrel hs
  obtain ⟨mem₁, ctx₁, xmms₁, stack₁⟩ := s₁
  obtain ⟨mem₂, ctx₂, xmms₂, stack₂⟩ := s₂
  obtain ⟨hctx, hxmSz, hxm, hstk⟩ := hrel
  simp only at hctx hxmSz hxm hstk; subst ctx₂
  cases stack₁ with
  | nil => simp [Xv.step] at hs
  | cons fr rest =>
      cases stack₂ with
      | nil => cases hstk
      | cons fr' rest' =>
          obtain ⟨hfr, hrest⟩ := hstk
          obtain ⟨hfn, hd, f, f', hfq, hfq', hcase⟩ := hfr
          rcases hcase with ⟨hfeq, hfreq, hmeq⟩ | ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, hbcase⟩
          · -- Unchanged function
            have hmeq := hmeq rfl; subst hmeq
            rcases hfreq.symm with rfl; rcases hfeq.symm with rfl
            cases hbl : f.blocks[fr.label]? with
            | none => unfold Xv.step at hs; simp [hfq, hbl] at hs
            | some blk =>
                by_cases hlt : fr.pos < blk.body.size
                · by_cases hcall : ∃ g args dsts, blk.body[fr.pos]'hlt = .call g args dsts
                  · obtain ⟨g, args, dsts, hi⟩ := hcall
                    unfold Xv.step at hs; simp only [hfq, hbl, hlt, ↓reduceDIte, hi] at hs
                    cases hr : readAll fr.env args with
                    | none => simp [hr] at hs
                    | some vals =>
                        simp only [hr, bind, Option.bind_some] at hs
                        cases he : Xv.enter q g vals with
                        | none => simp [he] at hs
                        | some callee =>
                            simp only [he, Sem.Step.next.injEq] at hs
                            obtain ⟨rfl, rfl⟩ := hs
                            obtain ⟨he', hcal⟩ := enter_rel mem₁ ctx₁ he
                            refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                      stack := callee :: { fr with pos := fr.pos + 1, dsts } :: rest' },
                              Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal,
                              ListRel.cons ⟨rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun hc => nomatch hc⟩⟩ hrest⟩
                            unfold Xv.step; simp [hfq', hbl, hlt, hi, hr, he']
                  · have hnc : ∀ g vs rs, blk.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h => hcall ⟨g, vs, rs, h⟩
                    rw [step_noncall_eq hfq hbl hlt hnc] at hs
                    by_cases hvec : ∃ vi, blk.body[fr.pos]'hlt = .vec vi
                    · obtain ⟨vi, hi⟩ := hvec
                      have hxmeq : xmms₁ = xmms₂ := hxm (by simp [hfq, funcHasVec_of_vec hbl hlt hi])
                      subst hxmeq
                      rw [hi] at hs; simp only [Inst.execXmm] at hs
                      cases hvx : vi.exec fr.env xmms₁ mem₁ ctx₁ with
                      | none => simp [hvx] at hs
                      | some res =>
                          rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                          simp only [hvx, Sem.Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          have hsz' : xmms₁'.size = 16 := execXmm_preserves_size (ext := ExternSpec.ExternEnv.empty) hxmSz (i := .vec vi) hvx
                          refine ⟨{ mem := mem₁', ctx := ctx₁, xmms := xmms₁',
                                    stack := { fr with pos := fr.pos + 1, env := ρ₁ } :: rest' },
                            Sem.Star.single ?_, rfl, hsz', fun _ => rfl,
                            ⟨rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun _ => rfl⟩⟩,
                            stackRel_false_mem_irrel hrest⟩
                          rw [step_noncall_eq hfq' hbl hlt hnc, hi]; simp [Inst.execXmm, hvx]
                    · have hnvI : ∀ vi, blk.body[fr.pos]'hlt ≠ .vec vi := fun vi h => hvec ⟨vi, h⟩
                      cases hx : (blk.body[fr.pos]'hlt).execXmm fr.env xmms₁ mem₁ ctx₁ (ExternSpec.defaultEnv q.externs) with
                      | none => simp [hx] at hs
                      | some res =>
                          rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                          simp only [hx, Sem.Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          obtain ⟨hex, rfl⟩ := execXmm_to_exec hnvI hx
                          have hx2 := execXmm_of_exec' (xmms := xmms₂) hex
                          refine ⟨{ mem := mem₁', ctx := ctx₁, xmms := xmmAfter (blk.body[fr.pos]'hlt) xmms₂,
                                    stack := { fr with pos := fr.pos + 1, env := ρ₁ } :: rest' },
                            Sem.Star.single ?_, rfl, xmmAfter_size _ hxmSz, (fun h => by rw [hxm h]),
                            ⟨rfl, rfl, f, f, hfq, hfq', .inl ⟨rfl, rfl, fun _ => rfl⟩⟩,
                            stackRel_false_mem_irrel hrest⟩
                          rw [step_noncall_eq hfq' hbl hlt hnc, optProgram_externs, hx2]
                · unfold Xv.step at hs; simp only [hfq, hbl, hlt, ↓reduceDIte] at hs
                  cases ht : blk.term with
                  | jmp e =>
                      simp only [ht] at hs
                      obtain ⟨s₂', hte', hrel'⟩ :=
                        takeEdge_same
                          (s₁ := { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest })
                          (s₂ := { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr :: rest' })
                          hfq hfq' rfl rfl rfl hxmSz hxm hrest hs
                      refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
                      unfold Xv.step; simp only [hfq', hbl, hlt, ↓reduceDIte, ht]; exact hte'
                  | jcc p pargs defs cond t e =>
                      simp only [ht] at hs
                      cases hj : execJcc p pargs defs cond fr.env mem₁ ctx₁ with
                      | none => simp [hj] at hs
                      | some res =>
                          rcases res with ⟨ρ₁, mem₁', taken⟩
                          simp only [hj] at hs
                          obtain ⟨s₂', hte', hrel'⟩ :=
                            takeEdge_same
                              (s₁ := { mem := mem₁', ctx := ctx₁, xmms := xmms₁, stack := fr :: rest })
                              (s₂ := { mem := mem₁', ctx := ctx₁, xmms := xmms₂, stack := fr :: rest' })
                              hfq hfq' rfl rfl rfl hxmSz hxm (stackRel_false_mem_irrel hrest) hs
                          refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
                          unfold Xv.step; simp only [hfq', hbl, hlt, ↓reduceDIte, ht, hj]; exact hte'
                  | ret vs =>
                      simp only [ht] at hs
                      cases hr : readAll fr.env vs with
                      | none => simp [hr] at hs
                      | some vals =>
                          simp only [hr] at hs
                          cases rest with
                          | nil => simp at hs
                          | cons cl rs =>
                              cases rest' with
                              | nil => cases hrest
                              | cons cl' rs' =>
                                  cases hrest with
                                  | cons hcl hrs =>
                                      cases hbp : Lir.bindParams cl.env cl.dsts vals with
                                      | none => simp [hbp] at hs
                                      | some ρc =>
                                          simp only [hbp, Sem.Step.next.injEq] at hs
                                          obtain ⟨rfl, rfl⟩ := hs
                                          obtain ⟨σc, hbp', hcl'⟩ := resume_caller_rel (mem := mem₁) hcl hbp
                                          refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty,
                                                    stack := { cl' with env := σc, dsts := [] } :: rs' },
                                            Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcl', hrs⟩
                                          unfold Xv.step; simp [hfq', hbl, hlt, ht, hr, hbp']
                  | tail g args =>
                      simp only [ht] at hs
                      cases hr : readAll fr.env args with
                      | none => simp [hr] at hs
                      | some vals =>
                          simp only [hr, bind, Option.bind_some] at hs
                          cases he : Xv.enter q g vals with
                          | none => simp [he] at hs
                          | some callee =>
                              simp only [he, Sem.Step.next.injEq] at hs
                              obtain ⟨rfl, rfl⟩ := hs
                              obtain ⟨he', hcal⟩ := enter_rel mem₁ ctx₁ he
                              refine ⟨{ mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty, stack := callee :: rest' },
                                Sem.Star.single ?_, rfl, X86.Xmms.size_empty, fun _ => rfl, hcal, hrest⟩
                              unfold Xv.step; simp [hfq', hbl, hlt, ht, hr, he']
                  | fail _ => simp [ht] at hs
                  | trap => simp [ht] at hs
          · -- Optimized function
            rcases hbcase with
              ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, hpos, henv, hmeq⟩ |
              ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havSr2, havS, havT, havE, hposCase⟩ |
              ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb, hposCase⟩
            · -- Case 1: unchanged block
              have hmeq := hmeq rfl; subst hmeq
              have hb'' : f'.blocks[fr'.label]? = some b' := hl'.symm ▸ hb'
              by_cases hlt : fr.pos < b.body.size
              · have hlt' : fr'.pos < b'.body.size := by rw [hpos, hbd]; exact hlt
                have hiEq : b'.body[fr'.pos]'hlt' = b.body[fr.pos]'hlt := by simp [hpos, hbd]
                exact inst_step_opt (hnv := hnv) (dead := dead) hfq hfq' hb hb'' hlt hlt' hiEq
                  (havB _ (Array.mem_toList_iff.2 (Array.getElem_mem hlt))) hxmSz henv hrest
                  (fun _ _ _ _ => ⟨hfn, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inl ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, by simp [hpos], henv, fun hc => nomatch hc⟩⟩⟩)
                  (fun _ _ _ henv' => ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inl ⟨b', hb', hl', hp, hbd, ht, havB, havT, havE, by simp [hpos], henv', fun _ => rfl⟩⟩⟩) hs
              · exact term_step_opt (hnv := hnv) (dead := dead) (remap := remap) (hz := hz) (hmo := hmo)
                  (hblks := hblks) hfq hfq' hfn hd hxmSz hb hb'' hlt (by rw [hpos, hbd]; exact hlt)
                  ht havT havE henv (fun t => hl'.symm ▸ hmo t fr.label) hrest hs
            · -- Case 2: unguarded vectorized block (memory SLP or `bytesEq16`)
              have hb'' : f'.blocks[fr'.label]? = some b' := hl'.symm ▸ hb'
              have hsz1 : b.body.size = sp.pfx.length + sp.slice.length + sp.sfx.length := by
                have := congrArg List.length h1; simpa [List.length_append, Nat.add_assoc] using this
              have hsz2 : b'.body.size = sp.pfx.length + sp.vec.length + sp.sfx.length := by
                have := congrArg List.length h2; simpa [List.length_append, Nat.add_assoc] using this
              rcases hposCase with ⟨hltP, _, hpos, henv, hmeq⟩ |
                ⟨_, hgeP, hltS, hpos, ρ₀, henv₀, hexTake⟩ |
                ⟨hgeE, hpos, henv, hmeq⟩
              · -- 2a: prefix
                have hltP' := hltP rfl; have hmeq := hmeq rfl; subst hmeq
                have hlt : fr.pos < b.body.size := by omega
                have hlt' : fr'.pos < b'.body.size := by omega
                have hi1 : b.body[fr.pos]'hlt = sp.pfx[fr.pos]'hltP' := by
                  have : b.body.toList[fr.pos]'(by simpa using hlt) = sp.pfx[fr.pos]'hltP' := by
                    simp [h1, List.append_assoc, List.getElem_append_left hltP']
                  simpa using this
                have hi2 : b'.body[fr'.pos]'hlt' = sp.pfx[fr.pos]'hltP' := by
                  have : b'.body.toList[fr'.pos]'(by simpa using hlt') = sp.pfx[fr.pos]'hltP' := by
                    simp [h2, hpos, List.append_assoc, List.getElem_append_left hltP']
                  simpa using this
                exact inst_step_opt (hnv := hnv) (dead := dead) hfq hfq' hb hb'' hlt hlt'
                  (hi2.trans hi1.symm) (by rw [hi1]; exact havP _ (List.getElem_mem hltP'))
                  hxmSz henv hrest
                  (fun _ _ _ _ => ⟨hfn, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havSr2, havS, havT, havE,
                      .inl ⟨(fun hc => nomatch hc), (by dsimp only; omega), (by dsimp only; omega), henv, (fun hc => nomatch hc)⟩⟩)⟩⟩)
                  (fun ρ₁ σ₁ mem₁' henv' => ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havSr2, havS, havT, havE,
                      if hltNext : fr.pos + 1 < sp.pfx.length then
                        .inl ⟨fun _ => hltNext, (by dsimp only; omega), (by dsimp only; omega), henv', fun _ => rfl⟩
                      else
                        .inr (.inl ⟨rfl, (by dsimp only; omega), (by dsimp only; omega), (by dsimp only; omega), ρ₁, henv',
                          (by dsimp only; have h0 : fr.pos + 1 - sp.pfx.length = 0 := (by omega); simp [h0])⟩)⟩)⟩⟩) hs
              · -- 2b: inside slice (stutter until final step, then fire `sp.vec` in 0 clock ticks)
                have hlt : fr.pos < b.body.size := by omega
                have hkLt : fr.pos - sp.pfx.length < sp.slice.length := by omega
                have hiS : b.body[fr.pos]'hlt = sp.slice[fr.pos - sp.pfx.length]'hkLt := by
                  have h1' : b.body.toList[fr.pos]? = some (sp.slice[fr.pos - sp.pfx.length]'hkLt) := by
                    rw [h1, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
                        List.getElem?_eq_getElem hkLt]
                  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1'; exact h1'
                have hncSlice : ∀ i ∈ sp.slice, ∀ g vs rs, i ≠ .call g vs rs := by
                  rcases hval with ⟨hv, _⟩ | ⟨hv, _⟩
                  · exact no_call_in_u8_slice hv
                  · exact no_call_in_eq16_slice hv
                have hneSlice : ∀ i ∈ sp.slice, ∀ id vs rs, i ≠ .externCall id vs rs := by
                  rcases hval with ⟨hv, _⟩ | ⟨hv, _⟩
                  · exact no_extern_in_u8_slice hv
                  · exact no_extern_in_eq16_slice hv
                have hnc : ∀ g vs rs, b.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h =>
                  hncSlice _ (List.getElem_mem hkLt) g vs rs (hiS.symm.trans h)
                have hnvI : ∀ vi, b.body[fr.pos]'hlt ≠ .vec vi := fun vi h => by
                  have := funcHasVec_of_vec hb hlt h; rw [hnv] at this; cases this
                rw [step_noncall_eq hfq hb hlt hnc] at hs
                cases hx : (b.body[fr.pos]'hlt).execXmm fr.env xmms₁ mem₁ ctx₁ (ExternSpec.defaultEnv q.externs) with
                | none => simp [hx] at hs
                | some res =>
                    rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                    simp only [hx, Sem.Step.next.injEq] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨hex1, _⟩ := execXmm_to_exec hnvI hx
                    rw [hiS] at hex1
                    have hex1' := exec_to_empty (hneSlice _ (List.getElem_mem hkLt)) hex1
                    have hexNext := execSeq_take_succ hkLt hexTake hex1'
                    by_cases hlast : fr.pos + 1 < sp.pfx.length + sp.slice.length
                    · have hsub : fr.pos + 1 - sp.pfx.length = (fr.pos - sp.pfx.length) + 1 := by omega
                      refine ⟨{ mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' },
                        Sem.Star.refl _, rfl, hxmSz, (fun hhv => by simp [hfq, hnv] at hhv),
                        ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                          .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havSr2, havS, havT, havE,
                            .inr (.inl ⟨rfl, (by dsimp only; omega), hlast, hpos, ρ₀, henv₀, hsub.symm ▸ hexNext⟩)⟩)⟩⟩,
                        stackRel_false_mem_irrel hrest⟩
                    · have hfull : sp.slice.take (fr.pos - sp.pfx.length + 1) = sp.slice :=
                        List.take_of_length_le (by omega)
                      rw [hfull] at hexNext
                      have hvecRes : ∃ σ' xmms₂',
                          execInstSeqXmm fr'.env xmms₂ mem₂ ctx₁ sp.vec = some (σ', xmms₂', mem₁') ∧
                          xmms₂'.size = 16 ∧ EnvEq dead ρ₁ σ' ∧
                          (∀ i ∈ sp.vec, ∀ g vs rs, i ≠ .call g vs rs) := by
                        rcases hval with ⟨hvalU8, hneDst⟩ | ⟨hvalEq, _, hsrc16, hsrc216⟩
                        · obtain ⟨_, _, _, _, _, _, _, hvecFn⟩ :=
                            validateU8Slice_sound hvalU8 hds (havD hneDst) havSr havSr2 hxmSz henv₀ hexNext
                          obtain ⟨σ', xmms₂', hvecEx, hxmSz', henvEnd⟩ := hvecFn (.inl rfl)
                          exact ⟨σ', xmms₂', hvecEx, hxmSz', henvEnd, no_call_in_u8_vec hvalU8⟩
                        · obtain ⟨σ', xmms₂', hvecEx, hxmSz', henvEnd⟩ :=
                            validateEq16Slice_sound hvalEq hds (havSr (by omega)) (havSr2 (by omega)) hxmSz henv₀ hexNext
                          exact ⟨σ', xmms₂', hvecEx, hxmSz', henvEnd, no_call_in_eq16_vec hvalEq⟩
                      obtain ⟨σ', xmms₂', hvecEx, hxmSz', henvEnd, hncVec⟩ := hvecRes
                      have hbodyDrop : b'.body.toList = sp.pfx ++ sp.vec ++
                          b'.body.toList.drop (sp.pfx.length + sp.vec.length) := by
                        rw [h2]; congr 1
                        rw [List.drop_append_of_le_length (by simp)]
                        have hlenEq : (sp.pfx ++ sp.vec).length = sp.pfx.length + sp.vec.length := by simp
                        rw [← hlenEq]; simp
                      have hstar := star_execInstSeqXmm (rest := rest') hfq' hb'' sp.pfx.length sp.pfx
                        fr'.env σ' xmms₂ xmms₂' mem₂ mem₁' hbodyDrop rfl hncVec hvecEx
                      have hfrEq : { fr' with pos := sp.pfx.length, env := fr'.env } = fr' := by
                        cases fr'; simp only at hpos; subst hpos; rfl
                      rw [hfrEq] at hstar
                      refine ⟨_, hstar, rfl, hxmSz', (fun hhv => by simp [hfq, hnv] at hhv),
                        ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                          .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havSr2, havS, havT, havE,
                            .inr (.inr ⟨(by dsimp only; omega), (by dsimp only; omega), henvEnd, fun _ => rfl⟩)⟩)⟩⟩,
                        stackRel_false_mem_irrel hrest⟩
              · -- 2c: suffix & terminator
                have hmeq := hmeq rfl; subst hmeq
                by_cases hlt : fr.pos < b.body.size
                · have hlt' : fr'.pos < b'.body.size := by omega
                  have hsIdx : fr.pos - (sp.pfx.length + sp.slice.length) < sp.sfx.length := by omega
                  have hi1 : b.body[fr.pos]'hlt = sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx := by
                    have h1' : b.body.toList[fr.pos]? = some (sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx) := by
                      rw [h1, List.getElem?_append_right (by simp; omega), List.length_append, List.getElem?_eq_getElem hsIdx]
                    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1'; exact h1'
                  have hi2 : b'.body[fr'.pos]'hlt' = sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx := by
                    have h2' : b'.body.toList[fr'.pos]? = some (sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx) := by
                      rw [h2, List.getElem?_append_right (by simp; omega)]
                      have : fr'.pos - (sp.pfx ++ sp.vec).length = fr.pos - (sp.pfx.length + sp.slice.length) := by
                        simp; omega
                      rw [this, List.getElem?_eq_getElem hsIdx]
                    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt', Option.some.injEq] at h2'; exact h2'
                  exact inst_step_opt (hnv := hnv) (dead := dead) hfq hfq' hb hb'' hlt hlt'
                    (hi2.trans hi1.symm) (by rw [hi1]; exact havS _ (List.getElem_mem hsIdx))
                    hxmSz henv hrest
                    (fun _ _ _ _ => ⟨hfn, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                      .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havSr2, havS, havT, havE,
                        .inr (.inr ⟨(by dsimp only; omega), (by dsimp only; omega), henv, fun hc => nomatch hc⟩)⟩)⟩⟩)
                    (fun _ _ _ henv' => ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                      .inr (.inl ⟨b', sp, hb', hl', hp, ht, h1, h2, hlen, hval, hds, havP, havD, havSr, havSr2, havS, havT, havE,
                        .inr (.inr ⟨(by dsimp only; omega), (by dsimp only; omega), henv', fun _ => rfl⟩)⟩)⟩⟩) hs
                · exact term_step_opt (hnv := hnv) (dead := dead) (remap := remap) (hz := hz) (hmo := hmo)
                    (hblks := hblks) hfq hfq' hfn hd hxmSz hb hb'' hlt (by omega)
                    ht havT havE henv (fun t => hl'.symm ▸ hmo t fr.label) hrest hs
            · -- Case 3: guarded 4-block split (`bGuard -> {bFast, bSlow} -> bJoin`)
              have ⟨hr0, hrJ, hG, hF, hS, hJ, hpG, hpF, hpS, hpJ,
                h1, h2G, h2F, h2S, h2J, htG, htF, htS, htJ, hlen, hval, hds, ht1, ht2, ht3, h12, h13, h23,
                havP, havD, havSr, havSr2, havS, havT, havE⟩ := hgb
              have hsz1 : b.body.size = sp.pfx.length + sp.slice.length + sp.sfx.length := by
                have := congrArg List.length h1; simpa [List.length_append, Nat.add_assoc] using this
              have hszG : bG.body.size = sp.pfx.length + 3 := by
                have := congrArg List.length h2G; simpa [List.length_append, guardInstsU8] using this
              have hszF : bF.body.size = sp.vec.length := by
                have := congrArg List.length h2F; simpa using this
              have hszS : bS.body.size = sp.slice.length := by
                have := congrArg List.length h2S; simpa using this
              have hszJ : bJ.body.size = sp.sfx.length := by
                have := congrArg List.length h2J; simpa using this
              rcases hposCase with ⟨hltP, _, hl', hpos, henv, hmeq⟩ |
                ⟨_, hgeP, hltS, hl', hpos, ρ₀, henv₀, hexTake⟩ |
                ⟨hgeE, hl', hpos, henv, hmeq⟩
              · -- 3a: prefix inside `bGuard`
                have hltP' := hltP rfl; have hmeq := hmeq rfl; subst hmeq
                have hbG' : f'.blocks[fr'.label]? = some bG := hl'.symm ▸ hG
                have hlt : fr.pos < b.body.size := by omega
                have hlt' : fr'.pos < bG.body.size := by omega
                have hi1 : b.body[fr.pos]'hlt = sp.pfx[fr.pos]'hltP' := by
                  have : b.body.toList[fr.pos]'(by simpa using hlt) = sp.pfx[fr.pos]'hltP' := by
                    simp [h1, List.append_assoc, List.getElem_append_left hltP']
                  simpa using this
                have hi2 : bG.body[fr'.pos]'hlt' = sp.pfx[fr.pos]'hltP' := by
                  have : bG.body.toList[fr'.pos]'(by simpa using hlt') = sp.pfx[fr.pos]'hltP' := by
                    simp [h2G, hpos, List.getElem_append_left hltP']
                  simpa using this
                exact inst_step_opt (hnv := hnv) (dead := dead) hfq hfq' hb hbG' hlt hlt'
                  (hi2.trans hi1.symm) (by rw [hi1]; exact havP _ (List.getElem_mem hltP'))
                  hxmSz henv hrest
                  (fun _ _ _ _ => ⟨hfn, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
                      .inl ⟨(fun hc => nomatch hc), (by dsimp only; omega), hl', (by dsimp only; omega), henv, (fun hc => nomatch hc)⟩⟩)⟩⟩)
                  (fun ρ₁ σ₁ mem₁' henv' => ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                    .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
                      if hltNext : fr.pos + 1 < sp.pfx.length then
                        .inl ⟨fun _ => hltNext, (by dsimp only; omega), hl', (by dsimp only; omega), henv', fun _ => rfl⟩
                      else
                        .inr (.inl ⟨rfl, (by dsimp only; omega), (by dsimp only; omega), hl', (by dsimp only; omega), ρ₁, henv',
                          (by dsimp only; have h0 : fr.pos + 1 - sp.pfx.length = 0 := (by omega); simp [h0])⟩)⟩)⟩⟩) hs
              · -- 3b: inside slice (stutter, then fire guard + fast/slow + join in 0 clock ticks!)
                have hlt : fr.pos < b.body.size := by omega
                have hkLt : fr.pos - sp.pfx.length < sp.slice.length := by omega
                have hiS : b.body[fr.pos]'hlt = sp.slice[fr.pos - sp.pfx.length]'hkLt := by
                  have h1' : b.body.toList[fr.pos]? = some (sp.slice[fr.pos - sp.pfx.length]'hkLt) := by
                    rw [h1, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
                        List.getElem?_eq_getElem hkLt]
                  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1'; exact h1'
                have hnc : ∀ g vs rs, b.body[fr.pos]'hlt ≠ .call g vs rs := fun g vs rs h =>
                  no_call_in_u8_slice hval _ (List.getElem_mem hkLt) g vs rs (hiS.symm.trans h)
                have hnvI : ∀ vi, b.body[fr.pos]'hlt ≠ .vec vi := fun vi h => by
                  have := funcHasVec_of_vec hb hlt h; rw [hnv] at this; cases this
                rw [step_noncall_eq hfq hb hlt hnc] at hs
                cases hx : (b.body[fr.pos]'hlt).execXmm fr.env xmms₁ mem₁ ctx₁ (ExternSpec.defaultEnv q.externs) with
                | none => simp [hx] at hs
                | some res =>
                    rcases res with ⟨ρ₁, xmms₁', mem₁'⟩
                    simp only [hx, Sem.Step.next.injEq] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨hex1, _⟩ := execXmm_to_exec hnvI hx
                    rw [hiS] at hex1
                    have hex1' := exec_to_empty (no_extern_in_u8_slice hval _ (List.getElem_mem hkLt)) hex1
                    have hexNext := execSeq_take_succ hkLt hexTake hex1'
                    by_cases hlast : fr.pos + 1 < sp.pfx.length + sp.slice.length
                    · have hsub : fr.pos + 1 - sp.pfx.length = (fr.pos - sp.pfx.length) + 1 := by omega
                      refine ⟨{ mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' },
                        Sem.Star.refl _, rfl, hxmSz, (fun hhv => by simp [hfq, hnv] at hhv),
                        ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                          .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
                            .inr (.inl ⟨rfl, (by dsimp only; omega), hlast, hl', hpos, ρ₀, henv₀, hsub.symm ▸ hexNext⟩)⟩)⟩⟩,
                        stackRel_false_mem_irrel hrest⟩
                    · have hfull : sp.slice.take (fr.pos - sp.pfx.length + 1) = sp.slice :=
                        List.take_of_length_le (by omega)
                      rw [hfull] at hexNext
                      obtain ⟨hokL, hneDst, hsrcPosFn⟩ := validateU8Slice_props hval
                      have hsrcPos : sp.layout.srcCount ≠ 0 := hsrcPosFn rfl
                      obtain ⟨dstP, srcP, _, hdstρ, hdstσ, hsrcBoth, _, _⟩ :=
                        validateU8Slice_sound hval hds (havD hneDst) havSr havSr2 hxmSz henv₀ hexNext
                      obtain ⟨_, hsrcσ⟩ := hsrcBoth hsrcPos
                      -- Step 1: Execute `guardInstsU8` (3 steps in `bGuard`, 0 clock ticks)
                      let dstEnd := dstP + X86.signExtend32 sp.layout.guardDstEndAmode.disp.toUInt32
                      let srcStart := srcP + X86.signExtend32 sp.layout.guardSrcStartAmode.disp.toUInt32
                      let ρg := ((fr'.env.insert t1 dstEnd).insert t2 srcStart).insert t3 (dstEnd - srcStart)
                      have hguardEx : execSeq fr'.env mem₂ ctx₁ (guardInstsU8 sp.layout t1 t2 t3) = some (ρg, mem₂) :=
                        guardInstsU8_exec hdstσ hsrcσ (fun h => havSr hsrcPos t1 h ht1) h12
                      have hbG' : f'.blocks[fr'.label]? = some bG := hl'.symm ▸ hG
                      have hGdrop : bG.body.toList = sp.pfx ++ guardInstsU8 sp.layout t1 t2 t3 ++
                          bG.body.toList.drop (sp.pfx.length + (guardInstsU8 sp.layout t1 t2 t3).length) := by
                        rw [h2G]; simp [guardInstsU8]
                      have hGnc : ∀ i ∈ guardInstsU8 sp.layout t1 t2 t3, ∀ g a d, i ≠ .call g a d := by
                        intro i hi; simp only [guardInstsU8, List.mem_cons, List.not_mem_nil, or_false] at hi
                        rcases hi with rfl | rfl | rfl <;> (intro _ _ _ h; cases h)
                      obtain ⟨xmmsG, hxmSzG, hstarG⟩ :=
                        star_execSeq (rest := rest') hfq' hbG' sp.pfx.length sp.pfx fr'.env ρg xmms₂ mem₂ mem₂
                          hxmSz hGdrop rfl hGnc hguardEx
                      have hfrEq : { fr' with pos := sp.pfx.length, env := fr'.env } = fr' := by
                        cases fr'; simp only at hpos; subst hpos; rfl
                      rw [hfrEq] at hstarG
                      have henvG : EnvEq dead ρ₀ ρg := by
                        intro u hu
                        have hu1 : t1 ≠ u := fun h => hu (h ▸ ht1)
                        have hu2 : t2 ≠ u := fun h => hu (h ▸ ht2)
                        have hu3 : t3 ≠ u := fun h => hu (h ▸ ht3)
                        rw [env_insert_ne hu3, env_insert_ne hu2, env_insert_ne hu1]
                        exact henv₀ u hu
                      -- Step 2: Execute `guardTermU8` (1 step, 0 clock ticks since `l+1 > l` and `l+2 > l`)
                      have hjcc := guardTermU8_exec (L := sp.layout) (t3 := t3) (ρ := ρg) (mem := mem₂) (ctx := ctx₁)
                        (diff := dstEnd - srcStart) hokL hneDst hsrcPos (by simp [ρg])
                      have hnotLtG : ¬ (sp.pfx.length + (guardInstsU8 sp.layout t1 t2 t3).length < bG.body.size) := by
                        simp [guardInstsU8, hszG]
                      by_cases hguardPass : sp.layout.dstSpan + sp.layout.srcSpan - 1 ≤ (dstEnd - srcStart).toNat
                      · -- Fast path: jump to `bFast` (`l + 1`), execute `sp.vec`, jump to `bJoin` (`l + 3`)
                        have hstepJcc : Xv.step (optProgram q)
                            { mem := mem₂, ctx := ctx₁, xmms := xmmsG,
                              stack := { fr' with pos := sp.pfx.length + (guardInstsU8 sp.layout t1 t2 t3).length, env := ρg } :: rest' } =
                            .next { mem := mem₂, ctx := ctx₁, xmms := xmmsG,
                                    stack := { fr' with label := fr.label + 1, pos := 0, env := ρg } :: rest' } false := by
                          unfold Xv.step
                          simp only [hfq', hl', hG, hnotLtG, ↓reduceDIte, htG, guardTermU8, hjcc, hguardPass,
                            decide_true, ↓reduceIte, Xv.takeEdge, readAll, List.mapM_nil, pure, hF, hpF,
                            Lir.bindParams]
                          have hclkF : decide (fr.label + 1 ≤ fr.label) = false := by simp
                          rw [hclkF]
                        have hdisj : DstSrcDisjointU8 sp.layout dstP srcP :=
                          dstSrcDisjointU8_of_guard hokL hneDst hsrcPos hguardPass
                        obtain ⟨dstP', srcP', _, hdstρ', _, hsrcBoth', _, hvecFnG⟩ :=
                          validateU8Slice_sound hval hds (havD hneDst) havSr havSr2 hxmSzG henvG hexNext
                        have hdpEq : dstP' = dstP := by rw [hdstρ] at hdstρ'; cases hdstρ'; rfl
                        have hspEq : srcP' = srcP := by
                          have h1 := (hsrcBoth hsrcPos).1; have h2 := (hsrcBoth' hsrcPos).1
                          rw [h1] at h2; cases h2; rfl
                        subst hdpEq; subst hspEq
                        obtain ⟨σF, xmmsF, hvecEx, hxmSzF, henvEnd⟩ := hvecFnG (.inr hdisj)
                        have hFdrop : bF.body.toList = [] ++ sp.vec ++
                            bF.body.toList.drop (([] : List (Inst VReg)).length + sp.vec.length) := by
                          rw [h2F]; simp
                        have hstarF := star_execInstSeqXmm (fr := { fr' with label := fr.label + 1, pos := 0, env := ρg })
                          (rest := rest') hfq' hF 0 [] ρg σF xmmsG xmmsF mem₂ mem₁' hFdrop rfl
                          (no_call_in_u8_vec hval) hvecEx
                        have hnotLtF : ¬ (0 + sp.vec.length < bF.body.size) := by omega
                        have hstepJmpF : Xv.step (optProgram q)
                            { mem := mem₁', ctx := ctx₁, xmms := xmmsF,
                              stack := { fr' with label := fr.label + 1, pos := 0 + sp.vec.length, env := σF } :: rest' } =
                            .next { mem := mem₁', ctx := ctx₁, xmms := xmmsF,
                                    stack := { fr' with label := fr.label + 3, pos := 0, env := σF } :: rest' } false := by
                          unfold Xv.step
                          simp only [hfq', hF, hnotLtF, ↓reduceDIte, htF, Xv.takeEdge, readAll,
                            List.mapM_nil, pure, hJ, hpJ, Lir.bindParams]
                          have hclkJ : decide (fr.label + 3 ≤ fr.label + 1) = false := by simp
                          rw [hclkJ]
                        have hstarAll : Sem.Star (Xv.step (optProgram q))
                            { mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } 0
                            { mem := mem₁', ctx := ctx₁, xmms := xmmsF,
                              stack := { fr' with label := fr.label + 3, pos := 0, env := σF } :: rest' } :=
                          hstarG.trans (Sem.Star.free hstepJcc (hstarF.trans (Sem.Star.single hstepJmpF)))
                        refine ⟨_, hstarAll, rfl, hxmSzF, (fun hhv => by simp [hfq, hnv] at hhv),
                          ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                            .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
                              .inr (.inr ⟨(by dsimp only; omega), rfl, (by dsimp only; omega), henvEnd, fun _ => rfl⟩)⟩)⟩⟩,
                          stackRel_false_mem_irrel hrest⟩
                      · -- Slow path: jump to `bSlow` (`l + 2`), execute `sp.slice`, jump to `bJoin` (`l + 3`)
                        have hstepJcc : Xv.step (optProgram q)
                            { mem := mem₂, ctx := ctx₁, xmms := xmmsG,
                              stack := { fr' with pos := sp.pfx.length + (guardInstsU8 sp.layout t1 t2 t3).length, env := ρg } :: rest' } =
                            .next { mem := mem₂, ctx := ctx₁, xmms := xmmsG,
                                    stack := { fr' with label := fr.label + 2, pos := 0, env := ρg } :: rest' } false := by
                          unfold Xv.step
                          simp only [hfq', hl', hG, hnotLtG, ↓reduceDIte, htG, guardTermU8, hjcc, hguardPass,
                            decide_false, Bool.false_eq_true, ↓reduceIte, Xv.takeEdge, readAll, List.mapM_nil,
                            pure, hS, hpS, Lir.bindParams]
                          have hclkS : decide (fr.label + 2 ≤ fr.label) = false := by simp
                          rw [hclkS]
                        obtain ⟨σEnd, hslowEx, henvEnd⟩ :=
                          execSeq_slow_congr hval havD havSr havSr2 henvG hexNext
                        have hSdrop : bS.body.toList = [] ++ sp.slice ++
                            bS.body.toList.drop (([] : List (Inst VReg)).length + sp.slice.length) := by
                          rw [h2S]; simp
                        obtain ⟨xmmsS, hxmSzS, hstarS⟩ :=
                          star_execSeq (fr := { fr' with label := fr.label + 2, pos := 0, env := ρg }) (rest := rest')
                            hfq' hS 0 [] ρg σEnd xmmsG mem₂ mem₁' hxmSzG hSdrop rfl
                            (no_call_in_u8_slice hval) hslowEx
                        have hnotLtS : ¬ (0 + sp.slice.length < bS.body.size) := by omega
                        have hstepJmpS : Xv.step (optProgram q)
                            { mem := mem₁', ctx := ctx₁, xmms := xmmsS,
                              stack := { fr' with label := fr.label + 2, pos := 0 + sp.slice.length, env := σEnd } :: rest' } =
                            .next { mem := mem₁', ctx := ctx₁, xmms := xmmsS,
                                    stack := { fr' with label := fr.label + 3, pos := 0, env := σEnd } :: rest' } false := by
                          unfold Xv.step
                          simp only [hfq', hS, hnotLtS, ↓reduceDIte, htS, Xv.takeEdge, readAll,
                            List.mapM_nil, pure, hJ, hpJ, Lir.bindParams]
                          have hclkJ : decide (fr.label + 3 ≤ fr.label + 2) = false := by simp
                          rw [hclkJ]
                        have hstarAll : Sem.Star (Xv.step (optProgram q))
                            { mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } 0
                            { mem := mem₁', ctx := ctx₁, xmms := xmmsS,
                              stack := { fr' with label := fr.label + 3, pos := 0, env := σEnd } :: rest' } :=
                          hstarG.trans (Sem.Star.free hstepJcc (hstarS.trans (Sem.Star.single hstepJmpS)))
                        refine ⟨_, hstarAll, rfl, hxmSzS, (fun hhv => by simp [hfq, hnv] at hhv),
                          ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                            .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
                              .inr (.inr ⟨(by dsimp only; omega), rfl, (by dsimp only; omega), henvEnd, fun _ => rfl⟩)⟩)⟩⟩,
                          stackRel_false_mem_irrel hrest⟩
              · -- 3c: suffix & terminator inside `bJoin` (`l + 3`)
                have hmeq := hmeq rfl; subst hmeq
                have hbJ' : f'.blocks[fr'.label]? = some bJ := hl'.symm ▸ hJ
                by_cases hlt : fr.pos < b.body.size
                · have hlt' : fr'.pos < bJ.body.size := by omega
                  have hsIdx : fr.pos - (sp.pfx.length + sp.slice.length) < sp.sfx.length := by omega
                  have hi1 : b.body[fr.pos]'hlt = sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx := by
                    have h1' : b.body.toList[fr.pos]? = some (sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx) := by
                      rw [h1, List.getElem?_append_right (by simp; omega), List.length_append, List.getElem?_eq_getElem hsIdx]
                    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h1'; exact h1'
                  have hi2 : bJ.body[fr'.pos]'hlt' = sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx := by
                    have : bJ.body.toList[fr'.pos]'(by simpa using hlt') = sp.sfx[fr.pos - (sp.pfx.length + sp.slice.length)]'hsIdx := by
                      simp [h2J, hpos]
                    simpa using this
                  exact inst_step_opt (hnv := hnv) (dead := dead) hfq hfq' hb hbJ' hlt hlt'
                    (hi2.trans hi1.symm) (by rw [hi1]; exact havS _ (List.getElem_mem hsIdx))
                    hxmSz henv hrest
                    (fun _ _ _ _ => ⟨hfn, rfl, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                      .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
                        .inr (.inr ⟨(by dsimp only; omega), hl', (by dsimp only; omega), henv, fun hc => nomatch hc⟩)⟩)⟩⟩)
                    (fun _ _ _ henv' => ⟨hfn, hd, f, f', hfq, hfq', .inr ⟨hnv, dead, remap, hz, hmo, hblks, b, hb,
                      .inr (.inr ⟨sp, t1, t2, t3, bG, bF, bS, bJ, hgb,
                        .inr (.inr ⟨(by dsimp only; omega), hl', (by dsimp only; omega), henv', fun _ => rfl⟩)⟩)⟩⟩) hs
                · exact term_step_opt (hnv := hnv) (dead := dead) (remap := remap) (hz := hz) (hmo := hmo)
                    (hblks := hblks) hfq hfq' hfn hd hxmSz hb hbJ' hlt (by omega)
                    htJ havT havE henv (fun t => hl'.symm ▸ hrJ t) hrest hs

private theorem optProgram_lockstep_final (q : VProgram) :
    ∀ {s₁ s₂ r}, StateRel q s₁ s₂ → Sem.Final (Xv.step q s₁) r → r ≠ .stuck →
      ∃ s₂', Sem.Star (Xv.step (optProgram q)) s₂ 0 s₂' ∧ Sem.Final (Xv.step (optProgram q) s₂') r := by
  intro s₁ s₂ r hrel hf hr
  generalize hs : Xv.step q s₁ = st at hf
  obtain ⟨mem₁, ctx₁, xmms₁, stack₁⟩ := s₁
  obtain ⟨mem₂, ctx₂, xmms₂, stack₂⟩ := s₂
  obtain ⟨hctx, hxmSz, hxm, hstk⟩ := hrel
  simp only at hctx hxmSz hxm hstk; subst ctx₂
  have hnotStuck : st ≠ .stuck := by cases hf with | stuck => exact absurd rfl hr | done => simp | fail => simp | trap => simp
  cases stack₁ with
  | nil => simp [Xv.step] at hs; exact absurd hs.symm hnotStuck
  | cons fr rest =>
      cases stack₂ with
      | nil => cases hstk
      | cons fr' rest' =>
          obtain ⟨hfr, hrest⟩ := hstk
          obtain ⟨hfn, hd, f, f', hfq, hfq', hcase⟩ := hfr
          have hblockDone : ∀ (b b' : Block VReg) (remap : Label → Label)
              (hb : f.blocks[fr.label]? = some b) (hb' : f'.blocks[fr'.label]? = some b')
              (hnotLt : ¬ fr.pos < b.body.size) (hnotLt' : ¬ fr'.pos < b'.body.size)
              (hterm : b'.term = mapTerm remap b.term)
              (hretEq : ∀ vs vals, b.term = .ret vs → readAll fr.env vs = some vals → readAll fr'.env vs = some vals)
              (hmeq : mem₁ = mem₂),
              ∃ s₂', Sem.Star (Xv.step (optProgram q)) { mem := mem₂, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } 0 s₂' ∧
                Sem.Final (Xv.step (optProgram q) s₂') r := by
            intro b b' remap hb hb' hnotLt hnotLt' hterm hretEq hmeq
            subst hmeq
            have hft := step_notLt_final_term (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hnotLt
            cases hf with
            | stuck => exact absurd rfl hr
            | done =>
                rename_i v
                obtain ⟨vs, vals, ht, hr0, hrestNil, rfl⟩ := hft.1 v hs
                subst hrestNil; cases hrest
                have hr' := hretEq vs vals ht hr0
                have hst2 : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := [fr'] } = .done (vals, mem₁) := by
                  unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, mapTerm, hr']
                exact ⟨_, .refl _, hst2 ▸ .done⟩
            | fail =>
                rename_i code
                have ht := hft.2.1 code hs
                have hst2 : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } = .fail code := by
                  unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, mapTerm]
                exact ⟨_, .refl _, hst2 ▸ .fail⟩
            | trap =>
                have ht := hft.2.2 hs
                have hst2 : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } = .trap := by
                  unfold Xv.step; simp [hfq', hb', hnotLt', hterm, ht, mapTerm]
                exact ⟨_, .refl _, hst2 ▸ .trap⟩
          have hltImpossible : ∀ (b : Block VReg), f.blocks[fr.label]? = some b → fr.pos < b.body.size → False := by
            intro b hb hlt
            have hne := step_lt_ne_final (rest := rest) (ctx := ctx₁) (xmms := xmms₁) (mem := mem₁) hfq hb hlt
            cases hf with
            | stuck => exact absurd rfl hr
            | done => exact hne.1 _ hs
            | fail => exact hne.2.1 _ hs
            | trap => exact hne.2.2 hs
          rcases hcase with ⟨hfeq, hfreq, hmeq⟩ | ⟨hnv, dead, remap, hz, hmo, hblks, b, hb, hbcase⟩
          · have hmeq := hmeq rfl
            rcases hfreq.symm with rfl; rcases hfeq.symm with rfl
            cases hbl : f.blocks[fr.label]? with
            | none => unfold Xv.step at hs; simp [hfq, hbl] at hs; exact absurd hs.symm hnotStuck
            | some blk =>
                by_cases hlt : fr.pos < blk.body.size
                · exact False.elim (hltImpossible blk hbl hlt)
                · exact hblockDone blk blk id hbl hbl hlt hlt (mapTerm_id _).symm (fun _ _ _ h => h) hmeq
          · rcases hbcase with
              ⟨b', hb', hl', _, hbd, ht, _, havT, _, hpos, henv, hmeq⟩ |
              ⟨b', sp, hb', hl', _, ht, h1, h2, _, _, _, _, _, _, _, _, havT, _, hposCase⟩ |
              ⟨sp, _, _, _, _, _, _, bJ, hgb, hposCase⟩
            · by_cases hlt : fr.pos < b.body.size
              · exact False.elim (hltImpossible b hb hlt)
              · exact hblockDone b b' remap hb (hl'.symm ▸ hb') hlt (by rw [hpos, hbd]; exact hlt) ht
                  (fun vs vals htv hr0 => (readAll_congr henv (fun u hu => havT u (by simp [htv, Term.uses, hu]))).symm.trans hr0)
                  (hmeq rfl)
            · have hsz1 : b.body.size = sp.pfx.length + sp.slice.length + sp.sfx.length := by
                have := congrArg List.length h1; simpa [List.length_append, Nat.add_assoc] using this
              have hsz2 : b'.body.size = sp.pfx.length + sp.vec.length + sp.sfx.length := by
                have := congrArg List.length h2; simpa [List.length_append, Nat.add_assoc] using this
              rcases hposCase with ⟨hltP, _, _, _, _⟩ | ⟨_, _, hltS, _, _, _, _⟩ | ⟨hgeE, hpos, henv, hmeq⟩
              · exact False.elim (hltImpossible b hb (by have := hltP rfl; omega))
              · exact False.elim (hltImpossible b hb (by omega))
              · by_cases hlt : fr.pos < b.body.size
                · exact False.elim (hltImpossible b hb hlt)
                · exact hblockDone b b' remap hb (hl'.symm ▸ hb') hlt (by omega) ht
                    (fun vs vals htv hr0 => (readAll_congr henv (fun u hu => havT u (by simp [htv, Term.uses, hu]))).symm.trans hr0)
                    (hmeq rfl)
            · have hsz1 : b.body.size = sp.pfx.length + sp.slice.length + sp.sfx.length := by
                have := congrArg List.length hgb.h1; simpa [List.length_append, Nat.add_assoc] using this
              have hszJ : bJ.body.size = sp.sfx.length := by
                have := congrArg List.length hgb.h2J; simpa using this
              rcases hposCase with ⟨hltP, _, _, _, _, _⟩ | ⟨_, _, hltS, _, _, _, _, _⟩ | ⟨hgeE, hl', hpos, henv, hmeq⟩
              · exact False.elim (hltImpossible b hb (by have := hltP rfl; omega))
              · exact False.elim (hltImpossible b hb (by omega))
              · by_cases hlt : fr.pos < b.body.size
                · exact False.elim (hltImpossible b hb hlt)
                · exact hblockDone b bJ remap hb (hl'.symm ▸ hgb.hJ) hlt (by omega) hgb.htJ
                    (fun vs vals htv hr0 => (readAll_congr henv (fun u hu => hgb.havT u (by simp [htv, Term.uses, hu]))).symm.trans hr0)
                    (hmeq rfl)

private theorem optProgram_lockstep (q : VProgram) :
    Xv.Validate.LockStep (Xv.step q) (Xv.step (optProgram q)) (StateRel q) where
  next := optProgram_lockstep_next q
  final := optProgram_lockstep_final q

/-! ### 5.5 Public capstone theorems -/

theorem optFunc_spec (f : Func VReg) :
    (optFunc f).params = f.params ∧
    (optFunc f).results = f.results ∧
    (optFunc f).conv = f.conv := by
  cases funcOptU8_of_optFunc f with
  | same h => rw [h]; exact ⟨rfl, rfl, rfl⟩
  | opt h1 h2 h3 _ _ _ _ _ _ _ => exact ⟨h1, h2, h3⟩

theorem optProgram_eval_eq (q : VProgram) {k : Nat} {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgram q) k args mem ctx = Xv.eval q k args mem ctx := by
  cases hi : Xv.State.initial q args mem ctx with
  | none => exact absurd (by simp [Xv.eval, hi]) hk
  | some s =>
      simp only [Xv.State.initial, bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨fr, he, rfl⟩ := hi
      obtain ⟨he', hrel⟩ := enter_rel mem ctx he
      have hi' : Xv.State.initial (optProgram q) args mem ctx = some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [show (optProgram q).main = q.main from rfl, he']; rfl
      have hstate : StateRel q { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] }
          { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } :=
        ⟨rfl, X86.Xmms.size_empty, fun _ => rfl, hrel, .nil⟩
      exact (optProgram_lockstep q).eq hstate (Xv.runs_eval (by simp [Xv.State.initial, he])) (Xv.runs_eval hi') hk

theorem optProgram_sim (q : VProgram) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx) (fun k => Xv.eval (optProgram q) k args mem ctx) := by
  cases hi : Xv.State.initial q args mem ctx with
  | none =>
      have hs : ∀ k, Xv.eval q k args mem ctx = .stuck := fun k => by simp [Xv.eval, hi]
      exact { forward := fun k _ => ⟨0, (hs k) ▸ .stuck⟩,
              timeout := fun k hk => absurd ((hs k).symm.trans hk) (by simp) }
  | some s =>
      simp only [Xv.State.initial, bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨fr, he, rfl⟩ := hi
      obtain ⟨he', hrel⟩ := enter_rel mem ctx he
      have hi' : Xv.State.initial (optProgram q) args mem ctx = some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [show (optProgram q).main = q.main from rfl, he']; rfl
      have hstate : StateRel q { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] }
          { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } :=
        ⟨rfl, X86.Xmms.size_empty, fun _ => rfl, hrel, .nil⟩
      exact (optProgram_lockstep q).sim hstate (Xv.runs_eval (by simp [Xv.State.initial, he])) (Xv.runs_eval hi')

end IxCC.Xv.Select.Proof.RegSimdU8

