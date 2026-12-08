import IxCC.Xv.Select.Proof.RegSimdScalar

/-!
# Vector Sequence Execution & Translation Validation Soundness (`validateVecSlice_sound`)

Proves `symStepVec_sound`, `symExecVec_sound`, and `validateVecSlice_sound` on top of
`RegSimdScalar`.
-/

namespace IxCC.Xv.Select.Proof.RegSimd

open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.X86 (Width Memory Vec128 XMM)
open IxCC.X86.Table (vecByte vecLane32 pack4U32 vecAdd32 vecSub32 vecShl32 vecShr32 vecShuf32)
open IxCC.Xv
open IxCC.Xv.Select
open IxCC.Xv.Select.Proof
open IxCC.Xv.Select.RegSimd

private theorem arr_getD_set_ne {α : Type _} (a : Array α) (r r' : Nat) (v d : α)
    (hr' : r' < a.size) (hne : r' ≠ r) :
    (a.set! r v).getD r' d = a.getD r' d := by
  rw [Array.set!_eq_setIfInBounds, arr_getD_eq_getElem _ _ _ (by simp [hr']),
    arr_getD_eq_getElem _ _ _ hr', Array.getElem_setIfInBounds_ne (h := Ne.symm hne)]

private theorem arr_getD_eq_getElem?_getD {α : Type _} (a : Array α) (i : Nat) (d : α) :
    a.getD i d = a[i]?.getD d := by
  by_cases h : i < a.size
  · rw [arr_getD_eq_getElem _ _ _ h, Array.getElem?_eq_getElem h]; rfl
  · simp [Array.getD, h]

private theorem row4_get_map {α β : Type _} (f : α → β) (r : Row4 α) (l : Fin 4) :
    (Row4.mk (f r.l0) (f r.l1) (f r.l2) (f r.l3)).get l = f (r.get l) := by
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem row4_beq_eq {a b : Row4 Nat} (h : (a == b) = true) : a = b := by
  cases a; cases b
  have h' : (_ == _ && (_ == _ && (_ == _ && _ == _))) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  rw [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]

private theorem evalConst?_sound {dag : LaneDag} (hwf : DagWF dag) (init : Nat → Fin 4 → UInt32) :
    ∀ (fuel id : Nat) (v : UInt32),
      dag.evalConst? fuel id = some v → (LaneDag.eval dag init).getD id 0 = v
  | 0, _, _, h => by simp [LaneDag.evalConst?] at h
  | fuel + 1, id, v, h => by
      unfold LaneDag.evalConst? at h
      cases hget : dag[id]? with
      | none => simp [hget] at h
      | some nd =>
          rw [hget] at h
          rw [eval_getD_at hwf init hget]
          cases nd with
          | row _ _ => cases h
          | const c => simp only [Option.some.injEq] at h; subst h; rfl
          | bin op a b =>
              simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
              obtain ⟨va, ha, vb, hb, rfl⟩ := h
              simp [LaneDag.evalNode, evalConst?_sound hwf init fuel a va ha,
                evalConst?_sound hwf init fuel b vb hb]
          | shl a k =>
              simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
              obtain ⟨va, ha, rfl⟩ := h
              simp [LaneDag.evalNode, evalConst?_sound hwf init fuel a va ha]
          | shr a k =>
              simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
              obtain ⟨va, ha, rfl⟩ := h
              simp [LaneDag.evalNode, evalConst?_sound hwf init fuel a va ha]
          | ror a k =>
              simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
              obtain ⟨va, ha, rfl⟩ := h
              simp [LaneDag.evalNode, evalConst?_sound hwf init fuel a va ha]

private theorem vecEq32_self (v : Vec128) :
    X86.Table.vecEq32 v v = pack4U32 0xffffffff 0xffffffff 0xffffffff 0xffffffff := by
  simp [X86.Table.vecEq32]

private theorem vecUnpackLo32_pack4U32 (a0 a1 a2 a3 b0 b1 b2 b3 : UInt32) :
    X86.Table.vecUnpackLo32 (pack4U32 a0 a1 a2 a3) (pack4U32 b0 b1 b2 b3) =
      pack4U32 a0 b0 a1 b1 := by
  unfold X86.Table.vecUnpackLo32
  rw [vecLane32_pack4U32 _ _ _ _ ⟨0, by decide⟩, vecLane32_pack4U32 _ _ _ _ ⟨1, by decide⟩,
      vecLane32_pack4U32 _ _ _ _ ⟨0, by decide⟩, vecLane32_pack4U32 _ _ _ _ ⟨1, by decide⟩]
  rfl

private theorem lor_disjoint_add {a b s : Nat} (ha : a < 2 ^ s) (hb : b % 2 ^ s = 0) :
    (a ||| b) = a + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hi : i < s
  · have hbm : b.testBit i = false := by
      have h1 := Nat.testBit_mod_two_pow b s i
      rw [hb, decide_eq_true hi, Bool.true_and] at h1
      exact h1.symm.trans (Nat.zero_testBit i)
    have ham : (a + b).testBit i = a.testBit i := by
      have h1 := Nat.testBit_mod_two_pow (a + b) s i
      have hmod : (a + b) % 2 ^ s = a := by
        rw [Nat.add_mod, hb, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha]
      rw [hmod, decide_eq_true hi, Bool.true_and] at h1
      exact h1.symm
    rw [hbm, Bool.or_false, ham]
  · have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    have hdiv : (a + b) / 2 ^ s = b / 2 ^ s := by
      have hbm : b = 2 ^ s * (b / 2 ^ s) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hb)).symm
      have hab : a + b = 2 ^ s * (b / 2 ^ s) + a := by rw [Nat.add_comm]; exact congrArg (· + a) hbm
      rw [hab, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt ha, Nat.add_zero]
    have h1 : (a + b).testBit i = b.testBit i := by
      have e1 : ((a + b) / 2 ^ s).testBit (i - s) = (a + b).testBit i := by
        rw [Nat.testBit_div_two_pow, show i - s + s = i by omega]
      have e2 : (b / 2 ^ s).testBit (i - s) = b.testBit i := by
        rw [Nat.testBit_div_two_pow, show i - s + s = i by omega]
      rw [← e1, hdiv, e2]
    rw [ha0, Bool.false_or, h1]

private theorem ror32_toNat_of_lt (x : UInt32) {k : Nat} (hk0 : 0 < k) (hk32 : k < 32) :
    (ror32 x k).toNat = x.toNat / 2 ^ k + (x.toNat % 2 ^ k) * 2 ^ (32 - k) := by
  rw [ror32_eq_or_shr_shl x hk0 hk32]
  have hx : x.toNat < 2 ^ 32 := u32_lt x
  have hshr : (x >>> UInt32.ofNat k).toNat = x.toNat / 2 ^ k := by
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have hmod : (UInt32.ofNat k).toNat = k := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hmod32 : k % 32 = k := Nat.mod_eq_of_lt hk32
    rw [hmod, hmod32]
  have hshl : (x <<< UInt32.ofNat (32 - k)).toNat = (x.toNat % 2 ^ k) * 2 ^ (32 - k) := by
    rw [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hmod : (UInt32.ofNat (32 - k)).toNat = 32 - k := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hmod32 : (32 - k) % 32 = 32 - k := Nat.mod_eq_of_lt (by omega)
    rw [hmod, hmod32]
    have hpow : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mul_mod_mul_right]
  have hlt : x.toNat / 2 ^ k < 2 ^ (32 - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add, show 32 - k + k = 32 by omega]
    exact hx
  have hdiv : ((x.toNat % 2 ^ k) * 2 ^ (32 - k)) % 2 ^ (32 - k) = 0 := Nat.mul_mod_left _ _
  rw [UInt32.toNat_or, hshr, hshl]
  exact lor_disjoint_add hlt hdiv

private theorem u32_byte_lt (x : UInt32) (b : Nat) : (x.toNat / 2 ^ (8 * b)) % 256 < 256 :=
  Nat.mod_lt _ (by decide)

private theorem u32_ror8_bytes (x : UInt32) :
    (x.toNat / 256 % 256) + 256 * (x.toNat / 65536 % 256) +
      65536 * (x.toNat / 16777216 % 256) + 16777216 * (x.toNat % 256) = (ror32 x 8).toNat := by
  rw [ror32_toNat_of_lt x (by decide) (by decide)]
  have hx : x.toNat < 2 ^ 32 := u32_lt x
  have h1 : x.toNat / 65536 = (x.toNat / 256) / 256 := by rw [Nat.div_div_eq_div_mul]
  have h2 : x.toNat / 16777216 = ((x.toNat / 256) / 256) / 256 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  rw [h1, h2]; simp only [Nat.reducePow, Nat.reduceSub]; omega

private theorem u32_ror16_bytes (x : UInt32) :
    (x.toNat / 65536 % 256) + 256 * (x.toNat / 16777216 % 256) +
      65536 * (x.toNat % 256) + 16777216 * (x.toNat / 256 % 256) = (ror32 x 16).toNat := by
  rw [ror32_toNat_of_lt x (by decide) (by decide)]
  have hx : x.toNat < 2 ^ 32 := u32_lt x
  have h1 : x.toNat / 65536 = (x.toNat / 256) / 256 := by rw [Nat.div_div_eq_div_mul]
  have h2 : x.toNat / 16777216 = ((x.toNat / 256) / 256) / 256 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have h3 : x.toNat % 65536 = x.toNat % 256 + 256 * (x.toNat / 256 % 256) := by omega
  rw [h1, h2]; simp only [Nat.reducePow, Nat.reduceSub]; omega

private theorem u32_ror24_bytes (x : UInt32) :
    (x.toNat / 16777216 % 256) + 256 * (x.toNat % 256) +
      65536 * (x.toNat / 256 % 256) + 16777216 * (x.toNat / 65536 % 256) = (ror32 x 24).toNat := by
  rw [ror32_toNat_of_lt x (by decide) (by decide)]
  have hx : x.toNat < 2 ^ 32 := u32_lt x
  have h1 : x.toNat / 65536 = (x.toNat / 256) / 256 := by rw [Nat.div_div_eq_div_mul]
  have h2 : x.toNat / 16777216 = ((x.toNat / 256) / 256) / 256 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  rw [h1, h2]; simp only [Nat.reducePow, Nat.reduceSub]; omega

private theorem vecByte_pack4U32 (l0 l1 l2 l3 : UInt32) (j : Nat) (hj : j < 16) :
    (vecByte (pack4U32 l0 l1 l2 l3) j).toNat =
      (((Row4.mk l0 l1 l2 l3).get ⟨j / 4, by omega⟩).toNat / 2 ^ (8 * (j % 4))) % 256 := by
  unfold vecByte
  rw [UInt8.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < 8
  · rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
        decide_eq_true hb, Bool.true_and, Bool.true_and,
        Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
        testBit_pack4U32 l0 l1 l2 l3 (by omega)]
    have hfin : (⟨(b + 8 * j) / 32, by omega⟩ : Fin 4) = ⟨j / 4, by omega⟩ :=
      Fin.ext (show (b + 8 * j) / 32 = j / 4 by omega)
    have hr : (b + 8 * j) % 32 = b + 8 * (j % 4) := by omega
    rw [hfin, hr]
  · have hpow8 : 2 ^ 8 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : ((pack4U32 l0 l1 l2 l3).toNat / 2 ^ (8 * j) % 256).testBit b = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (show 0 < 256 by decide)) hpow8)
    have h2 : ((((Row4.mk l0 l1 l2 l3).get ⟨j / 4, by omega⟩).toNat / 2 ^ (8 * (j % 4))) % 256).testBit b = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (show 0 < 256 by decide)) hpow8)
    rw [h1, h2]

private theorem pack16_bytes_eq {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Nat}
    {w0 w1 w2 w3 : UInt32}
    (h0 : b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 = w0.toNat)
    (h1 : b4 + 256 * b5 + 65536 * b6 + 16777216 * b7 = w1.toNat)
    (h2 : b8 + 256 * b9 + 65536 * b10 + 16777216 * b11 = w2.toNat)
    (h3 : b12 + 256 * b13 + 65536 * b14 + 16777216 * b15 = w3.toNat) :
    ((((((((((((((((0 * 256 + b15) * 256 + b14) * 256 + b13) * 256 + b12) * 256 + b11) * 256 + b10)
      * 256 + b9) * 256 + b8) * 256 + b7) * 256 + b6) * 256 + b5) * 256 + b4)
      * 256 + b3) * 256 + b2) * 256 + b1) * 256 + b0) % 2 ^ 128 =
      (pack4U32 w0 w1 w2 w3).toNat := by
  rw [pack4U32_toNat, ← h0, ← h1, ← h2, ← h3]
  have hw0 : b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 < 2 ^ 32 := h0.symm ▸ u32_lt w0
  have hw1 : b4 + 256 * b5 + 65536 * b6 + 16777216 * b7 < 2 ^ 32 := h1.symm ▸ u32_lt w1
  have hw2 : b8 + 256 * b9 + 65536 * b10 + 16777216 * b11 < 2 ^ 32 := h2.symm ▸ u32_lt w2
  have hw3 : b12 + 256 * b13 + 65536 * b14 + 16777216 * b15 < 2 ^ 32 := h3.symm ▸ u32_lt w3
  omega

private theorem shufb_byte_of_ctrl (a : Vec128) (ctrl : UInt8) (idx : Nat)
    (h0 : ((ctrl &&& 0x80) != 0) = false) (hi : (ctrl &&& 0x0f).toNat = idx) :
    (if (ctrl &&& 0x80) != 0 then (0 : UInt8) else vecByte a (ctrl &&& 0x0f).toNat).toNat =
      (vecByte a idx).toNat := by
  simp [h0, hi]

private theorem vecShufB_rot_pack4U32 (l0 l1 l2 l3 m0 m1 m2 m3 : UInt32) (k : Nat)
    (h : pshufbRotCount? m0 m1 m2 m3 = some k) :
    X86.Table.vecShufB (pack4U32 l0 l1 l2 l3) (pack4U32 m0 m1 m2 m3) =
      pack4U32 (ror32 l0 k) (ror32 l1 k) (ror32 l2 k) (ror32 l3 k) := by
  have hbyte := fun (j : Nat) (hj : j < 16) => vecByte_pack4U32 l0 l1 l2 l3 j hj
  unfold pshufbRotCount? at h
  split at h
  · rename_i hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hm
    simp only [Option.some.injEq] at h; subst h
    apply BitVec.eq_of_toNat_eq
    simp only [X86.Table.vecShufB, X86.Table.vecShufB.go, BitVec.toNat_ofNat]
    rw [shufb_byte_of_ctrl _ _ 12 (by decide) (by decide),
        shufb_byte_of_ctrl _ _ 15 (by decide) (by decide),
        shufb_byte_of_ctrl _ _ 14 (by decide) (by decide),
        shufb_byte_of_ctrl _ _ 13 (by decide) (by decide),
        shufb_byte_of_ctrl _ _ 8 (by decide) (by decide),
        shufb_byte_of_ctrl _ _ 11 (by decide) (by decide),
        shufb_byte_of_ctrl _ _ 10 (by decide) (by decide),
        shufb_byte_of_ctrl _ _ 9 (by decide) (by decide),
        shufb_byte_of_ctrl _ _ 4 (by decide) (by decide),
        shufb_byte_of_ctrl _ _ 7 (by decide) (by decide),
        shufb_byte_of_ctrl _ _ 6 (by decide) (by decide),
        shufb_byte_of_ctrl _ _ 5 (by decide) (by decide),
        shufb_byte_of_ctrl _ _ 0 (by decide) (by decide),
        shufb_byte_of_ctrl _ _ 3 (by decide) (by decide),
        shufb_byte_of_ctrl _ _ 2 (by decide) (by decide),
        shufb_byte_of_ctrl _ _ 1 (by decide) (by decide)]
    simp only [hbyte 0 (by decide), hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide),
      hbyte 8 (by decide), hbyte 9 (by decide), hbyte 10 (by decide), hbyte 11 (by decide),
      hbyte 12 (by decide), hbyte 13 (by decide), hbyte 14 (by decide), hbyte 15 (by decide),
      Row4.get, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reducePow, Nat.div_one]
    exact pack16_bytes_eq (u32_ror8_bytes l0) (u32_ror8_bytes l1) (u32_ror8_bytes l2) (u32_ror8_bytes l3)
  · split at h
    · rename_i hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hm
      simp only [Option.some.injEq] at h; subst h
      apply BitVec.eq_of_toNat_eq
      simp only [X86.Table.vecShufB, X86.Table.vecShufB.go, BitVec.toNat_ofNat]
      rw [shufb_byte_of_ctrl _ _ 13 (by decide) (by decide),
          shufb_byte_of_ctrl _ _ 12 (by decide) (by decide),
          shufb_byte_of_ctrl _ _ 15 (by decide) (by decide),
          shufb_byte_of_ctrl _ _ 14 (by decide) (by decide),
          shufb_byte_of_ctrl _ _ 9 (by decide) (by decide),
          shufb_byte_of_ctrl _ _ 8 (by decide) (by decide),
          shufb_byte_of_ctrl _ _ 11 (by decide) (by decide),
          shufb_byte_of_ctrl _ _ 10 (by decide) (by decide),
          shufb_byte_of_ctrl _ _ 5 (by decide) (by decide),
          shufb_byte_of_ctrl _ _ 4 (by decide) (by decide),
          shufb_byte_of_ctrl _ _ 7 (by decide) (by decide),
          shufb_byte_of_ctrl _ _ 6 (by decide) (by decide),
          shufb_byte_of_ctrl _ _ 1 (by decide) (by decide),
          shufb_byte_of_ctrl _ _ 0 (by decide) (by decide),
          shufb_byte_of_ctrl _ _ 3 (by decide) (by decide),
          shufb_byte_of_ctrl _ _ 2 (by decide) (by decide)]
      simp only [hbyte 0 (by decide), hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
        hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide),
        hbyte 8 (by decide), hbyte 9 (by decide), hbyte 10 (by decide), hbyte 11 (by decide),
        hbyte 12 (by decide), hbyte 13 (by decide), hbyte 14 (by decide), hbyte 15 (by decide),
        Row4.get, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reducePow, Nat.div_one]
      exact pack16_bytes_eq (u32_ror16_bytes l0) (u32_ror16_bytes l1) (u32_ror16_bytes l2) (u32_ror16_bytes l3)
    · split at h
      · rename_i hm
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hm
        simp only [Option.some.injEq] at h; subst h
        apply BitVec.eq_of_toNat_eq
        simp only [X86.Table.vecShufB, X86.Table.vecShufB.go, BitVec.toNat_ofNat]
        rw [shufb_byte_of_ctrl _ _ 14 (by decide) (by decide),
            shufb_byte_of_ctrl _ _ 13 (by decide) (by decide),
            shufb_byte_of_ctrl _ _ 12 (by decide) (by decide),
            shufb_byte_of_ctrl _ _ 15 (by decide) (by decide),
            shufb_byte_of_ctrl _ _ 10 (by decide) (by decide),
            shufb_byte_of_ctrl _ _ 9 (by decide) (by decide),
            shufb_byte_of_ctrl _ _ 8 (by decide) (by decide),
            shufb_byte_of_ctrl _ _ 11 (by decide) (by decide),
            shufb_byte_of_ctrl _ _ 6 (by decide) (by decide),
            shufb_byte_of_ctrl _ _ 5 (by decide) (by decide),
            shufb_byte_of_ctrl _ _ 4 (by decide) (by decide),
            shufb_byte_of_ctrl _ _ 7 (by decide) (by decide),
            shufb_byte_of_ctrl _ _ 2 (by decide) (by decide),
            shufb_byte_of_ctrl _ _ 1 (by decide) (by decide),
            shufb_byte_of_ctrl _ _ 0 (by decide) (by decide),
            shufb_byte_of_ctrl _ _ 3 (by decide) (by decide)]
        simp only [hbyte 0 (by decide), hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
          hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide),
          hbyte 8 (by decide), hbyte 9 (by decide), hbyte 10 (by decide), hbyte 11 (by decide),
          hbyte 12 (by decide), hbyte 13 (by decide), hbyte 14 (by decide), hbyte 15 (by decide),
          Row4.get, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reducePow, Nat.div_one]
        exact pack16_bytes_eq (u32_ror24_bytes l0) (u32_ror24_bytes l1) (u32_ror24_bytes l2) (u32_ror24_bytes l3)
      · cases h

private theorem pshufbRotCount?_lt {m0 m1 m2 m3 : UInt32} {k : Nat}
    (h : pshufbRotCount? m0 m1 m2 m3 = some k) : k < 32 := by
  unfold pshufbRotCount? at h
  split at h
  · simp only [Option.some.injEq] at h; omega
  · split at h
    · simp only [Option.some.injEq] at h; omega
    · split at h
      · simp only [Option.some.injEq] at h; omega
      · cases h

private theorem symStepVec_vbin_inv {base : Option (Base VReg)} {rowOffs : Array Int32}
    {st st' : SymVecState} {op : X86.VecBinOp} {dst src : XMM}
    (h : symStepVec base rowOffs st (.vbin op dst src) = some st') :
    st'.readRows = st.readRows ∧ st'.writeRows = st.writeRows ∧
    (∃ ra rb, symXmmGet st.xmms dst = some ra ∧ symXmmGet st.xmms src = some rb) ∧
    (∃ dag' row', st' = { st with dag := dag', xmms := symXmmSet st.xmms dst row' }) := by
  cases op with
  | pcmpeqd =>
      simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq, guard, pure] at h
      obtain ⟨_, hds, a, ha, rfl⟩ := h
      have hEq : dst = src := by simpa using hds
      subst hEq
      exact ⟨rfl, rfl, ⟨a, a, ha, ha⟩, _, _, rfl⟩
  | punpckldq =>
      simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      exact ⟨rfl, rfl, ⟨a, b, ha, hb⟩, _, _, rfl⟩
  | pshufb =>
      simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a, ha, m, hm, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
      exact ⟨rfl, rfl, ⟨a, m, ha, hm⟩, _, _, rfl⟩
  | pxor | por | pand | paddb | paddd | paddq | psubb | psubd | punpckhdq | pcmpeqb =>
      simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, a, ha, b, hb, rfl⟩ := h
      exact ⟨rfl, rfl, ⟨a, b, ha, hb⟩, _, _, rfl⟩

/-- Execute a `List (VecInst VReg)` in `Xv`. -/
def execVecSeq (ρ : Env) (xmms : X86.Xmms) (mem : Memory) (ctx : Word) :
    List (VecInst VReg) → Option (Env × X86.Xmms × Memory)
  | [] => some (ρ, xmms, mem)
  | vi :: vis => do
      let (ρ', xmms', mem') ← vi.exec ρ xmms mem ctx
      execVecSeq ρ' xmms' mem' ctx vis

private structure VecInv (base : Option (Base VReg)) (rowOffs : Array Int32)
    (mem₀ : Memory) (init : Nat → Fin 4 → UInt32) (baseAddr : Word)
    (xmms : X86.Xmms) (mem : Memory) (st : SymVecState) : Prop where
  wf : DagWF st.dag
  xmmsSize : xmms.size = 16
  symXmmsSize : st.xmms.size = 16
  memSize : st.mem.size = rowOffs.size
  rrSize : st.readRows.size = rowOffs.size
  wrSize : st.writeRows.size = rowOffs.size
  perms : mem.readable = mem₀.readable ∧ mem.writable = mem₀.writable
  outside : ∀ p : Word,
    (∀ r < rowOffs.size, ∀ b < 16, p ≠ baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat b) →
    mem.bytes p = mem₀.bytes p
  rows : ∀ r < rowOffs.size, ∀ l : Fin 4,
    let id := (st.mem[r]!).get l
    id < st.dag.size ∧
    (mem.read .w32 (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * l.val))).toUInt32 =
      (LaneDag.eval st.dag init).getD id 0
  xmmsMatch : ∀ x : XMM, ∀ row : Row4 Nat,
    symXmmGet st.xmms x = some row →
    (∀ l : Fin 4, row.get l < st.dag.size) ∧
    xmms.get x = some (pack4U32
      ((LaneDag.eval st.dag init).getD row.l0 0)
      ((LaneDag.eval st.dag init).getD row.l1 0)
      ((LaneDag.eval st.dag init).getD row.l2 0)
      ((LaneDag.eval st.dag init).getD row.l3 0))

private theorem symXmmGet_set {xmms : Array (Option (Row4 Nat))} (hsz : xmms.size = 16)
    (x y : XMM) (v : Row4 Nat) :
    symXmmGet (symXmmSet xmms x v) y = if y = x then some v else symXmmGet xmms y := by
  have hx : X86.xmmIndex x < xmms.size := hsz ▸ X86.xmmIndex_lt x
  have hy : X86.xmmIndex y < xmms.size := hsz ▸ X86.xmmIndex_lt y
  simp only [symXmmGet, symXmmSet, Array.set!_eq_setIfInBounds]
  by_cases h : y = x
  · subst h
    have hlt : X86.xmmIndex y < (xmms.setIfInBounds (X86.xmmIndex y) (some v)).size := by simpa using hy
    rw [Array.getElem?_eq_getElem hlt, Array.getElem_setIfInBounds_self]; simp
  · have hne : X86.xmmIndex x ≠ X86.xmmIndex y := fun e => h (X86.xmmIndex_inj e).symm
    have hlt : X86.xmmIndex y < (xmms.setIfInBounds (X86.xmmIndex x) (some v)).size := by simpa using hy
    rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem hy,
        Array.getElem_setIfInBounds_ne (hj := hy) (h := hne)]
    simp [h]

private theorem symXmm_defined_set {symXmms : Array (Option (Row4 Nat))} {xs : X86.Xmms}
    {dst : XMM} {row : Row4 Nat} {v : Vec128}
    (hsymSz : symXmms.size = 16) (hxs : xs.size = 16)
    (hxm : ∀ x r', symXmmGet symXmms x = some r' → ∃ w, xs.get x = some w) :
    ∀ x r', symXmmGet (symXmmSet symXmms dst row) x = some r' → ∃ w, (xs.set dst (some v)).get x = some w := by
  intro x r' hx
  rw [symXmmGet_set hsymSz] at hx
  rw [X86.Xmms.get_set _ hxs]
  by_cases hxeq : x = dst
  · subst hxeq; simp
  · simp only [hxeq, ↓reduceIte] at hx ⊢; exact hxm x r' hx

private theorem symStepVec_sound {base : Option (Base VReg)} {rowOffs : Array Int32}
    {ρ : Env} {mem₀ : Memory} {ctx : Word} {init : Nat → Fin 4 → UInt32} {baseAddr : Word}
    (hok : rowOffsOk rowOffs = true) (hbase : evalBase ρ ctx base = some baseAddr)
    {vi : VecInst VReg} {xmms : X86.Xmms} {mem : Memory} {st st' : SymVecState}
    (hinv : VecInv base rowOffs mem₀ init baseAddr xmms mem st)
    (hsym : symStepVec base rowOffs st vi = some st')
    (hreadPerm : ∀ r < rowOffs.size, st'.readRows.getD r false = true →
      Memory.rangeAllowed mem₀.readable (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32) 16 = true)
    (hwritePerm : ∀ r < rowOffs.size, st'.writeRows.getD r false = true →
      Memory.rangeAllowed mem₀.writable (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32) 16 = true) :
    ∃ xmms' mem', vi.exec ρ xmms mem ctx = some (ρ, xmms', mem') ∧
      VecInv base rowOffs mem₀ init baseAddr xmms' mem' st' ∧
      DagExtends st.dag st'.dag ∧
      (∀ r < rowOffs.size, st.readRows.getD r false = true → st'.readRows.getD r false = true) ∧
      (∀ r < rowOffs.size, st.writeRows.getD r false = true → st'.writeRows.getD r false = true) := by
  have mkXmmStep : ∀ {dst : XMM} {row : Row4 Nat} {dag' : LaneDag} {v : Vec128},
      DagWF dag' → DagExtends st.dag dag' →
      (∀ l : Fin 4, row.get l < dag'.size) →
      v = pack4U32 ((LaneDag.eval dag' init).getD row.l0 0) ((LaneDag.eval dag' init).getD row.l1 0)
                   ((LaneDag.eval dag' init).getD row.l2 0) ((LaneDag.eval dag' init).getD row.l3 0) →
      vi.exec ρ xmms mem ctx = some (ρ, xmms.set dst (some v), mem) →
      st' = { st with dag := dag', xmms := symXmmSet st.xmms dst row } →
      ∃ xmms' mem', vi.exec ρ xmms mem ctx = some (ρ, xmms', mem') ∧
        VecInv base rowOffs mem₀ init baseAddr xmms' mem' st' ∧
        DagExtends st.dag st'.dag ∧
        (∀ r < rowOffs.size, st.readRows.getD r false = true → st'.readRows.getD r false = true) ∧
        (∀ r < rowOffs.size, st.writeRows.getD r false = true → st'.writeRows.getD r false = true) := by
    intro dst row dag' v hwf' hext hrowLt hv hex hst'
    subst hst'
    refine ⟨xmms.set dst (some v), mem, hex, ?_, hext, fun _ _ h => h, fun _ _ h => h⟩
    exact {
      wf := hwf'
      xmmsSize := by rw [X86.Xmms.size_set]; exact hinv.xmmsSize
      symXmmsSize := by simp [symXmmSet, hinv.symXmmsSize]
      memSize := hinv.memSize
      rrSize := hinv.rrSize
      wrSize := hinv.wrSize
      perms := hinv.perms
      outside := hinv.outside
      rows := fun r hr l => by
        obtain ⟨hlt, hev⟩ := hinv.rows r hr l
        exact ⟨Nat.lt_of_lt_of_le hlt hext.1, by rw [eval_getD_extends hext init hlt]; exact hev⟩
      xmmsMatch := fun x r' hx => by
        rw [symXmmGet_set hinv.symXmmsSize] at hx
        rw [X86.Xmms.get_set _ hinv.xmmsSize]
        by_cases hxeq : x = dst
        · subst hxeq; simp only [↓reduceIte, Option.some.injEq] at hx ⊢; subst hx
          exact ⟨hrowLt, hv⟩
        · simp only [hxeq, ↓reduceIte] at hx ⊢
          obtain ⟨hlt0, hget0⟩ := hinv.xmmsMatch x r' hx
          have hl0 : r'.l0 < st.dag.size := hlt0 ⟨0, by decide⟩
          have hl1 : r'.l1 < st.dag.size := hlt0 ⟨1, by decide⟩
          have hl2 : r'.l2 < st.dag.size := hlt0 ⟨2, by decide⟩
          have hl3 : r'.l3 < st.dag.size := hlt0 ⟨3, by decide⟩
          refine ⟨fun l => Nat.lt_of_lt_of_le (hlt0 l) hext.1, ?_⟩
          rw [hget0,
              eval_getD_extends hext init hl0,
              eval_getD_extends hext init hl1,
              eval_getD_extends hext init hl2,
              eval_getD_extends hext init hl3]
    }
  cases vi with
  | vload128 dst src =>
      simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨r, hlu, row, hrow, rfl⟩ := hsym
      obtain ⟨hba, hidx, hr, hdisp⟩ := lookupRow_spec hlu
      have hsrcEq : src = { base, index := none, disp := rowOffs[r]! } := by
        cases src; simp only at hba hidx hdisp; subst hba hidx hdisp; rfl
      have haddr : evalAmode ρ ctx src = some (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32) := by
        rw [hsrcEq, evalAmode_of_base, hbase]; simp
      have hrr : (st.readRows.set! r true).getD r false = true := by
        have hlt : r < st.readRows.size := by rw [hinv.rrSize]; exact hr
        simp [Array.getD, Array.set!_eq_setIfInBounds, hlt]
      have hperm := hreadPerm r hr hrr
      have hrd : mem.read128? (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32) =
          .ok (mem.read128 (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32)) := by
        simp [Memory.read128?, hinv.perms.1, hperm]
      have hrM : r < st.mem.size := by rw [hinv.memSize]; exact hr
      have hrowEq : row = st.mem[r]! := by
        simp only [Array.getElem?_eq_getElem hrM, Option.some.injEq] at hrow
        simpa [Array.getElem!_eq_getD, Array.getD, hrM] using hrow.symm
      subst hrowEq
      have hpack : mem.read128 (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32) =
          pack4U32 ((LaneDag.eval st.dag init).getD (st.mem[r]!).l0 0)
                   ((LaneDag.eval st.dag init).getD (st.mem[r]!).l1 0)
                   ((LaneDag.eval st.dag init).getD (st.mem[r]!).l2 0)
                   ((LaneDag.eval st.dag init).getD (st.mem[r]!).l3 0) := by
        rw [read128_eq_pack4U32]
        have r0 := (hinv.rows r hr ⟨0, by decide⟩).2
        have r1 := (hinv.rows r hr ⟨1, by decide⟩).2
        have r2 := (hinv.rows r hr ⟨2, by decide⟩).2
        have r3 := (hinv.rows r hr ⟨3, by decide⟩).2
        simp only [Row4.get, Nat.mul_zero] at r0 r1 r2 r3
        rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at r0
        rw [show UInt64.ofNat (4 * 1) = 4 from rfl] at r1
        rw [show UInt64.ofNat (4 * 2) = 8 from rfl] at r2
        rw [show UInt64.ofNat (4 * 3) = 12 from rfl] at r3
        rw [r0, r1, r2, r3]
      refine ⟨xmms.set dst (some (mem.read128 (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32))), mem,
        by simp only [VecInst.exec, haddr, hrd, bind, Option.bind_some, pure], ?_, DagExtends.refl _, ?_, fun _ _ h => h⟩
      · exact {
          wf := hinv.wf
          xmmsSize := by rw [X86.Xmms.size_set]; exact hinv.xmmsSize
          symXmmsSize := by simp [symXmmSet, hinv.symXmmsSize]
          memSize := hinv.memSize
          rrSize := by simp [hinv.rrSize]
          wrSize := hinv.wrSize
          perms := hinv.perms
          outside := hinv.outside
          rows := hinv.rows
          xmmsMatch := fun x r' hx => by
            rw [symXmmGet_set hinv.symXmmsSize] at hx
            rw [X86.Xmms.get_set _ hinv.xmmsSize]
            by_cases hxeq : x = dst
            · subst hxeq; simp only [↓reduceIte, Option.some.injEq] at hx ⊢; subst hx
              exact ⟨fun l => (hinv.rows r hr l).1, hpack⟩
            · simp only [hxeq, ↓reduceIte] at hx ⊢; exact hinv.xmmsMatch x r' hx
        }
      · intro r' hr' h'
        have hlt2 : r' < st.readRows.size := by rw [hinv.rrSize]; exact hr'
        by_cases hrr' : r' = r
        · subst hrr'; exact hrr
        · rw [arr_getD_set_ne _ _ _ _ _ hlt2 hrr']; exact h'
  | vstore128 dst src =>
      simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq,
        guard, pure] at hsym
      obtain ⟨_, _, r, hlu, row, hget, rfl⟩ := hsym
      obtain ⟨hba, hidx, hr, hdisp⟩ := lookupRow_spec hlu
      obtain ⟨hrowLt, hxGet⟩ := hinv.xmmsMatch src row hget
      have hdstEq : dst = { base, index := none, disp := rowOffs[r]! } := by
        cases dst; simp only at hba hidx hdisp; subst hba hidx hdisp; rfl
      have haddr : evalAmode ρ ctx dst = some (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32) := by
        rw [hdstEq, evalAmode_of_base, hbase]; simp
      have hwr : (st.writeRows.set! r true).getD r false = true := by
        have hlt : r < st.writeRows.size := by rw [hinv.wrSize]; exact hr
        simp [Array.getD, Array.set!_eq_setIfInBounds, hlt]
      have hperm := hwritePerm r hr hwr
      let vec := pack4U32
        ((LaneDag.eval st.dag init).getD row.l0 0)
        ((LaneDag.eval st.dag init).getD row.l1 0)
        ((LaneDag.eval st.dag init).getD row.l2 0)
        ((LaneDag.eval st.dag init).getD row.l3 0)
      have hw128 : mem.write128? (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32)
            (pack4U32 ((LaneDag.eval st.dag init).getD row.l0 0) ((LaneDag.eval st.dag init).getD row.l1 0)
                      ((LaneDag.eval st.dag init).getD row.l2 0) ((LaneDag.eval st.dag init).getD row.l3 0)) =
          .ok (mem.write128 (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32) vec) := by
        simp only [Memory.write128?, hinv.perms.2, hperm, ↓reduceIte]; rfl
      have hmemSz : st.mem.size = rowOffs.size := hinv.memSize
      refine ⟨xmms, mem.write128 (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32) vec,
        by simp only [VecInst.exec, haddr, hxGet, hw128, bind, Option.bind_some, pure], ?_, DagExtends.refl _, fun _ _ h => h, ?_⟩
      · exact {
          wf := hinv.wf
          xmmsSize := hinv.xmmsSize
          symXmmsSize := hinv.symXmmsSize
          memSize := by simp [hmemSz]
          rrSize := hinv.rrSize
          wrSize := by simp [hinv.wrSize]
          perms := ⟨by rw [(write128_perms _ _ _).1, hinv.perms.1],
                    by rw [(write128_perms _ _ _).2, hinv.perms.2]⟩
          outside := fun p hp => by
            rw [write128_bytes_other]
            · exact hinv.outside p hp
            · intro b hb; exact hp r hr b hb
          rows := fun r' hr' l' => by
            by_cases hrr : r' = r
            · subst hrr
              have hgetM : (st.mem.set! r' row)[r']! = row := by
                have hlt : r' < st.mem.size := by omega
                rw [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD,
                  arr_getD_eq_getElem _ _ _ (by simp [hlt]), Array.getElem_setIfInBounds_self]
              rw [hgetM]
              refine ⟨hrowLt l', ?_⟩
              have hval := write128_read32_lane mem (baseAddr + X86.signExtend32 (rowOffs[r']!).toUInt32)
                ⟨(LaneDag.eval st.dag init).getD row.l0 0, (LaneDag.eval st.dag init).getD row.l1 0,
                 (LaneDag.eval st.dag init).getD row.l2 0, (LaneDag.eval st.dag init).getD row.l3 0⟩ l'
              exact hval.trans (row4_get_map (fun id => (LaneDag.eval st.dag init).getD id 0) row l')
            · have hgetM : (st.mem.set! r row)[r']! = st.mem[r']! := by
                have hlt2 : r' < st.mem.size := by omega
                rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, arr_getD_set_ne _ _ _ _ _ hlt2 hrr]
              rw [hgetM]
              obtain ⟨hlt0, hev0⟩ := hinv.rows r' hr' l'
              refine ⟨hlt0, ?_⟩
              rw [write128_read32_disjoint]
              · exact hev0
              · intro b1 hb1 b2 hb2
                have hltL := l'.isLt
                rw [UInt64.add_assoc, ← UInt64.ofNat_add]
                exact rowOffsOk_disjoint hok baseAddr hr' hr hrr (by omega) hb1
          xmmsMatch := hinv.xmmsMatch
        }
      · intro r' hr' h'
        have hlt2 : r' < st.writeRows.size := by rw [hinv.wrSize]; exact hr'
        by_cases hrr' : r' = r
        · subst hrr'; exact hwr
        · rw [arr_getD_set_ne _ _ _ _ _ hlt2 hrr']; exact h'
  | vmov dst src =>
      simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨row, hget, rfl⟩ := hsym
      obtain ⟨hrowLt, hxGet⟩ := hinv.xmmsMatch src row hget
      exact mkXmmStep hinv.wf (DagExtends.refl _) hrowLt rfl (by simp [VecInst.exec, hxGet]) rfl
  | vzero dst =>
      simp only [symStepVec, Option.some.injEq] at hsym
      obtain ⟨hzlt, hwf', hext, hzev⟩ := mkConst_spec hinv.wf 0 init
      let p := st.dag.mkConst 0
      exact mkXmmStep hwf' hext (fun l => by rcases l with ⟨l, hl⟩; match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ => exact hzlt)
        (by rw [hzev, pack4U32_zero]) (by simp [VecInst.exec]) hsym.symm
  | vbin op dst src =>
      have hgeneric : ∀ {op' : X86.VecBinOp} {bop : U32BinOp} {a b : Row4 Nat},
          U32BinOp.ofVecBinOp? op' = some bop →
          symXmmGet st.xmms dst = some a → symXmmGet st.xmms src = some b →
          let p0 := st.dag.mkBin bop a.l0 b.l0
          let p1 := p0.2.mkBin bop a.l1 b.l1
          let p2 := p1.2.mkBin bop a.l2 b.l2
          let p3 := p2.2.mkBin bop a.l3 b.l3
          st' = { st with dag := p3.2, xmms := symXmmSet st.xmms dst ⟨p0.1, p1.1, p2.1, p3.1⟩ } →
          op = op' →
          ∃ xmms' mem', (VecInst.vbin op dst src).exec ρ xmms mem ctx = some (ρ, xmms', mem') ∧
            VecInv base rowOffs mem₀ init baseAddr xmms' mem' st' ∧
            DagExtends st.dag st'.dag ∧
            (∀ r < rowOffs.size, st.readRows.getD r false = true → st'.readRows.getD r false = true) ∧
            (∀ r < rowOffs.size, st.writeRows.getD r false = true → st'.writeRows.getD r false = true) := by
        intro op' bop a b hbop ha hb p0 p1 p2 p3 hstEq hopEq
        subst hopEq
        obtain ⟨haLt, hxa⟩ := hinv.xmmsMatch dst a ha
        obtain ⟨hbLt, hxb⟩ := hinv.xmmsMatch src b hb
        have ha0 : a.l0 < st.dag.size := haLt ⟨0, by decide⟩
        have ha1 : a.l1 < st.dag.size := haLt ⟨1, by decide⟩
        have ha2 : a.l2 < st.dag.size := haLt ⟨2, by decide⟩
        have ha3 : a.l3 < st.dag.size := haLt ⟨3, by decide⟩
        have hb0 : b.l0 < st.dag.size := hbLt ⟨0, by decide⟩
        have hb1 : b.l1 < st.dag.size := hbLt ⟨1, by decide⟩
        have hb2 : b.l2 < st.dag.size := hbLt ⟨2, by decide⟩
        have hb3 : b.l3 < st.dag.size := hbLt ⟨3, by decide⟩
        obtain ⟨h0lt, hwf1, hext1, h0ev⟩ := mkBin_spec hinv.wf bop ha0 hb0 init
        obtain ⟨h1lt, hwf2, hext2, h1ev⟩ := mkBin_spec hwf1 bop (Nat.lt_of_lt_of_le ha1 hext1.1) (Nat.lt_of_lt_of_le hb1 hext1.1) init
        obtain ⟨h2lt, hwf3, hext3, h2ev⟩ := mkBin_spec hwf2 bop (Nat.lt_of_lt_of_le ha2 (hext1.trans hext2).1) (Nat.lt_of_lt_of_le hb2 (hext1.trans hext2).1) init
        obtain ⟨h3lt, hwf4, hext4, h3ev⟩ := mkBin_spec hwf3 bop (Nat.lt_of_lt_of_le ha3 (hext1.trans (hext2.trans hext3)).1) (Nat.lt_of_lt_of_le hb3 (hext1.trans (hext2.trans hext3)).1) init
        have hext04 := hext1.trans (hext2.trans (hext3.trans hext4))
        have hext14 := hext2.trans (hext3.trans hext4)
        have hext24 := hext3.trans hext4
        have hrowLt : ∀ l : Fin 4, (Row4.mk p0.1 p1.1 p2.1 p3.1).get l < p3.2.size := by
          intro l; rcases l with ⟨l, hl⟩
          match l, hl with
          | 0, _ => exact Nat.lt_of_lt_of_le h0lt hext14.1
          | 1, _ => exact Nat.lt_of_lt_of_le h1lt hext24.1
          | 2, _ => exact Nat.lt_of_lt_of_le h2lt hext4.1
          | 3, _ => exact h3lt
        have hvEq : op.apply (pack4U32 ((LaneDag.eval st.dag init).getD a.l0 0) ((LaneDag.eval st.dag init).getD a.l1 0)
                                       ((LaneDag.eval st.dag init).getD a.l2 0) ((LaneDag.eval st.dag init).getD a.l3 0))
                             (pack4U32 ((LaneDag.eval st.dag init).getD b.l0 0) ((LaneDag.eval st.dag init).getD b.l1 0)
                                       ((LaneDag.eval st.dag init).getD b.l2 0) ((LaneDag.eval st.dag init).getD b.l3 0)) =
            pack4U32 ((LaneDag.eval p3.2 init).getD p0.1 0) ((LaneDag.eval p3.2 init).getD p1.1 0)
                     ((LaneDag.eval p3.2 init).getD p2.1 0) ((LaneDag.eval p3.2 init).getD p3.1 0) := by
          have hvb := vecBinOp_pack4U32 hbop
            ⟨(LaneDag.eval st.dag init).getD a.l0 0, (LaneDag.eval st.dag init).getD a.l1 0,
             (LaneDag.eval st.dag init).getD a.l2 0, (LaneDag.eval st.dag init).getD a.l3 0⟩
            ⟨(LaneDag.eval st.dag init).getD b.l0 0, (LaneDag.eval st.dag init).getD b.l1 0,
             (LaneDag.eval st.dag init).getD b.l2 0, (LaneDag.eval st.dag init).getD b.l3 0⟩
          rw [hvb]; dsimp only
          rw [eval_getD_extends hext14 init h0lt, h0ev,
              eval_getD_extends hext24 init h1lt, h1ev,
              eval_getD_extends hext4 init h2lt, h2ev, h3ev,
              eval_getD_extends hext1 init ha1, eval_getD_extends hext1 init hb1,
              eval_getD_extends (hext1.trans hext2) init ha2, eval_getD_extends (hext1.trans hext2) init hb2,
              eval_getD_extends (hext1.trans (hext2.trans hext3)) init ha3,
              eval_getD_extends (hext1.trans (hext2.trans hext3)) init hb3]
        exact mkXmmStep (row := ⟨p0.1, p1.1, p2.1, p3.1⟩) hwf4 hext04 hrowLt hvEq (by simp [VecInst.exec, hxa, hxb]) hstEq
      cases op with
      | pcmpeqd =>
          simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq,
            guard, pure] at hsym
          obtain ⟨_, hds, a, ha, rfl⟩ := hsym
          have hdstEq : dst = src := by simpa using hds
          subst hdstEq
          obtain ⟨_, hxa⟩ := hinv.xmmsMatch dst a ha
          obtain ⟨h1lt, hwf', hext, h1ev⟩ := mkConst_spec hinv.wf 0xffffffff init
          let p := st.dag.mkConst 0xffffffff
          have hvEq : X86.Table.vecEq32
              (pack4U32 ((LaneDag.eval st.dag init).getD a.l0 0) ((LaneDag.eval st.dag init).getD a.l1 0)
                        ((LaneDag.eval st.dag init).getD a.l2 0) ((LaneDag.eval st.dag init).getD a.l3 0))
              (pack4U32 ((LaneDag.eval st.dag init).getD a.l0 0) ((LaneDag.eval st.dag init).getD a.l1 0)
                        ((LaneDag.eval st.dag init).getD a.l2 0) ((LaneDag.eval st.dag init).getD a.l3 0)) =
              pack4U32 ((LaneDag.eval p.2 init).getD p.1 0) ((LaneDag.eval p.2 init).getD p.1 0)
                       ((LaneDag.eval p.2 init).getD p.1 0) ((LaneDag.eval p.2 init).getD p.1 0) := by
            rw [h1ev]; exact vecEq32_self _
          exact mkXmmStep (row := ⟨p.1, p.1, p.1, p.1⟩) hwf' hext
            (fun l => by rcases l with ⟨l, hl⟩; match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ => exact h1lt)
            hvEq (by simp [VecInst.exec, X86.VecBinOp.apply, hxa]) rfl
      | punpckldq =>
          simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
          obtain ⟨a, ha, b, hb, rfl⟩ := hsym
          obtain ⟨haLt, hxa⟩ := hinv.xmmsMatch dst a ha
          obtain ⟨hbLt, hxb⟩ := hinv.xmmsMatch src b hb
          have hrowLt : ∀ l : Fin 4, (Row4.mk a.l0 b.l0 a.l1 b.l1).get l < st.dag.size := by
            intro l; rcases l with ⟨l, hl⟩
            match l, hl with
            | 0, _ => exact haLt ⟨0, by decide⟩
            | 1, _ => exact hbLt ⟨0, by decide⟩
            | 2, _ => exact haLt ⟨1, by decide⟩
            | 3, _ => exact hbLt ⟨1, by decide⟩
          have hvEq : X86.Table.vecUnpackLo32
              (pack4U32 ((LaneDag.eval st.dag init).getD a.l0 0) ((LaneDag.eval st.dag init).getD a.l1 0)
                        ((LaneDag.eval st.dag init).getD a.l2 0) ((LaneDag.eval st.dag init).getD a.l3 0))
              (pack4U32 ((LaneDag.eval st.dag init).getD b.l0 0) ((LaneDag.eval st.dag init).getD b.l1 0)
                        ((LaneDag.eval st.dag init).getD b.l2 0) ((LaneDag.eval st.dag init).getD b.l3 0)) =
              pack4U32 ((LaneDag.eval st.dag init).getD a.l0 0) ((LaneDag.eval st.dag init).getD b.l0 0)
                       ((LaneDag.eval st.dag init).getD a.l1 0) ((LaneDag.eval st.dag init).getD b.l1 0) :=
            vecUnpackLo32_pack4U32 _ _ _ _ _ _ _ _
          exact mkXmmStep (row := ⟨a.l0, b.l0, a.l1, b.l1⟩) hinv.wf (DagExtends.refl _) hrowLt hvEq
            (by simp [VecInst.exec, X86.VecBinOp.apply, hxa, hxb]) rfl
      | pshufb =>
          simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
          obtain ⟨a, ha, m, hm, m0, hm0, m1, hm1, m2, hm2, m3, hm3, k, hk, rfl⟩ := hsym
          obtain ⟨haLt, hxa⟩ := hinv.xmmsMatch dst a ha
          obtain ⟨_, hxm⟩ := hinv.xmmsMatch src m hm
          have ha0 : a.l0 < st.dag.size := haLt ⟨0, by decide⟩
          have ha1 : a.l1 < st.dag.size := haLt ⟨1, by decide⟩
          have ha2 : a.l2 < st.dag.size := haLt ⟨2, by decide⟩
          have ha3 : a.l3 < st.dag.size := haLt ⟨3, by decide⟩
          have hevM0 := evalConst?_sound hinv.wf init _ _ _ hm0
          have hevM1 := evalConst?_sound hinv.wf init _ _ _ hm1
          have hevM2 := evalConst?_sound hinv.wf init _ _ _ hm2
          have hevM3 := evalConst?_sound hinv.wf init _ _ _ hm3
          have hmodK : k % 32 = k := Nat.mod_eq_of_lt (pshufbRotCount?_lt hk)
          obtain ⟨h0lt, hwf1, hext1, h0ev⟩ := mkRor_spec hinv.wf ha0 k init
          let p0 := st.dag.mkRor a.l0 k
          obtain ⟨h1lt, hwf2, hext2, h1ev⟩ := mkRor_spec hwf1 (Nat.lt_of_lt_of_le ha1 hext1.1) k init
          let p1 := p0.2.mkRor a.l1 k
          obtain ⟨h2lt, hwf3, hext3, h2ev⟩ := mkRor_spec hwf2 (Nat.lt_of_lt_of_le ha2 (hext1.trans hext2).1) k init
          let p2 := p1.2.mkRor a.l2 k
          obtain ⟨h3lt, hwf4, hext4, h3ev⟩ := mkRor_spec hwf3 (Nat.lt_of_lt_of_le ha3 (hext1.trans (hext2.trans hext3)).1) k init
          let p3 := p2.2.mkRor a.l3 k
          have hext04 := hext1.trans (hext2.trans (hext3.trans hext4))
          have hext14 := hext2.trans (hext3.trans hext4)
          have hext24 := hext3.trans hext4
          have hrowLt : ∀ l : Fin 4, (Row4.mk p0.1 p1.1 p2.1 p3.1).get l < p3.2.size := by
            intro l; rcases l with ⟨l, hl⟩
            match l, hl with
            | 0, _ => exact Nat.lt_of_lt_of_le h0lt hext14.1
            | 1, _ => exact Nat.lt_of_lt_of_le h1lt hext24.1
            | 2, _ => exact Nat.lt_of_lt_of_le h2lt hext4.1
            | 3, _ => exact h3lt
          have hvEq : X86.Table.vecShufB
              (pack4U32 ((LaneDag.eval st.dag init).getD a.l0 0) ((LaneDag.eval st.dag init).getD a.l1 0)
                        ((LaneDag.eval st.dag init).getD a.l2 0) ((LaneDag.eval st.dag init).getD a.l3 0))
              (pack4U32 ((LaneDag.eval st.dag init).getD m.l0 0) ((LaneDag.eval st.dag init).getD m.l1 0)
                        ((LaneDag.eval st.dag init).getD m.l2 0) ((LaneDag.eval st.dag init).getD m.l3 0)) =
              pack4U32 ((LaneDag.eval p3.2 init).getD p0.1 0) ((LaneDag.eval p3.2 init).getD p1.1 0)
                       ((LaneDag.eval p3.2 init).getD p2.1 0) ((LaneDag.eval p3.2 init).getD p3.1 0) := by
            rw [hevM0, hevM1, hevM2, hevM3, vecShufB_rot_pack4U32 _ _ _ _ _ _ _ _ _ hk]
            rw [eval_getD_extends hext14 init h0lt, h0ev,
                eval_getD_extends hext24 init h1lt, h1ev,
                eval_getD_extends hext4 init h2lt, h2ev, h3ev, hmodK,
                eval_getD_extends hext1 init ha1,
                eval_getD_extends (hext1.trans hext2) init ha2,
                eval_getD_extends (hext1.trans (hext2.trans hext3)) init ha3]
          exact mkXmmStep (row := ⟨p0.1, p1.1, p2.1, p3.1⟩) hwf4 hext04 hrowLt hvEq (by simp [VecInst.exec, X86.VecBinOp.apply, hxa, hxm]) rfl
      | pxor | por | pand | paddb | paddd | paddq | psubb | psubd | punpckhdq | pcmpeqb =>
          simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
          obtain ⟨bop, hbop, a, ha, b, hb, rfl⟩ := hsym
          exact hgeneric hbop ha hb rfl rfl
  | vshift op dst imm =>
      simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq,
        guard, pure] at hsym
      obtain ⟨_, hk, a, ha, rfl⟩ := hsym
      have hk' : imm.toNat < 32 := by simpa using hk
      have hmod : imm.toNat % 32 = imm.toNat := Nat.mod_eq_of_lt hk'
      obtain ⟨haLt, hxa⟩ := hinv.xmmsMatch dst a ha
      have ha0 : a.l0 < st.dag.size := haLt ⟨0, by decide⟩
      have ha1 : a.l1 < st.dag.size := haLt ⟨1, by decide⟩
      have ha2 : a.l2 < st.dag.size := haLt ⟨2, by decide⟩
      have ha3 : a.l3 < st.dag.size := haLt ⟨3, by decide⟩
      cases op with
      | pslld =>
          obtain ⟨h0lt, hwf1, hext1, h0ev⟩ := mkShl_spec hinv.wf ha0 imm.toNat init
          let p0 := st.dag.mkShl a.l0 imm.toNat
          obtain ⟨h1lt, hwf2, hext2, h1ev⟩ := mkShl_spec hwf1 (Nat.lt_of_lt_of_le ha1 hext1.1) imm.toNat init
          let p1 := p0.2.mkShl a.l1 imm.toNat
          obtain ⟨h2lt, hwf3, hext3, h2ev⟩ := mkShl_spec hwf2 (Nat.lt_of_lt_of_le ha2 (hext1.trans hext2).1) imm.toNat init
          let p2 := p1.2.mkShl a.l2 imm.toNat
          obtain ⟨h3lt, hwf4, hext4, h3ev⟩ := mkShl_spec hwf3 (Nat.lt_of_lt_of_le ha3 (hext1.trans (hext2.trans hext3)).1) imm.toNat init
          let p3 := p2.2.mkShl a.l3 imm.toNat
          have hext04 := hext1.trans (hext2.trans (hext3.trans hext4))
          have hext14 := hext2.trans (hext3.trans hext4)
          have hext24 := hext3.trans hext4
          have hrowLt : ∀ l : Fin 4, (Row4.mk p0.1 p1.1 p2.1 p3.1).get l < p3.2.size := by
            intro l; rcases l with ⟨l, hl⟩
            match l, hl with
            | 0, _ => exact Nat.lt_of_lt_of_le h0lt hext14.1
            | 1, _ => exact Nat.lt_of_lt_of_le h1lt hext24.1
            | 2, _ => exact Nat.lt_of_lt_of_le h2lt hext4.1
            | 3, _ => exact h3lt
          have hvEq : X86.VecShiftOp.pslld.apply
              (pack4U32 ((LaneDag.eval st.dag init).getD a.l0 0) ((LaneDag.eval st.dag init).getD a.l1 0)
                        ((LaneDag.eval st.dag init).getD a.l2 0) ((LaneDag.eval st.dag init).getD a.l3 0)) imm =
              pack4U32 ((LaneDag.eval p3.2 init).getD p0.1 0) ((LaneDag.eval p3.2 init).getD p1.1 0)
                       ((LaneDag.eval p3.2 init).getD p2.1 0) ((LaneDag.eval p3.2 init).getD p3.1 0) := by
            have hvs := vecShiftOp_pack4U32 .pslld
              ⟨(LaneDag.eval st.dag init).getD a.l0 0, (LaneDag.eval st.dag init).getD a.l1 0,
               (LaneDag.eval st.dag init).getD a.l2 0, (LaneDag.eval st.dag init).getD a.l3 0⟩ hk'
            rw [hvs]
            dsimp only
            rw [eval_getD_extends hext14 init h0lt, h0ev,
                eval_getD_extends hext24 init h1lt, h1ev,
                eval_getD_extends hext4 init h2lt, h2ev, h3ev, hmod,
                eval_getD_extends hext1 init ha1,
                eval_getD_extends (hext1.trans hext2) init ha2,
                eval_getD_extends (hext1.trans (hext2.trans hext3)) init ha3]
          exact mkXmmStep hwf4 hext04 hrowLt hvEq (by simp [VecInst.exec, hxa]) rfl
      | psrld =>
          obtain ⟨h0lt, hwf1, hext1, h0ev⟩ := mkShr_spec hinv.wf ha0 imm.toNat init
          let p0 := st.dag.mkShr a.l0 imm.toNat
          obtain ⟨h1lt, hwf2, hext2, h1ev⟩ := mkShr_spec hwf1 (Nat.lt_of_lt_of_le ha1 hext1.1) imm.toNat init
          let p1 := p0.2.mkShr a.l1 imm.toNat
          obtain ⟨h2lt, hwf3, hext3, h2ev⟩ := mkShr_spec hwf2 (Nat.lt_of_lt_of_le ha2 (hext1.trans hext2).1) imm.toNat init
          let p2 := p1.2.mkShr a.l2 imm.toNat
          obtain ⟨h3lt, hwf4, hext4, h3ev⟩ := mkShr_spec hwf3 (Nat.lt_of_lt_of_le ha3 (hext1.trans (hext2.trans hext3)).1) imm.toNat init
          let p3 := p2.2.mkShr a.l3 imm.toNat
          have hext04 := hext1.trans (hext2.trans (hext3.trans hext4))
          have hext14 := hext2.trans (hext3.trans hext4)
          have hext24 := hext3.trans hext4
          have hrowLt : ∀ l : Fin 4, (Row4.mk p0.1 p1.1 p2.1 p3.1).get l < p3.2.size := by
            intro l; rcases l with ⟨l, hl⟩
            match l, hl with
            | 0, _ => exact Nat.lt_of_lt_of_le h0lt hext14.1
            | 1, _ => exact Nat.lt_of_lt_of_le h1lt hext24.1
            | 2, _ => exact Nat.lt_of_lt_of_le h2lt hext4.1
            | 3, _ => exact h3lt
          have hvEq : X86.VecShiftOp.psrld.apply
              (pack4U32 ((LaneDag.eval st.dag init).getD a.l0 0) ((LaneDag.eval st.dag init).getD a.l1 0)
                        ((LaneDag.eval st.dag init).getD a.l2 0) ((LaneDag.eval st.dag init).getD a.l3 0)) imm =
              pack4U32 ((LaneDag.eval p3.2 init).getD p0.1 0) ((LaneDag.eval p3.2 init).getD p1.1 0)
                       ((LaneDag.eval p3.2 init).getD p2.1 0) ((LaneDag.eval p3.2 init).getD p3.1 0) := by
            have hvs := vecShiftOp_pack4U32 .psrld
              ⟨(LaneDag.eval st.dag init).getD a.l0 0, (LaneDag.eval st.dag init).getD a.l1 0,
               (LaneDag.eval st.dag init).getD a.l2 0, (LaneDag.eval st.dag init).getD a.l3 0⟩ hk'
            rw [hvs]
            dsimp only
            rw [eval_getD_extends hext14 init h0lt, h0ev,
                eval_getD_extends hext24 init h1lt, h1ev,
                eval_getD_extends hext4 init h2lt, h2ev, h3ev, hmod,
                eval_getD_extends hext1 init ha1,
                eval_getD_extends (hext1.trans hext2) init ha2,
                eval_getD_extends (hext1.trans (hext2.trans hext3)) init ha3]
          exact mkXmmStep hwf4 hext04 hrowLt hvEq (by simp [VecInst.exec, hxa]) rfl
  | vpshufd dst src imm =>
      simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨a, ha, rfl⟩ := hsym
      obtain ⟨haLt, hxa⟩ := hinv.xmmsMatch src a ha
      let m := imm.toNat
      let i0 : Fin 4 := ⟨m % 4, Nat.mod_lt _ (by decide)⟩
      let i1 : Fin 4 := ⟨(m / 4) % 4, Nat.mod_lt _ (by decide)⟩
      let i2 : Fin 4 := ⟨(m / 16) % 4, Nat.mod_lt _ (by decide)⟩
      let i3 : Fin 4 := ⟨(m / 64) % 4, Nat.mod_lt _ (by decide)⟩
      have hvEq : vecShuf32 (pack4U32 ((LaneDag.eval st.dag init).getD a.l0 0) ((LaneDag.eval st.dag init).getD a.l1 0)
                                      ((LaneDag.eval st.dag init).getD a.l2 0) ((LaneDag.eval st.dag init).getD a.l3 0))
                            (X86.signExtend8 imm) =
          pack4U32 ((LaneDag.eval st.dag init).getD (a.get i0) 0) ((LaneDag.eval st.dag init).getD (a.get i1) 0)
                   ((LaneDag.eval st.dag init).getD (a.get i2) 0) ((LaneDag.eval st.dag init).getD (a.get i3) 0) := by
        have hsh := vecShuf32_pack4U32
          ⟨(LaneDag.eval st.dag init).getD a.l0 0, (LaneDag.eval st.dag init).getD a.l1 0,
           (LaneDag.eval st.dag init).getD a.l2 0, (LaneDag.eval st.dag init).getD a.l3 0⟩ imm
        rw [hsh]
        dsimp only
        rw [row4_get_map (fun id => (LaneDag.eval st.dag init).getD id 0) a,
            row4_get_map (fun id => (LaneDag.eval st.dag init).getD id 0) a,
            row4_get_map (fun id => (LaneDag.eval st.dag init).getD id 0) a,
            row4_get_map (fun id => (LaneDag.eval st.dag init).getD id 0) a]
      have hrowLt : ∀ l : Fin 4, (Row4.mk (a.get i0) (a.get i1) (a.get i2) (a.get i3)).get l < st.dag.size := by
        intro l; rcases l with ⟨l, hl⟩
        match l, hl with
        | 0, _ => exact haLt i0
        | 1, _ => exact haLt i1
        | 2, _ => exact haLt i2
        | 3, _ => exact haLt i3
      exact mkXmmStep hinv.wf (DagExtends.refl _) hrowLt hvEq (by simp [VecInst.exec, hxa]) rfl
  | _ => simp [symStepVec] at hsym

private theorem symExecVec_sound {base : Option (Base VReg)} {rowOffs : Array Int32}
    {ρ : Env} {mem₀ : Memory} {ctx : Word} {init : Nat → Fin 4 → UInt32} {baseAddr : Word}
    (hok : rowOffsOk rowOffs = true) (hbase : evalBase ρ ctx base = some baseAddr)
    (vec : List (VecInst VReg)) :
    ∀ {xmms : X86.Xmms} {mem : Memory} {st st' : SymVecState},
      VecInv base rowOffs mem₀ init baseAddr xmms mem st →
      vec.foldlM (symStepVec base rowOffs) st = some st' →
      (∀ r < rowOffs.size, st'.readRows.getD r false = true →
        Memory.rangeAllowed mem₀.readable (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32) 16 = true) →
      (∀ r < rowOffs.size, st'.writeRows.getD r false = true →
        Memory.rangeAllowed mem₀.writable (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32) 16 = true) →
      ∃ xmms' mem', execVecSeq ρ xmms mem ctx vec = some (ρ, xmms', mem') ∧
        VecInv base rowOffs mem₀ init baseAddr xmms' mem' st' ∧
        DagExtends st.dag st'.dag := by
  have hmono : ∀ (vs : List (VecInst VReg)) (s1 s2 : SymVecState),
      s1.readRows.size = rowOffs.size → s1.writeRows.size = rowOffs.size →
      vs.foldlM (symStepVec base rowOffs) s1 = some s2 →
      s2.readRows.size = rowOffs.size ∧ s2.writeRows.size = rowOffs.size ∧
      (∀ r < rowOffs.size, s1.readRows.getD r false = true → s2.readRows.getD r false = true) ∧
      (∀ r < rowOffs.size, s1.writeRows.getD r false = true → s2.writeRows.getD r false = true) := by
    intro vs
    induction vs with
    | nil =>
        intro s1 s2 hr hw hf; simp at hf; subst hf
        exact ⟨hr, hw, fun _ _ h => h, fun _ _ h => h⟩
    | cons v vs ih =>
        intro s1 s2 hr hw hf
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
        obtain ⟨sm, hm, hrest⟩ := hf
        have hstep : sm.readRows.size = rowOffs.size ∧ sm.writeRows.size = rowOffs.size ∧
            (∀ r < rowOffs.size, s1.readRows.getD r false = true → sm.readRows.getD r false = true) ∧
            (∀ r < rowOffs.size, s1.writeRows.getD r false = true → sm.writeRows.getD r false = true) := by
          cases v with
          | vload128 dst src =>
              simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
              obtain ⟨r, hlu, _, _, rfl⟩ := hm
              refine ⟨by simp [hr], hw, ?_, fun _ _ h => h⟩
              intro r' hr' h'
              have hlt : r' < s1.readRows.size := by omega
              by_cases hrr : r' = r
              · subst hrr; simp [Array.getD, Array.set!_eq_setIfInBounds, hlt]
              · rw [arr_getD_set_ne _ _ _ _ _ hlt hrr]; exact h'
          | vstore128 dst src =>
              simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq,
                guard, pure] at hm
              obtain ⟨_, _, r, hlu, _, _, rfl⟩ := hm
              refine ⟨hr, by simp [hw], fun _ _ h => h, ?_⟩
              intro r' hr' h'
              have hlt : r' < s1.writeRows.size := by omega
              by_cases hrr : r' = r
              · subst hrr; simp [Array.getD, Array.set!_eq_setIfInBounds, hlt]
              · rw [arr_getD_set_ne _ _ _ _ _ hlt hrr]; exact h'
          | vmov _ _ =>
              simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
              obtain ⟨_, _, rfl⟩ := hm; exact ⟨hr, hw, fun _ _ h => h, fun _ _ h => h⟩
          | vzero _ =>
              simp only [symStepVec, Option.some.injEq] at hm
              subst hm; exact ⟨hr, hw, fun _ _ h => h, fun _ _ h => h⟩
          | vbin _ _ _ =>
              obtain ⟨hrr, hww, _, _⟩ := symStepVec_vbin_inv hm
              exact ⟨hrr ▸ hr, hww ▸ hw, fun _ _ h => hrr ▸ h, fun _ _ h => hww ▸ h⟩
          | vshift _ _ _ =>
              simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq,
                guard, pure] at hm
              obtain ⟨_, _, _, _, rfl⟩ := hm; exact ⟨hr, hw, fun _ _ h => h, fun _ _ h => h⟩
          | vpshufd _ _ _ =>
              simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
              obtain ⟨_, _, rfl⟩ := hm; exact ⟨hr, hw, fun _ _ h => h, fun _ _ h => h⟩
          | _ => simp [symStepVec] at hm
        obtain ⟨hr2, hw2, hrm2, hwm2⟩ := ih sm s2 hstep.1 hstep.2.1 hrest
        exact ⟨hr2, hw2, fun r hr' h => hrm2 r hr' (hstep.2.2.1 r hr' h),
               fun r hr' h => hwm2 r hr' (hstep.2.2.2 r hr' h)⟩
  induction vec with
  | nil =>
      intro xmms mem st st' hinv hf _ _
      simp at hf; subst hf
      exact ⟨xmms, mem, rfl, hinv, DagExtends.refl _⟩
  | cons vi vis ih =>
      intro xmms mem st st' hinv hf hreadP hwriteP
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
      obtain ⟨stm, hm, hrest⟩ := hf
      have hsz1 : stm.readRows.size = rowOffs.size ∧ stm.writeRows.size = rowOffs.size := by
        have := hmono (vi :: vis) st st' hinv.rrSize hinv.wrSize (by simp [hm, hrest])
        cases vi with
        | vload128 _ _ =>
            simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
            obtain ⟨_, _, _, _, rfl⟩ := hm; exact ⟨by simp [hinv.rrSize], hinv.wrSize⟩
        | vstore128 _ _ =>
            simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq, guard, pure] at hm
            obtain ⟨_, _, _, _, _, _, rfl⟩ := hm; exact ⟨hinv.rrSize, by simp [hinv.wrSize]⟩
        | vmov _ _ =>
            simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
            obtain ⟨_, _, rfl⟩ := hm; exact ⟨hinv.rrSize, hinv.wrSize⟩
        | vzero _ =>
            simp only [symStepVec, Option.some.injEq] at hm; subst hm; exact ⟨hinv.rrSize, hinv.wrSize⟩
        | vbin _ _ _ =>
            obtain ⟨hrr, hww, _, _⟩ := symStepVec_vbin_inv hm
            exact ⟨hrr ▸ hinv.rrSize, hww ▸ hinv.wrSize⟩
        | vshift _ _ _ =>
            simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq, guard, pure] at hm
            obtain ⟨_, _, _, _, rfl⟩ := hm; exact ⟨hinv.rrSize, hinv.wrSize⟩
        | vpshufd _ _ _ =>
            simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
            obtain ⟨_, _, rfl⟩ := hm; exact ⟨hinv.rrSize, hinv.wrSize⟩
        | _ => simp [symStepVec] at hm
      obtain ⟨_, _, hrm, hwm⟩ := hmono vis stm st' hsz1.1 hsz1.2 hrest
      obtain ⟨xmms1, mem1, hex1, hinv1, hext1, _, _⟩ :=
        symStepVec_sound hok hbase hinv hm
          (fun r hr h => hreadP r hr (hrm r hr h))
          (fun r hr h => hwriteP r hr (hwm r hr h))
      obtain ⟨xmms2, mem2, hex2, hinv2, hext2⟩ := ih hinv1 hrest hreadP hwriteP
      exact ⟨xmms2, mem2, by simp [execVecSeq, hex1, hex2], hinv2, hext1.trans hext2⟩

/-! ## 7. `validateVecSlice_sound` -/

private theorem mem_eq_of_rows {rowOffs : Array Int32} {baseAddr : Word} {m1 m2 : Memory}
    (hr : m1.readable = m2.readable) (hw : m1.writable = m2.writable)
    (hout : ∀ p : Word,
      (∀ r < rowOffs.size, ∀ b < 16, p ≠ baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat b) →
      m1.bytes p = m2.bytes p)
    (hrows : ∀ r < rowOffs.size, ∀ l : Fin 4,
      (m1.read .w32 (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * l.val))).toUInt32 =
      (m2.read .w32 (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * l.val))).toUInt32) :
    m1 = m2 := by
  cases m1 with | mk b1 r1 w1 =>
  cases m2 with | mk b2 r2 w2 =>
  simp only at hr hw
  subst hr hw
  congr 1
  funext p
  by_cases hin : ∃ r < rowOffs.size, ∃ b < 16, p = baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat b
  · obtain ⟨r, hr', b, hb, rfl⟩ := hin
    have hl : b / 4 < 4 := by omega
    have hj : b % 4 < 4 := Nat.mod_lt b (by decide)
    have hlane := hrows r hr' ⟨b / 4, hl⟩
    have hbyte := read32_bytes_eq hlane hj
    have haddr : baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * (b / 4)) + UInt64.ofNat (b % 4) =
        baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat b := by
      rw [UInt64.add_assoc, ← UInt64.ofNat_add]; congr 2; omega
    rw [haddr] at hbyte
    exact hbyte
  · exact hout p fun r hr' b hb heq => hin ⟨r, hr', b, hb, heq⟩

/-- Environment agreement outside `dead` registers. -/
def EnvEq (D : List VReg) (ρ σ : Env) : Prop :=
  ∀ u, u ∉ D → ρ[u]? = σ[u]?

theorem EnvEq.refl (D : List VReg) (ρ : Env) : EnvEq D ρ ρ :=
  fun _ _ => rfl

theorem EnvEq.insert {D : List VReg} {ρ σ : Env} (h : EnvEq D ρ σ) (x : VReg) (v : Word) :
    EnvEq D (ρ.insert x v) (σ.insert x v) := by
  intro u hu
  by_cases hx : x = u
  · subst hx; simp
  · rw [env_insert_ne hx, env_insert_ne hx]; exact h u hu

/-- **Main translation-validation theorem**: if `validateVecSlice` accepts
`(base, rowOffs, slice, vec, dead)` and `slice` succeeds on `(ρ₀, mem₀, ctx)`,
then `vec` succeeds on `(σ₀, xmms₀, mem₀, ctx)` for any superset `D ⊇ dead`
avoided by `vec` with `EnvEq D ρ₀ σ₀` (and `xmms₀.size = 16`), leaving the exact
same final memory `mem'` and `EnvEq D ρ' σ₀`. -/
theorem validateVecSlice_sound {base : Option (Base VReg)} {rowOffs : Array Int32}
    {slice : List (Inst VReg)} {vec : List (VecInst VReg)} {dead D : List VReg}
    (hval : validateVecSlice base rowOffs slice vec dead = true)
    (hsub : ∀ d ∈ dead, d ∈ D)
    (havVec : ∀ vi ∈ vec, ∀ u ∈ (Inst.vec vi).uses, u ∉ D)
    {ρ₀ σ₀ ρ' : Env} {mem₀ mem' : Memory} {ctx : Word} {xmms₀ : X86.Xmms}
    (hxmSz : xmms₀.size = 16)
    (heq : EnvEq D ρ₀ σ₀)
    (hex : execSeq ρ₀ mem₀ ctx slice = some (ρ', mem')) :
    ∃ xmms', execVecSeq σ₀ xmms₀ mem₀ ctx vec = some (σ₀, xmms', mem') ∧
      xmms'.size = 16 ∧ EnvEq D ρ' σ₀ := by
  unfold validateVecSlice at hval
  split at hval
  · cases hval
  · rename_i hpre
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hpre
    obtain ⟨⟨hok, hbSafe⟩, hdIn⟩ := hpre
    cases hsc : symExecScalar base rowOffs slice with
    | none => simp [hsc] at hval
    | some sc =>
        simp only [hsc] at hval
        cases hvc : symExecVec base rowOffs sc.dag (initRowsDag rowOffs.size).2 vec with
        | none => simp [hvc] at hval
        | some vc =>
            simp only [hvc, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hval
            have hbSafe' : ∀ i ∈ slice, ∀ br, base = some (.r br) → br ∉ i.defs := by
              intro i hi br hbr
              simp only [baseSafe, hbr, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hbSafe
              have := hbSafe.2 i hi
              simpa [List.contains_iff_mem] using this
            have hdIn' : ∀ i ∈ slice, ∀ d ∈ i.defs, d ∈ dead := by
              intro i hi d hd
              simp only [defsInDead, List.all_eq_true] at hdIn
              simpa [List.contains_iff_mem] using hdIn i hi d hd
            have hbaseEq_of_mem : (∃ vi ∈ vec, (match vi with | .vload128 _ _ | .vstore128 _ _ => true | _ => false) = true) →
                evalBase σ₀ ctx base = evalBase ρ₀ ctx base := by
              intro ⟨vi, hvi, hmemVi⟩
              cases base with
              | none => rfl
              | some b =>
                  cases b with
                  | ctx => rfl
                  | r br =>
                      -- `vi` is a `vload128` or `vstore128` accepted by `symStepVec`, so its amode has `base = some (.r br)`
                      have hfoldAm : ∀ (vs : List (VecInst VReg)) (st1 st2 : SymVecState),
                          vs.foldlM (symStepVec (some (.r br)) rowOffs) st1 = some st2 →
                          ∀ v ∈ vs, (match v with | .vload128 _ _ | .vstore128 _ _ => true | _ => false) = true →
                          br ∈ (Inst.vec v).uses := by
                        intro vs; induction vs with
                        | nil => intro _ _ _ _ hv; cases hv
                        | cons x xs ih =>
                            intro st1 st2 hf v hv hmv
                            simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
                            obtain ⟨stm, hm, hrest⟩ := hf
                            rcases List.mem_cons.1 hv with rfl | hv
                            · cases v with
                              | vload128 _ am =>
                                  simp only [symStepVec, bind, Option.bind_eq_some_iff] at hm
                                  obtain ⟨r, hlu, _⟩ := hm
                                  obtain ⟨hba, _, _, _⟩ := lookupRow_spec hlu
                                  simp [Inst.uses, VecInst.uses, Amode.regs, hba]
                              | vstore128 am _ =>
                                  simp only [symStepVec, bind, Option.bind_eq_some_iff, guard, pure] at hm
                                  obtain ⟨_, _, r, hlu, _⟩ := hm
                                  obtain ⟨hba, _, _, _⟩ := lookupRow_spec hlu
                                  simp [Inst.uses, VecInst.uses, Amode.regs, hba]
                              | _ => simp at hmv
                            · exact ih stm st2 hrest v hv hmv
                      have hbrUse := hfoldAm vec _ vc hvc vi hvi hmemVi
                      simp only [evalBase]
                      exact (heq br (havVec vi hvi br hbrUse)).symm
            -- Helper: run `vec` with no memory ops (when `evalBase σ₀ ctx base` isn't needed)
            have hrunNoMemVec : ∀ (vs : List (VecInst VReg)) (st1 st2 : SymVecState) (xs : X86.Xmms),
                xs.size = 16 → st1.xmms.size = 16 →
                st1.readRows.size = rowOffs.size → st1.writeRows.size = rowOffs.size →
                (∀ x row, symXmmGet st1.xmms x = some row → ∃ v, xs.get x = some v) →
                vs.foldlM (symStepVec base rowOffs) st1 = some st2 →
                (∀ v ∈ vs, (match v with | .vload128 _ _ | .vstore128 _ _ => true | _ => false) = false) →
                ∃ xs', execVecSeq σ₀ xs mem₀ ctx vs = some (σ₀, xs', mem₀) ∧ xs'.size = 16 ∧ st2.mem = st1.mem := by
              intro vs; induction vs with
              | nil => intro st1 st2 xs hxs _ _ _ _ hf _; simp at hf; subst hf; exact ⟨xs, rfl, hxs, rfl⟩
              | cons vi vis ih =>
                  intro st1 st2 xs hxs hsymSz hrSz hwSz hxm hf hnm
                  simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
                  obtain ⟨stm, hm, hrest⟩ := hf
                  have hviNm := hnm vi (.head _)
                  cases vi with
                  | vload128 _ _ | vstore128 _ _ => simp at hviNm
                  | vmov dst src =>
                      simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                      obtain ⟨row, hget, rfl⟩ := hm; obtain ⟨v, hv⟩ := hxm src row hget
                      obtain ⟨xs', hex', hsz', hme⟩ := ih { st1 with xmms := symXmmSet st1.xmms dst row } st2
                        (xs.set dst (some v)) (by rw [X86.Xmms.size_set]; exact hxs)
                        (by simp [symXmmSet, hsymSz]) hrSz hwSz (symXmm_defined_set hsymSz hxs hxm)
                        hrest (fun w hw => hnm w (.tail _ hw))
                      exact ⟨xs', by simp [execVecSeq, VecInst.exec, hv, hex'], hsz', hme⟩
                  | vzero dst =>
                      simp only [symStepVec, Option.some.injEq] at hm; subst hm
                      obtain ⟨xs', hex', hsz', hme⟩ := ih
                        { st1 with dag := (st1.dag.mkConst 0).2, xmms := symXmmSet st1.xmms dst ⟨(st1.dag.mkConst 0).1, (st1.dag.mkConst 0).1, (st1.dag.mkConst 0).1, (st1.dag.mkConst 0).1⟩ }
                        st2 (xs.set dst (some 0)) (by rw [X86.Xmms.size_set]; exact hxs)
                        (by simp [symXmmSet, hsymSz]) hrSz hwSz (symXmm_defined_set hsymSz hxs hxm)
                        hrest (fun w hw => hnm w (.tail _ hw))
                      exact ⟨xs', by simp only [execVecSeq, VecInst.exec, bind, Option.bind_some, pure, hex'], hsz', hme⟩
                  | vbin op dst src =>
                      obtain ⟨_, _, ⟨ra, rb, hra, hrb⟩, dag', row', rfl⟩ := symStepVec_vbin_inv hm
                      obtain ⟨va, hva⟩ := hxm dst ra hra; obtain ⟨vb, hvb⟩ := hxm src rb hrb
                      obtain ⟨xs', hex', hsz', hme⟩ := ih
                        { st1 with dag := dag', xmms := symXmmSet st1.xmms dst row' }
                        st2 (xs.set dst (some (op.apply va vb))) (by rw [X86.Xmms.size_set]; exact hxs)
                        (by simp [symXmmSet, hsymSz]) hrSz hwSz (symXmm_defined_set hsymSz hxs hxm)
                        hrest (fun w hw => hnm w (.tail _ hw))
                      exact ⟨xs', by simp [execVecSeq, VecInst.exec, hva, hvb, hex'], hsz', hme⟩
                  | vshift op dst imm =>
                      simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq, guard, pure] at hm
                      obtain ⟨_, _, ra, hra, rfl⟩ := hm; obtain ⟨va, hva⟩ := hxm dst ra hra
                      cases op with
                      | pslld =>
                          let p0 := st1.dag.mkShl ra.l0 imm.toNat
                          let p1 := p0.2.mkShl ra.l1 imm.toNat
                          let p2 := p1.2.mkShl ra.l2 imm.toNat
                          let p3 := p2.2.mkShl ra.l3 imm.toNat
                          obtain ⟨xs', hex', hsz', hme⟩ := ih
                            { st1 with dag := p3.2, xmms := symXmmSet st1.xmms dst ⟨p0.1, p1.1, p2.1, p3.1⟩ }
                            st2 (xs.set dst (some (X86.VecShiftOp.pslld.apply va imm))) (by rw [X86.Xmms.size_set]; exact hxs)
                            (by simp [symXmmSet, hsymSz]) hrSz hwSz (symXmm_defined_set hsymSz hxs hxm)
                            hrest (fun w hw => hnm w (.tail _ hw))
                          exact ⟨xs', by simp [execVecSeq, VecInst.exec, hva, hex'], hsz', hme⟩
                      | psrld =>
                          let p0 := st1.dag.mkShr ra.l0 imm.toNat
                          let p1 := p0.2.mkShr ra.l1 imm.toNat
                          let p2 := p1.2.mkShr ra.l2 imm.toNat
                          let p3 := p2.2.mkShr ra.l3 imm.toNat
                          obtain ⟨xs', hex', hsz', hme⟩ := ih
                            { st1 with dag := p3.2, xmms := symXmmSet st1.xmms dst ⟨p0.1, p1.1, p2.1, p3.1⟩ }
                            st2 (xs.set dst (some (X86.VecShiftOp.psrld.apply va imm))) (by rw [X86.Xmms.size_set]; exact hxs)
                            (by simp [symXmmSet, hsymSz]) hrSz hwSz (symXmm_defined_set hsymSz hxs hxm)
                            hrest (fun w hw => hnm w (.tail _ hw))
                          exact ⟨xs', by simp [execVecSeq, VecInst.exec, hva, hex'], hsz', hme⟩
                  | vpshufd dst src imm =>
                      simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                      obtain ⟨ra, hra, rfl⟩ := hm; obtain ⟨va, hva⟩ := hxm src ra hra
                      let i0 : Fin 4 := ⟨imm.toNat % 4, Nat.mod_lt _ (by decide)⟩
                      let i1 : Fin 4 := ⟨(imm.toNat / 4) % 4, Nat.mod_lt _ (by decide)⟩
                      let i2 : Fin 4 := ⟨(imm.toNat / 16) % 4, Nat.mod_lt _ (by decide)⟩
                      let i3 : Fin 4 := ⟨(imm.toNat / 64) % 4, Nat.mod_lt _ (by decide)⟩
                      obtain ⟨xs', hex', hsz', hme⟩ := ih
                        { st1 with xmms := symXmmSet st1.xmms dst ⟨ra.get i0, ra.get i1, ra.get i2, ra.get i3⟩ }
                        st2 (xs.set dst (some (vecShuf32 va (X86.signExtend8 imm)))) (by rw [X86.Xmms.size_set]; exact hxs)
                        (by simp [symXmmSet, hsymSz]) hrSz hwSz (symXmm_defined_set hsymSz hxs hxm)
                        hrest (fun w hw => hnm w (.tail _ hw))
                      exact ⟨xs', by simp [execVecSeq, VecInst.exec, hva, hex'], hsz', hme⟩
                  | _ => simp [symStepVec] at hm
            -- Case split on whether `evalBase ρ₀ ctx base` is defined.
            cases hba : evalBase ρ₀ ctx base with
            | some baseAddr =>
                let init : Nat → Fin 4 → UInt32 := fun r l =>
                  (mem₀.read .w32 (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * l.val))).toUInt32
                obtain ⟨hwf0, hrowsSz0, hrows0⟩ := initRowsDag_spec rowOffs.size init
                have hinv0 : ScalarInv base rowOffs dead ρ₀ mem₀ ctx init baseAddr ρ₀ mem₀
                    { dag := (initRowsDag rowOffs.size).1, regs := [], mem := (initRowsDag rowOffs.size).2,
                      readMask := Array.replicate rowOffs.size ⟨false, false, false, false⟩,
                      writeMask := Array.replicate rowOffs.size ⟨false, false, false, false⟩ } := {
                  wf := hwf0
                  memSize := hrowsSz0
                  rmSize := by simp
                  wmSize := by simp
                  perms := ⟨rfl, rfl⟩
                  basePres := hba
                  outside := fun _ _ => rfl
                  rows := fun r hr l => ⟨(hrows0 r hr l).1, (hrows0 r hr l).2.symm⟩
                  regs := fun _ _ h => by simp [SymRegs.get?] at h
                  rmOk := fun r hr l h => by
                    have hget : (Array.replicate rowOffs.size (Row4.mk false false false false))[r]! = ⟨false, false, false, false⟩ := by
                      simp [hr]
                    rw [hget] at h
                    rcases l with ⟨l, hl⟩; match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ => simp [Row4.get] at h
                  wmOk := fun r hr l h => by
                    have hget : (Array.replicate rowOffs.size (Row4.mk false false false false))[r]! = ⟨false, false, false, false⟩ := by
                      simp [hr]
                    rw [hget] at h
                    rcases l with ⟨l, hl⟩; match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ => simp [Row4.get] at h
                  envDead := fun _ _ => rfl
                }
                have hscRun : ∀ (is : List (Inst VReg)) (ρ1 ρ2 : Env) (m1 m2 : Memory) (st1 st2 : SymScalarState),
                    (∀ i ∈ is, ∀ br, base = some (.r br) → br ∉ i.defs) →
                    (∀ i ∈ is, ∀ d ∈ i.defs, d ∈ dead) →
                    ScalarInv base rowOffs dead ρ₀ mem₀ ctx init baseAddr ρ1 m1 st1 →
                    is.foldlM (symStepScalar base rowOffs) st1 = some st2 →
                    execSeq ρ1 m1 ctx is = some (ρ2, m2) →
                    ScalarInv base rowOffs dead ρ₀ mem₀ ctx init baseAddr ρ2 m2 st2 ∧ DagExtends st1.dag st2.dag := by
                  intro is
                  induction is with
                  | nil =>
                      intro ρ1 ρ2 m1 m2 st1 st2 _ _ hinv hf hx
                      simp at hf hx; obtain ⟨rfl, rfl⟩ := hx; subst hf
                      exact ⟨hinv, DagExtends.refl _⟩
                  | cons i rest ih =>
                      intro ρ1 ρ2 m1 m2 st1 st2 hbS hdI hinv hf hx
                      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
                      obtain ⟨stm, hm, hrest⟩ := hf
                      simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
                      obtain ⟨⟨ρm, mm⟩, hx1, hxrest⟩ := hx
                      obtain ⟨hinvm, hext1⟩ := symStepScalar_sound hok (hbS i (.head _)) (hdI i (.head _)) hinv hm hx1
                      obtain ⟨hinv2, hext2⟩ := ih ρm ρ2 mm m2 stm st2
                        (fun x hx => hbS x (.tail _ hx)) (fun x hx => hdI x (.tail _ hx)) hinvm hrest hxrest
                      exact ⟨hinv2, hext1.trans hext2⟩
                obtain ⟨hinvSc, hext0Sc⟩ := hscRun slice ρ₀ ρ' mem₀ mem' _ sc hbSafe' hdIn' hinv0 hsc hex
                by_cases hhasMem : ∃ vi ∈ vec, (match vi with | .vload128 _ _ | .vstore128 _ _ => true | _ => false) = true
                · have hbaseEq := hbaseEq_of_mem hhasMem
                  have hvInv0 : VecInv base rowOffs mem₀ init baseAddr xmms₀ mem₀
                      { dag := sc.dag, xmms := Array.replicate 16 none, mem := (initRowsDag rowOffs.size).2,
                        readRows := Array.replicate rowOffs.size false,
                        writeRows := Array.replicate rowOffs.size false } := {
                    wf := hinvSc.wf
                    xmmsSize := hxmSz
                    symXmmsSize := by simp
                    memSize := hrowsSz0
                    rrSize := by simp
                    wrSize := by simp
                    perms := ⟨rfl, rfl⟩
                    outside := fun _ _ => rfl
                    rows := fun r hr l => by
                      obtain ⟨hlt0, hev0⟩ := hrows0 r hr l
                      exact ⟨Nat.lt_of_lt_of_le hlt0 hext0Sc.1, by rw [eval_getD_extends hext0Sc init hlt0, hev0]⟩
                    xmmsMatch := fun x _ hx => by simp [symXmmGet, X86.xmmIndex_lt x] at hx
                  }
                  have hreadP : ∀ r < rowOffs.size, vc.readRows.getD r false = true →
                      Memory.rangeAllowed mem₀.readable (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32) 16 = true := by
                    intro r hr hrr
                    have h1 := (hval r hr).1.1
                    simp only [hrr, Bool.not_true, Bool.false_or] at h1
                    have hlt : r < sc.readMask.size := by rw [hinvSc.rmSize]; exact hr
                    have hget : sc.readMask.getD r ⟨false, false, false, false⟩ = sc.readMask[r]! := by
                      simp [Array.getD, hlt]
                    rw [hget] at h1
                    simp only [Row4.allBool, Bool.and_eq_true] at h1
                    apply rangeAllowed_16_of_4x4
                    intro l; apply hinvSc.rmOk r hr l
                    rcases l with ⟨l, hl⟩
                    match l, hl with
                    | 0, _ => exact h1.1.1.1
                    | 1, _ => exact h1.1.1.2
                    | 2, _ => exact h1.1.2
                    | 3, _ => exact h1.2
                  have hwriteP : ∀ r < rowOffs.size, vc.writeRows.getD r false = true →
                      Memory.rangeAllowed mem₀.writable (baseAddr + X86.signExtend32 (rowOffs[r]!).toUInt32) 16 = true := by
                    intro r hr hwr
                    have h1 := (hval r hr).1.2
                    simp only [hwr, Bool.not_true, Bool.false_or] at h1
                    have hlt : r < sc.writeMask.size := by rw [hinvSc.wmSize]; exact hr
                    have hget : sc.writeMask.getD r ⟨false, false, false, false⟩ = sc.writeMask[r]! := by
                      simp [Array.getD, hlt]
                    rw [hget] at h1
                    simp only [Row4.allBool, Bool.and_eq_true] at h1
                    apply rangeAllowed_16_of_4x4
                    intro l; apply hinvSc.wmOk r hr l
                    rcases l with ⟨l, hl⟩
                    match l, hl with
                    | 0, _ => exact h1.1.1.1
                    | 1, _ => exact h1.1.1.2
                    | 2, _ => exact h1.1.2
                    | 3, _ => exact h1.2
                  obtain ⟨xmms', memVec, hexVec, hinvVc, hextScVc⟩ :=
                    symExecVec_sound hok (by rw [hbaseEq]; exact hba) vec hvInv0 hvc hreadP hwriteP
                  have hmemEq : memVec = mem' := by
                    apply mem_eq_of_rows (rowOffs := rowOffs) (baseAddr := baseAddr)
                    · rw [hinvVc.perms.1, hinvSc.perms.1]
                    · rw [hinvVc.perms.2, hinvSc.perms.2]
                    · intro p hp; rw [hinvVc.outside p hp, hinvSc.outside p hp]
                    · intro r hr l
                      have hmEq := (hval r hr).2
                      have hltSc : r < sc.mem.size := by rw [hinvSc.memSize]; exact hr
                      have hltVc : r < vc.mem.size := by rw [hinvVc.memSize]; exact hr
                      simp only [Array.getElem?_eq_getElem hltSc, Array.getElem?_eq_getElem hltVc] at hmEq
                      have hrowEq' : sc.mem[r] = vc.mem[r] := row4_beq_eq hmEq
                      have hrowEq : sc.mem[r]! = vc.mem[r]! := by
                        rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD,
                          arr_getD_eq_getElem _ _ _ hltSc, arr_getD_eq_getElem _ _ _ hltVc, hrowEq']
                      obtain ⟨hscLt, hscEv⟩ := hinvSc.rows r hr l
                      obtain ⟨_, hvcEv⟩ := hinvVc.rows r hr l
                      rw [hvcEv, ← hrowEq, eval_getD_extends hextScVc init hscLt, ← hscEv]
                  subst hmemEq
                  refine ⟨xmms', hexVec, hinvVc.xmmsSize, fun u hu => ?_⟩
                  rw [hinvSc.envDead u (fun hd => hu (hsub u hd))]; exact heq u hu
                · have hnm : ∀ v ∈ vec, (match v with | .vload128 _ _ | .vstore128 _ _ => true | _ => false) = false := by
                    intro v hv; cases hb : (match v with | .vload128 _ _ | .vstore128 _ _ => true | _ => false)
                    · rfl
                    · exact absurd ⟨v, hv, hb⟩ hhasMem
                  obtain ⟨xmms', hexVec, hsz', hvcMem⟩ :=
                    hrunNoMemVec vec _ vc xmms₀ hxmSz (by simp) (by simp) (by simp)
                      (fun x _ hx => by simp [symXmmGet, X86.xmmIndex_lt x] at hx) hvc hnm
                  have hmemEq : mem₀ = mem' := by
                    apply mem_eq_of_rows (rowOffs := rowOffs) (baseAddr := baseAddr)
                    · exact hinvSc.perms.1.symm
                    · exact hinvSc.perms.2.symm
                    · intro p hp; exact (hinvSc.outside p hp).symm
                    · intro r hr l
                      have hmEq := (hval r hr).2
                      have hltSc : r < sc.mem.size := by rw [hinvSc.memSize]; exact hr
                      have hltVc : r < vc.mem.size := by rw [hvcMem, hrowsSz0]; exact hr
                      simp only [Array.getElem?_eq_getElem hltSc, Array.getElem?_eq_getElem hltVc] at hmEq
                      have hrowEq' : sc.mem[r] = vc.mem[r] := row4_beq_eq hmEq
                      have hrowEq : sc.mem[r]! = (initRowsDag rowOffs.size).2[r]! := by
                        have h1 : sc.mem[r]! = vc.mem[r]! := by
                          rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD,
                            arr_getD_eq_getElem _ _ _ hltSc, arr_getD_eq_getElem _ _ _ hltVc, hrowEq']
                        rw [h1, hvcMem]
                      obtain ⟨_, hscEv⟩ := hinvSc.rows r hr l
                      obtain ⟨h0lt, h0ev⟩ := hrows0 r hr l
                      rw [hscEv, hrowEq, eval_getD_extends hext0Sc init h0lt, h0ev]
                  subst hmemEq
                  exact ⟨xmms', hexVec, hsz', fun u hu => by
                    rw [hinvSc.envDead u (fun hd => hu (hsub u hd))]; exact heq u hu⟩
            | none =>
                -- If `evalBase ρ₀ ctx base = none`, no instruction in `slice` can have read/written any row,
                -- so `readMask` and `writeMask` are all false, hence `vec` has no `vload128`/`vstore128`,
                -- hence `mem' = mem₀` and `vec` only executes pure XMM ops!
                have hnoMemSc : ∀ (is : List (Inst VReg)) (ρ1 ρ2 : Env) (m1 m2 : Memory) (st1 st2 : SymScalarState),
                    (∀ i ∈ is, ∀ br, base = some (.r br) → br ∉ i.defs) →
                    (∀ i ∈ is, ∀ d ∈ i.defs, d ∈ dead) →
                    evalBase ρ1 ctx base = none →
                    m1 = mem₀ →
                    st1.readMask = Array.replicate rowOffs.size ⟨false, false, false, false⟩ →
                    st1.writeMask = Array.replicate rowOffs.size ⟨false, false, false, false⟩ →
                    (∀ u, u ∉ dead → ρ1[u]? = ρ₀[u]?) →
                    is.foldlM (symStepScalar base rowOffs) st1 = some st2 →
                    execSeq ρ1 m1 ctx is = some (ρ2, m2) →
                    m2 = mem₀ ∧
                    st2.readMask = Array.replicate rowOffs.size ⟨false, false, false, false⟩ ∧
                    st2.writeMask = Array.replicate rowOffs.size ⟨false, false, false, false⟩ ∧
                    (∀ u, u ∉ dead → ρ2[u]? = ρ₀[u]?) := by
                  intro is
                  induction is with
                  | nil =>
                      intro ρ1 ρ2 m1 m2 st1 st2 _ _ _ hm1 hrm hwm hd hf hx
                      simp at hf hx; obtain ⟨rfl, rfl⟩ := hx; subst hf; exact ⟨hm1, hrm, hwm, hd⟩
                  | cons i rest ih =>
                      intro ρ1 ρ2 m1 m2 st1 st2 hbS hdI hbn hm1 hrm hwm hd hf hx
                      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
                      obtain ⟨stm, hm, hrest⟩ := hf
                      simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
                      obtain ⟨⟨ρm, mm⟩, hx1, hxrest⟩ := hx
                      have hstep : mm = mem₀ ∧ stm.readMask = st1.readMask ∧ stm.writeMask = st1.writeMask ∧
                          evalBase ρm ctx base = none ∧ (∀ u, u ∉ dead → ρm[u]? = ρ₀[u]?) := by
                        have hbaseAmNone : ∀ am r lane, lookupLane base rowOffs am = some (r, lane) →
                            evalAmode ρ1 ctx am = none := by
                          intro am r lane hlu
                          obtain ⟨hba', hidx', _, _⟩ := lookupLane_spec hlu
                          have : am = { base, index := none, disp := am.disp } := by
                            cases am; simp only at hba' hidx'; subst hba' hidx'; rfl
                          rw [this, evalAmode_of_base, hbn]; rfl
                        have hnonMem : ∀ dst w, dst ∈ i.defs → ρm = ρ1.insert dst w → mm = m1 →
                            stm.readMask = st1.readMask → stm.writeMask = st1.writeMask →
                            mm = mem₀ ∧ stm.readMask = st1.readMask ∧ stm.writeMask = st1.writeMask ∧
                            evalBase ρm ctx base = none ∧ (∀ u, u ∉ dead → ρm[u]? = ρ₀[u]?) := by
                          intro dst w hdst hρ hm' hr' hw'
                          subst hρ hm'
                          refine ⟨hm1, hr', hw', ?_, envDead_insert hd (hdI i (.head _) dst hdst)⟩
                          rw [evalBase_insert_ne (fun br hb he => hbS i (.head _) br hb (he ▸ hdst))]; exact hbn
                        cases i with
                        | zero dst =>
                            simp only [symStepScalar, Option.some.injEq] at hm; subst hm
                            rw [exec_zero] at hx1; cases hx1
                            exact hnonMem dst 0 (by simp [Inst.defs]) rfl rfl rfl rfl
                        | move dst src =>
                            simp only [symStepScalar, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                            obtain ⟨_, _, rfl⟩ := hm
                            simp only [Inst.exec, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx1
                            obtain ⟨w, _, rfl, rfl⟩ := hx1
                            exact hnonMem dst w (by simp [Inst.defs]) rfl rfl rfl rfl
                        | op o defs args =>
                            cases defs with
                            | nil =>
                                cases args with
                                | cons a1 rest1 =>
                                    cases rest1 with
                                    | cons a2 rest2 =>
                                        cases rest2 with
                                        | nil =>
                                            cases a1 with
                                            | m am =>
                                                cases a2 with
                                                | r src =>
                                                    simp only [symStepScalar] at hm; split at hm
                                                    · rename_i ho; have := beq_iff_eq.1 ho; subst this
                                                      simp only [bind, Option.bind_eq_some_iff] at hm
                                                      obtain ⟨⟨r, lane⟩, hlu, _⟩ := hm
                                                      obtain ⟨addr, _, haddr, _⟩ := exec_mov32MR_store_inv hx1
                                                      rw [hbaseAmNone am r lane hlu] at haddr; cases haddr
                                                    · cases hm
                                                | i c =>
                                                    simp only [symStepScalar] at hm; split at hm
                                                    · rename_i ho; have := beq_iff_eq.1 ho; subst this
                                                      simp only [bind, Option.bind_eq_some_iff] at hm
                                                      obtain ⟨⟨r, lane⟩, hlu, _⟩ := hm
                                                      obtain ⟨addr, haddr, _⟩ := exec_mov32MI_store_inv hx1
                                                      rw [hbaseAmNone am r lane hlu] at haddr; cases haddr
                                                    · cases hm
                                                | m _ => simp [symStepScalar] at hm
                                            | _ => simp [symStepScalar] at hm
                                        | cons _ _ => simp [symStepScalar] at hm
                                    | nil => simp [symStepScalar] at hm
                                | nil => simp [symStepScalar] at hm
                            | cons dst drest =>
                                cases drest with
                                | cons _ _ => simp [symStepScalar] at hm
                                | nil =>
                                    cases args with
                                    | nil => simp [symStepScalar] at hm
                                    | cons a1 rest1 =>
                                        cases rest1 with
                                        | nil =>
                                            cases a1 with
                                            | m am =>
                                                simp only [symStepScalar] at hm; split at hm
                                                · rename_i ho; have := beq_iff_eq.1 ho; subst this
                                                  simp only [bind, Option.bind_eq_some_iff] at hm
                                                  obtain ⟨⟨r, lane⟩, hlu, _⟩ := hm
                                                  obtain ⟨addr, _, haddr, _⟩ := exec_mov32RM_load_inv hx1
                                                  rw [hbaseAmNone am r lane hlu] at haddr; cases haddr
                                                · cases hm
                                            | r src =>
                                                simp only [symStepScalar] at hm; split at hm
                                                · rename_i ho
                                                  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                                                  obtain ⟨_, _, rfl⟩ := hm
                                                  simp only [Bool.or_eq_true, beq_iff_eq] at ho
                                                  have hdef : ∃ v, ρ1[src]? = some v := by
                                                    rcases ho with rfl | rfl
                                                    · simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx1
                                                      obtain ⟨_, hb', ⟨_, _, fl⟩, hex', _⟩ := hx1
                                                      have := execBound_uses_defined hex' src
                                                      have hbr : bindRow { mn := .mov, w := .w32, form := .RM, src := .w32 } [dst] [.r src] =
                                                          some [.output (X86.Table.regSlot .w32 .write) dst, .input (X86.Table.rmSlot .w32 .read) (.r src)] := rfl
                                                      rw [hbr] at hb'; cases hb'
                                                      exact this ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
                                                    · simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx1
                                                      obtain ⟨_, hb', ⟨_, _, fl⟩, hex', _⟩ := hx1
                                                      have := execBound_uses_defined hex' src
                                                      have hbr : bindRow { mn := .mov, w := .w32, form := .MR, src := .w32 } [dst] [.r src] =
                                                          some [.output (X86.Table.rmSlot .w32 .write) dst, .input (X86.Table.regSlot .w32 .read) (.r src)] := rfl
                                                      rw [hbr] at hb'; cases hb'
                                                      exact this ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
                                                  obtain ⟨v, hv⟩ := hdef
                                                  rcases ho with rfl | rfl
                                                  · have hrun := exec_mov32R (x := dst) (mem := m1) (ctx := ctx) hv
                                                    rw [hrun] at hx1; cases hx1
                                                    exact hnonMem dst _ (by simp [Inst.defs]) rfl rfl rfl rfl
                                                  · obtain ⟨rx, ry, core, hmem, hry, hr⟩ := out_in_reg (o := { mn := .mov, w := .w32, form := .MR, src := .w32 })
                                                      (ctx := ctx) (x := dst) (y := src) (s₁ := X86.Table.rmSlot .w32 .write)
                                                      (s₂ := X86.Table.regSlot .w32 .read) rfl hv
                                                    have hrun : Inst.exec ρ1 m1 ctx (.op { mn := .mov, w := .w32, form := .MR, src := .w32 } [dst] [.r src]) =
                                                        some (ρ1.insert dst (Width.w32.truncate v), m1) := by
                                                      rw [hr]; row_simp [hmem, hry]
                                                    rw [hrun] at hx1; cases hx1
                                                    exact hnonMem dst _ (by simp [Inst.defs]) rfl rfl rfl rfl
                                                · cases hm
                                            | i c =>
                                                simp only [symStepScalar] at hm; split at hm
                                                · rename_i ho; simp only [Option.some.injEq] at hm; subst hm
                                                  simp only [Bool.or_eq_true, beq_iff_eq] at ho
                                                  have hrun : Inst.exec ρ1 m1 ctx (.op o [dst] [.i c]) =
                                                      some (ρ1.insert dst (Width.w32.truncate c), m1) := by
                                                    rcases ho with rfl | rfl
                                                    · exact exec_movImm (w := .w32) (form := .OI) (.inl ⟨rfl, rfl⟩) dst c
                                                    · have hbMI : bindRow { mn := .mov, w := .w32, form := .MI, src := .w32 } [dst] [.i c] =
                                                          some [.output (X86.Table.rmSlot .w32 .write) dst,
                                                                .input (X86.Table.immSlot .imm32 .w32) (.i c)] := rfl
                                                      obtain ⟨bR, margs, core, hmap, hass, hsl, hmem, hctx, htk, htkm, huse, hout, hr⟩ :=
                                                        op_run (o := { mn := .mov, w := .w32, form := .MI, src := .w32 }) (defs := [dst]) (args := [.i c])
                                                          (ρ := ρ1) (mem := m1) (ctx := ctx) hbMI
                                                          (by simp [Bound.need, Bound.fixed?, scratch, XArg.regs])
                                                          (by simp [Bound.uses, XArg.regs]) List.nodup_nil (by simp [Bound.fixed?])
                                                      simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_output, Bound.map_fst_eq_input_i] at hmap
                                                      obtain ⟨_, _, rfl, ⟨rx, rfl⟩, _, _, rfl, rfl, rfl⟩ := hmap
                                                      simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at hsl
                                                      subst hsl
                                                      rw [hr]; row_simp [hmem, X86.Table.moveImm, X86.Table.fullImm, X86.Table.ImmKind.argKind]
                                                  rw [hrun] at hx1; cases hx1
                                                  exact hnonMem dst _ (by simp [Inst.defs]) rfl rfl rfl rfl
                                                · cases hm
                                        | cons a2 rest2 =>
                                            cases rest2 with
                                            | cons _ _ => simp [symStepScalar] at hm
                                            | nil =>
                                                cases a1 with
                                                | r ra =>
                                                    cases a2 with
                                                    | m am =>
                                                        simp only [symStepScalar] at hm; split at hm
                                                        · rename_i ho; simp only [Bool.and_eq_true, beq_iff_eq] at ho
                                                          obtain ⟨⟨hw, hsrc⟩, hform⟩ := ho
                                                          simp only [bind, Option.bind_eq_some_iff] at hm
                                                          obtain ⟨bop, hbop, _, _, ⟨r, lane⟩, hlu, _⟩ := hm
                                                          have hoEq : o = { mn := o.mn, w := .w32, form := .RM, src := .w32 } := by
                                                            cases o; simp only at hw hsrc hform; subst hw hsrc hform; rfl
                                                          rw [hoEq] at hx1
                                                          obtain ⟨addr, _, _, _, haddr, _⟩ := exec_alu32RM_inv hbop hx1
                                                          rw [hbaseAmNone am r lane hlu] at haddr; cases haddr
                                                        · cases hm
                                                    | r rb =>
                                                        simp only [symStepScalar] at hm; split at hm
                                                        · rename_i ho; simp only [Bool.and_eq_true, beq_iff_eq] at ho
                                                          obtain ⟨⟨hw, hsrc⟩, hform⟩ := ho
                                                          simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                                                          obtain ⟨bop, hbop, _, _, _, _, rfl⟩ := hm
                                                          have hoEq : o = { mn := (toAluOp bop).mnemonic, w := .w32, form := .MR, src := .w32 } := by
                                                            cases o with | mk mn w form src =>
                                                              simp only at hw hsrc hform hbop; subst hw hsrc hform
                                                              rw [ofMnemonic_eq hbop]
                                                          rw [hoEq] at hx1
                                                          have hbr : bindRow { mn := (toAluOp bop).mnemonic, w := .w32, form := .MR, src := .w32 } [dst] [.r ra, .r rb] =
                                                              some [.tied (X86.Table.rmSlot .w32 .readWrite) ra dst,
                                                                    .input (X86.Table.regSlot .w32 .read) (.r rb)] := by
                                                            cases bop <;> rfl
                                                          simp only [Inst.exec, hbr, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hx1
                                                          obtain ⟨⟨_, _, _⟩, hex', hret⟩ := hx1; cases hret
                                                          have hdef := execBound_uses_defined hex'
                                                          obtain ⟨va, hva⟩ := hdef ra ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simp [Bound.uses]⟩
                                                          obtain ⟨vb, hvb⟩ := hdef rb ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Bound.uses, XArg.regs]⟩
                                                          have hrun := exec_aluR (toAluOp bop) (w := .w32) (.inl rfl) (x := dst) (mem := m1) (ctx := ctx) hva hvb
                                                          simp only [Inst.exec, hbr, Option.bind_eq_bind, Option.bind_some, hex'] at hrun
                                                          cases hrun
                                                          exact hnonMem dst _ (by simp [Inst.defs]) rfl rfl rfl rfl
                                                        · cases hm
                                                    | i c =>
                                                        simp only [symStepScalar] at hm; split at hm
                                                        · rename_i hws; simp only [Bool.and_eq_true, beq_iff_eq] at hws
                                                          obtain ⟨hw, hsrc⟩ := hws
                                                          split at hm
                                                          · rename_i hfm; simp only [Bool.or_eq_true, beq_iff_eq] at hfm
                                                            cases hbop : U32BinOp.ofMnemonic? o.mn with
                                                            | some bop =>
                                                                simp only [hbop, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                                                                obtain ⟨_, _, rfl⟩ := hm
                                                                have hoEq : o = { mn := (toAluOp bop).mnemonic, w := .w32, form := o.form, src := .w32 } := by
                                                                  cases o with | mk mn w form src =>
                                                                    simp only at hw hsrc hbop; subst hw hsrc
                                                                    rw [ofMnemonic_eq hbop]
                                                                rw [hoEq] at hx1
                                                                have hbr : ∃ s1 s2, bindRow { mn := (toAluOp bop).mnemonic, w := .w32, form := o.form, src := .w32 } [dst] [.r ra, .i c] =
                                                                    some [.tied s1 ra dst, .input s2 (.i c)] := by
                                                                  rcases hfm with h1 | h1 <;> rw [h1] <;> cases bop <;> exact ⟨_, _, rfl⟩
                                                                obtain ⟨s1, s2, hbr⟩ := hbr
                                                                simp only [Inst.exec, hbr, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hx1
                                                                obtain ⟨⟨_, _, _⟩, hex', hret⟩ := hx1; cases hret
                                                                obtain ⟨va, hva⟩ := execBound_uses_defined hex' ra ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simp [Bound.uses]⟩
                                                                have hrun := exec_aluI (toAluOp bop) (w := .w32) (.inl rfl) (form := o.form) hfm (x := dst) c (mem := m1) (ctx := ctx) hva
                                                                simp only [Inst.exec, hbr, Option.bind_eq_bind, Option.bind_some, hex'] at hrun
                                                                cases hrun
                                                                exact hnonMem dst _ (by simp [Inst.defs]) rfl rfl rfl rfl
                                                            | none =>
                                                                simp only [hbop] at hm; split at hm
                                                                · rename_i hfmi; have hfmi' := beq_iff_eq.1 hfmi
                                                                  cases hmn : o.mn with
                                                                  | shl =>
                                                                      simp only [hmn, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                                                                      obtain ⟨_, _, rfl⟩ := hm
                                                                      have hoEq : o = { mn := X86.ShiftOp.shl.mnemonic, w := .w32, form := .MI, src := .w32 } := by
                                                                        cases o; simp only at hw hsrc hfmi' hmn; subst hw hsrc hfmi' hmn; rfl
                                                                      rw [hoEq] at hx1
                                                                      have hbr : bindRow { mn := X86.ShiftOp.shl.mnemonic, w := .w32, form := .MI, src := .w32 } [dst] [.r ra, .i c] =
                                                                          some [.tied (X86.Table.rmSlot .w32 .readWrite) ra dst, .input (X86.Table.immSlot .imm8 .w32) (.i c)] := rfl
                                                                      simp only [Inst.exec, hbr, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hx1
                                                                      obtain ⟨⟨_, _, _⟩, hex', hret⟩ := hx1; cases hret
                                                                      obtain ⟨va, hva⟩ := execBound_uses_defined hex' ra ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simp [Bound.uses]⟩
                                                                      have hrun := exec_shiftI .shl .w32 (x := dst) c (mem := m1) (ctx := ctx) hva
                                                                      simp only [Inst.exec, hbr, Option.bind_eq_bind, Option.bind_some, hex'] at hrun; cases hrun
                                                                      exact hnonMem dst _ (by simp [Inst.defs]) rfl rfl rfl rfl
                                                                  | shr =>
                                                                      simp only [hmn, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                                                                      obtain ⟨_, _, rfl⟩ := hm
                                                                      have hoEq : o = { mn := X86.ShiftOp.shr.mnemonic, w := .w32, form := .MI, src := .w32 } := by
                                                                        cases o; simp only at hw hsrc hfmi' hmn; subst hw hsrc hfmi' hmn; rfl
                                                                      rw [hoEq] at hx1
                                                                      have hbr : bindRow { mn := X86.ShiftOp.shr.mnemonic, w := .w32, form := .MI, src := .w32 } [dst] [.r ra, .i c] =
                                                                          some [.tied (X86.Table.rmSlot .w32 .readWrite) ra dst, .input (X86.Table.immSlot .imm8 .w32) (.i c)] := rfl
                                                                      simp only [Inst.exec, hbr, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hx1
                                                                      obtain ⟨⟨_, _, _⟩, hex', hret⟩ := hx1; cases hret
                                                                      obtain ⟨va, hva⟩ := execBound_uses_defined hex' ra ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simp [Bound.uses]⟩
                                                                      have hrun := exec_shiftI .shr .w32 (x := dst) c (mem := m1) (ctx := ctx) hva
                                                                      simp only [Inst.exec, hbr, Option.bind_eq_bind, Option.bind_some, hex'] at hrun; cases hrun
                                                                      exact hnonMem dst _ (by simp [Inst.defs]) rfl rfl rfl rfl
                                                                  | rol =>
                                                                      simp only [hmn, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                                                                      obtain ⟨_, _, rfl⟩ := hm
                                                                      have hoEq : o = { mn := X86.RotateOp.rol.mnemonic, w := .w32, form := .MI, src := .w32 } := by
                                                                        cases o; simp only at hw hsrc hfmi' hmn; subst hw hsrc hfmi' hmn; rfl
                                                                      rw [hoEq] at hx1
                                                                      have hbr : bindRow { mn := X86.RotateOp.rol.mnemonic, w := .w32, form := .MI, src := .w32 } [dst] [.r ra, .i c] =
                                                                          some [.tied (X86.Table.rmSlot .w32 .readWrite) ra dst, .input (X86.Table.immSlot .imm8 .w32) (.i c)] := rfl
                                                                      simp only [Inst.exec, hbr, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hx1
                                                                      obtain ⟨⟨_, _, _⟩, hex', hret⟩ := hx1; cases hret
                                                                      obtain ⟨va, hva⟩ := execBound_uses_defined hex' ra ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simp [Bound.uses]⟩
                                                                      have hrun := exec_rotateI .rol .w32 (x := dst) c (mem := m1) (ctx := ctx) hva
                                                                      simp only [Inst.exec, hbr, Option.bind_eq_bind, Option.bind_some, hex'] at hrun; cases hrun
                                                                      exact hnonMem dst _ (by simp [Inst.defs]) rfl rfl rfl rfl
                                                                  | ror =>
                                                                      simp only [hmn, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                                                                      obtain ⟨_, _, rfl⟩ := hm
                                                                      have hoEq : o = { mn := X86.RotateOp.ror.mnemonic, w := .w32, form := .MI, src := .w32 } := by
                                                                        cases o; simp only at hw hsrc hfmi' hmn; subst hw hsrc hfmi' hmn; rfl
                                                                      rw [hoEq] at hx1
                                                                      have hbr : bindRow { mn := X86.RotateOp.ror.mnemonic, w := .w32, form := .MI, src := .w32 } [dst] [.r ra, .i c] =
                                                                          some [.tied (X86.Table.rmSlot .w32 .readWrite) ra dst, .input (X86.Table.immSlot .imm8 .w32) (.i c)] := rfl
                                                                      simp only [Inst.exec, hbr, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hx1
                                                                      obtain ⟨⟨_, _, _⟩, hex', hret⟩ := hx1; cases hret
                                                                      obtain ⟨va, hva⟩ := execBound_uses_defined hex' ra ⟨_, List.mem_cons_self, _, List.mem_cons_self, by simp [Bound.uses]⟩
                                                                      have hrun := exec_rotateI .ror .w32 (x := dst) c (mem := m1) (ctx := ctx) hva
                                                                      simp only [Inst.exec, hbr, Option.bind_eq_bind, Option.bind_some, hex'] at hrun; cases hrun
                                                                      exact hnonMem dst _ (by simp [Inst.defs]) rfl rfl rfl rfl
                                                                  | _ => simp [hmn] at hm
                                                                · cases hm
                                                          · cases hm
                                                        · cases hm
                                                | _ => simp [symStepScalar] at hm
                        | _ => simp [symStepScalar] at hm
                      exact ih ρm ρ2 mm m2 stm st2
                        (fun x hx => hbS x (.tail _ hx)) (fun x hx => hdI x (.tail _ hx))
                        hstep.2.2.2.1 hstep.1 (hstep.2.1.trans hrm) (hstep.2.2.1.trans hwm)
                        hstep.2.2.2.2 hrest hxrest
                obtain ⟨hmemEq, hrmFalse, hwmFalse, hEnvDead⟩ :=
                  hnoMemSc slice ρ₀ ρ' mem₀ mem' _ sc hbSafe' hdIn' hba rfl rfl rfl (fun _ _ => rfl) hsc hex
                -- Every `vc.readRows[r]` and `vc.writeRows[r]` must be `false`, so `vec` contains no memory ops!
                have hnoMemVc : ∀ (vs : List (VecInst VReg)) (st1 st2 : SymVecState) (xs : X86.Xmms),
                    xs.size = 16 → st1.xmms.size = 16 →
                    st1.readRows.size = rowOffs.size → st1.writeRows.size = rowOffs.size →
                    (∀ x row, symXmmGet st1.xmms x = some row → ∃ v, xs.get x = some v) →
                    vs.foldlM (symStepVec base rowOffs) st1 = some st2 →
                    (∀ r < rowOffs.size, st2.readRows.getD r false = false) →
                    (∀ r < rowOffs.size, st2.writeRows.getD r false = false) →
                    ∃ xs', execVecSeq σ₀ xs mem₀ ctx vs = some (σ₀, xs', mem₀) ∧ xs'.size = 16 := by
                  have hmono : ∀ (vs : List (VecInst VReg)) (s1 s2 : SymVecState),
                      s1.readRows.size = rowOffs.size → s1.writeRows.size = rowOffs.size →
                      vs.foldlM (symStepVec base rowOffs) s1 = some s2 →
                      (∀ r < rowOffs.size, s1.readRows.getD r false = true → s2.readRows.getD r false = true) ∧
                      (∀ r < rowOffs.size, s1.writeRows.getD r false = true → s2.writeRows.getD r false = true) := by
                    intro vs; induction vs with
                    | nil => intro s1 s2 _ _ hf; simp at hf; subst hf; exact ⟨fun _ _ h => h, fun _ _ h => h⟩
                    | cons v vs ih =>
                        intro s1 s2 hr hw hf
                        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
                        obtain ⟨sm, hm, hrest⟩ := hf
                        have hst : sm.readRows.size = rowOffs.size ∧ sm.writeRows.size = rowOffs.size ∧
                            (∀ r < rowOffs.size, s1.readRows.getD r false = true → sm.readRows.getD r false = true) ∧
                            (∀ r < rowOffs.size, s1.writeRows.getD r false = true → sm.writeRows.getD r false = true) := by
                          cases v with
                          | vload128 _ _ =>
                              simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                              obtain ⟨r, _, _, _, rfl⟩ := hm
                              refine ⟨by simp [hr], hw, fun r' hr' h' => ?_, fun _ _ h => h⟩
                              have hlt : r' < s1.readRows.size := by omega
                              by_cases hrr : r' = r
                              · subst hrr; simp [Array.getD, Array.set!_eq_setIfInBounds, hlt]
                              · rw [arr_getD_set_ne _ _ _ _ _ hlt hrr]; exact h'
                          | vstore128 _ _ =>
                              simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq, guard, pure] at hm
                              obtain ⟨_, _, r, _, _, _, rfl⟩ := hm
                              refine ⟨hr, by simp [hw], fun _ _ h => h, fun r' hr' h' => ?_⟩
                              have hlt : r' < s1.writeRows.size := by omega
                              by_cases hrr : r' = r
                              · subst hrr; simp [Array.getD, Array.set!_eq_setIfInBounds, hlt]
                              · rw [arr_getD_set_ne _ _ _ _ _ hlt hrr]; exact h'
                          | vmov _ _ =>
                              simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                              obtain ⟨_, _, rfl⟩ := hm; exact ⟨hr, hw, fun _ _ h => h, fun _ _ h => h⟩
                          | vzero _ =>
                              simp only [symStepVec, Option.some.injEq] at hm; subst hm; exact ⟨hr, hw, fun _ _ h => h, fun _ _ h => h⟩
                          | vbin _ _ _ =>
                              obtain ⟨hrr, hww, _, _⟩ := symStepVec_vbin_inv hm
                              exact ⟨hrr ▸ hr, hww ▸ hw, fun _ _ h => hrr ▸ h, fun _ _ h => hww ▸ h⟩
                          | vshift _ _ _ =>
                              simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq, guard, pure] at hm
                              obtain ⟨_, _, _, _, rfl⟩ := hm; exact ⟨hr, hw, fun _ _ h => h, fun _ _ h => h⟩
                          | vpshufd _ _ _ =>
                              simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                              obtain ⟨_, _, rfl⟩ := hm; exact ⟨hr, hw, fun _ _ h => h, fun _ _ h => h⟩
                          | _ => simp [symStepVec] at hm
                        obtain ⟨hrm2, hwm2⟩ := ih sm s2 hst.1 hst.2.1 hrest
                        exact ⟨fun r hr' h => hrm2 r hr' (hst.2.2.1 r hr' h),
                               fun r hr' h => hwm2 r hr' (hst.2.2.2 r hr' h)⟩
                  intro vs; induction vs with
                  | nil => intro st1 st2 xs hxs _ _ _ _ _ _ _; exact ⟨xs, rfl, hxs⟩
                  | cons vi vis ih =>
                      intro st1 st2 xs hxs hsymSz hrSz hwSz hxm hf hrf hwf
                      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
                      obtain ⟨stm, hm, hrest⟩ := hf
                      cases vi with
                      | vload128 dst src =>
                          simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                          obtain ⟨r, hlu, row, _, rfl⟩ := hm
                          obtain ⟨_, _, hr', _⟩ := lookupRow_spec hlu
                          have hlt : r < st1.readRows.size := by omega
                          have h1 : (st1.readRows.set! r true).getD r false = true := by
                            simp [Array.getD, Array.set!_eq_setIfInBounds, hlt]
                          have h2 := (hmono vis { st1 with xmms := symXmmSet st1.xmms dst row, readRows := st1.readRows.set! r true }
                            st2 (by simp [hrSz]) hwSz hrest).1 r hr' h1
                          rw [hrf r hr'] at h2; cases h2
                      | vstore128 dst src =>
                          simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq, guard, pure] at hm
                          obtain ⟨_, _, r, hlu, row, _, rfl⟩ := hm
                          obtain ⟨_, _, hr', _⟩ := lookupRow_spec hlu
                          have hlt : r < st1.writeRows.size := by omega
                          have h1 : (st1.writeRows.set! r true).getD r false = true := by
                            simp [Array.getD, Array.set!_eq_setIfInBounds, hlt]
                          have h2 := (hmono vis { st1 with mem := st1.mem.set! r row, writeRows := st1.writeRows.set! r true }
                            st2 hrSz (by simp [hwSz]) hrest).2 r hr' h1
                          rw [hwf r hr'] at h2; cases h2
                      | vmov dst src =>
                          simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                          obtain ⟨row, hget, rfl⟩ := hm
                          obtain ⟨v, hv⟩ := hxm src row hget
                          obtain ⟨xs', hex', hsz'⟩ := ih { st1 with xmms := symXmmSet st1.xmms dst row } st2
                            (xs.set dst (some v)) (by rw [X86.Xmms.size_set]; exact hxs)
                            (by simp [symXmmSet, hsymSz]) hrSz hwSz (symXmm_defined_set hsymSz hxs hxm) hrest hrf hwf
                          exact ⟨xs', by simp [execVecSeq, VecInst.exec, hv, hex'], hsz'⟩
                      | vzero dst =>
                          simp only [symStepVec, Option.some.injEq] at hm; subst hm
                          obtain ⟨xs', hex', hsz'⟩ := ih
                            { st1 with dag := (st1.dag.mkConst 0).2, xmms := symXmmSet st1.xmms dst ⟨(st1.dag.mkConst 0).1, (st1.dag.mkConst 0).1, (st1.dag.mkConst 0).1, (st1.dag.mkConst 0).1⟩ }
                            st2 (xs.set dst (some 0)) (by rw [X86.Xmms.size_set]; exact hxs)
                            (by simp [symXmmSet, hsymSz]) hrSz hwSz (symXmm_defined_set hsymSz hxs hxm) hrest hrf hwf
                          exact ⟨xs', by simp only [execVecSeq, VecInst.exec, bind, Option.bind_some, pure, hex'], hsz'⟩
                      | vbin op dst src =>
                          obtain ⟨_, _, ⟨ra, rb, hra, hrb⟩, dag', row', rfl⟩ := symStepVec_vbin_inv hm
                          obtain ⟨va, hva⟩ := hxm dst ra hra
                          obtain ⟨vb, hvb⟩ := hxm src rb hrb
                          obtain ⟨xs', hex', hsz'⟩ := ih
                            { st1 with dag := dag', xmms := symXmmSet st1.xmms dst row' }
                            st2 (xs.set dst (some (op.apply va vb))) (by rw [X86.Xmms.size_set]; exact hxs)
                            (by simp [symXmmSet, hsymSz]) hrSz hwSz (symXmm_defined_set hsymSz hxs hxm) hrest hrf hwf
                          exact ⟨xs', by simp [execVecSeq, VecInst.exec, hva, hvb, hex'], hsz'⟩
                      | vshift op dst imm =>
                          simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq, guard, pure] at hm
                          obtain ⟨_, _, ra, hra, rfl⟩ := hm
                          obtain ⟨va, hva⟩ := hxm dst ra hra
                          cases op with
                          | pslld =>
                              let p0 := st1.dag.mkShl ra.l0 imm.toNat
                              let p1 := p0.2.mkShl ra.l1 imm.toNat
                              let p2 := p1.2.mkShl ra.l2 imm.toNat
                              let p3 := p2.2.mkShl ra.l3 imm.toNat
                              obtain ⟨xs', hex', hsz'⟩ := ih
                                { st1 with dag := p3.2, xmms := symXmmSet st1.xmms dst ⟨p0.1, p1.1, p2.1, p3.1⟩ }
                                st2 (xs.set dst (some (X86.VecShiftOp.pslld.apply va imm))) (by rw [X86.Xmms.size_set]; exact hxs)
                                (by simp [symXmmSet, hsymSz]) hrSz hwSz (symXmm_defined_set hsymSz hxs hxm) hrest hrf hwf
                              exact ⟨xs', by simp [execVecSeq, VecInst.exec, hva, hex'], hsz'⟩
                          | psrld =>
                              let p0 := st1.dag.mkShr ra.l0 imm.toNat
                              let p1 := p0.2.mkShr ra.l1 imm.toNat
                              let p2 := p1.2.mkShr ra.l2 imm.toNat
                              let p3 := p2.2.mkShr ra.l3 imm.toNat
                              obtain ⟨xs', hex', hsz'⟩ := ih
                                { st1 with dag := p3.2, xmms := symXmmSet st1.xmms dst ⟨p0.1, p1.1, p2.1, p3.1⟩ }
                                st2 (xs.set dst (some (X86.VecShiftOp.psrld.apply va imm))) (by rw [X86.Xmms.size_set]; exact hxs)
                                (by simp [symXmmSet, hsymSz]) hrSz hwSz (symXmm_defined_set hsymSz hxs hxm) hrest hrf hwf
                              exact ⟨xs', by simp [execVecSeq, VecInst.exec, hva, hex'], hsz'⟩
                      | vpshufd dst src imm =>
                          simp only [symStepVec, bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
                          obtain ⟨ra, hra, rfl⟩ := hm
                          obtain ⟨va, hva⟩ := hxm src ra hra
                          let i0 : Fin 4 := ⟨imm.toNat % 4, Nat.mod_lt _ (by decide)⟩
                          let i1 : Fin 4 := ⟨(imm.toNat / 4) % 4, Nat.mod_lt _ (by decide)⟩
                          let i2 : Fin 4 := ⟨(imm.toNat / 16) % 4, Nat.mod_lt _ (by decide)⟩
                          let i3 : Fin 4 := ⟨(imm.toNat / 64) % 4, Nat.mod_lt _ (by decide)⟩
                          obtain ⟨xs', hex', hsz'⟩ := ih
                            { st1 with xmms := symXmmSet st1.xmms dst ⟨ra.get i0, ra.get i1, ra.get i2, ra.get i3⟩ }
                            st2 (xs.set dst (some (vecShuf32 va (X86.signExtend8 imm)))) (by rw [X86.Xmms.size_set]; exact hxs)
                            (by simp [symXmmSet, hsymSz]) hrSz hwSz (symXmm_defined_set hsymSz hxs hxm) hrest hrf hwf
                          exact ⟨xs', by simp [execVecSeq, VecInst.exec, hva, hex'], hsz'⟩
                      | _ => simp [symStepVec] at hm
                have hrf : ∀ r < rowOffs.size, vc.readRows.getD r false = false := by
                  intro r hr
                  have h1 := (hval r hr).1.1
                  rw [hrmFalse] at h1
                  have hget : (Array.replicate rowOffs.size (Row4.mk false false false false)).getD r ⟨false, false, false, false⟩ =
                      ⟨false, false, false, false⟩ := by simp [Array.getD, hr]
                  rw [hget] at h1
                  simp [Row4.allBool] at h1
                  rw [arr_getD_eq_getElem?_getD]; exact h1
                have hwf : ∀ r < rowOffs.size, vc.writeRows.getD r false = false := by
                  intro r hr
                  have h1 := (hval r hr).1.2
                  rw [hwmFalse] at h1
                  have hget : (Array.replicate rowOffs.size (Row4.mk false false false false)).getD r ⟨false, false, false, false⟩ =
                      ⟨false, false, false, false⟩ := by simp [Array.getD, hr]
                  rw [hget] at h1
                  simp [Row4.allBool] at h1
                  rw [arr_getD_eq_getElem?_getD]; exact h1
                obtain ⟨xmms', hexVec, hsz'⟩ :=
                  hnoMemVc vec _ vc xmms₀ hxmSz (by simp) (by simp) (by simp)
                    (fun x _ hx => by simp [symXmmGet, X86.xmmIndex_lt x] at hx) hvc hrf hwf
                subst hmemEq
                exact ⟨xmms', hexVec, hsz', fun u hu => by rw [hEnvDead u (fun hd => hu (hsub u hd))]; exact heq u hu⟩


end IxCC.Xv.Select.Proof.RegSimd
