import IxCC.Lir.Opt.Sym
import IxCC.Lir.Proof.Eval
import IxCC.X86.MemWord

/-!
# Arithmetic, normalization, magic-multiplier, and interval soundness

Formal soundness proofs for `IxCC.Lir.Opt.DivMagic` and the pure expression /
interval layer of `IxCC.Lir.Opt.Sym`.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (VReg Width Ext Base Addr Arg Cond BinOp Ovf LimbOp Rhs Word Env
  sext sarWord rolWord rorWord shiftMask dispWord loadWord)

/-! ## Condition laws -/

theorem condNegate_holds (c : Cond) (w : Width) (a b : Word) :
    (condNegate c).holds w a b = !(c.holds w a b) := by
  cases c with
  | eq => simp [condNegate, Cond.holds, bne]
  | ne => simp [condNegate, Cond.holds, bne]
  | ult =>
      simp only [condNegate, Cond.holds, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
      by_cases h : (w.truncate a).toNat < (w.truncate b).toNat <;> simp [h] <;> omega
  | ule =>
      simp only [condNegate, Cond.holds, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
      by_cases h : (w.truncate a).toNat ≤ (w.truncate b).toNat <;> simp [h] <;> omega
  | ugt =>
      simp only [condNegate, Cond.holds, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
      by_cases h : (w.truncate b).toNat < (w.truncate a).toNat <;> simp [h] <;> omega
  | uge =>
      simp only [condNegate, Cond.holds, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
      by_cases h : (w.truncate b).toNat ≤ (w.truncate a).toNat <;> simp [h] <;> omega
  | slt =>
      simp only [condNegate, Cond.holds]
      by_cases h : w.signedValue a < w.signedValue b <;> simp [h] <;> omega
  | sle =>
      simp only [condNegate, Cond.holds]
      by_cases h : w.signedValue a ≤ w.signedValue b <;> simp [h] <;> omega
  | sgt =>
      simp only [condNegate, Cond.holds]
      by_cases h : w.signedValue b < w.signedValue a <;> simp [h] <;> omega
  | sge =>
      simp only [condNegate, Cond.holds]
      by_cases h : w.signedValue b ≤ w.signedValue a <;> simp [h] <;> omega
  | tz => simp [condNegate, Cond.holds, bne]
  | tnz => simp [condNegate, Cond.holds, bne]

theorem condSwap_holds (c : Cond) (w : Width) (a b : Word) :
    (condSwap c).holds w b a = c.holds w a b := by
  cases c with
  | eq =>
      simp only [condSwap, Cond.holds]
      by_cases h : w.truncate a = w.truncate b
      · simp [h]
      · have h' : w.truncate b ≠ w.truncate a := fun e => h e.symm
        simp [beq_false_of_ne h, beq_false_of_ne h']
  | ne =>
      simp only [condSwap, Cond.holds, bne]
      by_cases h : w.truncate a = w.truncate b
      · simp [h]
      · have h' : w.truncate b ≠ w.truncate a := fun e => h e.symm
        simp [beq_false_of_ne h, beq_false_of_ne h']
  | tz => simp [condSwap, Cond.holds, UInt64.and_comm]
  | tnz => simp [condSwap, Cond.holds, UInt64.and_comm, bne]
  | ult | ule | ugt | uge | slt | sle | sgt | sge => rfl

theorem condReflVal_sound {c : Cond} {r : Bool} (h : condReflVal c = some r) (w : Width) (a : Word) :
    c.holds w a a = r := by
  cases c <;> simp [condReflVal] at h <;> subst h <;> simp [Cond.holds]

theorem binOpIsComm_eval {o : BinOp} (h : binOpIsComm o = true) (w : Width) (a b : Word) :
    o.eval w b a = o.eval w a b := by
  cases o <;> simp [binOpIsComm] at h <;>
    simp [BinOp.eval, UInt64.add_comm, UInt64.mul_comm, UInt64.and_comm, UInt64.or_comm, UInt64.xor_comm]

theorem binOpIsTotal_eval {o : BinOp} (h : binOpIsTotal o = true) (w : Width) (a b : Word) :
    ∃ v, o.eval w a b = some v := by
  cases o <;> simp [binOpIsTotal] at h <;> exact ⟨_, rfl⟩

/-! ## Word and truncation helper lemmas -/

private theorem masked_lt (w : Width) (s : Word) : (s &&& shiftMask w).toNat < 64 := by
  have h : (s &&& shiftMask w).toNat ≤ (shiftMask w).toNat := by
    rw [UInt64.toNat_and]; exact Nat.and_le_right
  cases w <;> simp [shiftMask] at h ⊢ <;> omega

theorem shiftMask_pow2_lt {w : Width} {k : Nat} (hk : k < w.bits) :
    (UInt64.ofNat k &&& shiftMask w).toNat = k := by
  rw [UInt64.toNat_and, UInt64.toNat_ofNat']
  cases w with
  | w8 =>
      simp only [X86.Width.bits] at hk
      have h1 : k % UInt64.size = k := Nat.mod_eq_of_lt (by simp [UInt64.size]; omega)
      rw [h1]
      change k &&& 31 = k
      rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
  | w16 =>
      simp only [X86.Width.bits] at hk
      have h1 : k % UInt64.size = k := Nat.mod_eq_of_lt (by simp [UInt64.size]; omega)
      rw [h1]
      change k &&& 31 = k
      rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
  | w32 =>
      simp only [X86.Width.bits] at hk
      have h1 : k % UInt64.size = k := Nat.mod_eq_of_lt (by simp [UInt64.size]; omega)
      rw [h1]
      change k &&& 31 = k
      rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
  | w64 =>
      simp only [X86.Width.bits] at hk
      have h1 : k % UInt64.size = k := Nat.mod_eq_of_lt (by simp [UInt64.size]; omega)
      rw [h1]
      change k &&& 63 = k
      rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)

theorem shiftMask_idem (w : Width) (k : Word) :
    (k &&& shiftMask w) &&& shiftMask w = k &&& shiftMask w := by
  rw [UInt64.and_assoc, UInt64.and_self]

theorem toNat_shr_word {a c : Word} (hc : c.toNat < 64) :
    (a >>> c).toNat = a.toNat / 2 ^ c.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hc, Nat.shiftRight_eq_div_pow]

theorem toNat_shl_word {a c : Word} (hc : c.toNat < 64) :
    (a <<< c).toNat = (a.toNat * 2 ^ c.toNat) % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hc, Nat.shiftLeft_eq]

theorem width_bits_le_64 (w : Width) : w.bits ≤ 64 := X86.Encode.width_bound w

theorem pow2_dvd_64 (w : Width) : 2 ^ w.bits ∣ 2 ^ 64 :=
  Nat.pow_dvd_pow 2 (width_bits_le_64 w)

theorem mod_pow2_mod_64 (w : Width) (n : Nat) : (n % 2 ^ 64) % 2 ^ w.bits = n % 2 ^ w.bits :=
  Nat.mod_mod_of_dvd n (pow2_dvd_64 w)

/-! ## Rotate identities -/

theorem rolWord_zero_val (w : Width) (c : Word) : rolWord w 0 c = 0 := by
  unfold rolWord
  dsimp only
  rw [X86.MemWord.truncate_zero]
  split
  · rfl
  · simp [UInt64.zero_shiftLeft, UInt64.zero_shiftRight, X86.MemWord.truncate_zero]

theorem rorWord_zero_val (w : Width) (c : Word) : rorWord w 0 c = 0 := by
  unfold rorWord
  dsimp only
  rw [X86.MemWord.truncate_zero]
  split
  · rfl
  · simp [UInt64.zero_shiftLeft, UInt64.zero_shiftRight, X86.MemWord.truncate_zero]

theorem rolWord_zero_count (w : Width) (a : Word) : rolWord w a 0 = w.truncate a := by
  simp [rolWord]

theorem rorWord_zero_count (w : Width) (a : Word) : rorWord w a 0 = w.truncate a := by
  simp [rorWord]

theorem rorWord_of_shr_shl (w : Width) (a : Word) {r1 r2 : Nat}
    (h1pos : 0 < r1) (h1lt : r1 < w.bits) (hsum : r1 + r2 = w.bits) :
    w.truncate (w.truncate (w.truncate a >>> UInt64.ofNat r1) ||| w.truncate (a <<< UInt64.ofNat r2)) =
      rorWord w a (UInt64.ofNat r1 &&& shiftMask w) := by
  have hw := width_bits_le_64 w
  have hsh := shiftMask_pow2_lt h1lt
  have hmod : (UInt64.ofNat r1 &&& shiftMask w).toNat % w.bits = r1 := by
    rw [hsh, Nat.mod_eq_of_lt h1lt]
  have hne : (r1 == 0) = false := beq_false_of_ne (by omega)
  have hr2 : w.bits - r1 = r2 := by omega
  have hr1m : r1 % 64 = r1 := Nat.mod_eq_of_lt (by omega)
  have hr2m : r2 % 64 = r2 := Nat.mod_eq_of_lt (by omega)
  unfold rorWord
  simp only [hmod, hne, Bool.false_eq_true, ↓reduceIte, hr2]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [X86.Encode.truncate_bits, BitVec.getLsbD_setWidth, UInt64.toBitVec_or,
    BitVec.getLsbD_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases hlt : i < w.bits
  · have hlt2 : i - r2 < w.bits := by omega
    have hlt2' : i - r2 < 64 := by omega
    by_cases hge : i < r2
    · have h3 : r1 + i < w.bits := by omega
      have h4 : r1 + i < 64 := by omega
      simp [hlt, hi, hge, h3, h4, hr1m, hr2m]
    · have h3 : ¬ (r1 + i < w.bits) := by omega
      simp [hlt, hi, hge, h3, hlt2, hlt2', hr1m, hr2m]
  · simp [hlt]

private theorem word_toNat_mask_eq_ofNat (w : Width) (c : Word) :
    UInt64.ofNat (c &&& shiftMask w).toNat = c &&& shiftMask w := by
  exact UInt64.ofNat_toNat

theorem matchRotateShrShl_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {w rw : Width} {s1 s2 x : SymExpr} {r v1 v2 : Word}
    (hm : matchRotateShrShl w s1 s2 = some (rw, x, r))
    (h1 : s1.eval ρ ctx snaps = some v1) (h2 : s2.eval ρ ctx snaps = some v2) :
    (SymExpr.bin .ror rw x (.imm r)).eval ρ ctx snaps = some (w.truncate (v1 ||| v2)) := by
  unfold matchRotateShrShl at hm
  split at hm
  · rename_i w1 x1 c1 w2 x2 c2
    split at hm
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcond
      dsimp only at hm
      split at hm
      · rename_i hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
        obtain ⟨⟨hpos, hlt⟩, hsum⟩ := hr
        cases hm
        simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq, BinOp.eval] at h1 h2
        obtain ⟨vx1, hx1, _, rfl, rfl⟩ := h1
        obtain ⟨vx2, hx2, _, rfl, rfl⟩ := h2
        rw [hx1] at hx2; cases hx2
        simp only [SymExpr.eval, Option.bind_eq_bind, hx1, Option.bind_some, BinOp.eval,
          Option.some.injEq]
        rw [← rorWord_of_shr_shl rw vx1 hpos hlt hsum, word_toNat_mask_eq_ofNat, word_toNat_mask_eq_ofNat]
      · cases hm
    · split at hm
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hcond
        dsimp only at hm
        split at hm
        · rename_i hr
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
          obtain ⟨⟨hpos, hlt⟩, hsum⟩ := hr
          cases hm
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, BinOp.eval] at h1 h2
          obtain ⟨vx1, hx1, _, rfl, rfl⟩ := h1
          obtain ⟨vx2, hx2, _, rfl, rfl⟩ := h2
          rw [hx1] at hx2; cases hx2
          simp only [SymExpr.eval, Option.bind_eq_bind, hx1, Option.bind_some, BinOp.eval,
            Option.some.injEq]
          rw [← rorWord_of_shr_shl .w32 vx1 hpos hlt hsum,
            word_toNat_mask_eq_ofNat, word_toNat_mask_eq_ofNat, X86.Encode.truncate64]
          apply UInt64.toBitVec_inj.mp
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [X86.Encode.truncate_bits, UInt64.toBitVec_or, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_or, X86.Width.bits]
          by_cases hlt32 : i < 32 <;> simp [hlt32, hi]
        · cases hm
      · cases hm
  · rename_i x1 m1 c1 x2 c2 m2
    split at hm
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hx2eq⟩ := hcond
      dsimp only at hm
      split at hm
      · rename_i hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
        obtain ⟨⟨hpos, hlt⟩, hsum⟩ := hr
        cases hm
        simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq, BinOp.eval, X86.Encode.truncate64] at h1 h2
        obtain ⟨va1, ⟨vx1, hx1, _, rfl, rfl⟩, _, rfl, rfl⟩ := h1
        obtain ⟨vs2, ⟨vx2, hx2, _, rfl, rfl⟩, _, rfl, rfl⟩ := h2
        have hvx : vx2 &&& (0xffffffff : Word) = vx1 &&& (0xffffffff : Word) ∧
            (vx2 = vx1 ∨ vx2 = vx1 &&& (0xffffffff : Word)) := by
          rcases hx2eq with rfl | rfl
          · rw [hx1] at hx2; cases hx2; exact ⟨rfl, .inl rfl⟩
          · simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq, BinOp.eval, X86.Encode.truncate64] at hx2
            obtain ⟨vx1', hx1', _, rfl, rfl⟩ := hx2
            rw [hx1] at hx1'; cases hx1'
            exact ⟨by rw [UInt64.and_assoc, UInt64.and_self], .inr rfl⟩
        have hmask32 : ∀ z : Word, z &&& (0xffffffff : Word) = X86.Width.w32.truncate z := fun _ => rfl
        have hsh_eq : (vx2 <<< (c2 &&& shiftMask .w64)) &&& (0xffffffff : Word) =
            X86.Width.w32.truncate (vx1 <<< UInt64.ofNat (c2 &&& 63).toNat) := by
          have hc2 : (c2 &&& 63).toNat < 64 := by
            have : (c2 &&& 63).toNat ≤ (63 : Word).toNat := by rw [UInt64.toNat_and]; exact Nat.and_le_right
            change _ ≤ 63 at this; omega
          have hc2_eq : c2 &&& shiftMask .w64 = UInt64.ofNat (c2 &&& 63).toNat := by
            show c2 &&& 63 = _; exact UInt64.ofNat_toNat.symm
          rw [hc2_eq, hmask32]
          rcases hvx.2 with rfl | rfl
          · rfl
          · apply UInt64.toBitVec_inj.mp
            apply BitVec.eq_of_getLsbD_eq
            intro i hi
            rw [hmask32]
            simp only [X86.Encode.truncate_bits, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftLeft,
              BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, X86.Width.bits]
            have hmod : ((UInt64.ofNat (c2 &&& 63).toNat).toBitVec % 64).toNat = (c2 &&& 63).toNat := by
              rw [UInt64.ofNat_toNat, BitVec.toNat_umod, UInt64.toNat_toBitVec]
              change (c2 &&& 63).toNat % 64 = (c2 &&& 63).toNat
              exact Nat.mod_eq_of_lt hc2
            rw [hmod]
            by_cases hlt32 : i < 32
            · by_cases hltc : i < (c2 &&& 63).toNat
              · simp only [hlt32, hi, hltc, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
              · have hsub : i - (c2 &&& 63).toNat < 32 := by omega
                have hsub64 : i - (c2 &&& 63).toNat < 64 := by omega
                simp only [hlt32, hi, hltc, hsub, hsub64, decide_true, decide_false, Bool.not_false,
                  Bool.true_and, Bool.and_true]
            · simp only [hlt32, decide_false, Bool.false_and, Bool.and_false]
        have hshr_eq : (vx1 &&& (0xffffffff : Word)) >>> (c1 &&& shiftMask .w64) =
            X86.Width.w32.truncate (X86.Width.w32.truncate vx1 >>> UInt64.ofNat (c1 &&& 63).toNat) := by
          have hc1_eq : c1 &&& shiftMask .w64 = UInt64.ofNat (c1 &&& 63).toNat := by
            show c1 &&& 63 = _; exact UInt64.ofNat_toNat.symm
          have hc1lt : (c1 &&& 63).toNat < 64 := by omega
          rw [hc1_eq, hmask32]
          apply UInt64.toBitVec_inj.mp
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [X86.Encode.truncate_bits, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight,
            BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, X86.Width.bits]
          have hmod : ((UInt64.ofNat (c1 &&& 63).toNat).toBitVec % 64).toNat = (c1 &&& 63).toNat := by
            rw [UInt64.ofNat_toNat, BitVec.toNat_umod, UInt64.toNat_toBitVec]
            change (c1 &&& 63).toNat % 64 = (c1 &&& 63).toNat
            exact Nat.mod_eq_of_lt hc1lt
          rw [hmod]
          by_cases hlt32 : i < 32
          · simp only [hlt32, hi, decide_true, Bool.true_and]
          · have hge32 : ¬ ((c1 &&& 63).toNat + i < 32) := by omega
            simp only [hlt32, hge32, decide_false, Bool.false_and, Bool.and_false]
        simp only [SymExpr.eval, Option.bind_eq_bind, hx1, Option.bind_some, BinOp.eval,
          Option.some.injEq]
        rw [← rorWord_of_shr_shl .w32 vx1 hpos hlt hsum, X86.Encode.truncate64, hshr_eq, hsh_eq]
        apply UInt64.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [X86.Encode.truncate_bits, UInt64.toBitVec_or, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_or, X86.Width.bits]
        by_cases hlt32 : i < 32 <;> simp [hlt32, hi]
      · cases hm
    · cases hm
  · cases hm

theorem matchRotateOr_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {w rw : Width} {a b x : SymExpr} {r va vb : Word}
    (hm : matchRotateOr w a b = some (rw, x, r))
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb) :
    (SymExpr.bin .ror rw x (.imm r)).eval ρ ctx snaps = some (w.truncate (va ||| vb)) := by
  unfold matchRotateOr at hm
  cases h1 : matchRotateShrShl w a b with
  | some res =>
      rw [h1] at hm; cases hm
      exact matchRotateShrShl_sound h1 ha hb
  | none =>
      rw [h1] at hm
      rw [UInt64.or_comm]
      exact matchRotateShrShl_sound hm hb ha

theorem matchRotateMasked32Pair_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {s1 s2 x : SymExpr} {r v1 v2 : Word}
    (hm : matchRotateMasked32Pair s1 s2 = some (x, r))
    (h1 : s1.eval ρ ctx snaps = some v1) (h2 : s2.eval ρ ctx snaps = some v2) :
    (SymExpr.bin .ror .w32 x (.imm r)).eval ρ ctx snaps = some ((v1 ||| v2) &&& 0xffffffff) := by
  unfold matchRotateMasked32Pair at hm
  split at hm
  · rename_i x1 m1 c1 x2 c2
    split at hm
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, hx2eq⟩ := hcond
      dsimp only at hm
      split at hm
      · rename_i hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
        obtain ⟨⟨hpos, hlt⟩, hsum⟩ := hr
        cases hm
        have hshr : (SymExpr.bin .shr .w64 (.bin .and .w64 x (.imm 0xffffffff)) (.imm c1)).eval ρ ctx snaps = some v1 := h1
        have hshl : (SymExpr.bin .and .w64 (.bin .shl .w64 x2 (.imm c2)) (.imm 0xffffffff)).eval ρ ctx snaps =
            some (v2 &&& 0xffffffff) := by
          change (do let a ← (SymExpr.bin .shl .w64 x2 (.imm c2)).eval ρ ctx snaps;
                     let b ← (SymExpr.imm 0xffffffff).eval ρ ctx snaps;
                     BinOp.and.eval .w64 a b) = some (v2 &&& 0xffffffff)
          rw [h2]; simp [SymExpr.eval, BinOp.eval, X86.Encode.truncate64]
        have hm' : matchRotateShrShl .w64 (.bin .shr .w64 (.bin .and .w64 x (.imm 0xffffffff)) (.imm c1))
            (.bin .and .w64 (.bin .shl .w64 x2 (.imm c2)) (.imm 0xffffffff)) =
            some (.w32, x, UInt64.ofNat (c1 &&& 63).toNat) := by
          unfold matchRotateShrShl
          have hx2b : (x2 == x || x2 == .bin .and .w64 x (.imm 0xffffffff)) = true := by
            rcases hx2eq with rfl | rfl <;> simp
          simp only [beq_self_eq_true, Bool.true_and, hx2b, ↓reduceIte,
            hpos, hlt, hsum, decide_true]
        have heq := matchRotateShrShl_sound hm' hshr hshl
        rw [heq, X86.Encode.truncate64]
        congr 1
        simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq, BinOp.eval, X86.Encode.truncate64] at h1
        obtain ⟨_, ⟨vx1, _, _, rfl, rfl⟩, _, rfl, rfl⟩ := h1
        have hv1_m : ((vx1 &&& 0xffffffff) >>> (c1 &&& shiftMask .w64)) &&& 0xffffffff =
            (vx1 &&& 0xffffffff) >>> (c1 &&& shiftMask .w64) := by
          have hc1n : (c1 &&& shiftMask .w64).toNat < 64 := by
            show (c1 &&& 63).toNat < 64
            have : (c1 &&& 63).toNat ≤ (63 : Word).toNat := by rw [UInt64.toNat_and]; exact Nat.and_le_right
            change _ ≤ 63 at this; omega
          apply UInt64.toBitVec_inj.mp
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          have hm32 : ∀ z : Word, z &&& (0xffffffff : Word) = X86.Width.w32.truncate z := fun _ => rfl
          rw [hm32, hm32]
          simp only [X86.Encode.truncate_bits, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight,
            BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, X86.Width.bits]
          have hmod : ((c1 &&& shiftMask .w64).toBitVec % 64).toNat = (c1 &&& shiftMask .w64).toNat := by
            rw [BitVec.toNat_umod, UInt64.toNat_toBitVec]
            change (c1 &&& shiftMask .w64).toNat % 64 = (c1 &&& shiftMask .w64).toNat
            exact Nat.mod_eq_of_lt hc1n
          rw [hmod]
          by_cases hlt32 : i < 32
          · simp only [hlt32, hi, decide_true, Bool.true_and]
          · have hge32 : ¬ ((c1 &&& shiftMask .w64).toNat + i < 32) := by omega
            simp only [hlt32, hge32, decide_false, Bool.false_and, Bool.and_false]
        apply UInt64.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hbm := congrArg (fun z : Word => z.toBitVec.getLsbD i) hv1_m
        simp only [UInt64.toBitVec_and, BitVec.getLsbD_and] at hbm
        simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
        rw [← hbm]
        cases (0xffffffff : Word).toBitVec.getLsbD i <;> simp
      · cases hm
    · cases hm
  · cases hm

theorem matchRotateMasked32_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {a x : SymExpr} {r va : Word}
    (hm : matchRotateMasked32 a = some (x, r))
    (ha : a.eval ρ ctx snaps = some va) :
    (SymExpr.bin .ror .w32 x (.imm r)).eval ρ ctx snaps = some (va &&& 0xffffffff) := by
  unfold matchRotateMasked32 at hm
  split at hm
  · rename_i s1 s2
    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq, BinOp.eval, X86.Encode.truncate64] at ha
    obtain ⟨v1, h1, v2, h2, rfl⟩ := ha
    cases hp : matchRotateMasked32Pair s1 s2 with
    | some res =>
        rw [hp] at hm; cases hm
        exact matchRotateMasked32Pair_sound hp h1 h2
    | none =>
        rw [hp] at hm
        rw [UInt64.or_comm]
        exact matchRotateMasked32Pair_sound hm h2 h1
  · cases hm

/-! ## Power-of-2 identities -/

theorem isPow2_mul {w : Width} {d : Word} {k : Nat} (h : isPow2 w d k = true) (a : Word) :
    BinOp.eval .mul w a d = BinOp.eval .shl w a (UInt64.ofNat k) := by
  simp only [isPow2, decide_eq_true_eq] at h
  obtain ⟨_, hk, hd⟩ := h
  have hk64 : k < 64 := Nat.lt_of_lt_of_le hk (width_bits_le_64 w)
  have hsh := shiftMask_pow2_lt hk
  simp only [BinOp.eval, Option.some.injEq]
  apply UInt64.toNat_inj.mp
  rw [X86.Encode.truncate_nat, X86.Encode.truncate_nat, UInt64.toNat_mul,
    toNat_shl_word (by omega), hsh, mod_pow2_mod_64, mod_pow2_mod_64]
  rw [← Nat.mul_mod_mod, ← X86.Encode.truncate_nat, hd]

theorem isPow2_udiv {w : Width} {d : Word} {k : Nat} (h : isPow2 w d k = true) (a : Word) :
    BinOp.eval .udiv w a d = BinOp.eval .shr w a (UInt64.ofNat k) := by
  simp only [isPow2, decide_eq_true_eq] at h
  obtain ⟨_, hk, hd⟩ := h
  have hk64 : k < 64 := Nat.lt_of_lt_of_le hk (width_bits_le_64 w)
  have hsh := shiftMask_pow2_lt hk
  have hd0 : (w.truncate d == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have := congrArg UInt64.toNat heq
    rw [hd] at this
    exact absurd this (Nat.ne_of_gt (Nat.two_pow_pos k))
  simp only [BinOp.eval, hd0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div, hd, X86.Encode.truncate_nat, X86.Encode.truncate_nat,
    toNat_shr_word (by omega), hsh, X86.Encode.truncate_nat]
  have hlt : a.toNat % 2 ^ w.bits / 2 ^ k < 2 ^ w.bits :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [Nat.mod_eq_of_lt hlt]

theorem isPow2_urem {w : Width} {d : Word} {k : Nat} (h : isPow2 w d k = true) (a : Word) :
    BinOp.eval .urem w a d = BinOp.eval .and w a (UInt64.ofNat (2 ^ k - 1)) := by
  simp only [isPow2, decide_eq_true_eq] at h
  obtain ⟨_, hk, hd⟩ := h
  have hpow_lt : 2 ^ k < 2 ^ w.bits := Nat.pow_lt_pow_right (by decide) hk
  have hpow_lt64 : 2 ^ k < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hpow_lt (Nat.pow_le_pow_right (by decide) (width_bits_le_64 w))
  have hd0 : (w.truncate d == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have := congrArg UInt64.toNat heq
    rw [hd] at this
    exact absurd this (Nat.ne_of_gt (Nat.two_pow_pos k))
  simp only [BinOp.eval, hd0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, hd, X86.Encode.truncate_nat, X86.Encode.truncate_nat, UInt64.toNat_and,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 2 ^ k - 1 < UInt64.size by simp [UInt64.size]; omega),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_of_lt hk))]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos k)) hpow_lt)).symm

theorem findPow2_sound {w : Width} {d : Word} {k : Nat} (h : findPow2 w d = some k) :
    isPow2 w d k = true := by
  unfold findPow2 at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i hp; cases h; exact hp
    · cases h

/-! ## Granlund–Montgomery magic multiplier soundness -/

/-- Core exact-division lemma over `Nat`: if `P ≤ d * M` and `(d * M - P) * bound < P`,
then `(a * M) / P = a / d` for every `a ≤ bound`. -/
theorem magic_nat_div {a d M P bound : Nat} (hd : 0 < d) (_hP : 0 < P) (ha : a ≤ bound)
    (hlo : P ≤ d * M) (hhi : (d * M - P) * bound < P) :
    (a * M) / P = a / d := by
  let q := a / d
  let r := a % d
  have hqr : a = q * d + r := by
    have := Nat.div_add_mod a d
    rw [Nat.mul_comm] at this
    exact this.symm
  have hr : r < d := Nat.mod_lt a hd
  let e := d * M - P
  have hdM : d * M = P + e := by omega
  have hlower : q * P ≤ a * M := by
    have h1 : d * (q * P) ≤ d * (a * M) := by
      calc d * (q * P) = (q * d) * P := by rw [← Nat.mul_assoc, Nat.mul_comm d q]
        _ ≤ a * P := Nat.mul_le_mul_right P (by omega)
        _ ≤ a * (d * M) := Nat.mul_le_mul_left a hlo
        _ = d * (a * M) := by rw [← Nat.mul_assoc, Nat.mul_comm a d, Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_left h1 hd
  have hupper : a * M < (q + 1) * P := by
    have h1 : d * (a * M) < d * ((q + 1) * P) := by
      have hdaM : d * (a * M) = q * d * P + r * P + a * e := by
        calc d * (a * M) = a * (d * M) := by rw [← Nat.mul_assoc, Nat.mul_comm d a, Nat.mul_assoc]
          _ = a * (P + e) := by rw [hdM]
          _ = a * P + a * e := Nat.mul_add a P e
          _ = (q * d + r) * P + a * e := by rw [← hqr]
          _ = q * d * P + r * P + a * e := by rw [Nat.add_mul]
      have hae : a * e < P :=
        Nat.lt_of_le_of_lt (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left e ha) hhi
      have hrP : r * P ≤ (d - 1) * P := Nat.mul_le_mul_right P (by omega)
      have hrhs : d * ((q + 1) * P) = q * d * P + (d - 1) * P + P := by
        have hd1 : (d - 1) + 1 = d := by omega
        calc d * ((q + 1) * P) = d * (q * P + P) := by rw [Nat.add_mul, Nat.one_mul]
          _ = d * (q * P) + d * P := Nat.mul_add _ _ _
          _ = q * d * P + ((d - 1) + 1) * P := by rw [← Nat.mul_assoc, Nat.mul_comm d q, hd1]
          _ = q * d * P + (d - 1) * P + P := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  exact Nat.div_eq_of_lt_le hlower hupper

/-- Case 1 (64-bit simple multiply-shift): `(mulHi a m) >>> s = a / d`. -/
theorem checkMagicSimple_sound {d m : Word} {s : Nat} (h : checkMagicSimple d m s = true) (a : Word) :
    UInt64.ofNat ((a.toNat * m.toNat) / 2 ^ 64) >>> (UInt64.ofNat s &&& 63) = a / d := by
  simp only [checkMagicSimple, decide_eq_true_eq] at h
  obtain ⟨hd, hs, hlo, hhi⟩ := h
  have hsh : (UInt64.ofNat s &&& 63).toNat = s := shiftMask_pow2_lt (w := .w64) hs
  have ha : a.toNat ≤ 2 ^ 64 - 1 := by have := a.toNat_lt_size; simp [UInt64.size] at this; omega
  have hm : m.toNat < 2 ^ 64 := m.toNat_lt_size
  have hhi_lt : (a.toNat * m.toNat) / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m.toNat (Nat.le_of_lt a.toNat_lt_size))
      (Nat.mul_lt_mul_of_pos_left hm (by decide))
  apply UInt64.toNat_inj.mp
  rw [toNat_shr_word (by omega), hsh, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hhi_lt,
    Nat.div_div_eq_div_mul, ← Nat.pow_add, UInt64.toNat_div]
  exact magic_nat_div (by omega) (Nat.two_pow_pos _) ha hlo hhi

/-- Case 2 (64-bit add-shift multiply-high):
`hi = mulHi a m'`, `(((a - hi) >>> 1) + hi) >>> (s - 1) = a / d`. -/
theorem checkMagicAddShift_sound {d m' : Word} {s : Nat} (h : checkMagicAddShift d m' s = true) (a : Word) :
    let hi : Word := UInt64.ofNat ((a.toNat * m'.toNat) / 2 ^ 64)
    (((a - hi) >>> (1 &&& 63)) + hi) >>> (UInt64.ofNat (s - 1) &&& 63) = a / d := by
  simp only [checkMagicAddShift, decide_eq_true_eq] at h
  obtain ⟨hd, hs1, hs64, hlo, hhi⟩ := h
  intro hi
  have ha_lt : a.toNat < 2 ^ 64 := a.toNat_lt_size
  have hm_lt : m'.toNat < 2 ^ 64 := m'.toNat_lt_size
  have ha : a.toNat ≤ 2 ^ 64 - 1 := by omega
  have hhi_le : (a.toNat * m'.toNat) / 2 ^ 64 ≤ a.toNat := by
    rw [Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 2 ^ 64)]
    have hmul : a.toNat * m'.toNat ≤ a.toNat * 2 ^ 64 := Nat.mul_le_mul_left _ (Nat.le_of_lt hm_lt)
    omega
  have hhi_nat : hi.toNat = (a.toNat * m'.toNat) / 2 ^ 64 := by
    simp only [hi, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hhi_le ha_lt)
  have hsub_nat : (a - hi).toNat = a.toNat - hi.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hhi_nat]; exact hhi_le)]
  have h1and : ((1 : Word) &&& 63).toNat = 1 := by decide
  have hshr1_nat : ((a - hi) >>> (1 &&& 63)).toNat = (a.toNat - hi.toNat) / 2 := by
    rw [toNat_shr_word (by omega), h1and, hsub_nat]
  have hadd_lt : (a.toNat - hi.toNat) / 2 + hi.toNat < 2 ^ 64 := by omega
  have hadd_nat : (((a - hi) >>> (1 &&& 63)) + hi).toNat = (a.toNat + hi.toNat) / 2 := by
    rw [UInt64.toNat_add, hshr1_nat, Nat.mod_eq_of_lt hadd_lt]
    omega
  have hs_lt : s - 1 < X86.Width.w64.bits := by simp [X86.Width.bits]; omega
  have hsh : (UInt64.ofNat (s - 1) &&& 63).toNat = s - 1 := shiftMask_pow2_lt (w := .w64) hs_lt
  apply UInt64.toNat_inj.mp
  rw [toNat_shr_word (by simp [X86.Width.bits] at hs_lt; omega), hsh, hadd_nat, Nat.div_div_eq_div_mul,
    show 2 * 2 ^ (s - 1) = 2 ^ s by
      cases s with | zero => omega | succ k => simp [Nat.pow_succ, Nat.mul_comm],
    hhi_nat]
  have hcomb : (a.toNat + (a.toNat * m'.toNat) / 2 ^ 64) / 2 ^ s =
      (a.toNat * (2 ^ 64 + m'.toNat)) / 2 ^ (64 + s) := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
    congr 1
    rw [Nat.mul_add, Nat.add_comm (a.toNat * 2 ^ 64), Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 64),
      Nat.add_comm]
  rw [hcomb, UInt64.toNat_div]
  exact magic_nat_div (by omega) (Nat.two_pow_pos _) ha hlo hhi

/-- 32-bit Case 1 (simple multiply-shift via 64-bit `mul`):
`((a &&& 0xffffffff) * m) >>> (32 + s) = (w32.truncate a) / d`. -/
theorem checkMagic32_sound {d m : Word} {s : Nat} (h : checkMagic32 d m s = true) (a : Word) :
    ((a &&& 0xffffffff) * m) >>> (UInt64.ofNat (32 + s) &&& 63) = X86.Width.w32.truncate a / d := by
  simp only [checkMagic32, decide_eq_true_eq] at h
  obtain ⟨hd, _, hm, hs, hlo, hhi⟩ := h
  have hu : a &&& 0xffffffff = X86.Width.w32.truncate a := rfl
  have hu_lt : (X86.Width.w32.truncate a).toNat < 2 ^ 32 := X86.MemWord.truncate_lt .w32 a
  have hu_le : (X86.Width.w32.truncate a).toNat ≤ 2 ^ 32 - 1 := by omega
  have hprod_lt : (X86.Width.w32.truncate a).toNat * m.toNat < 2 ^ 64 := by
    calc (X86.Width.w32.truncate a).toNat * m.toNat
        ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul hu_le hm
      _ < 2 ^ 64 := by decide
  have hs64 : 32 + s < X86.Width.w64.bits := by simp [X86.Width.bits]; omega
  have hsh : (UInt64.ofNat (32 + s) &&& 63).toNat = 32 + s := shiftMask_pow2_lt (w := .w64) hs64
  apply UInt64.toNat_inj.mp
  rw [hu, toNat_shr_word (by omega), hsh, UInt64.toNat_mul, Nat.mod_eq_of_lt hprod_lt, UInt64.toNat_div]
  exact magic_nat_div (by omega) (Nat.two_pow_pos _) hu_le hlo hhi

/-- 32-bit Case 2 (add-shift multiply-high via 64-bit `mul`):
`u = a &&& 0xffffffff`, `hi = (u * m') >>> 32`, `(((u - hi) >>> 1) + hi) >>> (s - 1) = u / d`. -/
theorem checkMagic32AddShift_sound {d m' : Word} {s : Nat} (h : checkMagic32AddShift d m' s = true) (a : Word) :
    let u : Word := a &&& 0xffffffff
    let hi : Word := (u * m') >>> (32 &&& 63)
    (((u - hi) >>> (1 &&& 63)) + hi) >>> (UInt64.ofNat (s - 1) &&& 63) = X86.Width.w32.truncate a / d := by
  simp only [checkMagic32AddShift, decide_eq_true_eq] at h
  obtain ⟨hd, _, hm, hs1, hs32, hlo, hhi⟩ := h
  intro u hi
  have hu_eq : u = X86.Width.w32.truncate a := rfl
  have hu_lt : u.toNat < 2 ^ 32 := X86.MemWord.truncate_lt .w32 a
  have hu_le : u.toNat ≤ 2 ^ 32 - 1 := by omega
  have hprod_lt : u.toNat * m'.toNat < 2 ^ 64 := by
    calc u.toNat * m'.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul hu_le (by omega)
      _ < 2 ^ 64 := by decide
  have h32and : ((32 : Word) &&& 63).toNat = 32 := by decide
  have hhi_nat : hi.toNat = (u.toNat * m'.toNat) / 2 ^ 32 := by
    simp only [hi]
    rw [toNat_shr_word (by omega), h32and, UInt64.toNat_mul, Nat.mod_eq_of_lt hprod_lt]
  have hhi_le : hi.toNat ≤ u.toNat := by
    rw [hhi_nat, Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 2 ^ 32)]
    have hmul : u.toNat * m'.toNat ≤ u.toNat * 2 ^ 32 := Nat.mul_le_mul_left _ (Nat.le_of_lt hm)
    omega
  have hsub_nat : (u - hi).toNat = u.toNat - hi.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact hhi_le)]
  have h1and : ((1 : Word) &&& 63).toNat = 1 := by decide
  have hshr1_nat : ((u - hi) >>> (1 &&& 63)).toNat = (u.toNat - hi.toNat) / 2 := by
    rw [toNat_shr_word (by omega), h1and, hsub_nat]
  have hadd_lt : (u.toNat - hi.toNat) / 2 + hi.toNat < 2 ^ 64 := by omega
  have hadd_nat : (((u - hi) >>> (1 &&& 63)) + hi).toNat = (u.toNat + hi.toNat) / 2 := by
    rw [UInt64.toNat_add, hshr1_nat, Nat.mod_eq_of_lt hadd_lt]; omega
  have hs64 : s - 1 < X86.Width.w64.bits := by simp [X86.Width.bits]; omega
  have hsh : (UInt64.ofNat (s - 1) &&& 63).toNat = s - 1 := shiftMask_pow2_lt (w := .w64) hs64
  apply UInt64.toNat_inj.mp
  rw [toNat_shr_word (by omega), hsh, hadd_nat, Nat.div_div_eq_div_mul,
    show 2 * 2 ^ (s - 1) = 2 ^ s by
      cases s with | zero => omega | succ k => simp [Nat.pow_succ, Nat.mul_comm],
    hhi_nat, ← hu_eq, UInt64.toNat_div]
  have hcomb : (u.toNat + (u.toNat * m'.toNat) / 2 ^ 32) / 2 ^ s =
      (u.toNat * (2 ^ 32 + m'.toNat)) / 2 ^ (32 + s) := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
    congr 1
    rw [Nat.mul_add, Nat.add_comm (u.toNat * 2 ^ 32), Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32),
      Nat.add_comm]
  rw [hcomb]
  exact magic_nat_div (by omega) (Nat.two_pow_pos _) hu_le hlo hhi

/-- Remainder from quotient: `a - (a / d) * d = a % d` at any width `w`. -/
theorem urem_sub_mul_udiv (w : Width) (a d : Word) :
    w.truncate (a - w.truncate ((w.truncate a / w.truncate d) * d)) = w.truncate a % w.truncate d := by
  let ua := w.truncate a
  let ud := w.truncate d
  have hmul : w.truncate ((ua / ud) * d) = (ua / ud) * ud := by
    rw [X86.Encode.truncate_mul]
    have hq_lt : (ua / ud).toNat < 2 ^ w.bits :=
      Nat.lt_of_le_of_lt (by rw [UInt64.toNat_div]; exact Nat.div_le_self _ _) (X86.MemWord.truncate_lt w a)
    rw [X86.MemWord.truncate_eq_self hq_lt]
    apply X86.MemWord.truncate_eq_self
    rw [UInt64.toNat_mul, UInt64.toNat_div]
    have hdm : ua.toNat / ud.toNat * ud.toNat ≤ ua.toNat := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le ua.toNat ud.toNat
    have hua_lt : ua.toNat < 2 ^ w.bits := X86.MemWord.truncate_lt w a
    have hle64 : 2 ^ w.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (width_bits_le_64 w)
    have hlt_w' : ua.toNat / ud.toNat * ud.toNat < 2 ^ w.bits := Nat.lt_of_le_of_lt hdm hua_lt
    have hlt_64' : ua.toNat / ud.toNat * ud.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le hlt_w' hle64
    rw [Nat.mod_eq_of_lt hlt_64']
    exact hlt_w'
  change w.truncate (a - w.truncate ((ua / ud) * d)) = ua % ud
  rw [hmul]
  have hle : ((ua / ud) * ud).toNat ≤ ua.toNat := by
    rw [UInt64.toNat_mul, UInt64.toNat_div]
    have hdm : ua.toNat / ud.toNat * ud.toNat ≤ ua.toNat := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le ua.toNat ud.toNat
    have hlt64 : ua.toNat < 2 ^ 64 := ua.toNat_lt_size
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hdm hlt64)]
    exact hdm
  have hsub_eq : w.truncate (a - (ua / ud) * ud) = w.truncate (ua - (ua / ud) * ud) := by
    have h1 := X86.Encode.truncate_alu .sub w a ((ua / ud) * ud)
    have h2 := X86.Encode.truncate_alu .sub w ua ((ua / ud) * ud)
    simp only [X86.AluOp.eval, ua, X86.Encode.truncate_truncate] at h1 h2
    exact h1.trans h2.symm
  rw [hsub_eq]
  apply UInt64.toNat_inj.mp
  rw [X86.Encode.truncate_nat, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact hle),
    UInt64.toNat_mod, UInt64.toNat_mul, UInt64.toNat_div]
  have hdm := Nat.div_add_mod ua.toNat ud.toNat
  have hlt_w : ua.toNat < 2 ^ w.bits := X86.MemWord.truncate_lt w a
  have hlt64 : ua.toNat < 2 ^ 64 := ua.toNat_lt_size
  have hmul_le : ua.toNat / ud.toNat * ud.toNat ≤ ua.toNat := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le ua.toNat ud.toNat
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hmul_le hlt64)]
  have hdiff : ua.toNat - ua.toNat / ud.toNat * ud.toNat = ua.toNat % ud.toNat := by
    rw [Nat.mul_comm] at hdm; omega
  rw [hdiff, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt_w)]

/-! ## Normalization soundness (`mkAdd64`, `mkBinOrdered`, `mkBin`, `SymExpr.norm`) -/

theorem even_or_one_eq_add_one {v : Word} (heven : v &&& 1 = 0) : v ||| 1 = v + 1 := by
  have hv_mod : v.toNat % 2 = 0 := by
    have h := congrArg UInt64.toNat heven
    rw [UInt64.toNat_and, show (1 : Word).toNat = 1 from rfl, show (0 : Word).toNat = 0 from rfl,
      Nat.and_one_is_mod] at h
    exact h
  have hv_lt : v.toNat < 2 ^ 64 := v.toNat_lt_size
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_add, show (1 : Word).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega : v.toNat + 1 < 2 ^ 64)]
  have h1 : v.toNat = 2 ^ 1 * (v.toNat / 2) := by omega
  rw [h1, ← Nat.two_pow_add_eq_or_of_lt (by decide : 1 < 2 ^ 1)]

theorem shl_nonzero_even (v s : Word) (hs : (s &&& 63) ≠ 0) : (v <<< (s &&& 63)) &&& 1 = 0 := by
  have hlt : (s &&& 63).toNat < 64 := masked_lt .w64 s
  have hpos : 0 < (s &&& 63).toNat := by
    have hne : (s &&& 63).toNat ≠ 0 := fun h0 => hs (UInt64.toNat_inj.mp h0)
    omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, show (1 : Word).toNat = 1 from rfl, show (0 : Word).toNat = 0 from rfl,
    Nat.and_one_is_mod, toNat_shl_word hlt,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  have hdvd : 2 ∣ 2 ^ (s &&& 63).toNat := by
    cases hk : (s &&& 63).toNat with
    | zero => omega
    | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_mul_left _ _))

theorem shl_one_eq_add_w64 (v : Word) : v <<< (1 &&& 63) = v + v := by
  apply UInt64.toNat_inj.mp
  rw [toNat_shl_word (by decide), show ((1 : Word) &&& 63).toNat = 1 from by decide, UInt64.toNat_add]
  change (v.toNat * 2) % 2 ^ 64 = (v.toNat + v.toNat) % 2 ^ 64
  congr 1; omega

private theorem add_shl_const_w64 (v : Word) (k : Word) (hk : (k &&& 63).toNat < 64) :
    v + (v <<< (k &&& 63)) = v * UInt64.ofNat (1 + 2 ^ (k &&& 63).toNat) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, toNat_shl_word hk, UInt64.toNat_mul, UInt64.toNat_ofNat']
  rw [Nat.add_mod_mod, Nat.mul_mod_mod]
  congr 1
  rw [Nat.mul_add, Nat.mul_one]

theorem matchAddShlSelf_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {a b r : SymExpr} {va vb : Word}
    (hm : matchAddShlSelf a b = some r)
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb) :
    r.eval ρ ctx snaps = some (va + vb) := by
  have hcase : ∀ (x y : SymExpr) (k c : Word),
      x = y → (k &&& 63).toNat < 64 → c = UInt64.ofNat (1 + 2 ^ (k &&& 63).toNat) →
      ∀ {vx vy : Word}, x.eval ρ ctx snaps = some vx →
      (SymExpr.bin .shl .w64 y (.imm k)).eval ρ ctx snaps = some vy →
      (SymExpr.bin .mul .w64 x (.imm c)).eval ρ ctx snaps = some (vx + vy) := by
    intro x y k c hxy hk hc vx vy hx hsh
    subst hxy hc
    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      BinOp.eval, X86.Encode.truncate64, shiftMask] at hsh
    obtain ⟨vx', hx', _, rfl, rfl⟩ := hsh
    rw [hx] at hx'; cases hx'
    simp only [SymExpr.eval, Option.bind_eq_bind, hx, Option.bind_some, BinOp.eval,
      X86.Encode.truncate64, Option.some.injEq]
    exact (add_shl_const_w64 vx k hk).symm
  unfold matchAddShlSelf at hm
  split at hm
  · split at hm
    · rename_i hxy; cases hm
      exact hcase _ _ 1 3 (by simpa using hxy) (by decide) (by decide) ha hb
    · cases hm
  · split at hm
    · rename_i hxy; cases hm; rw [UInt64.add_comm]
      exact hcase _ _ 1 3 (by simpa using hxy) (by decide) (by decide) hb ha
    · cases hm
  · split at hm
    · rename_i hxy; cases hm
      exact hcase _ _ 2 5 (by simpa using hxy) (by decide) (by decide) ha hb
    · cases hm
  · split at hm
    · rename_i hxy; cases hm; rw [UInt64.add_comm]
      exact hcase _ _ 2 5 (by simpa using hxy) (by decide) (by decide) hb ha
    · cases hm
  · split at hm
    · rename_i hxy; cases hm
      exact hcase _ _ 3 9 (by simpa using hxy) (by decide) (by decide) ha hb
    · cases hm
  · split at hm
    · rename_i hxy; cases hm; rw [UInt64.add_comm]
      exact hcase _ _ 3 9 (by simpa using hxy) (by decide) (by decide) hb ha
    · cases hm
  · cases hm

theorem mkAdd64Core_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {a b : SymExpr} {va vb : Word}
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb) :
    (mkAdd64Core a b).eval ρ ctx snaps = some (va + vb) := by
  unfold mkAdd64Core
  by_cases hab : (a == b) = true
  · have hab' : a = b := by simpa using hab
    subst hab'; rw [ha] at hb; cases hb
    simp only [hab, ↓reduceIte, SymExpr.eval, BinOp.eval, X86.Encode.truncate64, shiftMask,
      Option.bind_eq_bind, ha, Option.bind_some, shl_one_eq_add_w64]
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    cases hm : matchAddShlSelf a b with
    | some r => exact matchAddShlSelf_sound hm ha hb
    | none =>
        dsimp only
        split
        · simp only [SymExpr.eval, BinOp.eval, X86.Encode.truncate64, Option.bind_eq_bind,
            ha, hb, Option.bind_some, UInt64.add_comm]
        · simp only [SymExpr.eval, BinOp.eval, X86.Encode.truncate64, Option.bind_eq_bind,
            ha, hb, Option.bind_some]

theorem mkAdd64_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {a b : SymExpr} {va vb : Word}
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb) :
    (mkAdd64 a b).eval ρ ctx snaps = some (va + vb) := by
  unfold mkAdd64
  split
  · simp only [SymExpr.eval, Option.some.injEq] at ha hb; subst ha hb; rfl
  · simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
    rw [UInt64.add_zero]; exact ha
  · simp only [SymExpr.eval, Option.some.injEq] at ha; subst ha
    rw [UInt64.zero_add]; exact hb
  · simp only [SymExpr.eval, BinOp.eval, X86.Encode.truncate64, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at ha hb
    obtain ⟨vx, hvx, _, rfl, rfl⟩ := ha
    subst hb
    dsimp only
    split
    · rename_i hsum
      simp only [beq_iff_eq] at hsum
      simp only [hvx, Option.some.injEq]
      rw [UInt64.add_assoc, hsum, UInt64.add_zero]
    · simp only [SymExpr.eval, BinOp.eval, X86.Encode.truncate64, Option.bind_eq_bind,
        hvx, Option.bind_some, Option.some.injEq]
      rw [UInt64.add_assoc]
  · simp only [SymExpr.eval, BinOp.eval, X86.Encode.truncate64, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at ha hb
    obtain ⟨vy, hvy, _, rfl, rfl⟩ := hb
    subst ha
    dsimp only
    split
    · rename_i hsum
      simp only [beq_iff_eq] at hsum
      simp only [hvy, Option.some.injEq]
      rw [← UInt64.add_assoc, UInt64.add_comm _ vy, UInt64.add_assoc, hsum, UInt64.add_zero]
    · simp only [SymExpr.eval, BinOp.eval, X86.Encode.truncate64, Option.bind_eq_bind,
        hvy, Option.bind_some, Option.some.injEq]
      rw [← UInt64.add_assoc, UInt64.add_comm vy, UInt64.add_assoc]
  · simp only [SymExpr.eval, BinOp.eval, X86.Encode.truncate64, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at ha hb
    obtain ⟨vx, hvx, _, rfl, rfl⟩ := ha
    obtain ⟨vy, hvy, _, rfl, rfl⟩ := hb
    have hcore := mkAdd64Core_sound hvx hvy
    have hreassoc : ∀ c1 c2 : Word, (vx + c1) + (vy + c2) = (vx + vy) + (c1 + c2) := fun c1 c2 => by
      calc (vx + c1) + (vy + c2) = vx + (c1 + (vy + c2)) := UInt64.add_assoc _ _ _
        _ = vx + ((vy + c2) + c1) := by rw [UInt64.add_comm c1]
        _ = vx + (vy + (c2 + c1)) := by rw [UInt64.add_assoc]
        _ = (vx + vy) + (c1 + c2) := by rw [← UInt64.add_assoc, UInt64.add_comm c2 c1]
    dsimp only
    split
    · rename_i hsum
      simp only [beq_iff_eq] at hsum
      simp only [hcore, Option.some.injEq]
      rw [hreassoc, hsum, UInt64.add_zero]
    · simp only [SymExpr.eval, BinOp.eval, X86.Encode.truncate64, Option.bind_eq_bind,
        hcore, Option.bind_some, Option.some.injEq]
      exact (hreassoc _ _).symm
  · simp only [SymExpr.eval, BinOp.eval, X86.Encode.truncate64, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at ha
    obtain ⟨vx, hvx, _, rfl, rfl⟩ := ha
    have hcore := mkAdd64Core_sound hvx hb
    simp only [SymExpr.eval, BinOp.eval, X86.Encode.truncate64, Option.bind_eq_bind,
      hcore, Option.bind_some, Option.some.injEq]
    rw [UInt64.add_assoc, UInt64.add_comm vb, ← UInt64.add_assoc]
  · simp only [SymExpr.eval, BinOp.eval, X86.Encode.truncate64, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hb
    obtain ⟨vy, hvy, _, rfl, rfl⟩ := hb
    have hcore := mkAdd64Core_sound ha hvy
    simp only [SymExpr.eval, BinOp.eval, X86.Encode.truncate64, Option.bind_eq_bind,
      hcore, Option.bind_some, Option.some.injEq]
    exact UInt64.add_assoc va vy _
  · exact mkAdd64Core_sound ha hb

theorem lowMaskExp_sound {k : Word} {n : Nat} (h : lowMaskExp k = some n) :
    1 ≤ n ∧ n ≤ 64 ∧ k.toNat = 2 ^ n - 1 := by
  unfold lowMaskExp at h
  dsimp only at h
  split at h
  · rename_i hcond
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    omega
  · cases h

private theorem word_and_lowMask_toNat {k : Word} {n : Nat} (hk : k.toNat = 2 ^ n - 1) (x : Word) :
    (x &&& k).toNat = x.toNat % 2 ^ n := by
  rw [UInt64.toNat_and, hk, Nat.and_two_pow_sub_one_eq_mod]

private theorem word_add_lowMask {k : Word} {n : Nat} (hn : n ≤ 64) (hk : k.toNat = 2 ^ n - 1)
    {a a' b b' : Word} (ha : (a' &&& k) = (a &&& k)) (hb : (b' &&& k) = (b &&& k)) :
    ((a' + b') &&& k) = ((a + b) &&& k) := by
  have hdv : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hn
  have ha' : a'.toNat % 2 ^ n = a.toNat % 2 ^ n := by
    have := congrArg UInt64.toNat ha; rwa [word_and_lowMask_toNat hk, word_and_lowMask_toNat hk] at this
  have hb' : b'.toNat % 2 ^ n = b.toNat % 2 ^ n := by
    have := congrArg UInt64.toNat hb; rwa [word_and_lowMask_toNat hk, word_and_lowMask_toNat hk] at this
  apply UInt64.toNat_inj.mp
  rw [word_and_lowMask_toNat hk, word_and_lowMask_toNat hk, UInt64.toNat_add, UInt64.toNat_add]
  change ((a'.toNat + b'.toNat) % 2 ^ 64) % 2 ^ n = ((a.toNat + b.toNat) % 2 ^ 64) % 2 ^ n
  rw [Nat.mod_mod_of_dvd _ hdv, Nat.mod_mod_of_dvd _ hdv, Nat.add_mod, Nat.add_mod (a.toNat), ha', hb']

private theorem word_sub_eq_add_neg (a b : Word) : a - b = a + (0 - b) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_sub]
  simp only [UInt64.toNat_zero, Nat.add_zero]
  rw [Nat.add_comm (2 ^ 64 - b.toNat), Nat.add_mod a.toNat, Nat.mod_eq_of_lt a.toNat_lt_size]

private theorem word_sub_lowMask {k : Word} {n : Nat} (hn : n ≤ 64) (hk : k.toNat = 2 ^ n - 1)
    {a a' b b' : Word} (ha : (a' &&& k) = (a &&& k)) (hb : (b' &&& k) = (b &&& k)) :
    ((a' - b') &&& k) = ((a - b) &&& k) := by
  have hdv : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hn
  have ha' : a'.toNat % 2 ^ n = a.toNat % 2 ^ n := by
    have := congrArg UInt64.toNat ha; rwa [word_and_lowMask_toNat hk, word_and_lowMask_toNat hk] at this
  have hb' : b'.toNat % 2 ^ n = b.toNat % 2 ^ n := by
    have := congrArg UInt64.toNat hb; rwa [word_and_lowMask_toNat hk, word_and_lowMask_toNat hk] at this
  have hneg : ((0 - b') &&& k) = ((0 - b) &&& k) := by
    apply UInt64.toNat_inj.mp
    rw [word_and_lowMask_toNat hk, word_and_lowMask_toNat hk]
    have h1 : (0 - b').toNat = (2 ^ 64 - b'.toNat) % 2 ^ 64 := by
      rw [UInt64.toNat_sub]; simp
    have h2 : (0 - b).toNat = (2 ^ 64 - b.toNat) % 2 ^ 64 := by
      rw [UInt64.toNat_sub]; simp
    rw [h1, h2, Nat.mod_mod_of_dvd _ hdv, Nat.mod_mod_of_dvd _ hdv]
    have hblt : b.toNat < 2 ^ 64 := b.toNat_lt_size
    have hb'lt : b'.toNat < 2 ^ 64 := b'.toNat_lt_size
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    obtain ⟨q, hq⟩ := hdv
    have hqpos : 0 < q := by
      cases q with | zero => simp at hq | succ _ => omega
    have hmod : ∀ x < 2 ^ 64, (2 ^ 64 - x) % 2 ^ n = (2 ^ n - x % 2 ^ n) % 2 ^ n := by
      intro x hx
      have hdiv := Nat.div_add_mod x (2 ^ n)
      have hle : x / 2 ^ n < q :=
        Nat.div_lt_of_lt_mul (by rw [← hq]; exact hx)
      have heq : 2 ^ 64 - x = 2 ^ n * (q - 1 - x / 2 ^ n) + (2 ^ n - x % 2 ^ n) := by
        have hltm : x % 2 ^ n < 2 ^ n := Nat.mod_lt x hpos
        have : 2 ^ n * (x / 2 ^ n) + x % 2 ^ n = x := hdiv
        have h1' : 2 ^ n * q = 2 ^ n * (q - 1 - x / 2 ^ n) + 2 ^ n * (x / 2 ^ n) + 2 ^ n := by
          have : q = (q - 1 - x / 2 ^ n) + (x / 2 ^ n) + 1 := by omega
          conv => lhs; rw [this]
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
      rw [heq, Nat.mul_add_mod]
    rw [hmod b'.toNat hb'lt, hmod b.toNat hblt, hb']
  rw [word_sub_eq_add_neg a' b', word_sub_eq_add_neg a b]
  exact word_add_lowMask hn hk ha hneg

private theorem word_mul_lowMask {k : Word} {n : Nat} (hn : n ≤ 64) (hk : k.toNat = 2 ^ n - 1)
    {a a' b b' : Word} (ha : (a' &&& k) = (a &&& k)) (hb : (b' &&& k) = (b &&& k)) :
    ((a' * b') &&& k) = ((a * b) &&& k) := by
  have hdv : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hn
  have ha' : a'.toNat % 2 ^ n = a.toNat % 2 ^ n := by
    have := congrArg UInt64.toNat ha; rwa [word_and_lowMask_toNat hk, word_and_lowMask_toNat hk] at this
  have hb' : b'.toNat % 2 ^ n = b.toNat % 2 ^ n := by
    have := congrArg UInt64.toNat hb; rwa [word_and_lowMask_toNat hk, word_and_lowMask_toNat hk] at this
  apply UInt64.toNat_inj.mp
  rw [word_and_lowMask_toNat hk, word_and_lowMask_toNat hk, UInt64.toNat_mul, UInt64.toNat_mul]
  change ((a'.toNat * b'.toNat) % 2 ^ 64) % 2 ^ n = ((a.toNat * b.toNat) % 2 ^ 64) % 2 ^ n
  rw [Nat.mod_mod_of_dvd _ hdv, Nat.mod_mod_of_dvd _ hdv, Nat.mul_mod, Nat.mul_mod (a.toNat), ha', hb']

private theorem word_bit_lowMask {k a a' b b' : Word}
    (ha : (a' &&& k) = (a &&& k)) (hb : (b' &&& k) = (b &&& k)) :
    ((a' &&& b') &&& k) = ((a &&& b) &&& k) ∧
    ((a' ||| b') &&& k) = ((a ||| b) &&& k) ∧
    ((a' ^^^ b') &&& k) = ((a ^^^ b) &&& k) := by
  have hta : ∀ i, (a'.toNat &&& k.toNat).testBit i = (a.toNat &&& k.toNat).testBit i := by
    intro i; have := congrArg (fun w => w.toNat.testBit i) ha; simpa [UInt64.toNat_and] using this
  have htb : ∀ i, (b'.toNat &&& k.toNat).testBit i = (b.toNat &&& k.toNat).testBit i := by
    intro i; have := congrArg (fun w => w.toNat.testBit i) hb; simpa [UInt64.toNat_and] using this
  refine ⟨?_, ?_, ?_⟩
  · apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    have hi1 := hta i; have hi2 := htb i
    simp only [UInt64.toNat_and, Nat.testBit_and] at hi1 hi2 ⊢
    cases hk : k.toNat.testBit i <;> simp_all
  · apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    have hi1 := hta i; have hi2 := htb i
    simp only [UInt64.toNat_and, UInt64.toNat_or, Nat.testBit_and, Nat.testBit_or] at hi1 hi2 ⊢
    cases hk : k.toNat.testBit i <;> simp_all
  · apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    have hi1 := hta i; have hi2 := htb i
    simp only [UInt64.toNat_and, UInt64.toNat_xor, Nat.testBit_and, Nat.testBit_xor] at hi1 hi2 ⊢
    cases hk : k.toNat.testBit i <;> simp_all

theorem stripLowMask_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {k : Word} {n : Nat}
    (hmask : lowMaskExp k = some n) :
    ∀ {e : SymExpr} {v : Word}, e.eval ρ ctx snaps = some v →
      ∃ v', (stripLowMask k e).eval ρ ctx snaps = some v' ∧ (v' &&& k) = (v &&& k) := by
  obtain ⟨_, hn, hk⟩ := lowMaskExp_sound hmask
  intro e
  induction e with
  | bin o w a b iha ihb =>
      intro v hv
      cases w with
      | w8 | w16 | w32 => exact ⟨v, by simpa [stripLowMask] using hv, rfl⟩
      | w64 =>
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨va, ha, vb, hb, he⟩ := hv
          cases o with
          | add =>
              simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
              obtain ⟨va', ha', hka⟩ := iha ha
              obtain ⟨vb', hb', hkb⟩ := ihb hb
              refine ⟨va' + vb', mkAdd64_sound ha' hb', word_add_lowMask hn hk hka hkb⟩
          | sub =>
              simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
              obtain ⟨va', ha', hka⟩ := iha ha
              have hsubOther : ∀ {b0 : SymExpr},
                  stripLowMask k (.bin .sub .w64 a b0) = .bin .sub .w64 (stripLowMask k a) (stripLowMask k b0) →
                  (∃ vb', (stripLowMask k b0).eval ρ ctx snaps = some vb' ∧ (vb' &&& k) = (vb &&& k)) →
                  ∃ v', (stripLowMask k (.bin .sub .w64 a b0)).eval ρ ctx snaps = some v' ∧
                    (v' &&& k) = ((va - vb) &&& k) := by
                intro b0 hEq ⟨vb', hb', hkb⟩
                rw [hEq]
                refine ⟨va' - vb', ?_, word_sub_lowMask hn hk hka hkb⟩
                simp only [SymExpr.eval, Option.bind_eq_bind, ha', hb', Option.bind_some,
                  BinOp.eval, X86.Encode.truncate64]
              cases b with
              | imm c =>
                  simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
                  unfold stripLowMask
                  by_cases hc : c == 0
                  · have hc0 : c = 0 := beq_iff_eq.mp hc
                    subst hc0
                    simp only [hc, ↓reduceIte]
                    exact ⟨va', ha', by simpa using hka⟩
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
                    have hadd := mkAdd64_sound ha' (b := .imm (0 - c)) rfl
                    refine ⟨va' + (0 - c), hadd, ?_⟩
                    rw [← word_sub_eq_add_neg va' c]
                    exact word_sub_lowMask hn hk hka rfl
              | _ => exact hsubOther rfl (ihb hb)
          | mul =>
              simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
              obtain ⟨va', ha', hka⟩ := iha ha
              obtain ⟨vb', hb', hkb⟩ := ihb hb
              unfold stripLowMask; dsimp only
              split
              · refine ⟨vb' * va', ?_, by rw [UInt64.mul_comm vb' va']; exact word_mul_lowMask hn hk hka hkb⟩
                simp only [SymExpr.eval, Option.bind_eq_bind, ha', hb', Option.bind_some,
                  BinOp.eval, X86.Encode.truncate64]
              · refine ⟨va' * vb', ?_, word_mul_lowMask hn hk hka hkb⟩
                simp only [SymExpr.eval, Option.bind_eq_bind, ha', hb', Option.bind_some,
                  BinOp.eval, X86.Encode.truncate64]
          | or =>
              simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
              obtain ⟨va', ha', hka⟩ := iha ha
              obtain ⟨vb', hb', hkb⟩ := ihb hb
              unfold stripLowMask; dsimp only
              split
              · refine ⟨vb' ||| va', ?_, by rw [UInt64.or_comm vb' va']; exact (word_bit_lowMask hka hkb).2.1⟩
                simp only [SymExpr.eval, Option.bind_eq_bind, ha', hb', Option.bind_some,
                  BinOp.eval, X86.Encode.truncate64]
              · refine ⟨va' ||| vb', ?_, (word_bit_lowMask hka hkb).2.1⟩
                simp only [SymExpr.eval, Option.bind_eq_bind, ha', hb', Option.bind_some,
                  BinOp.eval, X86.Encode.truncate64]
          | xor =>
              simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
              obtain ⟨va', ha', hka⟩ := iha ha
              obtain ⟨vb', hb', hkb⟩ := ihb hb
              unfold stripLowMask; dsimp only
              split
              · refine ⟨vb' ^^^ va', ?_, by rw [UInt64.xor_comm vb' va']; exact (word_bit_lowMask hka hkb).2.2⟩
                simp only [SymExpr.eval, Option.bind_eq_bind, ha', hb', Option.bind_some,
                  BinOp.eval, X86.Encode.truncate64]
              · refine ⟨va' ^^^ vb', ?_, (word_bit_lowMask hka hkb).2.2⟩
                simp only [SymExpr.eval, Option.bind_eq_bind, ha', hb', Option.bind_some,
                  BinOp.eval, X86.Encode.truncate64]
          | and =>
              simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
              have handImm : ∀ (x : SymExpr) (vx m : Word),
                  (∃ vx', (stripLowMask k x).eval ρ ctx snaps = some vx' ∧ (vx' &&& k) = (vx &&& k)) →
                  ∃ v', (if (k &&& m) == k then stripLowMask k x
                         else .bin .and .w64 (stripLowMask k x) (.imm m)).eval ρ ctx snaps = some v' ∧
                    (v' &&& k) = ((vx &&& m) &&& k) := by
                intro x vx m ⟨vx', hx', hkx⟩
                by_cases hsub : (k &&& m) == k
                · simp only [hsub, ↓reduceIte]
                  have hkm : (k &&& m) = k := beq_iff_eq.mp hsub
                  refine ⟨vx', hx', ?_⟩
                  rw [hkx, UInt64.and_assoc, UInt64.and_comm m k, hkm]
                · simp only [hsub, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨vx' &&& m, ?_, (word_bit_lowMask hkx (b := m) rfl).1⟩
                  simp only [SymExpr.eval, Option.bind_eq_bind, hx', Option.bind_some,
                    BinOp.eval, X86.Encode.truncate64]
              have handOther : ∀ (a0 b0 : SymExpr),
                  stripLowMask k (.bin .and .w64 a0 b0) =
                    (let a' := stripLowMask k a0; let b' := stripLowMask k b0
                     if SymExpr.cmp b' a' == .lt then .bin .and .w64 b' a' else .bin .and .w64 a' b') →
                  (∃ va', (stripLowMask k a0).eval ρ ctx snaps = some va' ∧ (va' &&& k) = (va &&& k)) →
                  (∃ vb', (stripLowMask k b0).eval ρ ctx snaps = some vb' ∧ (vb' &&& k) = (vb &&& k)) →
                  ∃ v', (stripLowMask k (.bin .and .w64 a0 b0)).eval ρ ctx snaps = some v' ∧
                    (v' &&& k) = ((va &&& vb) &&& k) := by
                intro a0 b0 hEq ⟨va', ha', hka⟩ ⟨vb', hb', hkb⟩
                rw [hEq]; dsimp only
                split
                · refine ⟨vb' &&& va', ?_, by rw [UInt64.and_comm vb' va']; exact (word_bit_lowMask hka hkb).1⟩
                  simp only [SymExpr.eval, Option.bind_eq_bind, ha', hb', Option.bind_some,
                    BinOp.eval, X86.Encode.truncate64]
                · refine ⟨va' &&& vb', ?_, (word_bit_lowMask hka hkb).1⟩
                  simp only [SymExpr.eval, Option.bind_eq_bind, ha', hb', Option.bind_some,
                    BinOp.eval, X86.Encode.truncate64]
              cases b with
              | imm m =>
                  simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
                  exact handImm a va m (iha ha)
              | _ =>
                  cases a with
                  | imm m =>
                      simp only [SymExpr.eval, Option.some.injEq] at ha; subst ha
                      have hres := handImm _ vb m (ihb hb)
                      simpa [stripLowMask, UInt64.and_comm] using hres
                  | _ => exact handOther _ _ rfl (iha ha) (ihb hb)
          | shl | shr | sar | rol | ror | udiv | urem =>
              refine ⟨v, ?_, rfl⟩
              unfold stripLowMask
              simp only [SymExpr.eval, Option.bind_eq_bind, ha, hb, Option.bind_some, he]
  | _ =>
      intro v hv
      exact ⟨v, hv, rfl⟩

private theorem isNarrowMaskedBy_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {a : SymExpr} {k va : Word}
    (hnar : isNarrowMaskedBy a k = true) (ha : a.eval ρ ctx snaps = some va) :
    va &&& k = va := by
  have fromTrunc : ∀ (bw : Width), bw.truncate va = va → (bw.mask &&& k) = bw.mask → va &&& k = va := by
    intro bw htr hmk
    have hva : va &&& bw.mask = va := by simpa [X86.Width.truncate] using htr
    rw [← hva, UInt64.and_assoc, hmk, hva]
  have truncOfLe : ∀ (bw : Width) (z : Word), z.toNat < 2 ^ bw.bits → bw.truncate z = z := by
    intro bw z hlt
    apply UInt64.toNat_inj.mp
    rw [X86.Encode.truncate_nat, Nat.mod_eq_of_lt hlt]
  have truncLt : ∀ (bw : Width) (z : Word), (bw.truncate z).toNat < 2 ^ bw.bits := by
    intro bw z
    rw [X86.Encode.truncate_nat]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold isNarrowMaskedBy at hnar
  cases a with
  | load s bw ext addr =>
      cases ext with
      | zero =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hnar
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at ha
          obtain ⟨vaddr, _, hld⟩ := ha
          unfold loadWord at hld
          cases hr : (snaps s).read? bw vaddr with
          | error _ => rw [hr] at hld; cases hld
          | ok val =>
              rw [hr] at hld; cases hld
              unfold X86.Memory.read? at hr
              split at hr
              · cases hr
                apply fromTrunc bw _ hnar.2
                apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
                have hle : bw.bytes ≤ 8 := by cases bw <;> decide
                rw [X86.Memory.read, X86.Encode.truncate_bits, BitVec.getLsbD_setWidth,
                  X86.MemWord.width_bytes_bits]
                have hrb := X86.MemWord.readLittle_bit (snaps s) vaddr bw.bytes i hle
                by_cases hlt : i < 8 * bw.bytes
                · simp [hi, hlt]
                · simp [hrb, hlt]
              · cases hr
      | sign => cases hnar
  | bin o2 bw a1 a2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hnar
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at ha
      obtain ⟨v1, _, v2, _, hev⟩ := ha
      apply fromTrunc bw _ hnar.2
      have hid : ∀ z : Word, bw.truncate (bw.truncate z) = bw.truncate z := by
        intro z; simp only [X86.Width.truncate, UInt64.and_assoc, UInt64.and_self]
      cases o2 <;> simp only [BinOp.eval, Option.some.injEq] at hev <;>
        try (subst hev; exact hid _)
      · subst hev; unfold rolWord; dsimp only; split <;> exact hid _
      · subst hev; unfold rorWord; dsimp only; split <;> exact hid _
      · split at hev
        · cases hev
        · simp only [Option.some.injEq] at hev; subst hev
          apply truncOfLe
          rw [UInt64.toNat_div]
          exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (truncLt bw v1)
      · split at hev
        · cases hev
        · simp only [Option.some.injEq] at hev; subst hev
          apply truncOfLe
          rw [UInt64.toNat_mod]
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (truncLt bw v1)
  | _ => cases hnar

private theorem or_and_cover (x m k : UInt64) (h : m &&& k = k) : (x ||| m) &&& k = k := by
  apply UInt64.toBitVec_inj.mp
  have h' := congrArg UInt64.toBitVec h
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or] at h' ⊢
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have hb := congrArg (fun v => v.getLsbD i) h'
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hb ⊢
  revert hb
  cases x.toBitVec.getLsbD i <;> cases m.toBitVec.getLsbD i <;> cases k.toBitVec.getLsbD i <;> decide

theorem foldOrCover_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {e : SymExpr} {v : Word}
    (he : e.eval ρ ctx snaps = some v) : (foldOrCover e).eval ρ ctx snaps = some v := by
  unfold foldOrCover
  split
  · split
    · rename_i x m k hmk
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        BinOp.eval, X86.Encode.truncate64] at he
      obtain ⟨vo, ⟨vx, _, _, rfl, rfl⟩, _, rfl, rfl⟩ := he
      simp only [beq_iff_eq] at hmk
      rw [or_and_cover vx m k hmk]; rfl
    · exact he
  · exact he

theorem mkBinOrdered_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {o : BinOp} {w : Width}
    {a b : SymExpr} {va vb v : Word}
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb)
    (he : o.eval w va vb = some v) :
    (mkBinOrdered o w a b).eval ρ ctx snaps = some v := by
  unfold mkBinOrdered
  split
  · simp only [SymExpr.eval, Option.some.injEq] at ha hb
    subst ha hb; rw [he]; rfl
  · cases o with
    | add =>
        dsimp only
        cases w with
        | w64 =>
            simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
            exact mkAdd64_sound ha hb
        | w8 | w16 | w32 =>
            by_cases hab : (a == b) = true
            · have hab' : a = b := by simpa using hab
              subst hab'; rw [ha] at hb; cases hb
              simp only [hab, ↓reduceIte, SymExpr.eval, BinOp.eval, shiftMask, Option.bind_eq_bind,
                ha, Option.bind_some] at he ⊢
              rw [← he]; congr 1
              apply UInt64.toNat_inj.mp
              rw [X86.Encode.truncate_nat, X86.Encode.truncate_nat, UInt64.toNat_add,
                toNat_shl_word (by decide), show ((1 : Word) &&& 31).toNat = 1 from by decide,
                mod_pow2_mod_64, mod_pow2_mod_64]
              congr 1; omega
            · simp only [hab, Bool.false_eq_true, ↓reduceIte, SymExpr.eval, Option.bind_eq_bind,
                ha, hb, Option.bind_some, he]
    | sub =>
        dsimp only
        by_cases hab : (a == b) = true
        · have hab' : a = b := by simpa using hab
          subst hab'; rw [ha] at hb; cases hb
          simp only [hab, ↓reduceIte, SymExpr.eval]
          simp only [BinOp.eval, UInt64.sub_self, X86.MemWord.truncate_zero, Option.some.injEq] at he
          exact congrArg some he
        · simp only [hab, Bool.false_eq_true, ↓reduceIte]
          cases w with
          | w64 =>
              cases b with
              | imm k =>
                  simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
                  simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
                  by_cases hk : (k == 0) = true
                  · have hk0 : k = 0 := by simpa using hk
                    subst hk0; simp [ha]
                  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
                    have hadd := mkAdd64_sound ha (b := .imm (0 - k)) (vb := 0 - k) rfl
                    rw [hadd]; congr 1
                    rw [UInt64.zero_sub, ← UInt64.sub_eq_add_neg]
              | _ => rw [SymExpr.eval, Option.bind_eq_bind, ha, hb]; exact he
          | w8 | w16 | w32 =>
              rw [SymExpr.eval, Option.bind_eq_bind, ha, hb]; exact he
    | mul =>
        dsimp only; split
        · simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
          simp only [BinOp.eval, UInt64.mul_zero, X86.MemWord.truncate_zero, Option.some.injEq] at he
          exact congrArg some he
        · simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
          split
          · rename_i hw
            have hw' : w = .w64 := by simpa using hw
            subst hw'; rw [ha]
            simp only [BinOp.eval, X86.Encode.truncate64, UInt64.mul_one, Option.some.injEq] at he
            exact congrArg some he
          · rw [SymExpr.eval, Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some]; exact he
        · simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
          split
          · rename_i sh hfp
            rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some]
            rw [← isPow2_mul (findPow2_sound hfp) va, he]
          · rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some]; exact he
        · rw [SymExpr.eval, Option.bind_eq_bind, ha, hb]; exact he
    | and =>
        dsimp only; split
        · simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
          simp only [BinOp.eval, UInt64.and_zero, X86.MemWord.truncate_zero, Option.some.injEq] at he
          exact congrArg some he
        · simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
          refine foldOrCover_sound ?_
          split
          · rename_i hcond
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
            obtain ⟨rfl, hk⟩ := hcond
            rw [ha]
            simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he
            rcases hk with rfl | hnar
            · have : va &&& X86.Width.w64.mask = va := X86.Encode.truncate64 va
              rw [this] at he; exact congrArg some he
            · rw [isNarrowMaskedBy_sound hnar ha] at he; exact congrArg some he
          · split
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨rfl, rfl⟩ := hcond
              cases hm : matchRotateMasked32 a with
              | none =>
                  have hmask32 : lowMaskExp 0xffffffff = some 32 := by decide
                  obtain ⟨va', ha', hka⟩ := stripLowMask_sound hmask32 ha
                  simp only [SymExpr.eval, Option.bind_eq_bind, ha', Option.bind_some,
                    BinOp.eval, X86.Encode.truncate64] at he ⊢
                  rw [hka]; exact he
              | some xr =>
                  rcases xr with ⟨x, r⟩
                  simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he
                  rw [← he]
                  exact matchRotateMasked32_sound hm ha
            · split
              · rename_i hcond
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                obtain ⟨rfl, hsome⟩ := hcond
                obtain ⟨n, hmask⟩ := Option.isSome_iff_exists.mp hsome
                obtain ⟨va', ha', hka⟩ := stripLowMask_sound hmask ha
                simp only [SymExpr.eval, Option.bind_eq_bind, ha', Option.bind_some,
                  BinOp.eval, X86.Encode.truncate64] at he ⊢
                rw [hka]; exact he
              · split
                · simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                    Option.some.injEq, BinOp.eval, X86.Encode.truncate64] at ha he
                  obtain ⟨vx, hx, _, rfl, rfl⟩ := ha
                  rw [UInt64.and_assoc] at he
                  split
                  · rename_i h0
                    simp only [beq_iff_eq] at h0
                    rw [h0, UInt64.and_zero] at he
                    exact congrArg some he
                  · split
                    · rename_i h32
                      simp only [beq_iff_eq] at h32
                      rw [h32] at he ⊢
                      split
                      · rename_i rx r hm
                        rw [← he]
                        exact matchRotateMasked32_sound hm hx
                      · have hmask32 : lowMaskExp 0xffffffff = some 32 := by decide
                        obtain ⟨vx', hx', hkx⟩ := stripLowMask_sound hmask32 hx
                        simp only [SymExpr.eval, Option.bind_eq_bind, hx', Option.bind_some,
                          BinOp.eval, X86.Encode.truncate64]
                        rw [hkx, he]
                    · split
                      · rename_i hlow
                        obtain ⟨n, hmask⟩ := Option.isSome_iff_exists.mp hlow
                        obtain ⟨vx', hx', hkx⟩ := stripLowMask_sound hmask hx
                        simp only [SymExpr.eval, Option.bind_eq_bind, hx', Option.bind_some,
                          BinOp.eval, X86.Encode.truncate64]
                        rw [hkx, he]
                      · simp only [SymExpr.eval, Option.bind_eq_bind, hx, Option.bind_some,
                          BinOp.eval, X86.Encode.truncate64, he]
                · rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some]; exact he
        · split
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨rfl, haeq⟩ := hcond
            rw [haeq] at ha; rw [ha] at hb; cases hb; rw [haeq, ha]
            simp only [BinOp.eval, X86.Encode.truncate64, UInt64.and_self, Option.some.injEq] at he
            exact congrArg some he
          · rw [SymExpr.eval, Option.bind_eq_bind, ha, hb]; exact he
    | or =>
        dsimp only; split
        · simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
          split
          · rename_i hcond
            simp only [Bool.or_eq_true, beq_iff_eq] at hcond
            rw [ha]
            simp only [BinOp.eval, UInt64.or_zero, Option.some.injEq] at he
            rcases hcond with rfl | hnar
            · rw [X86.Encode.truncate64] at he; exact congrArg some he
            · have htr : w.truncate va = va := by
                simpa [X86.Width.truncate] using isNarrowMaskedBy_sound hnar ha
              rw [htr] at he; exact congrArg some he
          · rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some]; exact he
        · simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
          split
          · rename_i hm
            simp only [beq_iff_eq] at hm
            simp only [SymExpr.eval]
            simp only [BinOp.eval, Option.some.injEq] at he
            rw [← he]; congr 1
            apply UInt64.toBitVec_inj.mp
            apply BitVec.eq_of_getLsbD_eq
            intro i hi
            have hm_bits := congrArg UInt64.toBitVec hm
            have hm_i := congrArg (fun bv => bv.getLsbD i) hm_bits
            simp only [X86.Encode.truncate_bits, X86.Encode.mask_bits, BitVec.getLsbD_setWidth,
              BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and] at hm_i
            simp only [X86.Encode.truncate_bits, X86.Encode.mask_bits, UInt64.toBitVec_or,
              BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_allOnes, hi, decide_true,
              Bool.true_and]
            by_cases hlt : i < w.bits
            · simp only [hlt, decide_true, Bool.true_and] at hm_i ⊢
              rw [hm_i, Bool.or_true]
            · simp [hlt]
          · split
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨rfl, rfl⟩ := hcond
              split
              · split
                · rename_i hsnz
                  simp only [bne_iff_ne] at hsnz
                  simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he
                  have hev : va &&& 1 = 0 := by
                    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                      Option.some.injEq, BinOp.eval, X86.Encode.truncate64, shiftMask] at ha
                    obtain ⟨vx, _, _, rfl, rfl⟩ := ha
                    exact shl_nonzero_even vx _ hsnz
                  rw [← he, even_or_one_eq_add_one hev]
                  exact mkAdd64_sound ha rfl
                · rw [SymExpr.eval, Option.bind_eq_bind, ha]; exact he
              · rw [SymExpr.eval, Option.bind_eq_bind, ha]; exact he
            · rw [SymExpr.eval, Option.bind_eq_bind, ha]; exact he
        · split
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨rfl, haeq⟩ := hcond
            rw [haeq] at ha; rw [ha] at hb; cases hb; rw [haeq, ha]
            simp only [BinOp.eval, X86.Encode.truncate64, UInt64.or_self, Option.some.injEq] at he
            exact congrArg some he
          · cases hm : matchRotateOr w a b with
            | none => rw [SymExpr.eval, Option.bind_eq_bind, ha, hb]; exact he
            | some res =>
                rcases res with ⟨rw, x, r⟩
                simp only [BinOp.eval, Option.some.injEq] at he
                rw [← he]
                exact matchRotateOr_sound hm ha hb
    | xor =>
        dsimp only; split
        · rename_i hab
          have hab' : a = b := by simpa using hab
          subst hab'; rw [ha] at hb; cases hb
          simp only [SymExpr.eval]
          simp only [BinOp.eval, UInt64.xor_self, X86.MemWord.truncate_zero, Option.some.injEq] at he
          exact congrArg some he
        · split
          · simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
            split
            · rename_i hcond
              simp only [Bool.or_eq_true, beq_iff_eq] at hcond
              rw [ha]
              simp only [BinOp.eval, UInt64.xor_zero, Option.some.injEq] at he
              rcases hcond with rfl | hnar
              · rw [X86.Encode.truncate64] at he; exact congrArg some he
              · have htr : w.truncate va = va := by
                  simpa [X86.Width.truncate] using isNarrowMaskedBy_sound hnar ha
                rw [htr] at he; exact congrArg some he
            · rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some]; exact he
          · rw [SymExpr.eval, Option.bind_eq_bind, ha, hb]; exact he
    | shl =>
        dsimp only; split
        · simp only [SymExpr.eval, Option.some.injEq] at ha; subst ha
          simp only [BinOp.eval, UInt64.zero_shiftLeft, X86.MemWord.truncate_zero, Option.some.injEq] at he
          exact congrArg some he
        · rename_i _ _ k _ _
          simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
          split
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨rfl, hk0⟩ := hcond
            rw [ha]
            simp only [BinOp.eval, X86.Encode.truncate64, hk0, UInt64.shiftLeft_zero, Option.some.injEq] at he
            exact congrArg some he
          · split
            · rename_i _ _ x c _ _ _
              split
              · rename_i hs3
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.some.injEq, BinOp.eval, X86.Encode.truncate64] at ha he
                obtain ⟨vx, hvx, _, rfl, rfl⟩ := ha
                have hsh : (SymExpr.bin .shl .w64 x (.imm (k &&& shiftMask .w64))).eval ρ ctx snaps =
                    some (vx <<< (k &&& shiftMask .w64)) := by
                  simp only [SymExpr.eval, Option.bind_eq_bind, hvx, Option.bind_some, BinOp.eval,
                    X86.Encode.truncate64, shiftMask_idem]
                have hsum := mkAdd64_sound hsh (b := .imm (c <<< (k &&& shiftMask .w64))) rfl
                have hdist : (vx + c) <<< (k &&& shiftMask .w64) =
                    (vx <<< (k &&& shiftMask .w64)) + (c <<< (k &&& shiftMask .w64)) := by
                  have hlt : (k &&& shiftMask .w64).toNat < 64 := masked_lt .w64 k
                  apply UInt64.toNat_inj.mp
                  rw [toNat_shl_word hlt, UInt64.toNat_add, UInt64.toNat_add,
                    toNat_shl_word hlt, toNat_shl_word hlt]
                  rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod_mod, Nat.mod_add_mod]
                rw [hdist] at he; rw [← he]; exact hsum
              · rw [SymExpr.eval, Option.bind_eq_bind, ha]
                simpa only [SymExpr.eval, Option.bind_some, BinOp.eval, shiftMask_idem] using he
            · rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some, BinOp.eval, shiftMask_idem]
              exact he
        · rw [SymExpr.eval, Option.bind_eq_bind, ha, hb]; exact he
    | shr =>
        dsimp only; split
        · simp only [SymExpr.eval, Option.some.injEq] at ha; subst ha
          simp only [BinOp.eval, X86.MemWord.truncate_zero, UInt64.zero_shiftRight, Option.some.injEq] at he
          exact congrArg some he
        · simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
          split
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨rfl, hk0⟩ := hcond
            rw [ha]
            simp only [BinOp.eval, X86.Encode.truncate64, hk0, UInt64.shiftRight_zero, Option.some.injEq] at he
            exact congrArg some he
          · split
            · split
              · rename_i hlt
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.some.injEq, BinOp.eval, X86.Encode.truncate64] at ha he
                obtain ⟨vx, hx, _, rfl, rfl⟩ := ha
                simp only [SymExpr.eval, Option.bind_eq_bind, hx, Option.bind_some,
                  BinOp.eval, X86.Encode.truncate64, shiftMask_idem]
                congr 1
                rw [← he]
                symm
                have hcancel : ∀ (vx m k : Word),
                    m.toNat < 2 ^ (k &&& shiftMask .w64).toNat →
                    (vx ||| m) >>> (k &&& shiftMask .w64) = vx >>> (k &&& shiftMask .w64) := by
                  intro vx' m' k' hlt'
                  have hs : (k' &&& shiftMask .w64).toNat < 64 := masked_lt .w64 k'
                  apply UInt64.toBitVec_inj.mp
                  apply BitVec.eq_of_getLsbD_eq
                  intro i hi
                  have hsbv : ((k' &&& shiftMask .w64).toBitVec % 64).toNat = (k' &&& shiftMask .w64).toNat := by
                    simp only [BitVec.toNat_umod, UInt64.toNat_toBitVec]
                    rw [show (64 : BitVec 64).toNat = 64 by decide, Nat.mod_eq_of_lt hs]
                  simp only [UInt64.toBitVec_shiftRight, UInt64.toBitVec_or, BitVec.ushiftRight_eq',
                    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, hsbv]
                  have hm0 : m'.toBitVec.getLsbD ((k' &&& shiftMask .w64).toNat + i) = false := by
                    show Nat.testBit m'.toNat ((k' &&& shiftMask .w64).toNat + i) = false
                    rw [Nat.testBit_eq_decide_div_mod_eq,
                      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt' (Nat.pow_le_pow_right (by omega) (by omega)))]
                    rfl
                  rw [hm0]; simp
                exact hcancel vx _ _ hlt
              · rw [SymExpr.eval]; rw [ha]; simp only [Option.bind_eq_bind, Option.bind_some, SymExpr.eval, BinOp.eval, shiftMask_idem]; exact he
            · rw [SymExpr.eval]; rw [ha]; simp only [Option.bind_eq_bind, Option.bind_some, SymExpr.eval, BinOp.eval, shiftMask_idem]; exact he
        · rw [SymExpr.eval, Option.bind_eq_bind, ha, hb]; exact he
    | sar =>
        dsimp only; split
        · simp only [SymExpr.eval, Option.some.injEq] at ha; subst ha
          simp only [BinOp.eval, Option.some.injEq] at he
          simp only [SymExpr.eval]
          rw [← he]; congr 1
          have hsext0 : sext w 0 = 0 := by cases w <;> decide
          have hsar0 : sarWord w 0 (vb &&& shiftMask w) = 0 := by
            simp only [sarWord, hsext0]
            have h0 : ((0 : Word).toInt64 >>> (vb &&& shiftMask w).toInt64).toUInt64 = 0 := by
              apply UInt64.toBitVec_inj.mp
              simp only [Int64.toBitVec_toUInt64, Int64.toBitVec_shiftRight, UInt64.toBitVec_zero]
              apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
            rw [h0, X86.MemWord.truncate_zero]
          exact hsar0.symm
        · simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
          split
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨rfl, hk0⟩ := hcond
            rw [ha]
            simp only [BinOp.eval, sarWord, sext, X86.Encode.truncate64, hk0, Option.some.injEq] at he
            have hsr0 : (va.toInt64 >>> (0 : Word).toInt64).toUInt64 = va := by
              apply UInt64.toBitVec_inj.mp; simp
            rw [hsr0] at he; exact congrArg some he
          · rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some, BinOp.eval, shiftMask_idem]
            exact he
        · rw [SymExpr.eval, Option.bind_eq_bind, ha, hb]; exact he
    | rol =>
        dsimp only; split
        · simp only [SymExpr.eval, Option.some.injEq] at ha; subst ha
          simp only [BinOp.eval, rolWord_zero_val, Option.some.injEq] at he
          exact congrArg some he
        · simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
          split
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨rfl, hk0⟩ := hcond
            rw [ha]
            simp only [BinOp.eval, hk0, rolWord_zero_count, X86.Encode.truncate64, Option.some.injEq] at he
            exact congrArg some he
          · rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some, BinOp.eval, shiftMask_idem]
            exact he
        · rw [SymExpr.eval, Option.bind_eq_bind, ha, hb]; exact he
    | ror =>
        dsimp only; split
        · simp only [SymExpr.eval, Option.some.injEq] at ha; subst ha
          simp only [BinOp.eval, rorWord_zero_val, Option.some.injEq] at he
          exact congrArg some he
        · simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
          split
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨rfl, hk0⟩ := hcond
            rw [ha]
            simp only [BinOp.eval, hk0, rorWord_zero_count, X86.Encode.truncate64, Option.some.injEq] at he
            exact congrArg some he
          · rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some, BinOp.eval, shiftMask_idem]
            exact he
        · rw [SymExpr.eval, Option.bind_eq_bind, ha, hb]; exact he
    | udiv =>
        dsimp only
        cases b with
        | imm k =>
            simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
            by_cases hd1 : (w.truncate k == 1) = true
            · have hd1' : w.truncate k = 1 := by simpa using hd1
              simp only [hd1, ↓reduceIte]
              simp only [BinOp.eval, hd1'] at he
              have hne : ((1 : Word) == 0) = false := by decide
              simp only [hne, Bool.false_eq_true, ↓reduceIte, UInt64.div_one, Option.some.injEq] at he
              by_cases hw : w = .w64
              · subst hw
                simp only [beq_self_eq_true, ↓reduceIte, ha]
                rw [X86.Encode.truncate64] at he; exact congrArg some he
              · have hwf : (w == .w64) = false := beq_false_of_ne hw
                simp only [hwf, Bool.false_eq_true, ↓reduceIte]
                rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some,
                  BinOp.eval, Option.some.injEq]
                rw [← he]; exact X86.Encode.truncate_truncate w va
            · simp only [hd1, Bool.false_eq_true, ↓reduceIte]
              cases hfp : findPow2 w k with
              | none => rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some]; exact he
              | some sh =>
                  rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some]
                  rw [← isPow2_udiv (findPow2_sound hfp) va, he]
        | _ => rw [SymExpr.eval, Option.bind_eq_bind, ha, hb]; exact he
    | urem =>
        dsimp only
        cases b with
        | imm k =>
            simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
            by_cases hd1 : (w.truncate k == 1) = true
            · have hd1' : w.truncate k = 1 := by simpa using hd1
              simp only [hd1, ↓reduceIte, SymExpr.eval]
              simp only [BinOp.eval, hd1'] at he
              have hne : ((1 : Word) == 0) = false := by decide
              simp only [hne, Bool.false_eq_true, ↓reduceIte, UInt64.mod_one, Option.some.injEq] at he
              exact congrArg some he
            · simp only [hd1, Bool.false_eq_true, ↓reduceIte]
              cases hfp : findPow2 w k with
              | none => rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some]; exact he
              | some sh =>
                  rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some]
                  rw [← isPow2_urem (findPow2_sound hfp) va, he]
        | _ => rw [SymExpr.eval, Option.bind_eq_bind, ha, hb]; exact he

theorem mkBin_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {o : BinOp} {w : Width}
    {a b : SymExpr} {va vb v : Word}
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb)
    (he : o.eval w va vb = some v) :
    (mkBin o w a b).eval ρ ctx snaps = some v := by
  unfold mkBin
  split
  · rename_i hsw
    simp only [Bool.and_eq_true] at hsw
    exact mkBinOrdered_sound hb ha (by rw [binOpIsComm_eval hsw.1]; exact he)
  · exact mkBinOrdered_sound ha hb he

theorem condStatic_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {c : Cond} {w : Width}
    {a b : SymExpr} {va vb : Word} {r : Bool}
    (hs : condStatic c w a b = some r)
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb) :
    c.holds w va vb = r := by
  unfold condStatic at hs
  split at hs
  · simp only [SymExpr.eval, Option.some.injEq] at ha hb hs
    subst ha hb hs; rfl
  · split at hs
    · rename_i hab
      have hab' : a = b := by simpa using hab
      subst hab'; rw [ha] at hb; cases hb
      exact condReflVal_sound hs w va
    · cases hs

theorem unwrapSelectCond_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {c c' : Cond} {w w' : Width} {a b a' b' : SymExpr} {va vb : Word}
    (hu : unwrapSelectCond c w a b = some (c', w', a', b'))
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb) :
    ∃ va' vb', a'.eval ρ ctx snaps = some va' ∧ b'.eval ρ ctx snaps = some vb' ∧
      c'.holds w' va' vb' = c.holds w va vb := by
  unfold unwrapSelectCond at hu
  split at hu
  · cases hu
  · rename_i hok
    simp only [Bool.and_eq_true, bne_iff_ne, not_and, Classical.not_not] at hok
    have hce : c = .eq ∨ c = .ne := by
      by_cases h1 : c = .eq
      · exact .inl h1
      · exact .inr (hok h1)
    have hcheck : ∀ (e : SymExpr) (ve k : Word),
        e.eval ρ ctx snaps = some ve →
        (match e with
         | .select sc sw sa sb (.imm kt) (.imm kf) =>
             if w == .w64 && kt == k && kf != k then
               some (if c == .eq then sc else condNegate sc, sw, sa, sb)
             else if w == .w64 && kf == k && kt != k then
               some (if c == .eq then condNegate sc else sc, sw, sa, sb)
             else none
         | .test sc sw sa sb =>
             if w == .w64 && k == 1 then
               some (if c == .eq then sc else condNegate sc, sw, sa, sb)
             else if w == .w64 && k == 0 then
               some (if c == .eq then condNegate sc else sc, sw, sa, sb)
             else none
         | .bin .and bw sa sb =>
             if k == 0 && (w == .w64 || w == bw) then
               some (if c == .eq then .tz else .tnz, bw, sa, sb)
             else none
         | _ => none) = some (c', w', a', b') →
        ∃ va' vb', a'.eval ρ ctx snaps = some va' ∧ b'.eval ρ ctx snaps = some vb' ∧
          c'.holds w' va' vb' = c.holds w ve k := by
      intro e ve k he hck
      cases e with
      | select sc sw sa sb et ef =>
          cases et <;> cases ef <;> try cases hck
          rename_i kt kf
          dsimp only at hck
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
          obtain ⟨vsa, hsa, vsb, hsb, _, rfl, _, rfl, rfl⟩ := he
          split at hck
          · rename_i h1
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
            obtain ⟨⟨rfl, rfl⟩, hne⟩ := h1; cases hck
            refine ⟨vsa, vsb, hsa, hsb, ?_⟩
            rcases hce with rfl | rfl
            · have heq : (Cond.eq == Cond.eq) = true := rfl
              simp only [heq, ↓reduceIte]
              cases sc.holds w' vsa vsb <;>
                simp [Cond.holds, X86.Encode.truncate64, beq_false_of_ne hne]
            · have hne' : (Cond.ne == Cond.eq) = false := rfl
              simp only [hne', Bool.false_eq_true, ↓reduceIte, condNegate_holds]
              cases sc.holds w' vsa vsb <;>
                simp [Cond.holds, X86.Encode.truncate64, hne]
          · split at hck
            · rename_i h2
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2
              obtain ⟨⟨rfl, rfl⟩, hne⟩ := h2; cases hck
              refine ⟨vsa, vsb, hsa, hsb, ?_⟩
              rcases hce with rfl | rfl
              · have heq : (Cond.eq == Cond.eq) = true := rfl
                simp only [heq, ↓reduceIte, condNegate_holds]
                cases sc.holds w' vsa vsb <;>
                  simp [Cond.holds, X86.Encode.truncate64, beq_false_of_ne hne]
              · have hne' : (Cond.ne == Cond.eq) = false := rfl
                simp only [hne', Bool.false_eq_true, ↓reduceIte]
                cases sc.holds w' vsa vsb <;>
                  simp [Cond.holds, X86.Encode.truncate64, hne]
            · cases hck
      | test sc sw sa sb =>
          dsimp only at hck
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
          obtain ⟨vsa, hsa, vsb, hsb, rfl⟩ := he
          split at hck
          · rename_i hk1
            simp only [Bool.and_eq_true, beq_iff_eq] at hk1
            obtain ⟨rfl, rfl⟩ := hk1; cases hck
            refine ⟨vsa, vsb, hsa, hsb, ?_⟩
            rcases hce with rfl | rfl
            · have heq : (Cond.eq == Cond.eq) = true := rfl
              simp only [heq, ↓reduceIte]
              cases sc.holds w' vsa vsb <;>
                simp [Cond.holds, X86.Encode.truncate64]
            · have hne' : (Cond.ne == Cond.eq) = false := rfl
              simp only [hne', Bool.false_eq_true, ↓reduceIte, condNegate_holds]
              cases sc.holds w' vsa vsb <;>
                simp [Cond.holds, X86.Encode.truncate64]
          · split at hck
            · rename_i hk0
              simp only [Bool.and_eq_true, beq_iff_eq] at hk0
              obtain ⟨rfl, rfl⟩ := hk0; cases hck
              refine ⟨vsa, vsb, hsa, hsb, ?_⟩
              rcases hce with rfl | rfl
              · have heq : (Cond.eq == Cond.eq) = true := rfl
                simp only [heq, ↓reduceIte, condNegate_holds]
                cases sc.holds w' vsa vsb <;>
                  simp [Cond.holds, X86.Encode.truncate64]
              · have hne' : (Cond.ne == Cond.eq) = false := rfl
                simp only [hne', Bool.false_eq_true, ↓reduceIte]
                cases sc.holds w' vsa vsb <;>
                  simp [Cond.holds, X86.Encode.truncate64]
            · cases hck
      | bin o bw sa sb =>
          cases o <;> try cases hck
          dsimp only at hck
          split at hck
          · rename_i hk0
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hk0
            obtain ⟨rfl, hw⟩ := hk0; cases hck
            simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
              BinOp.eval, Option.some.injEq] at he
            obtain ⟨vsa, hsa, vsb, hsb, rfl⟩ := he
            refine ⟨vsa, vsb, hsa, hsb, ?_⟩
            have htr : w.truncate (w'.truncate (vsa &&& vsb)) = w'.truncate (vsa &&& vsb) := by
              rcases hw with rfl | rfl
              · exact X86.Encode.truncate64 _
              · exact X86.Encode.truncate_truncate _ _
            rcases hce with rfl | rfl
            · simp [Cond.holds, htr, X86.MemWord.truncate_zero]
            · simp [Cond.holds, htr, X86.MemWord.truncate_zero]
          · cases hck
      | _ => cases hck
    dsimp only at hu
    cases b with
    | imm k =>
        simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
        exact hcheck a va k ha hu
    | _ =>
        cases a with
        | imm k =>
            simp only [SymExpr.eval, Option.some.injEq] at ha; subst ha
            have hsw : c.holds w k vb = c.holds w vb k := by
              rcases hce with rfl | rfl
              · rw [← condSwap_holds]; rfl
              · rw [← condSwap_holds]; rfl
            rw [hsw]
            exact hcheck _ vb k hb hu
        | _ => cases hu

/-- Normalization preserves evaluation whenever the input expression succeeds. -/
theorem SymExpr.norm_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} :
    ∀ {e : SymExpr} {v : Word}, e.eval ρ ctx snaps = some v → e.norm.eval ρ ctx snaps = some v
  | .reg _, _, h => h
  | .imm _, _, h => h
  | .ctx, _, h => h
  | .bin o w a b, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, he⟩ := h
      exact mkBin_sound (norm_sound ha) (norm_sound hb) he
  | .select c w a b t f, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, vt, ht, vf, hf, rfl⟩ := h
      have ha' := norm_sound ha; have hb' := norm_sound hb
      have ht' := norm_sound ht; have hf' := norm_sound hf
      simp only [SymExpr.norm]
      have hcond : ∀ (c1 : Cond) (w1 : Width) (a1 b1 : SymExpr) (va1 vb1 : Word),
          a1.eval ρ ctx snaps = some va1 → b1.eval ρ ctx snaps = some vb1 →
          c1.holds w1 va1 vb1 = c.holds w va vb →
          (let (c', a', b') := if SymExpr.cmp b1 a1 == Ordering.lt then (condSwap c1, b1, a1) else (c1, a1, b1)
           if t.norm == f.norm then t.norm
           else match condStatic c' w1 a' b' with
           | some true => t.norm
           | some false => f.norm
           | none => .select c' w1 a' b' t.norm f.norm).eval ρ ctx snaps =
          some (if c.holds w va vb then vt else vf) := by
        intro c1 w1 a1 b1 va1 vb1 ha1 hb1 hce
        have hcore : ∀ (c2 : Cond) (a2 b2 : SymExpr) (va2 vb2 : Word),
            a2.eval ρ ctx snaps = some va2 → b2.eval ρ ctx snaps = some vb2 →
            c2.holds w1 va2 vb2 = c.holds w va vb →
            (if t.norm == f.norm then t.norm
             else match condStatic c2 w1 a2 b2 with
             | some true => t.norm
             | some false => f.norm
             | none => .select c2 w1 a2 b2 t.norm f.norm).eval ρ ctx snaps =
            some (if c.holds w va vb then vt else vf) := by
          intro c2 a2 b2 va2 vb2 ha2 hb2 hce2
          by_cases htf : (t.norm == f.norm) = true
          · have htf' : t.norm = f.norm := by simpa using htf
            rw [htf'] at ht'; rw [ht'] at hf'; cases hf'
            simp only [htf', beq_self_eq_true, ↓reduceIte, ite_self, ht']
          · simp only [htf, Bool.false_eq_true, ↓reduceIte]
            cases hst : condStatic c2 w1 a2 b2 with
            | none =>
                rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha2, hb2, ht', hf', Option.bind_some, hce2]
            | some r =>
                have hr := condStatic_sound hst ha2 hb2
                rw [hce2] at hr
                cases r <;> simp [hr, ht', hf']
        dsimp only
        by_cases hcmp : (SymExpr.cmp b1 a1 == Ordering.lt) = true
        · simp only [hcmp, ↓reduceIte]
          exact hcore (condSwap c1) b1 a1 vb1 va1 hb1 ha1 ((condSwap_holds c1 w1 va1 vb1).trans hce)
        · simp only [hcmp]
          exact hcore c1 a1 b1 va1 vb1 ha1 hb1 hce
      cases hu : unwrapSelectCond c w a.norm b.norm with
      | none => exact hcond c w a.norm b.norm va vb ha' hb' rfl
      | some res =>
          rcases res with ⟨c0, w0, a1, b1⟩
          obtain ⟨va1, vb1, ha1, hb1, heq⟩ := unwrapSelectCond_sound hu ha' hb'
          exact hcond c0 w0 a1 b1 va1 vb1 ha1 hb1 heq
  | .test c w a b, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      have ha' := norm_sound ha; have hb' := norm_sound hb
      simp only [SymExpr.norm]
      have hcond : ∀ (c1 : Cond) (w1 : Width) (a1 b1 : SymExpr) (va1 vb1 : Word),
          a1.eval ρ ctx snaps = some va1 → b1.eval ρ ctx snaps = some vb1 →
          c1.holds w1 va1 vb1 = c.holds w va vb →
          (let (c', a', b') := if SymExpr.cmp b1 a1 == Ordering.lt then (condSwap c1, b1, a1) else (c1, a1, b1)
           match condStatic c' w1 a' b' with
           | some true => SymExpr.imm 1
           | some false => SymExpr.imm 0
           | none => .test c' w1 a' b').eval ρ ctx snaps =
          some (if c.holds w va vb then 1 else 0) := by
        intro c1 w1 a1 b1 va1 vb1 ha1 hb1 hce
        have hcore : ∀ (c2 : Cond) (a2 b2 : SymExpr) (va2 vb2 : Word),
            a2.eval ρ ctx snaps = some va2 → b2.eval ρ ctx snaps = some vb2 →
            c2.holds w1 va2 vb2 = c.holds w va vb →
            (match condStatic c2 w1 a2 b2 with
             | some true => SymExpr.imm 1
             | some false => SymExpr.imm 0
             | none => .test c2 w1 a2 b2).eval ρ ctx snaps =
            some (if c.holds w va vb then 1 else 0) := by
          intro c2 a2 b2 va2 vb2 ha2 hb2 hce2
          cases hst : condStatic c2 w1 a2 b2 with
          | none => rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha2, hb2, Option.bind_some, hce2]
          | some r =>
              have hr := condStatic_sound hst ha2 hb2
              rw [hce2] at hr
              cases r <;> simp [hr, SymExpr.eval]
        dsimp only
        by_cases hcmp : (SymExpr.cmp b1 a1 == Ordering.lt) = true
        · simp only [hcmp, ↓reduceIte]
          exact hcore (condSwap c1) b1 a1 vb1 va1 hb1 ha1 ((condSwap_holds c1 w1 va1 vb1).trans hce)
        · simp only [hcmp]
          exact hcore c1 a1 b1 va1 vb1 ha1 hb1 hce
      cases hu : unwrapSelectCond c w a.norm b.norm with
      | none => exact hcond c w a.norm b.norm va vb ha' hb' rfl
      | some res =>
          rcases res with ⟨c0, w0, a1, b1⟩
          obtain ⟨va1, vb1, ha1, hb1, heq⟩ := unwrapSelectCond_sound hu ha' hb'
          exact hcond c0 w0 a1 b1 va1 vb1 ha1 hb1 heq
  | .bsr64 a, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, hres⟩ := h
      have ha' := norm_sound ha
      simp only [SymExpr.norm]
      cases hna : a.norm with
      | imm k =>
          rw [hna] at ha'; simp only [SymExpr.eval, Option.some.injEq] at ha'; subst k
          split at hres
          · cases hres
          · rename_i hnz
            have hnz' : (va == 0) = false := Bool.eq_false_iff.mpr hnz
            simp only [hnz', Bool.false_eq_true, ↓reduceIte, SymExpr.eval]
            exact hres
      | _ =>
          rw [hna] at ha'
          rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha', Option.bind_some]
          exact hres
  | .mulHi a b, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      have ha' := norm_sound ha; have hb' := norm_sound hb
      simp only [SymExpr.norm]
      have hmain : ∀ (a1 b1 : SymExpr) (va1 vb1 : Word),
          a1.eval ρ ctx snaps = some va1 → b1.eval ρ ctx snaps = some vb1 →
          va1.toNat * vb1.toNat = va.toNat * vb.toNat →
          (match a1, b1 with
           | .imm xa, .imm xb => SymExpr.imm (UInt64.ofNat ((xa.toNat * xb.toNat) / 2 ^ 64))
           | _, .imm 0 => .imm 0
           | _, .imm 1 => .imm 0
           | _, _ => .mulHi a1 b1).eval ρ ctx snaps =
          some (UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64)) := by
        intro a1 b1 va1 vb1 ha1 hb1 hmul
        split
        · simp only [SymExpr.eval, Option.some.injEq] at ha1 hb1 ⊢; subst ha1 hb1; rw [hmul]
        · simp only [SymExpr.eval, Option.some.injEq] at hb1 ⊢; subst hb1
          rw [← hmul]; simp
        · simp only [SymExpr.eval, Option.some.injEq] at hb1 ⊢; subst hb1
          rw [← hmul, show (1 : Word).toNat = 1 from rfl, Nat.mul_one,
            Nat.div_eq_of_lt va1.toNat_lt_size]; rfl
        · rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha1, hb1, Option.bind_some, hmul]
      by_cases hcmp : (b.norm.cmp a.norm == .lt) = true
      · simp only [hcmp, ↓reduceIte]
        exact hmain b.norm a.norm vb va hb' ha' (Nat.mul_comm _ _)
      · simp only [hcmp]
        exact hmain a.norm b.norm va vb ha' hb' rfl
  | .divQ hi lo d, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨vhi, hhi, vlo, hlo, vd, hd, hres⟩ := h
      have hhi' := norm_sound hhi; have hlo' := norm_sound hlo; have hd' := norm_sound hd
      simp only [SymExpr.norm]
      split
      · rename_i _ _ _ vhi' vlo' vd' heq1 heq2 heq3
        rw [heq1] at hhi'; rw [heq2] at hlo'; rw [heq3] at hd'
        simp only [SymExpr.eval, Option.some.injEq] at hhi' hlo' hd'
        subst vhi' vlo' vd'
        split at hres
        · cases hres
        · rename_i hok
          have hok' : (vd.toNat == 0 || decide (vd.toNat ≤ vhi.toNat)) = false := Bool.eq_false_iff.mpr hok
          simp only [hok', Bool.false_eq_true, ↓reduceIte, SymExpr.eval]; exact hres
      · rw [SymExpr.eval]; simp only [Option.bind_eq_bind, hhi', hlo', hd', Option.bind_some]; exact hres
  | .divR hi lo d, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨vhi, hhi, vlo, hlo, vd, hd, hres⟩ := h
      have hhi' := norm_sound hhi; have hlo' := norm_sound hlo; have hd' := norm_sound hd
      simp only [SymExpr.norm]
      split
      · rename_i _ _ _ vhi' vlo' vd' heq1 heq2 heq3
        rw [heq1] at hhi'; rw [heq2] at hlo'; rw [heq3] at hd'
        simp only [SymExpr.eval, Option.some.injEq] at hhi' hlo' hd'
        subst vhi' vlo' vd'
        split at hres
        · cases hres
        · rename_i hok
          have hok' : (vd.toNat == 0 || decide (vd.toNat ≤ vhi.toNat)) = false := Bool.eq_false_iff.mpr hok
          simp only [hok', Bool.false_eq_true, ↓reduceIte, SymExpr.eval]; exact hres
      · rw [SymExpr.eval]; simp only [Option.bind_eq_bind, hhi', hlo', hd', Option.bind_some]; exact hres
  | .addCLo a b c, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, vc, hc, rfl⟩ := h
      have ha' := norm_sound ha; have hb' := norm_sound hb; have hc' := norm_sound hc
      simp only [SymExpr.norm]
      split
      · rename_i _ _ _ va' vb' vc' heq1 heq2 heq3
        rw [heq1] at ha'; rw [heq2] at hb'; rw [heq3] at hc'
        simp only [SymExpr.eval, Option.some.injEq] at ha' hb' hc' ⊢; subst ha' hb' hc'; rfl
      · rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha', hb', hc', Option.bind_some]
  | .addCHi a b c, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, vc, hc, rfl⟩ := h
      have ha' := norm_sound ha; have hb' := norm_sound hb; have hc' := norm_sound hc
      simp only [SymExpr.norm]
      split
      · rename_i _ _ _ va' vb' vc' heq1 heq2 heq3
        rw [heq1] at ha'; rw [heq2] at hb'; rw [heq3] at hc'
        simp only [SymExpr.eval, Option.some.injEq] at ha' hb' hc' ⊢; subst ha' hb' hc'; rfl
      · rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha', hb', hc', Option.bind_some]
  | .subBLo a b c, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, vc, hc, rfl⟩ := h
      have ha' := norm_sound ha; have hb' := norm_sound hb; have hc' := norm_sound hc
      simp only [SymExpr.norm]
      split
      · rename_i _ _ _ va' vb' vc' heq1 heq2 heq3
        rw [heq1] at ha'; rw [heq2] at hb'; rw [heq3] at hc'
        simp only [SymExpr.eval, Option.some.injEq] at ha' hb' hc' ⊢; subst ha' hb' hc'; rfl
      · rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha', hb', hc', Option.bind_some]
  | .subBHi a b c, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, vc, hc, rfl⟩ := h
      have ha' := norm_sound ha; have hb' := norm_sound hb; have hc' := norm_sound hc
      simp only [SymExpr.norm]
      split
      · rename_i _ _ _ va' vb' vc' heq1 heq2 heq3
        rw [heq1] at ha'; rw [heq2] at hb'; rw [heq3] at hc'
        simp only [SymExpr.eval, Option.some.injEq] at ha' hb' hc' ⊢; subst ha' hb' hc'; rfl
      · rw [SymExpr.eval]; simp only [Option.bind_eq_bind, ha', hb', hc', Option.bind_some]
  | .load snap w e addr, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, hld⟩ := h
      simp only [SymExpr.norm, SymExpr.eval, Option.bind_eq_bind, norm_sound ha, Option.bind_some, hld]

/-! ## `exprEquiv` soundness -/

private theorem matchMulHiConst_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {a e : SymExpr} {m va v : Word}
    (hm : matchMulHiConst a e = some m)
    (ha : a.eval ρ ctx snaps = some va)
    (he : e.eval ρ ctx snaps = some v) :
    v = UInt64.ofNat ((va.toNat * m.toNat) / 2 ^ 64) := by
  unfold matchMulHiConst at hm
  split at hm
  · rename_i x m'
    by_cases hxa : (x == a) = true
    · have hxa' : x = a := by simpa using hxa
      subst hxa'; simp only [hxa, ↓reduceIte, Option.some.injEq] at hm; subst hm
      rw [SymExpr.eval] at he; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some, Option.some.injEq] at he
      exact he.symm
    · simp [hxa] at hm
  · rename_i m' x _
    by_cases hxa : (x == a) = true
    · have hxa' : x = a := by simpa using hxa
      subst hxa'; simp only [hxa, ↓reduceIte, Option.some.injEq] at hm; subst hm
      rw [SymExpr.eval] at he; simp only [Option.bind_eq_bind, ha, SymExpr.eval, Option.bind_some, Option.some.injEq] at he
      rw [Nat.mul_comm] at he; exact he.symm
    · simp [hxa] at hm
  · cases hm

private theorem matchAddShiftCore_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {a core : SymExpr} {m' va v : Word}
    (hm : matchAddShiftCore a core = some m')
    (ha : a.eval ρ ctx snaps = some va)
    (hc : core.eval ρ ctx snaps = some v) :
    let hi : Word := UInt64.ofNat ((va.toNat * m'.toNat) / 2 ^ 64)
    v = ((va - hi) >>> (1 &&& 63)) + hi := by
  have hcheck : ∀ (t hi : SymExpr) (vt vhi : Word),
      t.eval ρ ctx snaps = some vt → hi.eval ρ ctx snaps = some vhi →
      (match matchMulHiConst a hi with
       | none => none
       | some m'' =>
           match t with
           | .bin .shr .w64 (.bin .sub .w64 a1 hi1) (.imm 1) =>
               if a1 == a && hi1 == hi then some m'' else none
           | _ => none) = some m' →
      vhi = UInt64.ofNat ((va.toNat * m'.toNat) / 2 ^ 64) ∧ vt = (va - vhi) >>> (1 &&& 63) := by
    intro t hi vt vhi ht hhi hck
    cases hmh : matchMulHiConst a hi with
    | none => rw [hmh] at hck; cases hck
    | some m'' =>
        rw [hmh] at hck
        dsimp only at hck
        split at hck
        · rename_i a1 hi1
          by_cases hboth : (a1 == a && hi1 == hi) = true
          · simp only [hboth, ↓reduceIte, Option.some.injEq] at hck; subst hck
            simp only [Bool.and_eq_true, beq_iff_eq] at hboth
            obtain ⟨ha1, hhi1⟩ := hboth
            have hvhi := matchMulHiConst_sound hmh ha hhi
            rw [ha1, hhi1] at ht
            rw [SymExpr.eval] at ht
            simp only [Option.bind_eq_bind, SymExpr.eval, BinOp.eval, X86.Encode.truncate64, shiftMask,
              ha, hhi, Option.bind_some, Option.some.injEq] at ht
            exact ⟨hvhi, ht.symm⟩
          · simp [hboth] at hck
        · cases hck
  unfold matchAddShiftCore at hm
  split at hm
  · rename_i lhs rhs
    rw [SymExpr.eval] at hc
    simp only [BinOp.eval, X86.Encode.truncate64, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at hc
    obtain ⟨vl, hl, vr, hr, rfl⟩ := hc
    dsimp only at hm
    split at hm
    · rename_i m1 hm1; cases hm
      obtain ⟨hvr, hvl⟩ := hcheck lhs rhs vl vr hl hr hm1
      rw [hvl, hvr]
    · obtain ⟨hvl, hvr⟩ := hcheck rhs lhs vr vl hr hl hm
      rw [hvr, hvl, UInt64.add_comm]
  · cases hm

theorem checkDivMagicExpr_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {w : Width} {a e2 : SymExpr} {d va v2 : Word}
    (hck : checkDivMagicExpr w a d e2 = true)
    (ha : a.eval ρ ctx snaps = some va)
    (he2 : e2.eval ρ ctx snaps = some v2)
    (hd : w.truncate d ≠ 0) :
    v2 = w.truncate va / w.truncate d := by
  unfold checkDivMagicExpr at hck
  by_cases heq : (e2 == mkBin .udiv w a (.imm d)) = true
  · have heq' : e2 = mkBin .udiv w a (.imm d) := by simpa using heq
    subst heq'
    have hdiv : BinOp.eval .udiv w va d = some (w.truncate va / w.truncate d) := by
      simp [BinOp.eval, beq_false_of_ne hd]
    have hm := mkBin_sound ha (b := .imm d) (vb := d) rfl hdiv
    rw [hm] at he2; cases he2; rfl
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hck
    cases w with
    | w8 | w16 => cases hck
    | w64 =>
        simp only [X86.Encode.truncate64] at hd ⊢
        dsimp only at hck
        split at hck
        · rename_i hi sh
          have hadd : (match matchAddShiftCore a hi with
              | some m' => checkMagicAddShift d m' (sh.toNat + 1)
              | none => false) = true → v2 = va / d := by
            intro hck'
            cases hmc : matchAddShiftCore a hi with
            | none => rw [hmc] at hck'; cases hck'
            | some m' =>
                rw [hmc] at hck'
                rw [SymExpr.eval] at he2
                simp only [BinOp.eval, X86.Encode.truncate64, shiftMask, Option.bind_eq_bind,
                  Option.bind_eq_some_iff, Option.some.injEq] at he2
                obtain ⟨vc, hc, vsh, hvsh, rfl⟩ := he2
                simp only [SymExpr.eval, Option.some.injEq] at hvsh; subst hvsh
                have hvc := matchAddShiftCore_sound hmc ha hc
                rw [hvc]
                have hsound := checkMagicAddShift_sound hck' va
                dsimp only at hsound
                simp only [Nat.add_sub_cancel, UInt64.ofNat_toNat] at hsound
                exact hsound
          cases hmh : matchMulHiConst a hi with
          | none =>
              rw [hmh] at hck; simp only [Bool.false_eq_true, ↓reduceIte] at hck
              exact hadd hck
          | some m =>
              rw [hmh] at hck; dsimp only at hck
              split at hck
              · rename_i hcms
                rw [SymExpr.eval] at he2
                simp only [BinOp.eval, X86.Encode.truncate64, shiftMask, Option.bind_eq_bind,
                  Option.bind_eq_some_iff, Option.some.injEq] at he2
                obtain ⟨vhi, hhi, vsh, hvsh, rfl⟩ := he2
                simp only [SymExpr.eval, Option.some.injEq] at hvsh; subst hvsh
                have hvhi := matchMulHiConst_sound hmh ha hhi
                rw [hvhi]
                have hsound := checkMagicSimple_sound hcms va
                rw [UInt64.ofNat_toNat] at hsound
                exact hsound
              · exact hadd hck
        · have hadd : (match matchAddShiftCore a e2 with
              | some m' => checkMagicAddShift d m' 1
              | none => false) = true → v2 = va / d := by
            intro hck'
            cases hmc : matchAddShiftCore a e2 with
            | none => rw [hmc] at hck'; cases hck'
            | some m' =>
                rw [hmc] at hck'
                have hvc := matchAddShiftCore_sound hmc ha he2
                have hsound := checkMagicAddShift_sound hck' va
                have h0 : ((UInt64.ofNat (1 - 1) : Word) &&& 63) = 0 := by decide
                dsimp only at hsound
                rw [h0, UInt64.shiftRight_zero] at hsound
                rw [hvc, hsound]
          cases hmh : matchMulHiConst a e2 with
          | none =>
              rw [hmh] at hck; simp only [Bool.false_eq_true, ↓reduceIte] at hck
              exact hadd hck
          | some m =>
              rw [hmh] at hck; dsimp only at hck
              split at hck
              · rename_i hcms
                have hvhi := matchMulHiConst_sound hmh ha he2
                have hsound := checkMagicSimple_sound hcms va
                have h0 : ((UInt64.ofNat 0 : Word) &&& 63) = 0 := by decide
                rw [h0, UInt64.shiftRight_zero] at hsound
                rw [hvhi, hsound]
              · exact hadd hck
    | w32 =>
        dsimp only at hck
        rw [Bool.or_eq_true] at hck
        have ha32 : (mkBin .and .w64 a (.imm 0xffffffff)).eval ρ ctx snaps = some (va &&& 0xffffffff) :=
          mkBin_sound ha (b := .imm 0xffffffff) (vb := 0xffffffff) rfl (by simp [BinOp.eval, X86.Encode.truncate64])
        rcases hck with h1 | h2
        · unfold matchMagic32Simple at h1
          dsimp only at h1
          cases e2 with
          | bin o w' x y =>
              cases o <;> cases w' <;> try (simp at h1; done)
              cases x with
              | bin o2 w2 u1 u2 =>
                  cases o2 <;> cases w2 <;> try (simp at h1; done)
                  cases y with
                  | imm sh =>
                      cases u2 with
                      | imm m =>
                          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
                          obtain ⟨⟨rfl, h32⟩, hcm⟩ := h1
                          simp only [SymExpr.eval, BinOp.eval, X86.Encode.truncate64, shiftMask,
                            Option.bind_eq_bind, ha32, Option.bind_some, Option.some.injEq] at he2
                          subst he2
                          have hsound := checkMagic32_sound hcm va
                          have hsh : UInt64.ofNat (32 + (sh.toNat - 32)) = sh := by
                            rw [Nat.add_sub_of_le h32, UInt64.ofNat_toNat]
                          rw [hsh] at hsound; exact hsound
                      | _ =>
                          cases u1 with
                          | imm m =>
                              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
                              obtain ⟨⟨hu2, h32⟩, hcm⟩ := h1
                              rw [hu2] at he2
                              simp only [SymExpr.eval, BinOp.eval, X86.Encode.truncate64, shiftMask,
                                Option.bind_eq_bind, ha32, Option.bind_some, Option.some.injEq] at he2
                              subst he2
                              rw [UInt64.mul_comm]
                              have hsound := checkMagic32_sound hcm va
                              have hsh : UInt64.ofNat (32 + (sh.toNat - 32)) = sh := by
                                rw [Nat.add_sub_of_le h32, UInt64.ofNat_toNat]
                              rw [hsh] at hsound; exact hsound
                          | _ => simp at h1
                  | _ => simp at h1
              | _ => simp at h1
          | _ => simp at h1
        · unfold matchMagic32AddShift at h2
          dsimp only at h2
          let uExpr := mkBin .and .w64 a (.imm 0xffffffff)
          have hhi_sound : ∀ (hi : SymExpr) (vhi m' : Word),
              hi.eval ρ ctx snaps = some vhi →
              (match hi with
               | .bin .shr .w64 (.bin .mul .w64 u' (.imm m')) (.imm 32) => if u' == uExpr then some m' else none
               | .bin .shr .w64 (.bin .mul .w64 (.imm m') u') (.imm 32) => if u' == uExpr then some m' else none
               | _ => none) = some m' →
              vhi = ((va &&& 0xffffffff) * m') >>> (32 &&& 63) := by
            intro hi vhi m' hhi hmh
            split at hmh
            · rename_i u' m1
              split at hmh
              · rename_i hu
                have hu' : u' = uExpr := by simpa using hu
                subst hu'; cases hmh
                simp only [uExpr, SymExpr.eval, BinOp.eval, X86.Encode.truncate64, shiftMask,
                  Option.bind_eq_bind, ha32, Option.bind_some, Option.some.injEq] at hhi
                exact hhi.symm
              · cases hmh
            · rename_i m1 u' _
              split at hmh
              · rename_i hu
                have hu' : u' = uExpr := by simpa using hu
                subst hu'; cases hmh
                simp only [uExpr, SymExpr.eval, BinOp.eval, X86.Encode.truncate64, shiftMask,
                  Option.bind_eq_bind, ha32, Option.bind_some, Option.some.injEq] at hhi
                rw [UInt64.mul_comm] at hhi; exact hhi.symm
              · cases hmh
            · cases hmh
          have hcore_sound : ∀ (core : SymExpr) (vc m' : Word),
              core.eval ρ ctx snaps = some vc →
              (match core with
               | .bin .add .w64 lhs rhs =>
                   let ck (t hi : SymExpr) : Option Word :=
                     match match hi with
                       | .bin .shr .w64 (.bin .mul .w64 u' (.imm m')) (.imm 32) => if u' == uExpr then some m' else none
                       | .bin .shr .w64 (.bin .mul .w64 (.imm m') u') (.imm 32) => if u' == uExpr then some m' else none
                       | _ => none with
                     | none => none
                     | some m' =>
                         match t with
                         | .bin .shr .w64 (.bin .sub .w64 u1 hi1) (.imm 1) =>
                             if u1 == uExpr && hi1 == hi then some m' else none
                         | _ => none
                   match ck lhs rhs with | some m' => some m' | none => ck rhs lhs
               | _ => none) = some m' →
              let u : Word := va &&& 0xffffffff
              let hi : Word := (u * m') >>> (32 &&& 63)
              vc = ((u - hi) >>> (1 &&& 63)) + hi := by
            intro core vc m' hvc hmc
            have hpair : ∀ (t hi : SymExpr) (vt vhi : Word),
                t.eval ρ ctx snaps = some vt → hi.eval ρ ctx snaps = some vhi →
                (match match hi with
                  | .bin .shr .w64 (.bin .mul .w64 u' (.imm m')) (.imm 32) => if u' == uExpr then some m' else none
                  | .bin .shr .w64 (.bin .mul .w64 (.imm m') u') (.imm 32) => if u' == uExpr then some m' else none
                  | _ => none with
                | none => none
                | some m' =>
                    match t with
                    | .bin .shr .w64 (.bin .sub .w64 u1 hi1) (.imm 1) =>
                        if u1 == uExpr && hi1 == hi then some m' else none
                    | _ => none) = some m' →
                vhi = ((va &&& 0xffffffff) * m') >>> (32 &&& 63) ∧
                  vt = ((va &&& 0xffffffff) - vhi) >>> (1 &&& 63) := by
              intro t hi vt vhi ht hhi hck
              cases hmh : (match hi with
                | .bin .shr .w64 (.bin .mul .w64 u' (.imm m')) (.imm 32) => if u' == uExpr then some m' else none
                | .bin .shr .w64 (.bin .mul .w64 (.imm m') u') (.imm 32) => if u' == uExpr then some m' else none
                | _ => none) with
              | none => rw [hmh] at hck; cases hck
              | some m'' =>
                  rw [hmh] at hck
                  cases t with
                  | bin o w' x y =>
                      cases o <;> cases w' <;> try (simp at hck; done)
                      cases x with
                      | bin o2 w2 u1 hi1 =>
                          cases o2 <;> cases w2 <;> try (simp at hck; done)
                          cases y with
                          | imm k =>
                              by_cases hk1 : k = 1
                              · subst hk1
                                by_cases hb : (u1 == uExpr && hi1 == hi) = true
                                · simp only [hb, ↓reduceIte, Option.some.injEq] at hck; subst hck
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hb
                                  obtain ⟨hu1, hhi1⟩ := hb
                                  have hvhi := hhi_sound hi vhi m'' hhi hmh
                                  rw [hu1, hhi1] at ht
                                  rw [SymExpr.eval] at ht
                                  simp only [uExpr, SymExpr.eval, BinOp.eval, X86.Encode.truncate64, shiftMask,
                                    Option.bind_eq_bind, ha32, hhi, Option.bind_some, Option.some.injEq] at ht
                                  exact ⟨hvhi, ht.symm⟩
                                · simp [hb] at hck
                              · simp [hk1] at hck
                          | _ => simp at hck
                      | _ => simp at hck
                  | _ => simp at hck
            cases core with
            | bin o w' lhs rhs =>
                cases o <;> cases w' <;> try (simp at hmc; done)
                rw [SymExpr.eval] at hvc
                simp only [BinOp.eval, X86.Encode.truncate64, Option.bind_eq_bind,
                  Option.bind_eq_some_iff, Option.some.injEq] at hvc
                obtain ⟨vl, hl, vr, hr, rfl⟩ := hvc
                dsimp only at hmc
                split at hmc
                · rename_i m1 hm1; cases hmc
                  obtain ⟨hvr, hvl⟩ := hpair lhs rhs vl vr hl hr hm1
                  rw [hvl, hvr]
                · obtain ⟨hvl, hvr⟩ := hpair rhs lhs vr vl hr hl hmc
                  rw [hvr, hvl, UInt64.add_comm]
            | _ => simp at hmc
          split at h2
          · rename_i core sh
            split at h2
            · rename_i m' hmc
              rw [SymExpr.eval] at he2
              simp only [BinOp.eval, X86.Encode.truncate64, shiftMask,
                Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he2
              obtain ⟨vc, hvc, vsh, hvsh, rfl⟩ := he2
              simp only [SymExpr.eval, Option.some.injEq] at hvsh; subst hvsh
              rw [hcore_sound core vc m' hvc hmc]
              have hsound := checkMagic32AddShift_sound h2 va
              dsimp only at hsound
              simp only [Nat.add_sub_cancel, UInt64.ofNat_toNat] at hsound
              exact hsound
            · cases h2
          · rename_i _
            split at h2
            · rename_i m' hmc
              rw [hcore_sound e2 v2 m' he2 hmc]
              have hsound := checkMagic32AddShift_sound h2 va
              dsimp only at hsound
              have h0 : ((UInt64.ofNat (1 - 1) : Word) &&& 63) = 0 := by decide
              rw [h0, UInt64.shiftRight_zero] at hsound
              exact hsound
            · cases h2

theorem checkRemMagicExpr_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {w : Width} {a e2 : SymExpr} {d va v2 : Word}
    (hck : checkRemMagicExpr w a d e2 = true)
    (ha : a.eval ρ ctx snaps = some va)
    (he2 : e2.eval ρ ctx snaps = some v2) :
    w.truncate d ≠ 0 ∧ v2 = w.truncate va % w.truncate d := by
  unfold checkRemMagicExpr at hck
  dsimp only at hck
  by_cases hd0 : (w.truncate d == 0) = true
  · simp [hd0] at hck
  · have hd : w.truncate d ≠ 0 := by simpa using hd0
    simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hck
    refine ⟨hd, ?_⟩
    cases e2 with
    | bin o w' a' prod =>
        cases o <;> try (simp at hck; done)
        dsimp only at hck
        by_cases hwa : (w' == w && a' == a) = true
        · simp only [hwa, ↓reduceIte] at hck
          simp only [Bool.and_eq_true, beq_iff_eq] at hwa
          obtain ⟨hw', ha'⟩ := hwa
          subst w'; subst a'
          rw [SymExpr.eval] at he2
          simp only [BinOp.eval, Option.bind_eq_bind, ha, Option.bind_some,
            Option.bind_eq_some_iff, Option.some.injEq] at he2
          obtain ⟨vprod, hprod, rfl⟩ := he2
          have hvprod : vprod = w.truncate ((w.truncate va / w.truncate d) * d) := by
            cases prod with
            | bin op wp p1 p2 =>
                cases op with
                | mul =>
                    cases p2 with
                    | imm d' =>
                        dsimp only at hck
                        by_cases hwd : (wp == w && w.truncate d' == w.truncate d) = true
                        · simp only [hwd, ↓reduceIte] at hck
                          simp only [Bool.and_eq_true, beq_iff_eq] at hwd
                          obtain ⟨rfl, hd'⟩ := hwd
                          rw [SymExpr.eval] at hprod
                          simp only [BinOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                            Option.some.injEq] at hprod
                          obtain ⟨vq, hq, vd', hvd', rfl⟩ := hprod
                          simp only [SymExpr.eval, Option.some.injEq] at hvd'; subst hvd'
                          have hvq := checkDivMagicExpr_sound hck ha hq hd
                          rw [hvq, X86.Encode.truncate_mul, hd', ← X86.Encode.truncate_mul]
                        · simp [hwd] at hck
                    | _ =>
                        cases p1 with
                        | imm d' =>
                            dsimp only at hck
                            by_cases hwd : (wp == w && w.truncate d' == w.truncate d) = true
                            · simp only [hwd, ↓reduceIte] at hck
                              simp only [Bool.and_eq_true, beq_iff_eq] at hwd
                              obtain ⟨rfl, hd'⟩ := hwd
                              rw [SymExpr.eval] at hprod
                              simp only [BinOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                                Option.some.injEq] at hprod
                              obtain ⟨vd', hvd', vq, hq, rfl⟩ := hprod
                              simp only [SymExpr.eval, Option.some.injEq] at hvd'; subst hvd'
                              have hvq := checkDivMagicExpr_sound hck ha hq hd
                              rw [UInt64.mul_comm, hvq, X86.Encode.truncate_mul, hd', ← X86.Encode.truncate_mul]
                            · simp [hwd] at hck
                        | _ => simp at hck
                | shl =>
                    cases p2 with
                    | imm sh =>
                        dsimp only at hck
                        by_cases hwd : (wp == w && isPow2 w d sh.toNat) = true
                        · simp only [hwd, ↓reduceIte] at hck
                          simp only [Bool.and_eq_true, beq_iff_eq] at hwd
                          obtain ⟨rfl, hp2⟩ := hwd
                          rw [SymExpr.eval] at hprod
                          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hprod
                          obtain ⟨vq, hq, vsh, hvsh, hsh⟩ := hprod
                          simp only [SymExpr.eval, Option.some.injEq] at hvsh; subst hvsh
                          have hvq := checkDivMagicExpr_sound hck ha hq hd
                          have hmul_eq := isPow2_mul hp2 vq
                          rw [UInt64.ofNat_toNat] at hmul_eq
                          rw [← hmul_eq] at hsh
                          simp only [BinOp.eval, Option.some.injEq] at hsh
                          rw [← hsh, hvq]
                        · simp [hwd] at hck
                    | _ => simp at hck
                | _ => simp at hck
            | _ => simp at hck
          rw [hvprod]
          exact urem_sub_mul_udiv w va d
        · simp [hwa] at hck
    | _ => simp at hck

/-- Soundness of `exprEquivAux`: structural congruence + Granlund–Montgomery constant
division/remainder equivalence. -/
theorem exprEquivAux_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {e1 e2 : SymExpr} {v1 v2 : Word}
    (heq : exprEquivAux e1 e2 = true)
    (h1 : e1.eval ρ ctx snaps = some v1)
    (h2 : e2.eval ρ ctx snaps = some v2) : v1 = v2 := by
  induction e1 generalizing e2 v1 v2 with
  | reg x =>
      cases e2 with
      | reg y =>
          simp only [exprEquivAux, beq_iff_eq] at heq; subst heq
          rw [h1] at h2; exact Option.some.inj h2
      | _ => simp [exprEquivAux] at heq
  | imm k =>
      cases e2 with
      | imm k2 =>
          simp only [exprEquivAux, beq_iff_eq] at heq; subst heq
          rw [h1] at h2; exact Option.some.inj h2
      | _ => simp [exprEquivAux] at heq
  | ctx =>
      cases e2 with
      | ctx => rw [h1] at h2; exact Option.some.inj h2
      | _ => simp [exprEquivAux] at heq
  | bin o1 w1 a1 b1 iha ihb =>
      have hstruct : ∀ {o2 w2 a2 b2}, e2 = .bin o2 w2 a2 b2 →
          (o1 == o2 && w1 == w2 && exprEquivAux a1 a2 && exprEquivAux b1 b2) = true → v1 = v2 := by
        intro o2 w2 a2 b2 he2 hs
        subst he2
        simp only [Bool.and_eq_true, beq_iff_eq] at hs
        obtain ⟨⟨⟨rfl, rfl⟩, hae⟩, hbe⟩ := hs
        rw [SymExpr.eval] at h1 h2
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
        obtain ⟨va1, ha1, vb1, hb1, hv1⟩ := h1
        obtain ⟨va2, ha2, vb2, hb2, hv2⟩ := h2
        rw [iha hae ha1 ha2, ihb hbe hb1 hb2, hv2] at hv1
        exact (Option.some.inj hv1).symm
      simp only [exprEquivAux] at heq
      split at heq
      · rename_i d
        by_cases hck : checkDivMagicExpr w1 a1 d e2 = true
        · rw [SymExpr.eval] at h1
          simp only [BinOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, SymExpr.eval,
            Option.some.injEq] at h1
          obtain ⟨va, ha, vd, rfl, hdiv⟩ := h1
          split at hdiv
          · cases hdiv
          · rename_i hne0
            simp only [Option.some.injEq] at hdiv
            have hd : w1.truncate d ≠ 0 := by simpa using hne0
            have hv2 := checkDivMagicExpr_sound hck ha h2 hd
            rw [← hdiv, hv2]
        · simp only [hck, Bool.false_eq_true, ↓reduceIte] at heq
          cases e2 with
          | bin o2 w2 a2 b2 => exact hstruct rfl heq
          | _ => cases heq
      · rename_i d
        by_cases hck : checkRemMagicExpr w1 a1 d e2 = true
        · rw [SymExpr.eval] at h1
          simp only [BinOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, SymExpr.eval,
            Option.some.injEq] at h1
          obtain ⟨va, ha, vd, rfl, hrem⟩ := h1
          split at hrem
          · cases hrem
          · simp only [Option.some.injEq] at hrem
            have ⟨_, hv2⟩ := checkRemMagicExpr_sound hck ha h2
            rw [← hrem, hv2]
        · simp only [hck, Bool.false_eq_true, ↓reduceIte] at heq
          cases e2 with
          | bin o2 w2 a2 b2 => exact hstruct rfl heq
          | _ => cases heq
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        cases e2 with
        | bin o2 w2 a2 b2 => exact hstruct rfl heq
        | _ => cases heq
  | select c1 w1 a1 b1 t1 f1 iha ihb iht ihf =>
      cases e2 with
      | select c2 w2 a2 b2 t2 f2 =>
          simp only [exprEquivAux, Bool.and_eq_true, beq_iff_eq] at heq
          obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hae⟩, hbe⟩, hte⟩, hfe⟩ := heq
          rw [SymExpr.eval] at h1 h2
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq] at h1 h2
          obtain ⟨va1, ha1, vb1, hb1, vt1, ht1, vf1, hf1, rfl⟩ := h1
          obtain ⟨va2, ha2, vb2, hb2, vt2, ht2, vf2, hf2, rfl⟩ := h2
          rw [iha hae ha1 ha2, ihb hbe hb1 hb2, iht hte ht1 ht2, ihf hfe hf1 hf2]
      | _ => simp [exprEquivAux] at heq
  | test c1 w1 a1 b1 iha ihb =>
      cases e2 with
      | test c2 w2 a2 b2 =>
          simp only [exprEquivAux, Bool.and_eq_true, beq_iff_eq] at heq
          obtain ⟨⟨⟨rfl, rfl⟩, hae⟩, hbe⟩ := heq
          rw [SymExpr.eval] at h1 h2
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq] at h1 h2
          obtain ⟨va1, ha1, vb1, hb1, rfl⟩ := h1
          obtain ⟨va2, ha2, vb2, hb2, rfl⟩ := h2
          rw [iha hae ha1 ha2, ihb hbe hb1 hb2]
      | _ => simp [exprEquivAux] at heq
  | bsr64 a1 iha =>
      cases e2 with
      | bsr64 a2 =>
          simp only [exprEquivAux] at heq
          rw [SymExpr.eval] at h1 h2
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
          obtain ⟨va1, ha1, hv1⟩ := h1
          obtain ⟨va2, ha2, hv2⟩ := h2
          rw [iha heq ha1 ha2, hv2] at hv1
          exact (Option.some.inj hv1).symm
      | _ => simp [exprEquivAux] at heq
  | mulHi a1 b1 iha ihb =>
      cases e2 with
      | mulHi a2 b2 =>
          simp only [exprEquivAux, Bool.and_eq_true] at heq
          rw [SymExpr.eval] at h1 h2
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq] at h1 h2
          obtain ⟨va1, ha1, vb1, hb1, rfl⟩ := h1
          obtain ⟨va2, ha2, vb2, hb2, rfl⟩ := h2
          rw [iha heq.1 ha1 ha2, ihb heq.2 hb1 hb2]
      | _ => simp [exprEquivAux] at heq
  | divQ a1 b1 c1 iha ihb ihc =>
      cases e2 with
      | divQ a2 b2 c2 =>
          simp only [exprEquivAux, Bool.and_eq_true] at heq
          rw [SymExpr.eval] at h1 h2
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
          obtain ⟨va1, ha1, vb1, hb1, vc1, hc1, hv1⟩ := h1
          obtain ⟨va2, ha2, vb2, hb2, vc2, hc2, hv2⟩ := h2
          rw [iha heq.1.1 ha1 ha2, ihb heq.1.2 hb1 hb2, ihc heq.2 hc1 hc2, hv2] at hv1
          exact (Option.some.inj hv1).symm
      | _ => simp [exprEquivAux] at heq
  | divR a1 b1 c1 iha ihb ihc =>
      cases e2 with
      | divR a2 b2 c2 =>
          simp only [exprEquivAux, Bool.and_eq_true] at heq
          rw [SymExpr.eval] at h1 h2
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
          obtain ⟨va1, ha1, vb1, hb1, vc1, hc1, hv1⟩ := h1
          obtain ⟨va2, ha2, vb2, hb2, vc2, hc2, hv2⟩ := h2
          rw [iha heq.1.1 ha1 ha2, ihb heq.1.2 hb1 hb2, ihc heq.2 hc1 hc2, hv2] at hv1
          exact (Option.some.inj hv1).symm
      | _ => simp [exprEquivAux] at heq
  | addCLo a1 b1 c1 iha ihb ihc =>
      cases e2 with
      | addCLo a2 b2 c2 =>
          simp only [exprEquivAux, Bool.and_eq_true] at heq
          rw [SymExpr.eval] at h1 h2
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq] at h1 h2
          obtain ⟨va1, ha1, vb1, hb1, vc1, hc1, rfl⟩ := h1
          obtain ⟨va2, ha2, vb2, hb2, vc2, hc2, rfl⟩ := h2
          rw [iha heq.1.1 ha1 ha2, ihb heq.1.2 hb1 hb2, ihc heq.2 hc1 hc2]
      | _ => simp [exprEquivAux] at heq
  | addCHi a1 b1 c1 iha ihb ihc =>
      cases e2 with
      | addCHi a2 b2 c2 =>
          simp only [exprEquivAux, Bool.and_eq_true] at heq
          rw [SymExpr.eval] at h1 h2
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq] at h1 h2
          obtain ⟨va1, ha1, vb1, hb1, vc1, hc1, rfl⟩ := h1
          obtain ⟨va2, ha2, vb2, hb2, vc2, hc2, rfl⟩ := h2
          rw [iha heq.1.1 ha1 ha2, ihb heq.1.2 hb1 hb2, ihc heq.2 hc1 hc2]
      | _ => simp [exprEquivAux] at heq
  | subBLo a1 b1 c1 iha ihb ihc =>
      cases e2 with
      | subBLo a2 b2 c2 =>
          simp only [exprEquivAux, Bool.and_eq_true] at heq
          rw [SymExpr.eval] at h1 h2
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq] at h1 h2
          obtain ⟨va1, ha1, vb1, hb1, vc1, hc1, rfl⟩ := h1
          obtain ⟨va2, ha2, vb2, hb2, vc2, hc2, rfl⟩ := h2
          rw [iha heq.1.1 ha1 ha2, ihb heq.1.2 hb1 hb2, ihc heq.2 hc1 hc2]
      | _ => simp [exprEquivAux] at heq
  | subBHi a1 b1 c1 iha ihb ihc =>
      cases e2 with
      | subBHi a2 b2 c2 =>
          simp only [exprEquivAux, Bool.and_eq_true] at heq
          rw [SymExpr.eval] at h1 h2
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq] at h1 h2
          obtain ⟨va1, ha1, vb1, hb1, vc1, hc1, rfl⟩ := h1
          obtain ⟨va2, ha2, vb2, hb2, vc2, hc2, rfl⟩ := h2
          rw [iha heq.1.1 ha1 ha2, ihb heq.1.2 hb1 hb2, ihc heq.2 hc1 hc2]
      | _ => simp [exprEquivAux] at heq
  | load s1 w1 ex1 a1 iha =>
      cases e2 with
      | load s2 w2 ex2 a2 =>
          simp only [exprEquivAux, Bool.and_eq_true, beq_iff_eq] at heq
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hae⟩ := heq
          rw [SymExpr.eval] at h1 h2
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
          obtain ⟨va1, ha1, hv1⟩ := h1
          obtain ⟨va2, ha2, hv2⟩ := h2
          rw [iha hae ha1 ha2, hv2] at hv1
          exact (Option.some.inj hv1).symm
      | _ => simp [exprEquivAux] at heq

/-- Soundness of `exprEquiv`: if `exprEquiv e1 e2 = true` and both `e1` and `e2` succeed,
they evaluate to the exact same word. -/
theorem exprEquiv_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {e1 e2 : SymExpr} {v1 v2 : Word}
    (heq : exprEquiv e1 e2 = true)
    (h1 : e1.eval ρ ctx snaps = some v1)
    (h2 : e2.eval ρ ctx snaps = some v2) : v1 = v2 := by
  have hn1 := SymExpr.norm_sound h1
  have hn2 := SymExpr.norm_sound h2
  unfold exprEquiv at heq
  dsimp only at heq
  by_cases hsame : (e1.norm == e2.norm) = true
  · have hsame' : e1.norm = e2.norm := by simpa using hsame
    rw [hsame', hn2] at hn1
    exact (Option.some.inj hn1).symm
  · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at heq
    exact exprEquivAux_sound heq hn1 hn2

/-! ## Branch facts, parity, fact-aware normalization, and interval soundness -/

/-- A word `v` lies in unsigned range `r`. -/
def URange.Contains (r : URange) (v : Word) : Prop :=
  r.lo ≤ v.toNat ∧ v.toNat ≤ r.hi

/-- A branch fact `f` holds in `(ρ, ctx, snaps)` (both sides evaluate and satisfy `f.cond`). -/
def PFact.Holds (ρ : Env) (ctx : Word) (snaps : MemSnaps) (f : PFact) : Prop :=
  ∃ v1 v2 : Word, f.lhs.eval ρ ctx snaps = some v1 ∧ f.rhs.eval ρ ctx snaps = some v2 ∧
    f.cond.holds f.width v1 v2 = f.result

/-- All facts in `facts` hold. -/
def FactsHold (ρ : Env) (ctx : Word) (snaps : MemSnaps) (facts : List PFact) : Prop :=
  ∀ f ∈ facts, f.Holds ρ ctx snaps

/-! ### Exact LSB parity soundness -/

/-- Parity predicate on a 64-bit word. -/
def Parity.Holds (p : Parity) (v : Word) : Prop :=
  match p with
  | .unknown => True
  | .even => v &&& 1 = 0
  | .odd => v &&& 1 = 1

private theorem word_and_one_iff_mod (v : Word) :
    (v &&& 1 = 0 ↔ v.toNat % 2 = 0) ∧ (v &&& 1 = 1 ↔ v.toNat % 2 = 1) := by
  have h : (v &&& 1).toNat = v.toNat % 2 := by
    rw [UInt64.toNat_and, show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]
  constructor
  · constructor
    · intro h0; rw [← h, h0]; rfl
    · intro hm; apply UInt64.toNat_inj.mp; rw [h, hm]; rfl
  · constructor
    · intro h1; rw [← h, h1]; rfl
    · intro hm; apply UInt64.toNat_inj.mp; rw [h, hm]; rfl

private theorem word_and_one_cases (v : Word) : v &&& 1 = 0 ∨ v &&& 1 = 1 := by
  have h := word_and_one_iff_mod v
  have hm : v.toNat % 2 = 0 ∨ v.toNat % 2 = 1 := by omega
  rcases hm with h0 | h1
  · exact .inl (h.1.2 h0)
  · exact .inr (h.2.2 h1)

private theorem truncate_and_one (w : Width) (v : Word) : w.truncate v &&& 1 = v &&& 1 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_and, show (1 : Word).toNat = 1 from rfl,
    Nat.and_one_is_mod, Nat.and_one_is_mod, X86.Encode.truncate_nat]
  have hdvd : 2 ∣ 2 ^ w.bits := by
    cases w <;> decide
  exact Nat.mod_mod_of_dvd v.toNat hdvd

private theorem truncate_one (w : Width) : w.truncate 1 = 1 := by
  cases w <;> decide

private theorem Parity.meet_holds {p1 p2 : Parity} {v : Word}
    (h1 : p1.Holds v) (h2 : p2.Holds v) : (p1.meet p2).Holds v := by
  cases p1 <;> cases p2 <;> simp_all [Parity.meet, Parity.Holds]

private theorem Parity.join_holds_left {p1 p2 : Parity} {v : Word}
    (h1 : p1.Holds v) : (p1.join p2).Holds v := by
  cases p1 <;> cases p2 <;> simp_all [Parity.join, Parity.Holds]

private theorem Parity.join_holds_right {p1 p2 : Parity} {v : Word}
    (h2 : p2.Holds v) : (p1.join p2).Holds v := by
  cases p1 <;> cases p2 <;> simp_all [Parity.join, Parity.Holds]

private theorem Parity.xor_add {p1 p2 : Parity} {a b : Word}
    (h1 : p1.Holds a) (h2 : p2.Holds b) : (p1.xor p2).Holds (a + b) := by
  have hmod : (a + b).toNat % 2 = (a.toNat % 2 + b.toNat % 2) % 2 := by
    rw [UInt64.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod]
  cases p1 <;> cases p2 <;> simp only [Parity.xor, Parity.Holds] at h1 h2 ⊢ <;> try trivial
  · exact (word_and_one_iff_mod _).1.2 (by rw [hmod, (word_and_one_iff_mod a).1.1 h1, (word_and_one_iff_mod b).1.1 h2])
  · exact (word_and_one_iff_mod _).2.2 (by rw [hmod, (word_and_one_iff_mod a).1.1 h1, (word_and_one_iff_mod b).2.1 h2])
  · exact (word_and_one_iff_mod _).2.2 (by rw [hmod, (word_and_one_iff_mod a).2.1 h1, (word_and_one_iff_mod b).1.1 h2])
  · exact (word_and_one_iff_mod _).1.2 (by rw [hmod, (word_and_one_iff_mod a).2.1 h1, (word_and_one_iff_mod b).2.1 h2])

private theorem Parity.xor_sub {p1 p2 : Parity} {a b : Word}
    (h1 : p1.Holds a) (h2 : p2.Holds b) : (p1.xor p2).Holds (a - b) := by
  have hadd : (a - b) + b = a := by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, BitVec.sub_add_cancel]
  have hmod : ((a - b).toNat + b.toNat) % 2 = a.toNat % 2 := by
    have := congrArg (fun z : Word => z.toNat % 2) hadd
    rw [UInt64.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)] at this
    exact this
  cases p1 <;> cases p2 <;> simp only [Parity.xor, Parity.Holds] at h1 h2 ⊢ <;> try trivial
  · have ha := (word_and_one_iff_mod a).1.1 h1; have hb := (word_and_one_iff_mod b).1.1 h2
    exact (word_and_one_iff_mod _).1.2 (by omega)
  · have ha := (word_and_one_iff_mod a).1.1 h1; have hb := (word_and_one_iff_mod b).2.1 h2
    exact (word_and_one_iff_mod _).2.2 (by omega)
  · have ha := (word_and_one_iff_mod a).2.1 h1; have hb := (word_and_one_iff_mod b).1.1 h2
    exact (word_and_one_iff_mod _).2.2 (by omega)
  · have ha := (word_and_one_iff_mod a).2.1 h1; have hb := (word_and_one_iff_mod b).2.1 h2
    exact (word_and_one_iff_mod _).1.2 (by omega)

private theorem Parity.xor_bit {p1 p2 : Parity} {a b : Word}
    (h1 : p1.Holds a) (h2 : p2.Holds b) : (p1.xor p2).Holds (a ^^^ b) := by
  have hx : (a ^^^ b) &&& 1 = (a &&& 1) ^^^ (b &&& 1) := by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases (1 : Word).toBitVec.getLsbD i <;> simp
  cases p1 <;> cases p2 <;> simp only [Parity.xor, Parity.Holds] at h1 h2 ⊢ <;> try trivial
  all_goals rw [hx, h1, h2]; decide

private theorem Parity.mul_holds {p1 p2 : Parity} {a b : Word}
    (h1 : p1.Holds a) (h2 : p2.Holds b) : (p1.mul p2).Holds (a * b) := by
  have hmod : (a * b).toNat % 2 = ((a.toNat % 2) * (b.toNat % 2)) % 2 := by
    rw [UInt64.toNat_mul, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.mul_mod]
  cases p1 <;> cases p2 <;> simp only [Parity.mul, Parity.Holds] at h1 h2 ⊢ <;> try trivial
  · exact (word_and_one_iff_mod _).1.2 (by rw [hmod, (word_and_one_iff_mod b).1.1 h2]; simp)
  · exact (word_and_one_iff_mod _).1.2 (by rw [hmod, (word_and_one_iff_mod a).1.1 h1]; simp)
  · exact (word_and_one_iff_mod _).1.2 (by rw [hmod, (word_and_one_iff_mod a).1.1 h1]; simp)
  · exact (word_and_one_iff_mod _).1.2 (by rw [hmod, (word_and_one_iff_mod a).1.1 h1]; simp)
  · exact (word_and_one_iff_mod _).1.2 (by rw [hmod, (word_and_one_iff_mod b).1.1 h2]; simp)
  · exact (word_and_one_iff_mod _).2.2 (by rw [hmod, (word_and_one_iff_mod a).2.1 h1, (word_and_one_iff_mod b).2.1 h2])

private theorem Parity.or_holds {p1 p2 : Parity} {a b : Word}
    (h1 : p1.Holds a) (h2 : p2.Holds b) : (p1.or p2).Holds (a ||| b) := by
  have hor : (a ||| b) &&& 1 = (a &&& 1) ||| (b &&& 1) := by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases (1 : Word).toBitVec.getLsbD i <;> simp
  cases p1 <;> cases p2 <;> simp only [Parity.or, Parity.Holds] at h1 h2 ⊢ <;> try trivial
  · rw [hor, h2]; rcases word_and_one_cases a with ha | ha <;> rw [ha] <;> decide
  · rw [hor, h1, h2]; decide
  · rw [hor, h1, h2]; decide
  · rw [hor, h1]; rcases word_and_one_cases b with hb | hb <;> rw [hb] <;> decide
  · rw [hor, h1, h2]; decide
  · rw [hor, h1, h2]; decide

private theorem Parity.and_holds {p1 p2 : Parity} {a b : Word}
    (h1 : p1.Holds a) (h2 : p2.Holds b) : (p1.and p2).Holds (a &&& b) := by
  have hand : (a &&& b) &&& 1 = (a &&& 1) &&& (b &&& 1) := by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
    cases (1 : Word).toBitVec.getLsbD i <;> simp
  cases p1 <;> cases p2 <;> simp only [Parity.and, Parity.Holds] at h1 h2 ⊢ <;> try trivial
  · rw [hand, h2]; rcases word_and_one_cases a with ha | ha <;> rw [ha] <;> decide
  · rw [hand, h1]; rcases word_and_one_cases b with hb | hb <;> rw [hb] <;> decide
  · rw [hand, h1, h2]; decide
  · rw [hand, h1, h2]; decide
  · rw [hand, h1, h2]; decide
  · rw [hand, h1, h2]; decide

theorem parityFromCondImm_sound {w : Width} {c : Cond} {k v : Word} {res : Bool}
    (hc : c.holds w v k = res) : (parityFromCondImm w c k res).Holds v := by
  unfold parityFromCondImm
  have hc' : (if res then c else condNegate c).holds w v k = true := by
    cases res
    · simp [condNegate_holds, hc]
    · simpa using hc
  generalize (if res then c else condNegate c) = c' at hc' ⊢
  cases c' <;> simp only [Cond.holds, beq_iff_eq, bne_iff_ne] at hc'
  all_goals try exact trivial
  · -- eq
    have h1 := congrArg (fun z : Word => z &&& 1) hc'
    rw [truncate_and_one] at h1
    dsimp only
    split
    · rename_i h0
      have h0' : w.truncate k &&& 1 = 0 := by simpa using h0
      rw [h0'] at h1; exact h1
    · rename_i hne0
      have hne0' : w.truncate k &&& 1 ≠ 0 := by simpa using hne0
      rcases word_and_one_cases (w.truncate k) with h0 | hodd
      · exact absurd h0 hne0'
      · rw [hodd] at h1; exact h1
  · -- tz
    dsimp only
    split
    · rename_i hk1
      have hk1' : w.truncate k &&& 1 = 1 := by simpa using hk1
      have h1 := congrArg (fun z : Word => z &&& 1) hc'
      rw [truncate_and_one, UInt64.and_assoc, ← truncate_and_one w k, hk1'] at h1
      exact h1
    · trivial
  · -- tnz
    dsimp only
    split
    · rename_i hk1
      have hk1' : w.truncate k = 1 := by simpa using hk1
      have htr : w.truncate (v &&& k) = v &&& 1 := by
        have htand : w.truncate (v &&& k) = w.truncate v &&& w.truncate k := by
          apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [X86.Encode.truncate_bits, UInt64.toBitVec_and, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_and]
          by_cases h : i < w.bits <;> simp [h, hi]
        rw [htand, hk1', truncate_and_one]
      rw [htr] at hc'
      rcases word_and_one_cases v with h0 | hodd
      · exact absurd h0 hc'
      · exact hodd
    · trivial

private theorem andContains_odd {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {e0 : SymExpr} {v : Word} (he0 : e0.eval ρ ctx snaps = some v) :
    ∀ {e : SymExpr} {ve : Word},
      andContains e0 e = true → e.eval ρ ctx snaps = some ve → ve &&& 1 ≠ 0 → v &&& 1 = 1 := by
  intro e
  induction e with
  | bin o w x y ihx ihy =>
      intro ve hc hev hodd
      cases o <;> cases w <;> try cases hc
      rw [SymExpr.eval] at hev
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq, BinOp.eval, X86.Encode.truncate64] at hev
      obtain ⟨vx, hvx, vy, hvy, rfl⟩ := hev
      have hvx_odd : vx &&& 1 ≠ 0 := fun h0 => hodd (by rw [UInt64.and_comm vx vy, UInt64.and_assoc, h0, UInt64.and_zero])
      have hvy_odd : vy &&& 1 ≠ 0 := fun h0 => hodd (by rw [UInt64.and_assoc, h0, UInt64.and_zero])
      simp only [andContains, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with ((rfl | rfl) | hx) | hy
      · rw [he0] at hvx; cases hvx
        rcases word_and_one_cases v with h0 | h1
        · exact absurd h0 hvx_odd
        · exact h1
      · rw [he0] at hvy; cases hvy
        rcases word_and_one_cases v with h0 | h1
        · exact absurd h0 hvy_odd
        · exact h1
      · exact ihx hx hvx hvx_odd
      · exact ihy hy hvy hvy_odd
  | _ => intro _ hc; cases hc

theorem parityFromFact_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {e0 : SymExpr} {f : PFact} {v : Word}
    (hf : f.Holds ρ ctx snaps) (he0 : e0.eval ρ ctx snaps = some v) :
    (parityFromFact e0 f).Holds v := by
  obtain ⟨v1, v2, h1, h2, hcond⟩ := hf
  have hside : ∀ (side : SymExpr) (c : Cond) (k vs : Word),
      side.eval ρ ctx snaps = some vs → c.holds f.width vs k = f.result →
      (let pDirect := parityFromCondImm f.width c k f.result
       if pDirect != .unknown && side == e0 then pDirect
       else match side with
       | .bin .and .w64 x (.imm m) =>
           if f.width == .w64 && (m &&& 1 == 1) && (if f.result then c else condNegate c) == .eq && x == e0 then
             if k &&& 1 == 0 then .even else .odd
           else .unknown
       | .bin .and .w64 x y =>
           if f.width == .w64 && k == 1 && (if f.result then c else condNegate c) == .tnz && andContains e0 (.bin .and .w64 x y) then
             .odd
           else .unknown
       | _ => .unknown).Holds v := by
    intro side c k vs hvs hcs
    dsimp only
    by_cases hdir : (parityFromCondImm f.width c k f.result != .unknown && side == e0) = true
    · simp only [hdir, ↓reduceIte]
      have hse' : side = e0 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hdir; exact hdir.2
      subst hse'; rw [he0] at hvs; cases hvs
      exact parityFromCondImm_sound hcs
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte]
      cases side with
      | bin o w x y =>
          cases o <;> cases w <;> try exact trivial
          cases y with
          | imm m =>
              dsimp only
              by_cases hg : (f.width == .w64 && (m &&& 1 == 1) && (if f.result then c else condNegate c) == .eq && x == e0) = true
              · simp only [hg, ↓reduceIte]
                simp only [Bool.and_eq_true, beq_iff_eq] at hg
                obtain ⟨⟨⟨hw, hm1⟩, hceq⟩, rfl⟩ := hg
                have hc' : (if f.result then c else condNegate c).holds .w64 vs k = true := by
                  rw [hw] at hcs
                  cases hres : f.result <;> rw [hres] at hcs <;> simp [condNegate_holds, hcs]
                rw [hceq] at hc'
                simp only [Cond.holds, X86.Encode.truncate64, beq_iff_eq] at hc'
                rw [SymExpr.eval] at hvs
                simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.some.injEq, BinOp.eval, X86.Encode.truncate64] at hvs
                obtain ⟨vx, hvx, _, hm_eq, rfl⟩ := hvs
                simp only [SymExpr.eval, Option.some.injEq] at hm_eq; subst hm_eq
                rw [he0] at hvx; cases hvx
                have hb := congrArg (fun z : Word => z &&& 1) hc'
                rw [UInt64.and_assoc, hm1] at hb
                split
                · rename_i hk0; have hk0' : k &&& 1 = 0 := by simpa using hk0
                  rw [hk0'] at hb; exact hb
                · rename_i hkne0; have hkne0' : k &&& 1 ≠ 0 := by simpa using hkne0
                  rcases word_and_one_cases k with hk0 | hk1
                  · exact absurd hk0 hkne0'
                  · rw [hk1] at hb; exact hb
              · simp only [hg, Bool.false_eq_true, ↓reduceIte]; trivial
          | _ =>
              dsimp only
              generalize hc_eq : (if f.result then c else condNegate c) = c'
              split
              · rename_i hg
                simp only [Bool.and_eq_true, beq_iff_eq] at hg
                obtain ⟨⟨⟨hw, rfl⟩, rfl⟩, hand⟩ := hg
                have hc' : Cond.tnz.holds .w64 vs 1 = true := by
                  rw [hw] at hcs
                  cases hres : f.result <;> rw [hres] at hcs hc_eq
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hc_eq
                    rw [← hc_eq, condNegate_holds, hcs]; rfl
                  · simp only [↓reduceIte] at hc_eq
                    rw [← hc_eq, hcs]
                simp only [Cond.holds, X86.Encode.truncate64, bne_iff_ne] at hc'
                exact andContains_odd he0 hand hvs hc'
              · trivial
      | _ => trivial
  unfold parityFromFact
  cases (if f.result then f.cond else condNegate f.cond) <;> try exact trivial
  all_goals
    cases hr : f.rhs with
    | imm k =>
        rw [hr] at h2; simp only [SymExpr.eval, Option.some.injEq] at h2; subst h2
        exact hside f.lhs f.cond k v1 h1 hcond
    | _ =>
        cases hl : f.lhs with
        | imm k =>
            rw [hl] at h1; simp only [SymExpr.eval, Option.some.injEq] at h1; subst h1
            rw [← condSwap_holds] at hcond
            exact hside _ (condSwap f.cond) k v2 (by rw [← hr]; exact h2) hcond
        | _ => trivial

private theorem parityFromFacts_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    (e0 : SymExpr) (v : Word) (he0 : e0.eval ρ ctx snaps = some v) :
    ∀ (fs : List PFact),
      FactsHold ρ ctx snaps fs →
      (parityFromFacts e0 fs).Holds v
  | [], _ => trivial
  | f :: rest, hfs => by
      unfold parityFromFacts
      dsimp only
      split
      · exact parityFromFact_sound (hfs f (by simp)) he0
      · exact parityFromFacts_sound e0 v he0 rest (fun f' hf' => hfs f' (by simp [hf']))

private theorem parityFallback_sound {v : Word} {base alt : Parity}
    (hb : base.Holds v) (ha : alt.Holds v) :
    (if base != .unknown then base else alt).Holds v := by
  cases base <;> simp [hb, ha]

theorem parityOfFuel_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts) :
    ∀ (fuel : Nat) {e : SymExpr} {v : Word}, e.eval ρ ctx snaps = some v → (parityOfFuel fuel facts e).Holds v
  | 0, e, v, hv => by
      unfold parityOfFuel
      exact parityFromFacts_sound e v hv facts hfacts
  | fuel + 1, e, v, hv => by
      unfold parityOfFuel
      apply parityFallback_sound _ (parityFromFacts_sound e v hv facts hfacts)
      cases e with
      | imm w =>
          simp only [SymExpr.eval, Option.some.injEq] at hv; subst hv
          by_cases h0 : (w &&& 1 == 0) = true
          · simp only [h0, ↓reduceIte, Parity.Holds]; exact beq_iff_eq.mp h0
          · simp only [h0, Bool.false_eq_true, ↓reduceIte, Parity.Holds]
            rcases word_and_one_cases w with hw0 | hw1
            · exact absurd (beq_iff_eq.mpr hw0) h0
            · exact hw1
      | bin o w a b =>
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨va, ha, vb, hb, he⟩ := hv
          have hpa := parityOfFuel_sound hfacts fuel ha
          have hpb := parityOfFuel_sound hfacts fuel hb
          cases o <;> cases w <;> try exact trivial
          · simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
            dsimp only; split
            · trivial
            · exact Parity.xor_add hpa hpb
          · simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
            dsimp only; split
            · trivial
            · exact Parity.xor_sub hpa hpb
          · simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
            cases b with
            | imm kw =>
                simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
                dsimp only; split
                · rename_i h0
                  have hkw0 : kw &&& 1 = 0 := beq_iff_eq.mp h0
                  exact Parity.and_holds (p1 := .unknown) (p2 := .even) trivial hkw0
                · rename_i hne0
                  have hkw1 : kw &&& 1 = 1 := by
                    rcases word_and_one_cases kw with h0 | h1
                    · exact absurd (beq_iff_eq.mpr h0) hne0
                    · exact h1
                  have h := Parity.and_holds (p2 := .odd) hpa hkw1
                  generalize parityOfFuel fuel facts a = pa at h ⊢
                  cases pa <;> exact h
            | _ =>
                dsimp only; split
                · rename_i h0
                  have hp0 : parityOfFuel fuel facts a = .even := beq_iff_eq.mp h0
                  rw [hp0] at hpa
                  exact Parity.and_holds (p1 := .even) (p2 := .unknown) hpa trivial
                · exact Parity.and_holds hpa hpb
          · simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
            cases b with
            | imm kw =>
                simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
                dsimp only; split
                · rename_i h1
                  have hkw1 : kw &&& 1 = 1 := beq_iff_eq.mp h1
                  exact Parity.or_holds (p1 := .unknown) (p2 := .odd) trivial hkw1
                · rename_i hne1
                  have hkw0 : kw &&& 1 = 0 := by
                    rcases word_and_one_cases kw with h0 | h1
                    · exact h0
                    · exact absurd (beq_iff_eq.mpr h1) hne1
                  have h := Parity.or_holds (p2 := .even) hpa hkw0
                  generalize parityOfFuel fuel facts a = pa at h ⊢
                  cases pa <;> exact h
            | _ =>
                dsimp only; split
                · rename_i h1
                  have hp1 : parityOfFuel fuel facts a = .odd := beq_iff_eq.mp h1
                  rw [hp1] at hpa
                  exact Parity.or_holds (p1 := .odd) (p2 := .unknown) hpa trivial
                · exact Parity.or_holds hpa hpb
          · simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
            dsimp only; split
            · trivial
            · exact Parity.xor_bit hpa hpb
          · simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
            cases b with
            | imm kw =>
                simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
                dsimp only; split
                · rename_i h0
                  have hkw0 : kw &&& 1 = 0 := beq_iff_eq.mp h0
                  exact Parity.mul_holds (p1 := .unknown) (p2 := .even) trivial hkw0
                · rename_i hne0
                  have hkw1 : kw &&& 1 = 1 := by
                    rcases word_and_one_cases kw with h0 | h1
                    · exact absurd (beq_iff_eq.mpr h0) hne0
                    · exact h1
                  have h := Parity.mul_holds (p2 := .odd) hpa hkw1
                  generalize parityOfFuel fuel facts a = pa at h ⊢
                  cases pa <;> exact h
            | _ =>
                dsimp only; split
                · rename_i h0
                  have hp0 : parityOfFuel fuel facts a = .even := beq_iff_eq.mp h0
                  rw [hp0] at hpa
                  exact Parity.mul_holds (p1 := .even) (p2 := .unknown) hpa trivial
                · exact Parity.mul_holds hpa hpb
          · simp only [BinOp.eval, X86.Encode.truncate64, shiftMask, Option.some.injEq] at he; subst he
            cases b with
            | imm k =>
                simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
                dsimp only
                split
                · rename_i hnz
                  exact shl_nonzero_even va k (by simpa [bne] using hnz)
                · rename_i hz
                  have hk0 : k &&& 63 = 0 := by simpa [bne] using hz
                  rw [hk0, UInt64.shiftLeft_zero]; exact hpa
            | _ => trivial
      | select c w a b t f =>
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hv
          obtain ⟨va, _, vb, _, vt, ht, vf, hf, rfl⟩ := hv
          dsimp only; split
          · trivial
          · by_cases hc : c.holds w va vb = true
            · simp only [hc, ↓reduceIte]; exact Parity.join_holds_left (parityOfFuel_sound hfacts fuel ht)
            · simp only [hc]; exact Parity.join_holds_right (parityOfFuel_sound hfacts fuel hf)
      | _ => trivial

theorem parityOf_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts) {e : SymExpr} {v : Word}
    (hv : e.eval ρ ctx snaps = some v) : (parityOf facts e).Holds v :=
  parityOfFuel_sound hfacts 8 hv

/-! ### Odd-bit-2 unwrapping & even-`addC` overflow soundness -/

theorem unwrapOddBit2_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts)
    {c c' : Cond} {w w' : Width} {a b a' b' : SymExpr} {va vb : Word}
    (hu : unwrapOddBit2 facts c w a b = some (c', w', a', b'))
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb) :
    ∃ va' vb', a'.eval ρ ctx snaps = some va' ∧ b'.eval ρ ctx snaps = some vb' ∧
      c'.holds w' va' vb' = c.holds w va vb := by
  have hbit2 : ∀ (vx : Word), vx &&& 1 = 1 →
      ((vx &&& 3 == 1) = (vx &&& 2 == 0)) ∧ ((vx &&& 3 == 3) = (vx &&& 2 != 0)) := by
    intro vx hodd
    have h1 : vx.toNat % 2 = 1 := (word_and_one_iff_mod vx).2.1 hodd
    have h3 : (vx &&& 3).toNat = vx.toNat % 4 := by
      rw [UInt64.toNat_and, show (3 : Word).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have h2 : (vx &&& 2).toNat = if (vx.toNat / 2) % 2 = 1 then 2 else 0 := by
      have hbv : (vx &&& 2).toBitVec = (if vx.toBitVec.getLsbD 1 then (2 : Word).toBitVec else (0 : Word).toBitVec) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
        by_cases hi1 : i = 1
        · subst hi1; cases hx1 : vx.toBitVec.getLsbD 1 <;> decide
        · have h2f : (2#64).getLsbD i = false := by
            simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
            cases i with | zero => decide | succ j =>
              cases j with | zero => exact absurd rfl hi1 | succ m =>
                have : 2 / 2 ^ (m + 2) = 0 := Nat.div_eq_of_lt (by
                  have : 4 ≤ 2 ^ (m + 2) := by
                    calc 4 = 2 ^ 2 := rfl
                      _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
                  omega)
                simp [this]
          cases vx.toBitVec.getLsbD 1 <;> simp [h2f]
      have hbit1 : vx.toBitVec.getLsbD 1 = decide ((vx.toNat / 2) % 2 = 1) := by
        simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      rw [← UInt64.toNat_toBitVec, hbv, hbit1]
      by_cases hm : (vx.toNat / 2) % 2 = 1 <;> simp [hm]
    have h3eq1 : (vx &&& 3 = 1) ↔ (vx.toNat / 2) % 2 = 0 := by
      constructor
      · intro h; have := congrArg UInt64.toNat h; rw [h3] at this; change vx.toNat % 4 = 1 at this; omega
      · intro h; apply UInt64.toNat_inj.mp; rw [h3]; change vx.toNat % 4 = 1; omega
    have h3eq3 : (vx &&& 3 = 3) ↔ (vx.toNat / 2) % 2 = 1 := by
      constructor
      · intro h; have := congrArg UInt64.toNat h; rw [h3] at this; change vx.toNat % 4 = 3 at this; omega
      · intro h; apply UInt64.toNat_inj.mp; rw [h3]; change vx.toNat % 4 = 3; omega
    have h2eq0 : (vx &&& 2 = 0) ↔ (vx.toNat / 2) % 2 = 0 := by
      constructor
      · intro h; have := congrArg UInt64.toNat h; rw [h2] at this
        by_cases hm : (vx.toNat / 2) % 2 = 1
        · simp [hm] at this
        · omega
      · intro h; apply UInt64.toNat_inj.mp; rw [h2]; simp [show (vx.toNat / 2) % 2 ≠ 1 by omega]
    constructor
    · by_cases hm : (vx.toNat / 2) % 2 = 0
      · simp [h3eq1.2 hm, h2eq0.2 hm]
      · have hne1 : vx &&& 3 ≠ 1 := fun h => hm (h3eq1.1 h)
        have hne0 : vx &&& 2 ≠ 0 := fun h => hm (h2eq0.1 h)
        simp [beq_false_of_ne hne1, beq_false_of_ne hne0]
    · by_cases hm : (vx.toNat / 2) % 2 = 1
      · have hne0 : vx &&& 2 ≠ 0 := fun h => by have := h2eq0.1 h; omega
        simp [h3eq3.2 hm, hne0]
      · have hne3 : vx &&& 3 ≠ 3 := fun h => hm (h3eq3.1 h)
        have heq0 : vx &&& 2 = 0 := h2eq0.2 (by omega)
        simp [beq_false_of_ne hne3, heq0]
  unfold unwrapOddBit2 at hu
  split at hu
  · cases hu
  · rename_i hok
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, not_or, not_and,
      Classical.not_not] at hok
    obtain ⟨rfl, hc_eqne⟩ := hok
    have hce : c = .eq ∨ c = .ne := by
      by_cases h1 : c = .eq
      · exact .inl h1
      · exact .inr (hc_eqne h1)
    have hcheck : ∀ (e : SymExpr) (ve k : Word),
        e.eval ρ ctx snaps = some ve →
        (match e with
         | .bin .and .w64 x (.imm 3) =>
             if (k == 1 || k == 3) && parityOf facts x == .odd then
               let isTz := (c == .eq && k == 1) || (c == .ne && k == 3)
               some (if isTz then .tz else .tnz, .w64, x, .imm 2)
             else none
         | _ => none) = some (c', w', a', b') →
        ∃ va' vb', a'.eval ρ ctx snaps = some va' ∧ b'.eval ρ ctx snaps = some vb' ∧
          c'.holds w' va' vb' = c.holds .w64 ve k := by
      intro e ve k he hck
      split at hck
      · rename_i x
        split at hck
        · rename_i hg
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg
          obtain ⟨hk13, hodd_p⟩ := hg
          cases hck
          rw [SymExpr.eval] at he
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, BinOp.eval, X86.Encode.truncate64] at he
          obtain ⟨vx, hvx, _, h3eq, rfl⟩ := he
          simp only [SymExpr.eval, Option.some.injEq] at h3eq; subst h3eq
          have hodd : vx &&& 1 = 1 := by
            have hp := parityOf_sound hfacts hvx; rw [hodd_p] at hp; exact hp
          obtain ⟨hb1, hb3⟩ := hbit2 vx hodd
          refine ⟨vx, 2, hvx, rfl, ?_⟩
          rcases hce with rfl | rfl <;> rcases hk13 with rfl | rfl
          · simp [Cond.holds, X86.Encode.truncate64, hb1]
          · simp [Cond.holds, X86.Encode.truncate64, hb3]
          · simp [Cond.holds, X86.Encode.truncate64, bne, hb1]
          · simp [Cond.holds, X86.Encode.truncate64, bne, hb3]
        · cases hck
      · cases hck
    dsimp only at hu
    cases b with
    | imm k =>
        simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
        exact hcheck a va k ha hu
    | _ =>
        cases a with
        | imm k =>
            simp only [SymExpr.eval, Option.some.injEq] at ha; subst ha
            have hsw : c.holds .w64 k vb = c.holds .w64 vb k := by
              rcases hce with rfl | rfl
              · rw [← condSwap_holds]; rfl
              · rw [← condSwap_holds]; rfl
            rw [hsw]
            exact hcheck _ vb k hb hu
        | _ => cases hu

/-- If both `va` and `vb` are even 64-bit words, `(va + 1) + vb` overflows 2^64 iff `va + vb` does. -/
theorem addC_even_ovf_eq {va vb : Word} (ha : va &&& 1 = 0) (hb : vb &&& 1 = 0) :
    (Ovf.addC.eval (va + 1) vb).2 = (Ovf.addC.eval va vb).2 := by
  have ham : va.toNat % 2 = 0 := (word_and_one_iff_mod va).1.1 ha
  have hbm : vb.toNat % 2 = 0 := (word_and_one_iff_mod vb).1.1 hb
  have halt : va.toNat < 2 ^ 64 := va.toNat_lt_size
  have hblt : vb.toNat < 2 ^ 64 := vb.toNat_lt_size
  have ha1 : (va + 1).toNat = va.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  simp only [Ovf.eval, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, ha1]
  by_cases h : va.toNat + vb.toNat < 2 ^ 64
  · have h1 : va.toNat + 1 + vb.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h1]
    simp only [decide_eq_decide]; omega
  · have h1 : (va.toNat + vb.toNat) % 2 ^ 64 = va.toNat + vb.toNat - 2 ^ 64 := by
      have hdecomp : va.toNat + vb.toNat = (va.toNat + vb.toNat - 2 ^ 64) + 2 ^ 64 := by omega
      conv => lhs; rw [hdecomp]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (va.toNat + 1 + vb.toNat) % 2 ^ 64 = va.toNat + 1 + vb.toNat - 2 ^ 64 := by
      have hdecomp : va.toNat + 1 + vb.toNat = (va.toNat + 1 + vb.toNat - 2 ^ 64) + 2 ^ 64 := by omega
      conv => lhs; rw [hdecomp]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    simp only [decide_eq_decide]; omega

/-! ### Bitwise-OR bounds and interval soundness -/

private theorem bitvec_or_bounds :
    ∀ (w : Nat) (x y : BitVec w),
      x.toNat ≤ (x ||| y).toNat ∧ y.toNat ≤ (x ||| y).toNat ∧ (x ||| y).toNat ≤ x.toNat + y.toNat
  | 0, x, y => by
      have hx := x.isLt; have hy := y.isLt; have hxy := (x ||| y).isLt
      simp only [Nat.pow_zero] at hx hy hxy; omega
  | w + 1, x, y => by
      have hdecomp : ∀ (z : BitVec (w + 1)),
          z.toNat = (z.setWidth w).toNat + (if z.getLsbD w then 2 ^ w else 0) := by
        intro z
        have hlt := z.isLt
        rw [Nat.pow_succ] at hlt
        have hsw : (z.setWidth w).toNat = z.toNat % 2 ^ w := BitVec.toNat_setWidth w z
        have hbit : z.getLsbD w = decide (z.toNat / 2 ^ w % 2 = 1) := by
          simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
        have hq : z.toNat / 2 ^ w < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hdm := Nat.div_add_mod z.toNat (2 ^ w)
        rw [hsw, hbit]
        generalize z.toNat / 2 ^ w = q at hq hdm ⊢
        by_cases h1 : q = 1
        · rw [h1, Nat.mul_one] at hdm; simp [h1]; omega
        · have h0 : q = 0 := by omega
          rw [h0, Nat.mul_zero, Nat.zero_add] at hdm; simp [h0]; omega
      have hsw_or : (x ||| y).setWidth w = x.setWidth w ||| y.setWidth w := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [hi]
      obtain ⟨h1, h2, h3⟩ := bitvec_or_bounds w (x.setWidth w) (y.setWidth w)
      rw [hdecomp x, hdecomp y, hdecomp (x ||| y), hsw_or, BitVec.getLsbD_or]
      cases x.getLsbD w <;> cases y.getLsbD w <;>
        simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true] <;> omega

private theorem word_or_bounds (a b : Word) :
    a.toNat ≤ (a ||| b).toNat ∧ b.toNat ≤ (a ||| b).toNat ∧ (a ||| b).toNat ≤ a.toNat + b.toNat := by
  simpa [UInt64.toNat_toBitVec, UInt64.toBitVec_or] using bitvec_or_bounds 64 a.toBitVec b.toBitVec

theorem URange.inter_contains {r1 r2 : URange} {v : Word}
    (h1 : r1.Contains v) (h2 : r2.Contains v) : (r1.inter r2).Contains v := by
  simp only [URange.Contains, URange.inter] at h1 h2 ⊢
  omega

theorem URange.refineRight_contains {r : URange} {c : Cond} {k v : Word} {res : Bool}
    (hr : r.Contains v) (hc : c.holds .w64 v k = res) :
    (r.refineRight c k res).Contains v := by
  unfold URange.refineRight
  dsimp only
  have hc' : (if res then c else condNegate c).holds .w64 v k = true := by
    cases res
    · simp [condNegate_holds, hc]
    · simpa using hc
  have hv_lt : v.toNat < 2 ^ 64 := v.toNat_lt_size
  have hk_lt : k.toNat < 2 ^ 64 := k.toNat_lt_size
  generalize (if res then c else condNegate c) = c' at hc' ⊢
  cases c' <;> dsimp only <;> simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at hc'
  all_goals try exact hr
  · have := congrArg UInt64.toNat hc'
    exact URange.inter_contains hr (by simp only [URange.Contains]; omega)
  · have hne : v.toNat ≠ k.toNat := fun h => hc' (UInt64.toNat_inj.mp h)
    have hr' := hr
    simp only [URange.Contains] at hr'
    by_cases hlo : (r.lo == k.toNat && decide (k.toNat + 1 < 2 ^ 64)) = true
    · simp only [hlo, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlo
      exact URange.inter_contains hr (by simp only [URange.Contains]; omega)
    · simp only [hlo, Bool.false_eq_true, ↓reduceIte]
      by_cases hhi : (r.hi == k.toNat && decide (k.toNat > 0)) = true
      · simp only [hhi, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhi
        exact URange.inter_contains hr (by simp only [URange.Contains]; omega)
      · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
        exact hr
  · by_cases hk0 : (k.toNat == 0) = true
    · simp only [beq_iff_eq] at hk0; omega
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      exact URange.inter_contains hr (by simp only [URange.Contains]; omega)
  · exact URange.inter_contains hr (by simp only [URange.Contains]; omega)
  · by_cases hkmax : k.toNat + 1 ≥ 2 ^ 64
    · omega
    · simp only [hkmax, ↓reduceIte]
      exact URange.inter_contains hr (by simp only [URange.Contains]; omega)
  · exact URange.inter_contains hr (by simp only [URange.Contains]; omega)

theorem URange.refineNonImm_contains {r : URange} {c : Cond} {v v2 : Word} {res : Bool}
    (hr : r.Contains v) (hc : c.holds .w64 v v2 = res) :
    (r.refineNonImm c res).Contains v := by
  unfold URange.refineNonImm
  dsimp only
  have hc' : (if res then c else condNegate c).holds .w64 v v2 = true := by
    cases res
    · simp [condNegate_holds, hc]
    · simpa using hc
  have hv_lt : v.toNat < 2 ^ 64 := v.toNat_lt_size
  have hv2_lt : v2.toNat < 2 ^ 64 := v2.toNat_lt_size
  generalize (if res then c else condNegate c) = c' at hc' ⊢
  cases c' <;> simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq,
    UInt64.lt_iff_toNat_lt] at hc'
  all_goals try exact hr
  · exact URange.inter_contains hr (by simp only [URange.Contains]; omega)
  · exact URange.inter_contains hr (by simp only [URange.Contains]; omega)

theorem URange.refineParity_contains {r : URange} {p : Parity} {v : Word}
    (hr : r.Contains v) (hp : p.Holds v) : (r.refineParity p).Contains v := by
  simp only [URange.Contains] at hr
  unfold URange.refineParity
  have hok : ¬ (r.hi < r.lo) := by omega
  simp only [hok, ↓reduceIte]
  cases p with
  | unknown => exact hr
  | even =>
      have hm : v.toNat % 2 = 0 := (word_and_one_iff_mod v).1.1 hp
      simp only [URange.Contains]
      split <;> split <;> simp_all <;> omega
  | odd =>
      have hm : v.toNat % 2 = 1 := (word_and_one_iff_mod v).2.1 hp
      have hne0 : (r.hi == 0) = false := beq_false_of_ne (by omega)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, URange.Contains]
      split <;> split <;> simp_all <;> omega

private theorem uint64_add_eq_iff_sub (v d k : Word) : v + d = k ↔ v = k - d := by
  have hv := v.toNat_lt_size; have hd := d.toNat_lt_size; have hk := k.toNat_lt_size
  simp only [UInt64.size] at hv hd hk
  constructor
  · intro h
    apply UInt64.toNat_inj.mp
    have h1 : (v + d).toNat = k.toNat := congrArg UInt64.toNat h
    simp only [UInt64.toNat_add, UInt64.toNat_sub] at h1 ⊢
    omega
  · intro h
    apply UInt64.toNat_inj.mp
    have h1 : v.toNat = (k - d).toNat := congrArg UInt64.toNat h
    simp only [UInt64.toNat_add, UInt64.toNat_sub] at h1 ⊢
    omega

private theorem cond_eq_ne_add_sub {c : Cond} (hc : (c == .eq || c == .ne) = true)
    (v d k : Word) :
    c.holds .w64 (v + d) k = c.holds .w64 v (k - d) := by
  have heq := uint64_add_eq_iff_sub v d k
  cases c <;> simp at hc
  · simp only [Cond.holds, X86.Encode.truncate64]
    by_cases h : v = k - d
    · simp [h]
    · have h' : v + d ≠ k := fun hm => h (heq.mp hm)
      simp [beq_false_of_ne h, beq_false_of_ne h']
  · simp only [Cond.holds, X86.Encode.truncate64, bne]
    by_cases h : v = k - d
    · simp [h]
    · have h' : v + d ≠ k := fun hm => h (heq.mp hm)
      simp [beq_false_of_ne h, beq_false_of_ne h']

private theorem refineRangeFact_contains {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {e0 : SymExpr} {v : Word} {acc : URange} {f : PFact}
    (he0 : e0.eval ρ ctx snaps = some v) (hacc : acc.Contains v)
    (hf : f.Holds ρ ctx snaps) (hw : f.width = .w64) :
    (refineRangeFact e0 acc f).Contains v := by
  rcases f with ⟨fc, fw, fl, fr, fres⟩
  dsimp only at hw; subst hw
  obtain ⟨v1, v2, h1, h2, hcond⟩ := hf
  dsimp only at h1 h2 hcond
  have hnonImm : ∀ (l r : SymExpr),
      l.eval ρ ctx snaps = some v1 → r.eval ρ ctx snaps = some v2 →
      (let a1 := if l == e0 then acc.refineNonImm fc fres else acc
       if r == e0 then a1.refineNonImm (condSwap fc) fres else a1).Contains v := by
    intro l r hl' hr'
    have ha1 : (if l == e0 then acc.refineNonImm fc fres else acc).Contains v := by
      by_cases hle : (l == e0) = true
      · have hle' : l = e0 := by simpa using hle
        rw [hle', he0] at hl'; cases hl'
        simp only [hle, ↓reduceIte]
        exact URange.refineNonImm_contains hacc hcond
      · simp [hle, hacc]
    by_cases hre : (r == e0) = true
    · have hre' : r = e0 := by simpa using hre
      rw [hre', he0] at hr'; cases hr'
      simp only [hre, ↓reduceIte]
      rw [← condSwap_holds] at hcond
      exact URange.refineNonImm_contains ha1 hcond
    · simpa only [hre, Bool.false_eq_true, ↓reduceIte] using ha1
  have hrightImm : ∀ (l : SymExpr) (vl k : Word) (c' : Cond),
      l.eval ρ ctx snaps = some vl → c'.holds .w64 vl k = fres →
      (if l == e0 then acc.refineRight c' k fres
       else match l with
       | .bin .add .w64 l0 (.imm c) =>
           if (c' == .eq || c' == .ne) && l0 == e0 then acc.refineRight c' (k - c) fres
           else acc
       | _ => acc).Contains v := by
    intro l vl k c' hl' hcond'
    by_cases hle : (l == e0) = true
    · have hle' : l = e0 := by simpa using hle
      rw [hle', he0] at hl'; cases hl'
      simp only [hle, ↓reduceIte]
      exact URange.refineRight_contains hacc hcond'
    · simp only [hle, Bool.false_eq_true, ↓reduceIte]
      cases l with
      | bin o w l0 r0 =>
          cases o <;> cases w <;> cases r0 <;> try exact hacc
          rename_i c
          dsimp only
          by_cases hok : ((c' == .eq || c' == .ne) && l0 == e0) = true
          · simp only [hok, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            obtain ⟨hc, rfl⟩ := hok
            simp only [SymExpr.eval, Option.bind_eq_bind, he0, Option.bind_some,
              BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at hl'
            subst hl'
            rw [cond_eq_ne_add_sub hc] at hcond'
            exact URange.refineRight_contains hacc hcond'
          · simp [hok, hacc]
      | _ => exact hacc
  unfold refineRangeFact
  by_cases hcu : (!condUsesRanges fc) = true
  · simp only [hcu, ↓reduceIte]; exact hacc
  · simp only [hcu, Bool.false_eq_true, ↓reduceIte]
    cases fr with
    | imm k =>
        simp only [SymExpr.eval, Option.some.injEq] at h2; subst h2
        exact hrightImm fl v1 k fc h1 hcond
    | _ =>
        cases fl with
        | imm k =>
            simp only [SymExpr.eval, Option.some.injEq] at h1; subst h1
            have hcond' : (condSwap fc).holds .w64 v2 k = fres := by
              rw [condSwap_holds]; exact hcond
            have hsw : (fc == .eq || fc == .ne) = (condSwap fc == .eq || condSwap fc == .ne) := by
              cases fc <;> rfl
            have h := hrightImm _ v2 k (condSwap fc) h2 hcond'
            dsimp only at h ⊢
            try rw [← hsw] at h
            exact h
        | _ =>
            by_cases hord : (fc == .ult || fc == .ule || fc == .ugt || fc == .uge) = true
            · simp only [hord, ↓reduceIte]; exact hnonImm _ _ h1 h2
            · simp only [hord, Bool.false_eq_true, ↓reduceIte]; exact hacc

private theorem refineRangeFoldNoPar_contains {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    (e0 : SymExpr) (v : Word) (he0 : e0.eval ρ ctx snaps = some v) :
    ∀ (fs : List PFact) (acc : URange),
      FactsHold ρ ctx snaps fs → acc.Contains v →
      (fs.foldl (init := acc) fun acc f =>
        if f.width == .w64 then refineRangeFact e0 acc f else acc).Contains v
  | [], acc, _, hacc => hacc
  | f :: rest, acc, hfs, hacc => by
      simp only [List.foldl_cons]
      apply refineRangeFoldNoPar_contains e0 v he0 rest _ (fun f' hf' => hfs f' (by simp [hf']))
      by_cases hw : (f.width == .w64) = true
      · have hw' : f.width = .w64 := by simpa using hw
        simp only [hw, ↓reduceIte]
        exact refineRangeFact_contains he0 hacc (hfs f (by simp)) hw'
      · simp [hw, hacc]

private theorem refineRangeFold_contains {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    (e0 : SymExpr) (p : Parity) (v : Word) (he0 : e0.eval ρ ctx snaps = some v) (hp : p.Holds v) :
    ∀ (fs : List PFact) (acc : URange),
      FactsHold ρ ctx snaps fs → acc.Contains v →
      (fs.foldl (init := acc) fun acc f =>
        if f.width == .w64 then
          let acc' := refineRangeFact e0 acc f
          if acc' == acc then acc else acc'.refineParity p
        else acc).Contains v
  | [], acc, _, hacc => hacc
  | f :: rest, acc, hfs, hacc => by
      simp only [List.foldl_cons]
      apply refineRangeFold_contains e0 p v he0 hp rest _ (fun f' hf' => hfs f' (by simp [hf']))
      by_cases hw : (f.width == .w64) = true
      · have hw' : f.width = .w64 := by simpa using hw
        simp only [hw, ↓reduceIte]
        have hstep := refineRangeFact_contains he0 hacc (hfs f (by simp)) hw'
        split
        · exact hacc
        · exact URange.refineParity_contains hstep hp
      · simp [hw, hacc]

theorem refineRangeOnce_contains {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {facts : List PFact} {e : SymExpr} {p : Parity} {r0 : URange} {v : Word}
    (hfacts : FactsHold ρ ctx snaps facts) (he : e.eval ρ ctx snaps = some v)
    (hp : p.Holds v) (hr0 : r0.Contains v) :
    (refineRangeOnce facts e p r0).Contains v := by
  unfold refineRangeOnce
  split
  · exact refineRangeFoldNoPar_contains e v he facts r0 hfacts hr0
  · exact refineRangeFold_contains e p v he hp facts (r0.refineParity p) hfacts
      (URange.refineParity_contains hr0 hp)

theorem refineRangeN_contains {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {facts : List PFact} {e : SymExpr} {p : Parity} {v : Word}
    (hfacts : FactsHold ρ ctx snaps facts) (he : e.eval ρ ctx snaps = some v)
    (hp : p.Holds v) :
    ∀ (n : Nat) (r0 : URange), r0.Contains v → (refineRangeN n facts e p r0).Contains v
  | 0, _, hr0 => hr0
  | n + 1, r0, hr0 => by
      unfold refineRangeN
      dsimp only
      split
      · exact hr0
      · exact refineRangeN_contains hfacts he hp n _ (refineRangeOnce_contains hfacts he hp hr0)

/-- `n` unconditional passes of `refineRangeOnce`. -/
def refineRangeIter (facts : List PFact) (e : SymExpr) (p : Parity) : Nat → URange → URange
  | 0, r => r
  | n + 1, r => refineRangeIter facts e p n (refineRangeOnce facts e p r)

private theorem refineRangeIter_fixed (facts : List PFact) (e : SymExpr) (p : Parity) (r : URange)
    (h : refineRangeOnce facts e p r = r) : ∀ n, refineRangeIter facts e p n r = r
  | 0 => rfl
  | n + 1 => by
      show refineRangeIter facts e p n (refineRangeOnce facts e p r) = r
      rw [h]; exact refineRangeIter_fixed facts e p r h n

/-- `refineRangeN n` returns what `n` unconditional passes of `refineRangeOnce` return. -/
theorem refineRangeN_eq_iter (facts : List PFact) (e : SymExpr) (p : Parity) :
    ∀ (n : Nat) (r : URange), refineRangeN n facts e p r = refineRangeIter facts e p n r
  | 0, _ => rfl
  | n + 1, r => by
      unfold refineRangeN
      dsimp only
      show _ = refineRangeIter facts e p n (refineRangeOnce facts e p r)
      split
      · rename_i h
        rw [h]
        exact (refineRangeIter_fixed facts e p r h n).symm
      · exact refineRangeN_eq_iter facts e p n _

theorem directRangeOf_contains {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {facts : List PFact} {e : SymExpr} {v : Word}
    (hfacts : FactsHold ρ ctx snaps facts) (he : e.eval ρ ctx snaps = some v) :
    (directRangeOf facts e).Contains v := by
  cases e with
  | imm w =>
      simp only [SymExpr.eval, Option.some.injEq] at he; subst he
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | _ =>
      unfold directRangeOf
      have hp := parityOf_sound hfacts he
      apply refineRangeN_contains hfacts he hp 4
      simp only [URange.Contains]
      have := v.toNat_lt_size; simp [UInt64.size] at this; omega

private theorem refineSumFact_contains {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {facts : List PFact} {e : SymExpr} {v : Word} {acc : URange} {f : PFact}
    (hfacts : FactsHold ρ ctx snaps facts) (he : e.eval ρ ctx snaps = some v)
    (hacc : acc.Contains v) (hf : f.Holds ρ ctx snaps) :
    (refineSumFact facts e acc f).Contains v := by
  unfold refineSumFact
  by_cases hskip : (f.width != .w64 || f.cond != .eq || !f.result) = true
  · simp [hskip, hacc]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    have hwf : f.width = .w64 := by
      cases hw : f.width <;> simp_all
    have hcf : f.cond = .eq := by
      cases hc : f.cond <;> simp_all
    have hrf : f.result = true := by
      cases hr : f.result <;> simp_all
    obtain ⟨v1, v2, h1, h2, hcond⟩ := hf
    rw [hwf, hcf, hrf] at hcond
    simp only [Cond.holds, X86.Encode.truncate64, beq_iff_eq] at hcond
    have htry : ∀ (lhs : SymExpr) (vl k : Word),
        lhs.eval ρ ctx snaps = some vl → vl = k →
        (match lhs with
         | .bin .add .w64 a b =>
             let other? : Option SymExpr :=
               if a == e then some b else if b == e then some a else none
             match other? with
             | none => acc
             | some other =>
                 let ro := directRangeOf facts other
                 if acc.hi < acc.lo || ro.hi < ro.lo then acc
                 else if acc.hi + ro.hi < 2 ^ 64 then
                   let kn := k.toNat
                   if kn < ro.lo then ⟨1, 0⟩
                   else
                     let lo' := if ro.hi ≤ kn then kn - ro.hi else 0
                     let hi' := kn - ro.lo
                     acc.inter ⟨lo', hi'⟩
                 else acc
         | _ => acc).Contains v := by
      intro lhs vl k hlhs hvk
      cases lhs with
      | bin o w a b =>
          cases o <;> cases w <;> try exact hacc
          dsimp only
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at hlhs
          obtain ⟨va, ha, vb, hb, rfl⟩ := hlhs
          have hpair : ∀ (other : SymExpr) (vo : Word),
              other.eval ρ ctx snaps = some vo → v + vo = k →
              (let ro := directRangeOf facts other
               if acc.hi < acc.lo || ro.hi < ro.lo then acc
               else if acc.hi + ro.hi < 2 ^ 64 then
                 let kn := k.toNat
                 if kn < ro.lo then ⟨1, 0⟩
                 else
                   let lo' := if ro.hi ≤ kn then kn - ro.hi else 0
                   let hi' := kn - ro.lo
                   acc.inter ⟨lo', hi'⟩
               else acc).Contains v := by
            intro other vo hvo hsum
            dsimp only
            have hro := directRangeOf_contains hfacts hvo
            split
            · exact hacc
            · split
              · rename_i hlt
                have haddNat : v.toNat + vo.toNat = k.toNat := by
                  have h1 := congrArg UInt64.toNat hsum
                  rw [UInt64.toNat_add] at h1
                  simp only [URange.Contains] at hacc hro
                  rw [Nat.mod_eq_of_lt (by omega)] at h1
                  exact h1
                simp only [URange.Contains] at hacc hro
                split
                · omega
                · refine URange.inter_contains hacc ?_
                  simp only [URange.Contains]
                  split <;> omega
              · exact hacc
          by_cases hae : (a == e) = true
          · simp only [hae, ↓reduceIte]
            have hEq : a = e := by simpa using hae
            rw [hEq, he] at ha; cases ha
            exact hpair b vb hb hvk
          · simp only [hae, Bool.false_eq_true, ↓reduceIte]
            by_cases hbe : (b == e) = true
            · simp only [hbe, ↓reduceIte]
              have hEq : b = e := by simpa using hbe
              rw [hEq, he] at hb; cases hb
              exact hpair a va ha (by rw [UInt64.add_comm]; exact hvk)
            · simp [hbe, hacc]
      | _ => exact hacc
    cases hfr : f.rhs with
    | imm k =>
        rw [hfr] at h2; simp only [SymExpr.eval, Option.some.injEq] at h2; subst h2
        exact htry f.lhs v1 k h1 hcond
    | _ =>
        cases hfl : f.lhs with
        | imm k =>
            rw [hfl] at h1; simp only [SymExpr.eval, Option.some.injEq] at h1; subst h1
            rw [hfr] at h2
            exact htry _ v2 k h2 hcond.symm
        | _ => exact hacc

private theorem refineSumFoldNoPar_contains {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    (facts : List PFact) (e : SymExpr) (v : Word)
    (hfacts : FactsHold ρ ctx snaps facts) (he : e.eval ρ ctx snaps = some v) :
    ∀ (fs : List PFact) (acc : URange),
      FactsHold ρ ctx snaps fs → acc.Contains v →
      (fs.foldl (init := acc) fun acc f => refineSumFact facts e acc f).Contains v
  | [], acc, _, hacc => hacc
  | f :: rest, acc, hfs, hacc => by
      simp only [List.foldl_cons]
      apply refineSumFoldNoPar_contains facts e v hfacts he rest _ (fun f' hf' => hfs f' (by simp [hf']))
      exact refineSumFact_contains hfacts he hacc (hfs f (by simp))

private theorem refineSumFold_contains {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    (facts : List PFact) (e : SymExpr) (p : Parity) (v : Word)
    (hfacts : FactsHold ρ ctx snaps facts) (he : e.eval ρ ctx snaps = some v) (hp : p.Holds v) :
    ∀ (fs : List PFact) (acc : URange),
      FactsHold ρ ctx snaps fs → acc.Contains v →
      (fs.foldl (init := acc) fun acc f =>
        let acc' := refineSumFact facts e acc f
        if acc' == acc then acc else acc'.refineParity p).Contains v
  | [], acc, _, hacc => hacc
  | f :: rest, acc, hfs, hacc => by
      simp only [List.foldl_cons]
      apply refineSumFold_contains facts e p v hfacts he hp rest _ (fun f' hf' => hfs f' (by simp [hf']))
      have hstep := refineSumFact_contains hfacts he hacc (hfs f (by simp))
      split
      · exact hacc
      · exact URange.refineParity_contains hstep hp

theorem refineSumFacts_contains {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {facts : List PFact} {e : SymExpr} {p : Parity} {r0 : URange} {v : Word}
    (hfacts : FactsHold ρ ctx snaps facts) (he : e.eval ρ ctx snaps = some v)
    (hp : p.Holds v) (hr0 : r0.Contains v) :
    (refineSumFacts facts e p r0).Contains v := by
  unfold refineSumFacts
  split
  · exact refineSumFoldNoPar_contains facts e v hfacts he facts r0 hfacts hr0
  · exact URange.refineParity_contains
      (refineSumFold_contains facts e p v hfacts he hp facts r0 hfacts hr0) hp

theorem hiBitsMask_and_self {v : Word} {hi : Nat} (hv : v.toNat ≤ hi) :
    v &&& hiBitsMask hi = v := by
  unfold hiBitsMask
  split
  · rename_i h0
    have h0' : hi = 0 := by simpa using h0
    have hv0 : v = 0 := UInt64.toNat_inj.mp (by simp only [UInt64.toNat_zero]; omega)
    subst hv0; simp
  · split
    · exact X86.Encode.truncate64 v
    · rename_i hne0 hlt
      have hne0' : hi ≠ 0 := by simpa using hne0
      have hhi_lt : hi < 2 ^ 63 := Nat.lt_of_not_le hlt
      have hk_le : hi.log2 + 1 ≤ 63 := by
        have hlt63 : hi.log2 < 63 := (Nat.log2_lt hne0').mpr hhi_lt
        omega
      have hv_lt : v.toNat < 2 ^ (hi.log2 + 1) :=
        Nat.lt_of_le_of_lt hv ((Nat.log2_lt hne0').mp (Nat.lt_succ_self hi.log2))
      have hpow_le : 2 ^ (hi.log2 + 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) hk_le
      have hmask_lt : 2 ^ (hi.log2 + 1) - 1 < UInt64.size := by
        simp [UInt64.size]; omega
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hmask_lt,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv_lt]

theorem word_bit_false_of_lt_pow2 {v : Word} {k i : Nat} (hv : v.toNat < 2 ^ k) (hi : k ≤ i) :
    v.toBitVec.getLsbD i = false := by
  show Nat.testBit v.toNat i = false
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  rw [Nat.div_eq_of_lt (by omega)]; rfl

private theorem word_or_and_distrib (a b m : Word) : (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases m.toBitVec.getLsbD i <;> rfl

private theorem word_xor_and_distrib (a b m : Word) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases m.toBitVec.getLsbD i <;> rfl

theorem word_or_le_hiBitsMask {a b : Word} {hi : Nat} (ha : a.toNat ≤ hi) (hb : b.toNat ≤ hi) :
    (a ||| b).toNat ≤ (hiBitsMask hi).toNat := by
  have hba : (a ||| b) &&& hiBitsMask hi = a ||| b := by
    rw [word_or_and_distrib, hiBitsMask_and_self ha, hiBitsMask_and_self hb]
  rw [← hba, UInt64.toNat_and]
  exact Nat.and_le_right

theorem word_xor_le_hiBitsMask {a b : Word} {hi : Nat} (ha : a.toNat ≤ hi) (hb : b.toNat ≤ hi) :
    (a ^^^ b).toNat ≤ (hiBitsMask hi).toNat := by
  have hba : (a ^^^ b) &&& hiBitsMask hi = a ^^^ b := by
    rw [word_xor_and_distrib, hiBitsMask_and_self ha, hiBitsMask_and_self hb]
  rw [← hba, UInt64.toNat_and]
  exact Nat.and_le_right

theorem loadWord_zero_le_mask {mem : X86.Memory} {w : Width} {addr v : Word}
    (h : loadWord mem w .zero addr = some v) : v.toNat ≤ w.mask.toNat := by
  unfold loadWord at h
  cases hr : mem.read? w addr with
  | error _ => rw [hr] at h; cases h
  | ok val =>
      rw [hr] at h; cases h
      unfold X86.Memory.read? at hr
      split at hr
      · cases hr
        have htr : w.truncate (mem.read w addr) = mem.read w addr := by
          apply UInt64.toBitVec_inj.mp
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          have hle : w.bytes ≤ 8 := by cases w <;> decide
          rw [X86.Memory.read, X86.Encode.truncate_bits, BitVec.getLsbD_setWidth,
            X86.MemWord.width_bytes_bits]
          have hrb := X86.MemWord.readLittle_bit mem addr w.bytes i hle
          by_cases hlt : i < 8 * w.bytes
          · simp [hlt, hi]
          · simp [hlt, hrb]
        rw [← htr]
        simp only [X86.Width.truncate, UInt64.toNat_and]
        exact Nat.and_le_right
      · cases hr

theorem rangeOfCore_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts) :
    ∀ (fuel : Nat) {e : SymExpr} {v : Word}, e.eval ρ ctx snaps = some v → (rangeOfCore fuel facts e).Contains v
  | 0, _, v, _ => by
      simp only [rangeOfCore, URange.Contains]; have := v.toNat_lt_size; simp [UInt64.size] at this; omega
  | fuel + 1, e, v, hv => by
      have hfull : (URange.mk 0 (2 ^ 64 - 1)).Contains v := by
        simp only [URange.Contains]; have := v.toNat_lt_size; simp [UInt64.size] at this; omega
      unfold rangeOfCore
      cases e with
      | imm w =>
          simp only [SymExpr.eval, Option.some.injEq] at hv; subst hv
          exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | reg x =>
          have hp := parityOfFuel_sound hfacts 2 hv
          exact refineSumFacts_contains hfacts hv hp (refineRangeN_contains hfacts hv hp 2 _ hfull)
      | load s w ext a =>
          cases ext with
          | zero =>
              simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
              obtain ⟨va, _, hld⟩ := hv
              exact ⟨Nat.zero_le _, loadWord_zero_le_mask hld⟩
          | sign => exact hfull
      | bin o w a b =>
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨va, ha, vb, hb, he⟩ := hv
          have hra := rangeOfCore_sound hfacts fuel ha
          have hrb := rangeOfCore_sound hfacts fuel hb
          cases o <;> cases w <;> try exact hfull
          · -- add .w64
            simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
            dsimp only
            split
            · rename_i hlt
              simp only [URange.Contains, UInt64.toNat_add] at hra hrb ⊢
              rw [Nat.mod_eq_of_lt (by omega)]
              omega
            · cases b with
              | imm k =>
                  simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
                  dsimp only
                  split
                  · rename_i hneg
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hneg
                    simp only [URange.Contains, UInt64.toNat_add] at hra ⊢
                    have hlt_k : k.toNat < 2 ^ 64 := k.toNat_lt_size
                    have hmod : (va.toNat + k.toNat) % 2 ^ 64 = va.toNat - (2 ^ 64 - k.toNat) := by
                      have h1 : va.toNat + k.toNat = (va.toNat - (2 ^ 64 - k.toNat)) + 2 ^ 64 := by omega
                      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    rw [hmod]; omega
                  · exact hfull
              | _ => exact hfull
          · -- sub .w64
            simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
            dsimp only
            split
            · rename_i hle
              simp only [URange.Contains] at hra hrb ⊢
              rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]
              omega
            · exact hfull
          · -- and .w64
            simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
            simp only [URange.Contains, UInt64.toNat_and] at hra hrb ⊢
            exact ⟨Nat.zero_le _, Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left hra.2, Nat.le_trans Nat.and_le_right hrb.2⟩⟩
          · -- or .w64
            simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
            obtain ⟨hlo1, hlo2, _⟩ := word_or_bounds va vb
            simp only [URange.Contains] at hra hrb ⊢
            refine ⟨by omega, word_or_le_hiBitsMask (Nat.le_trans hra.2 (Nat.le_max_left _ _))
              (Nat.le_trans hrb.2 (Nat.le_max_right _ _))⟩
          · -- xor .w64
            simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
            simp only [URange.Contains] at hra hrb ⊢
            refine ⟨Nat.zero_le _, word_xor_le_hiBitsMask (Nat.le_trans hra.2 (Nat.le_max_left _ _))
              (Nat.le_trans hrb.2 (Nat.le_max_right _ _))⟩
          · -- mul .w64
            simp only [BinOp.eval, X86.Encode.truncate64, Option.some.injEq] at he; subst he
            dsimp only
            split
            · rename_i hlt
              simp only [URange.Contains, UInt64.toNat_mul] at hra hrb ⊢
              have hprod : va.toNat * vb.toNat ≤ (rangeOfCore fuel facts a).hi * (rangeOfCore fuel facts b).hi :=
                Nat.mul_le_mul hra.2 hrb.2
              rw [Nat.mod_eq_of_lt (by omega)]
              exact ⟨Nat.mul_le_mul hra.1 hrb.1, hprod⟩
            · exact hfull
          · -- shl .w64
            simp only [BinOp.eval, X86.Encode.truncate64, shiftMask, Option.some.injEq] at he; subst he
            cases b with
            | imm k =>
                simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
                dsimp only
                split
                · rename_i hlt
                  have hc : (k &&& 63).toNat < 64 := masked_lt .w64 k
                  simp only [URange.Contains, toNat_shl_word hc] at hra ⊢
                  have hprod : va.toNat * 2 ^ (k &&& 63).toNat ≤ (rangeOfCore fuel facts a).hi * 2 ^ (k &&& 63).toNat :=
                    Nat.mul_le_mul_right _ hra.2
                  rw [Nat.mod_eq_of_lt (by omega)]
                  exact ⟨Nat.mul_le_mul_right _ hra.1, hprod⟩
                · exact hfull
            | _ => exact hfull
          · -- shr .w64
            simp only [BinOp.eval, X86.Encode.truncate64, shiftMask, Option.some.injEq] at he; subst he
            cases b with
            | imm k =>
                simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
                have hc : (k &&& 63).toNat < 64 := masked_lt .w64 k
                simp only [URange.Contains, toNat_shr_word hc] at hra ⊢
                exact ⟨Nat.div_le_div_right hra.1, Nat.div_le_div_right hra.2⟩
            | _ => exact hfull
          · -- rol .w32
            simp only [BinOp.eval, Option.some.injEq] at he; subst he
            unfold rolWord; dsimp only
            split
            · simp only [URange.Contains, X86.Width.truncate, X86.Width.mask, UInt64.toNat_and]
              exact ⟨Nat.zero_le _, Nat.and_le_right⟩
            · simp only [URange.Contains, X86.Width.truncate, X86.Width.mask, UInt64.toNat_and]
              exact ⟨Nat.zero_le _, Nat.and_le_right⟩
          · -- ror .w32
            simp only [BinOp.eval, Option.some.injEq] at he; subst he
            unfold rorWord; dsimp only
            split
            · simp only [URange.Contains, X86.Width.truncate, X86.Width.mask, UInt64.toNat_and]
              exact ⟨Nat.zero_le _, Nat.and_le_right⟩
            · simp only [URange.Contains, X86.Width.truncate, X86.Width.mask, UInt64.toNat_and]
              exact ⟨Nat.zero_le _, Nat.and_le_right⟩
      | select c w a b t f =>
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hv
          obtain ⟨va, _, vb, _, vt, ht, vf, hf, rfl⟩ := hv
          have hrt := rangeOfCore_sound hfacts fuel ht
          have hrf := rangeOfCore_sound hfacts fuel hf
          simp only [URange.Contains] at hrt hrf ⊢
          cases hc : c.holds w va vb <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      | _ => exact hfull

theorem rangeOf_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts) {e : SymExpr} {v : Word}
    (hv : e.eval ρ ctx snaps = some v) : (rangeOf facts e).Contains v := by
  cases e with
  | imm w =>
      simp only [SymExpr.eval, Option.some.injEq] at hv; subst hv
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | _ =>
      unfold rangeOf
      have hp := parityOf_sound hfacts hv
      exact refineSumFacts_contains hfacts hv hp
        (refineRangeN_contains hfacts hv hp 6 _ (rangeOfCore_sound hfacts 4 hv))

private theorem even_add_one_shr {v s : Word} (hev : v &&& 1 = 0)
    (hs_pos : 0 < s.toNat) (hs_lt : s.toNat < 64) :
    (v + 1) >>> s = v >>> s := by
  have hev_n : v.toNat % 2 = 0 := by
    have := congrArg UInt64.toNat hev
    rw [UInt64.toNat_and, show (1 : Word).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at this
    simpa using this
  have hv_lt : v.toNat < 2 ^ 64 := v.toNat_lt_size
  have hv1 : (v + 1).toNat = v.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have hpow : 2 ^ s.toNat = 2 * 2 ^ (s.toNat - 1) := by
    conv => lhs; rw [show s.toNat = (s.toNat - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  apply UInt64.toNat_inj.mp
  rw [toNat_shr_word hs_lt, toNat_shr_word hs_lt, hv1, hpow,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  congr 1; omega

theorem factMatches_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {f : PFact}
    {c : Cond} {w : Width} {a b : SymExpr} {va vb : Word} {res : Bool}
    (hf : f.Holds ρ ctx snaps) (hm : factMatches f c w a b = some res)
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb) :
    c.holds w va vb = res := by
  obtain ⟨v1, v2, h1, h2, hcond⟩ := hf
  have hsw : f.width = w →
      (match (if f.cond == condSwap c then some f.result
              else if f.cond == condNegate (condSwap c) then some (!f.result)
              else none) with
       | some rs => if f.lhs == b && f.rhs == a then some rs else none
       | none => none) = some res → c.holds w va vb = res := by
    intro hw hms
    rw [hw] at hcond
    by_cases hc1 : (f.cond == condSwap c) = true
    · have hc' : f.cond = condSwap c := beq_iff_eq.mp hc1
      simp only [hc1, ↓reduceIte] at hms
      split at hms
      · rename_i hrl
        simp only [Bool.and_eq_true, beq_iff_eq] at hrl
        obtain ⟨hl, hr⟩ := hrl
        rw [hl, hb] at h1; cases h1
        rw [hr, ha] at h2; cases h2
        cases hms; rw [hc', condSwap_holds] at hcond; exact hcond
      · cases hms
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hms
      by_cases hc2 : (f.cond == condNegate (condSwap c)) = true
      · have hc' : f.cond = condNegate (condSwap c) := beq_iff_eq.mp hc2
        simp only [hc2, ↓reduceIte] at hms
        split at hms
        · rename_i hrl
          simp only [Bool.and_eq_true, beq_iff_eq] at hrl
          obtain ⟨hl, hr⟩ := hrl
          rw [hl, hb] at h1; cases h1
          rw [hr, ha] at h2; cases h2
          cases hms; rw [hc', condNegate_holds, condSwap_holds] at hcond
          cases hcv : c.holds w va vb <;> cases hr1 : f.result <;> simp_all
        · cases hms
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hms; cases hms
  unfold factMatches at hm
  split at hm
  · cases hm
  · rename_i hwn
    have hw : f.width = w := by simpa using hwn
    dsimp only at hm
    by_cases hc1 : (f.cond == c) = true
    · have hc' : f.cond = c := beq_iff_eq.mp hc1
      simp only [hc1, ↓reduceIte] at hm
      split at hm
      · rename_i hlr
        simp only [Bool.and_eq_true, beq_iff_eq] at hlr
        obtain ⟨hl, hr⟩ := hlr
        rw [hl, ha] at h1; cases h1
        rw [hr, hb] at h2; cases h2
        cases hm; rw [hw, hc'] at hcond; exact hcond
      · exact hsw hw hm
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hm
      by_cases hc2 : (f.cond == condNegate c) = true
      · have hc' : f.cond = condNegate c := beq_iff_eq.mp hc2
        simp only [hc2, ↓reduceIte] at hm
        split at hm
        · rename_i hlr
          simp only [Bool.and_eq_true, beq_iff_eq] at hlr
          obtain ⟨hl, hr⟩ := hlr
          rw [hl, ha] at h1; cases h1
          rw [hr, hb] at h2; cases h2
          cases hm; rw [hw, hc', condNegate_holds] at hcond
          cases hcv : c.holds w va vb <;> cases hr1 : f.result <;> simp_all
        · exact hsw hw hm
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hm
        exact hsw hw hm

theorem condFromRanges_sound {c : Cond} {ra rb : URange} {va vb : Word} {res : Bool}
    (h : condFromRanges c ra rb = some res) (ha : ra.Contains va) (hb : rb.Contains vb) :
    c.holds .w64 va vb = res := by
  unfold condFromRanges at h
  simp only [URange.Contains] at ha hb
  have hok : (decide (ra.hi < ra.lo) || decide (rb.hi < rb.lo)) = false := by simp; omega
  rw [hok] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases c with
  | eq =>
      dsimp only at h; simp only [Cond.holds, X86.Encode.truncate64]
      split at h
      · rename_i h1; cases h; simp only [Bool.and_eq_true, beq_iff_eq] at h1 ⊢
        apply UInt64.toNat_inj.mp; omega
      · split at h
        · rename_i h2; cases h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
          rw [beq_eq_false_iff_ne]; intro heq; have := congrArg UInt64.toNat heq; omega
        · cases h
  | ne =>
      dsimp only at h; simp only [Cond.holds, X86.Encode.truncate64]
      split at h
      · rename_i h1; cases h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        simp only [bne, Bool.not_eq_true', beq_eq_false_iff_ne]
        intro heq; have := congrArg UInt64.toNat heq; omega
      · split at h
        · rename_i h2; cases h; simp only [Bool.and_eq_true, beq_iff_eq] at h2
          simp only [bne, Bool.not_eq_false', beq_iff_eq]
          apply UInt64.toNat_inj.mp; omega
        · cases h
  | ult =>
      dsimp only at h; simp only [Cond.holds, X86.Encode.truncate64, UInt64.lt_iff_toNat_lt]
      split at h
      · cases h; simp; omega
      · split at h
        · cases h; simp; omega
        · cases h
  | ule =>
      dsimp only at h; simp only [Cond.holds, X86.Encode.truncate64, UInt64.le_iff_toNat_le]
      split at h
      · cases h; simp; omega
      · split at h
        · cases h; simp; omega
        · cases h
  | ugt =>
      dsimp only at h; simp only [Cond.holds, X86.Encode.truncate64, UInt64.lt_iff_toNat_lt]
      split at h
      · cases h; simp; omega
      · split at h
        · cases h; simp; omega
        · cases h
  | uge =>
      dsimp only at h; simp only [Cond.holds, X86.Encode.truncate64, UInt64.le_iff_toNat_le]
      split at h
      · cases h; simp; omega
      · split at h
        · cases h; simp; omega
        · cases h
  | slt | sle | sgt | sge | tz | tnz => cases h

theorem transHiOfCore_le {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {e : SymExpr} {v : Word} {hi0 : Nat}
    (hfacts : FactsHold ρ ctx snaps facts) (he : e.eval ρ ctx snaps = some v)
    (h0 : v.toNat ≤ hi0) :
    v.toNat ≤ transHiOfCore facts e hi0 := by
  unfold transHiOfCore
  have hstep : ∀ (fs : List PFact) (acc : Nat),
      (∀ f ∈ fs, f.Holds ρ ctx snaps) → v.toNat ≤ acc →
      v.toNat ≤ fs.foldl (init := acc) (fun acc f =>
        if f.width != .w64 then acc
        else
          let chk (strict : Bool) (m : SymExpr) : Nat :=
            let rm := directRangeOf facts m
            if rm.lo ≤ rm.hi then
              if strict then
                if rm.hi > 0 then min acc (rm.hi - 1) else acc
              else min acc rm.hi
            else acc
          match f.cond, f.result with
          | .ult, true => if f.lhs == e then chk true f.rhs else acc
          | .ule, true => if f.lhs == e then chk false f.rhs else acc
          | .ugt, true => if f.rhs == e then chk true f.lhs else acc
          | .uge, true => if f.rhs == e then chk false f.lhs else acc
          | .uge, false => if f.lhs == e then chk true f.rhs else acc
          | .ugt, false => if f.lhs == e then chk false f.rhs else acc
          | .ule, false => if f.rhs == e then chk true f.lhs else acc
          | .ult, false => if f.rhs == e then chk false f.lhs else acc
          | _, _ => acc) := by
    intro fs
    induction fs with
    | nil => intro acc _ hacc; exact hacc
    | cons f rest ih =>
        intro acc hfs hacc
        simp only [List.foldl_cons]
        apply ih
        · intro g hg; exact hfs g (List.mem_cons_of_mem f hg)
        · have hf := hfs f List.mem_cons_self
          have hchk : ∀ (strict : Bool) (m : SymExpr) (vm : Word),
              m.eval ρ ctx snaps = some vm →
              (if strict then v.toNat < vm.toNat else v.toNat ≤ vm.toNat) →
              v.toNat ≤ (let rm := directRangeOf facts m
                if rm.lo ≤ rm.hi then
                  if strict then
                    if rm.hi > 0 then min acc (rm.hi - 1) else acc
                  else min acc rm.hi
                else acc) := by
            intro strict m vm hvm hrel
            have hrm := directRangeOf_contains hfacts hvm
            simp only [URange.Contains] at hrm
            dsimp only
            split
            · cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrel ⊢
              · omega
              · split <;> omega
            · exact hacc
          rcases hf with ⟨vl, vr, hvl, hvr, hcond⟩
          cases hw : f.width with
          | w64 =>
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              rw [hw] at hcond
              cases hc : f.cond <;> cases hr : f.result <;> dsimp only <;>
                rw [hc, hr] at hcond <;>
                simp only [Cond.holds, X86.Encode.truncate64,
                  UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
                  decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt, Nat.not_le] at hcond <;>
                try exact hacc
              -- (ult, false)
              · split
                · rename_i heq; have := beq_iff_eq.mp heq; subst this
                  rw [he] at hvr; cases hvr
                  exact hchk false f.lhs vl hvl (by simpa using hcond)
                · exact hacc
              -- (ult, true)
              · split
                · rename_i heq; have := beq_iff_eq.mp heq; subst this
                  rw [he] at hvl; cases hvl
                  exact hchk true f.rhs vr hvr (by simpa using hcond)
                · exact hacc
              -- (ule, false)
              · split
                · rename_i heq; have := beq_iff_eq.mp heq; subst this
                  rw [he] at hvr; cases hvr
                  exact hchk true f.lhs vl hvl (by simpa using hcond)
                · exact hacc
              -- (ule, true)
              · split
                · rename_i heq; have := beq_iff_eq.mp heq; subst this
                  rw [he] at hvl; cases hvl
                  exact hchk false f.rhs vr hvr (by simpa using hcond)
                · exact hacc
              -- (ugt, false)
              · split
                · rename_i heq; have := beq_iff_eq.mp heq; subst this
                  rw [he] at hvl; cases hvl
                  exact hchk false f.rhs vr hvr (by simpa using hcond)
                · exact hacc
              -- (ugt, true)
              · split
                · rename_i heq; have := beq_iff_eq.mp heq; subst this
                  rw [he] at hvr; cases hvr
                  exact hchk true f.lhs vl hvl (by simpa using hcond)
                · exact hacc
              -- (uge, false)
              · split
                · rename_i heq; have := beq_iff_eq.mp heq; subst this
                  rw [he] at hvl; cases hvl
                  exact hchk true f.rhs vr hvr (by simpa using hcond)
                · exact hacc
              -- (uge, true)
              · split
                · rename_i heq; have := beq_iff_eq.mp heq; subst this
                  rw [he] at hvr; cases hvr
                  exact hchk false f.lhs vl hvl (by simpa using hcond)
                · exact hacc
          | w8 | w16 | w32 =>
              simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
              exact hacc
  exact hstep facts hi0 hfacts h0

theorem SymExpr.normFactsFuel_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts) :
    ∀ (fuel : Nat) {e : SymExpr} {v : Word}, e.eval ρ ctx snaps = some v →
      (e.normFactsFuel fuel facts).eval ρ ctx snaps = some v
  | 0, _, _, h => h
  | fuel + 1, .reg _, _, h => h
  | fuel + 1, .imm _, _, h => h
  | fuel + 1, .ctx, _, h => h
  | fuel + 1, .bin o w a b, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, ho⟩ := h
      have hres : (mkBin o w (a.normFactsFuel fuel facts) (b.normFactsFuel fuel facts)).eval ρ ctx snaps = some v :=
        mkBin_sound (normFactsFuel_sound hfacts fuel ha) (normFactsFuel_sound hfacts fuel hb) ho
      unfold SymExpr.normFactsFuel
      dsimp only
      generalize hmk : mkBin o w (a.normFactsFuel fuel facts) (b.normFactsFuel fuel facts) = res at hres ⊢
      split
      · rename_i x
        split
        · rename_i hodd_b
          have hodd_p : parityOf facts x = .odd := by simpa using hodd_b
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, BinOp.eval, X86.Encode.truncate64, shiftMask] at hres
          obtain ⟨_, ⟨_, ⟨vx, hvx, _, rfl, rfl⟩, _, rfl, rfl⟩, _, rfl, rfl⟩ := hres
          have hodd : vx &&& 1 = 1 := by
            have hp := parityOf_sound hfacts hvx; rw [hodd_p] at hp; exact hp
          have hmod2 : vx.toNat % 2 = 1 := by
            have h1 := congrArg UInt64.toNat hodd
            rw [UInt64.toNat_and] at h1
            simp only [UInt64.toNat_one, Nat.and_one_is_mod] at h1
            exact h1
          have hlt : vx.toNat < 2 ^ 64 := vx.toNat_lt_size
          have heq : ((vx >>> (1 &&& 63)) <<< (1 &&& 63)) + 1 = vx := by
            apply UInt64.toNat_inj.mp
            rw [show ((1 : Word) &&& 63) = 1 by decide, UInt64.toNat_add,
              toNat_shl_word (by decide : (1 : Word).toNat < 64),
              toNat_shr_word (by decide : (1 : Word).toNat < 64)]
            simp only [UInt64.toNat_one, Nat.pow_one]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          rw [heq]; exact hvx
        · exact hres
      · rename_i x
        split
        · rename_i hev_b
          have hev_p : parityOf facts x = .even := by simpa using hev_b
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, BinOp.eval, X86.Encode.truncate64, shiftMask] at hres
          obtain ⟨_, ⟨vx, hvx, _, rfl, rfl⟩, _, rfl, rfl⟩ := hres
          have hev : vx &&& 1 = 0 := by
            have hp := parityOf_sound hfacts hvx; rw [hev_p] at hp; exact hp
          have hmod2 : vx.toNat % 2 = 0 := by
            have h1 := congrArg UInt64.toNat hev
            rw [UInt64.toNat_and] at h1
            simp only [UInt64.toNat_one, UInt64.toNat_zero, Nat.and_one_is_mod] at h1
            exact h1
          have hlt : vx.toNat < 2 ^ 64 := vx.toNat_lt_size
          have heq : (vx >>> (1 &&& 63)) <<< (1 &&& 63) = vx := by
            apply UInt64.toNat_inj.mp
            rw [show ((1 : Word) &&& 63) = 1 by decide,
              toNat_shl_word (by decide : (1 : Word).toNat < 64),
              toNat_shr_word (by decide : (1 : Word).toNat < 64)]
            simp only [UInt64.toNat_one, Nat.pow_one]
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          rw [heq]; exact hvx
        · exact hres
      · rename_i x
        split
        · rename_i hev_b
          have hev_p : parityOf facts x = .even := by simpa using hev_b
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, BinOp.eval, X86.Encode.truncate64] at hres
          obtain ⟨vx, hvx, _, rfl, rfl⟩ := hres
          have hev : vx &&& 1 = 0 := by
            have hp := parityOf_sound hfacts hvx; rw [hev_p] at hp; exact hp
          rw [even_or_one_eq_add_one hev]
          exact mkAdd64_sound hvx rfl
        · exact hres
      · rename_i x k
        simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq, BinOp.eval, X86.Encode.truncate64] at hres
        obtain ⟨vx, hvx, _, rfl, rfl⟩ := hres
        split
        · rename_i hk1
          have hk1' : k = 1 := by simpa using hk1
          rw [hk1']
          have hp := parityOf_sound hfacts hvx
          cases hpx : parityOf facts x with
          | odd => rw [hpx] at hp; exact congrArg some hp.symm
          | even => rw [hpx] at hp; exact congrArg some hp.symm
          | unknown =>
              simp only [SymExpr.eval, Option.bind_eq_bind, hvx, Option.bind_some,
                BinOp.eval, X86.Encode.truncate64]
        · have hrx := rangeOfCore_sound hfacts 3 hvx
          have hrx_le : (rangeOfCore 3 facts x).lo ≤ (rangeOfCore 3 facts x).hi := Nat.le_trans hrx.1 hrx.2
          have hk'_eq : vx &&& (if (rangeOfCore 3 facts x).lo ≤ (rangeOfCore 3 facts x).hi then k &&& hiBitsMask (rangeOfCore 3 facts x).hi else k) = vx &&& k := by
            rw [ite_eq_left_iff.mpr (fun h => absurd hrx_le h), UInt64.and_comm k, ← UInt64.and_assoc, hiBitsMask_and_self hrx.2]
          generalize hk'def : (if (rangeOfCore 3 facts x).lo ≤ (rangeOfCore 3 facts x).hi then k &&& hiBitsMask (rangeOfCore 3 facts x).hi else k) = k' at hk'_eq ⊢
          split
          · rename_i h0
            have h0' : k' = 0 := by simpa using h0
            rw [h0', UInt64.and_zero] at hk'_eq
            exact congrArg some hk'_eq
          · split
            · rename_i h1
              have h1' : k' = 1 := by simpa using h1
              rw [h1'] at hk'_eq
              have hp := parityOf_sound hfacts hvx
              cases hpx : parityOf facts x with
              | odd => rw [hpx] at hp; exact congrArg some (hk'_eq.symm.trans hp).symm
              | even => rw [hpx] at hp; exact congrArg some (hk'_eq.symm.trans hp).symm
              | unknown =>
                  rw [← hk'_eq]
                  exact mkBin_sound hvx rfl (by simp [BinOp.eval, X86.Encode.truncate64])
            · split
              · rename_i hcov
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcov
                rw [hcov.2, hiBitsMask_and_self hrx.2] at hk'_eq
                rw [← hk'_eq]; exact hvx
              · split
                · rw [← hk'_eq]
                  exact mkBin_sound hvx rfl (by simp [BinOp.eval, X86.Encode.truncate64])
                · simp only [SymExpr.eval, Option.bind_eq_bind, hvx, Option.bind_some,
                    BinOp.eval, X86.Encode.truncate64]
      · rename_i x c
        split
        · exact hres
        · rename_i hsnz
          have hs_pos : 0 < (c &&& 63).toNat := by
            have : (c &&& 63).toNat ≠ 0 := by simpa using hsnz
            omega
          have hs_lt : (c &&& 63).toNat < 64 := masked_lt .w64 c
          split
          · rename_i hrx0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrx0
            simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq, BinOp.eval, X86.Encode.truncate64, shiftMask] at hres
            obtain ⟨vx, hvx, _, rfl, rfl⟩ := hres
            have hrx := rangeOfCore_sound hfacts 3 hvx
            have hvx_lt : vx.toNat < 2 ^ (c &&& 63).toNat := Nat.lt_of_le_of_lt hrx.2 hrx0.2
            simp only [SymExpr.eval, Option.some.injEq]
            apply UInt64.toNat_inj.mp
            rw [toNat_shr_word hs_lt, Nat.div_eq_of_lt hvx_lt]
            rfl
          · split
            · rename_i u _
              split
              · rename_i hs1
                have hs1' : (c &&& 63).toNat = 1 := by simpa using hs1
                split
                · rename_i hru
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hru
                  simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                    Option.some.injEq, BinOp.eval, X86.Encode.truncate64, shiftMask] at hres
                  obtain ⟨_, ⟨_, ⟨vu, hvu, _, rfl, rfl⟩, _, rfl, rfl⟩, _, rfl, rfl⟩ := hres
                  have hru_c := rangeOfCore_sound hfacts 3 hvu
                  have hvu_lt : vu.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hru_c.2 hru.2
                  have heq : ((vu <<< 1) + 1) >>> (c &&& 63) = vu := by
                    apply UInt64.toNat_inj.mp
                    rw [toNat_shr_word hs_lt, hs1', UInt64.toNat_add,
                      toNat_shl_word (by decide : (1 : Word).toNat < 64)]
                    simp only [UInt64.toNat_one, Nat.pow_one]
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                    omega
                  rw [show ((1 : Word) &&& 63) = 1 by decide, heq]; exact hvu
                · exact hres
              · simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.some.injEq, BinOp.eval, X86.Encode.truncate64, shiftMask] at hres
                obtain ⟨_, ⟨_, ⟨vu, hvu, _, rfl, rfl⟩, _, rfl, rfl⟩, _, rfl, rfl⟩ := hres
                have hvsh : (SymExpr.bin .shl .w64 u (.imm 1)).eval ρ ctx snaps = some (vu <<< (1 &&& 63)) := by
                  simp only [SymExpr.eval, Option.bind_eq_bind, hvu, Option.bind_some, BinOp.eval,
                    X86.Encode.truncate64, shiftMask]
                have hev : (vu <<< (1 &&& 63)) &&& 1 = 0 := shl_nonzero_even vu 1 (by decide)
                rw [even_add_one_shr hev hs_pos hs_lt]
                exact mkBin_sound hvsh rfl (by simp [BinOp.eval, X86.Encode.truncate64, shiftMask])
            · rename_i y k _ _
              split
              · rename_i hc1
                simp only [Bool.and_eq_true, beq_iff_eq] at hc1
                obtain ⟨rfl, hev_p⟩ := hc1
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.some.injEq, BinOp.eval, X86.Encode.truncate64, shiftMask] at hres
                obtain ⟨_, ⟨vy, hvy, _, rfl, rfl⟩, _, rfl, rfl⟩ := hres
                have hev : vy &&& 1 = 0 := by
                  have hp := parityOf_sound hfacts hvy; rw [hev_p] at hp; exact hp
                rw [even_add_one_shr hev hs_pos hs_lt]
                exact mkBin_sound hvy rfl (by simp [BinOp.eval, X86.Encode.truncate64, shiftMask])
              · split
                · rename_i hce
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hce
                  obtain ⟨⟨hs1, hkle⟩, hkev⟩ := hce
                  split
                  · rename_i hlt64
                    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                      Option.some.injEq, BinOp.eval, X86.Encode.truncate64, shiftMask] at hres
                    obtain ⟨_, ⟨vy, hvy, _, rfl, rfl⟩, _, rfl, rfl⟩ := hres
                    have hry := rangeOfCore_sound hfacts 3 hvy
                    have hhy := transHiOfCore_le hfacts hvy hry.2
                    have hshr : (mkBin .shr .w64 y (.imm 1)).eval ρ ctx snaps = some (vy >>> (1 : Word)) :=
                      mkBin_sound hvy (o := .shr) (w := .w64) (b := .imm 1) (vb := 1) rfl
                        (by simp only [BinOp.eval, X86.Encode.truncate64, shiftMask]; rfl)
                    have heq : (vy + k) >>> (c &&& 63) = (vy >>> (1 : Word)) + (k >>> (1 : Word)) := by
                      have hc1 : (c &&& 63) = (1 : Word) := UInt64.toNat_inj.mp (by simpa using hs1)
                      rw [hc1]
                      apply UInt64.toNat_inj.mp
                      rw [toNat_shr_word (by decide : (1 : Word).toNat < 64), UInt64.toNat_add,
                        UInt64.toNat_add, toNat_shr_word (by decide : (1 : Word).toNat < 64),
                        toNat_shr_word (by decide : (1 : Word).toNat < 64)]
                      simp only [UInt64.toNat_one, Nat.pow_one]
                      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                      omega
                    rw [heq]; exact mkAdd64_sound hshr rfl
                  · exact hres
                · split
                  · rename_i hcm2
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcm2
                    obtain ⟨hs1, rfl⟩ := hcm2
                    split
                    · rename_i hrylo
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrylo
                      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                        Option.some.injEq, BinOp.eval, X86.Encode.truncate64, shiftMask] at hres
                      obtain ⟨_, ⟨vy, hvy, _, rfl, rfl⟩, _, rfl, rfl⟩ := hres
                      obtain ⟨hry1, _⟩ := rangeOfCore_sound hfacts 3 hvy
                      have hshr : (mkBin .shr .w64 y (.imm 1)).eval ρ ctx snaps = some (vy >>> (1 : Word)) :=
                        mkBin_sound hvy (o := .shr) (w := .w64) (b := .imm 1) (vb := 1) rfl
                          (by simp only [BinOp.eval, X86.Encode.truncate64, shiftMask]; rfl)
                      have heq : (vy + UInt64.ofNat (2 ^ 64 - 2)) >>> (c &&& 63) =
                          (vy >>> (1 : Word)) + UInt64.ofNat (2 ^ 64 - 1) := by
                        have hc1 : (c &&& 63) = (1 : Word) := UInt64.toNat_inj.mp (by simpa using hs1)
                        rw [hc1]
                        apply UInt64.toNat_inj.mp
                        rw [toNat_shr_word (by decide : (1 : Word).toNat < 64), UInt64.toNat_add,
                          UInt64.toNat_add, toNat_shr_word (by decide : (1 : Word).toNat < 64)]
                        simp only [UInt64.toNat_one, Nat.pow_one]
                        have h2 : (UInt64.ofNat (2 ^ 64 - 2)).toNat = 2 ^ 64 - 2 := by decide
                        have h1 : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := by decide
                        have hvylt := vy.toNat_lt
                        rw [h2, h1]; omega
                      rw [heq]; exact mkAdd64_sound hshr rfl
                    · exact hres
                  · split
                    · rename_i hodd_ev
                      simp only [Bool.and_eq_true, beq_iff_eq] at hodd_ev
                      obtain ⟨hodd_p, hkev⟩ := hodd_ev
                      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                        Option.some.injEq, BinOp.eval, X86.Encode.truncate64, shiftMask] at hres
                      obtain ⟨_, ⟨vy, hvy, _, rfl, rfl⟩, _, rfl, rfl⟩ := hres
                      have hodd : vy &&& 1 = 1 := by
                        have hp := parityOf_sound hfacts hvy; rw [hodd_p] at hp; exact hp
                      have hev : (vy + (k - 1)) &&& 1 = 0 := by
                        apply UInt64.toNat_inj.mp
                        have h1 : (vy &&& 1).toNat = 1 := by rw [hodd]; decide
                        have h2 : (k &&& 1).toNat = 0 := by rw [hkev]; decide
                        rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod] at h1 h2 ⊢
                        rw [UInt64.toNat_add, UInt64.toNat_sub]
                        have hvy_lt := vy.toNat_lt
                        have hk_lt := k.toNat_lt
                        simp only [UInt64.toNat_zero, UInt64.toNat_one]
                        omega
                      have hring : vy + k = (vy + (k - 1)) + 1 := by
                        apply UInt64.toNat_inj.mp
                        rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_sub]
                        have hvy_lt := vy.toNat_lt
                        have hk_lt := k.toNat_lt
                        simp only [UInt64.toNat_one]
                        omega
                      rw [hring, even_add_one_shr hev hs_pos hs_lt]
                      exact mkBin_sound (mkAdd64_sound hvy rfl) rfl
                        (by simp [BinOp.eval, X86.Encode.truncate64, shiftMask])
                    · exact hres
            · exact hres
      · rename_i x d
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
          obtain ⟨⟨hd, _⟩, hhi⟩ := hcond
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq] at hres
          obtain ⟨vx, hvx, _, hdiv⟩ := hres
          obtain ⟨rfl, hdiv⟩ := hdiv
          have hrx := rangeOfCore_sound hfacts 3 hvx
          have hvx_lt : vx.toNat < d.toNat := Nat.lt_of_le_of_lt hrx.2 hhi
          have hd_ne : (d == 0) = false := beq_false_of_ne hd
          simp only [BinOp.eval, hd_ne, Bool.false_eq_true, ↓reduceIte,
            X86.Encode.truncate64, Option.some.injEq] at hdiv; subst hdiv
          simp only [SymExpr.eval, Option.some.injEq]
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_div, Nat.div_eq_of_lt hvx_lt]; rfl
        · exact hres
      · rename_i x d
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
          obtain ⟨⟨hd, _⟩, hhi⟩ := hcond
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq] at hres
          obtain ⟨vx, hvx, _, hrem⟩ := hres
          obtain ⟨rfl, hrem⟩ := hrem
          have hrx := rangeOfCore_sound hfacts 3 hvx
          have hvx_lt : vx.toNat < d.toNat := Nat.lt_of_le_of_lt hrx.2 hhi
          have hd_ne : (d == 0) = false := beq_false_of_ne hd
          simp only [BinOp.eval, hd_ne, Bool.false_eq_true, ↓reduceIte,
            X86.Encode.truncate64, Option.some.injEq] at hrem; subst hrem
          have hmod : vx % d = vx := UInt64.toNat_inj.mp (by
            rw [UInt64.toNat_mod, Nat.mod_eq_of_lt hvx_lt])
          simpa [hmod] using hvx
        · exact hres
      · rename_i w x
        split
        · split
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq, BinOp.eval] at hres
            obtain ⟨vx, hvx, _, rfl, rfl⟩ := hres
            have hrx := rangeOfCore_sound hfacts 3 hvx
            have hle : vx.toNat ≤ w.mask.toNat := Nat.le_trans hrx.2 hcond.2
            have hlt : vx.toNat < 2 ^ w.bits := by
              have hwm : w.mask.toNat < 2 ^ w.bits := by cases w <;> decide
              omega
            have htr : w.truncate vx = vx := UInt64.toNat_inj.mp (by
              rw [X86.Encode.truncate_nat, Nat.mod_eq_of_lt hlt])
            rw [UInt64.or_zero, htr]; exact hvx
          · exact hres
        · exact hres
      · rename_i w x
        split
        · split
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq, BinOp.eval] at hres
            obtain ⟨vx, hvx, _, rfl, rfl⟩ := hres
            have hrx := rangeOfCore_sound hfacts 3 hvx
            have hle : vx.toNat ≤ w.mask.toNat := Nat.le_trans hrx.2 hcond.2
            have hlt : vx.toNat < 2 ^ w.bits := by
              have hwm : w.mask.toNat < 2 ^ w.bits := by cases w <;> decide
              omega
            have htr : w.truncate vx = vx := UInt64.toNat_inj.mp (by
              rw [X86.Encode.truncate_nat, Nat.mod_eq_of_lt hlt])
            rw [UInt64.xor_zero, htr]; exact hvx
          · exact hres
        · exact hres
      · exact hres
  | fuel + 1, .select c w a b t f, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, vt, ht, vf, hf, rfl⟩ := h
      have ha' := normFactsFuel_sound hfacts fuel ha
      have hb' := normFactsFuel_sound hfacts fuel hb
      have ht' := normFactsFuel_sound hfacts fuel ht
      have hf' := normFactsFuel_sound hfacts fuel hf
      unfold SymExpr.normFactsFuel
      dsimp only
      cases hfm : facts.findSome? (fun pf => factMatches pf c w (a.normFactsFuel fuel facts) (b.normFactsFuel fuel facts)) with
      | some bres =>
          obtain ⟨pf, hpf, hmatch⟩ := List.exists_of_findSome?_eq_some hfm
          have hc := factMatches_sound (hfacts pf hpf) hmatch ha' hb'
          cases bres <;> simp [hc, ht', hf']
      | none =>
          dsimp only
          by_cases hwc : (w == .w64 && condUsesRanges c) = true
          · simp only [hwc, ↓reduceIte]
            have hw : w = .w64 := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hwc; exact hwc.1
            subst hw
            cases hcr : condFromRanges c (rangeOfCore 2 facts (a.normFactsFuel fuel facts))
                (rangeOfCore 2 facts (b.normFactsFuel fuel facts)) with
            | some bres =>
                have hc := condFromRanges_sound hcr (rangeOfCore_sound hfacts 2 ha') (rangeOfCore_sound hfacts 2 hb')
                cases bres <;> simp [hc, ht', hf']
            | none =>
                apply SymExpr.norm_sound
                simp only [SymExpr.eval, Option.bind_eq_bind, ha', hb', ht', hf', Option.bind_some]
          · simp only [hwc, Bool.false_eq_true, ↓reduceIte]
            apply SymExpr.norm_sound
            simp only [SymExpr.eval, Option.bind_eq_bind, ha', hb', ht', hf', Option.bind_some]
  | fuel + 1, .test c w a b, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      have ha' := normFactsFuel_sound hfacts fuel ha
      have hb' := normFactsFuel_sound hfacts fuel hb
      unfold SymExpr.normFactsFuel
      dsimp only
      cases hfm : facts.findSome? (fun pf => factMatches pf c w (a.normFactsFuel fuel facts) (b.normFactsFuel fuel facts)) with
      | some bres =>
          obtain ⟨pf, hpf, hmatch⟩ := List.exists_of_findSome?_eq_some hfm
          have hc := factMatches_sound (hfacts pf hpf) hmatch ha' hb'
          cases bres <;> simp [SymExpr.eval, hc]
      | none =>
          dsimp only
          by_cases hwc : (w == .w64 && condUsesRanges c) = true
          · simp only [hwc, ↓reduceIte]
            have hw : w = .w64 := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hwc; exact hwc.1
            subst hw
            cases hcr : condFromRanges c (rangeOfCore 2 facts (a.normFactsFuel fuel facts))
                (rangeOfCore 2 facts (b.normFactsFuel fuel facts)) with
            | some bres =>
                have hc := condFromRanges_sound hcr (rangeOfCore_sound hfacts 2 ha') (rangeOfCore_sound hfacts 2 hb')
                cases bres <;> simp [SymExpr.eval, hc]
            | none =>
                apply SymExpr.norm_sound
                simp only [SymExpr.eval, Option.bind_eq_bind, ha', hb', Option.bind_some]
          · simp only [hwc, Bool.false_eq_true, ↓reduceIte]
            apply SymExpr.norm_sound
            simp only [SymExpr.eval, Option.bind_eq_bind, ha', hb', Option.bind_some]
  | fuel + 1, .bsr64 a, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, hres⟩ := h
      apply SymExpr.norm_sound
      simp only [SymExpr.eval, Option.bind_eq_bind, normFactsFuel_sound hfacts fuel ha, Option.bind_some, hres]
  | fuel + 1, .mulHi a b, v, h => h
  | fuel + 1, .divQ hi lo d, v, h => h
  | fuel + 1, .divR hi lo d, v, h => h
  | fuel + 1, .addCLo a b c, v, h => h
  | fuel + 1, .addCHi a b c, v, h => h
  | fuel + 1, .subBLo a b c, v, h => h
  | fuel + 1, .subBHi a b c, v, h => h
  | fuel + 1, .load s w e a, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, hld⟩ := h
      simp only [SymExpr.normFactsFuel, SymExpr.eval, Option.bind_eq_bind, normFactsFuel_sound hfacts fuel ha,
        Option.bind_some, hld]

theorem SymExpr.normFacts_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts) {e : SymExpr} {v : Word}
    (h : e.eval ρ ctx snaps = some v) :
    (e.normFacts facts).eval ρ ctx snaps = some v := by
  exact SymExpr.normFactsFuel_sound hfacts 6 h

/-- A register-definition fact `x = d` that holds gives `d` the value of `x`. -/
theorem PFact.defOf?_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {f : PFact} {x : VReg}
    {d : SymExpr} {v : Word} (hf : f.Holds ρ ctx snaps) (hd : f.defOf? x = some d)
    (hx : ρ[x]? = some v) : d.eval ρ ctx snaps = some v := by
  rcases f with ⟨cond, width, lhs, rhs, result⟩
  unfold PFact.defOf? at hd
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  split at hd
  · rename_i hc
    obtain ⟨⟨⟨hcond, hwidth⟩, hres⟩, hlhs⟩ := hc
    subst hcond hwidth hres hlhs
    obtain ⟨v1, v2, h1, h2, hc⟩ := hf
    simp only [SymExpr.eval] at h1
    have hv1 : v1 = v := by rw [hx] at h1; exact (Option.some.inj h1).symm
    have hv : v1 = v2 := by
      simpa [Cond.holds, X86.Encode.truncate64] using hc
    split at hd
    · cases hd
    · cases hd
    · cases hd
    · cases hd; rw [← hv1, hv]; exact h2
  · cases hd

theorem SymExpr.expandDefsFuel_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts) :
    ∀ (fuel : Nat) {e : SymExpr} {v : Word}, e.eval ρ ctx snaps = some v →
      (e.expandDefsFuel fuel facts).eval ρ ctx snaps = some v
  | 0, _, _, h => h
  | fuel + 1, .reg x, v, h => by
      unfold SymExpr.expandDefsFuel
      dsimp only
      cases hfs : facts.findSome? (PFact.defOf? x) with
      | some d =>
          obtain ⟨f, hmem, hd⟩ := List.exists_of_findSome?_eq_some hfs
          exact expandDefsFuel_sound hfacts fuel (PFact.defOf?_sound (hfacts f hmem) hd h)
      | none => exact h
  | fuel + 1, .imm _, _, h => h
  | fuel + 1, .ctx, _, h => h
  | fuel + 1, .bin o w a b, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, ho⟩ := h
      simp only [SymExpr.expandDefsFuel, SymExpr.eval, Option.bind_eq_bind,
        expandDefsFuel_sound hfacts fuel ha, expandDefsFuel_sound hfacts fuel hb, Option.bind_some, ho]
  | fuel + 1, .select c w a b t f, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, vt, ht, vf, hf, hres⟩ := h
      simp only [SymExpr.expandDefsFuel, SymExpr.eval, Option.bind_eq_bind,
        expandDefsFuel_sound hfacts fuel ha, expandDefsFuel_sound hfacts fuel hb,
        expandDefsFuel_sound hfacts fuel ht, expandDefsFuel_sound hfacts fuel hf, Option.bind_some, hres]
  | fuel + 1, .test c w a b, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, hres⟩ := h
      simp only [SymExpr.expandDefsFuel, SymExpr.eval, Option.bind_eq_bind,
        expandDefsFuel_sound hfacts fuel ha, expandDefsFuel_sound hfacts fuel hb, Option.bind_some, hres]
  | fuel + 1, .bsr64 _, _, h => h
  | fuel + 1, .mulHi _ _, _, h => h
  | fuel + 1, .divQ _ _ _, _, h => h
  | fuel + 1, .divR _ _ _, _, h => h
  | fuel + 1, .addCLo _ _ _, _, h => h
  | fuel + 1, .addCHi _ _ _, _, h => h
  | fuel + 1, .subBLo _ _ _, _, h => h
  | fuel + 1, .subBHi _ _ _, _, h => h
  | fuel + 1, .load s w x a, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, hld⟩ := h
      simp only [SymExpr.expandDefsFuel, SymExpr.eval, Option.bind_eq_bind,
        expandDefsFuel_sound hfacts fuel ha, Option.bind_some, hld]

theorem exprEquivFacts_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {e1 e2 : SymExpr} {v1 v2 : Word}
    (hfacts : FactsHold ρ ctx snaps facts)
    (heq : exprEquivFacts facts e1 e2 = true)
    (h1 : e1.eval ρ ctx snaps = some v1)
    (h2 : e2.eval ρ ctx snaps = some v2) : v1 = v2 := by
  unfold exprEquivFacts at heq
  split at heq
  · rename_i h; exact exprEquiv_sound h h1 h2
  · split at heq
    · cases heq
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at heq
      rcases heq with heq | ⟨_, heq⟩
      · exact exprEquiv_sound heq (SymExpr.normFacts_sound hfacts h1) (SymExpr.normFacts_sound hfacts h2)
      · exact exprEquiv_sound heq
          (SymExpr.normFacts_sound hfacts (SymExpr.expandDefsFuel_sound hfacts 8 h1))
          (SymExpr.normFacts_sound hfacts (SymExpr.expandDefsFuel_sound hfacts 8 h2))

private theorem odd_ult_tagged_imp_shr_ult {x n : Word}
    (hodd : x &&& 1 = 1) (hult : Cond.ult.holds .w64 x ((n <<< 1) + 1) = true) :
    (x >>> 1).toNat < n.toNat := by
  simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hult
  have hx_lt : x.toNat < 2 ^ 64 := x.toNat_lt_size
  have hn_lt : n.toNat < 2 ^ 64 := n.toNat_lt_size
  have hodd_n : x.toNat % 2 = 1 := by
    have := congrArg UInt64.toNat hodd
    rw [UInt64.toNat_and, show (1 : Word).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at this
    simpa using this
  have hshr : (x >>> 1).toNat = x.toNat / 2 := by
    rw [toNat_shr_word (by decide : (1 : Word).toNat < 64)]; simp
  rw [hshr]
  by_cases hn63 : n.toNat < 2 ^ 63
  · rw [UInt64.toNat_add, toNat_shl_word (by decide : (1 : Word).toNat < 64)] at hult
    simp only [UInt64.toNat_one, Nat.pow_one] at hult
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hult
    omega
  · omega

private theorem ult_untagTag_imp_ult {a n : Word}
    (hult : Cond.ult.holds .w64 a (((n <<< 1) + 1) >>> 1) = true) :
    a.toNat < n.toNat := by
  simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hult
  have hn_lt : n.toNat < 2 ^ 64 := n.toNat_lt_size
  rw [toNat_shr_word (by decide : (1 : Word).toNat < 64), UInt64.toNat_add,
    toNat_shl_word (by decide : (1 : Word).toNat < 64)] at hult
  simp only [UInt64.toNat_one, Nat.pow_one] at hult
  by_cases hn63 : n.toNat < 2 ^ 63
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hult; omega
  · have hmod : (n.toNat * 2 % 2 ^ 64 + 1) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by omega)
    omega

private theorem ult_untagShl_imp_ult {a n : Word}
    (hult : Cond.ult.holds .w64 a ((n <<< 1) >>> 1) = true) :
    a.toNat < n.toNat := by
  simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hult
  have hn_lt : n.toNat < 2 ^ 64 := n.toNat_lt_size
  rw [toNat_shr_word (by decide : (1 : Word).toNat < 64),
    toNat_shl_word (by decide : (1 : Word).toNat < 64)] at hult
  simp only [UInt64.toNat_one, Nat.pow_one] at hult
  by_cases hn63 : n.toNat < 2 ^ 63
  · rw [Nat.mod_eq_of_lt (by omega)] at hult; omega
  · have hmod : n.toNat * 2 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by omega)
    omega

theorem taggedUltFromFacts_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {lo hi : SymExpr} {vlo vhi : Word}
    (hfacts : FactsHold ρ ctx snaps facts)
    (ht : taggedUltFromFacts facts lo hi = true)
    (hlo : lo.eval ρ ctx snaps = some vlo) (hhi : hi.eval ρ ctx snaps = some vhi) :
    vlo.toNat < vhi.toNat := by
  unfold taggedUltFromFacts at ht
  split at ht
  · cases ht
  dsimp only at ht
  have hshlHi : (mkBin .shl .w64 hi (.imm 1)).eval ρ ctx snaps = some (vhi <<< 1) :=
    mkBin_sound hhi rfl (by simp [BinOp.eval, X86.Encode.truncate64, shiftMask])
  have htagHi : (mkAdd64 (mkBin .shl .w64 hi (.imm 1)) (.imm 1)).eval ρ ctx snaps =
      some ((vhi <<< 1) + 1) :=
    mkAdd64_sound hshlHi rfl
  rcases Bool.or_eq_true_iff.mp ht with huntag | ht
  · simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at huntag
    obtain ⟨f, hfmem, hfm | hfm⟩ := huntag
    · have huntagEval : (mkBin .shr .w64 (mkAdd64 (mkBin .shl .w64 hi (.imm 1)) (.imm 1)) (.imm 1)).eval
          ρ ctx snaps = some (((vhi <<< 1) + 1) >>> 1) :=
        mkBin_sound htagHi rfl (by simp [BinOp.eval, X86.Encode.truncate64, shiftMask])
      exact ult_untagTag_imp_ult (factMatches_sound (hfacts f hfmem) hfm hlo huntagEval)
    · have huntagEval : (mkBin .shr .w64 (mkBin .shl .w64 hi (.imm 1)) (.imm 1)).eval
          ρ ctx snaps = some ((vhi <<< 1) >>> 1) :=
        mkBin_sound hshlHi rfl (by simp [BinOp.eval, X86.Encode.truncate64, shiftMask])
      exact ult_untagShl_imp_ult (factMatches_sound (hfacts f hfmem) hfm hlo huntagEval)
  · split at ht
    · rename_i x
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at ht
      obtain ⟨hpar, f, hfmem, hfm⟩ := ht
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq, BinOp.eval, X86.Encode.truncate64, shiftMask] at hlo
      obtain ⟨vx, hvx, _, rfl, rfl⟩ := hlo
      have hodd : vx &&& 1 = 1 := by
        have hp := parityOf_sound hfacts hvx; rw [hpar] at hp; exact hp
      have hult := factMatches_sound (hfacts f hfmem) hfm hvx htagHi
      exact odd_ult_tagged_imp_shr_ult hodd hult
    · rename_i k _
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at ht
      obtain ⟨hk63, hlt⟩ := ht
      simp only [SymExpr.eval, Option.some.injEq] at hlo; subst hlo
      let tagK : Word := UInt64.ofNat (2 * k.toNat + 1)
      have htagK_nat : tagK.toNat = 2 * k.toNat + 1 := by
        simp only [tagK, UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      have hodd : tagK &&& 1 = 1 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_and, show (1 : Word).toNat = 2 ^ 1 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, htagK_nat]
        omega
      have hult : Cond.holds .ult .w64 tagK ((vhi <<< 1) + 1) = true := by
        rcases hlt with (hr1 | hr2) | ⟨f, hfmem, hfm⟩
        · have ⟨hrb_lo, _⟩ := rangeOf_sound hfacts htagHi
          simp only [Cond.holds, X86.Encode.truncate64, UInt64.lt_iff_toNat_lt, decide_eq_true_eq]
          omega
        · have htagHiOr : (mkBin .or .w64 (mkBin .shl .w64 hi (.imm 1)) (.imm 1)).eval ρ ctx snaps =
              some ((vhi <<< 1) ||| 1) :=
            mkBin_sound hshlHi rfl (by simp [BinOp.eval, X86.Encode.truncate64])
          have hshlEven : (vhi <<< 1) &&& 1 = 0 := by
            apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_and, show (1 : Word).toNat = 2 ^ 1 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_zero,
              toNat_shl_word (by decide : (1 : Word).toNat < 64)]
            simp only [UInt64.toNat_one, Nat.pow_one]
            omega
          have ⟨hrb_lo, _⟩ := rangeOf_sound hfacts htagHiOr
          rw [even_or_one_eq_add_one hshlEven] at hrb_lo
          simp only [Cond.holds, X86.Encode.truncate64, UInt64.lt_iff_toNat_lt, decide_eq_true_eq]
          omega
        · exact factMatches_sound (hfacts f hfmem) hfm (rfl : (SymExpr.imm tagK).eval ρ ctx snaps = some tagK) htagHi
      have hshr := odd_ult_tagged_imp_shr_ult hodd hult
      rw [toNat_shr_word (by decide : (1 : Word).toNat < 64), htagK_nat] at hshr
      simp only [UInt64.toNat_one, Nat.pow_one] at hshr
      omega
    · cases ht

theorem condFromFactsCore_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {c : Cond} {w : Width} {a' b' : SymExpr} {va vb : Word} {res : Bool}
    (hfacts : FactsHold ρ ctx snaps facts)
    (h : condFromFactsCore facts c w a' b' = some res)
    (ha' : a'.eval ρ ctx snaps = some va) (hb' : b'.eval ρ ctx snaps = some vb) :
    c.holds w va vb = res := by
  unfold condFromFactsCore at h
  cases hst : condStatic c w a' b' with
  | some r =>
      rw [hst] at h; cases h
      exact condStatic_sound hst ha' hb'
  | none =>
      rw [hst] at h
      cases hfm : facts.findSome? (fun f => factMatches f c w a' b') with
      | some r =>
          rw [hfm] at h; cases h
          obtain ⟨f, hmem, hm⟩ := List.exists_of_findSome?_eq_some hfm
          exact factMatches_sound (hfacts f hmem) hm ha' hb'
      | none =>
          rw [hfm] at h; dsimp only at h
          have hpar_sound : ∀ (x : SymExpr) (vx : Word) (h1 : (b' = .imm 1 ∧ x = a' ∧ vx = va ∧ vb = 1) ∨
              (a' = .imm 1 ∧ x = b' ∧ vx = vb ∧ va = 1)),
              (c == .tz || c == .tnz) = true →
              (match parityOf facts x with
               | .even => some (c == .tz)
               | .odd => some (c == .tnz)
               | .unknown => none) = some res →
              c.holds w va vb = res := by
            intro x vx h1 hct hpr
            have hx : x.eval ρ ctx snaps = some vx := by
              rcases h1 with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩
              · exact ha'
              · exact hb'
            have hpa := parityOf_sound hfacts hx
            have htr1 : w.truncate (vx &&& 1) = vx &&& 1 := by
              cases w <;> (
                apply UInt64.toBitVec_inj.mp
                apply BitVec.eq_of_getLsbD_eq
                intro i hi
                simp only [X86.Encode.truncate_bits, UInt64.toBitVec_and, BitVec.getLsbD_setWidth,
                  BitVec.getLsbD_and, X86.Width.bits]
                cases i with
                | zero => simp
                | succ k =>
                    have h1z : (1 : Word).toBitVec.getLsbD (k + 1) = false := by
                      show Nat.testBit 1 (k + 1) = false
                      rw [Nat.testBit_eq_decide_div_mod_eq,
                        Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : k + 1 ≠ 0))]
                      rfl
                    simp only [h1z, Bool.and_false])
            have hand_eq : w.truncate (va &&& vb) = vx &&& 1 := by
              rcases h1 with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
              · exact htr1
              · rw [UInt64.and_comm]; exact htr1
            simp only [Bool.or_eq_true, beq_iff_eq] at hct
            cases hp : parityOf facts x <;> rw [hp] at hpr hpa
            · cases hpr
            · cases hpr
              simp only [Parity.Holds] at hpa
              rcases hct with rfl | rfl <;> simp [Cond.holds, hand_eq, hpa]
            · cases hpr
              simp only [Parity.Holds] at hpa
              rcases hct with rfl | rfl <;> simp [Cond.holds, hand_eq, hpa]
          split at h
          · rename_i r hfp
            cases h
            split at hfp
            · rename_i hct
              split at hfp
              · rename_i x hx_eq
                by_cases hb1 : (b' == .imm 1) = true
                · have hb1' : b' = .imm 1 := by simpa using hb1
                  simp only [hb1, ↓reduceIte, Option.some.injEq] at hx_eq
                  rw [hb1'] at hb'; simp only [SymExpr.eval, Option.some.injEq] at hb'
                  exact hpar_sound x va (.inl ⟨hb1', hx_eq.symm, rfl, hb'.symm⟩) hct hfp
                · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hx_eq
                  by_cases ha1 : (a' == .imm 1) = true
                  · have ha1' : a' = .imm 1 := by simpa using ha1
                    simp only [ha1, ↓reduceIte, Option.some.injEq] at hx_eq
                    rw [ha1'] at ha'; simp only [SymExpr.eval, Option.some.injEq] at ha'
                    exact hpar_sound x vb (.inr ⟨ha1', hx_eq.symm, rfl, ha'.symm⟩) hct hfp
                  · simp [ha1] at hx_eq
              · cases hfp
            · cases hfp
          · split at h
            · rename_i hwc
              have hw : w = .w64 := by
                simp only [Bool.and_eq_true, beq_iff_eq] at hwc; exact hwc.1
              subst hw
              cases hcr : condFromRanges c (rangeOf facts a') (rangeOf facts b') with
              | some r =>
                  rw [hcr] at h; cases h
                  exact condFromRanges_sound hcr (rangeOf_sound hfacts ha') (rangeOf_sound hfacts hb')
              | none =>
                  rw [hcr] at h
                  cases c with
                  | ult =>
                      dsimp only at h
                      split at h
                      · rename_i ht; cases h
                        have hlt := taggedUltFromFacts_sound hfacts ht ha' hb'
                        simp [Cond.holds, X86.Encode.truncate64, UInt64.lt_iff_toNat_lt, hlt]
                      · cases h
                  | uge =>
                      dsimp only at h
                      split at h
                      · rename_i ht; cases h
                        have hlt := taggedUltFromFacts_sound hfacts ht ha' hb'
                        simp only [Cond.holds, X86.Encode.truncate64, decide_eq_false_iff_not,
                          UInt64.le_iff_toNat_le]; omega
                      · cases h
                  | ugt =>
                      dsimp only at h
                      split at h
                      · rename_i ht; cases h
                        have hlt := taggedUltFromFacts_sound hfacts ht hb' ha'
                        simp [Cond.holds, X86.Encode.truncate64, UInt64.lt_iff_toNat_lt, hlt]
                      · cases h
                  | ule =>
                      dsimp only at h
                      split at h
                      · rename_i ht; cases h
                        have hlt := taggedUltFromFacts_sound hfacts ht hb' ha'
                        simp only [Cond.holds, X86.Encode.truncate64, decide_eq_false_iff_not,
                          UInt64.le_iff_toNat_le]; omega
                      · cases h
                  | _ => dsimp only at h; cases h
            · cases h

theorem condFromFacts_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {c : Cond} {w : Width} {a b : SymExpr} {va vb : Word} {res : Bool}
    (hfacts : FactsHold ρ ctx snaps facts)
    (h : condFromFacts facts c w a b = some res)
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb) :
    c.holds w va vb = res := by
  have ha' := SymExpr.norm_sound ha
  have hb' := SymExpr.norm_sound hb
  unfold condFromFacts at h
  dsimp only at h
  cases hc1 : condFromFactsCore facts c w a.norm b.norm with
  | some r =>
      rw [hc1] at h; cases h
      exact condFromFactsCore_sound hfacts hc1 ha' hb'
  | none =>
      rw [hc1] at h
      cases hres2 :
        (if facts.isEmpty then none
         else
           let af := a.norm.normFacts facts; let bf := b.norm.normFacts facts
           if af == a.norm && bf == b.norm then none else condFromFactsCore facts c w af bf) with
      | some r =>
          rw [hres2] at h; cases h
          split at hres2
          · cases hres2
          · dsimp only at hres2
            split at hres2
            · cases hres2
            · exact condFromFactsCore_sound hfacts hres2
                (SymExpr.normFacts_sound hfacts ha') (SymExpr.normFacts_sound hfacts hb')
      | none =>
          rw [hres2] at h
          cases hu : unwrapSelectCond c w a.norm b.norm with
          | none => rw [hu] at h; cases h
          | some resU =>
              rcases resU with ⟨c1, w1, a1, b1⟩
              rw [hu] at h
              obtain ⟨va1, vb1, ha1, hb1, heq⟩ := unwrapSelectCond_sound hu ha' hb'
              rw [← heq]
              exact condFromFactsCore_sound hfacts h (SymExpr.norm_sound ha1) (SymExpr.norm_sound hb1)

theorem transHiOf_le {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {e : SymExpr} {v : Word} {hi0 : Nat}
    (hfacts : FactsHold ρ ctx snaps facts) (he : e.eval ρ ctx snaps = some v)
    (h0 : v.toNat ≤ hi0) :
    v.toNat ≤ transHiOf facts e hi0 := by
  unfold transHiOf
  apply transHiOfCore_le hfacts he
  cases e with
  | bin o w x k =>
      cases o <;> cases w <;> try exact h0
      cases k with
      | imm kw =>
          dsimp only
          split
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨rfl, hodd⟩ := hc
            simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at he
            obtain ⟨vx, hvx, _, rfl, rfl⟩ := he
            have hp := parityOf_sound hfacts hvx
            rw [hodd] at hp
            simp only [Parity.Holds] at hp
            have hoddN : vx.toNat % 2 = 1 := by
              have := congrArg UInt64.toNat hp
              simpa [UInt64.toNat_and] using this
            have hrx := rangeOf_sound hfacts hvx
            have hhx := transHiOfCore_le hfacts hvx hrx.2
            have hv_nat : (vx + UInt64.ofNat (2 ^ 64 - 1)).toNat = vx.toNat - 1 := by
              rw [UInt64.toNat_add, UInt64.toNat_ofNat']
              have hlt := vx.toNat_lt
              have hk : (2 ^ 64 - 1) % 2 ^ 64 = 2 ^ 64 - 1 := by decide
              rw [hk]
              omega
            rw [hv_nat] at h0 ⊢
            omega
          · split
            · rename_i hlt
              simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at he
              obtain ⟨vx, hvx, _, rfl, rfl⟩ := he
              have hrx := rangeOf_sound hfacts hvx
              have hhx := transHiOfCore_le hfacts hvx hrx.2
              have hv_nat : (vx + kw).toNat = vx.toNat + kw.toNat := by
                rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
              rw [hv_nat] at h0 ⊢
              omega
            · exact h0
      | _ => exact h0
  | _ => exact h0

theorem ovfFromFacts_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {o : Ovf} {a b : SymExpr} {va vb : Word} {res : Bool}
    (hfacts : FactsHold ρ ctx snaps facts)
    (h : ovfFromFacts facts o a b = some res)
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb) :
    (o.eval va vb).2 = res := by
  have ha' := SymExpr.norm_sound ha
  have hb' := SymExpr.norm_sound hb
  unfold ovfFromFacts at h
  dsimp only at h
  split at h
  · rename_i _ _ va' vb' heqa heqb
    rw [heqa] at ha'; rw [heqb] at hb'
    simp only [SymExpr.eval, Option.some.injEq] at ha' hb' h
    subst ha' hb' h; rfl
  · have hra := rangeOf_sound hfacts ha'
    have hrb := rangeOf_sound hfacts hb'
    simp only [URange.Contains] at hra hrb
    have hok : (decide ((rangeOf facts a.norm).hi < (rangeOf facts a.norm).lo) ||
        decide ((rangeOf facts b.norm).hi < (rangeOf facts b.norm).lo)) = false := by simp; omega
    rw [hok] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases o with
    | addC =>
        dsimp only at h
        have hha := transHiOf_le hfacts ha' hra.2
        have hhb := transHiOf_le hfacts hb' hrb.2
        split at h
        · cases h
          simp only [Ovf.eval, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · cases h
    | subB =>
        dsimp only at h
        split at h
        · cases h
          simp only [Ovf.eval, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]; omega
        · cases h
    | mulOvf =>
        dsimp only at h
        have hha := transHiOf_le hfacts ha' hra.2
        have hhb := transHiOf_le hfacts hb' hrb.2
        split at h
        · cases h
          simp only [Ovf.eval, decide_eq_false_iff_not]
          have : va.toNat * vb.toNat ≤
              transHiOf facts a.norm (rangeOf facts a.norm).hi *
              transHiOf facts b.norm (rangeOf facts b.norm).hi :=
            Nat.mul_le_mul hha hhb
          omega
        · cases h

/-! ## Bitwise-mask and addition/subtraction unsigned bounds (`and_ult_trans`, `ultAddBound`, `ultSubBound`) -/

theorem and_toNat_le_left (a b : Word) : (a &&& b).toNat ≤ a.toNat := by
  rw [UInt64.toNat_and]
  exact Nat.and_le_left

theorem and_toNat_le_right (a b : Word) : (a &&& b).toNat ≤ b.toNat := by
  rw [UInt64.toNat_and]
  exact Nat.and_le_right

theorem and_ult_trans_right {a m hi : Word} (h : m.toNat < hi.toNat) :
    (a &&& m).toNat < hi.toNat :=
  Nat.lt_of_le_of_lt (and_toNat_le_right a m) h

theorem and_ult_trans_left {m b hi : Word} (h : m.toNat < hi.toNat) :
    (m &&& b).toNat < hi.toNat :=
  Nat.lt_of_le_of_lt (and_toNat_le_left m b) h

theorem and_shr1_ult_trans_right {a m hi : Word} (h : (m >>> (1 : Word)).toNat < hi.toNat) :
    ((a &&& m) >>> (1 : Word)).toNat < hi.toNat := by
  rw [toNat_shr_word (by decide), show (1 : Word).toNat = 1 from rfl] at h ⊢
  exact Nat.lt_of_le_of_lt (Nat.div_le_div_right (and_toNat_le_right a m)) h

theorem and_shr1_ult_trans_left {m b hi : Word} (h : (m >>> (1 : Word)).toNat < hi.toNat) :
    ((m &&& b) >>> (1 : Word)).toNat < hi.toNat := by
  rw [toNat_shr_word (by decide), show (1 : Word).toNat = 1 from rfl] at h ⊢
  exact Nat.lt_of_le_of_lt (Nat.div_le_div_right (and_toNat_le_left m b)) h

/-- `ultAddBound`: `a + b ≤ hi ∧ b > 0 ∧ noWrap (a ≤ a + b)` implies `a < hi`. -/
theorem ultAddBound_word {a b hi : Word}
    (hpos : 0 < b.toNat) (hnowrap : a.toNat ≤ (a + b).toNat) (hle : (a + b).toNat ≤ hi.toNat) :
    a.toNat < hi.toNat := by
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt_size
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt_size
  rw [UInt64.toNat_add] at hnowrap hle
  by_cases hlt : a.toNat + b.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hlt] at hle
    omega
  · have hmod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by
      have : a.toNat + b.toNat < 2 ^ 64 + 2 ^ 64 := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hnowrap
    omega

/-- `ultAddBound` with small operands (`< 2^58`, automatically no-wrap). -/
theorem ultAddBound_small {a b hi : Word}
    (hpos : 0 < b.toNat) (ha : a.toNat < 2 ^ 58) (hb : b.toNat < 2 ^ 58)
    (hle : (a + b).toNat ≤ hi.toNat) :
    a.toNat < hi.toNat := by
  have hlt : a.toNat + b.toNat < 2 ^ 64 := by omega
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt hlt] at hle
  omega

/-- `ultSubBound`: `b ≤ a ∧ 0 < b ∧ a ≤ hi` implies `(a - b) < hi` (for decrementing / fuel loops). -/
theorem ultSubBound_word {a b hi : Word}
    (hpos : 0 < b.toNat) (hleba : b.toNat ≤ a.toNat) (hle : a.toNat ≤ hi.toNat) :
    (a - b).toNat < hi.toNat := by
  rw [UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr hleba)]
  omega

/-- `ultSubBound` with strict upper bound: `b ≤ a ∧ a < hi` implies `(a - b) < hi`. -/
theorem ultSubBound_lt_word {a b hi : Word}
    (hleba : b.toNat ≤ a.toNat) (hlt : a.toNat < hi.toNat) :
    (a - b).toNat < hi.toNat := by
  rw [UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr hleba)]
  omega

end IxCC.Lir.Opt
