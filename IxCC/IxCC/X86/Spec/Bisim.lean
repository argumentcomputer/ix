import IxCC.X86.Spec.Deterministic
import IxCC.X86.Proof.EncodeComplete

/-!
# Two-Sided Deterministic Bisimulation (`IxCC.X86.Spec.Bisim`)

Proves an exact two-sided lockstep bisimulation between `IxCC.X86.ByteEval` and
the **independent, zero-delegation `BitVec` architectural evaluator**
`IxCC.X86.Spec.archExec` (`specExec`) across ALL `345` rows in
`IxCC.X86.Op.rows`, with ZERO `Choice.free` nondeterminism and ZERO `Op.exec`
delegation inside `Spec.Deterministic`:

1. Helper equivalence lemmas connecting every standalone `arch*` `BitVec`, flag,
   shift/rotate, multiply/divide, bit-scan, SIMD, FIPS-197 AES-NI, and `GF(2)[t]`
   `PCLMULQDQ` definition to `ByteEval` / `Table`.
2. `specExec_eq_byteExecute` / `execute_bisim`: exact lockstep for every valid
   row `(o ∈ Op.rows ∧ o.argsOk args = true)`.
3. `step_bisim`, `run_bisim`, `row_bisim_all`: **unconditional** two-sided
   bisimulations on arbitrary emitted byte streams (discharging row validity
   automatically via `EncodeComplete.decodeAt_sound`).
4. `encode_spec_run_to_return` / `encode_spec_run_with_calls`: end-to-end chain
   from `IxCC.X86.Encode.encode` through decoded bytes to the independent
   `Choice`-free architectural `x86-64` specification!
-/

set_option autoImplicit false

namespace IxCC.X86.Spec

open IxCC.X86

/-! ## Bisimulation Relations -/

/-- Two-sided state bisimulation relation between `ByteEval.State` and `SpecState`. -/
def StateRel (bs : ByteEval.State) (ss : SpecState) : Prop :=
  ss = SpecState.ofByte bs

/-- Two-sided fault bisimulation relation between `ByteEval.Fault` and `SpecFault`. -/
def FaultRel (bf : ByteEval.Fault) (sf : SpecFault) : Prop :=
  sf = SpecFault.ofByte bf

theorem StateRel.toByte {bs : ByteEval.State} {ss : SpecState} (h : StateRel bs ss) :
    bs = ss.toByte := by
  rw [h, SpecState.toByte_ofByte]

theorem FaultRel.toByte? {bf : ByteEval.Fault} {sf : SpecFault} (h : FaultRel bf sf) :
    sf.toByte? = some bf := by
  rw [h, SpecFault.toByte?_ofByte]

/-- Lockstep outcome relation for `Except`. -/
inductive ExceptRel {α β ε₁ ε₂ : Type} (R : α → β → Prop) (E : ε₁ → ε₂ → Prop) :
    Except ε₁ α → Except ε₂ β → Prop where
  | ok {a : α} {b : β} (rel : R a b) : ExceptRel R E (.ok a) (.ok b)
  | err {e₁ : ε₁} {e₂ : ε₂} (rel : E e₁ e₂) : ExceptRel R E (.error e₁) (.error e₂)

/-! ## Standalone `arch*` ↔ `ByteEval` / `Table` Equivalence Lemmas -/

private theorem archMask_eq (w : Width) : archMask w = w.mask := by cases w <;> rfl
private theorem archTrunc_eq (w : Width) (v : Word) : archTrunc w v = w.truncate v := by
  cases w <;> rfl
private theorem archSignExt_eq (w : Width) (v : Word) : archSignExt w v = w.signExtend v := by
  cases w <;> rfl
private theorem archBswap_eq (w : Width) (v : Word) : archBswap w v = w.bswap v := by
  cases w <;> rfl
private theorem archCondEval_eq (fl : ByteEval.Flags) (c : Condition) :
    archCondEval fl c = fl.test c := by cases c <;> rfl

private theorem archSignExt32_u32 (d : Imm32) :
    archSignExt .w32 d.toUInt64 = signExtend32 d := by
  have ht : (d.toUInt64 &&& 0xffffffff) = d.toUInt64 := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (d.toUInt64 &&& 0xffffffff).toNat = d.toUInt64.toNat
    rw [UInt64.toNat_and, UInt32.toNat_toUInt64]
    have hlt : d.toNat < 2 ^ 32 := d.toBitVec.isLt
    change d.toNat &&& (2 ^ 32 - 1) = d.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  have hu : d.toUInt64.toUInt32 = d := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change d.toUInt64.toUInt32.toNat = d.toNat
    rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
    exact Nat.mod_eq_of_lt d.toBitVec.isLt
  simp [archSignExt, archTrunc, archMask, signExtend32, ht, hu]

private theorem archMemAddr_eq (a : MemAddr) (bs : ByteEval.State) :
    archMemAddr a (SpecState.ofByte bs) = a.eval bs.core := by
  cases a with
  | mk base index scale disp =>
      simp only [archMemAddr, MemAddr.eval, archSignExt32_u32, SpecState.ofByte, Core.readReg]
      rfl

private theorem archArgAddr_eq (bs : ByteEval.State) (arg : Arg) :
    archArgAddr (SpecState.ofByte bs) arg = arg.address bs.core := by
  cases arg with
  | mem a => exact archMemAddr_eq a bs
  | reg _ | xmm _ | imm _ => rfl


private theorem registers_set_eq_ite (regs : Registers) (r : GPR) (v : Word) :
    (fun c => if c = r then v else regs c) = regs.set r v := by
  funext c; by_cases h : c = r <;> simp [Registers.set, h]

private theorem xmms_set_eq_ite (xs : XMMRegisters) (r : XMM) (v : Vec128) :
    (fun c => if c = r then v else xs c) = xs.set r v := by
  funext c; by_cases h : c = r <;> simp [XMMRegisters.set, h]

private theorem flags_eta (f : ByteEval.Flags) :
    ByteEval.Flags.mk f.carry f.zero f.sign f.overflow = f := by
  cases f; rfl

private theorem archWriteReg_eq (bs : ByteEval.State) (w : Width) (r : GPR) (v : Word) :
    archWriteReg (SpecState.ofByte bs) w r v =
      SpecState.ofByte { bs with core := bs.core.writeReg w r v } := by
  cases w <;> simp [archWriteReg, archMask, Width.mask, SpecState.ofByte, Core.readReg, Core.writeReg, Core.setReg, registers_set_eq_ite, archTrunc_eq]

private theorem archWriteXmm_eq (bs : ByteEval.State) (r : XMM) (v : Vec128) :
    archWriteXmm (SpecState.ofByte bs) r v =
      SpecState.ofByte { bs with core := bs.core.setXmm r v } := by
  simp [archWriteXmm, SpecState.ofByte, Core.setXmm, xmms_set_eq_ite]

private theorem archWriteReg_ofByte_raw (g : Registers) (x : XMMRegisters) (m : Memory)
    (rip : Word) (fl : ByteEval.Flags) (w : Width) (r : GPR) (v : Word) :
    archWriteReg ⟨g, x, m, rip, fl⟩ w r v =
      SpecState.ofByte ⟨Core.writeReg ⟨g, m, x⟩ w r v, rip, fl⟩ := by
  have := archWriteReg_eq ⟨⟨g, m, x⟩, rip, fl⟩ w r v
  exact this

private theorem archWriteXmm_ofByte_raw (g : Registers) (x : XMMRegisters) (m : Memory)
    (rip : Word) (fl : ByteEval.Flags) (r : XMM) (v : Vec128) :
    archWriteXmm ⟨g, x, m, rip, fl⟩ r v =
      SpecState.ofByte ⟨Core.setXmm ⟨g, m, x⟩ r v, rip, fl⟩ := by
  simp [archWriteXmm, Core.setXmm, SpecState.ofByte, xmms_set_eq_ite]



private theorem archReadWord_eq' (bs : ByteEval.State) (w : Width) (arg : Arg) :
    archReadWord (SpecState.ofByte bs) w arg =
      (arg.load bs.core w).mapError SpecFault.memory := by
  cases arg with
  | reg r => rfl
  | xmm _ => rfl
  | imm _ => rfl
  | mem a =>
      simp only [archReadWord, Arg.load, archMemAddr_eq]
      rfl

private theorem archWriteWord_eq (pre bs : ByteEval.State) (w : Width) (arg : Arg) (v : Word) :
    archWriteWord (SpecState.ofByte pre) (SpecState.ofByte bs) w arg v =
      match arg.store pre.core w v bs.core with
      | .error mf => .error (.memory mf)
      | .ok c' => .ok (SpecState.ofByte { bs with core := c' }) := by
  cases arg with
  | reg r => simp [archWriteWord, Arg.store, archWriteReg_eq]
  | xmm _ => simp [archWriteWord, Arg.store]
  | imm _ => simp [archWriteWord, Arg.store]
  | mem a =>
      simp only [archWriteWord, Arg.store, archMemAddr_eq]
      simp only [SpecState.ofByte, bind, Except.bind, pure, Except.pure, Except.mapError]
      cases bs.core.memory.write? w (a.eval pre.core) v <;> rfl

private theorem archReadVec_eq (bs : ByteEval.State) (arg : Arg) (slot : Slot) (hvec : slot.vec = true)
    {r : XMM} {a : MemAddr} (hkind : arg = .xmm r ∨ arg = .mem a) :
    archReadVec (SpecState.ofByte bs) arg =
      match arg.loadVec bs.core slot with
      | .error mf => .error (.memory mf)
      | .ok rv => .ok rv.asVec := by
  rcases hkind with rfl | rfl
  · simp [archReadVec, Arg.loadVec, RegVal.asVec, Core.readXmm, SpecState.ofByte]
  · simp only [archReadVec, Arg.loadVec, hvec, ↓reduceIte, archMemAddr_eq]
    simp only [SpecState.ofByte, bind, Except.bind, pure, Except.pure, Except.mapError]
    cases bs.core.memory.read128? (a.eval bs.core) <;> rfl

private theorem archWriteVec_eq (pre bs : ByteEval.State) (arg : Arg) (slot : Slot)
    (v : Vec128) (hvec : slot.vec = true)
    (hkind : (∃ r, arg = .xmm r) ∨ (∃ a, arg = .mem a)) :
    archWriteVec (SpecState.ofByte pre) (SpecState.ofByte bs) arg v =
      match arg.storeVec pre.core slot (.vec v) bs.core with
      | .error mf => .error (.memory mf)
      | .ok c' => .ok (SpecState.ofByte { bs with core := c' }) := by
  rcases hkind with ⟨r, rfl⟩ | ⟨a, rfl⟩
  · simp [archWriteVec, Arg.storeVec, archWriteXmm_eq, RegVal.asVec]
  · simp only [archWriteVec, Arg.storeVec, hvec, ↓reduceIte, archMemAddr_eq]
    simp only [SpecState.ofByte, RegVal.asVec, bind, Except.bind, pure, Except.pure, Except.mapError]
    cases bs.core.memory.write128? (a.eval pre.core) v <;> rfl

/-! ### Flag Equivalence Proofs (Pure `BitVec` Identities, zero Mathlib) -/

private theorem two_pow_pos_int (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ m ih => rw [Int.pow_succ]; omega

private theorem two_pow_eq_two_mul (n : Nat) (hn : 0 < n) :
    (2 : Int) ^ n = 2 * (2 : Int) ^ (n - 1) := by
  conv => lhs; rw [show n = (n - 1) + 1 by omega]
  rw [Int.pow_succ]; omega

private theorem uaddOverflow_eq_nat {n : Nat} (a b : BitVec n) :
    decide (2 ^ n ≤ a.toNat + b.toNat) = BitVec.uaddOverflow a b := by
  simp [BitVec.uaddOverflow]

private theorem usubOverflow_eq_nat {n : Nat} (a b : BitVec n) :
    decide (a.toNat < b.toNat) = BitVec.usubOverflow a b := by
  simp [BitVec.usubOverflow]

private theorem bmod_ne_self_of_out {x : Int} {n : Nat} (hn : 0 < n)
    (hout : (2 : Int) ^ (n - 1) ≤ x ∨ x < -(2 : Int) ^ (n - 1)) :
    x.bmod (2 ^ n) ≠ x := by
  intro heq
  have hpos : (0 : Int) < (2 : Int) ^ (n - 1) := two_pow_pos_int (n - 1)
  have hpow : (2 : Int) ^ n = 2 * (2 : Int) ^ (n - 1) := two_pow_eq_two_mul n hn
  have hm : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by simp
  unfold Int.bmod at heq
  dsimp only at heq
  split at heq <;> omega

private theorem bmod_eq_self_of_in {x : Int} {n : Nat} (hn : 0 < n)
    (hlo : -(2 : Int) ^ (n - 1) ≤ x) (hhi : x < (2 : Int) ^ (n - 1)) :
    x.bmod (2 ^ n) = x := by
  have hpos : (0 : Int) < (2 : Int) ^ (n - 1) := two_pow_pos_int (n - 1)
  have hpow : (2 : Int) ^ n = 2 * (2 : Int) ^ (n - 1) := two_pow_eq_two_mul n hn
  have hm : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by simp
  unfold Int.bmod
  dsimp only
  rw [hm]
  by_cases hx : 0 ≤ x
  · have hmod : x % (2 : Int) ^ n = x := Int.emod_eq_of_lt hx (by omega)
    rw [hmod]
    split <;> omega
  · have hmod : x % (2 : Int) ^ n = x + (2 : Int) ^ n := by
      have h1 : (x + (2 : Int) ^ n) % (2 : Int) ^ n = x % (2 : Int) ^ n := by
        rw [Int.add_emod_right]
      rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]
    split <;> omega

private theorem saddOverflow_eq_int {n : Nat} (hn : 0 < n) (a b : BitVec n) :
    decide ((a + b).toInt ≠ a.toInt + b.toInt) = BitVec.saddOverflow a b := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    BitVec.toInt_add]
  constructor
  · intro hne
    by_cases h1 : (2 : Int) ^ (n - 1) ≤ a.toInt + b.toInt
    · exact Or.inl h1
    · by_cases h2 : a.toInt + b.toInt < -(2 : Int) ^ (n - 1)
      · exact Or.inr h2
      · exact absurd (bmod_eq_self_of_in hn (by omega) (by omega)) hne
  · intro hout
    exact bmod_ne_self_of_out hn (by simpa [ge_iff_le] using hout)

private theorem ssubOverflow_eq_int {n : Nat} (hn : 0 < n) (a b : BitVec n) :
    decide ((a - b).toInt ≠ a.toInt - b.toInt) = BitVec.ssubOverflow a b := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    BitVec.toInt_sub]
  constructor
  · intro hne
    by_cases h1 : (2 : Int) ^ (n - 1) ≤ a.toInt - b.toInt
    · exact Or.inl h1
    · by_cases h2 : a.toInt - b.toInt < -(2 : Int) ^ (n - 1)
      · exact Or.inr h2
      · exact absurd (bmod_eq_self_of_in hn (by omega) (by omega)) hne
  · intro hout
    exact bmod_ne_self_of_out hn (by simpa [ge_iff_le] using hout)

private theorem smulOverflow_eq_int {n : Nat} (hn : 0 < n) (a b : BitVec n) :
    decide ((a * b).toInt ≠ a.toInt * b.toInt) = BitVec.smulOverflow a b := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, BitVec.smulOverflow, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    BitVec.toInt_mul]
  constructor
  · intro hne
    by_cases h1 : (2 : Int) ^ (n - 1) ≤ a.toInt * b.toInt
    · exact Or.inl h1
    · by_cases h2 : a.toInt * b.toInt < -(2 : Int) ^ (n - 1)
      · exact Or.inr h2
      · exact absurd (bmod_eq_self_of_in hn (by omega) (by omega)) hne
  · intro hout
    exact bmod_ne_self_of_out hn (by simpa [ge_iff_le] using hout)

private theorem width_bits_pos (w : Width) : 0 < w.bits := by cases w <;> decide

private theorem archAddFlags_eq (w : Width) (l r : Word) :
    archAddFlags w l r = ByteEval.aluFlags .add w l r := by
  unfold archAddFlags archBv archPackFlags ByteEval.aluFlags ByteEval.addFlags ByteEval.resultFlags
  dsimp only
  rw [uaddOverflow_eq_nat, saddOverflow_eq_int (width_bits_pos w)]

private theorem archSubFlags_eq (w : Width) (l r : Word) :
    archSubFlags w l r = ByteEval.aluFlags .sub w l r := by
  unfold archSubFlags archBv archPackFlags ByteEval.aluFlags ByteEval.subFlags ByteEval.resultFlags
  dsimp only
  rw [usubOverflow_eq_nat, ssubOverflow_eq_int (width_bits_pos w)]

private theorem archLogicFlags_and_eq (w : Width) (l r : Word) :
    archLogicFlags w (l &&& r) = ByteEval.aluFlags .and w l r := by
  simp [archLogicFlags, archBv, archPackFlags, ByteEval.aluFlags, ByteEval.resultFlags]

private theorem archLogicFlags_or_eq (w : Width) (l r : Word) :
    archLogicFlags w (l ||| r) = ByteEval.aluFlags .or w l r := by
  simp [archLogicFlags, archBv, archPackFlags, ByteEval.aluFlags, ByteEval.resultFlags]

private theorem archLogicFlags_xor_eq (w : Width) (l r : Word) :
    archLogicFlags w (l ^^^ r) = ByteEval.aluFlags .xor w l r := by
  simp [archLogicFlags, archBv, archPackFlags, ByteEval.aluFlags, ByteEval.resultFlags]

private theorem archAdcFlags_eq (w : Width) (l r : Word) (cf : Bool) :
    archAdcFlags w l r cf = ByteEval.adcFlags w l r cf := rfl

private theorem archSbbFlags_eq (w : Width) (l r : Word) (cf : Bool) :
    archSbbFlags w l r cf = ByteEval.sbbFlags w l r cf := rfl

private theorem archMulFlags_eq (w : Width) (l r : Word) :
    archMulFlags w l r = ByteEval.mulFlags w l r := by
  unfold archMulFlags archBv ByteEval.mulFlags
  dsimp only
  rw [smulOverflow_eq_int (width_bits_pos w)]

private theorem truncate_lt_pow (w : Width) (x : Word) :
    (w.truncate x).toNat < 2 ^ w.bits := by
  cases w with
  | w8 =>
      show (x &&& 0xff).toNat < 256
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  | w16 =>
      show (x &&& 0xffff).toNat < 65536
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  | w32 =>
      show (x &&& 0xffffffff).toNat < 4294967296
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  | w64 =>
      show (x &&& 0xffffffffffffffff).toNat < 2 ^ 64
      exact (x &&& 0xffffffffffffffff).toBitVec.isLt

private theorem archUmul_hi_toNat (w : Width) (f l : Word) :
    (archUmul w f l).2.toNat = ((w.truncate f).toNat * (w.truncate l).toNat) / 2 ^ w.bits := by
  simp only [archUmul, archTrunc_eq]
  have hf := truncate_lt_pow w f
  have hl := truncate_lt_pow w l
  have hpow : 2 ^ w.bits ≤ 2 ^ 64 := by cases w <;> decide
  have hmul : (w.truncate f).toNat * (w.truncate l).toNat < 2 ^ w.bits * 2 ^ w.bits :=
    Nat.mul_lt_mul_of_lt_of_lt hf hl
  have hprod : (w.truncate f).toNat * (w.truncate l).toNat / 2 ^ w.bits < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hmul) hpow
  exact UInt64.toNat_ofNat_of_lt hprod

private theorem archShiftCount_eq (w : Width) (c : Word) :
    archShiftCount w c = shiftCount w c := rfl
private theorem archShiftVal_eq (op : ShiftOp) (w : Width) (v : Word) (c : Nat) :
    archShiftVal op w v c = op.apply w v c := by cases op <;> rfl
private theorem archRotateVal_eq (op : RotateOp) (w : Width) (v : Word) (c : Nat) :
    archRotateVal op w v c = op.apply w v c := by cases op <;> rfl
private theorem archShiftFlags_eq (op : ShiftOp) (w : Width) (v : Word) (c : Nat) :
    archShiftFlags op w v c = ByteEval.shiftFlags op w v c := by
  cases op <;> simp [archShiftFlags, ByteEval.shiftFlags, archBv, archShiftVal_eq]

private theorem archRotateFlags_eq (op : RotateOp) (w : Width) (v : Word) (c : Nat)
    (before : ByteEval.Flags) :
    archRotateFlags op w v c before =
      before.merge Table.rotateEffect (ByteEval.rotateFlags op w v c) := by
  unfold archRotateFlags ByteEval.rotateFlags ByteEval.Flags.merge Table.rotateEffect FlagEffect.pick
  by_cases hmod : c % w.bits == 0
  · simp [hmod]
  · cases op <;> simp [hmod, archRotateVal_eq]

/-! ### Vector, AES-NI & `PCLMULQDQ` Equivalence Proofs -/

private theorem archVecAdd8_eq (a b : Vec128) : archVecAdd8 a b = Table.vecAdd8 a b := by
  unfold archVecAdd8 archPack16Bytes Table.vecAdd8
  apply congrArg (BitVec.ofNat 128)
  have h : ∀ k acc, archPack16Bytes.go (fun k => archVecByte a k + archVecByte b k) k acc =
      Table.vecAdd8.go a b k acc := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ n ih => intro acc; unfold archPack16Bytes.go Table.vecAdd8.go; exact ih _
  exact h 16 0

private theorem archVecSub8_eq (a b : Vec128) : archVecSub8 a b = Table.vecSub8 a b := by
  unfold archVecSub8 archPack16Bytes Table.vecSub8
  apply congrArg (BitVec.ofNat 128)
  have h : ∀ k acc, archPack16Bytes.go (fun k => archVecByte a k - archVecByte b k) k acc =
      Table.vecSub8.go a b k acc := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ n ih => intro acc; unfold archPack16Bytes.go Table.vecSub8.go; exact ih _
  exact h 16 0

private theorem archVecShufB_eq (a b : Vec128) : archVecShufB a b = Table.vecShufB a b := by
  unfold archVecShufB archPack16Bytes Table.vecShufB
  apply congrArg (BitVec.ofNat 128)
  have h : ∀ k acc, archPack16Bytes.go
      (fun k => let ctrl := archVecByte b k
                if (ctrl &&& 0x80) != 0 then 0 else archVecByte a (ctrl &&& 0x0f).toNat) k acc =
      Table.vecShufB.go a b k acc := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ n ih => intro acc; unfold archPack16Bytes.go Table.vecShufB.go; exact ih _
  exact h 16 0

private theorem archVecEq8_eq (a b : Vec128) : archVecEq8 a b = Table.vecEq8 a b := by
  unfold archVecEq8 archPack16Bytes Table.vecEq8
  apply congrArg (BitVec.ofNat 128)
  have h : ∀ k acc, archPack16Bytes.go
      (fun k => if archVecByte a k == archVecByte b k then 0xff else 0) k acc =
      Table.vecEq8.go a b k acc := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ n ih =>
        intro acc
        unfold archPack16Bytes.go Table.vecEq8.go
        by_cases he : (archVecByte a n == archVecByte b n) = true
        · have he' : (Table.vecByte a n == Table.vecByte b n) = true := he
          simp only [he, he', ↓reduceIte]
          exact ih _
        · have hf : (archVecByte a n == archVecByte b n) = false := by
            cases hb : (archVecByte a n == archVecByte b n)
            · rfl
            · exact absurd hb he
          have hf' : (Table.vecByte a n == Table.vecByte b n) = false := hf
          simp only [hf, hf', Bool.false_eq_true, ↓reduceIte]
          exact ih _
  exact h 16 0

private theorem archVecMovMask8_eq (v : Vec128) :
    archVecMovMask8 v = Table.vecMovMask8 v := by
  unfold archVecMovMask8 Table.vecMovMask8
  apply congrArg UInt64.ofNat
  have h : ∀ k acc, archVecMovMask8.go v k acc = Table.vecMovMask8.go v k acc := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ n ih => intro acc; unfold archVecMovMask8.go Table.vecMovMask8.go; exact ih _
  exact h 16 0

private theorem archGfMul_eq (a b : UInt8) : archGfMul a b = Table.gfMul a b := by
  unfold archGfMul Table.gfMul
  have h : ∀ n x y acc, archGfMul.go n x y acc = Table.gfMul.go n x y acc := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ m ih => intro x y acc; unfold archGfMul.go Table.gfMul.go; exact ih _ _ _
  exact h 8 a b 0

private theorem archAesSbox_eq (b : UInt8) : archAesSbox b = Table.aesSbox b := by
  simp only [archAesSbox, Table.aesSbox, archGfInv, Table.gfInv, archGfMul_eq]
  rfl

private theorem archAesInvSbox_eq (b : UInt8) : archAesInvSbox b = Table.aesInvSbox b := by
  simp only [archAesInvSbox, Table.aesInvSbox, archGfInv, Table.gfInv, archGfMul_eq]
  rfl

private theorem archPack16_eq (f g : Nat → UInt8) (hfg : ∀ i, f i = g i) :
    archPack16Bytes f = Table.pack16Bytes g := by
  unfold archPack16Bytes Table.pack16Bytes
  apply congrArg (BitVec.ofNat 128)
  have h : ∀ k acc, archPack16Bytes.go f k acc = Table.pack16Bytes.go g k acc := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ n ih =>
        intro acc
        change archPack16Bytes.go f n (acc * 256 + (f n).toNat) =
          Table.pack16Bytes.go g n (acc * 256 + (g n).toNat)
        rw [hfg n]
        exact ih _
  exact h 16 0

private theorem archVecByte_eq (v : Vec128) (i : Nat) : archVecByte v i = Table.vecByte v i := rfl

private theorem archAesSubShift_eq (a : Vec128) :
    archAesSubBytes (archAesShiftRows a) = Table.aesSubBytes (Table.aesShiftRows a) := by
  have hsh : archAesShiftRows a = Table.aesShiftRows a := by
    unfold archAesShiftRows Table.aesShiftRows
    exact archPack16_eq _ _ (fun _ => rfl)
  unfold archAesSubBytes Table.aesSubBytes
  rw [hsh]
  exact archPack16_eq _ _ (fun i => by rw [archAesSbox_eq, archVecByte_eq])

private theorem archAesInvSubShift_eq (a : Vec128) :
    archAesInvSubBytes (archAesInvShiftRows a) = Table.aesInvSubBytes (Table.aesInvShiftRows a) := by
  have hsh : archAesInvShiftRows a = Table.aesInvShiftRows a := by
    unfold archAesInvShiftRows Table.aesInvShiftRows
    exact archPack16_eq _ _ (fun _ => rfl)
  unfold archAesInvSubBytes Table.aesInvSubBytes
  rw [hsh]
  exact archPack16_eq _ _ (fun i => by rw [archAesInvSbox_eq, archVecByte_eq])

private theorem archAesEnc_eq (a b : Vec128) : archAesEnc a b = Table.aesEnc a b := by
  unfold archAesEnc Table.aesEnc; rw [archAesSubShift_eq]; rfl

private theorem archAesEncLast_eq (a b : Vec128) : archAesEncLast a b = Table.aesEncLast a b := by
  unfold archAesEncLast Table.aesEncLast; rw [archAesSubShift_eq]

private theorem archAesDec_eq (a b : Vec128) : archAesDec a b = Table.aesDec a b := by
  unfold archAesDec Table.aesDec; rw [archAesInvSubShift_eq]; rfl

private theorem archAesDecLast_eq (a b : Vec128) : archAesDecLast a b = Table.aesDecLast a b := by
  unfold archAesDecLast Table.aesDecLast; rw [archAesInvSubShift_eq]

private theorem archAesKeygenAssist_eq (a : Vec128) (imm : Word) :
    archAesKeygenAssist a imm = Table.aesKeygenAssist a imm := by
  simp only [archAesKeygenAssist, Table.aesKeygenAssist, archAesSubWord, Table.aesSubWord,
    archAesSbox_eq, archAesRotWord, Table.aesRotWord, archPack4U32, Table.pack4U32,
    archPack4Bytes, Table.pack4Bytes, archVecLane32, Table.vecLane32]

private theorem archClmul64_eq (x y : Word) : archClmul64 x y = Table.clmul64 x y := by
  unfold archClmul64 Table.clmul64
  have h : ∀ n cy sx acc, archClmul64.go n cy sx acc = Table.clmul64.go n cy sx acc := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ m ih => intro cy sx acc; unfold archClmul64.go Table.clmul64.go; exact ih _ _ _
  exact h 64 y (BitVec.ofNat 128 x.toNat) 0

private theorem archPclmulqdq_eq (a b : Vec128) (imm : Word) :
    archPclmulqdq a b imm = Table.pclmulqdqOp a b imm := by
  simp only [archPclmulqdq, Table.pclmulqdqOp, archClmul64_eq]

private theorem archPopcnt_eq (w : Word) : archPopcnt w = Table.popcntWord w := by
  unfold archPopcnt Table.popcntWord
  apply congrArg UInt64.ofNat
  have h : ∀ n x acc, archPopcnt.go n x acc = Table.popcntWord.go n x acc := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ m ih => intro x acc; unfold archPopcnt.go Table.popcntWord.go; exact ih _ _
  exact h 64 w 0

private theorem truncate_idem (w : Width) (s : Word) : w.truncate (w.truncate s) = w.truncate s := by
  cases w <;> simp only [Width.truncate, Width.mask] <;> apply UInt64.eq_of_toBitVec_eq <;>
    simp [UInt64.toBitVec_and, BitVec.and_assoc]

private theorem archLzcnt_eq (w : Width) (s : Word) :
    archLzcnt w (archTrunc w s) = Table.lzcntWord w (w.truncate s) := by
  unfold archLzcnt Table.lzcntWord
  simp only [archTrunc_eq, truncate_idem]
  apply congrArg UInt64.ofNat
  have h : ∀ k acc, archLzcnt.go (w.truncate s) k acc = Table.lzcntWord.go (w.truncate s) k acc := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ m ih =>
        intro acc
        unfold archLzcnt.go Table.lzcntWord.go
        split
        · rfl
        · exact ih _
  exact h w.bits 0

private theorem archTzcnt_eq (w : Width) (s : Word) :
    archTzcnt w (archTrunc w s) = Table.tzcntWord w (w.truncate s) := by
  unfold archTzcnt Table.tzcntWord
  simp only [archTrunc_eq, truncate_idem]
  apply congrArg UInt64.ofNat
  have h : ∀ n x acc, archTzcnt.go n x acc = Table.tzcntWord.go n x acc := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ m ih =>
        intro x acc
        unfold archTzcnt.go Table.tzcntWord.go
        split
        · rfl
        · exact ih _ _
  exact h w.bits (w.truncate s) 0

/-! ## Row-Shape Classification for `Op.rows` -/

def validRowShape (o : Op) : Bool :=
  match o.mn with
  | .add | .or | .and | .sub | .xor | .cmp =>
      o.form == .MR || o.form == .RM || o.form == .MI || (o.form == .MI8 && o.w != .w8)
  | .adc | .sbb =>
      o.form == .MR || o.form == .RM || o.form == .MI || (o.form == .MI8 && o.w != .w8)
  | .test => o.form == .MR || o.form == .MI
  | .not | .neg | .dec => o.form == .M
  | .shl | .shr | .sar | .rol | .ror => o.form == .MI || o.form == .MC
  | .bswap => o.form == .O
  | .bsr | .lzcnt | .tzcnt | .popcnt | .adcx | .adox => o.form == .RM
  | .mov => o.form == .MR || o.form == .RM || o.form == .OI || o.form == .MI
  | .movzx | .movsx | .movsxd | .lea => o.form == .RM
  | .imul => o.form == .RM || o.form == .RMI || o.form == .RMI8
  | .mul | .div | .idiv => o.form == .M
  | .cdq => o.w == .w32 && o.form == .ZO
  | .cqo => o.w == .w64 && o.form == .ZO
  | .setcc _ => o.w == .w8 && o.form == .M
  | .cmovcc _ => o.form == .RM
  | .push | .pop => o.w == .w64 && o.form == .O
  | .call => o.w == .w64 && o.form == .D32
  | .jmp => o.form == .D32
  | .jcc _ => o.form == .D32
  | .ret => o.w == .w64 && o.form == .ZO
  | .movdqu | .movd | .movq => o.form == .RM || o.form == .MR
  | .movdqa | .pxor | .por | .pand | .paddb | .paddd | .paddq | .psubb | .psubd
  | .punpckldq | .punpckhdq | .pcmpeqb | .pcmpeqd | .pmovmskb | .pshufb
  | .aesenc | .aesenclast | .aesdec | .aesdeclast | .aesimc => o.form == .RM
  | .pslld | .psrld => o.form == .MI8
  | .pshufd | .aeskeygenassist | .pclmulqdq | .rorx => o.form == .RMI8
  | .shlx | .shrx | .sarx => o.form == .RMV
  | .mulx => o.form == .VRM

theorem op_rows_shape : Op.rows.all validRowShape = true := by decide +kernel

theorem row_shape {o : Op} (h : o ∈ Op.rows) : validRowShape o = true :=
  List.all_eq_true.mp op_rows_shape o h

/-! ## Small Helper: `Op.argsOk` Slot Destructuring -/

theorem accept_xmm {arg : Arg} (h : ArgKind.xmm.accepts arg = true) :
    ∃ r, arg = .xmm r := by cases arg <;> simp [ArgKind.accepts] at h ⊢

theorem accept_reg {arg : Arg} (h : ArgKind.reg.accepts arg = true) :
    ∃ r, arg = .reg r := by cases arg <;> simp [ArgKind.accepts] at h ⊢

theorem accept_mem {arg : Arg} (h : ArgKind.mem.accepts arg = true) :
    ∃ a, arg = .mem a := by cases arg <;> simp [ArgKind.accepts] at h ⊢

theorem accept_imm_any {k : ArgKind} {arg : Arg}
    (hk : k = .imm8 ∨ k = .imm16 ∨ k = .imm32 ∨ k = .imm64 ∨ k = .rel32)
    (h : k.accepts arg = true) : ∃ v, arg = .imm v := by
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    cases arg <;> simp [ArgKind.accepts] at h ⊢

theorem accept_rm {arg : Arg}
    (h : (ArgKind.reg.accepts arg || ArgKind.mem.accepts arg) = true) :
    (∃ r, arg = .reg r) ∨ (∃ a, arg = .mem a) := by
  cases arg <;> simp [ArgKind.accepts] at h ⊢

/-! ## Single-Instruction Exact Bisimulation (`Op.rows`) -/

private theorem load_imm_ok (c : Core) (w : Width) (v : Word) : Arg.load c w (.imm v) = .ok v := rfl
private theorem list_headD_cons {α : Type} (x : α) (xs : List α) (d : α) :
    (x :: xs).headD d = x := rfl
private theorem list_tail_cons {α : Type} (x : α) (xs : List α) :
    (x :: xs).tail = xs := rfl

private theorem byteExecute_nonctrl {o : Op} {args : List Arg} {len : Nat} {bs : ByteEval.State}
    (h1 : o.mn ≠ .call) (h2 : o.mn ≠ .jmp) (h3 : ∀ c, o.mn ≠ .jcc c) (h4 : o.mn ≠ .ret) :
    ByteEval.execute ⟨.op o args, len⟩ bs =
      match o.exec args bs.core bs.flags with
      | .error ef => .error (ByteEval.Fault.ofExec ef)
      | .ok (c, f) => .ok { core := c, rip := bs.rip + UInt64.ofNat len, flags := f } := by
  unfold ByteEval.execute
  dsimp only
  split
  · exact absurd ‹o.mn = _› h1
  · exact absurd ‹o.mn = _› h2
  · exact absurd ‹o.mn = _› (h3 _)
  · exact absurd ‹o.mn = _› h4
  · simp only [bind, Except.bind, pure, Except.pure, Except.mapError]
    cases o.exec _ bs.core bs.flags with
    | error _ => rfl
    | ok p => cases p; rfl

private theorem exec_vecBin_eq (o : Op) (bs : ByteEval.State) (len : Nat) (args : List Arg)
    (f : Vec128 → Vec128 → Vec128) (g : Vec128 → Vec128 → Vec128)
    (hfg : ∀ a b, f a b = g a b)
    (h1 : o.mn ≠ .call) (h2 : o.mn ≠ .jmp) (h3 : ∀ c, o.mn ≠ .jcc c) (h4 : o.mn ≠ .ret)
    (hvec : (desc o).vecSem = some (Table.vecBinSem g))
    (hslots : (desc o).slots = [Table.xmmSlot .readWrite, Table.xmmSlot .read])
    (hfl : (desc o).flagsOut = fun _ => .unchanged)
    (hok : o.argsOk args = true) :
    execVecBin (SpecState.ofByte bs) (bs.rip + UInt64.ofNat len) args f =
      match ByteEval.execute ⟨.op o args, len⟩ bs with
      | .ok bs' => .ok (SpecState.ofByte bs')
      | .error bf => .error (SpecFault.ofByte bf) := by
  rw [byteExecute_nonctrl h1 h2 h3 h4]
  unfold Op.argsOk at hok
  rw [hslots] at hok
  match args with
  | [a1, a2] =>
      simp only [slotsAccept, Table.xmmSlot, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_eq_true, Bool.and_true] at hok
      obtain ⟨d, rfl⟩ := accept_xmm hok.1
      obtain ⟨s, rfl⟩ := accept_xmm hok.2
      simp only [execVecBin, Op.exec, Op.run, hvec, hslots, hfl,
        readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, Table.vecBinSem, Table.xmmSlot,
        RegVal.asVec, Core.readXmm, Core.setXmm, xmms_set_eq_ite, archWriteXmm, hfg,
        ByteEval.Flags.merge, FlagEffect.pick,
        bind, Except.bind, pure, Except.pure, Except.mapError]
      rfl
  | [] | [_] | _ :: _ :: _ :: _ => simp [slotsAccept] at hok

private theorem exec_shift_eq (op : ShiftOp) (o : Op) (bs : ByteEval.State) (len : Nat)
    (args : List Arg) (hw : o.mn = match op with | .shl => .shl | .shr => .shr | .sar => .sar)
    (hshape : (o.form == .MI || o.form == .MC) = true)
    (hok : o.argsOk args = true) :
    execShift (SpecState.ofByte bs) (bs.rip + UInt64.ofNat len) op o.w o.form args =
      match ByteEval.execute ⟨.op o args, len⟩ bs with
      | .ok bs' => .ok (SpecState.ofByte bs')
      | .error bf => .error (SpecFault.ofByte bf) := by
  rw [byteExecute_nonctrl (by cases op <;> simp [hw]) (by cases op <;> simp [hw])
    (by intro c; cases op <;> simp [hw]) (by cases op <;> simp [hw])]
  cases hform : o.form <;> simp [hform] at hshape
  · have hdesc : desc o = Table.shiftDesc op o.w .MI := by cases op <;> simp [desc, hw, hform]
    unfold Op.argsOk at hok
    rw [hdesc] at hok
    simp only [Table.shiftDesc, Table.rmSlot, Table.immSlot] at hok
    match args with
    | [dst, arg2] =>
        simp only [slotsAccept, List.any_cons, List.any_nil, Bool.or_false,
          Bool.and_eq_true, Bool.and_true] at hok
        obtain ⟨imm, rfl⟩ := accept_imm_any (Or.inl rfl) hok.2
        simp only [execShift, Op.exec, Op.run, Op.inputs, Op.stage,
          hdesc, Table.shiftDesc, Table.rmSlot, Table.immSlot, Table.shiftSem,
          readSlots, writeSlots, readImplicits, writeImplicits,
          List.filterMap_nil, load_imm_ok,
          archReadWord_eq', archWriteWord_eq, archShiftCount_eq, archShiftVal_eq, archShiftFlags_eq,
          ByteEval.merge_allSet, List.append_nil,
          bind, Except.bind, pure, Except.pure, Except.mapError]
        cases hld : dst.load bs.core o.w with
        | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
        | ok v =>
            cases hst : dst.store bs.core o.w ⟨(op.apply o.w v (shiftCount o.w imm)).setWidth 64⟩ bs.core <;>
              simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
    | [] | [_] | _ :: _ :: _ :: _ => simp [slotsAccept] at hok
  · have hdesc : desc o = Table.shiftDesc op o.w .MC := by cases op <;> simp [desc, hw, hform]
    unfold Op.argsOk at hok
    rw [hdesc] at hok
    simp only [Table.shiftDesc, Table.rmSlot] at hok
    match args with
    | [dst] =>
        simp only [execShift, Op.exec, Op.run, Op.inputs, Op.stage,
          hdesc, Table.shiftDesc, Table.rmSlot, Table.shiftSem,
          readSlots, writeSlots, readImplicits, writeImplicits, Role.reads, Role.writes,
          List.filterMap_nil, List.filterMap_cons,
          Core.readReg, archReadWord_eq', archWriteWord_eq, archShiftCount_eq, archShiftVal_eq,
          archShiftFlags_eq, ByteEval.merge_allSet,
          bind, Except.bind, pure, Except.pure, Except.mapError]
        cases hld : dst.load bs.core o.w with
        | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
        | ok v =>
            cases hst : dst.store bs.core o.w
                ⟨(op.apply o.w v (shiftCount o.w (bs.core.registers .rcx))).setWidth 64⟩ bs.core <;>
              simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
    | [] | _ :: _ :: _ => simp [slotsAccept] at hok

private theorem exec_rotate_eq (op : RotateOp) (o : Op) (bs : ByteEval.State) (len : Nat)
    (args : List Arg) (hw : o.mn = match op with | .rol => .rol | .ror => .ror)
    (hshape : (o.form == .MI || o.form == .MC) = true)
    (hok : o.argsOk args = true) :
    execRotate (SpecState.ofByte bs) (bs.rip + UInt64.ofNat len) op o.w o.form args =
      match ByteEval.execute ⟨.op o args, len⟩ bs with
      | .ok bs' => .ok (SpecState.ofByte bs')
      | .error bf => .error (SpecFault.ofByte bf) := by
  rw [byteExecute_nonctrl (by cases op <;> simp [hw]) (by cases op <;> simp [hw])
    (by intro c; cases op <;> simp [hw]) (by cases op <;> simp [hw])]
  cases hform : o.form <;> simp [hform] at hshape
  · have hdesc : desc o = Table.rotateDesc op o.w .MI := by cases op <;> simp [desc, hw, hform]
    unfold Op.argsOk at hok
    rw [hdesc] at hok
    simp only [Table.rotateDesc, Table.rmSlot, Table.immSlot] at hok
    match args with
    | [dst, arg2] =>
        simp only [slotsAccept, List.any_cons, List.any_nil, Bool.or_false,
          Bool.and_eq_true, Bool.and_true] at hok
        obtain ⟨imm, rfl⟩ := accept_imm_any (Or.inl rfl) hok.2
        simp only [execRotate, Op.exec, Op.run, Op.inputs, Op.stage,
          hdesc, Table.rotateDesc, Table.rmSlot, Table.immSlot, Table.rotateSem,
          readSlots, writeSlots, readImplicits, writeImplicits,
          List.filterMap_nil, load_imm_ok,
          archReadWord_eq', archWriteWord_eq, archShiftCount_eq, archRotateVal_eq, archRotateFlags_eq,
          List.append_nil, bind, Except.bind, pure, Except.pure, Except.mapError]
        cases hld : dst.load bs.core o.w with
        | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
        | ok v =>
            cases hst : dst.store bs.core o.w ⟨(op.apply o.w v (shiftCount o.w imm)).setWidth 64⟩ bs.core <;>
              simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
    | [] | [_] | _ :: _ :: _ :: _ => simp [slotsAccept] at hok
  · have hdesc : desc o = Table.rotateDesc op o.w .MC := by cases op <;> simp [desc, hw, hform]
    unfold Op.argsOk at hok
    rw [hdesc] at hok
    simp only [Table.rotateDesc, Table.rmSlot] at hok
    match args with
    | [dst] =>
        simp only [execRotate, Op.exec, Op.run, Op.inputs, Op.stage,
          hdesc, Table.rotateDesc, Table.rmSlot, Table.rotateSem,
          readSlots, writeSlots, readImplicits, writeImplicits, Role.reads, Role.writes,
          List.filterMap_nil, List.filterMap_cons,
          Core.readReg, archReadWord_eq', archWriteWord_eq, archShiftCount_eq, archRotateVal_eq,
          archRotateFlags_eq, bind, Except.bind, pure, Except.pure, Except.mapError]
        cases hld : dst.load bs.core o.w with
        | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
        | ok v =>
            cases hst : dst.store bs.core o.w
                ⟨(op.apply o.w v (shiftCount o.w (bs.core.registers .rcx))).setWidth 64⟩ bs.core <;>
              simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
    | [] | _ :: _ :: _ => simp [slotsAccept] at hok

private theorem exec_alu_eq (mn : Mnemonic) (w : Width) (form : OpEn) (srcw : Width)
    (arith : Table.Arith) (aop : AluOp) (bs : ByteEval.State) (len : Nat) (args : List Arg)
    (h1 : mn ≠ .call) (h2 : mn ≠ .jmp) (h3 : ∀ c, mn ≠ .jcc c) (h4 : mn ≠ .ret)
    (hdesc : desc ⟨mn, w, form, srcw⟩ = Table.arithDesc arith w form)
    (hop : arith.operation = some aop)
    (hok : Op.argsOk ⟨mn, w, form, srcw⟩ args = true)
    (f : Word → Word → Word) (fl : Word → Word → ByteEval.Flags)
    (hf : ∀ l r, f l r = aop.eval l r)
    (hfl : ∀ l r, fl l r = ByteEval.aluFlags aop w l r) :
    (match args with
      | [dst, src] => do
          let l ← archReadWord (SpecState.ofByte bs) w dst
          let r ← archReadWord (SpecState.ofByte bs) w src
          let st' ← archWriteWord (SpecState.ofByte bs) (SpecState.ofByte bs) w dst (f l r)
          .ok { st' with rip := bs.rip + UInt64.ofNat len, flags := fl l r }
      | _ => .error (.decode bs.rip)) =
    match ByteEval.execute ⟨.op ⟨mn, w, form, srcw⟩ args, len⟩ bs with
    | .ok bs' => .ok (SpecState.ofByte bs')
    | .error bf => .error (SpecFault.ofByte bf) := by
  rw [byteExecute_nonctrl h1 h2 h3 h4]
  unfold Op.argsOk at hok
  rw [hdesc] at hok
  have hrole : arith.role = .readWrite := by simp [Table.Arith.role, hop]
  have hsem : arith.sem w = Table.aluSem aop w := by simp [Table.Arith.sem, hop]
  have hrow : ∃ s1 s2, (Table.arithDesc arith w form).slots = [s1, s2] ∧
      s1.width = w ∧ s2.width = w ∧ s1.role = .readWrite ∧ s2.role = .read ∧
      (Table.arithDesc arith w form).flagsOut = Table.allSet ∧
      (Table.arithDesc arith w form).stack = .none ∧
      (Table.arithDesc arith w form).vecSem = none ∧
      (Table.arithDesc arith w form).implicit = [] ∧
      (Table.arithDesc arith w form).sem = Table.aluSem aop w := by
    cases form <;>
      exact ⟨_, _, rfl, rfl, rfl, hrole, rfl, rfl, rfl, rfl, rfl, hsem⟩
  obtain ⟨s1, s2, hss, hw1, hw2, hr1, hr2, hfout, hstk, hvec, himp, hsem'⟩ := hrow
  match args with
  | [dst, src] =>
      simp only [Op.exec, Op.run, Op.inputs, Op.stage, hdesc, hfout, hstk, hvec, himp, hsem',
        hss, hw1, hw2, hr1, hr2, Table.aluSem,
        readSlots, writeSlots, readImplicits, writeImplicits, List.filterMap_nil,
        archReadWord_eq', archWriteWord_eq, List.append_nil, ByteEval.merge_allSet,
        hf, hfl, bind, Except.bind, pure, Except.pure, Except.mapError]
      cases hld1 : dst.load bs.core w with
      | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
      | ok l =>
          cases hld2 : src.load bs.core w with
          | error mf => simp [SpecFault.ofByte, ByteEval.Fault.ofExec]
          | ok r =>
              cases hst : dst.store bs.core w (aop.eval l r) bs.core <;> simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
  | [] | [_] | _ :: _ :: _ :: _ =>
      rw [hss] at hok; simp [slotsAccept] at hok

private theorem exec_cmptest_eq (mn : Mnemonic) (w : Width) (form : OpEn) (srcw : Width)
    (bs : ByteEval.State) (len : Nat) (args : List Arg)
    (h1 : mn ≠ .call) (h2 : mn ≠ .jmp) (h3 : ∀ c, mn ≠ .jcc c) (h4 : mn ≠ .ret)
    (hok : Op.argsOk ⟨mn, w, form, srcw⟩ args = true)
    (s : SemIn → Except SemFault SemOut)
    (fl : Word → Word → ByteEval.Flags)
    (hrow : ∃ s1 s2, (desc ⟨mn, w, form, srcw⟩).slots = [s1, s2] ∧
      s1.width = w ∧ s2.width = w ∧ s1.role = .read ∧ s2.role = .read ∧
      (desc ⟨mn, w, form, srcw⟩).flagsOut = Table.allSet ∧
      (desc ⟨mn, w, form, srcw⟩).stack = .none ∧
      (desc ⟨mn, w, form, srcw⟩).vecSem = none ∧
      (desc ⟨mn, w, form, srcw⟩).implicit = [] ∧
      (desc ⟨mn, w, form, srcw⟩).sem = s)
    (hs : ∀ l r fl0, s ⟨[l, r], fl0⟩ = .ok { results := [], flags := fl l r }) :
    (match args with
      | [lhs, rhs] => do
          let l ← archReadWord (SpecState.ofByte bs) w lhs
          let r ← archReadWord (SpecState.ofByte bs) w rhs
          .ok { SpecState.ofByte bs with rip := bs.rip + UInt64.ofNat len, flags := fl l r }
      | _ => .error (.decode bs.rip)) =
    match ByteEval.execute ⟨.op ⟨mn, w, form, srcw⟩ args, len⟩ bs with
    | .ok bs' => .ok (SpecState.ofByte bs')
    | .error bf => .error (SpecFault.ofByte bf) := by
  rw [byteExecute_nonctrl h1 h2 h3 h4]
  obtain ⟨s1, s2, hss, hw1, hw2, hr1, hr2, hfout, hstk, hvec, himp, hsem⟩ := hrow
  unfold Op.argsOk at hok; rw [hss] at hok
  match args with
  | [lhs, rhs] =>
      simp only [Op.exec, Op.run, Op.inputs, Op.stage, hfout, hstk, hvec, himp, hsem,
        hss, hw1, hw2, hr1, hr2, readSlots, writeSlots, readImplicits, writeImplicits,
        List.filterMap_nil, archReadWord_eq', List.append_nil, ByteEval.merge_allSet,
        bind, Except.bind, pure, Except.pure, Except.mapError]
      cases hld1 : lhs.load bs.core w with
      | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
      | ok l =>
          cases hld2 : rhs.load bs.core w <;>
            simp [hs, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
  | [] | [_] | _ :: _ :: _ :: _ => simp [slotsAccept] at hok

private theorem exec_carry_eq (mn : Mnemonic) (w : Width) (form : OpEn) (srcw : Width)
    (bs : ByteEval.State) (len : Nat) (args : List Arg)
    (h1 : mn ≠ .call) (h2 : mn ≠ .jmp) (h3 : ∀ c, mn ≠ .jcc c) (h4 : mn ≠ .ret)
    (hok : Op.argsOk ⟨mn, w, form, srcw⟩ args = true)
    (s : SemIn → Except SemFault SemOut)
    (f : Word → Word → Bool → Word) (fl : Word → Word → Bool → ByteEval.Flags)
    (hrow : ∃ s1 s2, (desc ⟨mn, w, form, srcw⟩).slots = [s1, s2] ∧
      s1.width = w ∧ s2.width = w ∧ s1.role = .readWrite ∧ s2.role = .read ∧
      (desc ⟨mn, w, form, srcw⟩).flagsOut = Table.allSet ∧
      (desc ⟨mn, w, form, srcw⟩).flagsIn = [.cf] ∧
      (desc ⟨mn, w, form, srcw⟩).stack = .none ∧
      (desc ⟨mn, w, form, srcw⟩).vecSem = none ∧
      (desc ⟨mn, w, form, srcw⟩).implicit = [] ∧
      (desc ⟨mn, w, form, srcw⟩).sem = s)
    (hsNone : ∀ l r fl0, fl0.carry = none → s ⟨[l, r], fl0⟩ = .error (.undefinedCondition .unsignedLt))
    (hsSome : ∀ l r fl0 cf, fl0.carry = some cf →
      s ⟨[l, r], fl0⟩ = .ok { results := [f l r cf], flags := fl l r cf }) :
    (match args with
      | [dst, src] => do
          let l ← archReadWord (SpecState.ofByte bs) w dst
          let r ← archReadWord (SpecState.ofByte bs) w src
          match bs.flags.carry with
          | none => .error (.undefinedFlag .unsignedLt)
          | some cf => do
              let st' ← archWriteWord (SpecState.ofByte bs) (SpecState.ofByte bs) w dst (f l r cf)
              .ok { st' with rip := bs.rip + UInt64.ofNat len, flags := fl l r cf }
      | _ => .error (.decode bs.rip)) =
    match ByteEval.execute ⟨.op ⟨mn, w, form, srcw⟩ args, len⟩ bs with
    | .ok bs' => .ok (SpecState.ofByte bs')
    | .error bf => .error (SpecFault.ofByte bf) := by
  rw [byteExecute_nonctrl h1 h2 h3 h4]
  obtain ⟨s1, s2, hss, hw1, hw2, hr1, hr2, hfout, hfin, hstk, hvec, himp, hsem⟩ := hrow
  unfold Op.argsOk at hok; rw [hss] at hok
  match args with
  | [dst, src] =>
      simp only [Op.exec, Op.run, Op.inputs, Op.stage, hfout, hfin, hstk, hvec, himp, hsem,
        hss, hw1, hw2, hr1, hr2, readSlots, writeSlots, readImplicits, writeImplicits,
        List.filterMap_nil,
        archReadWord_eq', archWriteWord_eq, List.append_nil, ByteEval.merge_allSet,
        bind, Except.bind, pure, Except.pure, Except.mapError]
      cases hld1 : dst.load bs.core w with
      | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
      | ok l =>
          cases hld2 : src.load bs.core w with
          | error mf => simp [SpecFault.ofByte, ByteEval.Fault.ofExec]
          | ok r =>
              cases hcf : bs.flags.carry with
              | none =>
                  have hr : (ByteEval.Flags.restrict [.cf] bs.flags).carry = none := by
                    simp [ByteEval.Flags.restrict, hcf]
                  simp [hsNone l r _ hr, SpecFault.ofByte, ByteEval.Fault.ofExec]
              | some cf =>
                  have hr : (ByteEval.Flags.restrict [.cf] bs.flags).carry = some cf := by
                    simp [ByteEval.Flags.restrict, hcf]
                  simp only [hsSome l r _ cf hr]
                  cases hst : dst.store bs.core w (f l r cf) bs.core <;>
                    simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
  | [] | [_] | _ :: _ :: _ :: _ => simp [slotsAccept] at hok

private theorem exec_unary_rw_eq (mn : Mnemonic) (w : Width) (form : OpEn) (srcw : Width)
    (bs : ByteEval.State) (len : Nat) (args : List Arg)
    (h1 : mn ≠ .call) (h2 : mn ≠ .jmp) (h3 : ∀ c, mn ≠ .jcc c) (h4 : mn ≠ .ret)
    (hok : Op.argsOk ⟨mn, w, form, srcw⟩ args = true)
    (s : SemIn → Except SemFault SemOut)
    (fout : Flag → FlagEffect)
    (f : Word → Word) (fl : Word → ByteEval.Flags)
    (hrow : ∃ s1, (desc ⟨mn, w, form, srcw⟩).slots = [s1] ∧
      s1.width = w ∧ s1.role = .readWrite ∧
      (desc ⟨mn, w, form, srcw⟩).flagsOut = fout ∧
      (desc ⟨mn, w, form, srcw⟩).stack = .none ∧
      (desc ⟨mn, w, form, srcw⟩).vecSem = none ∧
      (desc ⟨mn, w, form, srcw⟩).implicit = [] ∧
      (desc ⟨mn, w, form, srcw⟩).sem = s)
    (hs : ∀ v fl0, s ⟨[v], fl0⟩ = .ok { results := [f v], flags := fl v }) :
    (match args with
      | [dst] => do
          let v ← archReadWord (SpecState.ofByte bs) w dst
          let st' ← archWriteWord (SpecState.ofByte bs) (SpecState.ofByte bs) w dst (f v)
          .ok { st' with rip := bs.rip + UInt64.ofNat len, flags := bs.flags.merge fout (fl v) }
      | _ => .error (.decode bs.rip)) =
    match ByteEval.execute ⟨.op ⟨mn, w, form, srcw⟩ args, len⟩ bs with
    | .ok bs' => .ok (SpecState.ofByte bs')
    | .error bf => .error (SpecFault.ofByte bf) := by
  rw [byteExecute_nonctrl h1 h2 h3 h4]
  obtain ⟨s1, hss, hw1, hr1, hfout, hstk, hvec, himp, hsem⟩ := hrow
  unfold Op.argsOk at hok; rw [hss] at hok
  match args with
  | [dst] =>
      simp only [Op.exec, Op.run, Op.inputs, Op.stage, hfout, hstk, hvec, himp, hsem,
        hss, hw1, hr1, readSlots, writeSlots, readImplicits, writeImplicits,
        List.filterMap_nil,
        archReadWord_eq', archWriteWord_eq, List.append_nil,
        bind, Except.bind, pure, Except.pure, Except.mapError]
      cases hld : dst.load bs.core w with
      | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
      | ok v =>
          simp only [hs]
          cases hst : dst.store bs.core w (f v) bs.core <;>
            simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
  | [] | _ :: _ :: _ => simp [slotsAccept] at hok

private theorem exec_move_ext_eq (mn : Mnemonic) (w : Width) (form : OpEn) (srcw : Width)
    (rw_ : Width) (bs : ByteEval.State) (len : Nat) (args : List Arg)
    (h1 : mn ≠ .call) (h2 : mn ≠ .jmp) (h3 : ∀ c, mn ≠ .jcc c) (h4 : mn ≠ .ret)
    (hok : Op.argsOk ⟨mn, w, form, srcw⟩ args = true)
    (s : SemIn → Except SemFault SemOut)
    (f : Word → Word)
    (hrow : ∃ s1 s2, (desc ⟨mn, w, form, srcw⟩).slots = [s1, s2] ∧
      s1.width = w ∧ s2.width = rw_ ∧ s1.role = .write ∧ s2.role = .read ∧
      (desc ⟨mn, w, form, srcw⟩).flagsOut = (fun _ => .unchanged) ∧
      (desc ⟨mn, w, form, srcw⟩).stack = .none ∧
      (desc ⟨mn, w, form, srcw⟩).vecSem = none ∧
      (desc ⟨mn, w, form, srcw⟩).implicit = [] ∧
      (desc ⟨mn, w, form, srcw⟩).sem = s)
    (hs : ∀ v fl0, s ⟨[v], fl0⟩ = .ok { results := [f v] }) :
    (match args with
      | [dst, src] => do
          let v ← archReadWord (SpecState.ofByte bs) rw_ src
          let st' ← archWriteWord (SpecState.ofByte bs) (SpecState.ofByte bs) w dst (f v)
          .ok { st' with rip := bs.rip + UInt64.ofNat len }
      | _ => .error (.decode bs.rip)) =
    match ByteEval.execute ⟨.op ⟨mn, w, form, srcw⟩ args, len⟩ bs with
    | .ok bs' => .ok (SpecState.ofByte bs')
    | .error bf => .error (SpecFault.ofByte bf) := by
  rw [byteExecute_nonctrl h1 h2 h3 h4]
  obtain ⟨s1, s2, hss, hw1, hw2, hr1, hr2, hfout, hstk, hvec, himp, hsem⟩ := hrow
  unfold Op.argsOk at hok; rw [hss] at hok
  match args with
  | [dst, src] =>
      simp only [Op.exec, Op.run, Op.inputs, Op.stage, hfout, hstk, hvec, himp, hsem,
        hss, hw1, hw2, hr1, hr2, readSlots, writeSlots, readImplicits, writeImplicits,
        List.filterMap_nil,
        archReadWord_eq', archWriteWord_eq, List.append_nil,
        ByteEval.Flags.merge, FlagEffect.pick,
        bind, Except.bind, pure, Except.pure, Except.mapError]
      cases hld : src.load bs.core rw_ with
      | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
      | ok v =>
          simp only [hs]
          cases hst : dst.store bs.core w (f v) bs.core <;>
            simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
  | [] | [_] | _ :: _ :: _ :: _ => simp [slotsAccept] at hok

private theorem exec_bitcnt_eq (mn : Mnemonic) (w : Width) (form : OpEn) (srcw : Width)
    (bs : ByteEval.State) (len : Nat) (args : List Arg)
    (h1 : mn ≠ .call) (h2 : mn ≠ .jmp) (h3 : ∀ c, mn ≠ .jcc c) (h4 : mn ≠ .ret)
    (hok : Op.argsOk ⟨mn, w, form, srcw⟩ args = true)
    (s : SemIn → Except SemFault SemOut)
    (fout : Flag → FlagEffect) (f : Word → Word) (fl : Word → ByteEval.Flags)
    (hrow : ∃ s1 s2, (desc ⟨mn, w, form, srcw⟩).slots = [s1, s2] ∧
      s1.width = w ∧ s2.width = w ∧ s1.role = .write ∧ s2.role = .read ∧
      (desc ⟨mn, w, form, srcw⟩).flagsOut = fout ∧
      (desc ⟨mn, w, form, srcw⟩).stack = .none ∧
      (desc ⟨mn, w, form, srcw⟩).vecSem = none ∧
      (desc ⟨mn, w, form, srcw⟩).implicit = [] ∧
      (desc ⟨mn, w, form, srcw⟩).sem = s)
    (hs : ∀ v fl0, s ⟨[v], fl0⟩ = .ok { results := [f v], flags := fl v }) :
    (match args with
      | [dst, src] => do
          let v ← archReadWord (SpecState.ofByte bs) w src
          let st' ← archWriteWord (SpecState.ofByte bs) (SpecState.ofByte bs) w dst (f v)
          .ok { st' with rip := bs.rip + UInt64.ofNat len, flags := bs.flags.merge fout (fl v) }
      | _ => .error (.decode bs.rip)) =
    match ByteEval.execute ⟨.op ⟨mn, w, form, srcw⟩ args, len⟩ bs with
    | .ok bs' => .ok (SpecState.ofByte bs')
    | .error bf => .error (SpecFault.ofByte bf) := by
  rw [byteExecute_nonctrl h1 h2 h3 h4]
  obtain ⟨s1, s2, hss, hw1, hw2, hr1, hr2, hfout, hstk, hvec, himp, hsem⟩ := hrow
  unfold Op.argsOk at hok; rw [hss] at hok
  match args with
  | [dst, src] =>
      simp only [Op.exec, Op.run, Op.inputs, Op.stage, hfout, hstk, hvec, himp, hsem,
        hss, hw1, hw2, hr1, hr2, readSlots, writeSlots, readImplicits, writeImplicits,
        List.filterMap_nil,
        archReadWord_eq', archWriteWord_eq, List.append_nil,
        bind, Except.bind, pure, Except.pure, Except.mapError]
      cases hld : src.load bs.core w with
      | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
      | ok v =>
          simp only [hs]
          cases hst : dst.store bs.core w (f v) bs.core <;>
            simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
  | [] | [_] | _ :: _ :: _ :: _ => simp [slotsAccept] at hok

private theorem archWriteWord_flags (st0 st st' : SpecState) (w : Width) (dst : Arg) (v : Word)
    (h : archWriteWord st0 st w dst v = .ok st') : st'.flags = st.flags := by
  cases dst with
  | reg r =>
      simp only [archWriteWord, Except.ok.injEq] at h
      rw [← h]; cases w <;> rfl
  | xmm _ =>
      simp only [archWriteWord, Except.ok.injEq] at h
      rw [← h]
  | imm _ =>
      simp only [archWriteWord, Except.ok.injEq] at h
      rw [← h]
  | mem a =>
      simp only [archWriteWord] at h
      cases hw : st.mem.write? w (archMemAddr a st0) v with
      | error _ => simp [hw, Except.mapError, bind, Except.bind] at h
      | ok m' =>
          simp only [hw, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          rw [← h]

private theorem archIdiv_eq (w : Width) (d lo hi : Word) :
    archIdiv w d lo hi =
      match Table.idivResult w d lo hi with
      | some qr => .ok qr
      | none => .error .divideError := by
  unfold archIdiv Table.idivResult
  simp only [archBv, archTrunc_eq]
  change (if ((BitVec.setWidth w.bits d.toBitVec).toInt == 0) = true then (Except.error SpecFault.divideError : Except SpecFault (Word × Word)) else _) = _
  by_cases hd0 : (BitVec.setWidth w.bits d.toBitVec).toInt = 0
  · simp [hd0]
  · have hbeq : ((BitVec.setWidth w.bits d.toBitVec).toInt == 0) = false := beq_eq_false_iff_ne.mpr hd0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

private theorem width_truncate_lt (w : Width) (x : Word) :
    (w.truncate x).toNat < 2 ^ w.bits := by
  cases w with
  | w8 =>
      change (x.toNat &&& (2 ^ 8 - 1)) < 2 ^ 8
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  | w16 =>
      change (x.toNat &&& (2 ^ 16 - 1)) < 2 ^ 16
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  | w32 =>
      change (x.toNat &&& (2 ^ 32 - 1)) < 2 ^ 32
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  | w64 =>
      change (x.toNat &&& (2 ^ 64 - 1)) < 2 ^ 64
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)

private theorem mul_flags_merge_eq (w : Width) (bs : ByteEval.State) (f : Word) :
    archUmulFlags (UInt64.ofNat ((w.truncate f).toNat * (w.truncate (bs.core.registers .rax)).toNat / 2 ^ w.bits)).toNat =
      bs.flags.merge Table.mulEffect
        (ByteEval.umulFlags ((w.truncate f).toNat * (w.truncate (bs.core.registers .rax)).toNat / 2 ^ w.bits)) := by
  have h1 := width_truncate_lt w f
  have h2 := width_truncate_lt w (bs.core.registers .rax)
  have h3 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have h4 := Nat.div_lt_of_lt_mul h3
  have hlt : (w.truncate f).toNat * (w.truncate (bs.core.registers .rax)).toNat / 2 ^ w.bits < 2 ^ 64 := by
    cases w <;> simp [Width.bits] at h4 ⊢ <;> omega
  have hmod : (UInt64.ofNat ((w.truncate f).toNat * (w.truncate (bs.core.registers .rax)).toNat / 2 ^ w.bits)).toNat =
      (w.truncate f).toNat * (w.truncate (bs.core.registers .rax)).toNat / 2 ^ w.bits := by
    change _ % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt hlt
  simp [archUmulFlags, ByteEval.umulFlags, ByteEval.Flags.merge, Table.mulEffect, FlagEffect.pick, hmod]

private theorem mul_exec_arm_eq (w : Width) (bs : ByteEval.State) (len : Nat) (f : Word) :
    let (lo, hi) := archUmul w f (bs.core.registers .rax)
    Except.ok (α := SpecState) (ε := SpecFault)
      { archWriteReg (archWriteReg (SpecState.ofByte bs) w .rax lo) w .rdx hi with
        rip := bs.rip + UInt64.ofNat len, flags := archUmulFlags hi.toNat } =
      Except.ok (SpecState.ofByte
        { core := (bs.core.writeReg w .rax
            (UInt64.ofNat ((w.truncate f).toNat * (w.truncate (bs.core.registers .rax)).toNat % 2 ^ w.bits))).writeReg w .rdx
            (UInt64.ofNat ((w.truncate f).toNat * (w.truncate (bs.core.registers .rax)).toNat / 2 ^ w.bits))
          rip := bs.rip + UInt64.ofNat len
          flags := bs.flags.merge Table.mulEffect
            (ByteEval.umulFlags ((w.truncate f).toNat * (w.truncate (bs.core.registers .rax)).toNat / 2 ^ w.bits)) }) := by
  dsimp only [archUmul]
  simp only [archTrunc_eq, archWriteReg_eq, mul_flags_merge_eq]
  simp only [SpecState.ofByte]

/-- Exact equality between the independent `BitVec` architectural spec `archExec`
(`specExec`) and mapping `ByteEval.execute` across every valid row of `Op.rows`. -/
theorem specExec_eq_byteExecute (dec : Decode.Decoded) (bs : ByteEval.State)
    (hvalid : (SpecInsn.ofDecoded dec).op ∈ Op.rows ∧
      (SpecInsn.ofDecoded dec).op.argsOk (SpecInsn.ofDecoded dec).args = true) :
    specExec (SpecInsn.ofDecoded dec) (SpecState.ofByte bs) =
      match ByteEval.execute dec bs with
      | .ok bs' => .ok (SpecState.ofByte bs')
      | .error bf => .error (SpecFault.ofByte bf) := by
  cases dec with
  | mk op len =>
    cases op with
    | op o args =>
      cases o with
      | mk mn w form srcw =>
        rcases hvalid with ⟨hrow, hok⟩
        have hs := row_shape hrow
        unfold specExec archExec SpecInsn.ofDecoded
        unfold SpecInsn.ofDecoded at hrow hok hs
        dsimp only at hrow hok hs ⊢
        cases mn with
        | call =>
            unfold Op.argsOk at hok
            simp only [desc, Table.callDesc, Table.relSlot] at hok
            cases args with
            | nil => simp [slotsAccept] at hok
            | cons a1 rest =>
                cases rest with
                | cons _ _ => simp [slotsAccept] at hok
                | nil =>
                    cases a1 with
                    | reg _ | xmm _ | mem _ => simp [slotsAccept, ArgKind.accepts] at hok
                    | imm disp =>
                        unfold ByteEval.execute
                        simp only [archWriteReg_eq, Core.readReg, Core.setReg,
                          bind, Except.bind, pure, Except.pure, Except.mapError]
                        cases hwr : bs.core.memory.write64? (bs.core.registers .rsp - 8)
                            (bs.rip + UInt64.ofNat len) <;>
                          simp [hwr, archWriteReg, Core.setReg, registers_set_eq_ite, SpecState.ofByte, SpecFault.ofByte]
        | jmp =>
            have hform : form = .D32 := by
              cases form <;> simp [validRowShape] at hs <;> rfl
            subst hform
            unfold Op.argsOk at hok
            simp only [desc, Table.jmpDesc] at hok
            cases w with
            | w8 =>
                cases args with
                | nil => simp [slotsAccept] at hok
                | cons a1 rest =>
                    cases rest with
                    | cons _ _ => simp [slotsAccept] at hok
                    | nil =>
                        cases a1 with
                        | imm disp => simp [ByteEval.execute, pure, Except.pure, SpecState.ofByte]
                        | reg _ | xmm _ | mem _ => simp [slotsAccept, Table.rel8Slot, ArgKind.accepts] at hok
            | w16 =>
                cases srcw with
                | w16 =>
                    cases args with
                    | nil => simp [slotsAccept] at hok
                    | cons a1 rest =>
                        cases rest with
                        | cons _ _ => simp [slotsAccept] at hok
                        | nil =>
                            cases a1 with
                            | mem a =>
                                unfold ByteEval.execute
                                simp [Op.exec, Op.run, Op.inputs, Op.stage, desc,
                                  Table.jmpDesc, Table.rmSlot, Table.controlSem,
                                  readSlots, writeSlots, readImplicits, writeImplicits,
                                  ByteEval.Flags.merge, FlagEffect.pick,
                                  bind, Except.bind, pure, Except.pure, Except.mapError, SpecState.ofByte]
                            | reg r =>
                                unfold ByteEval.execute
                                simp [Op.exec, Op.run, Op.inputs, Op.stage, desc,
                                  Table.jmpDesc, Table.rmSlot, Table.controlSem,
                                  readSlots, writeSlots, readImplicits, writeImplicits,
                                  ByteEval.Flags.merge, FlagEffect.pick,
                                  bind, Except.bind, pure, Except.pure, Except.mapError, SpecState.ofByte]
                            | xmm _ | imm _ =>
                                simp [slotsAccept, Table.rmSlot, ArgKind.accepts] at hok
                | w8 | w32 | w64 =>
                    cases args with
                    | cons _ _ => simp [slotsAccept] at hok
                    | nil =>
                        unfold ByteEval.execute
                        simp [Op.exec, Op.run, Op.inputs, Op.stage, desc,
                          Table.jmpDesc, Table.controlSem, readSlots, writeSlots,
                          readImplicits, writeImplicits, ByteEval.Flags.merge, FlagEffect.pick,
                          bind, Except.bind, pure, Except.pure, Except.mapError, SpecState.ofByte]
            | w32 =>
                cases args with
                | nil => simp [slotsAccept] at hok
                | cons a1 rest =>
                    cases rest with
                    | cons _ _ => simp [slotsAccept] at hok
                    | nil =>
                        cases a1 with
                        | mem a =>
                            unfold ByteEval.execute
                            simp [Op.exec, Op.run, Op.inputs, Op.stage, desc,
                              Table.jmpDesc, Table.rmSlot, Table.controlSem,
                              readSlots, writeSlots, readImplicits, writeImplicits,
                              ByteEval.Flags.merge, FlagEffect.pick,
                              bind, Except.bind, pure, Except.pure, Except.mapError, SpecState.ofByte]
                        | reg r =>
                            unfold ByteEval.execute
                            simp [Op.exec, Op.run, Op.inputs, Op.stage, desc,
                              Table.jmpDesc, Table.rmSlot, Table.controlSem,
                              readSlots, writeSlots, readImplicits, writeImplicits,
                              ByteEval.Flags.merge, FlagEffect.pick,
                              bind, Except.bind, pure, Except.pure, Except.mapError, SpecState.ofByte]
                        | xmm _ | imm _ =>
                            simp [slotsAccept, Table.rmSlot, ArgKind.accepts] at hok
            | w64 =>
                cases args with
                | nil => simp [slotsAccept] at hok
                | cons a1 rest =>
                    cases rest with
                    | cons _ _ => simp [slotsAccept] at hok
                    | nil =>
                        cases a1 with
                        | imm disp => simp [ByteEval.execute, pure, Except.pure, SpecState.ofByte]
                        | reg _ | xmm _ | mem _ => simp [slotsAccept, Table.relSlot, ArgKind.accepts] at hok
        | jcc c =>
            unfold Op.argsOk at hok
            simp only [desc, Table.jccDesc] at hok
            cases args with
            | nil => cases w <;> simp [slotsAccept] at hok
            | cons a1 rest =>
                cases rest with
                | cons _ _ => cases w <;> simp [slotsAccept] at hok
                | nil =>
                    cases a1 with
                    | imm disp =>
                        unfold ByteEval.execute
                        simp only [desc, Table.jccDesc, Table.jccSem, archCondEval_eq,
                          bind, Except.bind, pure, Except.pure, Except.mapError, Function.comp]
                        have hr : (bs.flags.restrict c.reads).test c = bs.flags.test c := by
                          cases c <;> simp [Condition.reads, ByteEval.Flags.restrict, ByteEval.Flags.test]
                        rw [hr]
                        simp only [SpecState.ofByte]; cases htst : bs.flags.test c with
                        | none => simp [SpecFault.ofByte, ByteEval.Fault.ofExec, Function.comp]
                        | some b => cases b <;> rfl
                    | reg _ | xmm _ | mem _ =>
                        cases w <;> simp [slotsAccept, Table.rel8Slot, Table.relSlot, ArgKind.accepts] at hok
        | ret =>
            unfold Op.argsOk at hok
            simp only [desc, Table.retDesc] at hok
            cases args with
            | cons _ _ => simp [slotsAccept] at hok
            | nil =>
                unfold ByteEval.execute
                simp only [archWriteReg_eq, Core.readReg, Core.setReg,
                  bind, Except.bind, pure, Except.pure, Except.mapError]
                cases hrd : bs.core.memory.read64? (bs.core.registers .rsp) <;>
                  simp [hrd, archWriteReg, Core.writeReg, Core.setReg, registers_set_eq_ite, SpecState.ofByte, SpecFault.ofByte]
        | add => exact exec_alu_eq .add w form srcw Table.addArith .add bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl hok (· + ·) (archAddFlags w) (fun _ _ => rfl) (archAddFlags_eq w)
        | or  => exact exec_alu_eq .or  w form srcw Table.orArith  .or  bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl hok (· ||| ·) (fun l r => archLogicFlags w (l ||| r)) (fun _ _ => rfl) (archLogicFlags_or_eq w)
        | and => exact exec_alu_eq .and w form srcw Table.andArith .and bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl hok (· &&& ·) (fun l r => archLogicFlags w (l &&& r)) (fun _ _ => rfl) (archLogicFlags_and_eq w)
        | sub => exact exec_alu_eq .sub w form srcw Table.subArith .sub bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl hok (· - ·) (archSubFlags w) (fun _ _ => rfl) (archSubFlags_eq w)
        | xor => exact exec_alu_eq .xor w form srcw Table.xorArith .xor bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl hok (· ^^^ ·) (fun l r => archLogicFlags w (l ^^^ r)) (fun _ _ => rfl) (archLogicFlags_xor_eq w)
        | cmp =>
            exact exec_cmptest_eq .cmp w form srcw bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) hok
              (Table.cmpSem w) (archSubFlags w)
              (by cases form <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
              (fun l r _ => by simp [Table.cmpSem, archSubFlags_eq])
        | test =>
            exact exec_cmptest_eq .test w form srcw bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) hok
              (Table.testSem w) (fun l r => archLogicFlags w (l &&& r))
              (by cases form <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
              (fun l r _ => by simp [Table.testSem, archLogicFlags_and_eq])
        | adc =>
            exact exec_carry_eq .adc w form srcw bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) hok
              (Table.adcSem w) (fun l r cf => l + r + if cf then 1 else 0) (archAdcFlags w)
              (by cases form <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
              (fun l r fl0 h => by simp [Table.adcSem, h])
              (fun l r fl0 cf h => by simp [Table.adcSem, h, archAdcFlags_eq])
        | sbb =>
            exact exec_carry_eq .sbb w form srcw bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) hok
              (Table.sbbSem w) (fun l r cf => l - r - if cf then 1 else 0) (archSbbFlags w)
              (by cases form <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
              (fun l r fl0 h => by simp [Table.sbbSem, h])
              (fun l r fl0 cf h => by simp [Table.sbbSem, h, archSbbFlags_eq])
        | adcx =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            cases args with
            | nil => simp [desc, Table.adcxDesc, slotsAccept] at hok
            | cons dst rest =>
                cases rest with
                | nil => simp [desc, Table.adcxDesc, slotsAccept] at hok
                | cons src rest2 =>
                    cases rest2 with
                    | cons _ _ => simp [desc, Table.adcxDesc, slotsAccept] at hok
                    | nil =>
                        simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.adcxDesc,
                          Table.regSlot, Table.rmSlot, readSlots, writeSlots, readImplicits, writeImplicits,
                          List.filterMap_nil, list_headD_cons, list_tail_cons,
                          archReadWord_eq', archWriteWord_eq, List.append_nil,
                          ByteEval.Flags.restrict, ByteEval.Flags.merge, Table.cfOnlyEffect, FlagEffect.pick,
                          List.contains_cons, List.contains_nil, beq_self_eq_true, Bool.or_false, ↓reduceIte,
                          bind, Except.bind, pure, Except.pure, Except.mapError]
                        cases hld1 : dst.load bs.core w with
                        | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
                        | ok l =>
                            cases hld2 : src.load bs.core w with
                            | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
                            | ok r =>
                                simp only [SpecState.ofByte]; cases hcf : bs.flags.carry with
                                | none => simp [Table.adcxSem, ByteEval.Flags.restrict, SpecFault.ofByte, ByteEval.Fault.ofExec]
                                | some cf =>
                                    simp only [Table.adcxSem, hcf, archAdcFlags_eq]
                                    cases hst : dst.store bs.core w (l + r + if cf then 1 else 0) bs.core <;>
                                      simp [hst, flags_eta, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
        | adox =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            cases args with
            | nil => simp [desc, Table.adoxDesc, slotsAccept] at hok
            | cons dst rest =>
                cases rest with
                | nil => simp [desc, Table.adoxDesc, slotsAccept] at hok
                | cons src rest2 =>
                    cases rest2 with
                    | cons _ _ => simp [desc, Table.adoxDesc, slotsAccept] at hok
                    | nil =>
                        simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.adoxDesc,
                          Table.regSlot, Table.rmSlot, readSlots, writeSlots, readImplicits, writeImplicits,
                          List.filterMap_nil, list_headD_cons, list_tail_cons,
                          archReadWord_eq', archWriteWord_eq, List.append_nil,
                          ByteEval.Flags.restrict, ByteEval.Flags.merge, Table.ofOnlyEffect, FlagEffect.pick,
                          List.contains_cons, List.contains_nil, beq_self_eq_true, Bool.or_false, ↓reduceIte,
                          bind, Except.bind, pure, Except.pure, Except.mapError]
                        cases hld1 : dst.load bs.core w with
                        | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
                        | ok l =>
                            cases hld2 : src.load bs.core w with
                            | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
                            | ok r =>
                                simp only [SpecState.ofByte]; cases hov : bs.flags.overflow with
                                | none => simp [Table.adoxSem, ByteEval.Flags.restrict, SpecFault.ofByte, ByteEval.Fault.ofExec]
                                | some ov =>
                                    simp only [Table.adoxSem, hov, archAdcFlags_eq]
                                    cases hst : dst.store bs.core w (l + r + if ov then 1 else 0) bs.core <;>
                                      simp [hst, flags_eta, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
        | not =>
            have h := exec_unary_rw_eq .not w form srcw bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) hok
              Table.notSem (fun _ => .unchanged) (~~~ ·) (fun _ => {})
              ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ => rfl)
            rw [← h]
            match args with
            | [] | _ :: _ :: _ => rfl
            | [dst] =>
                simp only [bind, Except.bind, pure, Except.pure]
                cases hld : archReadWord (SpecState.ofByte bs) w dst with
                | error _ => rfl
                | ok v =>
                    dsimp only
                    cases hst : archWriteWord (SpecState.ofByte bs) (SpecState.ofByte bs) w dst (~~~v) with
                    | error _ => rfl
                    | ok st' =>
                        simp [ByteEval.Flags.merge, FlagEffect.pick, flags_eta, archWriteWord_flags _ _ _ _ _ _ hst, SpecState.ofByte]
        | neg =>
            have h := exec_unary_rw_eq .neg w form srcw bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) hok
              (Table.negSem w) Table.allSet (0 - ·) (archSubFlags w 0)
              ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (fun v _ => by simp [Table.negSem, archSubFlags_eq])
            rw [← h]
            match args with
            | [] | _ :: _ :: _ => rfl
            | [dst] =>
                simp only [bind, Except.bind, pure, Except.pure]
                cases hld : archReadWord (SpecState.ofByte bs) w dst with
                | error _ => rfl
                | ok v =>
                    dsimp only
                    cases hst : archWriteWord (SpecState.ofByte bs) (SpecState.ofByte bs) w dst (0 - v) with
                    | error _ => rfl
                    | ok st' => simp [ByteEval.merge_allSet, SpecState.ofByte]
        | dec =>
            have h := exec_unary_rw_eq .dec w form srcw bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) hok
              (Table.decSem w) Table.decEffect (· - 1)
              (fun v => { carry := none, zero := (archSubFlags w v 1).zero,
                          sign := (archSubFlags w v 1).sign, overflow := (archSubFlags w v 1).overflow })
              ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (fun v _ => by simp [Table.decSem, archSubFlags_eq])
            rw [← h]
            match args with
            | [] | _ :: _ :: _ => rfl
            | [dst] =>
                dsimp only [bind, Except.bind, pure, Except.pure]
                cases archReadWord (SpecState.ofByte bs) w dst with
                | error _ => rfl
                | ok v =>
                    cases archWriteWord (SpecState.ofByte bs) (SpecState.ofByte bs) w dst (v - 1) with
                    | error _ => rfl
                    | ok st' => simp [ByteEval.Flags.merge, Table.decEffect, FlagEffect.pick, SpecState.ofByte]
        | bswap =>
            have h := exec_unary_rw_eq .bswap w form srcw bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) hok
              (Table.bswapSem w) (fun _ => .unchanged) (archBswap w) (fun _ => {})
              ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (fun v _ => by simp [Table.bswapSem, archBswap_eq])
            rw [← h]
            match args with
            | [] | _ :: _ :: _ => rfl
            | [dst] =>
                simp only [bind, Except.bind, pure, Except.pure]
                cases hld : archReadWord (SpecState.ofByte bs) w dst with
                | error _ => rfl
                | ok v =>
                    dsimp only
                    cases hst : archWriteWord (SpecState.ofByte bs) (SpecState.ofByte bs) w dst (archBswap w v) with
                    | error _ => rfl
                    | ok st' =>
                        simp [ByteEval.Flags.merge, FlagEffect.pick, flags_eta, archWriteWord_flags _ _ _ _ _ _ hst, SpecState.ofByte]
        | shl => exact exec_shift_eq .shl ⟨.shl, w, form, srcw⟩ bs len args rfl hs hok
        | shr => exact exec_shift_eq .shr ⟨.shr, w, form, srcw⟩ bs len args rfl hs hok
        | sar => exact exec_shift_eq .sar ⟨.sar, w, form, srcw⟩ bs len args rfl hs hok
        | rol => exact exec_rotate_eq .rol ⟨.rol, w, form, srcw⟩ bs len args rfl hs hok
        | ror => exact exec_rotate_eq .ror ⟨.ror, w, form, srcw⟩ bs len args rfl hs hok
        | mov =>
            exact exec_move_ext_eq .mov w form srcw w bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) hok
              Table.moveSem id
              (by cases form <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
              (fun _ _ => rfl)
        | movzx =>
            exact exec_move_ext_eq .movzx w form srcw srcw bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) hok
              (Table.zeroExtendSem srcw) (archTrunc srcw)
              ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (fun v _ => by simp [Table.zeroExtendSem, archTrunc_eq])
        | movsx =>
            exact exec_move_ext_eq .movsx w form srcw srcw bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) hok
              (Table.signExtendSem srcw) (archSignExt srcw)
              ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (fun v _ => by simp [Table.signExtendSem, archSignExt_eq])
        | movsxd =>
            exact exec_move_ext_eq .movsxd w form srcw .w32 bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) hok
              (Table.signExtendSem .w32) (archSignExt .w32)
              ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (fun v _ => by simp [Table.signExtendSem, archSignExt_eq])
        | lea =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            cases args with
            | nil => simp [desc, Table.leaDesc, slotsAccept] at hok
            | cons dst rest =>
                cases rest with
                | nil => simp [desc, Table.leaDesc, slotsAccept] at hok
                | cons src rest2 =>
                    cases rest2 with
                    | cons _ _ => simp [desc, Table.leaDesc, slotsAccept] at hok
                    | nil =>
                        simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.leaDesc,
                          Table.regSlot, Table.moveSem, readSlots, writeSlots, readImplicits, writeImplicits,
                          List.filterMap_nil, list_headD_cons, list_tail_cons,
                          archArgAddr_eq, archWriteWord_eq, List.append_nil,
                          ByteEval.Flags.merge, FlagEffect.pick,
                          bind, Except.bind, pure, Except.pure, Except.mapError]
                        cases hst : dst.store bs.core w (src.address bs.core) bs.core <;>
                          simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
        | cdq =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            cases args with
            | cons _ _ => simp [desc, Table.cdqDesc, slotsAccept] at hok
            | nil =>
                simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.cdqDesc,
                  Table.signExtendToRdxSem, readSlots, writeSlots, readImplicits, writeImplicits,
                  Role.reads, Role.writes, Core.readReg, Core.writeReg, Core.setReg, registers_set_eq_ite,
                  archWriteReg, archBv, archTrunc_eq, ByteEval.Flags.merge, FlagEffect.pick, flags_eta,
                  bind, Except.bind, pure, Except.pure, Except.mapError, SpecState.ofByte]
                by_cases hm : (BitVec.setWidth Width.w32.bits (bs.core.registers .rax).toBitVec).msb = true <;> simp [hm, Width.truncate, registers_set_eq_ite]
        | cqo =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            cases args with
            | cons _ _ => simp [desc, Table.cqoDesc, slotsAccept] at hok
            | nil =>
                simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.cqoDesc,
                  Table.signExtendToRdxSem, readSlots, writeSlots, readImplicits, writeImplicits,
                  Role.reads, Role.writes, Core.readReg, Core.writeReg, Core.setReg, registers_set_eq_ite,
                  archWriteReg, archBv, archTrunc_eq, ByteEval.Flags.merge, FlagEffect.pick, flags_eta,
                  bind, Except.bind, pure, Except.pure, Except.mapError, SpecState.ofByte]
                by_cases hm : (BitVec.setWidth Width.w64.bits (bs.core.registers .rax).toBitVec).msb = true <;> simp [hm, Width.truncate, registers_set_eq_ite]
        | push =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            cases args with
            | nil => simp [desc, Table.pushDesc, slotsAccept] at hok
            | cons src rest =>
                cases rest with
                | cons _ _ => simp [desc, Table.pushDesc, slotsAccept] at hok
                | nil =>
                    simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.pushDesc,
                      Table.regSlot, Table.moveSem, readSlots, writeSlots, readImplicits, writeImplicits,
                      List.filterMap_nil, list_headD_cons, archReadWord_eq', archWriteReg_eq,
                      Core.readReg, Core.setReg, List.append_nil,
                      ByteEval.Flags.merge, FlagEffect.pick,
                      bind, Except.bind, pure, Except.pure, Except.mapError]
                    cases hld : src.load bs.core .w64 with
                    | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
                    | ok v =>
                        cases hwr : bs.core.memory.write64? (bs.core.registers .rsp - 8) v <;>
                          simp [hwr, archWriteReg, Core.setReg, registers_set_eq_ite, flags_eta, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
        | pop =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            cases args with
            | nil => simp [desc, Table.popDesc, slotsAccept] at hok
            | cons dst rest =>
                cases rest with
                | cons _ _ => simp [desc, Table.popDesc, slotsAccept] at hok
                | nil =>
                    simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.popDesc,
                      Table.regSlot, Table.moveSem, readSlots, writeSlots, readImplicits, writeImplicits,
                      List.filterMap_nil, list_headD_cons, list_tail_cons, archWriteWord_eq, archWriteReg_eq,
                      Core.readReg, Core.setReg, List.nil_append,
                      ByteEval.Flags.merge, FlagEffect.pick,
                      bind, Except.bind, pure, Except.pure, Except.mapError]
                    simp only [SpecState.ofByte]
                    cases hrd : bs.core.memory.read64? (bs.core.registers .rsp) with
                    | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
                    | ok v =>
                        dsimp only
                        cases dst with
                        | reg r => simp [archWriteWord, Arg.store, archWriteReg_eq, Core.writeReg, Core.setReg, registers_set_eq_ite, SpecState.ofByte]
                        | xmm _ => simp [archWriteWord, Arg.store, archWriteReg_eq, Core.writeReg, Core.setReg, registers_set_eq_ite, SpecState.ofByte]
                        | imm _ => simp [archWriteWord, Arg.store, archWriteReg_eq, Core.writeReg, Core.setReg, registers_set_eq_ite, SpecState.ofByte]
                        | mem a =>
                            simp only [archWriteWord, Arg.store, archWriteReg_eq, Core.writeReg, Core.setReg, archMemAddr_eq,
                              SpecState.ofByte, bind, Except.bind, pure, Except.pure, Except.mapError]
                            cases hwr : bs.core.memory.write? .w64 (a.eval bs.core) v <;>
                              simp [hwr, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec, Function.comp]
        | imul =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            simp only [validRowShape, Bool.or_eq_true, beq_iff_eq] at hs
            unfold Op.argsOk at hok
            rcases hs with (rfl | rfl) | rfl
            · cases args with
              | nil => simp [desc, Table.imulDesc, slotsAccept] at hok
              | cons dst rest =>
                  cases rest with
                  | nil => simp [desc, Table.imulDesc, slotsAccept] at hok
                  | cons src rest2 =>
                      cases rest2 with
                      | cons _ _ => simp [desc, Table.imulDesc, slotsAccept] at hok
                      | nil =>
                          simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.imulDesc,
                            Table.regSlot, Table.rmSlot, Table.mulSem, Table.mulEffect,
                            readSlots, writeSlots, readImplicits, writeImplicits,
                            List.filterMap_nil, list_headD_cons, list_tail_cons,
                            archReadWord_eq', archWriteWord_eq, archMulFlags_eq, ByteEval.mulFlags, List.append_nil,
                            ByteEval.Flags.merge, FlagEffect.pick,
                            bind, Except.bind, pure, Except.pure, Except.mapError]
                          cases hld1 : dst.load bs.core w with
                          | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
                          | ok l =>
                              cases hld2 : src.load bs.core w with
                              | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
                              | ok r =>
                                  cases hst : dst.store bs.core w (l * r) bs.core <;>
                                    simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
            · match args with
              | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
                  simp [desc, Table.imulDesc, slotsAccept] at hok
              | [dst, src, a3] =>
                  cases a3 with
                  | reg _ | xmm _ | mem _ =>
                      cases w <;> simp [desc, Table.imulDesc, Table.immSlot, Table.fullImm, Table.ImmKind.argKind, slotsAccept, ArgKind.accepts] at hok
                  | imm imm =>
                      simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.imulDesc,
                        Table.regSlot, Table.rmSlot, Table.immSlot, Table.mulSem, Table.mulEffect,
                        readSlots, writeSlots, readImplicits, writeImplicits,
                        List.filterMap_nil, load_imm_ok, list_headD_cons, list_tail_cons,
                        archReadWord_eq', archWriteWord_eq, archMulFlags_eq, ByteEval.mulFlags, List.append_nil,
                        ByteEval.Flags.merge, FlagEffect.pick,
                        bind, Except.bind, pure, Except.pure, Except.mapError]
                      cases hld : src.load bs.core w with
                      | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
                      | ok l =>
                          cases hst : dst.store bs.core w (l * imm) bs.core <;>
                            simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
            · match args with
              | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
                  simp [desc, Table.imulDesc, slotsAccept] at hok
              | [dst, src, a3] =>
                  cases a3 with
                  | reg _ | xmm _ | mem _ =>
                      simp [desc, Table.imulDesc, Table.immSlot, slotsAccept, ArgKind.accepts] at hok
                  | imm imm =>
                      simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.imulDesc,
                        Table.regSlot, Table.rmSlot, Table.immSlot, Table.mulSem, Table.mulEffect,
                        readSlots, writeSlots, readImplicits, writeImplicits,
                        List.filterMap_nil, load_imm_ok, list_headD_cons, list_tail_cons,
                        archReadWord_eq', archWriteWord_eq, archMulFlags_eq, ByteEval.mulFlags, List.append_nil,
                        ByteEval.Flags.merge, FlagEffect.pick,
                        bind, Except.bind, pure, Except.pure, Except.mapError]
                      cases hld : src.load bs.core w with
                      | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
                      | ok l =>
                          cases hst : dst.store bs.core w (l * imm) bs.core <;>
                            simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
        | mul =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | _ :: _ :: _ => simp [desc, Table.umulDesc, slotsAccept] at hok
            | [src] =>
                simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.umulDesc,
                  Table.rmSlot, Table.umulSem,
                  readSlots, writeSlots, readImplicits, writeImplicits, Role.reads, Role.writes,
                  List.filterMap_nil, List.filterMap_cons, list_headD_cons, list_tail_cons,
                  Core.readReg, archReadWord_eq',
                  bind, Except.bind, pure, Except.pure, Except.mapError]
                cases hld : src.load bs.core w with
                | error mf => simp [hld, SpecFault.ofByte, ByteEval.Fault.ofExec, Function.comp]
                | ok f =>
                    exact mul_exec_arm_eq w bs len f
        | div =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | _ :: _ :: _ => simp [desc, Table.divDesc, slotsAccept] at hok
            | [src] =>
                simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.divDesc,
                  Table.rmSlot, Table.divSem, Table.allUndefined,
                  readSlots, writeSlots, readImplicits, writeImplicits, Role.reads, Role.writes,
                  List.filterMap_nil, List.filterMap_cons, list_headD_cons, list_tail_cons,
                  Core.readReg, archReadWord_eq', archWriteReg_eq, archDiv, archTrunc_eq,
                  ByteEval.Flags.merge, FlagEffect.pick,
                  bind, Except.bind, pure, Except.pure, Except.mapError]
                cases hld : src.load bs.core w with
                | error mf => simp [hld, SpecFault.ofByte, ByteEval.Fault.ofExec, Function.comp]
                | ok d =>
                    simp only [SpecState.ofByte]
                    by_cases hz : ((w.truncate d).toNat == 0 || (w.truncate d).toNat ≤ (w.truncate (bs.core.registers .rdx)).toNat) = true
                    · simp only [hz, ↓reduceIte, SpecFault.ofByte, ByteEval.Fault.ofExec, Function.comp]
                      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hz
                      rcases hz with h0 | hle
                      · simp [h0]
                      · simp [hle]
                    · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_le] at hz
                      have h1 : (w.truncate d).toNat ≠ 0 := hz.1
                      have h2 : ¬ ((w.truncate d).toNat ≤ (w.truncate (bs.core.registers .rdx)).toNat) := Nat.not_le.mpr hz.2
                      simp [h1, h2, archWriteReg_ofByte_raw, archWriteReg, Core.writeReg, Core.setReg, registers_set_eq_ite, flags_eta, SpecState.ofByte]
        | idiv =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | _ :: _ :: _ => simp [desc, Table.idivDesc, slotsAccept] at hok
            | [src] =>
                simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.idivDesc,
                  Table.rmSlot, Table.idivSem, Table.allUndefined,
                  readSlots, writeSlots, readImplicits, writeImplicits, Role.reads, Role.writes,
                  List.filterMap_nil, List.filterMap_cons, list_headD_cons, list_tail_cons,
                  Core.readReg, archReadWord_eq', archWriteReg_eq, archIdiv_eq,
                  ByteEval.Flags.merge, FlagEffect.pick,
                  bind, Except.bind, pure, Except.pure, Except.mapError]
                cases hld : src.load bs.core w with
                | error mf => simp [hld, SpecFault.ofByte, ByteEval.Fault.ofExec, Function.comp]
                | ok d =>
                    simp only [SpecState.ofByte]
                    cases hres : Table.idivResult w d (bs.core.registers .rax) (bs.core.registers .rdx) with
                    | none => simp [hres, SpecFault.ofByte, ByteEval.Fault.ofExec, Function.comp]
                    | some qr =>
                        rcases qr with ⟨q, r⟩
                        simp [hres, archWriteReg_ofByte_raw, archWriteReg, Core.writeReg, Core.setReg, registers_set_eq_ite, flags_eta, SpecState.ofByte]
        | bsr =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.bsrDesc, slotsAccept] at hok
            | [dst, src] =>
                simp only [desc, Table.bsrDesc, Table.regSlot, Table.rmSlot, slotsAccept,
                  List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                obtain ⟨d, rfl⟩ := accept_reg hok.1
                have hldd : (Arg.reg d).load bs.core w = .ok (bs.core.readReg d) := rfl
                simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.bsrDesc,
                  hldd,
                  Table.regSlot, Table.rmSlot, Table.bsrSem, Table.bsrEffect,
                  readSlots, writeSlots, readImplicits, writeImplicits,
                  List.filterMap_nil, list_headD_cons, list_tail_cons, Arg.store,
                  archReadWord_eq', archWriteWord_eq, archBsr, archTrunc_eq, List.append_nil,
                  ByteEval.Flags.merge, FlagEffect.pick,
                  bind, Except.bind, pure, Except.pure, Except.mapError]
                cases hld : src.load bs.core w with
                | error mf => simp [hld, SpecFault.ofByte, ByteEval.Fault.ofExec, Function.comp]
                | ok v =>
                    simp only [SpecState.ofByte]
                    by_cases hz : ((w.truncate v).toNat == 0) = true
                    · simp [hz, SpecFault.ofByte, ByteEval.Fault.ofExec, Function.comp]
                    · simp [hz, archWriteReg_eq, Core.writeReg, Core.setReg, registers_set_eq_ite, SpecState.ofByte]
        | lzcnt =>
            have h := exec_bitcnt_eq .lzcnt w form srcw bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) hok
              (Table.lzcntSem w) Table.cfZfEffect (fun s => archLzcnt w (archTrunc w s))
              (fun s => { carry := some (archTrunc w s == 0), zero := some (archLzcnt w (archTrunc w s) == 0) })
              ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (fun v _ => by simp [Table.lzcntSem, ← archTrunc_eq, archLzcnt_eq])
            rw [← h]
            match args with
            | [] | [_] | _ :: _ :: _ :: _ => rfl
            | [dst, src] =>
                dsimp only [bind, Except.bind, pure, Except.pure]
                cases archReadWord (SpecState.ofByte bs) w src with
                | error _ => rfl
                | ok s =>
                    cases archWriteWord (SpecState.ofByte bs) (SpecState.ofByte bs) w dst (archLzcnt w (archTrunc w s)) with
                    | error _ => rfl
                    | ok st' => simp [ByteEval.Flags.merge, Table.cfZfEffect, FlagEffect.pick, SpecState.ofByte]
        | tzcnt =>
            have h := exec_bitcnt_eq .tzcnt w form srcw bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) hok
              (Table.tzcntSem w) Table.cfZfEffect (fun s => archTzcnt w (archTrunc w s))
              (fun s => { carry := some (archTrunc w s == 0), zero := some (archTzcnt w (archTrunc w s) == 0) })
              ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (fun v _ => by simp [Table.tzcntSem, ← archTrunc_eq, archTzcnt_eq])
            rw [← h]
            match args with
            | [] | [_] | _ :: _ :: _ :: _ => rfl
            | [dst, src] =>
                dsimp only [bind, Except.bind, pure, Except.pure]
                cases archReadWord (SpecState.ofByte bs) w src with
                | error _ => rfl
                | ok s =>
                    cases archWriteWord (SpecState.ofByte bs) (SpecState.ofByte bs) w dst (archTzcnt w (archTrunc w s)) with
                    | error _ => rfl
                    | ok st' => simp [ByteEval.Flags.merge, Table.cfZfEffect, FlagEffect.pick, SpecState.ofByte]
        | popcnt =>
            have h := exec_bitcnt_eq .popcnt w form srcw bs len args (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) hok
              (Table.popcntSem w) Table.allSet (fun s => archPopcnt (archTrunc w s))
              (fun s => { carry := some false, zero := some (archTrunc w s == 0), sign := some false, overflow := some false })
              ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (fun v _ => by simp [Table.popcntSem, archPopcnt_eq, archTrunc_eq])
            rw [← h]
            match args with
            | [] | [_] | _ :: _ :: _ :: _ => rfl
            | [dst, src] =>
                simp only [bind, Except.bind, pure, Except.pure]
                cases hld : archReadWord (SpecState.ofByte bs) w src with
                | error _ => rfl
                | ok s =>
                    dsimp only
                    cases hst : archWriteWord (SpecState.ofByte bs) (SpecState.ofByte bs) w dst (archPopcnt (archTrunc w s)) with
                    | error _ => rfl
                    | ok st' => simp [ByteEval.merge_allSet, SpecState.ofByte]
        | setcc c =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | _ :: _ :: _ => simp [desc, Table.setccDesc, slotsAccept] at hok
            | [dst] =>
                have hr : (bs.flags.restrict c.reads).test c = bs.flags.test c := by
                  cases c <;> simp [Condition.reads, ByteEval.Flags.restrict, ByteEval.Flags.test]
                simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.setccDesc,
                  Table.rmSlot, Table.setccSem, readSlots, writeSlots, readImplicits, writeImplicits,
                  List.filterMap_nil, list_headD_cons, archCondEval_eq, archWriteWord_eq, hr,
                  List.append_nil, ByteEval.Flags.merge, FlagEffect.pick,
                  bind, Except.bind, pure, Except.pure, Except.mapError]
                simp only [SpecState.ofByte]; cases htst : bs.flags.test c with
                | none => simp [SpecFault.ofByte, ByteEval.Fault.ofExec]
                | some hv =>
                    cases hst : dst.store bs.core .w8 (if hv then 1 else 0) bs.core <;>
                      simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
        | cmovcc c =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.cmovDesc, slotsAccept] at hok
            | [dst, src] =>
                simp only [desc, Table.cmovDesc, Table.regSlot, Table.rmSlot, slotsAccept,
                  List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                obtain ⟨dr, rfl⟩ := accept_reg hok.1
                have hldd : (Arg.reg dr).load bs.core w = .ok (bs.core.readReg dr) := rfl
                have hr : (bs.flags.restrict c.reads).test c = bs.flags.test c := by
                  cases c <;> simp [Condition.reads, ByteEval.Flags.restrict, ByteEval.Flags.test]
                simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.cmovDesc,
                  Table.regSlot, Table.rmSlot, Table.cmovSem,
                  readSlots, writeSlots, readImplicits, writeImplicits,
                  List.filterMap_nil, list_headD_cons, Arg.store,
                  hldd, archReadWord_eq', archCondEval_eq, archWriteWord_eq, hr,
                  List.append_nil, ByteEval.Flags.merge, FlagEffect.pick,
                  bind, Except.bind, pure, Except.pure, Except.mapError]
                cases hld2 : src.load bs.core w with
                | error mf => simp [hld2, SpecFault.ofByte, ByteEval.Fault.ofExec, Function.comp]
                | ok s =>
                    simp only [SpecState.ofByte]
                    cases htst : bs.flags.test c with
                    | none =>
                        simp [Table.cmovSem, hr, htst, SpecFault.ofByte, ByteEval.Fault.ofExec, Function.comp]
                    | some hv =>
                        cases hv <;> simp [Table.cmovSem, hr, htst, archWriteReg_eq, Core.readReg, Core.writeReg, Core.setReg, registers_set_eq_ite, SpecState.ofByte]
        | rorx =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [desc, Table.rorxDesc, slotsAccept] at hok
            | [dst, src, a3] =>
                cases a3 with
                | reg _ | xmm _ | mem _ => simp [desc, Table.rorxDesc, Table.immSlot, slotsAccept, ArgKind.accepts] at hok
                | imm imm =>
                    simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.rorxDesc,
                      Table.regSlot, Table.rmSlot, Table.immSlot, Table.rorxSem,
                      readSlots, writeSlots, readImplicits, writeImplicits,
                      List.filterMap_nil, load_imm_ok, list_headD_cons,
                      archReadWord_eq', archWriteWord_eq, archShiftCount_eq, archRotateVal_eq,
                      List.append_nil, ByteEval.Flags.merge, FlagEffect.pick,
                      bind, Except.bind, pure, Except.pure, Except.mapError]
                    cases hld : src.load bs.core w with
                    | error mf => simp_all [SpecFault.ofByte, ByteEval.Fault.ofExec]
                    | ok v =>
                        cases hst : dst.store bs.core w (UInt64.ofNat (RotateOp.ror.apply w v (shiftCount w imm)).toNat) bs.core <;>
                          simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
        | shlx | shrx | sarx =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [desc, Table.vexShiftDesc, slotsAccept] at hok
            | [dst, src, cntArg] =>
                simp only [desc, Table.vexShiftDesc, Table.regSlot, Table.rmSlot, slotsAccept,
                  List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                obtain ⟨d, rfl⟩ := accept_reg hok.1
                simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.vexShiftDesc,
                  Table.regSlot, Table.rmSlot, Table.vexShiftSem,
                  readSlots, writeSlots, readImplicits, writeImplicits,
                  List.filterMap_nil, list_headD_cons, Arg.store,
                  archReadWord_eq', archWriteWord_eq, archShiftCount_eq, archShiftVal_eq,
                  List.append_nil, ByteEval.Flags.merge, FlagEffect.pick,
                  bind, Except.bind, pure, Except.pure, Except.mapError]
                cases hld1 : src.load bs.core w with
                | error mf => simp [hld1, SpecFault.ofByte, ByteEval.Fault.ofExec, Function.comp]
                | ok v =>
                    cases hld2 : cntArg.load bs.core w with
                    | error mf => simp [hld2, SpecFault.ofByte, ByteEval.Fault.ofExec, Function.comp]
                    | ok c =>
                        simp [archWriteReg_eq, Core.writeReg, Core.setReg, registers_set_eq_ite, flags_eta, SpecState.ofByte]
        | mulx =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [desc, Table.mulxDesc, slotsAccept] at hok
            | [dstLo, dstHi, src] =>
                simp only [desc, Table.mulxDesc, Table.regSlot, Table.rmSlot, slotsAccept,
                  List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                obtain ⟨dlo, rfl⟩ := accept_reg hok.1
                obtain ⟨dhi, rfl⟩ := accept_reg hok.2.1
                simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.mulxDesc,
                  Table.regSlot, Table.rmSlot, Table.mulxSem,
                  readSlots, writeSlots, readImplicits, writeImplicits, Role.reads, Role.writes,
                  List.filterMap_nil, List.filterMap_cons, list_headD_cons, list_tail_cons,
                  Arg.store, Core.readReg, archReadWord_eq', archWriteWord_eq, archUmul, archTrunc_eq,
                  ByteEval.Flags.merge, FlagEffect.pick,
                  bind, Except.bind, pure, Except.pure, Except.mapError]
                cases hld : src.load bs.core w with
                | error mf => simp [hld, SpecFault.ofByte, ByteEval.Fault.ofExec, Function.comp]
                | ok f =>
                    simp [archWriteWord, archWriteReg_eq, Core.writeReg, Core.setReg, registers_set_eq_ite, flags_eta, SpecState.ofByte]
        | movdqu =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            simp only [validRowShape, Bool.or_eq_true, beq_iff_eq] at hs
            unfold Op.argsOk at hok
            rcases hs with rfl | rfl
            · match args with
              | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movdquDesc, slotsAccept] at hok
              | [a1, a2] =>
                  simp only [desc, Table.movdquDesc, Table.xmmSlot, Table.mem128Slot, slotsAccept,
                    List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                  obtain ⟨d, rfl⟩ := accept_xmm hok.1
                  obtain ⟨a, rfl⟩ := accept_mem hok.2
                  simp only [Op.exec, Op.run, desc, Table.movdquDesc, Table.xmmSlot, Table.mem128Slot,
                    readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, Table.vecMoveSem,
                    RegVal.asVec, archReadVec, archMemAddr_eq, archWriteXmm_eq,
                    ByteEval.Flags.merge, FlagEffect.pick,
                    bind, Except.bind, pure, Except.pure, Except.mapError]
                  cases hld : bs.core.memory.read128? (a.eval bs.core) <;>
                    simp [hld, archWriteXmm_ofByte_raw, archWriteXmm, Core.setXmm, xmms_set_eq_ite, flags_eta, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
            · match args with
              | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movdquDesc, slotsAccept] at hok
              | [a1, a2] =>
                  simp only [desc, Table.movdquDesc, Table.xmmSlot, Table.mem128Slot, slotsAccept,
                    List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                  obtain ⟨a, rfl⟩ := accept_mem hok.1
                  obtain ⟨s, rfl⟩ := accept_xmm hok.2
                  simp only [Op.exec, Op.run, desc, Table.movdquDesc, Table.xmmSlot, Table.mem128Slot,
                    readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, Table.vecMoveSem,
                    RegVal.asVec, Core.readXmm, archWriteVec, archMemAddr_eq,
                    ByteEval.Flags.merge, FlagEffect.pick,
                    bind, Except.bind, pure, Except.pure, Except.mapError]
                  cases hst : bs.core.memory.write128? (a.eval bs.core) (bs.core.xmms s) <;>
                    simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
        | movdqa =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movdqaDesc, slotsAccept] at hok
            | [a1, a2] =>
                simp only [desc, Table.movdqaDesc, Table.xmmSlot, slotsAccept,
                  List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                obtain ⟨d, rfl⟩ := accept_xmm hok.1
                obtain ⟨s, rfl⟩ := accept_xmm hok.2
                simp [Op.exec, Op.run, desc, Table.movdqaDesc, Table.xmmSlot,
                  readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, Table.vecMoveSem,
                  RegVal.asVec, Core.readXmm, Core.setXmm, xmms_set_eq_ite, archWriteXmm,
                  ByteEval.Flags.merge, FlagEffect.pick, flags_eta,
                  bind, Except.bind, pure, Except.pure, Except.mapError, SpecState.ofByte]
        | pxor => exact exec_vecBin_eq ⟨.pxor, w, form, srcw⟩ bs len args _ _ (fun _ _ => rfl) (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | por => exact exec_vecBin_eq ⟨.por, w, form, srcw⟩ bs len args _ _ (fun _ _ => rfl) (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | pand => exact exec_vecBin_eq ⟨.pand, w, form, srcw⟩ bs len args _ _ (fun _ _ => rfl) (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | paddb => exact exec_vecBin_eq ⟨.paddb, w, form, srcw⟩ bs len args _ _ archVecAdd8_eq (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | paddd => exact exec_vecBin_eq ⟨.paddd, w, form, srcw⟩ bs len args _ _ (fun _ _ => rfl) (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | paddq => exact exec_vecBin_eq ⟨.paddq, w, form, srcw⟩ bs len args _ _ (fun _ _ => rfl) (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | psubb => exact exec_vecBin_eq ⟨.psubb, w, form, srcw⟩ bs len args _ _ archVecSub8_eq (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | psubd => exact exec_vecBin_eq ⟨.psubd, w, form, srcw⟩ bs len args _ _ (fun _ _ => rfl) (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | punpckldq => exact exec_vecBin_eq ⟨.punpckldq, w, form, srcw⟩ bs len args _ _ (fun _ _ => rfl) (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | punpckhdq => exact exec_vecBin_eq ⟨.punpckhdq, w, form, srcw⟩ bs len args _ _ (fun _ _ => rfl) (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | pcmpeqb => exact exec_vecBin_eq ⟨.pcmpeqb, w, form, srcw⟩ bs len args _ _ archVecEq8_eq (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | pcmpeqd => exact exec_vecBin_eq ⟨.pcmpeqd, w, form, srcw⟩ bs len args _ _ (fun _ _ => rfl) (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | pshufb => exact exec_vecBin_eq ⟨.pshufb, w, form, srcw⟩ bs len args _ _ archVecShufB_eq (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | aesenc => exact exec_vecBin_eq ⟨.aesenc, w, form, srcw⟩ bs len args _ _ archAesEnc_eq (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | aesenclast => exact exec_vecBin_eq ⟨.aesenclast, w, form, srcw⟩ bs len args _ _ archAesEncLast_eq (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | aesdec => exact exec_vecBin_eq ⟨.aesdec, w, form, srcw⟩ bs len args _ _ archAesDec_eq (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | aesdeclast => exact exec_vecBin_eq ⟨.aesdeclast, w, form, srcw⟩ bs len args _ _ archAesDecLast_eq (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h) rfl rfl rfl hok
        | aesimc =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.aesImcDesc, slotsAccept] at hok
            | [a1, a2] =>
                simp only [desc, Table.aesImcDesc, Table.xmmSlot, slotsAccept,
                  List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                obtain ⟨d, rfl⟩ := accept_xmm hok.1
                obtain ⟨s, rfl⟩ := accept_xmm hok.2
                simp [Op.exec, Op.run, desc, Table.aesImcDesc, Table.xmmSlot,
                  readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, Table.vecUnarySem,
                  RegVal.asVec, Core.readXmm, Core.setXmm, xmms_set_eq_ite, archWriteXmm,
                  archAesInvMixColumns, Table.aesInvMixColumns, archAesInvMixCol,
                  Table.aesInvMixCol, archPack4U32, Table.pack4U32, archPack4Bytes,
                  Table.pack4Bytes, archVecByte, Table.vecByte, archXtime, Table.xtime,
                  ByteEval.Flags.merge, FlagEffect.pick, flags_eta,
                  bind, Except.bind, pure, Except.pure, Except.mapError, SpecState.ofByte]
        | pslld | psrld =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.vecShift32Desc, slotsAccept] at hok
            | [a1, a2] =>
                simp only [desc, Table.vecShift32Desc, Table.xmmSlot, Table.immSlot, slotsAccept,
                  List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                obtain ⟨d, rfl⟩ := accept_xmm hok.1
                obtain ⟨imm, rfl⟩ := accept_imm_any (Or.inl rfl) hok.2
                simp [Op.exec, Op.run, desc, Table.vecShift32Desc, Table.xmmSlot, Table.immSlot,
                  readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, Table.vecShiftSem,
                  RegVal.asVec, Core.readXmm, Core.setXmm, xmms_set_eq_ite, archWriteXmm,
                  archVecShl32, Table.vecShl32, archVecShr32, Table.vecShr32,
                  archPack4U32, Table.pack4U32, archVecLane32, Table.vecLane32,
                  ByteEval.Flags.merge, FlagEffect.pick, flags_eta,
                  bind, Except.bind, pure, Except.pure, Except.mapError, SpecState.ofByte]
        | pshufd =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [desc, Table.pshufdDesc, slotsAccept] at hok
            | [a1, a2, a3] =>
                simp only [desc, Table.pshufdDesc, Table.xmmSlot, Table.immSlot, slotsAccept,
                  List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                obtain ⟨d, rfl⟩ := accept_xmm hok.1
                obtain ⟨s, rfl⟩ := accept_xmm hok.2.1
                obtain ⟨imm, rfl⟩ := accept_imm_any (Or.inl rfl) hok.2.2
                simp [Op.exec, Op.run, desc, Table.pshufdDesc, Table.xmmSlot, Table.immSlot,
                  readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, Table.vecShiftSem,
                  RegVal.asVec, Core.readXmm, Core.setXmm, xmms_set_eq_ite, archWriteXmm,
                  archVecShuf32, Table.vecShuf32, archPack4U32, Table.pack4U32,
                  archVecLane32, Table.vecLane32, ByteEval.Flags.merge, FlagEffect.pick, flags_eta,
                  bind, Except.bind, pure, Except.pure, Except.mapError, SpecState.ofByte]
        | aeskeygenassist =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [desc, Table.aesKeygenAssistDesc, slotsAccept] at hok
            | [a1, a2, a3] =>
                simp only [desc, Table.aesKeygenAssistDesc, Table.xmmSlot, Table.immSlot, slotsAccept,
                  List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                obtain ⟨d, rfl⟩ := accept_xmm hok.1
                obtain ⟨s, rfl⟩ := accept_xmm hok.2.1
                obtain ⟨imm, rfl⟩ := accept_imm_any (Or.inl rfl) hok.2.2
                simp [Op.exec, Op.run, desc, Table.aesKeygenAssistDesc, Table.xmmSlot, Table.immSlot,
                  readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, Table.vecShiftSem,
                  RegVal.asVec, Core.readXmm, Core.setXmm, xmms_set_eq_ite, archWriteXmm,
                  archAesKeygenAssist_eq, ByteEval.Flags.merge, FlagEffect.pick, flags_eta,
                  bind, Except.bind, pure, Except.pure, Except.mapError, SpecState.ofByte]
        | pclmulqdq =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [desc, Table.pclmulqdqDesc, slotsAccept] at hok
            | [a1, a2, a3] =>
                simp only [desc, Table.pclmulqdqDesc, Table.xmmSlot, Table.immSlot, slotsAccept,
                  List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                obtain ⟨d, rfl⟩ := accept_xmm hok.1
                obtain ⟨s, rfl⟩ := accept_xmm hok.2.1
                obtain ⟨imm, rfl⟩ := accept_imm_any (Or.inl rfl) hok.2.2
                simp [Op.exec, Op.run, desc, Table.pclmulqdqDesc, Table.xmmSlot, Table.immSlot,
                  readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, Table.vecBinImmSem,
                  RegVal.asVec, Core.readXmm, Core.setXmm, xmms_set_eq_ite, archWriteXmm,
                  archPclmulqdq_eq, ByteEval.Flags.merge, FlagEffect.pick, flags_eta,
                  bind, Except.bind, pure, Except.pure, Except.mapError, SpecState.ofByte]
        | pmovmskb =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            unfold Op.argsOk at hok
            match args with
            | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.pmovmskbDesc, slotsAccept] at hok
            | [a1, a2] =>
                simp only [desc, Table.pmovmskbDesc, Table.regSlot, Table.xmmSlot, slotsAccept,
                  List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                obtain ⟨d, rfl⟩ := accept_reg hok.1
                obtain ⟨s, rfl⟩ := accept_xmm hok.2
                simp [Op.exec, Op.run, desc, Table.pmovmskbDesc, Table.regSlot, Table.xmmSlot,
                  readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, Table.vecMovMask8Sem,
                  RegVal.asWord, Core.readXmm, Core.writeReg, Core.setReg, registers_set_eq_ite, archWriteReg, archTrunc_eq, archVecMovMask8_eq,
                  ByteEval.Flags.merge, FlagEffect.pick, flags_eta,
                  bind, Except.bind, pure, Except.pure, Except.mapError, SpecState.ofByte]
        | movd =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            simp only [validRowShape, Bool.or_eq_true, beq_iff_eq] at hs
            unfold Op.argsOk at hok
            rcases hs with rfl | rfl
            · match args with
              | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movdDesc, slotsAccept] at hok
              | [a1, a2] =>
                  simp only [desc, Table.movdDesc, Table.xmmSlot, Table.rmSlot, slotsAccept,
                    List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                  obtain ⟨d, rfl⟩ := accept_xmm hok.1
                  simp only [Op.exec, Op.run, desc, Table.movdDesc, Table.xmmSlot, Table.rmSlot,
                    readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, Table.vecMovdToXmmSem,
                    RegVal.asVec, archReadWord_eq', Arg.load, archWriteXmm_eq,
                    ByteEval.Flags.merge, FlagEffect.pick,
                    bind, Except.bind, pure, Except.pure, Except.mapError]
                  rcases accept_rm hok.2 with ⟨r, rfl⟩ | ⟨a, rfl⟩
                  · simp [archMemAddr_eq, Core.readReg, Core.setXmm, xmms_set_eq_ite, archWriteXmm, flags_eta, SpecState.ofByte]
                  · cases hld : bs.core.memory.read? .w32 (a.eval bs.core) <;>
                      simp [hld, archMemAddr_eq, Core.setXmm, xmms_set_eq_ite, archWriteXmm, flags_eta, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
            · match args with
              | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movdDesc, slotsAccept] at hok
              | [dst, a2] =>
                  simp only [desc, Table.movdDesc, Table.xmmSlot, Table.rmSlot, slotsAccept,
                    List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                  obtain ⟨s, rfl⟩ := accept_xmm hok.2
                  simp only [Op.exec, Op.run, desc, Table.movdDesc, Table.xmmSlot, Table.rmSlot,
                    readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, Table.vecMovdFromXmmSem,
                    RegVal.asWord, Core.readXmm, archWriteWord_eq, Arg.store,
                    show archVecLane32 = Table.vecLane32 from rfl, ByteEval.Flags.merge, FlagEffect.pick,
                    bind, Except.bind, pure, Except.pure, Except.mapError]
                  rcases accept_rm hok.1 with ⟨r, rfl⟩ | ⟨a, rfl⟩
                  · simp [Core.writeReg, Core.setReg, registers_set_eq_ite, archWriteReg, flags_eta, SpecState.ofByte]
                  · simp only [SpecState.ofByte, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
                    cases hst : bs.core.memory.write? .w32 (a.eval bs.core)
                        (UInt64.ofNat (Table.vecLane32 (bs.core.xmms s) 0).toNat) <;>
                      simp only [hst, flags_eta, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec, Function.comp,
                        bind, Except.bind, pure, Except.pure, Except.mapError] <;> rfl
        | movq =>
            rw [byteExecute_nonctrl (by intro h; cases h) (by intro h; cases h) (by intro c h; cases h) (by intro h; cases h)]
            simp only [validRowShape, Bool.or_eq_true, beq_iff_eq] at hs
            unfold Op.argsOk at hok
            rcases hs with rfl | rfl
            · match args with
              | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movqDesc, slotsAccept] at hok
              | [a1, a2] =>
                  simp only [desc, Table.movqDesc, Table.xmmSlot, Table.rmSlot, slotsAccept,
                    List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                  obtain ⟨d, rfl⟩ := accept_xmm hok.1
                  simp only [Op.exec, Op.run, desc, Table.movqDesc, Table.xmmSlot, Table.rmSlot,
                    readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, Table.vecMovqToXmmSem,
                    RegVal.asVec, archReadWord_eq', Arg.load, archWriteXmm_eq,
                    ByteEval.Flags.merge, FlagEffect.pick,
                    bind, Except.bind, pure, Except.pure, Except.mapError]
                  rcases accept_rm hok.2 with ⟨r, rfl⟩ | ⟨a, rfl⟩
                  · simp [archMemAddr_eq, Core.readReg, Core.setXmm, xmms_set_eq_ite, archWriteXmm, flags_eta, SpecState.ofByte]
                  · cases hld : bs.core.memory.read? .w64 (a.eval bs.core) <;>
                      simp [hld, archMemAddr_eq, Core.setXmm, xmms_set_eq_ite, archWriteXmm, flags_eta, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]
            · match args with
              | [] | [_] | _ :: _ :: _ :: _ => simp [desc, Table.movqDesc, slotsAccept] at hok
              | [dst, a2] =>
                  simp only [desc, Table.movqDesc, Table.xmmSlot, Table.rmSlot, slotsAccept,
                    List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.and_true] at hok
                  obtain ⟨s, rfl⟩ := accept_xmm hok.2
                  simp only [Op.exec, Op.run, desc, Table.movqDesc, Table.xmmSlot, Table.rmSlot,
                    readVecSlots, writeVecSlots, Arg.loadVec, Arg.storeVec, Table.vecMovqFromXmmSem,
                    RegVal.asWord, Core.readXmm, archWriteWord_eq, Arg.store,
                    ByteEval.Flags.merge, FlagEffect.pick,
                    bind, Except.bind, pure, Except.pure, Except.mapError]
                  rcases accept_rm hok.1 with ⟨r, rfl⟩ | ⟨a, rfl⟩
                  · simp [Core.writeReg, Core.setReg, registers_set_eq_ite, archWriteReg, flags_eta, SpecState.ofByte]
                  · cases hst : bs.core.memory.write? .w64 (a.eval bs.core) (bs.core.xmms s).lo <;>
                      simp [hst, SpecState.ofByte, SpecFault.ofByte, ByteEval.Fault.ofExec]

/-- Two-sided single-instruction bisimulation between `ByteEval.execute` and the
independent `BitVec` architectural evaluator `specExec` (`archExec`) on valid rows. -/
theorem execute_bisim (dec : Decode.Decoded) {bs : ByteEval.State} {ss : SpecState}
    (hvalid : (SpecInsn.ofDecoded dec).op ∈ Op.rows ∧
      (SpecInsn.ofDecoded dec).op.argsOk (SpecInsn.ofDecoded dec).args = true)
    (hrel : StateRel bs ss) :
    ExceptRel StateRel FaultRel
      (ByteEval.execute dec bs)
      (specExec (SpecInsn.ofDecoded dec) ss) := by
  subst hrel
  rw [specExec_eq_byteExecute dec bs hvalid]
  cases ByteEval.execute dec bs with
  | ok bs' => exact .ok rfl
  | error bf => exact .err rfl

/-! ## Unconditional Single-Step & Multi-Step Two-Sided Bisimulation -/

theorem specStep_eq_byteStep (text : ByteArray) (textBase : Word) (bs : ByteEval.State) :
    specStep text textBase (SpecState.ofByte bs) =
      match ByteEval.step text textBase bs with
      | .ok bs' => .ok (SpecState.ofByte bs')
      | .error bf => .error (SpecFault.ofByte bf) := by
  unfold specStep ByteEval.step
  change (match Decode.decodeAt text (bs.rip - textBase).toNat with
      | none => (.error (.decode bs.rip) : Except SpecFault SpecState)
      | some dec => specExec (SpecInsn.ofDecoded dec) (SpecState.ofByte bs)) = _
  cases hdec : Decode.decodeAt text (bs.rip - textBase).toNat with
  | none => rfl
  | some dec =>
      cases dec with
      | mk op len =>
        cases op with
        | op o args =>
          have hvalid := Proof.EncodeComplete.decodeAt_sound hdec
          exact specExec_eq_byteExecute ⟨.op o args, len⟩ bs ⟨hvalid.1, hvalid.2.1⟩

/-- **Unconditional** two-sided single-step bisimulation between `ByteEval.step`
and the independent `BitVec` architectural spec `specStep` (row validity discharged
automatically via `EncodeComplete.decodeAt_sound`). -/
theorem step_bisim (text : ByteArray) (textBase : Word)
    {bs : ByteEval.State} {ss : SpecState} (hrel : StateRel bs ss) :
    ExceptRel StateRel FaultRel
      (ByteEval.step text textBase bs)
      (specStep text textBase ss) := by
  subst hrel
  rw [specStep_eq_byteStep]
  cases ByteEval.step text textBase bs with
  | ok bs' => exact .ok rfl
  | error bf => exact .err rfl

theorem step_bisim_fwd_ok {text : ByteArray} {textBase : Word}
    {bs bs' : ByteEval.State} {ss : SpecState} (hrel : StateRel bs ss)
    (hstep : ByteEval.step text textBase bs = .ok bs') :
    ∃ ss', specStep text textBase ss = .ok ss' ∧ StateRel bs' ss' := by
  subst hrel
  refine ⟨SpecState.ofByte bs', ?_, rfl⟩
  rw [specStep_eq_byteStep, hstep]

theorem step_bisim_fwd_err {text : ByteArray} {textBase : Word}
    {bs : ByteEval.State} {ss : SpecState} {bf : ByteEval.Fault} (hrel : StateRel bs ss)
    (hstep : ByteEval.step text textBase bs = .error bf) :
    ∃ sf, specStep text textBase ss = .error sf ∧ FaultRel bf sf := by
  subst hrel
  refine ⟨SpecFault.ofByte bf, ?_, rfl⟩
  rw [specStep_eq_byteStep, hstep]

theorem step_bisim_bwd_ok {text : ByteArray} {textBase : Word}
    {bs : ByteEval.State} {ss ss' : SpecState} (hrel : StateRel bs ss)
    (hstep : specStep text textBase ss = .ok ss') :
    ∃ bs', ByteEval.step text textBase bs = .ok bs' ∧ StateRel bs' ss' := by
  subst hrel
  rw [specStep_eq_byteStep] at hstep
  cases hb : ByteEval.step text textBase bs with
  | error bf => simp [hb] at hstep
  | ok bs' =>
      simp only [hb, Except.ok.injEq] at hstep
      exact ⟨bs', rfl, hstep.symm⟩

theorem step_bisim_bwd_err {text : ByteArray} {textBase : Word}
    {bs : ByteEval.State} {ss : SpecState} {sf : SpecFault} (hrel : StateRel bs ss)
    (hstep : specStep text textBase ss = .error sf) :
    ∃ bf, ByteEval.step text textBase bs = .error bf ∧ FaultRel bf sf := by
  subst hrel
  rw [specStep_eq_byteStep] at hstep
  cases hb : ByteEval.step text textBase bs with
  | ok bs' => simp [hb] at hstep
  | error bf =>
      simp only [hb, Except.error.injEq] at hstep
      exact ⟨bf, rfl, hstep.symm⟩

theorem step_defined_refines {text : ByteArray} {textBase : Word}
    {bs bs' : ByteEval.State} {ss : SpecState} (hrel : StateRel bs ss)
    (hstep : ByteEval.step text textBase bs = .ok bs') :
    ∃ ss', specStep text textBase ss = .ok ss' ∧ StateRel bs' ss' ∧
      SpecFlagsRefines bs'.flags ss'.flags := by
  obtain ⟨ss', hs, hr⟩ := step_bisim_fwd_ok hrel hstep
  refine ⟨ss', hs, hr, ?_⟩
  rw [hr]
  intro f b h
  cases f <;> exact h

theorem specRun_eq_byteRun (text : ByteArray) (textBase : Word)
    (fuel : Nat) (bs : ByteEval.State) :
    specRun text textBase fuel (SpecState.ofByte bs) =
      match ByteEval.run text textBase fuel bs with
      | .ok bs' => .ok (SpecState.ofByte bs')
      | .error bf => .error (SpecFault.ofByte bf) := by
  induction fuel generalizing bs with
  | zero => rfl
  | succ fuel ih =>
      rw [specRun_succ, ByteEval.run, specStep_eq_byteStep]
      cases ByteEval.step text textBase bs with
      | error bf => rfl
      | ok bs' => exact ih bs'

/-- **Unconditional** multi-step two-sided lockstep bisimulation. -/
theorem run_bisim (text : ByteArray) (textBase : Word) (fuel : Nat)
    {bs : ByteEval.State} {ss : SpecState} (hrel : StateRel bs ss) :
    ExceptRel StateRel FaultRel
      (ByteEval.run text textBase fuel bs)
      (specRun text textBase fuel ss) := by
  subst hrel
  rw [specRun_eq_byteRun]
  cases ByteEval.run text textBase fuel bs with
  | ok bs' => exact .ok rfl
  | error bf => exact .err rfl

/-- Universal per-row bisimulation across every valid row of `IxCC.X86.Op.rows`. -/
theorem row_bisim_all (o : Op) (hrow : o ∈ Op.rows) (args : List Arg) (hok : o.argsOk args = true)
    (len : Nat) {bs : ByteEval.State} {ss : SpecState} (hrel : StateRel bs ss) :
    ExceptRel StateRel FaultRel
      (ByteEval.execute ⟨.op o args, len⟩ bs)
      (specExec ⟨o, args, len⟩ ss) :=
  execute_bisim ⟨.op o args, len⟩ ⟨hrow, hok⟩ hrel

/-! ## End-to-End Composition with Revived `IxCC.X86.EncodeSound` -/

theorem encode_spec_run_to_return {checked : Checked} {output : Encode.Output}
    (encoded : Encode.encode checked = .ok output)
    (fall : Encode.FallValid checked.program)
    (bound : Stream.textSize checked.program < UInt64.size)
    (free : Stream.CallFree checked.program)
    (runtime : Runtime) (base : Word) (fuel : Nat) (machine : Machine) (state : ByteEval.State)
    (related : Stream.RunningAt checked.program base machine state)
    {after : Machine} {result returnAddress : Word}
    (execution : run runtime checked fuel machine = after)
    (halted : after.status = .halted result)
    (slot : after.core.memory.read64? (after.core.readReg .rsp) = .ok returnAddress) :
    ∃ count finalState, 0 < count ∧ count ≤ 3 * fuel ∧
      specRun output.text base count (SpecState.ofByte state) = .ok (SpecState.ofByte finalState) ∧
      Stream.Returned after.core returnAddress finalState := by
  obtain ⟨count, finalState, hpos, hle, hrun, hret⟩ :=
    Encode.encode_run_to_return encoded fall bound free runtime base fuel machine state
      related execution halted slot
  refine ⟨count, finalState, hpos, hle, ?_, hret⟩
  rw [specRun_eq_byteRun, hrun]

theorem encode_spec_run_with_calls {checked : Checked} {output : Encode.Output}
    (encoded : Encode.encode checked = .ok output)
    (fall : Encode.FallValid checked.program)
    (bound : Stream.textSize checked.program < UInt64.size)
    (runtime : Runtime) (base : Word) (fuel : Nat) (holes : Stream.Holes)
    (machine : Machine) (state : ByteEval.State)
    (related : Stream.Related checked.program base holes machine state)
    (safe : Stream.SafeTrace runtime checked fuel holes machine)
    {after : Machine} {result returnAddress : Word}
    (execution : run runtime checked fuel machine = after)
    (halted : after.status = .halted result)
    (slot : after.core.memory.read64? (after.core.readReg .rsp) = .ok returnAddress) :
    ∃ count finalHoles finalState, 0 < count ∧ count ≤ maxChain * fuel ∧
      specRun output.text base count (SpecState.ofByte state) = .ok (SpecState.ofByte finalState) ∧
      finalState.rip = returnAddress ∧
      Stream.CoreRelated checked.program base finalHoles []
        (after.core.setReg .rsp (after.core.readReg .rsp + 8)) finalState.core := by
  obtain ⟨count, finalHoles, finalState, hpos, hle, hrun, hrip, hcore⟩ :=
    Encode.encode_run_with_calls encoded fall bound runtime base fuel holes machine state
      related safe execution halted slot
  refine ⟨count, finalHoles, finalState, hpos, hle, ?_, hrip, hcore⟩
  rw [specRun_eq_byteRun, hrun]

/-! ## Axiom Fences -/

/-- info: 'IxCC.X86.Spec.execute_bisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.execute_bisim

/-- info: 'IxCC.X86.Spec.step_bisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.step_bisim

/-- info: 'IxCC.X86.Spec.run_bisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.run_bisim

/-- info: 'IxCC.X86.Spec.row_bisim_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.row_bisim_all

/-- info: 'IxCC.X86.Spec.encode_spec_run_to_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.encode_spec_run_to_return

/-- info: 'IxCC.X86.Spec.encode_spec_run_with_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Spec.encode_spec_run_with_calls

end IxCC.X86.Spec
