import IxCC.X86.IxMP.StepLemmas
import IxMP.Mpn.Proof.Row
import IxMP.Mpn.Proof.Work

/-!
# Certified Scalar x86-64 ADX/BMI2 Limb Kernels (`IxCC.X86.IxMP.LimbKernels`)

Implements and formally proves machine-code refinement (over `X86.Spec.specRun`, strictly
`⊆ [propext, Classical.choice, Quot.sound]`, zero `sorry`) for the core multi-precision
limb kernels matching `IxMP.Mpn.{Work, Row}`:

1. **`ixmp_add_n`** (`--isa modern`): 4×-unrolled flag-unbroken `adc` loop + tail,
   refining `IxMP.Mpn.addW`.
2. **`ixmp_sub_n`** (`--isa modern`): 4×-unrolled flag-unbroken `sbb` loop + tail,
   refining `IxMP.Mpn.subW`.
-/

set_option autoImplicit false

namespace IxCC.X86.IxMP.LimbKernels

open IxCC.X86
open IxCC.X86.IxMP
open IxCC.X86.IxMP.Algs
open IxMP.Word
open IxMP.Spec
open IxMP.Mpn

/-- Fast straight-line scalar instruction stepping without metavariable `whnf` blowup. -/
local macro "step_seq " e:term : tactic =>
  `(tactic| (apply execScalarSeq_step; · exact $e))

/-! ## Shared Proof Helpers for Scalar Block-Structured Kernels -/

/-- Whether a scalar `Op` is a non-control (linear) instruction. -/
def isLinearOp (o : Op) : Bool :=
  match o.mn with
  | .call | .jmp | .jcc _ | .ret => false
  | _ => true

theorem isLinearOp_rip {o : Op} {args : List Arg} {len : Nat} {s s' : ByteEval.State}
    (hlin : isLinearOp o = true)
    (h : ByteEval.execute ⟨.op o args, len⟩ s = .ok s') :
    s'.rip = s.rip + UInt64.ofNat len := by
  unfold ByteEval.execute at h
  cases hmn : o.mn <;> simp [isLinearOp, hmn] at hlin
  all_goals
    simp only [hmn] at h
    cases hrun : (o.exec args s.core s.flags).mapError ByteEval.Fault.ofExec with
    | error e => rw [hrun] at h; cases h
    | ok res =>
        rw [hrun] at h
        cases h; rfl

/-- Extract encoded bytes of a list of scalar rows. -/
def rowsBytes (rs : List (Op × List Arg)) : List UInt8 := Encode.encodeRowsList rs

theorem rowsBytes_append (a b : List (Op × List Arg)) :
    rowsBytes (a ++ b) = rowsBytes a ++ rowsBytes b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      unfold rowsBytes
      rw [List.cons_append, Encode.encodeRowsList, Encode.encodeRowsList]
      change Encode.encodeList x.1 x.2 ++ rowsBytes (xs ++ b) =
        Encode.encodeList x.1 x.2 ++ rowsBytes xs ++ rowsBytes b
      rw [ih, List.append_assoc]

@[simp] theorem rowsBytes_singleton (p : Op × List Arg) :
    rowsBytes [p] = Encode.encodeList p.1 p.2 := List.append_nil _

/-- Every linear straight-line `execScalarSeq` advances `rip` by `(rowsBytes rs).length`
without ever expanding `Encode.encodeList`! -/
theorem execScalarSeq_rip (rs : List (Op × List Arg))
    (hlin : ∀ p ∈ rs, isLinearOp p.1 = true)
    (st st' : ByteEval.State) (h : execScalarSeq rs st = .ok st') :
    st'.rip = st.rip + UInt64.ofNat (rowsBytes rs).length := by
  induction rs generalizing st with
  | nil =>
      simp only [execScalarSeq, Except.ok.injEq] at h
      subst h; simp [rowsBytes, Encode.encodeRowsList]
  | cons p rest ih =>
      simp only [execScalarSeq, bind, Except.bind] at h
      cases hx : ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ st with
      | error e => rw [hx] at h; cases h
      | ok mid =>
          rw [hx] at h
          have hrip1 := isLinearOp_rip (hlin p List.mem_cons_self) hx
          have hrip2 := ih (fun q hq => hlin q (List.mem_cons_of_mem _ hq)) mid h
          rw [hrip2, hrip1, UInt64.add_assoc]
          congr 1
          change UInt64.ofNat (Encode.encodeList p.1 p.2).length + UInt64.ofNat (rowsBytes rest).length =
            UInt64.ofNat (Encode.encodeList p.1 p.2 ++ rowsBytes rest).length
          rw [List.length_append, UInt64.ofNat_add]

theorem readReg_setReg (c : Core) (r₁ r₂ : GPR) (v : Word) :
    (c.setReg r₁ v).readReg r₂ = if r₂ == r₁ then v else c.readReg r₂ := by
  simp [Core.readReg, Core.setReg, Registers.set]

theorem readReg_withMem (c : Core) (m : Memory) (r : GPR) :
    ({ c with memory := m } : Core).readReg r = c.readReg r := rfl

theorem mBase_eval (core : Core) (b : GPR) (disp : Int32) :
    (Asm.mBase b disp).eval core = core.readReg b + signExtend32 disp.toUInt32 := by
  simp [Asm.mBase, MemAddr.eval]

theorem addr_add_limb (base : Word) (i k : Nat) (h : 8 * (i + k) < 2 ^ 64) :
    base + UInt64.ofNat (8 * i) + UInt64.ofNat (8 * k) = base + UInt64.ofNat (8 * (i + k)) := by
  rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * (i + k) < 2 ^ 64 by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Rel32 signed displacement from `nextOff` to `tgtOff`. -/
def rel32Disp (nextOff tgtOff : Nat) : Word :=
  signExtend32 (Int32.ofInt (Int.ofNat tgtOff - Int.ofNat nextOff)).toUInt32

/-- Symbolic rel32 jump-target arithmetic for all offsets `< 2^31` (zero `decide` needed!). -/
theorem rip_add_rel32_lt (base : Word) (nextOff tgtOff : Nat)
    (h1 : nextOff < 2 ^ 31) (h2 : tgtOff < 2 ^ 31) :
    base + UInt64.ofNat nextOff + rel32Disp nextOff tgtOff = base + UInt64.ofNat tgtOff := by
  rw [UInt64.add_assoc]; congr 1
  apply UInt64.toNat_inj.mp
  unfold rel32Disp signExtend32
  let d : Int := (tgtOff : Int) - (nextOff : Int)
  let v32 : UInt32 := (Int32.ofInt d).toUInt32
  have hv_toNat : v32.toNat = (d % (2 ^ 32 : Int)).toNat := by
    change (BitVec.ofInt 32 d).toNat = _
    rw [BitVec.toNat_ofInt]
    rfl
  by_cases hge : nextOff ≤ tgtOff
  · have hmod : d % (2 ^ 32 : Int) = ((tgtOff - nextOff : Nat) : Int) := by
      dsimp only [d]; omega
    have hv : v32.toNat = tgtOff - nextOff := by rw [hv_toNat, hmod]; rfl
    have hlt : v32 < 0x80000000 := by
      apply UInt32.lt_iff_toNat_lt.mpr; rw [hv]; change tgtOff - nextOff < 2 ^ 31; omega
    change (UInt64.ofNat nextOff + if v32 < 0x80000000 then v32.toUInt64 else v32.toUInt64 ||| 0xffffffff00000000).toNat =
      (UInt64.ofNat tgtOff).toNat
    rw [ite_eq_left hlt, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        UInt32.toNat_toUInt64, hv,
        Nat.mod_eq_of_lt (show nextOff < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show tgtOff < 2 ^ 64 by omega),
        show nextOff + (tgtOff - nextOff) = tgtOff by omega,
        Nat.mod_eq_of_lt (by omega)]
  · have hmod : d % (2 ^ 32 : Int) = ((2 ^ 32 - (nextOff - tgtOff) : Nat) : Int) := by
      dsimp only [d]; omega
    have hv : v32.toNat = 2 ^ 32 - (nextOff - tgtOff) := by rw [hv_toNat, hmod]; rfl
    have hnotlt : ¬ (v32 < 0x80000000) := by
      intro hc; have h1' := UInt32.lt_iff_toNat_lt.mp hc; rw [hv] at h1'; change _ < 2 ^ 31 at h1'; omega
    change (UInt64.ofNat nextOff + if v32 < 0x80000000 then v32.toUInt64 else v32.toUInt64 ||| 0xffffffff00000000).toNat =
      (UInt64.ofNat tgtOff).toNat
    rw [ite_eq_right hnotlt, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show nextOff < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show tgtOff < 2 ^ 64 by omega)]
    have hor : (v32.toUInt64 ||| 0xffffffff00000000).toNat = 2 ^ 64 - (nextOff - tgtOff) := by
      have hv_lt : v32.toUInt64.toNat < 2 ^ 32 := by rw [UInt32.toNat_toUInt64, hv]; omega
      have hshift : (0xffffffff00000000 : UInt64).toNat = (2 ^ 32 - 1) * 2 ^ 32 := rfl
      rw [UInt64.toNat_or]
      have hdisj : v32.toUInt64.toNat ||| (0xffffffff00000000 : UInt64).toNat =
          v32.toUInt64.toNat + (0xffffffff00000000 : UInt64).toNat := by
        apply Nat.eq_of_testBit_eq; intro bit
        rw [Nat.testBit_or, hshift, Nat.mul_comm (2 ^ 32 - 1) (2 ^ 32),
            Nat.add_comm v32.toUInt64.toNat (2 ^ 32 * (2 ^ 32 - 1)),
            Nat.testBit_two_pow_mul_add _ hv_lt, Nat.testBit_two_pow_mul]
        by_cases hb : bit < 32
        · have hge' : ¬ (32 ≤ bit) := by omega
          simp [hb, hge']
        · have hge' : 32 ≤ bit := by omega
          have hlt2 : v32.toNat < 2 ^ bit := by
            rw [← UInt32.toNat_toUInt64]
            exact Nat.lt_of_lt_of_le hv_lt (Nat.pow_le_pow_right (by decide) hge')
          simp [hb, hge', Nat.testBit_lt_two_pow hlt2]
      rw [hdisj, UInt32.toNat_toUInt64, hv, hshift]; omega
    rw [hor]
    have heq : nextOff + (2 ^ 64 - (nextOff - tgtOff)) = tgtOff + 2 ^ 64 := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem rip_add_step (base : Word) (off len : Nat) (h : off + len < 2 ^ 64) :
    base + UInt64.ofNat off + UInt64.ofNat len = base + UInt64.ofNat (off + len) := by
  rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show off + len < 2 ^ 64 by omega)]

theorem memWritable_write64 {m : Memory} {base : Word} {len : Nat}
    (hw : MemWritable m base len) (a v : Word) :
    MemWritable (m.write64 a v) base len := hw

theorem read64?_write64_disjoint {m : Memory} {b1 : Word} {len1 : Nat} {a : Word} {v : Word}
    (hno1 : b1.toNat + 8 * len1 < 2 ^ 64) (hal1 : b1.toNat % 8 = 0)
    (ha_al : a.toNat % 8 = 0) (_ha_no : a.toNat + 8 ≤ 2 ^ 64)
    (hdisj : b1.toNat + 8 * len1 ≤ a.toNat ∨ a.toNat + 8 ≤ b1.toNat)
    {i : Nat} (hi : i < len1) {w : Word}
    (hread : m.read64? a = .ok w) :
    (m.write64 (b1 + UInt64.ofNat (8 * i)) v).read64? a = .ok w := by
  have hne : a ≠ b1 + UInt64.ofNat (8 * i) := by
    intro heq
    have htn := congrArg UInt64.toNat heq
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b1.toNat + 8 * i < 2 ^ 64 by omega)] at htn
    rcases hdisj with h | h <;> omega
  have hal_b1i : (b1 + UInt64.ofNat (8 * i)) % 8 = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show b1.toNat + 8 * i < 2 ^ 64 by omega)]
    change (b1.toNat + 8 * i) % 8 = 0; omega
  have hal_a : a % 8 = 0 := by
    apply UInt64.toNat_inj.mp; rw [UInt64.toNat_mod]; change a.toNat % 8 = 0; exact ha_al
  unfold Memory.read64? Memory.read? at hread ⊢
  rw [Memory.write64_readable]
  split at hread
  · rename_i hallow
    simp only [hallow, ↓reduceIte, Except.ok.injEq] at hread ⊢
    change (m.write64 (b1 + UInt64.ofNat (8 * i)) v).read64 a = w
    rw [Memory.read64_write64_ne m _ a v hal_b1i hal_a hne]
    exact hread
  · cases hread

/-- Split `natOfWindow arr lo (k + m)` into its lower `k` limbs and upper `m` limbs. -/
theorem natOfWindow_split (arr : Array UInt64) (lo k m : Nat) :
    natOfWindow arr lo (k + m) =
      natOfWindow arr lo k + (2 ^ 64) ^ k * natOfWindow arr (lo + k) m := by
  induction k generalizing lo with
  | zero => simp [natOfWindow]
  | succ k ih =>
      have h1 : lo + 1 + k = lo + (k + 1) := by omega
      have h2 : 2 ^ 64 * (2 ^ 64) ^ k = (2 ^ 64) ^ (k + 1) := by
        rw [Nat.pow_succ (2 ^ 64) k, Nat.mul_comm]
      calc natOfWindow arr lo (k + 1 + m)
          = natOfWindow arr lo ((k + m) + 1) := by congr 1; omega
        _ = (limbAt arr lo).toNat + 2 ^ 64 * natOfWindow arr (lo + 1) (k + m) := natOfWindow_succ ..
        _ = (limbAt arr lo).toNat + 2 ^ 64 * (natOfWindow arr (lo + 1) k + (2 ^ 64) ^ k * natOfWindow arr (lo + 1 + k) m) := by rw [ih (lo + 1)]
        _ = ((limbAt arr lo).toNat + 2 ^ 64 * natOfWindow arr (lo + 1) k) +
              (2 ^ 64 * (2 ^ 64) ^ k) * natOfWindow arr (lo + (k + 1)) m := by rw [Nat.mul_add, ← Nat.mul_assoc, h1, ← Nat.add_assoc]
        _ = natOfWindow arr lo (k + 1) + (2 ^ 64) ^ (k + 1) * natOfWindow arr (lo + (k + 1)) m := by rw [← natOfWindow_succ, h2]

/-- Two arrays agreeing on `[lo, lo + len)` have equal `natOfWindow` on `[lo, lo + len)`. -/
theorem natOfWindow_congr (a b : Array UInt64) (lo len : Nat)
    (h : ∀ k, lo ≤ k → k < lo + len → limbAt a k = limbAt b k) :
    natOfWindow a lo len = natOfWindow b lo len := by
  induction len generalizing lo with
  | zero => rfl
  | succ n ih =>
      rw [natOfWindow_succ, natOfWindow_succ, h lo (Nat.le_refl _) (by omega),
          ih (lo + 1) (fun k hk1 hk2 => h k (by omega) (by omega))]

/-- Upper bound `natOfWindow arr lo len < (2^64)^len`. -/
theorem natOfWindow_lt (arr : Array UInt64) (lo len : Nat) :
    natOfWindow arr lo len < (2 ^ 64) ^ len := by
  induction len generalizing lo with
  | zero => simp [natOfWindow]
  | succ n ih =>
      have hp : (2 ^ 64) ^ (n + 1) = 2 ^ 64 * (2 ^ 64) ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [natOfWindow_succ, hp]
      have h1 := UInt64.toNat_lt (limbAt arr lo)
      have h2 := ih (lo + 1)
      have h3 : 2 ^ 64 * (natOfWindow arr (lo + 1) n + 1) ≤ 2 ^ 64 * (2 ^ 64) ^ n :=
        Nat.mul_le_mul_left _ h2
      rw [Nat.mul_add, Nat.mul_one] at h3
      omega

/-- `natOfWindow` on a 1-limb window `[i, i+1)`. -/
theorem natOfWindow_one (arr : Array UInt64) (i : Nat) (hi : i < arr.size) :
    natOfWindow arr i 1 = (arr[i]'hi).toNat := by
  rw [natOfWindow_succ, natOfWindow_zero, limbAt_of_lt hi]; omega

/-- `natOfWindow` on a 4-limb window `[i, i+4)`. -/
theorem natOfWindow_four (arr : Array UInt64) (i : Nat) (hi : i + 4 ≤ arr.size) :
    natOfWindow arr i 4 =
      (arr[i]'(by omega)).toNat +
      2 ^ 64 * (arr[i + 1]'(by omega)).toNat +
      2 ^ 128 * (arr[i + 2]'(by omega)).toNat +
      2 ^ 192 * (arr[i + 3]'(by omega)).toNat := by
  rw [natOfWindow_succ, natOfWindow_succ, natOfWindow_succ, natOfWindow_succ, natOfWindow_zero]
  rw [limbAt_of_lt (by omega), limbAt_of_lt (by omega), limbAt_of_lt (by omega), limbAt_of_lt (by omega)]
  have h128 : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by decide
  have h192 : (2 ^ 128 : Nat) * 2 ^ 64 = 2 ^ 192 := by decide
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.add_assoc]
  rw [← Nat.mul_assoc (2 ^ 64) (2 ^ 64), ← Nat.mul_assoc (2 ^ 64) (2 ^ 64), h128,
      ← Nat.mul_assoc (2 ^ 128) (2 ^ 64), h192]

/-- Check validity of a list of scalar rows (`o ∈ Op.rows ∧ o.argsOk args`). -/
def rowsValid (rs : List (Op × List Arg)) : Bool :=
  rs.all fun p => Op.rows.contains p.1 && p.1.argsOk p.2

theorem rowsValid_mem {rs : List (Op × List Arg)} (h : rowsValid rs = true) :
    ∀ p ∈ rs, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h1
  exact h1

/-- Preserved System V AMD64 callee-saved GPRs. -/
def CalleeSavedPreserved (c0 c1 : Core) : Prop :=
  c1.readReg .rbx = c0.readReg .rbx ∧
  c1.readReg .rbp = c0.readReg .rbp ∧
  c1.readReg .r12 = c0.readReg .r12 ∧
  c1.readReg .r13 = c0.readReg .r13 ∧
  c1.readReg .r14 = c0.readReg .r14 ∧
  c1.readReg .r15 = c0.readReg .r15

theorem calleeSaved_trans {c0 c1 c2 : Core}
    (h1 : CalleeSavedPreserved c0 c1) (h2 : CalleeSavedPreserved c1 c2) :
    CalleeSavedPreserved c0 c2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

theorem u64_ofNat_sub1 {k : Nat} (hk : 1 ≤ k) :
    UInt64.ofNat k - 1 = UInt64.ofNat (k - 1) := by
  have h : UInt64.ofNat (k - 1) + 1 = UInt64.ofNat k := by
    rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, Nat.sub_add_cancel hk]
  rw [← h]; simp

theorem u64_ofNat_ne_zero {k : Nat} (hpos : 0 < k) (hlt : k < 2 ^ 64) :
    UInt64.ofNat k ≠ 0 := by
  intro hc
  have htn := congrArg UInt64.toNat hc
  simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt, UInt64.toNat_zero] at htn
  omega

/-! ## 1. Certified `ixmp_add_n` (`--isa modern`, 4×-Unrolled `adc` Loop) -/

/-- `ixmp_add_n(rdi = dst, rsi = a, rdx = b, rcx = n) -> rax = carry_out ∈ {0, 1}`. -/
def addN_entry : List (Op × List Arg) := [
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .r8, .reg .rcx]),
  ({ mn := .shr, w := .w64, form := .MI }, [.reg .rcx, .imm (2 : UInt8).toUInt64]),
  ({ mn := .and, w := .w64, form := .MI8 }, [.reg .r8, .imm 3]),
  ({ mn := .test, w := .w64, form := .MR }, [.reg .rcx, .reg .rcx])
]

def addN_loop4Body : List (Op × List Arg) := [
  ({ mn := .mov, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rsi 0)]),
  ({ mn := .mov, w := .w64, form := .RM }, [.reg .r9,  .mem (Asm.mBase .rsi 8)]),
  ({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .rsi 16)]),
  ({ mn := .mov, w := .w64, form := .RM }, [.reg .r11, .mem (Asm.mBase .rsi 24)]),
  ({ mn := .adc, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rdx 0)]),
  ({ mn := .adc, w := .w64, form := .RM }, [.reg .r9,  .mem (Asm.mBase .rdx 8)]),
  ({ mn := .adc, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .rdx 16)]),
  ({ mn := .adc, w := .w64, form := .RM }, [.reg .r11, .mem (Asm.mBase .rdx 24)]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0),  .reg .rax]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 8),  .reg .r9]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 16), .reg .r10]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 24), .reg .r11]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rsi, .mem (Asm.mBase .rsi 32)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .rdx 32)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 32)]),
  (Op.decM .w64, [.reg .rcx])
]

def addN_tailCheck : List (Op × List Arg) := [
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .r8, .mem (Asm.mBase .r8 1)]),
  (Op.decM .w64, [.reg .r8])
]

def addN_tail1Body : List (Op × List Arg) := [
  ({ mn := .mov, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rsi 0)]),
  ({ mn := .adc, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rdx 0)]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0), .reg .rax]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rsi, .mem (Asm.mBase .rsi 8)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .rdx 8)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 8)]),
  (Op.decM .w64, [.reg .r8])
]

def addN_done : List (Op × List Arg) := [
  ({ mn := .mov, w := .w32, form := .OI }, [.reg .rax, .imm 0]),
  ({ mn := .adc, w := .w64, form := .MI8 }, [.reg .rax, .imm 0])
]

def addN_offLoop4 : Nat := (rowsBytes addN_entry).length + 6
def addN_offJnz4  : Nat := addN_offLoop4 + (rowsBytes addN_loop4Body).length
def addN_offTailC : Nat := addN_offJnz4 + 6
def addN_offTail1 : Nat := addN_offTailC + (rowsBytes addN_tailCheck).length + 6
def addN_offJnz1  : Nat := addN_offTail1 + (rowsBytes addN_tail1Body).length
def addN_offDone  : Nat := addN_offJnz1 + 6
def addN_offRet   : Nat := addN_offDone + (rowsBytes addN_done).length

def addN_jzSkip4 : Op × List Arg := (Op.jccRel32 .eq, [.imm (rel32Disp addN_offLoop4 addN_offTailC)])
def addN_jnz4    : Op × List Arg := (Op.jccRel32 .ne, [.imm (rel32Disp addN_offTailC addN_offLoop4)])
def addN_jzSkip1 : Op × List Arg := (Op.jccRel32 .eq, [.imm (rel32Disp addN_offTail1 addN_offDone)])
def addN_jnz1    : Op × List Arg := (Op.jccRel32 .ne, [.imm (rel32Disp addN_offDone addN_offTail1)])
def addN_retRow  : Op × List Arg := (Op.retZO, [])

def ixmp_add_n_rows : List (Op × List Arg) :=
  addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4] ++
  addN_tailCheck ++ [addN_jzSkip1] ++ addN_tail1Body ++ [addN_jnz1] ++
  addN_done ++ [addN_retRow]

def ixmp_add_n_bytes : ByteArray :=
  ⟨(rowsBytes ixmp_add_n_rows).toArray⟩

private theorem addN_rows_valid : rowsValid ixmp_add_n_rows = true := by decide +kernel
private theorem addN_entry_lin : addN_entry.all (fun p => isLinearOp p.1) = true := by decide
private theorem addN_loop4_lin : addN_loop4Body.all (fun p => isLinearOp p.1) = true := by decide
private theorem addN_tailC_lin : addN_tailCheck.all (fun p => isLinearOp p.1) = true := by decide
private theorem addN_tail1_lin : addN_tail1Body.all (fun p => isLinearOp p.1) = true := by decide
private theorem addN_done_lin  : addN_done.all (fun p => isLinearOp p.1) = true := by decide

private theorem addN_len_jz4  : (Encode.encodeList addN_jzSkip4.1 addN_jzSkip4.2).length = 6 := by decide
private theorem addN_len_jnz4 : (Encode.encodeList addN_jnz4.1 addN_jnz4.2).length = 6 := by decide
private theorem addN_len_jz1  : (Encode.encodeList addN_jzSkip1.1 addN_jzSkip1.2).length = 6 := by decide
private theorem addN_len_jnz1 : (Encode.encodeList addN_jnz1.1 addN_jnz1.2).length = 6 := by decide
private theorem addN_len_entry_lt : (rowsBytes addN_entry).length < 1000 := by decide
private theorem addN_len_loop4_lt : (rowsBytes addN_loop4Body).length < 1000 := by decide
private theorem addN_len_tailC_lt : (rowsBytes addN_tailCheck).length < 1000 := by decide
private theorem addN_len_tail1_lt : (rowsBytes addN_tail1Body).length < 1000 := by decide
private theorem addN_len_done_lt  : (rowsBytes addN_done).length < 1000 := by decide

private theorem addN_off_bounds :
    addN_offLoop4 < 2 ^ 31 ∧ addN_offJnz4 < 2 ^ 31 ∧ addN_offTailC < 2 ^ 31 ∧
    addN_offTail1 < 2 ^ 31 ∧ addN_offJnz1 < 2 ^ 31 ∧ addN_offDone < 2 ^ 31 ∧
    addN_offRet < 2 ^ 31 := by
  unfold addN_offRet addN_offDone addN_offJnz1 addN_offTail1 addN_offTailC addN_offJnz4 addN_offLoop4
  have := addN_len_entry_lt; have := addN_len_loop4_lt; have := addN_len_tailC_lt
  have := addN_len_tail1_lt; have := addN_len_done_lt
  omega

/-- Straight-line effect of one 4-limb iteration `addN_loop4Body`. -/
private theorem exec_addN_loop4Body
    (dstPtr aPtr bPtr : Word) (dst a b : Array UInt64) (i cnt : Nat) (cf : Bool)
    {PrD : Nat → Prop}
    (hsz : dst.size = a.size ∧ b.size = a.size) (hi : i + 4 ≤ a.size) (hcnt : 1 ≤ cnt)
    (hdisjA : DisjointRanges dstPtr a.size aPtr a.size)
    (hdisjB : DisjointRanges dstPtr a.size bPtr a.size)
    (st : ByteEval.State)
    (hmD : MemArrayP st.core.memory dstPtr dst PrD) (hwD : MemWritable st.core.memory dstPtr a.size)
    (hmA : MemArray st.core.memory aPtr a) (hmB : MemArray st.core.memory bPtr b)
    (hrdi : st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i))
    (hrsi : st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i))
    (hrdx : st.core.readReg .rdx = bPtr + UInt64.ofNat (8 * i))
    (hrcx : st.core.readReg .rcx = UInt64.ofNat cnt)
    (hcf : st.flags.carry = some cf) :
    ∃ (st' : ByteEval.State) (dst' : Array UInt64) (cf' : Bool),
      execScalarSeq addN_loop4Body st = .ok st' ∧
      st'.rip = st.rip + UInt64.ofNat (rowsBytes addN_loop4Body).length ∧
      dst'.size = dst.size ∧
      (∀ k, k < i ∨ i + 4 ≤ k → limbAt dst' k = limbAt dst k) ∧
      natOfWindow dst' i 4 + (if cf' then 1 else 0) * (2 ^ 64) ^ 4 =
        natOfWindow a i 4 + natOfWindow b i 4 + (if cf then 1 else 0) ∧
      MemArrayP st'.core.memory dstPtr dst' PrD ∧
      MemWritable st'.core.memory dstPtr a.size ∧
      MemArray st'.core.memory aPtr a ∧
      MemArray st'.core.memory bPtr b ∧
      st'.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (i + 4)) ∧
      st'.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (i + 4)) ∧
      st'.core.readReg .rdx = bPtr + UInt64.ofNat (8 * (i + 4)) ∧
      st'.core.readReg .rcx = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .r8 = st.core.readReg .r8 ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      CalleeSavedPreserved st.core st'.core ∧
      st'.flags.carry = some cf' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      (∀ addr v, (dstPtr.toNat + 8 * a.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hnoD := hmD.noWrap; rw [hsz.1] at hnoD
  have hnoA := hmA.noWrap
  have hnoB := hmB.noWrap; rw [hsz.2] at hnoB
  let a0 := a[i]'(by omega); let a1 := a[i+1]'(by omega)
  let a2 := a[i+2]'(by omega); let a3 := a[i+3]'(by omega)
  let b0 := b[i]'(by omega); let b1 := b[i+1]'(by omega)
  let b2 := b[i+2]'(by omega); let b3 := b[i+3]'(by omega)
  let s0 := a0 + b0 + (if cf then 1 else 0)
  let cf1 := decide (2 ^ 64 ≤ a0.toNat + b0.toNat + (if cf then 1 else 0))
  let s1 := a1 + b1 + (if cf1 then 1 else 0)
  let cf2 := decide (2 ^ 64 ≤ a1.toNat + b1.toNat + (if cf1 then 1 else 0))
  let s2 := a2 + b2 + (if cf2 then 1 else 0)
  let cf3 := decide (2 ^ 64 ≤ a2.toNat + b2.toNat + (if cf2 then 1 else 0))
  let s3 := a3 + b3 + (if cf3 then 1 else 0)
  let cf4 := decide (2 ^ 64 ≤ a3.toNat + b3.toNat + (if cf3 then 1 else 0))
  have hrA0 : st.core.memory.read64? ((Asm.mBase .rsi 0).eval st.core) = .ok a0 := by
    rw [mBase_eval, hrsi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
    exact read64?_of_memArray hmA (by omega)
  have hrA1 : st.core.memory.read64? ((Asm.mBase .rsi 8).eval (st.core.setReg .rax a0)) = .ok a1 := by
    rw [mBase_eval]; simp [readReg_setReg]; rw [hrsi,
        show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb aPtr i 1 (by omega)]
    exact read64?_of_memArray hmA (by omega)
  have hrA2 : st.core.memory.read64? ((Asm.mBase .rsi 16).eval ((st.core.setReg .rax a0).setReg .r9 a1)) = .ok a2 := by
    rw [mBase_eval]; simp [readReg_setReg]; rw [hrsi,
        show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb aPtr i 2 (by omega)]
    exact read64?_of_memArray hmA (by omega)
  have hrA3 : st.core.memory.read64? ((Asm.mBase .rsi 24).eval (((st.core.setReg .rax a0).setReg .r9 a1).setReg .r10 a2)) = .ok a3 := by
    rw [mBase_eval]; simp [readReg_setReg]; rw [hrsi,
        show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb aPtr i 3 (by omega)]
    exact read64?_of_memArray hmA (by omega)
  let c4 := ((((st.core.setReg .rax a0).setReg .r9 a1).setReg .r10 a2).setReg .r11 a3)
  have hrB0 : c4.memory.read64? ((Asm.mBase .rdx 0).eval c4) = .ok b0 := by
    rw [mBase_eval]; simp [c4, readReg_setReg]; rw [hrdx,
        show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
    exact read64?_of_memArray hmB (by omega)
  have hrB1 : (c4.setReg .rax s0).memory.read64? ((Asm.mBase .rdx 8).eval (c4.setReg .rax s0)) = .ok b1 := by
    rw [mBase_eval]; simp [c4, readReg_setReg]; rw [hrdx,
        show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr i 1 (by omega)]
    exact read64?_of_memArray hmB (by omega)
  have hrB2 : ((c4.setReg .rax s0).setReg .r9 s1).memory.read64? ((Asm.mBase .rdx 16).eval ((c4.setReg .rax s0).setReg .r9 s1)) = .ok b2 := by
    rw [mBase_eval]; simp [c4, readReg_setReg]; rw [hrdx,
        show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb bPtr i 2 (by omega)]
    exact read64?_of_memArray hmB (by omega)
  have hrB3 : (((c4.setReg .rax s0).setReg .r9 s1).setReg .r10 s2).memory.read64? ((Asm.mBase .rdx 24).eval (((c4.setReg .rax s0).setReg .r9 s1).setReg .r10 s2)) = .ok b3 := by
    rw [mBase_eval]; simp [c4, readReg_setReg]; rw [hrdx,
        show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb bPtr i 3 (by omega)]
    exact read64?_of_memArray hmB (by omega)
  let c8 := (((c4.setReg .rax s0).setReg .r9 s1).setReg .r10 s2).setReg .r11 s3
  let m1 := st.core.memory.write64 (dstPtr + UInt64.ofNat (8 * i)) s0
  let m2 := m1.write64 (dstPtr + UInt64.ofNat (8 * (i + 1))) s1
  let m3 := m2.write64 (dstPtr + UInt64.ofNat (8 * (i + 2))) s2
  let m4 := m3.write64 (dstPtr + UInt64.ofNat (8 * (i + 3))) s3
  have hw0 : c8.memory.write64? ((Asm.mBase .rdi 0).eval c8) (c8.readReg .rax) = .ok m1 := by
    rw [mBase_eval]; simp [c8, c4, readReg_setReg]; rw [hrdi,
        show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
    exact write64?_of_writable hnoD hwD (by omega)
  have hw1 : m1.write64? ((Asm.mBase .rdi 8).eval { c8 with memory := m1 }) ({ c8 with memory := m1 }.readReg .r9) = .ok m2 := by
    rw [mBase_eval]; simp [c8, c4, readReg_withMem, readReg_setReg]; rw [hrdi,
        show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb dstPtr i 1 (by omega)]
    exact write64?_of_writable hnoD (memWritable_write64 hwD _ _) (by omega)
  have hw2 : m2.write64? ((Asm.mBase .rdi 16).eval { c8 with memory := m2 }) ({ c8 with memory := m2 }.readReg .r10) = .ok m3 := by
    rw [mBase_eval]; simp [c8, c4, readReg_withMem, readReg_setReg]; rw [hrdi,
        show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb dstPtr i 2 (by omega)]
    exact write64?_of_writable hnoD (memWritable_write64 (memWritable_write64 hwD _ _) _ _) (by omega)
  have hw3 : m3.write64? ((Asm.mBase .rdi 24).eval { c8 with memory := m3 }) ({ c8 with memory := m3 }.readReg .r11) = .ok m4 := by
    rw [mBase_eval]; simp [c8, c4, readReg_withMem, readReg_setReg]; rw [hrdi,
        show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb dstPtr i 3 (by omega)]
    exact write64?_of_writable hnoD (memWritable_write64 (memWritable_write64 (memWritable_write64 hwD _ _) _ _) _ _) (by omega)
  have hc4_rax : c4.readReg .rax = a0 := by simp [c4, readReg_setReg]
  have hc4_r9  : (c4.setReg .rax s0).readReg .r9 = a1 := by simp [c4, readReg_setReg]
  have hc4_r10 : ((c4.setReg .rax s0).setReg .r9 s1).readReg .r10 = a2 := by simp [c4, readReg_setReg]
  have hc4_r11 : (((c4.setReg .rax s0).setReg .r9 s1).setReg .r10 s2).readReg .r11 = a3 := by simp [c4, readReg_setReg]
  have hlea_rsi : (Asm.mBase .rsi 32).eval { c8 with memory := m4 } = aPtr + UInt64.ofNat (8 * (i + 4)) := by
    rw [mBase_eval, show ({ c8 with memory := m4 } : Core).readReg .rsi = st.core.readReg .rsi by
          simp [c8, c4, readReg_withMem, readReg_setReg], hrsi,
        show signExtend32 (32 : Int32).toUInt32 = UInt64.ofNat (8 * 4) from rfl, addr_add_limb aPtr i 4 (by omega)]
  have hlea_rdx : (Asm.mBase .rdx 32).eval ({ c8 with memory := m4 }.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))) = bPtr + UInt64.ofNat (8 * (i + 4)) := by
    rw [mBase_eval, show (({ c8 with memory := m4 } : Core).setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))).readReg .rdx = st.core.readReg .rdx by
          simp [c8, c4, readReg_withMem, readReg_setReg], hrdx,
        show signExtend32 (32 : Int32).toUInt32 = UInt64.ofNat (8 * 4) from rfl, addr_add_limb bPtr i 4 (by omega)]
  have hlea_rdi : (Asm.mBase .rdi 32).eval (({ c8 with memory := m4 }.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))).setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 4)))) = dstPtr + UInt64.ofNat (8 * (i + 4)) := by
    rw [mBase_eval, show ((({ c8 with memory := m4 } : Core).setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))).setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 4)))).readReg .rdi = st.core.readReg .rdi by
          simp [c8, c4, readReg_withMem, readReg_setReg], hrdi,
        show signExtend32 (32 : Int32).toUInt32 = UInt64.ofNat (8 * 4) from rfl, addr_add_limb dstPtr i 4 (by omega)]
  have hrcx' : ((({ c8 with memory := m4 }.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))).setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 4)))).setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 4)))).readReg .rcx = UInt64.ofNat cnt := by
    simp [c8, c4, readReg_withMem, readReg_setReg]; exact hrcx
  have hseq : ∃ rip', execScalarSeq addN_loop4Body st =
      .ok { core := (((({ c8 with memory := m4 }
              |>.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4))))
              |>.setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 4))))
              |>.setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 4))))
              |>.setReg .rcx (UInt64.ofNat cnt - 1))
            rip := rip'
            flags := {
              carry := some cf4
              zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero
              sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign
              overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    refine ⟨?_, ?_⟩; rotate_left
    unfold addN_loop4Body
    step_seq exec_load64 .rax _ a0 _ _ hrA0
    step_seq exec_load64 .r9  _ a1 _ _ hrA1
    step_seq exec_load64 .r10 _ a2 _ _ hrA2
    step_seq exec_load64 .r11 _ a3 _ _ hrA3
    step_seq exec_adcRM .rax _ b0 cf _ _ hcf hrB0; rw [hc4_rax]
    step_seq exec_adcRM .r9  _ b1 cf1 _ _ (adcFlags_w64_carry a0 b0 cf) hrB1; rw [hc4_r9]
    step_seq exec_adcRM .r10 _ b2 cf2 _ _ (adcFlags_w64_carry a1 b1 cf1) hrB2; rw [hc4_r10]
    step_seq exec_adcRM .r11 _ b3 cf3 _ _ (adcFlags_w64_carry a2 b2 cf2) hrB3; rw [hc4_r11]
    step_seq exec_store64 _ .rax m1 _ _ hw0
    step_seq exec_store64 _ .r9  m2 _ _ hw1
    step_seq exec_store64 _ .r10 m3 _ _ hw2
    step_seq exec_store64 _ .r11 m4 _ _ hw3
    step_seq exec_lea64 .rsi _ _ _; rw [hlea_rsi]
    step_seq exec_lea64 .rdx _ _ _; rw [hlea_rdx]
    step_seq exec_lea64 .rdi _ _ _; rw [hlea_rdi]
    step_seq exec_dec64 .rcx _ _; rw [hrcx', adcFlags_w64_carry]
    exact execScalarSeq_nil _
  obtain ⟨rip', hseq⟩ := hseq
  have hrip' : rip' = st.rip + UInt64.ofNat (rowsBytes addN_loop4Body).length :=
    execScalarSeq_rip addN_loop4Body (fun p hp => List.all_eq_true.mp addN_loop4_lin p hp) st _ hseq
  subst hrip'
  let d1 := dst.set i s0 (by omega)
  let d2 := d1.set (i + 1) s1 (by simp [d1]; omega)
  let d3 := d2.set (i + 2) s2 (by simp [d2, d1]; omega)
  let d4 := d3.set (i + 3) s3 (by simp [d3, d2, d1]; omega)
  have hstep0 := adc_step_nat a0 b0 cf
  have hstep1 := adc_step_nat a1 b1 cf1
  have hstep2 := adc_step_nat a2 b2 cf2
  have hstep3 := adc_step_nat a3 b3 cf3
  dsimp only at hstep0 hstep1 hstep2 hstep3
  have hnat4 : natOfWindow d4 i 4 + (if cf4 then 1 else 0) * (2 ^ 64) ^ 4 =
      natOfWindow a i 4 + natOfWindow b i 4 + (if cf then 1 else 0) := by
    have hd4sz : d4.size = dst.size := by simp [d4, d3, d2, d1]
    rw [natOfWindow_four d4 i (by omega), natOfWindow_four a i (by omega), natOfWindow_four b i (by omega)]
    have hg0 : d4[i]'(by omega) = s0 := by
      simp only [d4, d3, d2, d1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_self]
    have hg1 : d4[i + 1]'(by omega) = s1 := by
      simp only [d4, d3, d2, d1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_self]
    have hg2 : d4[i + 2]'(by omega) = s2 := by
      simp only [d4, d3, d2, d1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_self]
    have hg3 : d4[i + 3]'(by omega) = s3 := by
      simp only [d4, d3, d2, d1, Array.getElem_set_self]
    rw [hg0, hg1, hg2, hg3]
    have hpow4 : (2 ^ 64 : Nat) ^ 4 = 2 ^ 256 := by decide
    have h256 : (2 ^ 192 : Nat) * 2 ^ 64 = 2 ^ 256 := by decide
    have h192 : (2 ^ 128 : Nat) * 2 ^ 64 = 2 ^ 192 := by decide
    have h128 : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by decide
    rw [hpow4]
    have e0 : s0.toNat + (if cf1 then 1 else 0) * 2 ^ 64 = a0.toNat + b0.toNat + (if cf then 1 else 0) := hstep0
    have e1 : 2 ^ 64 * (s1.toNat + (if cf2 then 1 else 0) * 2 ^ 64) = 2 ^ 64 * (a1.toNat + b1.toNat + (if cf1 then 1 else 0)) := congrArg (2 ^ 64 * ·) hstep1
    have e2 : 2 ^ 128 * (s2.toNat + (if cf3 then 1 else 0) * 2 ^ 64) = 2 ^ 128 * (a2.toNat + b2.toNat + (if cf2 then 1 else 0)) := congrArg (2 ^ 128 * ·) hstep2
    have e3 : 2 ^ 192 * (s3.toNat + (if cf4 then 1 else 0) * 2 ^ 64) = 2 ^ 192 * (a3.toNat + b3.toNat + (if cf3 then 1 else 0)) := congrArg (2 ^ 192 * ·) hstep3
    simp only [Nat.mul_add] at e1 e2 e3
    have e1c : 2 ^ 64 * ((if cf2 then 1 else 0) * 2 ^ 64) = (if cf2 then 1 else 0) * 2 ^ 128 := by rw [Nat.mul_left_comm, h128]
    have e2c : 2 ^ 128 * ((if cf3 then 1 else 0) * 2 ^ 64) = (if cf3 then 1 else 0) * 2 ^ 192 := by rw [Nat.mul_left_comm, h192]
    have e3c : 2 ^ 192 * ((if cf4 then 1 else 0) * 2 ^ 64) = (if cf4 then 1 else 0) * 2 ^ 256 := by rw [Nat.mul_left_comm, h256]
    have e0c : 2 ^ 64 * (if cf1 then 1 else 0) = (if cf1 then 1 else 0) * 2 ^ 64 := Nat.mul_comm ..
    have e1d : 2 ^ 128 * (if cf2 then 1 else 0) = (if cf2 then 1 else 0) * 2 ^ 128 := Nat.mul_comm ..
    have e2d : 2 ^ 192 * (if cf3 then 1 else 0) = (if cf3 then 1 else 0) * 2 ^ 192 := Nat.mul_comm ..
    rw [e1c, e0c] at e1
    rw [e2c, e1d] at e2
    rw [e3c, e2d] at e3
    dsimp only [a0, a1, a2, a3, b0, b1, b2, b3, cf1, cf2, cf3, cf4] at e0 e1 e2 e3 ⊢
    omega
  have hcntSub := u64_ofNat_sub1 hcnt
  refine ⟨_, d4, cf4, hseq, rfl, by simp [d4, d3, d2, d1], ?_, hnat4, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro k hk
    by_cases hkl : k < dst.size
    · rw [limbAt_of_lt (by simp [d4, d3, d2, d1]; exact hkl), limbAt_of_lt hkl]
      simp only [d4, d3, d2, d1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by omega) hkl (by omega)]
    · rw [limbAt_of_le (by simp [d4, d3, d2, d1]; omega), limbAt_of_le (by omega)]
  · exact memArrayP_write64 (memArrayP_write64 (memArrayP_write64 (memArrayP_write64 hmD (by omega) s0) (by simp only [Array.size_set]; omega) s1) (by simp only [Array.size_set]; omega) s2) (by simp only [Array.size_set]; omega) s3
  · exact memWritable_write64 (memWritable_write64 (memWritable_write64 (memWritable_write64 hwD _ _) _ _) _ _) _ _
  · exact memArray_write64_disjoint (memArray_write64_disjoint (memArray_write64_disjoint (memArray_write64_disjoint hmA hnoD hmD.aligned hdisjA (by omega) s0) hnoD hmD.aligned hdisjA (by omega) s1) hnoD hmD.aligned hdisjA (by omega) s2) hnoD hmD.aligned hdisjA (by omega) s3
  · exact memArray_write64_disjoint (memArray_write64_disjoint (memArray_write64_disjoint (memArray_write64_disjoint hmB hnoD hmD.aligned (by rw [hsz.2]; exact hdisjB) (by omega) s0) hnoD hmD.aligned (by rw [hsz.2]; exact hdisjB) (by omega) s1) hnoD hmD.aligned (by rw [hsz.2]; exact hdisjB) (by omega) s2) hnoD hmD.aligned (by rw [hsz.2]; exact hdisjB) (by omega) s3
  · simp [readReg_setReg]
  · simp [readReg_setReg]
  · simp [readReg_setReg]
  · simp [readReg_setReg, hcntSub]
  · simp [c8, c4, readReg_withMem, readReg_setReg]
  · simp [c8, c4, readReg_withMem, readReg_setReg]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [c8, c4, readReg_withMem, readReg_setReg]
  · rw [aluFlags_sub_w64_zero, hcntSub]
  · intro addr v hdisj hal hno hread
    exact read64?_write64_disjoint hnoD hmD.aligned hal hno hdisj (by omega)
      (read64?_write64_disjoint hnoD hmD.aligned hal hno hdisj (by omega)
        (read64?_write64_disjoint hnoD hmD.aligned hal hno hdisj (by omega)
          (read64?_write64_disjoint hnoD hmD.aligned hal hno hdisj (by omega) hread)))

/-- Straight-line effect of one 1-limb tail iteration `addN_tail1Body`. -/
private theorem exec_addN_tail1Body
    (dstPtr aPtr bPtr : Word) (dst a b : Array UInt64) (i cnt : Nat) (cf : Bool)
    {PrD : Nat → Prop}
    (hsz : dst.size = a.size ∧ b.size = a.size) (hi : i < a.size) (hcnt : 1 ≤ cnt)
    (hdisjA : DisjointRanges dstPtr a.size aPtr a.size)
    (hdisjB : DisjointRanges dstPtr a.size bPtr a.size)
    (st : ByteEval.State)
    (hmD : MemArrayP st.core.memory dstPtr dst PrD) (hwD : MemWritable st.core.memory dstPtr a.size)
    (hmA : MemArray st.core.memory aPtr a) (hmB : MemArray st.core.memory bPtr b)
    (hrdi : st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i))
    (hrsi : st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i))
    (hrdx : st.core.readReg .rdx = bPtr + UInt64.ofNat (8 * i))
    (hr8  : st.core.readReg .r8  = UInt64.ofNat cnt)
    (hcf : st.flags.carry = some cf) :
    ∃ (st' : ByteEval.State) (dst' : Array UInt64) (cf' : Bool),
      execScalarSeq addN_tail1Body st = .ok st' ∧
      st'.rip = st.rip + UInt64.ofNat (rowsBytes addN_tail1Body).length ∧
      dst'.size = dst.size ∧
      (∀ k, k ≠ i → limbAt dst' k = limbAt dst k) ∧
      natOfWindow dst' i 1 + (if cf' then 1 else 0) * 2 ^ 64 =
        natOfWindow a i 1 + natOfWindow b i 1 + (if cf then 1 else 0) ∧
      MemArrayP st'.core.memory dstPtr dst' PrD ∧
      MemWritable st'.core.memory dstPtr a.size ∧
      MemArray st'.core.memory aPtr a ∧
      MemArray st'.core.memory bPtr b ∧
      st'.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (i + 1)) ∧
      st'.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (i + 1)) ∧
      st'.core.readReg .rdx = bPtr + UInt64.ofNat (8 * (i + 1)) ∧
      st'.core.readReg .r8  = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      CalleeSavedPreserved st.core st'.core ∧
      st'.flags.carry = some cf' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      (∀ addr v, (dstPtr.toNat + 8 * a.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hnoD := hmD.noWrap; rw [hsz.1] at hnoD
  have hnoA := hmA.noWrap
  have hnoB := hmB.noWrap; rw [hsz.2] at hnoB
  let a0 := a[i]'hi
  let b0 := b[i]'(by omega)
  let s0 := a0 + b0 + (if cf then 1 else 0)
  let cf1 := decide (2 ^ 64 ≤ a0.toNat + b0.toNat + (if cf then 1 else 0))
  have hrA0 : st.core.memory.read64? ((Asm.mBase .rsi 0).eval st.core) = .ok a0 := by
    rw [mBase_eval, hrsi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
    exact read64?_of_memArray hmA hi
  have hrB0 : (st.core.setReg .rax a0).memory.read64? ((Asm.mBase .rdx 0).eval (st.core.setReg .rax a0)) = .ok b0 := by
    rw [mBase_eval]; simp [readReg_setReg]; rw [hrdx,
        show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
    exact read64?_of_memArray hmB (by omega)
  let c2 := (st.core.setReg .rax a0).setReg .rax s0
  let m1 := st.core.memory.write64 (dstPtr + UInt64.ofNat (8 * i)) s0
  have hw0 : c2.memory.write64? ((Asm.mBase .rdi 0).eval c2) (c2.readReg .rax) = .ok m1 := by
    rw [mBase_eval]; simp [c2, readReg_setReg]; rw [hrdi,
        show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
    exact write64?_of_writable hnoD hwD hi
  have hrax : (st.core.setReg .rax a0).readReg .rax = a0 := by simp [readReg_setReg]
  have hlea_rsi : (Asm.mBase .rsi 8).eval { c2 with memory := m1 } = aPtr + UInt64.ofNat (8 * (i + 1)) := by
    rw [mBase_eval, show ({ c2 with memory := m1 } : Core).readReg .rsi = st.core.readReg .rsi by
          simp [c2, readReg_withMem, readReg_setReg], hrsi,
        show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb aPtr i 1 (by omega)]
  have hlea_rdx : (Asm.mBase .rdx 8).eval ({ c2 with memory := m1 }.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))) = bPtr + UInt64.ofNat (8 * (i + 1)) := by
    rw [mBase_eval, show (({ c2 with memory := m1 } : Core).setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))).readReg .rdx = st.core.readReg .rdx by
          simp [c2, readReg_withMem, readReg_setReg], hrdx,
        show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr i 1 (by omega)]
  have hlea_rdi : (Asm.mBase .rdi 8).eval (({ c2 with memory := m1 }.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))).setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 1)))) = dstPtr + UInt64.ofNat (8 * (i + 1)) := by
    rw [mBase_eval, show ((({ c2 with memory := m1 } : Core).setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))).setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 1)))).readReg .rdi = st.core.readReg .rdi by
          simp [c2, readReg_withMem, readReg_setReg], hrdi,
        show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb dstPtr i 1 (by omega)]
  have hr8' : ((({ c2 with memory := m1 }.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))).setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 1)))).setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 1)))).readReg .r8 = UInt64.ofNat cnt := by
    simp [c2, readReg_withMem, readReg_setReg]; exact hr8
  have hseq : ∃ rip', execScalarSeq addN_tail1Body st =
      .ok { core := (((({ c2 with memory := m1 }
              |>.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1))))
              |>.setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 1))))
              |>.setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 1))))
              |>.setReg .r8 (UInt64.ofNat cnt - 1))
            rip := rip'
            flags := {
              carry := some cf1
              zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero
              sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign
              overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    refine ⟨?_, ?_⟩; rotate_left
    unfold addN_tail1Body
    step_seq exec_load64 .rax _ a0 _ _ hrA0
    step_seq exec_adcRM .rax _ b0 cf _ _ hcf hrB0; rw [hrax]
    step_seq exec_store64 _ .rax m1 _ _ hw0
    step_seq exec_lea64 .rsi _ _ _; rw [hlea_rsi]
    step_seq exec_lea64 .rdx _ _ _; rw [hlea_rdx]
    step_seq exec_lea64 .rdi _ _ _; rw [hlea_rdi]
    step_seq exec_dec64 .r8 _ _; rw [hr8', adcFlags_w64_carry]
    exact execScalarSeq_nil _
  obtain ⟨rip', hseq⟩ := hseq
  have hrip' : rip' = st.rip + UInt64.ofNat (rowsBytes addN_tail1Body).length :=
    execScalarSeq_rip addN_tail1Body (fun p hp => List.all_eq_true.mp addN_tail1_lin p hp) st _ hseq
  subst hrip'
  let d1 := dst.set i s0 (by omega)
  have hcntSub := u64_ofNat_sub1 hcnt
  have hstep0 := adc_step_nat a0 b0 cf; dsimp only at hstep0
  have hnat1 : natOfWindow d1 i 1 + (if cf1 then 1 else 0) * 2 ^ 64 =
      natOfWindow a i 1 + natOfWindow b i 1 + (if cf then 1 else 0) := by
    rw [natOfWindow_one d1 i (by simp [d1]; omega), natOfWindow_one a i hi, natOfWindow_one b i (by omega)]
    simp only [d1, Array.getElem_set_self]
    exact hstep0
  refine ⟨_, d1, cf1, hseq, rfl, by simp [d1], ?_, hnat1,
    memArrayP_write64 hmD (by omega) s0, memWritable_write64 hwD _ _,
    memArray_write64_disjoint hmA hnoD hmD.aligned hdisjA hi s0,
    memArray_write64_disjoint hmB hnoD hmD.aligned (by rw [hsz.2]; exact hdisjB) hi s0,
    ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro k hk
    by_cases hkl : k < dst.size
    · rw [limbAt_of_lt (by simp [d1]; exact hkl), limbAt_of_lt hkl]
      exact Array.getElem_set_ne (by omega) hkl (Ne.symm hk)
    · rw [limbAt_of_le (by simp [d1]; omega), limbAt_of_le (by omega)]
  · simp [readReg_setReg]
  · simp [readReg_setReg]
  · simp [readReg_setReg]
  · simp [readReg_setReg, hcntSub]
  · simp [c2, readReg_withMem, readReg_setReg]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [c2, readReg_withMem, readReg_setReg]
  · rw [aluFlags_sub_w64_zero, hcntSub]
  · intro addr v hdisj hal hno hread
    exact read64?_write64_disjoint hnoD hmD.aligned hal hno hdisj hi hread

/-- Loop induction for the 4×-unrolled `adc` loop of `ixmp_add_n`. -/
private theorem run_addN_loop4 (textBase dstPtr aPtr bPtr : Word) (a b : Array UInt64)
    {PrD : Nat → Prop}
    (hszB : b.size = a.size)
    (hdisjA : DisjointRanges dstPtr a.size aPtr a.size)
    (hdisjB : DisjointRanges dstPtr a.size bPtr a.size) :
    ∀ (k : Nat) (i : Nat) (dst : Array UInt64) (cf : Bool) (st : ByteEval.State),
      1 ≤ k → i + 4 * k ≤ a.size → dst.size = a.size →
      st.rip = textBase + UInt64.ofNat addN_offLoop4 →
      MemArrayP st.core.memory dstPtr dst PrD → MemWritable st.core.memory dstPtr a.size →
      MemArray st.core.memory aPtr a → MemArray st.core.memory bPtr b →
      st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rdx = bPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rcx = UInt64.ofNat k →
      st.flags.carry = some cf →
      ∃ (fuel : Nat) (st' : ByteEval.State) (dst' : Array UInt64) (cf' : Bool),
        ByteEval.run ixmp_add_n_bytes textBase fuel st = .ok st' ∧
        st'.rip = textBase + UInt64.ofNat addN_offTailC ∧
        dst'.size = a.size ∧
        (∀ idx, idx < i ∨ i + 4 * k ≤ idx → limbAt dst' idx = limbAt dst idx) ∧
        natOfWindow dst' i (4 * k) + (if cf' then 1 else 0) * (2 ^ 64) ^ (4 * k) =
          natOfWindow a i (4 * k) + natOfWindow b i (4 * k) + (if cf then 1 else 0) ∧
        MemArrayP st'.core.memory dstPtr dst' PrD ∧
        MemWritable st'.core.memory dstPtr a.size ∧
        MemArray st'.core.memory aPtr a ∧
        MemArray st'.core.memory bPtr b ∧
        st'.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (i + 4 * k)) ∧
        st'.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (i + 4 * k)) ∧
        st'.core.readReg .rdx = bPtr + UInt64.ofNat (8 * (i + 4 * k)) ∧
        st'.core.readReg .r8 = st.core.readReg .r8 ∧
        st'.core.readReg .rsp = st.core.readReg .rsp ∧
        CalleeSavedPreserved st.core st'.core ∧
        st'.flags.carry = some cf' ∧
        (∀ addr v, (dstPtr.toNat + 8 * a.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
          addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
          st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hbnds := addN_off_bounds
  have hbytesSplit : ixmp_add_n_bytes =
      ⟨(rowsBytes (addN_entry ++ [addN_jzSkip4]) ++
        Encode.encodeRowsList addN_loop4Body ++
        rowsBytes ([addN_jnz4] ++ addN_tailCheck ++ [addN_jzSkip1] ++
          addN_tail1Body ++ [addN_jnz1] ++ addN_done ++ [addN_retRow])).toArray⟩ := by
    unfold ixmp_add_n_bytes ixmp_add_n_rows
    simp only [rowsBytes_append, List.append_assoc]; rfl
  have hpreLen : (rowsBytes (addN_entry ++ [addN_jzSkip4])).length = addN_offLoop4 := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append, addN_len_jz4]; rfl
  have hbytesJnz : ixmp_add_n_bytes =
      ⟨(rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body) ++
        Encode.encodeList addN_jnz4.1 addN_jnz4.2 ++
        rowsBytes (addN_tailCheck ++ [addN_jzSkip1] ++
          addN_tail1Body ++ [addN_jnz1] ++ addN_done ++ [addN_retRow])).toArray⟩ := by
    unfold ixmp_add_n_bytes ixmp_add_n_rows
    simp only [rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hpreJnz : (rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body)).length = addN_offJnz4 := by
    rw [rowsBytes_append, List.length_append, hpreLen]; rfl
  intro k
  induction k with
  | zero => intro _ _ _ _ h; omega
  | succ k' ih =>
      intro i dst cf st _ hik hszD hrip hmD hwD hmA hmB hrdi hrsi hrdx hrcx hcf
      obtain ⟨st1, dst1, cf1, hseq, hrip1, hsz1, hfr1, hnat1, hmD1, hwD1, hmA1, hmB1,
              hrdi1, hrsi1, hrdx1, hrcx1, hr81, hrsp1, hcs1, hcf1, hzf1, hoth1⟩ :=
        exec_addN_loop4Body dstPtr aPtr bPtr dst a b i (k' + 1) cf ⟨hszD, hszB⟩ (by omega)
          (by omega) hdisjA hdisjB st hmD hwD hmA hmB hrdi hrsi hrdx hrcx hcf
      have hrunBody : ByteEval.run ixmp_add_n_bytes textBase addN_loop4Body.length st = .ok st1 := by
        rw [hbytesSplit]
        have hv : ∀ p ∈ addN_loop4Body, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
          fun p hp => rowsValid_mem addN_rows_valid p (by simp [ixmp_add_n_rows, hp])
        have hl : ∀ p ∈ addN_loop4Body, ∀ s s',
            ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
            s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
          fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp addN_loop4_lin p hp) hx
        have hbd : (rowsBytes (addN_entry ++ [addN_jzSkip4])).length +
            (Encode.encodeRowsList addN_loop4Body).length < 2 ^ 64 := by
          rw [hpreLen]; change addN_offLoop4 + (rowsBytes addN_loop4Body).length < 2 ^ 64
          have := addN_len_loop4_lt; omega
        rw [byteRun_seq _ _ addN_loop4Body hv hl textBase st (by rw [hpreLen]; exact hrip) hbd]
        exact hseq
      have hrip1' : st1.rip = textBase + UInt64.ofNat addN_offJnz4 := by
        rw [hrip1, hrip, rip_add_step _ _ _ (by have := addN_len_loop4_lt; omega)]; rfl
      have hvJnz : addN_jnz4.1 ∈ Op.rows ∧ addN_jnz4.1.argsOk addN_jnz4.2 = true :=
        rowsValid_mem addN_rows_valid addN_jnz4 (by simp [ixmp_add_n_rows])
      have hstepJnz : ByteEval.step ixmp_add_n_bytes textBase st1 =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat addN_offLoop4
            else textBase + UInt64.ofNat addN_offTailC } := by
        rw [hbytesJnz, byteStep_at _ _ hvJnz.1 hvJnz.2 textBase st1
            (by rw [hpreJnz]; exact hrip1') (by rw [hpreJnz]; omega)]
        rw [addN_len_jnz4]; dsimp only [addN_jnz4]
        rw [exec_jcc_ne _ _ 6 st1 (by simpa using hzf1)]
        have hfall : st1.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat addN_offTailC := by
          rw [hrip1', rip_add_step _ _ _ (by omega)]; rfl
        have htake : st1.rip + UInt64.ofNat 6 + rel32Disp addN_offTailC addN_offLoop4 =
            textBase + UInt64.ofNat addN_offLoop4 := by
          rw [hfall, rip_add_rel32_lt _ _ _ hbnds.2.2.1 hbnds.1]
        rw [htake, hfall]
      have hrun1 : ByteEval.run ixmp_add_n_bytes textBase (addN_loop4Body.length + 1) st =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat addN_offLoop4
            else textBase + UInt64.ofNat addN_offTailC } := by
        rw [byteRun_add, hrunBody]; simp [bind, Except.bind, ByteEval.run, hstepJnz]
      cases k' with
      | zero =>
          have hcond : (!(UInt64.ofNat 0 == 0)) = false := rfl
          rw [hcond] at hrun1; simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
          refine ⟨addN_loop4Body.length + 1, _, dst1, cf1, hrun1, rfl, by omega,
            fun idx hidx => hfr1 idx (by omega), by simpa using hnat1,
            hmD1, hwD1, hmA1, hmB1, hrdi1, hrsi1, hrdx1, hr81, hrsp1, hcs1, hcf1, hoth1⟩
      | succ k'' =>
          have hne0 := u64_ofNat_ne_zero (show 0 < k'' + 1 by omega) (by have := hmA.noWrap; omega)
          have hcond : (!(UInt64.ofNat (k'' + 1) == 0)) = true := by
            simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hne0
          rw [hcond] at hrun1; simp only [↓reduceIte] at hrun1
          let st2 : ByteEval.State := { st1 with rip := textBase + UInt64.ofNat addN_offLoop4 }
          obtain ⟨fuel2, stF, dstF, cfF, hrun2, hripF, hszF, hfr2, hnat2, hmDF, hwDF, hmAF, hmBF,
                  hrdiF, hrsiF, hrdxF, hr8F, hrspF, hcsF, hcfF, hothF⟩ :=
            ih (i + 4) dst1 cf1 st2 (by omega) (by omega) (by omega) rfl hmD1 hwD1 hmA1 hmB1
              hrdi1 hrsi1 hrdx1 (by simpa using hrcx1) hcf1
          have hrunAll : ByteEval.run ixmp_add_n_bytes textBase (addN_loop4Body.length + 1 + fuel2) st = .ok stF := by
            rw [byteRun_add, hrun1]; exact hrun2
          refine ⟨addN_loop4Body.length + 1 + fuel2, stF, dstF, cfF, hrunAll, hripF, hszF,
            ?_, ?_, hmDF, hwDF, hmAF, hmBF,
            by rw [hrdiF, show i + 4 + 4 * (k'' + 1) = i + 4 * (k'' + 1 + 1) by omega],
            by rw [hrsiF, show i + 4 + 4 * (k'' + 1) = i + 4 * (k'' + 1 + 1) by omega],
            by rw [hrdxF, show i + 4 + 4 * (k'' + 1) = i + 4 * (k'' + 1 + 1) by omega],
            hr8F.trans hr81, hrspF.trans hrsp1, calleeSaved_trans hcs1 hcsF,
            hcfF, fun addr v hd hal hno hr => hothF addr v hd hal hno (hoth1 addr v hd hal hno hr)⟩
          · intro idx hidx; rw [hfr2 idx (by omega), hfr1 idx (by omega)]
          · have hsplit : 4 * (k'' + 1 + 1) = 4 + 4 * (k'' + 1) := by omega
            rw [hsplit, natOfWindow_split dstF i 4 (4 * (k'' + 1)),
                natOfWindow_split a i 4 (4 * (k'' + 1)),
                natOfWindow_split b i 4 (4 * (k'' + 1)), Nat.pow_add]
            have hlow : natOfWindow dstF i 4 = natOfWindow dst1 i 4 :=
              natOfWindow_congr dstF dst1 i 4 (fun k hk1 hk2 => hfr2 k (Or.inl (by omega)))
            rw [hlow]
            have hmul := congrArg ((2 ^ 64) ^ 4 * ·) hnat2
            simp only [Nat.mul_add] at hmul
            have hc1 : (2 ^ 64) ^ 4 * ((if cfF then 1 else 0) * (2 ^ 64) ^ (4 * (k'' + 1))) =
                (if cfF then 1 else 0) * ((2 ^ 64) ^ 4 * (2 ^ 64) ^ (4 * (k'' + 1))) := Nat.mul_left_comm ..
            have hc2 : (2 ^ 64) ^ 4 * (if cf1 then 1 else 0) = (if cf1 then 1 else 0) * (2 ^ 64) ^ 4 := Nat.mul_comm ..
            omega

/-- Loop induction for the 1-limb tail loop of `ixmp_add_n`. -/
private theorem run_addN_tail1 (textBase dstPtr aPtr bPtr : Word) (a b : Array UInt64)
    {PrD : Nat → Prop}
    (hszB : b.size = a.size)
    (hdisjA : DisjointRanges dstPtr a.size aPtr a.size)
    (hdisjB : DisjointRanges dstPtr a.size bPtr a.size) :
    ∀ (k : Nat) (i : Nat) (dst : Array UInt64) (cf : Bool) (st : ByteEval.State),
      1 ≤ k → i + k ≤ a.size → dst.size = a.size →
      st.rip = textBase + UInt64.ofNat addN_offTail1 →
      MemArrayP st.core.memory dstPtr dst PrD → MemWritable st.core.memory dstPtr a.size →
      MemArray st.core.memory aPtr a → MemArray st.core.memory bPtr b →
      st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rdx = bPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .r8  = UInt64.ofNat k →
      st.flags.carry = some cf →
      ∃ (fuel : Nat) (st' : ByteEval.State) (dst' : Array UInt64) (cf' : Bool),
        ByteEval.run ixmp_add_n_bytes textBase fuel st = .ok st' ∧
        st'.rip = textBase + UInt64.ofNat addN_offDone ∧
        dst'.size = a.size ∧
        (∀ idx, idx < i ∨ i + k ≤ idx → limbAt dst' idx = limbAt dst idx) ∧
        natOfWindow dst' i k + (if cf' then 1 else 0) * (2 ^ 64) ^ k =
          natOfWindow a i k + natOfWindow b i k + (if cf then 1 else 0) ∧
        MemArrayP st'.core.memory dstPtr dst' PrD ∧
        MemWritable st'.core.memory dstPtr a.size ∧
        MemArray st'.core.memory aPtr a ∧
        MemArray st'.core.memory bPtr b ∧
        st'.core.readReg .rsp = st.core.readReg .rsp ∧
        CalleeSavedPreserved st.core st'.core ∧
        st'.flags.carry = some cf' ∧
        (∀ addr v, (dstPtr.toNat + 8 * a.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
          addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
          st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hbnds := addN_off_bounds
  have hpreTail1 : (rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4] ++
      addN_tailCheck ++ [addN_jzSkip1])).length = addN_offTail1 := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append,
      addN_len_jz4, addN_len_jnz4, addN_len_jz1]; rfl
  have hbytesSplit : ixmp_add_n_bytes =
      ⟨(rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4] ++
          addN_tailCheck ++ [addN_jzSkip1]) ++
        Encode.encodeRowsList addN_tail1Body ++
        rowsBytes ([addN_jnz1] ++ addN_done ++ [addN_retRow])).toArray⟩ := by
    unfold ixmp_add_n_bytes ixmp_add_n_rows
    simp only [rowsBytes_append, List.append_assoc]; rfl
  have hbytesJnz : ixmp_add_n_bytes =
      ⟨(rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4] ++
          addN_tailCheck ++ [addN_jzSkip1] ++ addN_tail1Body) ++
        Encode.encodeList addN_jnz1.1 addN_jnz1.2 ++
        rowsBytes (addN_done ++ [addN_retRow])).toArray⟩ := by
    simp only [ixmp_add_n_bytes, ixmp_add_n_rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hpreJnz : (rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4] ++
      addN_tailCheck ++ [addN_jzSkip1] ++ addN_tail1Body)).length = addN_offJnz1 := by
    rw [rowsBytes_append, List.length_append, hpreTail1]; rfl
  intro k
  induction k with
  | zero => intro _ _ _ _ h; omega
  | succ k' ih =>
      intro i dst cf st _ hik hszD hrip hmD hwD hmA hmB hrdi hrsi hrdx hr8 hcf
      obtain ⟨st1, dst1, cf1, hseq, hrip1, hsz1, hfr1, hnat1, hmD1, hwD1, hmA1, hmB1,
              hrdi1, hrsi1, hrdx1, hr81, hrsp1, hcs1, hcf1, hzf1, hoth1⟩ :=
        exec_addN_tail1Body dstPtr aPtr bPtr dst a b i (k' + 1) cf ⟨hszD, hszB⟩ (by omega)
          (by omega) hdisjA hdisjB st hmD hwD hmA hmB hrdi hrsi hrdx hr8 hcf
      have hrunBody : ByteEval.run ixmp_add_n_bytes textBase addN_tail1Body.length st = .ok st1 := by
        rw [hbytesSplit]
        have hv : ∀ p ∈ addN_tail1Body, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
          fun p hp => rowsValid_mem addN_rows_valid p (by simp [ixmp_add_n_rows, hp])
        have hl : ∀ p ∈ addN_tail1Body, ∀ s s',
            ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
            s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
          fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp addN_tail1_lin p hp) hx
        have hbd : (rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4] ++
            addN_tailCheck ++ [addN_jzSkip1])).length + (Encode.encodeRowsList addN_tail1Body).length < 2 ^ 64 := by
          rw [hpreTail1]; change addN_offTail1 + (rowsBytes addN_tail1Body).length < 2 ^ 64
          have := addN_len_tail1_lt; omega
        rw [byteRun_seq _ _ addN_tail1Body hv hl textBase st (by rw [hpreTail1]; exact hrip) hbd]
        exact hseq
      have hrip1' : st1.rip = textBase + UInt64.ofNat addN_offJnz1 := by
        rw [hrip1, hrip, rip_add_step _ _ _ (by have := addN_len_tail1_lt; omega)]; rfl
      have hvJnz : addN_jnz1.1 ∈ Op.rows ∧ addN_jnz1.1.argsOk addN_jnz1.2 = true :=
        rowsValid_mem addN_rows_valid addN_jnz1 (by simp [ixmp_add_n_rows])
      have hstepJnz : ByteEval.step ixmp_add_n_bytes textBase st1 =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat addN_offTail1
            else textBase + UInt64.ofNat addN_offDone } := by
        rw [hbytesJnz, byteStep_at _ _ hvJnz.1 hvJnz.2 textBase st1
            (by rw [hpreJnz]; exact hrip1') (by rw [hpreJnz]; omega)]
        rw [addN_len_jnz1]; dsimp only [addN_jnz1]
        rw [exec_jcc_ne _ _ 6 st1 (by simpa using hzf1)]
        have hfall : st1.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat addN_offDone := by
          rw [hrip1', rip_add_step _ _ _ (by omega)]; rfl
        have htake : st1.rip + UInt64.ofNat 6 + rel32Disp addN_offDone addN_offTail1 =
            textBase + UInt64.ofNat addN_offTail1 := by
          rw [hfall, rip_add_rel32_lt _ _ _ hbnds.2.2.2.2.2.1 hbnds.2.2.2.1]
        rw [htake, hfall]
      have hrun1 : ByteEval.run ixmp_add_n_bytes textBase (addN_tail1Body.length + 1) st =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat addN_offTail1
            else textBase + UInt64.ofNat addN_offDone } := by
        rw [byteRun_add, hrunBody]; simp [bind, Except.bind, ByteEval.run, hstepJnz]
      cases k' with
      | zero =>
          have hcond : (!(UInt64.ofNat 0 == 0)) = false := rfl
          rw [hcond] at hrun1; simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
          refine ⟨addN_tail1Body.length + 1, _, dst1, cf1, hrun1, rfl, by omega,
            fun idx hidx => hfr1 idx (by omega), by simpa using hnat1,
            hmD1, hwD1, hmA1, hmB1, hrsp1, hcs1, hcf1, hoth1⟩
      | succ k'' =>
          have hne0 := u64_ofNat_ne_zero (show 0 < k'' + 1 by omega) (by have := hmA.noWrap; omega)
          have hcond : (!(UInt64.ofNat (k'' + 1) == 0)) = true := by
            simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hne0
          rw [hcond] at hrun1; simp only [↓reduceIte] at hrun1
          let st2 : ByteEval.State := { st1 with rip := textBase + UInt64.ofNat addN_offTail1 }
          obtain ⟨fuel2, stF, dstF, cfF, hrun2, hripF, hszF, hfr2, hnat2, hmDF, hwDF, hmAF, hmBF,
                  hrspF, hcsF, hcfF, hothF⟩ :=
            ih (i + 1) dst1 cf1 st2 (by omega) (by omega) (by omega) rfl hmD1 hwD1 hmA1 hmB1
              hrdi1 hrsi1 hrdx1 (by simpa using hr81) hcf1
          have hrunAll : ByteEval.run ixmp_add_n_bytes textBase (addN_tail1Body.length + 1 + fuel2) st = .ok stF := by
            rw [byteRun_add, hrun1]; exact hrun2
          refine ⟨addN_tail1Body.length + 1 + fuel2, stF, dstF, cfF, hrunAll, hripF, hszF,
            ?_, ?_, hmDF, hwDF, hmAF, hmBF, hrspF.trans hrsp1, calleeSaved_trans hcs1 hcsF,
            hcfF, fun addr v hd hal hno hr => hothF addr v hd hal hno (hoth1 addr v hd hal hno hr)⟩
          · intro idx hidx; rw [hfr2 idx (by omega), hfr1 idx (by omega)]
          · have hsplit : k'' + 1 + 1 = 1 + (k'' + 1) := by omega
            rw [hsplit, natOfWindow_split dstF i 1 (k'' + 1),
                natOfWindow_split a i 1 (k'' + 1),
                natOfWindow_split b i 1 (k'' + 1), Nat.pow_add, Nat.pow_one]
            have hlow : natOfWindow dstF i 1 = natOfWindow dst1 i 1 :=
              natOfWindow_congr dstF dst1 i 1 (fun k hk1 hk2 => hfr2 k (Or.inl (by omega)))
            rw [hlow]
            have hmul := congrArg (2 ^ 64 * ·) hnat2
            simp only [Nat.mul_add] at hmul
            have hc1 : 2 ^ 64 * ((if cfF then 1 else 0) * (2 ^ 64) ^ (k'' + 1)) =
                (if cfF then 1 else 0) * (2 ^ 64 * (2 ^ 64) ^ (k'' + 1)) := Nat.mul_left_comm ..
            have hc2 : 2 ^ 64 * (if cf1 then 1 else 0) = (if cf1 then 1 else 0) * 2 ^ 64 := Nat.mul_comm ..
            omega

/-- Body execution theorem for `ixmp_add_n` stopping at `addN_offRet` (no `ret` step, no `hret`). -/
theorem ixmp_add_n_body (textBase dstPtr aPtr bPtr : Word)
    (dst a b : Array UInt64) (st0 : ByteEval.State)
    {PrD : Nat → Prop}
    (hszD : dst.size = a.size) (hszB : b.size = a.size)
    (hdisjA : DisjointRanges dstPtr a.size aPtr a.size)
    (hdisjB : DisjointRanges dstPtr a.size bPtr a.size)
    (hrip0 : st0.rip = textBase)
    (hmD : MemArrayP st0.core.memory dstPtr dst PrD) (hwD : MemWritable st0.core.memory dstPtr a.size)
    (hmA : MemArray st0.core.memory aPtr a) (hmB : MemArray st0.core.memory bPtr b)
    (hrdi : st0.core.readReg .rdi = dstPtr) (hrsi : st0.core.readReg .rsi = aPtr)
    (hrdx : st0.core.readReg .rdx = bPtr) (hrcx : st0.core.readReg .rcx = UInt64.ofNat a.size)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : dstPtr.toNat + 8 * a.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ dstPtr.toNat) :
    ∃ (fuel : Nat) (stR : ByteEval.State) (dst' : Array UInt64),
      ByteEval.run ixmp_add_n_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat addN_offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      dst'.size = a.size ∧
      (stR.core.readReg .rax).toNat ≤ 1 ∧
      natOfWindow dst' 0 a.size + (stR.core.readReg .rax).toNat * (2 ^ 64) ^ a.size =
        natOfWindow a 0 a.size + natOfWindow b 0 a.size ∧
      MemArrayP stR.core.memory dstPtr dst' PrD ∧
      MemArray stR.core.memory aPtr a ∧
      MemArray stR.core.memory bPtr b ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stR.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
  have hbnds := addN_off_bounds
  have hnLt : a.size < 2 ^ 64 := by have := hmA.noWrap; omega
  have hnDiv : UInt64.ofNat a.size >>> (2 : UInt8).toUInt64 = UInt64.ofNat (a.size / 4) := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      show ((2 : UInt8).toUInt64).toNat % 64 = 2 from rfl, Nat.mod_eq_of_lt hnLt,
      Nat.mod_eq_of_lt (show a.size / 4 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
  have hnMod : UInt64.ofNat a.size &&& 3 = UInt64.ofNat (a.size % 4) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        show (3 : UInt64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hnLt, Nat.mod_eq_of_lt (show a.size % 4 < 2 ^ 64 by omega)]
  -- Phase 1: Entry + jzSkip4
  have hbytesEntry : ixmp_add_n_bytes =
      ⟨([] ++ Encode.encodeRowsList addN_entry ++
        rowsBytes ([addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4] ++
          addN_tailCheck ++ [addN_jzSkip1] ++ addN_tail1Body ++ [addN_jnz1] ++
          addN_done ++ [addN_retRow])).toArray⟩ := by
    unfold ixmp_add_n_bytes ixmp_add_n_rows
    simp only [rowsBytes_append, List.nil_append, List.append_assoc]; rfl
  have hrip0' : st0.rip = textBase + UInt64.ofNat ([] : List UInt8).length := by simp [hrip0]
  let stE : ByteEval.State :=
    { core := ((st0.core.setReg .r8 (UInt64.ofNat a.size))
        |>.setReg .rcx (UInt64.ofNat (a.size / 4)))
        |>.setReg .r8 (UInt64.ofNat (a.size % 4))
      rip := textBase + UInt64.ofNat (rowsBytes addN_entry).length
      flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat (a.size / 4)) (UInt64.ofNat (a.size / 4)) }
  have hrunEntry : ByteEval.run ixmp_add_n_bytes textBase addN_entry.length st0 = .ok stE := by
    rw [hbytesEntry]
    have hv : ∀ p ∈ addN_entry, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
      fun p hp => rowsValid_mem addN_rows_valid p (by simp [ixmp_add_n_rows, hp])
    have hl : ∀ p ∈ addN_entry, ∀ s s',
        ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
        s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
      fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp addN_entry_lin p hp) hx
    have hbdE : ([] : List UInt8).length + (Encode.encodeRowsList addN_entry).length < 2 ^ 64 := by
      change 0 + (rowsBytes addN_entry).length < 2 ^ 64; have := addN_len_entry_lt; omega
    rw [byteRun_seq [] _ addN_entry hv hl textBase st0 hrip0' hbdE]
    have hseqE : ∃ ripE, execScalarSeq addN_entry st0 = .ok { stE with rip := ripE } := by
      refine ⟨?_, ?_⟩; rotate_left
      unfold addN_entry
      step_seq exec_movRR .r8 .rcx _ _; rw [hrcx]
      step_seq exec_shrImm .rcx 2 _ _ (by decide)
      have h1 : (st0.core.setReg .r8 (UInt64.ofNat a.size)).readReg .rcx = UInt64.ofNat a.size := by
        simp [readReg_setReg, hrcx]
      rw [h1, hnDiv]
      step_seq exec_andImm8 .r8 3 _ _
      have h2 : ((st0.core.setReg .r8 (UInt64.ofNat a.size)).setReg .rcx (UInt64.ofNat (a.size / 4))).readReg .r8 = UInt64.ofNat a.size := by
        simp [readReg_setReg]
      rw [h2, hnMod]
      step_seq exec_testRR .rcx .rcx _ _
      have h3 : (((st0.core.setReg .r8 (UInt64.ofNat a.size)).setReg .rcx (UInt64.ofNat (a.size / 4))).setReg .r8 (UInt64.ofNat (a.size % 4))).readReg .rcx = UInt64.ofNat (a.size / 4) := by
        simp [readReg_setReg]
      rw [h3]
      exact execScalarSeq_nil _
    obtain ⟨ripE, hseqE⟩ := hseqE
    have hripE := execScalarSeq_rip addN_entry (fun p hp => List.all_eq_true.mp addN_entry_lin p hp) st0 _ hseqE
    dsimp only at hripE
    rw [hrip0] at hripE
    rw [hseqE, hripE]
  have hcfE : stE.flags.carry = some false := rfl
  have hzfE : stE.flags.zero = some (UInt64.ofNat (a.size / 4) == 0) := by
    change (ByteEval.aluFlags .and .w64 (UInt64.ofNat (a.size / 4)) (UInt64.ofNat (a.size / 4))).zero = _
    rw [aluFlags_and_w64_zero]
    have : UInt64.ofNat (a.size / 4) &&& UInt64.ofNat (a.size / 4) = UInt64.ofNat (a.size / 4) := UInt64.and_self
    rw [this]
  have hbytesJz4 : ixmp_add_n_bytes =
      ⟨(rowsBytes addN_entry ++ Encode.encodeList addN_jzSkip4.1 addN_jzSkip4.2 ++
        rowsBytes (addN_loop4Body ++ [addN_jnz4] ++ addN_tailCheck ++ [addN_jzSkip1] ++
          addN_tail1Body ++ [addN_jnz1] ++ addN_done ++ [addN_retRow])).toArray⟩ := by
    simp only [ixmp_add_n_bytes, ixmp_add_n_rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hvJz4 : addN_jzSkip4.1 ∈ Op.rows ∧ addN_jzSkip4.1.argsOk addN_jzSkip4.2 = true :=
    rowsValid_mem addN_rows_valid addN_jzSkip4 (by simp [ixmp_add_n_rows])
  have hstepJz4 : ByteEval.step ixmp_add_n_bytes textBase stE =
      .ok { stE with rip := if UInt64.ofNat (a.size / 4) == 0
        then textBase + UInt64.ofNat addN_offTailC
        else textBase + UInt64.ofNat addN_offLoop4 } := by
    rw [hbytesJz4, byteStep_at _ _ hvJz4.1 hvJz4.2 textBase stE rfl (by have := addN_len_entry_lt; omega)]
    rw [addN_len_jz4]; dsimp only [addN_jzSkip4]
    rw [exec_jcc_eq _ _ 6 stE hzfE]
    have hfall : stE.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat addN_offLoop4 := by
      change textBase + UInt64.ofNat (rowsBytes addN_entry).length + UInt64.ofNat 6 = _
      rw [rip_add_step _ _ _ (by have := addN_len_entry_lt; omega)]; rfl
    have htake : stE.rip + UInt64.ofNat 6 + rel32Disp addN_offLoop4 addN_offTailC =
        textBase + UInt64.ofNat addN_offTailC := by
      rw [hfall, rip_add_rel32_lt _ _ _ hbnds.1 hbnds.2.2.1]
    rw [htake, hfall]
  -- Phase 2: Reach `addN_offTailC` with `i = 4 * (a.size / 4)`
  have hphase2 : ∃ (fuel2 : Nat) (stT : ByteEval.State) (dst1 : Array UInt64) (cf1 : Bool),
      ByteEval.run ixmp_add_n_bytes textBase fuel2 st0 = .ok stT ∧
      stT.rip = textBase + UInt64.ofNat addN_offTailC ∧
      dst1.size = a.size ∧
      natOfWindow dst1 0 (4 * (a.size / 4)) + (if cf1 then 1 else 0) * (2 ^ 64) ^ (4 * (a.size / 4)) =
        natOfWindow a 0 (4 * (a.size / 4)) + natOfWindow b 0 (4 * (a.size / 4)) ∧
      MemArrayP stT.core.memory dstPtr dst1 PrD ∧
      MemWritable stT.core.memory dstPtr a.size ∧
      MemArray stT.core.memory aPtr a ∧
      MemArray stT.core.memory bPtr b ∧
      stT.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (4 * (a.size / 4))) ∧
      stT.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (4 * (a.size / 4))) ∧
      stT.core.readReg .rdx = bPtr + UInt64.ofNat (8 * (4 * (a.size / 4))) ∧
      stT.core.readReg .r8 = UInt64.ofNat (a.size % 4) ∧
      stT.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stT.core ∧
      stT.flags.carry = some cf1 ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stT.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
    by_cases hq : a.size / 4 = 0
    · have hrun : ByteEval.run ixmp_add_n_bytes textBase (addN_entry.length + 1) st0 =
          .ok { stE with rip := textBase + UInt64.ofNat addN_offTailC } := by
        rw [byteRun_add, hrunEntry]; simp [bind, Except.bind, ByteEval.run, hstepJz4, hq]
      refine ⟨addN_entry.length + 1, _, dst, false, hrun, rfl, hszD, ?_, hmD, hwD, hmA, hmB,
        ?_, ?_, ?_, ?_, ?_, ?_, hcfE, fun _ hr => hr⟩
      · simp [hq]
      · simp [stE, hq, readReg_setReg, hrdi]
      · simp [stE, hq, readReg_setReg, hrsi]
      · simp [stE, hq, readReg_setReg, hrdx]
      · simp [stE, readReg_setReg]
      · simp [stE, readReg_setReg]
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stE, readReg_setReg]
    · have hne := u64_ofNat_ne_zero (show 0 < a.size / 4 by omega) (by omega)
      have hrun1 : ByteEval.run ixmp_add_n_bytes textBase (addN_entry.length + 1) st0 =
          .ok { stE with rip := textBase + UInt64.ofNat addN_offLoop4 } := by
        rw [byteRun_add, hrunEntry]; simp [bind, Except.bind, ByteEval.run, hstepJz4, hne]
      obtain ⟨fuelL, stT, dst1, cf1, hrunL, hripT, hsz1, _, hnat1, hmD1, hwD1, hmA1, hmB1,
              hrdi1, hrsi1, hrdx1, hr81, hrsp1, hcs1, hcf1, hoth1⟩ :=
        run_addN_loop4 textBase dstPtr aPtr bPtr a b hszB hdisjA hdisjB (a.size / 4) 0 dst false
          { stE with rip := textBase + UInt64.ofNat addN_offLoop4 }
          (by omega) (by omega) hszD rfl hmD hwD hmA hmB
          (by simp [stE, readReg_setReg, hrdi])
          (by simp [stE, readReg_setReg, hrsi])
          (by simp [stE, readReg_setReg, hrdx])
          (by simp [stE, readReg_setReg])
          hcfE
      have hcsE : CalleeSavedPreserved st0.core stE.core := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stE, readReg_setReg]
      refine ⟨addN_entry.length + 1 + fuelL, stT, dst1, cf1,
        by rw [byteRun_add, hrun1]; exact hrunL, hripT, hsz1, by simpa using hnat1,
        hmD1, hwD1, hmA1, hmB1, by simpa using hrdi1, by simpa using hrsi1, by simpa using hrdx1,
        by rw [hr81]; simp [stE, readReg_setReg],
        by rw [hrsp1]; simp [stE, readReg_setReg],
        calleeSaved_trans hcsE hcs1,
        hcf1, fun r hr => hoth1 (st0.core.readReg .rsp) r hrspDisj hrspAl hrspNo hr⟩
  obtain ⟨fuel2, stT, dst1, cf1, hrun2, hripT, hsz1, hnat1, hmD1, hwD1, hmA1, hmB1,
          hrdi1, hrsi1, hrdx1, hr81, hrsp1, hcs1, hcf1, hret1⟩ := hphase2
  -- Phase 3: TailCheck (`lea r8, [r8+1]; dec r8`) + `jzSkip1` + optional `tail1`
  have hpreTC : (rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4])).length = addN_offTailC := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append, addN_len_jz4, addN_len_jnz4]; rfl
  have hbytesTC : ixmp_add_n_bytes =
      ⟨(rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4]) ++
        Encode.encodeRowsList addN_tailCheck ++
        rowsBytes ([addN_jzSkip1] ++ addN_tail1Body ++ [addN_jnz1] ++ addN_done ++ [addN_retRow])).toArray⟩ := by
    unfold ixmp_add_n_bytes ixmp_add_n_rows
    simp only [rowsBytes_append, List.append_assoc]; rfl
  let stTC : ByteEval.State :=
    { core := (stT.core.setReg .r8 (UInt64.ofNat (a.size % 4) + 1)).setReg .r8 (UInt64.ofNat (a.size % 4))
      rip := textBase + UInt64.ofNat (addN_offTailC + (rowsBytes addN_tailCheck).length)
      flags := {
        carry := some cf1
        zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat (a.size % 4) + 1) 1).zero
        sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat (a.size % 4) + 1) 1).sign
        overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat (a.size % 4) + 1) 1).overflow } }
  have hrunTC : ByteEval.run ixmp_add_n_bytes textBase addN_tailCheck.length stT = .ok stTC := by
    rw [hbytesTC]
    have hv : ∀ p ∈ addN_tailCheck, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
      fun p hp => rowsValid_mem addN_rows_valid p (by simp [ixmp_add_n_rows, hp])
    have hl : ∀ p ∈ addN_tailCheck, ∀ s s',
        ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
        s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
      fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp addN_tailC_lin p hp) hx
    have hbdTC : (rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4])).length +
        (Encode.encodeRowsList addN_tailCheck).length < 2 ^ 64 := by
      rw [hpreTC]; change addN_offTailC + (rowsBytes addN_tailCheck).length < 2 ^ 64
      have := addN_len_tailC_lt; omega
    rw [byteRun_seq _ _ addN_tailCheck hv hl textBase stT (by rw [hpreTC]; exact hripT) hbdTC]
    have hseqTC : ∃ ripTC, execScalarSeq addN_tailCheck stT = .ok { stTC with rip := ripTC } := by
      refine ⟨?_, ?_⟩; rotate_left
      unfold addN_tailCheck
      step_seq exec_lea64 .r8 _ _ _
      have h1 : (Asm.mBase .r8 1).eval stT.core = UInt64.ofNat (a.size % 4) + 1 := by
        rw [mBase_eval, hr81]; rfl
      rw [h1]
      step_seq exec_dec64 .r8 _ _
      have h2 : (stT.core.setReg .r8 (UInt64.ofNat (a.size % 4) + 1)).readReg .r8 = UInt64.ofNat (a.size % 4) + 1 := by
        simp [readReg_setReg]
      rw [h2, hcf1, show UInt64.ofNat (a.size % 4) + 1 - 1 = UInt64.ofNat (a.size % 4) by simp]
      exact execScalarSeq_nil _
    obtain ⟨ripTC, hseqTC⟩ := hseqTC
    have hripTC := execScalarSeq_rip addN_tailCheck (fun p hp => List.all_eq_true.mp addN_tailC_lin p hp) stT _ hseqTC
    dsimp only at hripTC
    rw [hripT, rip_add_step _ _ _ (by have := addN_len_tailC_lt; omega)] at hripTC
    rw [hseqTC, hripTC]
  have hzfTC : stTC.flags.zero = some (UInt64.ofNat (a.size % 4) == 0) := by
    change (ByteEval.aluFlags .sub .w64 (UInt64.ofNat (a.size % 4) + 1) 1).zero = _
    rw [aluFlags_sub_w64_zero]; simp
  have hbytesJz1 : ixmp_add_n_bytes =
      ⟨(rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4] ++ addN_tailCheck) ++
        Encode.encodeList addN_jzSkip1.1 addN_jzSkip1.2 ++
        rowsBytes (addN_tail1Body ++ [addN_jnz1] ++ addN_done ++ [addN_retRow])).toArray⟩ := by
    simp only [ixmp_add_n_bytes, ixmp_add_n_rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hpreJz1 : (rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4] ++
      addN_tailCheck)).length = addN_offTailC + (rowsBytes addN_tailCheck).length := by
    rw [rowsBytes_append, List.length_append, hpreTC]
  have hvJz1 : addN_jzSkip1.1 ∈ Op.rows ∧ addN_jzSkip1.1.argsOk addN_jzSkip1.2 = true :=
    rowsValid_mem addN_rows_valid addN_jzSkip1 (by simp [ixmp_add_n_rows])
  have hstepJz1 : ByteEval.step ixmp_add_n_bytes textBase stTC =
      .ok { stTC with rip := if UInt64.ofNat (a.size % 4) == 0
        then textBase + UInt64.ofNat addN_offDone
        else textBase + UInt64.ofNat addN_offTail1 } := by
    rw [hbytesJz1, byteStep_at _ _ hvJz1.1 hvJz1.2 textBase stTC (by rw [hpreJz1])
        (by rw [hpreJz1]; have := addN_len_tailC_lt; omega)]
    rw [addN_len_jz1]; dsimp only [addN_jzSkip1]
    rw [exec_jcc_eq _ _ 6 stTC hzfTC]
    have hfall : stTC.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat addN_offTail1 := by
      change textBase + UInt64.ofNat (addN_offTailC + (rowsBytes addN_tailCheck).length) + UInt64.ofNat 6 = _
      rw [rip_add_step _ _ _ (by have := addN_len_tailC_lt; omega)]; rfl
    have htake : stTC.rip + UInt64.ofNat 6 + rel32Disp addN_offTail1 addN_offDone =
        textBase + UInt64.ofNat addN_offDone := by
      rw [hfall, rip_add_rel32_lt _ _ _ hbnds.2.2.2.1 hbnds.2.2.2.2.2.1]
    rw [htake, hfall]
  have hcsTC : CalleeSavedPreserved stT.core stTC.core := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stTC, readReg_setReg]
  -- Phase 3 -> Reach `addN_offDone`
  have hphase3 : ∃ (fuel3 : Nat) (stD : ByteEval.State) (dst2 : Array UInt64) (cf2 : Bool),
      ByteEval.run ixmp_add_n_bytes textBase fuel3 st0 = .ok stD ∧
      stD.rip = textBase + UInt64.ofNat addN_offDone ∧
      dst2.size = a.size ∧
      natOfWindow dst2 0 a.size + (if cf2 then 1 else 0) * (2 ^ 64) ^ a.size =
        natOfWindow a 0 a.size + natOfWindow b 0 a.size ∧
      MemArrayP stD.core.memory dstPtr dst2 PrD ∧
      MemArray stD.core.memory aPtr a ∧
      MemArray stD.core.memory bPtr b ∧
      stD.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stD.core ∧
      stD.flags.carry = some cf2 ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stD.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
    by_cases hr : a.size % 4 = 0
    · have hrun : ByteEval.run ixmp_add_n_bytes textBase (fuel2 + addN_tailCheck.length + 1) st0 =
          .ok { stTC with rip := textBase + UInt64.ofNat addN_offDone } := by
        rw [byteRun_add, byteRun_add, hrun2]
        simp [bind, Except.bind, hrunTC, ByteEval.run, hstepJz1, hr]
      have hnEq : 4 * (a.size / 4) = a.size := by omega
      rw [hnEq] at hnat1
      refine ⟨fuel2 + addN_tailCheck.length + 1, _, dst1, cf1, hrun, rfl, hsz1, hnat1,
        hmD1, hmA1, hmB1,
        by rw [← hrsp1]; simp [stTC, readReg_setReg],
        calleeSaved_trans hcs1 hcsTC, rfl, hret1⟩
    · have hne := u64_ofNat_ne_zero (show 0 < a.size % 4 by omega) (by omega)
      have hrunPre : ByteEval.run ixmp_add_n_bytes textBase (fuel2 + addN_tailCheck.length + 1) st0 =
          .ok { stTC with rip := textBase + UInt64.ofNat addN_offTail1 } := by
        rw [byteRun_add, byteRun_add, hrun2]
        simp [bind, Except.bind, hrunTC, ByteEval.run, hstepJz1, hne]
      obtain ⟨fuelT, stD, dst2, cf2, hrunT, hripD, hsz2, hfr2, hnat2, hmD2, _, hmA2, hmB2,
              hrsp2, hcs2, hcf2, hoth2⟩ :=
        run_addN_tail1 textBase dstPtr aPtr bPtr a b hszB hdisjA hdisjB (a.size % 4) (4 * (a.size / 4)) dst1 cf1
          { stTC with rip := textBase + UInt64.ofNat addN_offTail1 }
          (by omega) (by omega) hsz1 rfl hmD1 hwD1 hmA1 hmB1
          (by simp [stTC, readReg_setReg, hrdi1])
          (by simp [stTC, readReg_setReg, hrsi1])
          (by simp [stTC, readReg_setReg, hrdx1])
          (by simp [stTC, readReg_setReg])
          rfl
      have hnEq : 4 * (a.size / 4) + a.size % 4 = a.size := by omega
      have hnatAll : natOfWindow dst2 0 a.size + (if cf2 then 1 else 0) * (2 ^ 64) ^ a.size =
          natOfWindow a 0 a.size + natOfWindow b 0 a.size := by
        rw [← hnEq, natOfWindow_split dst2 0 (4 * (a.size / 4)) (a.size % 4),
            natOfWindow_split a 0 (4 * (a.size / 4)) (a.size % 4),
            natOfWindow_split b 0 (4 * (a.size / 4)) (a.size % 4), Nat.pow_add]
        simp only [Nat.zero_add]
        have hlow : natOfWindow dst2 0 (4 * (a.size / 4)) = natOfWindow dst1 0 (4 * (a.size / 4)) :=
          natOfWindow_congr dst2 dst1 0 (4 * (a.size / 4)) (fun k _ hk2 => hfr2 k (Or.inl (by omega)))
        rw [hlow]
        have hmul := congrArg ((2 ^ 64) ^ (4 * (a.size / 4)) * ·) hnat2
        simp only [Nat.mul_add] at hmul
        have hc1 : (2 ^ 64) ^ (4 * (a.size / 4)) * ((if cf2 then 1 else 0) * (2 ^ 64) ^ (a.size % 4)) =
            (if cf2 then 1 else 0) * ((2 ^ 64) ^ (4 * (a.size / 4)) * (2 ^ 64) ^ (a.size % 4)) := Nat.mul_left_comm ..
        have hc2 : (2 ^ 64) ^ (4 * (a.size / 4)) * (if cf1 then 1 else 0) =
            (if cf1 then 1 else 0) * (2 ^ 64) ^ (4 * (a.size / 4)) := Nat.mul_comm ..
        omega
      refine ⟨fuel2 + addN_tailCheck.length + 1 + fuelT, stD, dst2, cf2,
        by rw [byteRun_add, hrunPre]; exact hrunT, hripD, hsz2, hnatAll,
        hmD2, hmA2, hmB2,
        by rw [hrsp2]; simp [stTC, readReg_setReg, hrsp1],
        calleeSaved_trans (calleeSaved_trans hcs1 hcsTC) hcs2,
        hcf2, fun r hr => hoth2 (st0.core.readReg .rsp) r hrspDisj hrspAl hrspNo (hret1 r hr)⟩
  obtain ⟨fuel3, stD, dst2, cf2, hrun3, hripD, hsz2, hnatAll, hmD2, hmA2, hmB2,
          hrspD, hcsD, hcfD, hretD⟩ := hphase3
  -- Phase 4: `done` (`mov eax, 0; adc rax, 0`) + `ret`
  have hpreDone : (rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4] ++
      addN_tailCheck ++ [addN_jzSkip1] ++ addN_tail1Body ++ [addN_jnz1])).length = addN_offDone := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append,
      addN_len_jz4, addN_len_jnz4, addN_len_jz1, addN_len_jnz1]; rfl
  have hbytesDone : ixmp_add_n_bytes =
      ⟨(rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4] ++
          addN_tailCheck ++ [addN_jzSkip1] ++ addN_tail1Body ++ [addN_jnz1]) ++
        Encode.encodeRowsList addN_done ++ rowsBytes [addN_retRow]).toArray⟩ := by
    unfold ixmp_add_n_bytes ixmp_add_n_rows
    simp only [rowsBytes_append, List.append_assoc]; rfl
  let stR : ByteEval.State :=
    { core := (stD.core.setReg .rax 0).setReg .rax (0 + 0 + if cf2 then 1 else 0)
      rip := textBase + UInt64.ofNat addN_offRet
      flags := ByteEval.adcFlags .w64 0 0 cf2 }
  have hrunDone : ByteEval.run ixmp_add_n_bytes textBase addN_done.length stD = .ok stR := by
    rw [hbytesDone]
    have hv : ∀ p ∈ addN_done, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
      fun p hp => rowsValid_mem addN_rows_valid p (by simp [ixmp_add_n_rows, hp])
    have hl : ∀ p ∈ addN_done, ∀ s s',
        ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
        s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
      fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp addN_done_lin p hp) hx
    have hbdD : (rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4] ++
        addN_tailCheck ++ [addN_jzSkip1] ++ addN_tail1Body ++ [addN_jnz1])).length +
        (Encode.encodeRowsList addN_done).length < 2 ^ 64 := by
      rw [hpreDone]; change addN_offDone + (rowsBytes addN_done).length < 2 ^ 64
      have := addN_len_done_lt; omega
    rw [byteRun_seq _ _ addN_done hv hl textBase stD (by rw [hpreDone]; exact hripD) hbdD]
    have hseqD : ∃ ripD, execScalarSeq addN_done stD = .ok { stR with rip := ripD } := by
      refine ⟨?_, ?_⟩; rotate_left
      unfold addN_done
      step_seq exec_movImm32 .rax 0 _ _
      rw [show (0 : UInt32).toUInt64 = 0 from rfl]
      step_seq exec_adcImm8 .rax 0 cf2 _ _ hcfD
      have hrax0 : (stD.core.setReg .rax 0).readReg .rax = 0 := by simp [readReg_setReg]
      rw [hrax0]
      exact execScalarSeq_nil _
    obtain ⟨ripD, hseqD⟩ := hseqD
    have hripDR := execScalarSeq_rip addN_done (fun p hp => List.all_eq_true.mp addN_done_lin p hp) stD _ hseqD
    dsimp only at hripDR
    rw [hripD, rip_add_step _ _ _ (by have := addN_len_done_lt; omega)] at hripDR
    have hripDR' : ripD = stR.rip := by unfold stR addN_offRet rowsBytes; exact hripDR
    rw [hseqD, hripDR']
  have hrunPre : ByteEval.run ixmp_add_n_bytes textBase (fuel3 + addN_done.length) st0 = .ok stR := by
    rw [byteRun_add, hrun3]; simp only [Except.bind, hrunDone]
  have hraxR : (stR.core.readReg .rax).toNat = if cf2 then 1 else 0 := by
    simp only [stR, readReg_setReg]; cases cf2 <;> rfl
  have hcsR : CalleeSavedPreserved stD.core stR.core := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stR, readReg_setReg]
  refine ⟨fuel3 + addN_done.length, stR, dst2, hrunPre, rfl,
    by simp [stR, readReg_setReg, hrspD],
    calleeSaved_trans hcsD hcsR,
    hsz2, by rw [hraxR]; cases cf2 <;> decide,
    by rw [hraxR]; exact hnatAll, hmD2, hmA2, hmB2, hretD⟩

/-- **Full Machine-Code Refinement Theorem for `ixmp_add_n` (over `X86.Spec.specRun`)**. -/
theorem ixmp_add_n_spec (textBase dstPtr aPtr bPtr retAddr : Word)
    (dst a b : Array UInt64) (st0 : ByteEval.State)
    (hszD : dst.size = a.size) (hszB : b.size = a.size)
    (hdisjA : DisjointRanges dstPtr a.size aPtr a.size)
    (hdisjB : DisjointRanges dstPtr a.size bPtr a.size)
    (hrip0 : st0.rip = textBase)
    (hmD : MemArray st0.core.memory dstPtr dst) (hwD : MemWritable st0.core.memory dstPtr a.size)
    (hmA : MemArray st0.core.memory aPtr a) (hmB : MemArray st0.core.memory bPtr b)
    (hrdi : st0.core.readReg .rdi = dstPtr) (hrsi : st0.core.readReg .rsi = aPtr)
    (hrdx : st0.core.readReg .rdx = bPtr) (hrcx : st0.core.readReg .rcx = UInt64.ofNat a.size)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : dstPtr.toNat + 8 * a.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ dstPtr.toNat)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State) (dst' : Array UInt64),
      Spec.specRun ixmp_add_n_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      dst'.size = a.size ∧
      (stF.core.readReg .rax).toNat ≤ 1 ∧
      natOfWindow dst' 0 a.size + (stF.core.readReg .rax).toNat * (2 ^ 64) ^ a.size =
        natOfWindow a 0 a.size + natOfWindow b 0 a.size ∧
      MemArray stF.core.memory dstPtr dst' ∧
      MemArray stF.core.memory aPtr a ∧
      MemArray stF.core.memory bPtr b := by
  have hbnds := addN_off_bounds
  obtain ⟨fuelB, stR, dst', hrunB, hripR, hrspR, hcsR, hsz', hraxLe, hnat, hmD', hmA', hmB', hretPres⟩ :=
    ixmp_add_n_body textBase dstPtr aPtr bPtr dst a b st0 hszD hszB hdisjA hdisjB hrip0
      hmD.toP hwD hmA hmB hrdi hrsi hrdx hrcx hrspAl hrspNo hrspDisj
  have hpreRet : (rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4] ++
      addN_tailCheck ++ [addN_jzSkip1] ++ addN_tail1Body ++ [addN_jnz1] ++ addN_done)).length = addN_offRet := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append,
      addN_len_jz4, addN_len_jnz4, addN_len_jz1, addN_len_jnz1]; rfl
  have hbytesRet : ixmp_add_n_bytes =
      ⟨(rowsBytes (addN_entry ++ [addN_jzSkip4] ++ addN_loop4Body ++ [addN_jnz4] ++
          addN_tailCheck ++ [addN_jzSkip1] ++ addN_tail1Body ++ [addN_jnz1] ++ addN_done) ++
        Encode.encodeList addN_retRow.1 addN_retRow.2 ++ []).toArray⟩ := by
    simp only [ixmp_add_n_bytes, ixmp_add_n_rows, rowsBytes_append, rowsBytes_singleton, List.append_nil, List.append_assoc]
  have hvRet : addN_retRow.1 ∈ Op.rows ∧ addN_retRow.1.argsOk addN_retRow.2 = true :=
    rowsValid_mem addN_rows_valid addN_retRow (by simp [ixmp_add_n_rows])
  have hstepRet : ByteEval.step ixmp_add_n_bytes textBase stR =
      .ok { stR with core := stR.core.setReg .rsp (stR.core.readReg .rsp + 8), rip := retAddr } := by
    rw [hbytesRet, byteStep_at _ [] hvRet.1 hvRet.2 textBase stR (by rw [hpreRet]; exact hripR)
        (by rw [hpreRet]; omega)]
    dsimp only [addN_retRow]
    exact exec_ret retAddr _ stR (by rw [hrspR]; exact hretPres retAddr hret)
  let stF : ByteEval.State := { stR with core := stR.core.setReg .rsp (stR.core.readReg .rsp + 8), rip := retAddr }
  have hrunAll : ByteEval.run ixmp_add_n_bytes textBase (fuelB + 1) st0 = .ok stF := by
    rw [byteRun_add, hrunB]; simp [bind, Except.bind, ByteEval.run, hstepRet, stF]
  have hcsF : CalleeSavedPreserved stR.core stF.core := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stF, readReg_setReg]
  refine ⟨fuelB + 1, stF, dst', specRun_of_byteRun hrunAll, rfl,
    by simp [stF, readReg_setReg, hrspR], calleeSaved_trans hcsR hcsF, hsz',
    by simpa [stF, readReg_setReg] using hraxLe, by simpa [stF, readReg_setReg] using hnat,
    hmD'.toMemArray, hmA', hmB'⟩

/-- **Direct Bit-Exact Refinement of `IxMP.Mpn.addW`**. -/
theorem ixmp_add_n_refines_addW (w dst' : Array UInt64) (d a b n : Nat) (carryOut : UInt64)
    (hd : d + n < w.size) (ha : a + n ≤ w.size) (hb : b + n ≤ w.size)
    (hda : d ≤ a ∨ a + n ≤ d) (hdb : d ≤ b ∨ b + n ≤ d)
    (hsz : dst'.size = w.size)
    (hframe : ∀ k, k < d ∨ d + n < k → limbAt dst' k = limbAt w k)
    (hcarry : limbAt dst' (d + n) = carryOut)
    (hval : natOfWindow dst' d n + carryOut.toNat * (2 ^ 64) ^ n =
      natOfWindow w a n + natOfWindow w b n) :
    dst' = IxMP.Mpn.addW w d a b (a + n) 0 := by
  have hspec := IxMP.Mpn.addW_spec n w d a b (a + n) 0 rfl (by decide) hd ha hb hda hdb
  obtain ⟨hszW, hfrW, _, hvalW⟩ := hspec
  apply array_eq_of_natOfWindow_eq (hsz.trans hszW.symm) d (n + 1) (by omega)
  · intro k hk
    rw [hframe k (by omega), hfrW k (by omega)]
  · rw [natOfWindow_split dst' d n 1, natOfWindow_split (addW w d a b (a + n) 0) d n 1]
    have h1 : natOfWindow dst' (d + n) 1 = carryOut.toNat := by
      rw [natOfWindow_succ, natOfWindow_zero, hcarry]; omega
    have h2 : natOfWindow (addW w d a b (a + n) 0) (d + n) 1 =
        (limbAt (addW w d a b (a + n) 0) (d + n)).toNat := by
      rw [natOfWindow_succ, natOfWindow_zero]; omega
    rw [h1, h2, Nat.mul_comm ((2 ^ 64) ^ n) carryOut.toNat, hval]
    rw [UInt64.toNat_zero, Nat.add_zero] at hvalW
    rw [← hvalW, Nat.mul_comm]

/-! ## 2. Certified `ixmp_sub_n` (`--isa modern`, 4×-Unrolled `sbb` Loop) -/

/-- `ixmp_sub_n(rdi = dst, rsi = a, rdx = b, rcx = n) -> rax = borrow_out ∈ {0, 1}`. -/
def subN_entry : List (Op × List Arg) := addN_entry

def subN_loop4Body : List (Op × List Arg) := [
  ({ mn := .mov, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rsi 0)]),
  ({ mn := .mov, w := .w64, form := .RM }, [.reg .r9,  .mem (Asm.mBase .rsi 8)]),
  ({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .rsi 16)]),
  ({ mn := .mov, w := .w64, form := .RM }, [.reg .r11, .mem (Asm.mBase .rsi 24)]),
  ({ mn := .sbb, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rdx 0)]),
  ({ mn := .sbb, w := .w64, form := .RM }, [.reg .r9,  .mem (Asm.mBase .rdx 8)]),
  ({ mn := .sbb, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .rdx 16)]),
  ({ mn := .sbb, w := .w64, form := .RM }, [.reg .r11, .mem (Asm.mBase .rdx 24)]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0),  .reg .rax]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 8),  .reg .r9]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 16), .reg .r10]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 24), .reg .r11]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rsi, .mem (Asm.mBase .rsi 32)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .rdx 32)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 32)]),
  (Op.decM .w64, [.reg .rcx])
]

def subN_tailCheck : List (Op × List Arg) := addN_tailCheck

def subN_tail1Body : List (Op × List Arg) := [
  ({ mn := .mov, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rsi 0)]),
  ({ mn := .sbb, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rdx 0)]),
  ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0), .reg .rax]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rsi, .mem (Asm.mBase .rsi 8)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .rdx 8)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 8)]),
  (Op.decM .w64, [.reg .r8])
]

/-- `mov eax, 0; adc rax, 0` reads `CF` (the final `sbb` borrow) directly into `rax ∈ {0, 1}`. -/
def subN_done : List (Op × List Arg) := addN_done

def subN_offLoop4 : Nat := (rowsBytes subN_entry).length + 6
def subN_offJnz4  : Nat := subN_offLoop4 + (rowsBytes subN_loop4Body).length
def subN_offTailC : Nat := subN_offJnz4 + 6
def subN_offTail1 : Nat := subN_offTailC + (rowsBytes subN_tailCheck).length + 6
def subN_offJnz1  : Nat := subN_offTail1 + (rowsBytes subN_tail1Body).length
def subN_offDone  : Nat := subN_offJnz1 + 6
def subN_offRet   : Nat := subN_offDone + (rowsBytes subN_done).length

def subN_jzSkip4 : Op × List Arg := (Op.jccRel32 .eq, [.imm (rel32Disp subN_offLoop4 subN_offTailC)])
def subN_jnz4    : Op × List Arg := (Op.jccRel32 .ne, [.imm (rel32Disp subN_offTailC subN_offLoop4)])
def subN_jzSkip1 : Op × List Arg := (Op.jccRel32 .eq, [.imm (rel32Disp subN_offTail1 subN_offDone)])
def subN_jnz1    : Op × List Arg := (Op.jccRel32 .ne, [.imm (rel32Disp subN_offDone subN_offTail1)])
def subN_retRow  : Op × List Arg := (Op.retZO, [])

def ixmp_sub_n_rows : List (Op × List Arg) :=
  subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4] ++
  subN_tailCheck ++ [subN_jzSkip1] ++ subN_tail1Body ++ [subN_jnz1] ++
  subN_done ++ [subN_retRow]

def ixmp_sub_n_bytes : ByteArray :=
  ⟨(rowsBytes ixmp_sub_n_rows).toArray⟩

private theorem subN_rows_valid : rowsValid ixmp_sub_n_rows = true := by decide +kernel
private theorem subN_entry_lin : subN_entry.all (fun p => isLinearOp p.1) = true := by decide
private theorem subN_loop4_lin : subN_loop4Body.all (fun p => isLinearOp p.1) = true := by decide
private theorem subN_tailC_lin : subN_tailCheck.all (fun p => isLinearOp p.1) = true := by decide
private theorem subN_tail1_lin : subN_tail1Body.all (fun p => isLinearOp p.1) = true := by decide
private theorem subN_done_lin  : subN_done.all (fun p => isLinearOp p.1) = true := by decide

private theorem subN_len_jz4  : (Encode.encodeList subN_jzSkip4.1 subN_jzSkip4.2).length = 6 := by decide
private theorem subN_len_jnz4 : (Encode.encodeList subN_jnz4.1 subN_jnz4.2).length = 6 := by decide
private theorem subN_len_jz1  : (Encode.encodeList subN_jzSkip1.1 subN_jzSkip1.2).length = 6 := by decide
private theorem subN_len_jnz1 : (Encode.encodeList subN_jnz1.1 subN_jnz1.2).length = 6 := by decide
private theorem subN_len_entry_lt : (rowsBytes subN_entry).length < 1000 := by decide
private theorem subN_len_loop4_lt : (rowsBytes subN_loop4Body).length < 1000 := by decide
private theorem subN_len_tailC_lt : (rowsBytes subN_tailCheck).length < 1000 := by decide
private theorem subN_len_tail1_lt : (rowsBytes subN_tail1Body).length < 1000 := by decide
private theorem subN_len_done_lt  : (rowsBytes subN_done).length < 1000 := by decide

private theorem subN_off_bounds :
    subN_offLoop4 < 2 ^ 31 ∧ subN_offJnz4 < 2 ^ 31 ∧ subN_offTailC < 2 ^ 31 ∧
    subN_offTail1 < 2 ^ 31 ∧ subN_offJnz1 < 2 ^ 31 ∧ subN_offDone < 2 ^ 31 ∧
    subN_offRet < 2 ^ 31 := by
  unfold subN_offRet subN_offDone subN_offJnz1 subN_offTail1 subN_offTailC subN_offJnz4 subN_offLoop4
  have := subN_len_entry_lt; have := subN_len_loop4_lt; have := subN_len_tailC_lt
  have := subN_len_tail1_lt; have := subN_len_done_lt
  omega

/-- Straight-line effect of one 4-limb iteration `subN_loop4Body`. -/
private theorem exec_subN_loop4Body
    (dstPtr aPtr bPtr : Word) (dst a b : Array UInt64) (i cnt : Nat) (cf : Bool)
    {PrD : Nat → Prop}
    (hsz : dst.size = a.size ∧ b.size = a.size) (hi : i + 4 ≤ a.size) (hcnt : 1 ≤ cnt)
    (hdisjA : DisjointRanges dstPtr a.size aPtr a.size)
    (hdisjB : DisjointRanges dstPtr a.size bPtr a.size)
    (st : ByteEval.State)
    (hmD : MemArrayP st.core.memory dstPtr dst PrD) (hwD : MemWritable st.core.memory dstPtr a.size)
    (hmA : MemArray st.core.memory aPtr a) (hmB : MemArray st.core.memory bPtr b)
    (hrdi : st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i))
    (hrsi : st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i))
    (hrdx : st.core.readReg .rdx = bPtr + UInt64.ofNat (8 * i))
    (hrcx : st.core.readReg .rcx = UInt64.ofNat cnt)
    (hcf : st.flags.carry = some cf) :
    ∃ (st' : ByteEval.State) (dst' : Array UInt64) (cf' : Bool),
      execScalarSeq subN_loop4Body st = .ok st' ∧
      st'.rip = st.rip + UInt64.ofNat (rowsBytes subN_loop4Body).length ∧
      dst'.size = dst.size ∧
      (∀ k, k < i ∨ i + 4 ≤ k → limbAt dst' k = limbAt dst k) ∧
      natOfWindow dst' i 4 + natOfWindow b i 4 + (if cf then 1 else 0) =
        natOfWindow a i 4 + (if cf' then 1 else 0) * (2 ^ 64) ^ 4 ∧
      MemArrayP st'.core.memory dstPtr dst' PrD ∧
      MemWritable st'.core.memory dstPtr a.size ∧
      MemArray st'.core.memory aPtr a ∧
      MemArray st'.core.memory bPtr b ∧
      st'.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (i + 4)) ∧
      st'.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (i + 4)) ∧
      st'.core.readReg .rdx = bPtr + UInt64.ofNat (8 * (i + 4)) ∧
      st'.core.readReg .rcx = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .r8 = st.core.readReg .r8 ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      CalleeSavedPreserved st.core st'.core ∧
      st'.flags.carry = some cf' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      (∀ addr v, (dstPtr.toNat + 8 * a.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hnoD := hmD.noWrap; rw [hsz.1] at hnoD
  have hnoA := hmA.noWrap
  have hnoB := hmB.noWrap; rw [hsz.2] at hnoB
  let a0 := a[i]'(by omega); let a1 := a[i+1]'(by omega)
  let a2 := a[i+2]'(by omega); let a3 := a[i+3]'(by omega)
  let b0 := b[i]'(by omega); let b1 := b[i+1]'(by omega)
  let b2 := b[i+2]'(by omega); let b3 := b[i+3]'(by omega)
  let s0 := a0 - b0 - (if cf then 1 else 0)
  let cf1 := decide (a0.toNat < b0.toNat + (if cf then 1 else 0))
  let s1 := a1 - b1 - (if cf1 then 1 else 0)
  let cf2 := decide (a1.toNat < b1.toNat + (if cf1 then 1 else 0))
  let s2 := a2 - b2 - (if cf2 then 1 else 0)
  let cf3 := decide (a2.toNat < b2.toNat + (if cf2 then 1 else 0))
  let s3 := a3 - b3 - (if cf3 then 1 else 0)
  let cf4 := decide (a3.toNat < b3.toNat + (if cf3 then 1 else 0))
  have hrA0 : st.core.memory.read64? ((Asm.mBase .rsi 0).eval st.core) = .ok a0 := by
    rw [mBase_eval, hrsi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
    exact read64?_of_memArray hmA (by omega)
  have hrA1 : st.core.memory.read64? ((Asm.mBase .rsi 8).eval (st.core.setReg .rax a0)) = .ok a1 := by
    rw [mBase_eval]; simp [readReg_setReg]; rw [hrsi,
        show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb aPtr i 1 (by omega)]
    exact read64?_of_memArray hmA (by omega)
  have hrA2 : st.core.memory.read64? ((Asm.mBase .rsi 16).eval ((st.core.setReg .rax a0).setReg .r9 a1)) = .ok a2 := by
    rw [mBase_eval]; simp [readReg_setReg]; rw [hrsi,
        show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb aPtr i 2 (by omega)]
    exact read64?_of_memArray hmA (by omega)
  have hrA3 : st.core.memory.read64? ((Asm.mBase .rsi 24).eval (((st.core.setReg .rax a0).setReg .r9 a1).setReg .r10 a2)) = .ok a3 := by
    rw [mBase_eval]; simp [readReg_setReg]; rw [hrsi,
        show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb aPtr i 3 (by omega)]
    exact read64?_of_memArray hmA (by omega)
  let c4 := ((((st.core.setReg .rax a0).setReg .r9 a1).setReg .r10 a2).setReg .r11 a3)
  have hrB0 : c4.memory.read64? ((Asm.mBase .rdx 0).eval c4) = .ok b0 := by
    rw [mBase_eval]; simp [c4, readReg_setReg]; rw [hrdx,
        show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
    exact read64?_of_memArray hmB (by omega)
  have hrB1 : (c4.setReg .rax s0).memory.read64? ((Asm.mBase .rdx 8).eval (c4.setReg .rax s0)) = .ok b1 := by
    rw [mBase_eval]; simp [c4, readReg_setReg]; rw [hrdx,
        show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr i 1 (by omega)]
    exact read64?_of_memArray hmB (by omega)
  have hrB2 : ((c4.setReg .rax s0).setReg .r9 s1).memory.read64? ((Asm.mBase .rdx 16).eval ((c4.setReg .rax s0).setReg .r9 s1)) = .ok b2 := by
    rw [mBase_eval]; simp [c4, readReg_setReg]; rw [hrdx,
        show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb bPtr i 2 (by omega)]
    exact read64?_of_memArray hmB (by omega)
  have hrB3 : (((c4.setReg .rax s0).setReg .r9 s1).setReg .r10 s2).memory.read64? ((Asm.mBase .rdx 24).eval (((c4.setReg .rax s0).setReg .r9 s1).setReg .r10 s2)) = .ok b3 := by
    rw [mBase_eval]; simp [c4, readReg_setReg]; rw [hrdx,
        show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb bPtr i 3 (by omega)]
    exact read64?_of_memArray hmB (by omega)
  let c8 := (((c4.setReg .rax s0).setReg .r9 s1).setReg .r10 s2).setReg .r11 s3
  let m1 := st.core.memory.write64 (dstPtr + UInt64.ofNat (8 * i)) s0
  let m2 := m1.write64 (dstPtr + UInt64.ofNat (8 * (i + 1))) s1
  let m3 := m2.write64 (dstPtr + UInt64.ofNat (8 * (i + 2))) s2
  let m4 := m3.write64 (dstPtr + UInt64.ofNat (8 * (i + 3))) s3
  have hw0 : c8.memory.write64? ((Asm.mBase .rdi 0).eval c8) (c8.readReg .rax) = .ok m1 := by
    rw [mBase_eval]; simp [c8, c4, readReg_setReg]; rw [hrdi,
        show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
    exact write64?_of_writable hnoD hwD (by omega)
  have hw1 : m1.write64? ((Asm.mBase .rdi 8).eval { c8 with memory := m1 }) ({ c8 with memory := m1 }.readReg .r9) = .ok m2 := by
    rw [mBase_eval]; simp [c8, c4, readReg_withMem, readReg_setReg]; rw [hrdi,
        show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb dstPtr i 1 (by omega)]
    exact write64?_of_writable hnoD (memWritable_write64 hwD _ _) (by omega)
  have hw2 : m2.write64? ((Asm.mBase .rdi 16).eval { c8 with memory := m2 }) ({ c8 with memory := m2 }.readReg .r10) = .ok m3 := by
    rw [mBase_eval]; simp [c8, c4, readReg_withMem, readReg_setReg]; rw [hrdi,
        show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb dstPtr i 2 (by omega)]
    exact write64?_of_writable hnoD (memWritable_write64 (memWritable_write64 hwD _ _) _ _) (by omega)
  have hw3 : m3.write64? ((Asm.mBase .rdi 24).eval { c8 with memory := m3 }) ({ c8 with memory := m3 }.readReg .r11) = .ok m4 := by
    rw [mBase_eval]; simp [c8, c4, readReg_withMem, readReg_setReg]; rw [hrdi,
        show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb dstPtr i 3 (by omega)]
    exact write64?_of_writable hnoD (memWritable_write64 (memWritable_write64 (memWritable_write64 hwD _ _) _ _) _ _) (by omega)
  have hc4_rax : c4.readReg .rax = a0 := by simp [c4, readReg_setReg]
  have hc4_r9  : (c4.setReg .rax s0).readReg .r9 = a1 := by simp [c4, readReg_setReg]
  have hc4_r10 : ((c4.setReg .rax s0).setReg .r9 s1).readReg .r10 = a2 := by simp [c4, readReg_setReg]
  have hc4_r11 : (((c4.setReg .rax s0).setReg .r9 s1).setReg .r10 s2).readReg .r11 = a3 := by simp [c4, readReg_setReg]
  have hlea_rsi : (Asm.mBase .rsi 32).eval { c8 with memory := m4 } = aPtr + UInt64.ofNat (8 * (i + 4)) := by
    rw [mBase_eval, show ({ c8 with memory := m4 } : Core).readReg .rsi = st.core.readReg .rsi by
          simp [c8, c4, readReg_withMem, readReg_setReg], hrsi,
        show signExtend32 (32 : Int32).toUInt32 = UInt64.ofNat (8 * 4) from rfl, addr_add_limb aPtr i 4 (by omega)]
  have hlea_rdx : (Asm.mBase .rdx 32).eval ({ c8 with memory := m4 }.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))) = bPtr + UInt64.ofNat (8 * (i + 4)) := by
    rw [mBase_eval, show (({ c8 with memory := m4 } : Core).setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))).readReg .rdx = st.core.readReg .rdx by
          simp [c8, c4, readReg_withMem, readReg_setReg], hrdx,
        show signExtend32 (32 : Int32).toUInt32 = UInt64.ofNat (8 * 4) from rfl, addr_add_limb bPtr i 4 (by omega)]
  have hlea_rdi : (Asm.mBase .rdi 32).eval (({ c8 with memory := m4 }.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))).setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 4)))) = dstPtr + UInt64.ofNat (8 * (i + 4)) := by
    rw [mBase_eval, show ((({ c8 with memory := m4 } : Core).setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))).setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 4)))).readReg .rdi = st.core.readReg .rdi by
          simp [c8, c4, readReg_withMem, readReg_setReg], hrdi,
        show signExtend32 (32 : Int32).toUInt32 = UInt64.ofNat (8 * 4) from rfl, addr_add_limb dstPtr i 4 (by omega)]
  have hrcx' : ((({ c8 with memory := m4 }.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4)))).setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 4)))).setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 4)))).readReg .rcx = UInt64.ofNat cnt := by
    simp [c8, c4, readReg_withMem, readReg_setReg]; exact hrcx
  have hseq : ∃ rip', execScalarSeq subN_loop4Body st =
      .ok { core := (((({ c8 with memory := m4 }
              |>.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 4))))
              |>.setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 4))))
              |>.setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 4))))
              |>.setReg .rcx (UInt64.ofNat cnt - 1))
            rip := rip'
            flags := {
              carry := some cf4
              zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero
              sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign
              overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    refine ⟨?_, ?_⟩; rotate_left
    unfold subN_loop4Body
    step_seq exec_load64 .rax _ a0 _ _ hrA0
    step_seq exec_load64 .r9  _ a1 _ _ hrA1
    step_seq exec_load64 .r10 _ a2 _ _ hrA2
    step_seq exec_load64 .r11 _ a3 _ _ hrA3
    step_seq exec_sbbRM .rax _ b0 cf _ _ hcf hrB0; rw [hc4_rax]
    step_seq exec_sbbRM .r9  _ b1 cf1 _ _ (sbbFlags_w64_carry a0 b0 cf) hrB1; rw [hc4_r9]
    step_seq exec_sbbRM .r10 _ b2 cf2 _ _ (sbbFlags_w64_carry a1 b1 cf1) hrB2; rw [hc4_r10]
    step_seq exec_sbbRM .r11 _ b3 cf3 _ _ (sbbFlags_w64_carry a2 b2 cf2) hrB3; rw [hc4_r11]
    step_seq exec_store64 _ .rax m1 _ _ hw0
    step_seq exec_store64 _ .r9  m2 _ _ hw1
    step_seq exec_store64 _ .r10 m3 _ _ hw2
    step_seq exec_store64 _ .r11 m4 _ _ hw3
    step_seq exec_lea64 .rsi _ _ _; rw [hlea_rsi]
    step_seq exec_lea64 .rdx _ _ _; rw [hlea_rdx]
    step_seq exec_lea64 .rdi _ _ _; rw [hlea_rdi]
    step_seq exec_dec64 .rcx _ _; rw [hrcx', sbbFlags_w64_carry]
    exact execScalarSeq_nil _
  obtain ⟨rip', hseq⟩ := hseq
  have hrip' : rip' = st.rip + UInt64.ofNat (rowsBytes subN_loop4Body).length :=
    execScalarSeq_rip subN_loop4Body (fun p hp => List.all_eq_true.mp subN_loop4_lin p hp) st _ hseq
  subst hrip'
  let d1 := dst.set i s0 (by omega)
  let d2 := d1.set (i + 1) s1 (by simp [d1]; omega)
  let d3 := d2.set (i + 2) s2 (by simp [d2, d1]; omega)
  let d4 := d3.set (i + 3) s3 (by simp [d3, d2, d1]; omega)
  have hstep0 := sbb_step_nat a0 b0 cf
  have hstep1 := sbb_step_nat a1 b1 cf1
  have hstep2 := sbb_step_nat a2 b2 cf2
  have hstep3 := sbb_step_nat a3 b3 cf3
  dsimp only at hstep0 hstep1 hstep2 hstep3
  have hnat4 : natOfWindow d4 i 4 + natOfWindow b i 4 + (if cf then 1 else 0) =
      natOfWindow a i 4 + (if cf4 then 1 else 0) * (2 ^ 64) ^ 4 := by
    have hd4sz : d4.size = dst.size := by simp [d4, d3, d2, d1]
    rw [natOfWindow_four d4 i (by omega), natOfWindow_four a i (by omega), natOfWindow_four b i (by omega)]
    have hg0 : d4[i]'(by omega) = s0 := by
      simp only [d4, d3, d2, d1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_self]
    have hg1 : d4[i + 1]'(by omega) = s1 := by
      simp only [d4, d3, d2, d1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_self]
    have hg2 : d4[i + 2]'(by omega) = s2 := by
      simp only [d4, d3, d2, d1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_self]
    have hg3 : d4[i + 3]'(by omega) = s3 := by
      simp only [d4, d3, d2, d1, Array.getElem_set_self]
    rw [hg0, hg1, hg2, hg3]
    have hpow4 : (2 ^ 64 : Nat) ^ 4 = 2 ^ 256 := by decide
    have h256 : (2 ^ 192 : Nat) * 2 ^ 64 = 2 ^ 256 := by decide
    have h192 : (2 ^ 128 : Nat) * 2 ^ 64 = 2 ^ 192 := by decide
    have h128 : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by decide
    rw [hpow4]
    have e0 : s0.toNat + b0.toNat + (if cf then 1 else 0) = a0.toNat + (if cf1 then 1 else 0) * 2 ^ 64 := hstep0
    have e1 : 2 ^ 64 * (s1.toNat + b1.toNat + (if cf1 then 1 else 0)) = 2 ^ 64 * (a1.toNat + (if cf2 then 1 else 0) * 2 ^ 64) := congrArg (2 ^ 64 * ·) hstep1
    have e2 : 2 ^ 128 * (s2.toNat + b2.toNat + (if cf2 then 1 else 0)) = 2 ^ 128 * (a2.toNat + (if cf3 then 1 else 0) * 2 ^ 64) := congrArg (2 ^ 128 * ·) hstep2
    have e3 : 2 ^ 192 * (s3.toNat + b3.toNat + (if cf3 then 1 else 0)) = 2 ^ 192 * (a3.toNat + (if cf4 then 1 else 0) * 2 ^ 64) := congrArg (2 ^ 192 * ·) hstep3
    simp only [Nat.mul_add] at e1 e2 e3
    have e1c : 2 ^ 64 * ((if cf2 then 1 else 0) * 2 ^ 64) = (if cf2 then 1 else 0) * 2 ^ 128 := by rw [Nat.mul_left_comm, h128]
    have e2c : 2 ^ 128 * ((if cf3 then 1 else 0) * 2 ^ 64) = (if cf3 then 1 else 0) * 2 ^ 192 := by rw [Nat.mul_left_comm, h192]
    have e3c : 2 ^ 192 * ((if cf4 then 1 else 0) * 2 ^ 64) = (if cf4 then 1 else 0) * 2 ^ 256 := by rw [Nat.mul_left_comm, h256]
    have e0c : 2 ^ 64 * (if cf1 then 1 else 0) = (if cf1 then 1 else 0) * 2 ^ 64 := Nat.mul_comm ..
    have e1d : 2 ^ 128 * (if cf2 then 1 else 0) = (if cf2 then 1 else 0) * 2 ^ 128 := Nat.mul_comm ..
    have e2d : 2 ^ 192 * (if cf3 then 1 else 0) = (if cf3 then 1 else 0) * 2 ^ 192 := Nat.mul_comm ..
    rw [e1c, e0c] at e1
    rw [e2c, e1d] at e2
    rw [e3c, e2d] at e3
    dsimp only [a0, a1, a2, a3, b0, b1, b2, b3, cf1, cf2, cf3, cf4] at e0 e1 e2 e3 ⊢
    omega
  have hcntSub := u64_ofNat_sub1 hcnt
  refine ⟨_, d4, cf4, hseq, rfl, by simp [d4, d3, d2, d1], ?_, hnat4, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro k hk
    by_cases hkl : k < dst.size
    · rw [limbAt_of_lt (by simp [d4, d3, d2, d1]; exact hkl), limbAt_of_lt hkl]
      simp only [d4, d3, d2, d1]
      rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
          Array.getElem_set_ne (by omega) hkl (by omega)]
    · rw [limbAt_of_le (by simp [d4, d3, d2, d1]; omega), limbAt_of_le (by omega)]
  · exact memArrayP_write64 (memArrayP_write64 (memArrayP_write64 (memArrayP_write64 hmD (by omega) s0) (by simp only [Array.size_set]; omega) s1) (by simp only [Array.size_set]; omega) s2) (by simp only [Array.size_set]; omega) s3
  · exact memWritable_write64 (memWritable_write64 (memWritable_write64 (memWritable_write64 hwD _ _) _ _) _ _) _ _
  · exact memArray_write64_disjoint (memArray_write64_disjoint (memArray_write64_disjoint (memArray_write64_disjoint hmA hnoD hmD.aligned hdisjA (by omega) s0) hnoD hmD.aligned hdisjA (by omega) s1) hnoD hmD.aligned hdisjA (by omega) s2) hnoD hmD.aligned hdisjA (by omega) s3
  · exact memArray_write64_disjoint (memArray_write64_disjoint (memArray_write64_disjoint (memArray_write64_disjoint hmB hnoD hmD.aligned (by rw [hsz.2]; exact hdisjB) (by omega) s0) hnoD hmD.aligned (by rw [hsz.2]; exact hdisjB) (by omega) s1) hnoD hmD.aligned (by rw [hsz.2]; exact hdisjB) (by omega) s2) hnoD hmD.aligned (by rw [hsz.2]; exact hdisjB) (by omega) s3
  · simp [readReg_setReg]
  · simp [readReg_setReg]
  · simp [readReg_setReg]
  · simp [readReg_setReg, hcntSub]
  · simp [c8, c4, readReg_withMem, readReg_setReg]
  · simp [c8, c4, readReg_withMem, readReg_setReg]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [c8, c4, readReg_withMem, readReg_setReg]
  · rw [aluFlags_sub_w64_zero, hcntSub]
  · intro addr v hdisj hal hno hread
    exact read64?_write64_disjoint hnoD hmD.aligned hal hno hdisj (by omega)
      (read64?_write64_disjoint hnoD hmD.aligned hal hno hdisj (by omega)
        (read64?_write64_disjoint hnoD hmD.aligned hal hno hdisj (by omega)
          (read64?_write64_disjoint hnoD hmD.aligned hal hno hdisj (by omega) hread)))

/-- Straight-line effect of one 1-limb tail iteration `subN_tail1Body`. -/
private theorem exec_subN_tail1Body
    (dstPtr aPtr bPtr : Word) (dst a b : Array UInt64) (i cnt : Nat) (cf : Bool)
    {PrD : Nat → Prop}
    (hsz : dst.size = a.size ∧ b.size = a.size) (hi : i < a.size) (hcnt : 1 ≤ cnt)
    (hdisjA : DisjointRanges dstPtr a.size aPtr a.size)
    (hdisjB : DisjointRanges dstPtr a.size bPtr a.size)
    (st : ByteEval.State)
    (hmD : MemArrayP st.core.memory dstPtr dst PrD) (hwD : MemWritable st.core.memory dstPtr a.size)
    (hmA : MemArray st.core.memory aPtr a) (hmB : MemArray st.core.memory bPtr b)
    (hrdi : st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i))
    (hrsi : st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i))
    (hrdx : st.core.readReg .rdx = bPtr + UInt64.ofNat (8 * i))
    (hr8  : st.core.readReg .r8  = UInt64.ofNat cnt)
    (hcf : st.flags.carry = some cf) :
    ∃ (st' : ByteEval.State) (dst' : Array UInt64) (cf' : Bool),
      execScalarSeq subN_tail1Body st = .ok st' ∧
      st'.rip = st.rip + UInt64.ofNat (rowsBytes subN_tail1Body).length ∧
      dst'.size = dst.size ∧
      (∀ k, k ≠ i → limbAt dst' k = limbAt dst k) ∧
      natOfWindow dst' i 1 + natOfWindow b i 1 + (if cf then 1 else 0) =
        natOfWindow a i 1 + (if cf' then 1 else 0) * 2 ^ 64 ∧
      MemArrayP st'.core.memory dstPtr dst' PrD ∧
      MemWritable st'.core.memory dstPtr a.size ∧
      MemArray st'.core.memory aPtr a ∧
      MemArray st'.core.memory bPtr b ∧
      st'.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (i + 1)) ∧
      st'.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (i + 1)) ∧
      st'.core.readReg .rdx = bPtr + UInt64.ofNat (8 * (i + 1)) ∧
      st'.core.readReg .r8  = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      CalleeSavedPreserved st.core st'.core ∧
      st'.flags.carry = some cf' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      (∀ addr v, (dstPtr.toNat + 8 * a.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hnoD := hmD.noWrap; rw [hsz.1] at hnoD
  have hnoA := hmA.noWrap
  have hnoB := hmB.noWrap; rw [hsz.2] at hnoB
  let a0 := a[i]'hi
  let b0 := b[i]'(by omega)
  let s0 := a0 - b0 - (if cf then 1 else 0)
  let cf1 := decide (a0.toNat < b0.toNat + (if cf then 1 else 0))
  have hrA0 : st.core.memory.read64? ((Asm.mBase .rsi 0).eval st.core) = .ok a0 := by
    rw [mBase_eval, hrsi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
    exact read64?_of_memArray hmA hi
  have hrB0 : (st.core.setReg .rax a0).memory.read64? ((Asm.mBase .rdx 0).eval (st.core.setReg .rax a0)) = .ok b0 := by
    rw [mBase_eval]; simp [readReg_setReg]; rw [hrdx,
        show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
    exact read64?_of_memArray hmB (by omega)
  let c2 := (st.core.setReg .rax a0).setReg .rax s0
  let m1 := st.core.memory.write64 (dstPtr + UInt64.ofNat (8 * i)) s0
  have hw0 : c2.memory.write64? ((Asm.mBase .rdi 0).eval c2) (c2.readReg .rax) = .ok m1 := by
    rw [mBase_eval]; simp [c2, readReg_setReg]; rw [hrdi,
        show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
    exact write64?_of_writable hnoD hwD hi
  have hrax : (st.core.setReg .rax a0).readReg .rax = a0 := by simp [readReg_setReg]
  have hlea_rsi : (Asm.mBase .rsi 8).eval { c2 with memory := m1 } = aPtr + UInt64.ofNat (8 * (i + 1)) := by
    rw [mBase_eval, show ({ c2 with memory := m1 } : Core).readReg .rsi = st.core.readReg .rsi by
          simp [c2, readReg_withMem, readReg_setReg], hrsi,
        show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb aPtr i 1 (by omega)]
  have hlea_rdx : (Asm.mBase .rdx 8).eval ({ c2 with memory := m1 }.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))) = bPtr + UInt64.ofNat (8 * (i + 1)) := by
    rw [mBase_eval, show (({ c2 with memory := m1 } : Core).setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))).readReg .rdx = st.core.readReg .rdx by
          simp [c2, readReg_withMem, readReg_setReg], hrdx,
        show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr i 1 (by omega)]
  have hlea_rdi : (Asm.mBase .rdi 8).eval (({ c2 with memory := m1 }.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))).setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 1)))) = dstPtr + UInt64.ofNat (8 * (i + 1)) := by
    rw [mBase_eval, show ((({ c2 with memory := m1 } : Core).setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))).setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 1)))).readReg .rdi = st.core.readReg .rdi by
          simp [c2, readReg_withMem, readReg_setReg], hrdi,
        show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb dstPtr i 1 (by omega)]
  have hr8' : ((({ c2 with memory := m1 }.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1)))).setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 1)))).setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 1)))).readReg .r8 = UInt64.ofNat cnt := by
    simp [c2, readReg_withMem, readReg_setReg]; exact hr8
  have hseq : ∃ rip', execScalarSeq subN_tail1Body st =
      .ok { core := (((({ c2 with memory := m1 }
              |>.setReg .rsi (aPtr + UInt64.ofNat (8 * (i + 1))))
              |>.setReg .rdx (bPtr + UInt64.ofNat (8 * (i + 1))))
              |>.setReg .rdi (dstPtr + UInt64.ofNat (8 * (i + 1))))
              |>.setReg .r8 (UInt64.ofNat cnt - 1))
            rip := rip'
            flags := {
              carry := some cf1
              zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero
              sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign
              overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    refine ⟨?_, ?_⟩; rotate_left
    unfold subN_tail1Body
    step_seq exec_load64 .rax _ a0 _ _ hrA0
    step_seq exec_sbbRM .rax _ b0 cf _ _ hcf hrB0; rw [hrax]
    step_seq exec_store64 _ .rax m1 _ _ hw0
    step_seq exec_lea64 .rsi _ _ _; rw [hlea_rsi]
    step_seq exec_lea64 .rdx _ _ _; rw [hlea_rdx]
    step_seq exec_lea64 .rdi _ _ _; rw [hlea_rdi]
    step_seq exec_dec64 .r8 _ _; rw [hr8', sbbFlags_w64_carry]
    exact execScalarSeq_nil _
  obtain ⟨rip', hseq⟩ := hseq
  have hrip' : rip' = st.rip + UInt64.ofNat (rowsBytes subN_tail1Body).length :=
    execScalarSeq_rip subN_tail1Body (fun p hp => List.all_eq_true.mp subN_tail1_lin p hp) st _ hseq
  subst hrip'
  let d1 := dst.set i s0 (by omega)
  have hcntSub := u64_ofNat_sub1 hcnt
  have hstep0 := sbb_step_nat a0 b0 cf; dsimp only at hstep0
  have hnat1 : natOfWindow d1 i 1 + natOfWindow b i 1 + (if cf then 1 else 0) =
      natOfWindow a i 1 + (if cf1 then 1 else 0) * 2 ^ 64 := by
    rw [natOfWindow_one d1 i (by simp [d1]; omega), natOfWindow_one a i hi, natOfWindow_one b i (by omega)]
    simp only [d1, Array.getElem_set_self]
    exact hstep0
  refine ⟨_, d1, cf1, hseq, rfl, by simp [d1], ?_, hnat1,
    memArrayP_write64 hmD (by omega) s0, memWritable_write64 hwD _ _,
    memArray_write64_disjoint hmA hnoD hmD.aligned hdisjA hi s0,
    memArray_write64_disjoint hmB hnoD hmD.aligned (by rw [hsz.2]; exact hdisjB) hi s0,
    ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro k hk
    by_cases hkl : k < dst.size
    · rw [limbAt_of_lt (by simp [d1]; exact hkl), limbAt_of_lt hkl]
      exact Array.getElem_set_ne (by omega) hkl (Ne.symm hk)
    · rw [limbAt_of_le (by simp [d1]; omega), limbAt_of_le (by omega)]
  · simp [readReg_setReg]
  · simp [readReg_setReg]
  · simp [readReg_setReg]
  · simp [readReg_setReg, hcntSub]
  · simp [c2, readReg_withMem, readReg_setReg]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [c2, readReg_withMem, readReg_setReg]
  · rw [aluFlags_sub_w64_zero, hcntSub]
  · intro addr v hdisj hal hno hread
    exact read64?_write64_disjoint hnoD hmD.aligned hal hno hdisj hi hread

/-- Loop induction for the 4×-unrolled `sbb` loop of `ixmp_sub_n`. -/
private theorem run_subN_loop4 (textBase dstPtr aPtr bPtr : Word) (a b : Array UInt64)
    {PrD : Nat → Prop}
    (hszB : b.size = a.size)
    (hdisjA : DisjointRanges dstPtr a.size aPtr a.size)
    (hdisjB : DisjointRanges dstPtr a.size bPtr a.size) :
    ∀ (k : Nat) (i : Nat) (dst : Array UInt64) (cf : Bool) (st : ByteEval.State),
      1 ≤ k → i + 4 * k ≤ a.size → dst.size = a.size →
      st.rip = textBase + UInt64.ofNat subN_offLoop4 →
      MemArrayP st.core.memory dstPtr dst PrD → MemWritable st.core.memory dstPtr a.size →
      MemArray st.core.memory aPtr a → MemArray st.core.memory bPtr b →
      st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rdx = bPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rcx = UInt64.ofNat k →
      st.flags.carry = some cf →
      ∃ (fuel : Nat) (st' : ByteEval.State) (dst' : Array UInt64) (cf' : Bool),
        ByteEval.run ixmp_sub_n_bytes textBase fuel st = .ok st' ∧
        st'.rip = textBase + UInt64.ofNat subN_offTailC ∧
        dst'.size = a.size ∧
        (∀ idx, idx < i ∨ i + 4 * k ≤ idx → limbAt dst' idx = limbAt dst idx) ∧
        natOfWindow dst' i (4 * k) + natOfWindow b i (4 * k) + (if cf then 1 else 0) =
          natOfWindow a i (4 * k) + (if cf' then 1 else 0) * (2 ^ 64) ^ (4 * k) ∧
        MemArrayP st'.core.memory dstPtr dst' PrD ∧
        MemWritable st'.core.memory dstPtr a.size ∧
        MemArray st'.core.memory aPtr a ∧
        MemArray st'.core.memory bPtr b ∧
        st'.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (i + 4 * k)) ∧
        st'.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (i + 4 * k)) ∧
        st'.core.readReg .rdx = bPtr + UInt64.ofNat (8 * (i + 4 * k)) ∧
        st'.core.readReg .r8 = st.core.readReg .r8 ∧
        st'.core.readReg .rsp = st.core.readReg .rsp ∧
        CalleeSavedPreserved st.core st'.core ∧
        st'.flags.carry = some cf' ∧
        (∀ addr v, (dstPtr.toNat + 8 * a.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
          addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
          st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hbnds := subN_off_bounds
  have hbytesSplit : ixmp_sub_n_bytes =
      ⟨(rowsBytes (subN_entry ++ [subN_jzSkip4]) ++
        Encode.encodeRowsList subN_loop4Body ++
        rowsBytes ([subN_jnz4] ++ subN_tailCheck ++ [subN_jzSkip1] ++
          subN_tail1Body ++ [subN_jnz1] ++ subN_done ++ [subN_retRow])).toArray⟩ := by
    unfold ixmp_sub_n_bytes ixmp_sub_n_rows
    simp only [rowsBytes_append, List.append_assoc]; rfl
  have hpreLen : (rowsBytes (subN_entry ++ [subN_jzSkip4])).length = subN_offLoop4 := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append, subN_len_jz4]; rfl
  have hbytesJnz : ixmp_sub_n_bytes =
      ⟨(rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body) ++
        Encode.encodeList subN_jnz4.1 subN_jnz4.2 ++
        rowsBytes (subN_tailCheck ++ [subN_jzSkip1] ++
          subN_tail1Body ++ [subN_jnz1] ++ subN_done ++ [subN_retRow])).toArray⟩ := by
    unfold ixmp_sub_n_bytes ixmp_sub_n_rows
    simp only [rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hpreJnz : (rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body)).length = subN_offJnz4 := by
    rw [rowsBytes_append, List.length_append, hpreLen]; rfl
  intro k
  induction k with
  | zero => intro _ _ _ _ h; omega
  | succ k' ih =>
      intro i dst cf st _ hik hszD hrip hmD hwD hmA hmB hrdi hrsi hrdx hrcx hcf
      obtain ⟨st1, dst1, cf1, hseq, hrip1, hsz1, hfr1, hnat1, hmD1, hwD1, hmA1, hmB1,
              hrdi1, hrsi1, hrdx1, hrcx1, hr81, hrsp1, hcs1, hcf1, hzf1, hoth1⟩ :=
        exec_subN_loop4Body dstPtr aPtr bPtr dst a b i (k' + 1) cf ⟨hszD, hszB⟩ (by omega)
          (by omega) hdisjA hdisjB st hmD hwD hmA hmB hrdi hrsi hrdx hrcx hcf
      have hrunBody : ByteEval.run ixmp_sub_n_bytes textBase subN_loop4Body.length st = .ok st1 := by
        rw [hbytesSplit]
        have hv : ∀ p ∈ subN_loop4Body, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
          fun p hp => rowsValid_mem subN_rows_valid p (by simp [ixmp_sub_n_rows, hp])
        have hl : ∀ p ∈ subN_loop4Body, ∀ s s',
            ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
            s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
          fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp subN_loop4_lin p hp) hx
        have hbd : (rowsBytes (subN_entry ++ [subN_jzSkip4])).length +
            (Encode.encodeRowsList subN_loop4Body).length < 2 ^ 64 := by
          rw [hpreLen]; change subN_offLoop4 + (rowsBytes subN_loop4Body).length < 2 ^ 64
          have := subN_len_loop4_lt; omega
        rw [byteRun_seq _ _ subN_loop4Body hv hl textBase st (by rw [hpreLen]; exact hrip) hbd]
        exact hseq
      have hrip1' : st1.rip = textBase + UInt64.ofNat subN_offJnz4 := by
        rw [hrip1, hrip, rip_add_step _ _ _ (by have := subN_len_loop4_lt; omega)]; rfl
      have hvJnz : subN_jnz4.1 ∈ Op.rows ∧ subN_jnz4.1.argsOk subN_jnz4.2 = true :=
        rowsValid_mem subN_rows_valid subN_jnz4 (by simp [ixmp_sub_n_rows])
      have hstepJnz : ByteEval.step ixmp_sub_n_bytes textBase st1 =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat subN_offLoop4
            else textBase + UInt64.ofNat subN_offTailC } := by
        rw [hbytesJnz, byteStep_at _ _ hvJnz.1 hvJnz.2 textBase st1
            (by rw [hpreJnz]; exact hrip1') (by rw [hpreJnz]; omega)]
        rw [subN_len_jnz4]; dsimp only [subN_jnz4]
        rw [exec_jcc_ne _ _ 6 st1 (by simpa using hzf1)]
        have hfall : st1.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat subN_offTailC := by
          rw [hrip1', rip_add_step _ _ _ (by omega)]; rfl
        have htake : st1.rip + UInt64.ofNat 6 + rel32Disp subN_offTailC subN_offLoop4 =
            textBase + UInt64.ofNat subN_offLoop4 := by
          rw [hfall, rip_add_rel32_lt _ _ _ hbnds.2.2.1 hbnds.1]
        rw [htake, hfall]
      have hrun1 : ByteEval.run ixmp_sub_n_bytes textBase (subN_loop4Body.length + 1) st =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat subN_offLoop4
            else textBase + UInt64.ofNat subN_offTailC } := by
        rw [byteRun_add, hrunBody]; simp [bind, Except.bind, ByteEval.run, hstepJnz]
      cases k' with
      | zero =>
          have hcond : (!(UInt64.ofNat 0 == 0)) = false := rfl
          rw [hcond] at hrun1; simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
          refine ⟨subN_loop4Body.length + 1, _, dst1, cf1, hrun1, rfl, by omega,
            fun idx hidx => hfr1 idx (by omega), by simpa using hnat1,
            hmD1, hwD1, hmA1, hmB1, hrdi1, hrsi1, hrdx1, hr81, hrsp1, hcs1, hcf1, hoth1⟩
      | succ k'' =>
          have hne0 := u64_ofNat_ne_zero (show 0 < k'' + 1 by omega) (by have := hmA.noWrap; omega)
          have hcond : (!(UInt64.ofNat (k'' + 1) == 0)) = true := by
            simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hne0
          rw [hcond] at hrun1; simp only [↓reduceIte] at hrun1
          let st2 : ByteEval.State := { st1 with rip := textBase + UInt64.ofNat subN_offLoop4 }
          obtain ⟨fuel2, stF, dstF, cfF, hrun2, hripF, hszF, hfr2, hnat2, hmDF, hwDF, hmAF, hmBF,
                  hrdiF, hrsiF, hrdxF, hr8F, hrspF, hcsF, hcfF, hothF⟩ :=
            ih (i + 4) dst1 cf1 st2 (by omega) (by omega) (by omega) rfl hmD1 hwD1 hmA1 hmB1
              hrdi1 hrsi1 hrdx1 (by simpa using hrcx1) hcf1
          have hrunAll : ByteEval.run ixmp_sub_n_bytes textBase (subN_loop4Body.length + 1 + fuel2) st = .ok stF := by
            rw [byteRun_add, hrun1]; exact hrun2
          refine ⟨subN_loop4Body.length + 1 + fuel2, stF, dstF, cfF, hrunAll, hripF, hszF,
            ?_, ?_, hmDF, hwDF, hmAF, hmBF,
            by rw [hrdiF, show i + 4 + 4 * (k'' + 1) = i + 4 * (k'' + 1 + 1) by omega],
            by rw [hrsiF, show i + 4 + 4 * (k'' + 1) = i + 4 * (k'' + 1 + 1) by omega],
            by rw [hrdxF, show i + 4 + 4 * (k'' + 1) = i + 4 * (k'' + 1 + 1) by omega],
            hr8F.trans hr81, hrspF.trans hrsp1, calleeSaved_trans hcs1 hcsF,
            hcfF, fun addr v hd hal hno hr => hothF addr v hd hal hno (hoth1 addr v hd hal hno hr)⟩
          · intro idx hidx; rw [hfr2 idx (by omega), hfr1 idx (by omega)]
          · have hsplit : 4 * (k'' + 1 + 1) = 4 + 4 * (k'' + 1) := by omega
            rw [hsplit, natOfWindow_split dstF i 4 (4 * (k'' + 1)),
                natOfWindow_split a i 4 (4 * (k'' + 1)),
                natOfWindow_split b i 4 (4 * (k'' + 1)), Nat.pow_add]
            have hlow : natOfWindow dstF i 4 = natOfWindow dst1 i 4 :=
              natOfWindow_congr dstF dst1 i 4 (fun k hk1 hk2 => hfr2 k (Or.inl (by omega)))
            rw [hlow]
            have hmul := congrArg ((2 ^ 64) ^ 4 * ·) hnat2
            simp only [Nat.mul_add] at hmul
            have hc1 : (2 ^ 64) ^ 4 * ((if cfF then 1 else 0) * (2 ^ 64) ^ (4 * (k'' + 1))) =
                (if cfF then 1 else 0) * ((2 ^ 64) ^ 4 * (2 ^ 64) ^ (4 * (k'' + 1))) := Nat.mul_left_comm ..
            have hc2 : (2 ^ 64) ^ 4 * (if cf1 then 1 else 0) = (if cf1 then 1 else 0) * (2 ^ 64) ^ 4 := Nat.mul_comm ..
            omega

/-- Loop induction for the 1-limb tail loop of `ixmp_sub_n`. -/
private theorem run_subN_tail1 (textBase dstPtr aPtr bPtr : Word) (a b : Array UInt64)
    {PrD : Nat → Prop}
    (hszB : b.size = a.size)
    (hdisjA : DisjointRanges dstPtr a.size aPtr a.size)
    (hdisjB : DisjointRanges dstPtr a.size bPtr a.size) :
    ∀ (k : Nat) (i : Nat) (dst : Array UInt64) (cf : Bool) (st : ByteEval.State),
      1 ≤ k → i + k ≤ a.size → dst.size = a.size →
      st.rip = textBase + UInt64.ofNat subN_offTail1 →
      MemArrayP st.core.memory dstPtr dst PrD → MemWritable st.core.memory dstPtr a.size →
      MemArray st.core.memory aPtr a → MemArray st.core.memory bPtr b →
      st.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rsi = aPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .rdx = bPtr + UInt64.ofNat (8 * i) →
      st.core.readReg .r8  = UInt64.ofNat k →
      st.flags.carry = some cf →
      ∃ (fuel : Nat) (st' : ByteEval.State) (dst' : Array UInt64) (cf' : Bool),
        ByteEval.run ixmp_sub_n_bytes textBase fuel st = .ok st' ∧
        st'.rip = textBase + UInt64.ofNat subN_offDone ∧
        dst'.size = a.size ∧
        (∀ idx, idx < i ∨ i + k ≤ idx → limbAt dst' idx = limbAt dst idx) ∧
        natOfWindow dst' i k + natOfWindow b i k + (if cf then 1 else 0) =
          natOfWindow a i k + (if cf' then 1 else 0) * (2 ^ 64) ^ k ∧
        MemArrayP st'.core.memory dstPtr dst' PrD ∧
        MemWritable st'.core.memory dstPtr a.size ∧
        MemArray st'.core.memory aPtr a ∧
        MemArray st'.core.memory bPtr b ∧
        st'.core.readReg .rsp = st.core.readReg .rsp ∧
        CalleeSavedPreserved st.core st'.core ∧
        st'.flags.carry = some cf' ∧
        (∀ addr v, (dstPtr.toNat + 8 * a.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ dstPtr.toNat) →
          addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
          st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hbnds := subN_off_bounds
  have hpreTail1 : (rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4] ++
      subN_tailCheck ++ [subN_jzSkip1])).length = subN_offTail1 := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append,
      subN_len_jz4, subN_len_jnz4, subN_len_jz1]; rfl
  have hbytesSplit : ixmp_sub_n_bytes =
      ⟨(rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4] ++
          subN_tailCheck ++ [subN_jzSkip1]) ++
        Encode.encodeRowsList subN_tail1Body ++
        rowsBytes ([subN_jnz1] ++ subN_done ++ [subN_retRow])).toArray⟩ := by
    unfold ixmp_sub_n_bytes ixmp_sub_n_rows
    simp only [rowsBytes_append, List.append_assoc]; rfl
  have hbytesJnz : ixmp_sub_n_bytes =
      ⟨(rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4] ++
          subN_tailCheck ++ [subN_jzSkip1] ++ subN_tail1Body) ++
        Encode.encodeList subN_jnz1.1 subN_jnz1.2 ++
        rowsBytes (subN_done ++ [subN_retRow])).toArray⟩ := by
    simp only [ixmp_sub_n_bytes, ixmp_sub_n_rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hpreJnz : (rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4] ++
      subN_tailCheck ++ [subN_jzSkip1] ++ subN_tail1Body)).length = subN_offJnz1 := by
    rw [rowsBytes_append, List.length_append, hpreTail1]; rfl
  intro k
  induction k with
  | zero => intro _ _ _ _ h; omega
  | succ k' ih =>
      intro i dst cf st _ hik hszD hrip hmD hwD hmA hmB hrdi hrsi hrdx hr8 hcf
      obtain ⟨st1, dst1, cf1, hseq, hrip1, hsz1, hfr1, hnat1, hmD1, hwD1, hmA1, hmB1,
              hrdi1, hrsi1, hrdx1, hr81, hrsp1, hcs1, hcf1, hzf1, hoth1⟩ :=
        exec_subN_tail1Body dstPtr aPtr bPtr dst a b i (k' + 1) cf ⟨hszD, hszB⟩ (by omega)
          (by omega) hdisjA hdisjB st hmD hwD hmA hmB hrdi hrsi hrdx hr8 hcf
      have hrunBody : ByteEval.run ixmp_sub_n_bytes textBase subN_tail1Body.length st = .ok st1 := by
        rw [hbytesSplit]
        have hv : ∀ p ∈ subN_tail1Body, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
          fun p hp => rowsValid_mem subN_rows_valid p (by simp [ixmp_sub_n_rows, hp])
        have hl : ∀ p ∈ subN_tail1Body, ∀ s s',
            ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
            s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
          fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp subN_tail1_lin p hp) hx
        have hbd : (rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4] ++
            subN_tailCheck ++ [subN_jzSkip1])).length + (Encode.encodeRowsList subN_tail1Body).length < 2 ^ 64 := by
          rw [hpreTail1]; change subN_offTail1 + (rowsBytes subN_tail1Body).length < 2 ^ 64
          have := subN_len_tail1_lt; omega
        rw [byteRun_seq _ _ subN_tail1Body hv hl textBase st (by rw [hpreTail1]; exact hrip) hbd]
        exact hseq
      have hrip1' : st1.rip = textBase + UInt64.ofNat subN_offJnz1 := by
        rw [hrip1, hrip, rip_add_step _ _ _ (by have := subN_len_tail1_lt; omega)]; rfl
      have hvJnz : subN_jnz1.1 ∈ Op.rows ∧ subN_jnz1.1.argsOk subN_jnz1.2 = true :=
        rowsValid_mem subN_rows_valid subN_jnz1 (by simp [ixmp_sub_n_rows])
      have hstepJnz : ByteEval.step ixmp_sub_n_bytes textBase st1 =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat subN_offTail1
            else textBase + UInt64.ofNat subN_offDone } := by
        rw [hbytesJnz, byteStep_at _ _ hvJnz.1 hvJnz.2 textBase st1
            (by rw [hpreJnz]; exact hrip1') (by rw [hpreJnz]; omega)]
        rw [subN_len_jnz1]; dsimp only [subN_jnz1]
        rw [exec_jcc_ne _ _ 6 st1 (by simpa using hzf1)]
        have hfall : st1.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat subN_offDone := by
          rw [hrip1', rip_add_step _ _ _ (by omega)]; rfl
        have htake : st1.rip + UInt64.ofNat 6 + rel32Disp subN_offDone subN_offTail1 =
            textBase + UInt64.ofNat subN_offTail1 := by
          rw [hfall, rip_add_rel32_lt _ _ _ hbnds.2.2.2.2.2.1 hbnds.2.2.2.1]
        rw [htake, hfall]
      have hrun1 : ByteEval.run ixmp_sub_n_bytes textBase (subN_tail1Body.length + 1) st =
          .ok { st1 with rip := if !(UInt64.ofNat k' == 0)
            then textBase + UInt64.ofNat subN_offTail1
            else textBase + UInt64.ofNat subN_offDone } := by
        rw [byteRun_add, hrunBody]; simp [bind, Except.bind, ByteEval.run, hstepJnz]
      cases k' with
      | zero =>
          have hcond : (!(UInt64.ofNat 0 == 0)) = false := rfl
          rw [hcond] at hrun1; simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
          refine ⟨subN_tail1Body.length + 1, _, dst1, cf1, hrun1, rfl, by omega,
            fun idx hidx => hfr1 idx (by omega), by simpa using hnat1,
            hmD1, hwD1, hmA1, hmB1, hrsp1, hcs1, hcf1, hoth1⟩
      | succ k'' =>
          have hne0 := u64_ofNat_ne_zero (show 0 < k'' + 1 by omega) (by have := hmA.noWrap; omega)
          have hcond : (!(UInt64.ofNat (k'' + 1) == 0)) = true := by
            simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hne0
          rw [hcond] at hrun1; simp only [↓reduceIte] at hrun1
          let st2 : ByteEval.State := { st1 with rip := textBase + UInt64.ofNat subN_offTail1 }
          obtain ⟨fuel2, stF, dstF, cfF, hrun2, hripF, hszF, hfr2, hnat2, hmDF, hwDF, hmAF, hmBF,
                  hrspF, hcsF, hcfF, hothF⟩ :=
            ih (i + 1) dst1 cf1 st2 (by omega) (by omega) (by omega) rfl hmD1 hwD1 hmA1 hmB1
              hrdi1 hrsi1 hrdx1 (by simpa using hr81) hcf1
          have hrunAll : ByteEval.run ixmp_sub_n_bytes textBase (subN_tail1Body.length + 1 + fuel2) st = .ok stF := by
            rw [byteRun_add, hrun1]; exact hrun2
          refine ⟨subN_tail1Body.length + 1 + fuel2, stF, dstF, cfF, hrunAll, hripF, hszF,
            ?_, ?_, hmDF, hwDF, hmAF, hmBF, hrspF.trans hrsp1, calleeSaved_trans hcs1 hcsF,
            hcfF, fun addr v hd hal hno hr => hothF addr v hd hal hno (hoth1 addr v hd hal hno hr)⟩
          · intro idx hidx; rw [hfr2 idx (by omega), hfr1 idx (by omega)]
          · have hsplit : k'' + 1 + 1 = 1 + (k'' + 1) := by omega
            rw [hsplit, natOfWindow_split dstF i 1 (k'' + 1),
                natOfWindow_split a i 1 (k'' + 1),
                natOfWindow_split b i 1 (k'' + 1), Nat.pow_add, Nat.pow_one]
            have hlow : natOfWindow dstF i 1 = natOfWindow dst1 i 1 :=
              natOfWindow_congr dstF dst1 i 1 (fun k hk1 hk2 => hfr2 k (Or.inl (by omega)))
            rw [hlow]
            have hmul := congrArg (2 ^ 64 * ·) hnat2
            simp only [Nat.mul_add] at hmul
            have hc1 : 2 ^ 64 * ((if cfF then 1 else 0) * (2 ^ 64) ^ (k'' + 1)) =
                (if cfF then 1 else 0) * (2 ^ 64 * (2 ^ 64) ^ (k'' + 1)) := Nat.mul_left_comm ..
            have hc2 : 2 ^ 64 * (if cf1 then 1 else 0) = (if cf1 then 1 else 0) * 2 ^ 64 := Nat.mul_comm ..
            omega

/-- Body execution theorem for `ixmp_sub_n` stopping at `subN_offRet` (no `ret` step, no `hret`). -/
theorem ixmp_sub_n_body (textBase dstPtr aPtr bPtr : Word)
    (dst a b : Array UInt64) (st0 : ByteEval.State)
    {PrD : Nat → Prop}
    (hszD : dst.size = a.size) (hszB : b.size = a.size)
    (hdisjA : DisjointRanges dstPtr a.size aPtr a.size)
    (hdisjB : DisjointRanges dstPtr a.size bPtr a.size)
    (hrip0 : st0.rip = textBase)
    (hmD : MemArrayP st0.core.memory dstPtr dst PrD) (hwD : MemWritable st0.core.memory dstPtr a.size)
    (hmA : MemArray st0.core.memory aPtr a) (hmB : MemArray st0.core.memory bPtr b)
    (hrdi : st0.core.readReg .rdi = dstPtr) (hrsi : st0.core.readReg .rsi = aPtr)
    (hrdx : st0.core.readReg .rdx = bPtr) (hrcx : st0.core.readReg .rcx = UInt64.ofNat a.size)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : dstPtr.toNat + 8 * a.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ dstPtr.toNat) :
    ∃ (fuel : Nat) (stR : ByteEval.State) (dst' : Array UInt64),
      ByteEval.run ixmp_sub_n_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat subN_offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      dst'.size = a.size ∧
      (stR.core.readReg .rax).toNat ≤ 1 ∧
      natOfWindow dst' 0 a.size + natOfWindow b 0 a.size =
        natOfWindow a 0 a.size + (stR.core.readReg .rax).toNat * (2 ^ 64) ^ a.size ∧
      MemArrayP stR.core.memory dstPtr dst' PrD ∧
      MemArray stR.core.memory aPtr a ∧
      MemArray stR.core.memory bPtr b ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stR.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
  have hbnds := subN_off_bounds
  have hnLt : a.size < 2 ^ 64 := by have := hmA.noWrap; omega
  have hnDiv : UInt64.ofNat a.size >>> (2 : UInt8).toUInt64 = UInt64.ofNat (a.size / 4) := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      show ((2 : UInt8).toUInt64).toNat % 64 = 2 from rfl, Nat.mod_eq_of_lt hnLt,
      Nat.mod_eq_of_lt (show a.size / 4 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
  have hnMod : UInt64.ofNat a.size &&& 3 = UInt64.ofNat (a.size % 4) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        show (3 : UInt64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hnLt, Nat.mod_eq_of_lt (show a.size % 4 < 2 ^ 64 by omega)]
  have hbytesEntry : ixmp_sub_n_bytes =
      ⟨([] ++ Encode.encodeRowsList subN_entry ++
        rowsBytes ([subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4] ++
          subN_tailCheck ++ [subN_jzSkip1] ++ subN_tail1Body ++ [subN_jnz1] ++
          subN_done ++ [subN_retRow])).toArray⟩ := by
    unfold ixmp_sub_n_bytes ixmp_sub_n_rows
    simp only [rowsBytes_append, List.nil_append, List.append_assoc]; rfl
  have hrip0' : st0.rip = textBase + UInt64.ofNat ([] : List UInt8).length := by simp [hrip0]
  let stE : ByteEval.State :=
    { core := ((st0.core.setReg .r8 (UInt64.ofNat a.size))
        |>.setReg .rcx (UInt64.ofNat (a.size / 4)))
        |>.setReg .r8 (UInt64.ofNat (a.size % 4))
      rip := textBase + UInt64.ofNat (rowsBytes subN_entry).length
      flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat (a.size / 4)) (UInt64.ofNat (a.size / 4)) }
  have hrunEntry : ByteEval.run ixmp_sub_n_bytes textBase subN_entry.length st0 = .ok stE := by
    rw [hbytesEntry]
    have hv : ∀ p ∈ subN_entry, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
      fun p hp => rowsValid_mem subN_rows_valid p (by simp [ixmp_sub_n_rows, hp])
    have hl : ∀ p ∈ subN_entry, ∀ s s',
        ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
        s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
      fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp subN_entry_lin p hp) hx
    have hbdE : ([] : List UInt8).length + (Encode.encodeRowsList subN_entry).length < 2 ^ 64 := by
      change 0 + (rowsBytes subN_entry).length < 2 ^ 64; have := subN_len_entry_lt; omega
    rw [byteRun_seq [] _ subN_entry hv hl textBase st0 hrip0' hbdE]
    have hseqE : ∃ ripE, execScalarSeq subN_entry st0 = .ok { stE with rip := ripE } := by
      refine ⟨?_, ?_⟩; rotate_left
      unfold subN_entry addN_entry
      step_seq exec_movRR .r8 .rcx _ _; rw [hrcx]
      step_seq exec_shrImm .rcx 2 _ _ (by decide)
      have h1 : (st0.core.setReg .r8 (UInt64.ofNat a.size)).readReg .rcx = UInt64.ofNat a.size := by
        simp [readReg_setReg, hrcx]
      rw [h1, hnDiv]
      step_seq exec_andImm8 .r8 3 _ _
      have h2 : ((st0.core.setReg .r8 (UInt64.ofNat a.size)).setReg .rcx (UInt64.ofNat (a.size / 4))).readReg .r8 = UInt64.ofNat a.size := by
        simp [readReg_setReg]
      rw [h2, hnMod]
      step_seq exec_testRR .rcx .rcx _ _
      have h3 : (((st0.core.setReg .r8 (UInt64.ofNat a.size)).setReg .rcx (UInt64.ofNat (a.size / 4))).setReg .r8 (UInt64.ofNat (a.size % 4))).readReg .rcx = UInt64.ofNat (a.size / 4) := by
        simp [readReg_setReg]
      rw [h3]
      exact execScalarSeq_nil _
    obtain ⟨ripE, hseqE⟩ := hseqE
    have hripE := execScalarSeq_rip subN_entry (fun p hp => List.all_eq_true.mp subN_entry_lin p hp) st0 _ hseqE
    dsimp only at hripE
    rw [hrip0] at hripE
    rw [hseqE, hripE]
  have hcfE : stE.flags.carry = some false := rfl
  have hzfE : stE.flags.zero = some (UInt64.ofNat (a.size / 4) == 0) := by
    change (ByteEval.aluFlags .and .w64 (UInt64.ofNat (a.size / 4)) (UInt64.ofNat (a.size / 4))).zero = _
    rw [aluFlags_and_w64_zero]
    have : UInt64.ofNat (a.size / 4) &&& UInt64.ofNat (a.size / 4) = UInt64.ofNat (a.size / 4) := UInt64.and_self
    rw [this]
  have hbytesJz4 : ixmp_sub_n_bytes =
      ⟨(rowsBytes subN_entry ++ Encode.encodeList subN_jzSkip4.1 subN_jzSkip4.2 ++
        rowsBytes (subN_loop4Body ++ [subN_jnz4] ++ subN_tailCheck ++ [subN_jzSkip1] ++
          subN_tail1Body ++ [subN_jnz1] ++ subN_done ++ [subN_retRow])).toArray⟩ := by
    simp only [ixmp_sub_n_bytes, ixmp_sub_n_rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hvJz4 : subN_jzSkip4.1 ∈ Op.rows ∧ subN_jzSkip4.1.argsOk subN_jzSkip4.2 = true :=
    rowsValid_mem subN_rows_valid subN_jzSkip4 (by simp [ixmp_sub_n_rows])
  have hstepJz4 : ByteEval.step ixmp_sub_n_bytes textBase stE =
      .ok { stE with rip := if UInt64.ofNat (a.size / 4) == 0
        then textBase + UInt64.ofNat subN_offTailC
        else textBase + UInt64.ofNat subN_offLoop4 } := by
    rw [hbytesJz4, byteStep_at _ _ hvJz4.1 hvJz4.2 textBase stE rfl (by have := subN_len_entry_lt; omega)]
    rw [subN_len_jz4]; dsimp only [subN_jzSkip4]
    rw [exec_jcc_eq _ _ 6 stE hzfE]
    have hfall : stE.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat subN_offLoop4 := by
      change textBase + UInt64.ofNat (rowsBytes subN_entry).length + UInt64.ofNat 6 = _
      rw [rip_add_step _ _ _ (by have := subN_len_entry_lt; omega)]; rfl
    have htake : stE.rip + UInt64.ofNat 6 + rel32Disp subN_offLoop4 subN_offTailC =
        textBase + UInt64.ofNat subN_offTailC := by
      rw [hfall, rip_add_rel32_lt _ _ _ hbnds.1 hbnds.2.2.1]
    rw [htake, hfall]
  have hphase2 : ∃ (fuel2 : Nat) (stT : ByteEval.State) (dst1 : Array UInt64) (cf1 : Bool),
      ByteEval.run ixmp_sub_n_bytes textBase fuel2 st0 = .ok stT ∧
      stT.rip = textBase + UInt64.ofNat subN_offTailC ∧
      dst1.size = a.size ∧
      natOfWindow dst1 0 (4 * (a.size / 4)) + natOfWindow b 0 (4 * (a.size / 4)) =
        natOfWindow a 0 (4 * (a.size / 4)) + (if cf1 then 1 else 0) * (2 ^ 64) ^ (4 * (a.size / 4)) ∧
      MemArrayP stT.core.memory dstPtr dst1 PrD ∧
      MemWritable stT.core.memory dstPtr a.size ∧
      MemArray stT.core.memory aPtr a ∧
      MemArray stT.core.memory bPtr b ∧
      stT.core.readReg .rdi = dstPtr + UInt64.ofNat (8 * (4 * (a.size / 4))) ∧
      stT.core.readReg .rsi = aPtr + UInt64.ofNat (8 * (4 * (a.size / 4))) ∧
      stT.core.readReg .rdx = bPtr + UInt64.ofNat (8 * (4 * (a.size / 4))) ∧
      stT.core.readReg .r8 = UInt64.ofNat (a.size % 4) ∧
      stT.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stT.core ∧
      stT.flags.carry = some cf1 ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stT.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
    by_cases hq : a.size / 4 = 0
    · have hrun : ByteEval.run ixmp_sub_n_bytes textBase (subN_entry.length + 1) st0 =
          .ok { stE with rip := textBase + UInt64.ofNat subN_offTailC } := by
        rw [byteRun_add, hrunEntry]; simp [bind, Except.bind, ByteEval.run, hstepJz4, hq]
      refine ⟨subN_entry.length + 1, _, dst, false, hrun, rfl, hszD, ?_, hmD, hwD, hmA, hmB,
        ?_, ?_, ?_, ?_, ?_, ?_, hcfE, fun _ hr => hr⟩
      · simp [hq]
      · simp [stE, hq, readReg_setReg, hrdi]
      · simp [stE, hq, readReg_setReg, hrsi]
      · simp [stE, hq, readReg_setReg, hrdx]
      · simp [stE, readReg_setReg]
      · simp [stE, readReg_setReg]
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stE, readReg_setReg]
    · have hne := u64_ofNat_ne_zero (show 0 < a.size / 4 by omega) (by omega)
      have hrun1 : ByteEval.run ixmp_sub_n_bytes textBase (subN_entry.length + 1) st0 =
          .ok { stE with rip := textBase + UInt64.ofNat subN_offLoop4 } := by
        rw [byteRun_add, hrunEntry]; simp [bind, Except.bind, ByteEval.run, hstepJz4, hne]
      obtain ⟨fuelL, stT, dst1, cf1, hrunL, hripT, hsz1, _, hnat1, hmD1, hwD1, hmA1, hmB1,
              hrdi1, hrsi1, hrdx1, hr81, hrsp1, hcs1, hcf1, hoth1⟩ :=
        run_subN_loop4 textBase dstPtr aPtr bPtr a b hszB hdisjA hdisjB (a.size / 4) 0 dst false
          { stE with rip := textBase + UInt64.ofNat subN_offLoop4 }
          (by omega) (by omega) hszD rfl hmD hwD hmA hmB
          (by simp [stE, readReg_setReg, hrdi])
          (by simp [stE, readReg_setReg, hrsi])
          (by simp [stE, readReg_setReg, hrdx])
          (by simp [stE, readReg_setReg])
          hcfE
      have hcsE : CalleeSavedPreserved st0.core stE.core := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stE, readReg_setReg]
      refine ⟨subN_entry.length + 1 + fuelL, stT, dst1, cf1,
        by rw [byteRun_add, hrun1]; exact hrunL, hripT, hsz1, by simpa using hnat1,
        hmD1, hwD1, hmA1, hmB1, by simpa using hrdi1, by simpa using hrsi1, by simpa using hrdx1,
        by rw [hr81]; simp [stE, readReg_setReg],
        by rw [hrsp1]; simp [stE, readReg_setReg],
        calleeSaved_trans hcsE hcs1,
        hcf1, fun r hr => hoth1 (st0.core.readReg .rsp) r hrspDisj hrspAl hrspNo hr⟩
  obtain ⟨fuel2, stT, dst1, cf1, hrun2, hripT, hsz1, hnat1, hmD1, hwD1, hmA1, hmB1,
          hrdi1, hrsi1, hrdx1, hr81, hrsp1, hcs1, hcf1, hret1⟩ := hphase2
  have hpreTC : (rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4])).length = subN_offTailC := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append, subN_len_jz4, subN_len_jnz4]; rfl
  have hbytesTC : ixmp_sub_n_bytes =
      ⟨(rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4]) ++
        Encode.encodeRowsList subN_tailCheck ++
        rowsBytes ([subN_jzSkip1] ++ subN_tail1Body ++ [subN_jnz1] ++ subN_done ++ [subN_retRow])).toArray⟩ := by
    unfold ixmp_sub_n_bytes ixmp_sub_n_rows
    simp only [rowsBytes_append, List.append_assoc]; rfl
  let stTC : ByteEval.State :=
    { core := (stT.core.setReg .r8 (UInt64.ofNat (a.size % 4) + 1)).setReg .r8 (UInt64.ofNat (a.size % 4))
      rip := textBase + UInt64.ofNat (subN_offTailC + (rowsBytes subN_tailCheck).length)
      flags := {
        carry := some cf1
        zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat (a.size % 4) + 1) 1).zero
        sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat (a.size % 4) + 1) 1).sign
        overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat (a.size % 4) + 1) 1).overflow } }
  have hrunTC : ByteEval.run ixmp_sub_n_bytes textBase subN_tailCheck.length stT = .ok stTC := by
    rw [hbytesTC]
    have hv : ∀ p ∈ subN_tailCheck, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
      fun p hp => rowsValid_mem subN_rows_valid p (by simp [ixmp_sub_n_rows, hp])
    have hl : ∀ p ∈ subN_tailCheck, ∀ s s',
        ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
        s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
      fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp subN_tailC_lin p hp) hx
    have hbdTC : (rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4])).length +
        (Encode.encodeRowsList subN_tailCheck).length < 2 ^ 64 := by
      rw [hpreTC]; change subN_offTailC + (rowsBytes subN_tailCheck).length < 2 ^ 64
      have := subN_len_tailC_lt; omega
    rw [byteRun_seq _ _ subN_tailCheck hv hl textBase stT (by rw [hpreTC]; exact hripT) hbdTC]
    have hseqTC : ∃ ripTC, execScalarSeq subN_tailCheck stT = .ok { stTC with rip := ripTC } := by
      refine ⟨?_, ?_⟩; rotate_left
      unfold subN_tailCheck addN_tailCheck
      step_seq exec_lea64 .r8 _ _ _
      have h1 : (Asm.mBase .r8 1).eval stT.core = UInt64.ofNat (a.size % 4) + 1 := by
        rw [mBase_eval, hr81]; rfl
      rw [h1]
      step_seq exec_dec64 .r8 _ _
      have h2 : (stT.core.setReg .r8 (UInt64.ofNat (a.size % 4) + 1)).readReg .r8 = UInt64.ofNat (a.size % 4) + 1 := by
        simp [readReg_setReg]
      rw [h2, hcf1, show UInt64.ofNat (a.size % 4) + 1 - 1 = UInt64.ofNat (a.size % 4) by simp]
      exact execScalarSeq_nil _
    obtain ⟨ripTC, hseqTC⟩ := hseqTC
    have hripTC := execScalarSeq_rip subN_tailCheck (fun p hp => List.all_eq_true.mp subN_tailC_lin p hp) stT _ hseqTC
    dsimp only at hripTC
    rw [hripT, rip_add_step _ _ _ (by have := subN_len_tailC_lt; omega)] at hripTC
    rw [hseqTC, hripTC]
  have hzfTC : stTC.flags.zero = some (UInt64.ofNat (a.size % 4) == 0) := by
    change (ByteEval.aluFlags .sub .w64 (UInt64.ofNat (a.size % 4) + 1) 1).zero = _
    rw [aluFlags_sub_w64_zero]; simp
  have hbytesJz1 : ixmp_sub_n_bytes =
      ⟨(rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4] ++ subN_tailCheck) ++
        Encode.encodeList subN_jzSkip1.1 subN_jzSkip1.2 ++
        rowsBytes (subN_tail1Body ++ [subN_jnz1] ++ subN_done ++ [subN_retRow])).toArray⟩ := by
    simp only [ixmp_sub_n_bytes, ixmp_sub_n_rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hpreJz1 : (rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4] ++
      subN_tailCheck)).length = subN_offTailC + (rowsBytes subN_tailCheck).length := by
    rw [rowsBytes_append, List.length_append, hpreTC]
  have hvJz1 : subN_jzSkip1.1 ∈ Op.rows ∧ subN_jzSkip1.1.argsOk subN_jzSkip1.2 = true :=
    rowsValid_mem subN_rows_valid subN_jzSkip1 (by simp [ixmp_sub_n_rows])
  have hstepJz1 : ByteEval.step ixmp_sub_n_bytes textBase stTC =
      .ok { stTC with rip := if UInt64.ofNat (a.size % 4) == 0
        then textBase + UInt64.ofNat subN_offDone
        else textBase + UInt64.ofNat subN_offTail1 } := by
    rw [hbytesJz1, byteStep_at _ _ hvJz1.1 hvJz1.2 textBase stTC (by rw [hpreJz1])
        (by rw [hpreJz1]; have := subN_len_tailC_lt; omega)]
    rw [subN_len_jz1]; dsimp only [subN_jzSkip1]
    rw [exec_jcc_eq _ _ 6 stTC hzfTC]
    have hfall : stTC.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat subN_offTail1 := by
      change textBase + UInt64.ofNat (subN_offTailC + (rowsBytes subN_tailCheck).length) + UInt64.ofNat 6 = _
      rw [rip_add_step _ _ _ (by have := subN_len_tailC_lt; omega)]; rfl
    have htake : stTC.rip + UInt64.ofNat 6 + rel32Disp subN_offTail1 subN_offDone =
        textBase + UInt64.ofNat subN_offDone := by
      rw [hfall, rip_add_rel32_lt _ _ _ hbnds.2.2.2.1 hbnds.2.2.2.2.2.1]
    rw [htake, hfall]
  have hcsTC : CalleeSavedPreserved stT.core stTC.core := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stTC, readReg_setReg]
  have hphase3 : ∃ (fuel3 : Nat) (stD : ByteEval.State) (dst2 : Array UInt64) (cf2 : Bool),
      ByteEval.run ixmp_sub_n_bytes textBase fuel3 st0 = .ok stD ∧
      stD.rip = textBase + UInt64.ofNat subN_offDone ∧
      dst2.size = a.size ∧
      natOfWindow dst2 0 a.size + natOfWindow b 0 a.size =
        natOfWindow a 0 a.size + (if cf2 then 1 else 0) * (2 ^ 64) ^ a.size ∧
      MemArrayP stD.core.memory dstPtr dst2 PrD ∧
      MemArray stD.core.memory aPtr a ∧
      MemArray stD.core.memory bPtr b ∧
      stD.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stD.core ∧
      stD.flags.carry = some cf2 ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stD.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
    by_cases hr : a.size % 4 = 0
    · have hrun : ByteEval.run ixmp_sub_n_bytes textBase (fuel2 + subN_tailCheck.length + 1) st0 =
          .ok { stTC with rip := textBase + UInt64.ofNat subN_offDone } := by
        rw [byteRun_add, byteRun_add, hrun2]
        simp [bind, Except.bind, hrunTC, ByteEval.run, hstepJz1, hr]
      have hnEq : 4 * (a.size / 4) = a.size := by omega
      rw [hnEq] at hnat1
      refine ⟨fuel2 + subN_tailCheck.length + 1, _, dst1, cf1, hrun, rfl, hsz1, hnat1,
        hmD1, hmA1, hmB1,
        by rw [← hrsp1]; simp [stTC, readReg_setReg],
        calleeSaved_trans hcs1 hcsTC, rfl, hret1⟩
    · have hne := u64_ofNat_ne_zero (show 0 < a.size % 4 by omega) (by omega)
      have hrunPre : ByteEval.run ixmp_sub_n_bytes textBase (fuel2 + subN_tailCheck.length + 1) st0 =
          .ok { stTC with rip := textBase + UInt64.ofNat subN_offTail1 } := by
        rw [byteRun_add, byteRun_add, hrun2]
        simp [bind, Except.bind, hrunTC, ByteEval.run, hstepJz1, hne]
      obtain ⟨fuelT, stD, dst2, cf2, hrunT, hripD, hsz2, hfr2, hnat2, hmD2, _, hmA2, hmB2,
              hrsp2, hcs2, hcf2, hoth2⟩ :=
        run_subN_tail1 textBase dstPtr aPtr bPtr a b hszB hdisjA hdisjB (a.size % 4) (4 * (a.size / 4)) dst1 cf1
          { stTC with rip := textBase + UInt64.ofNat subN_offTail1 }
          (by omega) (by omega) hsz1 rfl hmD1 hwD1 hmA1 hmB1
          (by simp [stTC, readReg_setReg, hrdi1])
          (by simp [stTC, readReg_setReg, hrsi1])
          (by simp [stTC, readReg_setReg, hrdx1])
          (by simp [stTC, readReg_setReg])
          rfl
      have hnEq : 4 * (a.size / 4) + a.size % 4 = a.size := by omega
      have hnatAll : natOfWindow dst2 0 a.size + natOfWindow b 0 a.size =
          natOfWindow a 0 a.size + (if cf2 then 1 else 0) * (2 ^ 64) ^ a.size := by
        rw [← hnEq, natOfWindow_split dst2 0 (4 * (a.size / 4)) (a.size % 4),
            natOfWindow_split a 0 (4 * (a.size / 4)) (a.size % 4),
            natOfWindow_split b 0 (4 * (a.size / 4)) (a.size % 4), Nat.pow_add]
        simp only [Nat.zero_add]
        have hlow : natOfWindow dst2 0 (4 * (a.size / 4)) = natOfWindow dst1 0 (4 * (a.size / 4)) :=
          natOfWindow_congr dst2 dst1 0 (4 * (a.size / 4)) (fun k _ hk2 => hfr2 k (Or.inl (by omega)))
        rw [hlow]
        have hmul := congrArg ((2 ^ 64) ^ (4 * (a.size / 4)) * ·) hnat2
        simp only [Nat.mul_add] at hmul
        have hc1 : (2 ^ 64) ^ (4 * (a.size / 4)) * ((if cf2 then 1 else 0) * (2 ^ 64) ^ (a.size % 4)) =
            (if cf2 then 1 else 0) * ((2 ^ 64) ^ (4 * (a.size / 4)) * (2 ^ 64) ^ (a.size % 4)) := Nat.mul_left_comm ..
        have hc2 : (2 ^ 64) ^ (4 * (a.size / 4)) * (if cf1 then 1 else 0) =
            (if cf1 then 1 else 0) * (2 ^ 64) ^ (4 * (a.size / 4)) := Nat.mul_comm ..
        omega
      refine ⟨fuel2 + subN_tailCheck.length + 1 + fuelT, stD, dst2, cf2,
        by rw [byteRun_add, hrunPre]; exact hrunT, hripD, hsz2, hnatAll,
        hmD2, hmA2, hmB2,
        by rw [hrsp2]; simp [stTC, readReg_setReg, hrsp1],
        calleeSaved_trans (calleeSaved_trans hcs1 hcsTC) hcs2,
        hcf2, fun r hr => hoth2 (st0.core.readReg .rsp) r hrspDisj hrspAl hrspNo (hret1 r hr)⟩
  obtain ⟨fuel3, stD, dst2, cf2, hrun3, hripD, hsz2, hnatAll, hmD2, hmA2, hmB2,
          hrspD, hcsD, hcfD, hretD⟩ := hphase3
  have hpreDone : (rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4] ++
      subN_tailCheck ++ [subN_jzSkip1] ++ subN_tail1Body ++ [subN_jnz1])).length = subN_offDone := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append,
      subN_len_jz4, subN_len_jnz4, subN_len_jz1, subN_len_jnz1]; rfl
  have hbytesDone : ixmp_sub_n_bytes =
      ⟨(rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4] ++
          subN_tailCheck ++ [subN_jzSkip1] ++ subN_tail1Body ++ [subN_jnz1]) ++
        Encode.encodeRowsList subN_done ++ rowsBytes [subN_retRow]).toArray⟩ := by
    unfold ixmp_sub_n_bytes ixmp_sub_n_rows
    simp only [rowsBytes_append, List.append_assoc]; rfl
  let stR : ByteEval.State :=
    { core := (stD.core.setReg .rax 0).setReg .rax (0 + 0 + if cf2 then 1 else 0)
      rip := textBase + UInt64.ofNat subN_offRet
      flags := ByteEval.adcFlags .w64 0 0 cf2 }
  have hrunDone : ByteEval.run ixmp_sub_n_bytes textBase subN_done.length stD = .ok stR := by
    rw [hbytesDone]
    have hv : ∀ p ∈ subN_done, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
      fun p hp => rowsValid_mem subN_rows_valid p (by simp [ixmp_sub_n_rows, hp])
    have hl : ∀ p ∈ subN_done, ∀ s s',
        ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
        s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
      fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp subN_done_lin p hp) hx
    have hbdD : (rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4] ++
        subN_tailCheck ++ [subN_jzSkip1] ++ subN_tail1Body ++ [subN_jnz1])).length +
        (Encode.encodeRowsList subN_done).length < 2 ^ 64 := by
      rw [hpreDone]; change subN_offDone + (rowsBytes subN_done).length < 2 ^ 64
      have := subN_len_done_lt; omega
    rw [byteRun_seq _ _ subN_done hv hl textBase stD (by rw [hpreDone]; exact hripD) hbdD]
    have hseqD : ∃ ripD, execScalarSeq subN_done stD = .ok { stR with rip := ripD } := by
      refine ⟨?_, ?_⟩; rotate_left
      unfold subN_done addN_done
      step_seq exec_movImm32 .rax 0 _ _
      rw [show (0 : UInt32).toUInt64 = 0 from rfl]
      step_seq exec_adcImm8 .rax 0 cf2 _ _ hcfD
      have hrax0 : (stD.core.setReg .rax 0).readReg .rax = 0 := by simp [readReg_setReg]
      rw [hrax0]
      exact execScalarSeq_nil _
    obtain ⟨ripD, hseqD⟩ := hseqD
    have hripDR := execScalarSeq_rip subN_done (fun p hp => List.all_eq_true.mp subN_done_lin p hp) stD _ hseqD
    dsimp only at hripDR
    rw [hripD, rip_add_step _ _ _ (by have := subN_len_done_lt; omega)] at hripDR
    have hripDR' : ripD = stR.rip := by unfold stR subN_offRet rowsBytes; exact hripDR
    rw [hseqD, hripDR']
  have hrunPre : ByteEval.run ixmp_sub_n_bytes textBase (fuel3 + subN_done.length) st0 = .ok stR := by
    rw [byteRun_add, hrun3]; simp only [Except.bind, hrunDone]
  have hraxR : (stR.core.readReg .rax).toNat = if cf2 then 1 else 0 := by
    simp only [stR, readReg_setReg]; cases cf2 <;> rfl
  have hcsR : CalleeSavedPreserved stD.core stR.core := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stR, readReg_setReg]
  refine ⟨fuel3 + subN_done.length, stR, dst2, hrunPre, rfl,
    by simp [stR, readReg_setReg, hrspD],
    calleeSaved_trans hcsD hcsR,
    hsz2, by rw [hraxR]; cases cf2 <;> decide,
    by rw [hraxR]; exact hnatAll, hmD2, hmA2, hmB2, hretD⟩

/-- **Full Machine-Code Refinement Theorem for `ixmp_sub_n` (over `X86.Spec.specRun`)**. -/
theorem ixmp_sub_n_spec (textBase dstPtr aPtr bPtr retAddr : Word)
    (dst a b : Array UInt64) (st0 : ByteEval.State)
    (hszD : dst.size = a.size) (hszB : b.size = a.size)
    (hdisjA : DisjointRanges dstPtr a.size aPtr a.size)
    (hdisjB : DisjointRanges dstPtr a.size bPtr a.size)
    (hrip0 : st0.rip = textBase)
    (hmD : MemArray st0.core.memory dstPtr dst) (hwD : MemWritable st0.core.memory dstPtr a.size)
    (hmA : MemArray st0.core.memory aPtr a) (hmB : MemArray st0.core.memory bPtr b)
    (hrdi : st0.core.readReg .rdi = dstPtr) (hrsi : st0.core.readReg .rsi = aPtr)
    (hrdx : st0.core.readReg .rdx = bPtr) (hrcx : st0.core.readReg .rcx = UInt64.ofNat a.size)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : dstPtr.toNat + 8 * a.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ dstPtr.toNat)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State) (dst' : Array UInt64),
      Spec.specRun ixmp_sub_n_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      dst'.size = a.size ∧
      (stF.core.readReg .rax).toNat ≤ 1 ∧
      natOfWindow dst' 0 a.size + natOfWindow b 0 a.size =
        natOfWindow a 0 a.size + (stF.core.readReg .rax).toNat * (2 ^ 64) ^ a.size ∧
      MemArray stF.core.memory dstPtr dst' ∧
      MemArray stF.core.memory aPtr a ∧
      MemArray stF.core.memory bPtr b := by
  have hbnds := subN_off_bounds
  obtain ⟨fuelB, stR, dst', hrunB, hripR, hrspR, hcsR, hsz', hraxLe, hnat, hmD', hmA', hmB', hretPres⟩ :=
    ixmp_sub_n_body textBase dstPtr aPtr bPtr dst a b st0 hszD hszB hdisjA hdisjB hrip0
      hmD.toP hwD hmA hmB hrdi hrsi hrdx hrcx hrspAl hrspNo hrspDisj
  have hpreRet : (rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4] ++
      subN_tailCheck ++ [subN_jzSkip1] ++ subN_tail1Body ++ [subN_jnz1] ++ subN_done)).length = subN_offRet := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append,
      subN_len_jz4, subN_len_jnz4, subN_len_jz1, subN_len_jnz1]; rfl
  have hbytesRet : ixmp_sub_n_bytes =
      ⟨(rowsBytes (subN_entry ++ [subN_jzSkip4] ++ subN_loop4Body ++ [subN_jnz4] ++
          subN_tailCheck ++ [subN_jzSkip1] ++ subN_tail1Body ++ [subN_jnz1] ++ subN_done) ++
        Encode.encodeList subN_retRow.1 subN_retRow.2 ++ []).toArray⟩ := by
    simp only [ixmp_sub_n_bytes, ixmp_sub_n_rows, rowsBytes_append, rowsBytes_singleton, List.append_nil, List.append_assoc]
  have hvRet : subN_retRow.1 ∈ Op.rows ∧ subN_retRow.1.argsOk subN_retRow.2 = true :=
    rowsValid_mem subN_rows_valid subN_retRow (by simp [ixmp_sub_n_rows])
  have hstepRet : ByteEval.step ixmp_sub_n_bytes textBase stR =
      .ok { stR with core := stR.core.setReg .rsp (stR.core.readReg .rsp + 8), rip := retAddr } := by
    rw [hbytesRet, byteStep_at _ [] hvRet.1 hvRet.2 textBase stR (by rw [hpreRet]; exact hripR)
        (by rw [hpreRet]; omega)]
    dsimp only [subN_retRow]
    exact exec_ret retAddr _ stR (by rw [hrspR]; exact hretPres retAddr hret)
  let stF : ByteEval.State := { stR with core := stR.core.setReg .rsp (stR.core.readReg .rsp + 8), rip := retAddr }
  have hrunAll : ByteEval.run ixmp_sub_n_bytes textBase (fuelB + 1) st0 = .ok stF := by
    rw [byteRun_add, hrunB]; simp [bind, Except.bind, ByteEval.run, hstepRet, stF]
  have hcsF : CalleeSavedPreserved stR.core stF.core := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stF, readReg_setReg]
  refine ⟨fuelB + 1, stF, dst', specRun_of_byteRun hrunAll, rfl,
    by simp [stF, readReg_setReg, hrspR], calleeSaved_trans hcsR hcsF, hsz',
    by simpa [stF, readReg_setReg] using hraxLe, by simpa [stF, readReg_setReg] using hnat,
    hmD'.toMemArray, hmA', hmB'⟩

/-- **Direct Bit-Exact Refinement of `IxMP.Mpn.subW`**. -/
theorem ixmp_sub_n_refines_subW (w dst' : Array UInt64) (d a b n : Nat) (borrowOut : UInt64)
    (hd : d + n < w.size) (ha : a + n ≤ w.size) (hb : b + n ≤ w.size)
    (hda : d ≤ a ∨ a + n ≤ d) (hdb : d ≤ b ∨ b + n ≤ d)
    (hsz : dst'.size = w.size)
    (hframe : ∀ k, k < d ∨ d + n < k → limbAt dst' k = limbAt w k)
    (hborrow : limbAt dst' (d + n) = borrowOut)
    (hbLe : borrowOut.toNat ≤ 1)
    (hval : natOfWindow dst' d n + natOfWindow w b n =
      natOfWindow w a n + borrowOut.toNat * (2 ^ 64) ^ n) :
    dst' = IxMP.Mpn.subW w d a b (a + n) 0 := by
  have hspec := IxMP.Mpn.subW_spec n w d a b (a + n) 0 rfl (by decide) hd ha hb hda hdb
  obtain ⟨hszW, hfrW, hbW, hvalW⟩ := hspec
  rw [UInt64.toNat_zero, Nat.add_zero] at hvalW
  have hlt1 := natOfWindow_lt dst' d n
  have hlt2 := natOfWindow_lt (subW w d a b (a + n) 0) d n
  have hpos : 0 < (2 ^ 64) ^ n := Nat.pow_pos (by decide)
  have hbEq : borrowOut.toNat = (limbAt (subW w d a b (a + n) 0) (d + n)).toNat := by
    by_cases h1 : borrowOut.toNat = 0
    · by_cases h2 : (limbAt (subW w d a b (a + n) 0) (d + n)).toNat = 0
      · omega
      · have h2' : (limbAt (subW w d a b (a + n) 0) (d + n)).toNat = 1 := by omega
        rw [h1, Nat.zero_mul, Nat.add_zero] at hval
        rw [h2', Nat.one_mul] at hvalW
        omega
    · have h1' : borrowOut.toNat = 1 := by omega
      by_cases h2 : (limbAt (subW w d a b (a + n) 0) (d + n)).toNat = 0
      · rw [h1', Nat.one_mul] at hval
        rw [h2, Nat.zero_mul, Nat.add_zero] at hvalW
        omega
      · omega
  have hwinEq : natOfWindow dst' d n = natOfWindow (subW w d a b (a + n) 0) d n := by
    rw [hbEq] at hval; omega
  apply array_eq_of_natOfWindow_eq (hsz.trans hszW.symm) d (n + 1) (by omega)
  · intro k hk
    rw [hframe k (by omega), hfrW k (by omega)]
  · rw [natOfWindow_split dst' d n 1, natOfWindow_split (subW w d a b (a + n) 0) d n 1]
    have h1 : natOfWindow dst' (d + n) 1 = borrowOut.toNat := by
      rw [natOfWindow_succ, natOfWindow_zero, hborrow]; omega
    have h2 : natOfWindow (subW w d a b (a + n) 0) (d + n) 1 =
        (limbAt (subW w d a b (a + n) 0) (d + n)).toNat := by
      rw [natOfWindow_succ, natOfWindow_zero]; omega
    rw [h1, h2, hwinEq, hbEq]

end IxCC.X86.IxMP.LimbKernels
