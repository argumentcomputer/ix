import IxCCSdm.Bridge

/-!
# Foundational Lemmas for `ixcc_matches_sdm` Equivalence Proofs (`IxCCSdm.Proofs.Core`)

Layer L0/L1 lemmas for symbolically executing translated Intel SDM XML code (`IxCCSdm.Spec`)
and connecting its state updates, flags, GPRs, XMM/YMM/ZMM registers, and arithmetic primitives
(`Spec.Add`, `Subtract`, `Merge_GPR`, `Read_GPR`, `Write_GPR`, `Read_ZMM`, `Write_ZMM`,
`Read_Mask`) to `IxCC.X86.Spec.Deterministic`, `IxCC.X86.Avx2`, and `IxCC.X86.Avx2.Avx512`.

All proofs use strictly `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero
`native_decide`, zero `bv_decide`).
-/

set_option autoImplicit false

namespace IxCCSdm.Proofs

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Spec
open IxCCSdm
open IxCCSdm.Spec

/-! ## Outcome & Monad Plumbing -/

@[simp] theorem Outcome.bind_ok {α β} (a : α) (f : α → Outcome β) :
    (Outcome.ok a).bind f = f a := rfl
@[simp] theorem Outcome.bind_exc {α β} (v : Int) (f : α → Outcome β) :
    (Outcome.exc v).bind f = .exc v := rfl
@[simp] theorem Outcome.bind_fail {α β} (m : String) (f : α → Outcome β) :
    (Outcome.fail m).bind f = .fail m := rfl
@[simp] theorem Outcome.bind_choose {α β} (w : Nat) (k : BitVec w → Outcome α) (f : α → Outcome β) :
    (Outcome.choose w k).bind f = .choose w (fun x => (k x).bind f) := rfl
@[simp] theorem Outcome.bind_eq {α β} (x : Outcome α) (f : α → Outcome β) :
    x >>= f = x.bind f := rfl
@[simp] theorem Outcome.pure_eq {α} (a : α) : (pure a : Outcome α) = .ok a := rfl

theorem Outcome.All_bind_of {α β} {x : Outcome α} {Q : α → Prop}
    {f : α → Outcome β} {P : β → Prop}
    (hx : x.All Q) (hf : ∀ a, Q a → (f a).All P) : (x.bind f).All P :=
  (Outcome.All_bind x f P).mpr (Outcome.All_imp hx hf)

theorem Outcome.bind_assoc {α β γ} (x : Outcome α) (f : α → Outcome β) (g : β → Outcome γ) :
    (x.bind f).bind g = x.bind (fun a => (f a).bind g) := by
  induction x with
  | ok _ => rfl
  | exc _ => rfl
  | fail _ => rfl
  | choose _ _ ih => simp only [Outcome.bind, ih]

@[simp] theorem run_get (σ : St) : (get : M St).run σ = .ok (σ, σ) := rfl
@[simp] theorem run_set (σ σ' : St) : (set σ' : M PUnit).run σ = .ok (⟨⟩, σ') := rfl
@[simp] theorem run_modify (σ : St) (f : St → St) : (modify f : M PUnit).run σ = .ok (⟨⟩, f σ) := rfl
@[simp] theorem run_pure {α} (σ : St) (a : α) : (pure a : M α).run σ = .ok (a, σ) := rfl
@[simp] theorem run_StateT_pure {α} (σ : St) (a : α) : (StateT.pure a : M α).run σ = .ok (a, σ) := rfl
@[simp] theorem run_lift_ok {α} (σ : St) (a : α) :
    (liftM (Outcome.ok a) : M α).run σ = .ok (a, σ) := rfl
@[simp] theorem run_lift_ok' {α} (σ : St) (a : α) :
    (StateT.lift (Outcome.ok a) : M α).run σ = .ok (a, σ) := rfl
@[simp] theorem run_bind {α β} (x : M α) (f : α → M β) (σ : St) :
    (x >>= f).run σ = (x.run σ).bind (fun p => (f p.1).run p.2) := rfl
@[simp] theorem run_liftM_unspec (w : Int) (σ : St) :
    (liftM (Isa.unspec w) : M Bits).run σ = Outcome.choose w.toNat (fun v => .ok (⟨w.toNat, v⟩, σ)) := rfl
@[simp] theorem run_liftM_unspec_1 (σ : St) :
    (liftM (Isa.unspec (1 : Int)) : M Bits).run σ = Outcome.choose 1 (fun v => .ok (⟨1, v⟩, σ)) := rfl
@[simp] theorem run_liftM_raise {α} (σ : St) (v : Int) :
    (liftM (Isa.raise v) : M α).run σ = .exc v := rfl
@[simp] theorem run_RFLAGS (σ : St) : RFLAGS.run σ = .ok (⟨64, σ.rflags⟩, σ) := rfl
@[simp] theorem run_Branch_Taken (σ : St) : Branch_Taken.run σ = .ok (σ.branchTaken, σ) := rfl
@[simp] theorem run_Branch_Taken_write (σ : St) (b : Bool) :
    (Branch_Taken_write b).run σ = .ok ((), { σ with branchTaken := b }) := rfl
@[simp] theorem run_Next_IP (σ : St) : Next_IP.run σ = .ok (⟨64, σ.nextIp⟩, σ) := rfl
@[simp] theorem run_CS (σ : St) : CS.run σ = .ok (σ.cs, σ) := rfl
@[simp] theorem run_CR0 (σ : St) : CR0.run σ = .ok (⟨64, σ.cr0⟩, σ) := rfl
@[simp] theorem run_CR4 (σ : St) : CR4.run σ = .ok (⟨64, σ.cr4⟩, σ) := rfl
@[simp] theorem run_EFER (σ : St) : IA32_EFER.run σ = .ok (⟨64, σ.efer⟩, σ) := rfl
@[simp] theorem run_XCR0 (σ : St) : XCR0.run σ = .ok (⟨64, σ.xcr0⟩, σ) := rfl
@[simp] theorem run_MXCSR (σ : St) : MXCSR.run σ = .ok (⟨32, σ.mxcsr⟩, σ) := rfl

@[simp] theorem Bits.as_mk (n : Nat) (v : BitVec n) : Bits.as n ⟨n, v⟩ = .ok v := by
  simp [Bits.as]

@[simp] theorem run_RFLAGS_write (σ : St) (v : BitVec 64) :
    (RFLAGS_write ⟨64, v⟩).run σ = .ok ((), { σ with rflags := v }) := by
  simp [RFLAGS_write, StateT.run, Bits.as_mk]; rfl

@[simp] theorem run_Next_IP_write (σ : St) (v : BitVec 64) :
    (Next_IP_write ⟨64, v⟩).run σ = .ok ((), { σ with nextIp := v }) := by
  simp [Next_IP_write, StateT.run, Bits.as_mk]; rfl

@[simp] theorem run_RIP_write (σ : St) (v : BitVec 64) :
    (RIP_write ⟨64, v⟩).run σ = .ok ((), { σ with rip := v }) := by
  simp [RIP_write, StateT.run, Bits.as_mk]; rfl

/-! ## `Bits` & `Isa` Simplification Lemmas -/

@[simp] theorem IsaEq.eq_decide {α} [DecidableEq α] (a b : α) :
    @IsaEq.eq α instIsaEqOfDecidableEq a b = decide (a = b) := rfl
@[simp] theorem IsaEq.eq_bits (a b : Bits) : IsaEq.eq a b = decide (a = b) := rfl
@[simp] theorem Bits.mk_inj {w : Nat} (v v' : BitVec w) :
    (⟨w, v⟩ : Bits) = ⟨w, v'⟩ ↔ v = v' := by
  constructor <;> intro h <;> cases h <;> rfl
@[simp] theorem Isa.Unsigned_mk {w} (v : BitVec w) : Isa.Unsigned ⟨w, v⟩ = (v.toNat : Int) := rfl
@[simp] theorem Isa.Signed_mk {w} (v : BitVec w) : Isa.Signed ⟨w, v⟩ = v.toInt := rfl
@[simp] theorem Isa.Bit_eq (c : Bool) : Isa.Bit c = ⟨1, BitVec.ofBool c⟩ := by cases c <;> rfl
@[simp] theorem Isa.Is_Zero_mk {w} (v : BitVec w) : Isa.Is_Zero ⟨w, v⟩ = (v == 0) := rfl
@[simp] theorem Isa.Zero_mk (w : Nat) : Isa.Zero (w : Int) = ⟨w, 0#w⟩ := rfl
@[simp] theorem Isa.bv_mk (w : Nat) (v : Nat) : Isa.bv w v = ⟨w, BitVec.ofNat w v⟩ := rfl
@[simp] theorem Sliceable.slice_mk {n} (x : BitVec n) (lo w : Int) :
    Sliceable.slice (⟨n, x⟩ : Bits) lo w = ⟨w.toNat, (x >>> lo.toNat).setWidth w.toNat⟩ := rfl
@[simp] theorem Sliceable.slice_int (x : Int) (lo w : Int) :
    Sliceable.slice x lo w = ⟨w.toNat, BitVec.ofInt w.toNat (x >>> lo.toNat)⟩ := rfl
@[simp] theorem Isa.setSlice_mk {n} (x : BitVec n) (lo w : Int) (v : Bits) :
    Isa.setSlice ⟨n, x⟩ lo w v =
      ⟨n, (x &&& ~~~((BitVec.allOnes w.toNat).setWidth n <<< lo.toNat)) |||
          ((v.v.setWidth w.toNat).setWidth n <<< lo.toNat)⟩ := rfl
@[simp] theorem Bits.add_mk {n} (a b : BitVec n) : (⟨n, a⟩ : Bits) + ⟨n, b⟩ = ⟨n, a + b⟩ := by
  simp [HAdd.hAdd, Bits.same]
@[simp] theorem Bits.sub_mk {n} (a b : BitVec n) : (⟨n, a⟩ : Bits) - ⟨n, b⟩ = ⟨n, a - b⟩ := by
  simp [HSub.hSub, Bits.same]
@[simp] theorem Bits.mul_mk {n} (a b : BitVec n) : (⟨n, a⟩ : Bits) * ⟨n, b⟩ = ⟨n, a * b⟩ := by
  simp [HMul.hMul, Bits.same]
@[simp] theorem Logic.and_bits {n} (a b : BitVec n) :
    Logic.and (⟨n, a⟩ : Bits) ⟨n, b⟩ = ⟨n, a &&& b⟩ := by
  simp [Logic.and, Bits.and, Bits.same]
@[simp] theorem Logic.or_bits {n} (a b : BitVec n) :
    Logic.or (⟨n, a⟩ : Bits) ⟨n, b⟩ = ⟨n, a ||| b⟩ := by
  simp [Logic.or, Bits.or, Bits.same]
@[simp] theorem Logic.xor_bits {n} (a b : BitVec n) :
    Logic.xor (⟨n, a⟩ : Bits) ⟨n, b⟩ = ⟨n, a ^^^ b⟩ := by
  simp [Logic.xor, Bits.xor, Bits.same]
@[simp] theorem Logic.not_bits {n} (a : BitVec n) :
    Logic.not (⟨n, a⟩ : Bits) = ⟨n, ~~~a⟩ := rfl
@[simp] theorem Logic.and_bool (a b : Bool) : Logic.and a b = (a && b) := rfl
@[simp] theorem Logic.or_bool (a b : Bool) : Logic.or a b = (a || b) := rfl
@[simp] theorem Logic.not_bool (a : Bool) : Logic.not a = !a := rfl

@[simp] theorem BitVec.setWidth_one_ushiftRight_msb {n} (x : BitVec n) :
    (x >>> (n - 1)).setWidth 1 = BitVec.ofBool x.msb := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 := by omega
  subst this
  simp [BitVec.msb_eq_getLsbD_last]

theorem slice_msb {n : Nat} (hn : 0 < n) (x : BitVec n) :
    Sliceable.slice (⟨n, x⟩ : Bits) ((n : Int) - (1 : Int)) (1 : Int) = ⟨1, BitVec.ofBool x.msb⟩ := by
  have h1 : ((n : Int) - 1).toNat = n - 1 := by omega
  simp [Sliceable.slice_mk, h1]

theorem slice_bit {n : Nat} (x : BitVec n) (i : Nat) :
    Sliceable.slice (⟨n, x⟩ : Bits) (i : Int) (1 : Int) = ⟨1, BitVec.ofBool (x.getLsbD i)⟩ := by
  simp only [Sliceable.slice_mk, Int.toNat_natCast, Int.toNat_one, Bits.mk_inj]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have : k = 0 := by omega
  subst this
  simp [BitVec.getLsbD_ushiftRight]

theorem setWidth_one (x : BitVec 1) : x.setWidth 1 = BitVec.ofBool (x.getLsbD 0) := by
  revert x; decide

@[simp] theorem getLsbD_ofBool_0 (b : Bool) : (BitVec.ofBool b).getLsbD 0 = b := by
  cases b <;> rfl

theorem u64_shiftRight_toBitVec (x y : UInt64) (hy : y.toNat < 64) :
    (x >>> y).toBitVec = x.toBitVec >>> y.toNat := by
  rw [UInt64.toBitVec_shiftRight]
  change x.toBitVec >>> (y.toBitVec % 64#64).toNat = x.toBitVec >>> y.toNat
  have h : (y.toBitVec % 64#64).toNat = y.toNat := by
    rw [BitVec.toNat_umod]; change y.toNat % 64 = y.toNat; exact Nat.mod_eq_of_lt hy
  rw [h]

theorem u64_shiftLeft_toBitVec (x y : UInt64) (hy : y.toNat < 64) :
    (x <<< y).toBitVec = x.toBitVec <<< y.toNat := by
  rw [UInt64.toBitVec_shiftLeft]
  change x.toBitVec <<< (y.toBitVec % 64#64).toNat = x.toBitVec <<< y.toNat
  have h : (y.toBitVec % 64#64).toNat = y.toNat := by
    rw [BitVec.toNat_umod]; change y.toNat % 64 = y.toNat; exact Nat.mod_eq_of_lt hy
  rw [h]

/-! ## `setFlag` & `FlagsRefine` -/

/-- `RFLAGS` with bit `i` replaced by `c`. -/
def setFlag (i : Nat) (c : Bool) (r : BitVec 64) : BitVec 64 :=
  (r &&& ~~~((BitVec.allOnes 1).setWidth 64 <<< i)) ||| ((BitVec.ofBool c).setWidth 64 <<< i)

theorem setFlag_getLsbD (i j : Nat) (c : Bool) (r : BitVec 64) (hi : i < 64) :
    (setFlag i c r).getLsbD j = if j = i then c else r.getLsbD j := by
  by_cases hj : j < 64
  · simp only [setFlag, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
    by_cases h : j = i
    · subst h; simp
    · simp only [h, ite_false]
      by_cases hl : j < i
      · simp [hl]
      · have : j - i ≠ 0 := by omega
        simp [hl, BitVec.getLsbD_ofBool, this]
  · have h1 : j ≠ i := by omega
    simp only [h1, ite_false]
    rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

theorem setSlice_bit (r : BitVec 64) (i : Nat) (x : BitVec 1) :
    Isa.setSlice (⟨64, r⟩ : Bits) (i : Int) 1 ⟨1, x⟩ = ⟨64, setFlag i (x.getLsbD 0) r⟩ := by
  simp only [Isa.setSlice_mk, setFlag, Int.toNat_natCast, Int.toNat_one, setWidth_one]

theorem setSlice_Bit (r : BitVec 64) (i : Nat) (b : Bool) :
    Isa.setSlice (⟨64, r⟩ : Bits) (i : Int) 1 (Isa.Bit b) = ⟨64, setFlag i b r⟩ := by
  cases b <;> exact setSlice_bit r i _

theorem setSlice_bv1 (r : BitVec 64) (i : Nat) (b : Bool) :
    Isa.setSlice (⟨64, r⟩ : Bits) (i : Int) 1 ⟨1, BitVec.ofBool b⟩ = ⟨64, setFlag i b r⟩ := by
  cases b <;> exact setSlice_bit r i _

/-- `RFLAGS` with the 6 standard status flags (`CF`, `PF`, `AF`, `ZF`, `SF`, `OF`) updated. -/
def setStatus (r : BitVec 64) (cf pf af zf sf of_ : Bool) : BitVec 64 :=
  r |> setFlag 11 of_ |> setFlag 7 sf |> setFlag 6 zf |> setFlag 4 af |> setFlag 2 pf |> setFlag 0 cf

theorem setStatus_eq (r : BitVec 64) (cf pf af zf sf of_ : Bool) :
    setFlag 0 cf (setFlag 2 pf (setFlag 4 af (setFlag 6 zf (setFlag 7 sf (setFlag 11 of_ r))))) =
      setStatus r cf pf af zf sf of_ := rfl

theorem length_takeWhile_le {α : Type} (p : α → Bool) : ∀ l : List α, (l.takeWhile p).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.takeWhile_cons]
    split
    · simp only [List.length_cons]; exact Nat.succ_le_succ (length_takeWhile_le p xs)
    · exact Nat.zero_le _

theorem archBv_ofBool (w : Width) (b : Bool) :
    BitVec.ofNat w.bits (if b then 1 else 0) = archBv w (if b then 1 else 0) := by
  cases b <;> cases w <;> decide

theorem setStatus_getLsbD_0 (r : BitVec 64) (cf pf af zf sf of_ : Bool) :
    (setStatus r cf pf af zf sf of_).getLsbD 0 = cf := by
  unfold setStatus
  rw [setFlag_getLsbD 0 0 _ _ (by decide)]; rfl

theorem setStatus_getLsbD_6 (r : BitVec 64) (cf pf af zf sf of_ : Bool) :
    (setStatus r cf pf af zf sf of_).getLsbD 6 = zf := by
  unfold setStatus
  rw [setFlag_getLsbD 0 6 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 2 6 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 4 6 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 6 6 _ _ (by decide), ite_eq_left rfl]

theorem setStatus_getLsbD_7 (r : BitVec 64) (cf pf af zf sf of_ : Bool) :
    (setStatus r cf pf af zf sf of_).getLsbD 7 = sf := by
  unfold setStatus
  rw [setFlag_getLsbD 0 7 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 2 7 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 4 7 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 6 7 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 7 7 _ _ (by decide), ite_eq_left rfl]

theorem setStatus_getLsbD_11 (r : BitVec 64) (cf pf af zf sf of_ : Bool) :
    (setStatus r cf pf af zf sf of_).getLsbD 11 = of_ := by
  unfold setStatus
  rw [setFlag_getLsbD 0 11 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 2 11 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 4 11 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 6 11 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 7 11 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 11 11 _ _ (by decide), ite_eq_left rfl]

theorem setStatus_getLsbD_18 (r : BitVec 64) (cf pf af zf sf of_ : Bool) :
    (setStatus r cf pf af zf sf of_).getLsbD 18 = r.getLsbD 18 := by
  unfold setStatus
  rw [setFlag_getLsbD 0 18 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 2 18 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 4 18 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 6 18 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 7 18 _ _ (by decide), ite_eq_right (by decide),
      setFlag_getLsbD 11 18 _ _ (by decide), ite_eq_right (by decide)]

theorem flagsRefine_setStatus (r : BitVec 64) (cf pf af zf sf of_ : Bool) :
    FlagsRefine { carry := some cf, zero := some zf, sign := some sf, overflow := some of_ }
      (setStatus r cf pf af zf sf of_) :=
  { cf  := fun _ h => by cases h; exact setStatus_getLsbD_0 r cf pf af zf sf of_
    zf  := fun _ h => by cases h; exact setStatus_getLsbD_6 r cf pf af zf sf of_
    sf  := fun _ h => by cases h; exact setStatus_getLsbD_7 r cf pf af zf sf of_
    of_ := fun _ h => by cases h; exact setStatus_getLsbD_11 r cf pf af zf sf of_ }

theorem flagsRefine_empty (r : BitVec 64) : FlagsRefine {} r :=
  { cf := nofun, zf := nofun, sf := nofun, of_ := nofun }

/-! ## `Inv` & 64-Bit Mode Lemmas -/

theorem In_64Bit_Mode_run (σ : St) (h : Inv σ) :
    In_64Bit_Mode.run σ = .ok (true, σ) := by
  obtain ⟨d, hd, hS, hCode, hL, hD⟩ := h.cs64
  have hLMA : IA32_EFER_Type.LMA ⟨64, σ.efer⟩ = Isa.bv 1 1 := by
    simp only [IA32_EFER_Type.LMA, show ((10 : Int)) = ((10 : Nat) : Int) from rfl, slice_bit, h.longMode.2]
    rfl
  have hS1 : Segment_Descriptor.S ⟨64, d⟩ = Isa.bv 1 1 := by
    simp only [Segment_Descriptor.S, show ((44 : Int)) = ((44 : Nat) : Int) from rfl, slice_bit, hS]; rfl
  have hC1 : Segment_Descriptor.Code ⟨64, d⟩ = Isa.bv 1 1 := by
    simp only [Segment_Descriptor.Code, show ((43 : Int)) = ((43 : Nat) : Int) from rfl, slice_bit, hCode]; rfl
  have hL1 : Segment_Descriptor.L ⟨64, d⟩ = Isa.bv 1 1 := by
    simp only [Segment_Descriptor.L, show ((53 : Int)) = ((53 : Nat) : Int) from rfl, slice_bit, hL]; rfl
  have hD0 : Segment_Descriptor.D ⟨64, d⟩ = Isa.bv 1 0 := by
    simp only [Segment_Descriptor.D, show ((54 : Int)) = ((54 : Nat) : Int) from rfl, slice_bit,
      Bool.eq_false_iff.mpr hD]; rfl
  simp only [In_64Bit_Mode, Is_64Bit_Code_Segment, Is_Code_Segment, Id.run, pure,
    run_bind, run_CS, run_EFER, Outcome.bind, hd, hLMA, hS1, hC1, hL1, hD0,
    IsaEq.eq_bits, Logic.and_bool, decide_true, Bool.and_true]
  rfl

theorem Data_Size_Of_Current_Mode_run (σ : St) (h : Inv σ) :
    Data_Size_Of_Current_Mode.run σ = .ok (64, σ) := by
  obtain ⟨d, hd, hS, hCode, hL, hD⟩ := h.cs64
  have hLMA : IA32_EFER_Type.LMA ⟨64, σ.efer⟩ = Isa.bv 1 1 := by
    simp only [IA32_EFER_Type.LMA, show ((10 : Int)) = ((10 : Nat) : Int) from rfl, slice_bit, h.longMode.2]
    rfl
  have hS1 : Segment_Descriptor.S ⟨64, d⟩ = Isa.bv 1 1 := by
    simp only [Segment_Descriptor.S, show ((44 : Int)) = ((44 : Nat) : Int) from rfl, slice_bit, hS]; rfl
  have hC1 : Segment_Descriptor.Code ⟨64, d⟩ = Isa.bv 1 1 := by
    simp only [Segment_Descriptor.Code, show ((43 : Int)) = ((43 : Nat) : Int) from rfl, slice_bit, hCode]; rfl
  have hL1 : Segment_Descriptor.L ⟨64, d⟩ = Isa.bv 1 1 := by
    simp only [Segment_Descriptor.L, show ((53 : Int)) = ((53 : Nat) : Int) from rfl, slice_bit, hL]; rfl
  have hD0 : Segment_Descriptor.D ⟨64, d⟩ = Isa.bv 1 0 := by
    simp only [Segment_Descriptor.D, show ((54 : Int)) = ((54 : Nat) : Int) from rfl, slice_bit,
      Bool.eq_false_iff.mpr hD]; rfl
  simp only [Data_Size_Of_Current_Mode, Is_64Bit_Code_Segment, Is_Code_Segment, Id.run, pure,
    run_bind, run_CS, run_EFER, Outcome.bind, hd, hLMA, hS1, hC1, hL1, hD0,
    IsaEq.eq_bits, Logic.and_bool, decide_true, Bool.and_true]
  rfl

theorem _root_.IxCCSdm.Inv.with_rflags {σ : St} (h : Inv σ) {r : BitVec 64}
    (hac : r.getLsbD 18 = σ.rflags.getLsbD 18) : Inv { σ with rflags := r } :=
  { h with noAlignmentCheck := by rw [hac]; exact h.noAlignmentCheck }

theorem _root_.IxCCSdm.Inv.with_gpr {σ : St} (h : Inv σ) (g : Fin 32 → BitVec 64) : Inv { σ with gpr := g } :=
  { h with }

theorem _root_.IxCCSdm.Inv.with_zmm {σ : St} (h : Inv σ) (z : Fin 32 → BitVec 512) : Inv { σ with zmm := z } :=
  { h with }

theorem _root_.IxCCSdm.Inv.with_rip {σ : St} (h : Inv σ) (rip nip : BitVec 64) :
    Inv { σ with rip := rip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 } :=
  { h with }

theorem u64_ofNat_toBitVec (n : Nat) : (UInt64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl

theorem bool_eq_of_iff {a b : Bool} (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

/-! ## `Spec.Add` and `Subtract` Exact Characterizations -/

theorem BitVec.ofInt_natCast (n k : Nat) : BitVec.ofInt n (k : Int) = BitVec.ofNat n k := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem add_toNat_eq (w : Width) (a b : BitVec w.bits) (cin : Bool) :
    (a + b + BitVec.ofNat w.bits (if cin then 1 else 0)).toNat =
      (a.toNat + b.toNat + (if cin then 1 else 0)) % 2 ^ w.bits := by
  have h1lt : 1 < 2 ^ w.bits := by cases w <;> decide
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  cases cin
  · simp [Nat.add_mod]
  · simp [Nat.mod_eq_of_lt h1lt, Nat.add_mod]

theorem Add_exact (w : Width) (a b : BitVec w.bits) (cin : Bool) :
    let cNat : Nat := if cin then 1 else 0
    let cInt : Int := if cin then 1 else 0
    let res := a + b + BitVec.ofNat w.bits cNat
    let cf := decide (2 ^ w.bits ≤ a.toNat + b.toNat + cNat)
    let of_ := decide (res.toInt ≠ a.toInt + b.toInt + cInt)
    ∃ af : Bool,
      Spec.Add ⟨w.bits, a⟩ ⟨w.bits, b⟩ ⟨1, BitVec.ofBool cin⟩ =
        (⟨w.bits, res⟩, ⟨1, BitVec.ofBool cf⟩, ⟨1, BitVec.ofBool of_⟩, ⟨1, BitVec.ofBool af⟩) := by
  have hcInt : ((BitVec.ofBool cin).toNat : Int) = if cin then 1 else 0 := by cases cin <;> rfl
  have hres : BitVec.ofInt w.bits (((a.toNat : Int) + (b.toNat : Int)) + ((BitVec.ofBool cin).toNat : Int)) =
      a + b + BitVec.ofNat w.bits (if cin then 1 else 0) := by
    rw [hcInt]
    have hsum : ((a.toNat : Int) + (b.toNat : Int)) + (if cin then (1 : Int) else 0) =
        ((a.toNat + b.toNat + (if cin then 1 else 0) : Nat) : Int) := by
      cases cin <;> simp <;> omega
    rw [hsum, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [add_toNat_eq]
    simp [BitVec.toNat_ofNat]
  have hcf : (if decide ((((a + b + BitVec.ofNat w.bits (if cin then 1 else 0)).toNat : Int) =
        ((a.toNat : Int) + (b.toNat : Int)) + ((BitVec.ofBool cin).toNat : Int)))
      then Isa.bv 1 0 else Isa.bv 1 1) =
      ⟨1, BitVec.ofBool (decide (2 ^ w.bits ≤ a.toNat + b.toNat + (if cin then 1 else 0)))⟩ := by
    rw [hcInt]
    have htoNat := add_toNat_eq w a b cin
    by_cases hlt : a.toNat + b.toNat + (if cin then 1 else 0) < 2 ^ w.bits
    · have hmod : (a.toNat + b.toNat + (if cin then 1 else 0)) % 2 ^ w.bits =
          a.toNat + b.toNat + (if cin then 1 else 0) := Nat.mod_eq_of_lt hlt
      have heq : (((a + b + BitVec.ofNat w.bits (if cin then 1 else 0)).toNat : Int) =
          ((a.toNat : Int) + (b.toNat : Int)) + (if cin then (1 : Int) else 0)) := by
        rw [htoNat, hmod]; cases cin <;> simp <;> omega
      have hge : ¬ (2 ^ w.bits ≤ a.toNat + b.toNat + (if cin then 1 else 0)) := by omega
      rw [decide_eq_true heq, decide_eq_false hge]; rfl
    · have hge : 2 ^ w.bits ≤ a.toNat + b.toNat + (if cin then 1 else 0) := by omega
      have hlt2 : (a + b + BitVec.ofNat w.bits (if cin then 1 else 0)).toNat < 2 ^ w.bits :=
        BitVec.isLt _
      have hne : ¬ (((a + b + BitVec.ofNat w.bits (if cin then 1 else 0)).toNat : Int) =
          ((a.toNat : Int) + (b.toNat : Int)) + (if cin then (1 : Int) else 0)) := by
        cases cin
        · simp only [Bool.false_eq_true, ite_false] at hge hlt2 ⊢; omega
        · simp only [ite_true] at hge hlt2 ⊢; omega
      rw [decide_eq_false hne, decide_eq_true hge]; rfl
  have hof : (if decide ((a + b + BitVec.ofNat w.bits (if cin then 1 else 0)).toInt =
        ((a.toInt + b.toInt) + ((BitVec.ofBool cin).toNat : Int)))
      then Isa.bv 1 0 else Isa.bv 1 1) =
      ⟨1, BitVec.ofBool (decide ((a + b + BitVec.ofNat w.bits (if cin then 1 else 0)).toInt ≠
        a.toInt + b.toInt + (if cin then 1 else 0)))⟩ := by
    rw [hcInt]
    by_cases h : (a + b + BitVec.ofNat w.bits (if cin then 1 else 0)).toInt =
        a.toInt + b.toInt + (if cin then 1 else 0)
    · rw [decide_eq_true h, decide_eq_false (fun hn => hn h)]; rfl
    · rw [decide_eq_false h, decide_eq_true h]; rfl
  refine ⟨!decide ((BitVec.ofInt 4 (((a.toNat : Int) + (b.toNat : Int)) + ((BitVec.ofBool cin).toNat : Int))).toNat =
      (((a.setWidth 4).toNat : Int) + ((b.setWidth 4).toNat : Int)) + ((BitVec.ofBool cin).toNat : Int)), ?_⟩
  simp only [Spec.Add, Id.run, pure, Isa.Unsigned_mk, Isa.Signed_mk, Sliceable.slice_int,
    Sliceable.slice_mk, Int.toNat_natCast, BitVec.ushiftRight_zero,
    show Int.toNat 0 = 0 from rfl,
    Int.shiftRight_zero, hres, IsaEq.eq_decide]
  simp only [hcf, hof]
  congr 1; congr 1; congr 1
  dsimp only [Int.toNat]
  split <;> simp_all [Isa.bv]

private theorem sub_toNat_eq (w : Width) (a b : BitVec w.bits) (bin : Bool) :
    (a - b - BitVec.ofNat w.bits (if bin then 1 else 0)).toNat =
      (((a.toNat : Int) - ((b.toNat : Int) + (if bin then (1 : Int) else 0))) % (2 ^ w.bits : Nat)).toNat := by
  have ha := a.isLt; have hb := b.isLt
  cases w <;> cases bin
  all_goals
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    try simp only [Width.bits, ite_true] at ha hb ⊢
    try simp only [Bool.false_eq_true, ite_false] at ha hb ⊢
    omega

theorem Subtract_exact (w : Width) (a b : BitVec w.bits) (bin : Bool) :
    let cNat : Nat := if bin then 1 else 0
    let cInt : Int := if bin then 1 else 0
    let res := a - b - BitVec.ofNat w.bits cNat
    let cf := decide (a.toNat < b.toNat + cNat)
    let of_ := decide (res.toInt ≠ a.toInt - b.toInt - cInt)
    ∃ af : Bool,
      Subtract ⟨w.bits, a⟩ ⟨w.bits, b⟩ ⟨1, BitVec.ofBool bin⟩ =
        (⟨w.bits, res⟩, ⟨1, BitVec.ofBool cf⟩, ⟨1, BitVec.ofBool of_⟩, ⟨1, BitVec.ofBool af⟩) := by
  have hcInt : ((BitVec.ofBool bin).toNat : Int) = if bin then 1 else 0 := by cases bin <;> rfl
  have hres : BitVec.ofInt w.bits ((a.toNat : Int) - ((b.toNat : Int) + ((BitVec.ofBool bin).toNat : Int))) =
      a - b - BitVec.ofNat w.bits (if bin then 1 else 0) := by
    rw [hcInt]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, sub_toNat_eq]
  have hcf : (if decide ((((a - b - BitVec.ofNat w.bits (if bin then 1 else 0)).toNat : Int) =
        (a.toNat : Int) - ((b.toNat : Int) + ((BitVec.ofBool bin).toNat : Int))))
      then Isa.bv 1 0 else Isa.bv 1 1) =
      ⟨1, BitVec.ofBool (decide (a.toNat < b.toNat + (if bin then 1 else 0)))⟩ := by
    rw [hcInt, sub_toNat_eq]
    have ha : a.toNat < 2 ^ w.bits := a.isLt
    have hb : b.toNat < 2 ^ w.bits := b.isLt
    by_cases hlt : a.toNat < b.toNat + (if bin then 1 else 0)
    · have hneg : (a.toNat : Int) - ((b.toNat : Int) + (if bin then (1 : Int) else 0)) < 0 := by
        cases bin
        · simp only [Bool.false_eq_true, ite_false] at hlt ⊢; omega
        · simp only [ite_true] at hlt ⊢; omega
      have hne : ¬ (((( ((a.toNat : Int) - ((b.toNat : Int) + (if bin then (1 : Int) else 0))) % (2 ^ w.bits : Nat)).toNat : Int) =
          (a.toNat : Int) - ((b.toNat : Int) + (if bin then (1 : Int) else 0)))) := by omega
      rw [decide_eq_false hne, decide_eq_true hlt]; rfl
    · have hnn : 0 ≤ (a.toNat : Int) - ((b.toNat : Int) + (if bin then (1 : Int) else 0)) := by
        cases bin
        · simp only [Bool.false_eq_true, ite_false] at hlt ⊢; omega
        · simp only [ite_true] at hlt ⊢; omega
      have hlt2 : (a.toNat : Int) - ((b.toNat : Int) + (if bin then (1 : Int) else 0)) < (2 ^ w.bits : Nat) := by
        cases bin
        · simp only [Bool.false_eq_true, ite_false] at hlt ⊢; omega
        · simp only [ite_true] at hlt ⊢; omega
      have heq : (((( ((a.toNat : Int) - ((b.toNat : Int) + (if bin then (1 : Int) else 0))) % (2 ^ w.bits : Nat)).toNat : Int) =
          (a.toNat : Int) - ((b.toNat : Int) + (if bin then (1 : Int) else 0)))) := by
        rw [Int.emod_eq_of_lt hnn hlt2, Int.toNat_of_nonneg hnn]
      rw [decide_eq_true heq, decide_eq_false hlt]; rfl
  have hof : (if decide ((a - b - BitVec.ofNat w.bits (if bin then 1 else 0)).toInt =
        (a.toInt - (b.toInt + ((BitVec.ofBool bin).toNat : Int))))
      then Isa.bv 1 0 else Isa.bv 1 1) =
      ⟨1, BitVec.ofBool (decide ((a - b - BitVec.ofNat w.bits (if bin then 1 else 0)).toInt ≠
        a.toInt - b.toInt - (if bin then 1 else 0)))⟩ := by
    rw [hcInt]
    have hsubEq : a.toInt - (b.toInt + (if bin then (1 : Int) else 0)) =
        a.toInt - b.toInt - (if bin then (1 : Int) else 0) := by omega
    rw [hsubEq]
    by_cases h : (a - b - BitVec.ofNat w.bits (if bin then 1 else 0)).toInt =
        a.toInt - b.toInt - (if bin then 1 else 0)
    · rw [decide_eq_true h, decide_eq_false (fun hn => hn h)]; rfl
    · rw [decide_eq_false h, decide_eq_true h]; rfl
  refine ⟨!decide ((BitVec.ofInt 4 ((a.toNat : Int) - ((b.toNat : Int) + ((BitVec.ofBool bin).toNat : Int)))).toNat =
      ((a.setWidth 4).toNat : Int) - (((b.setWidth 4).toNat : Int) + ((BitVec.ofBool bin).toNat : Int))), ?_⟩
  simp only [Subtract, Id.run, pure, Isa.Unsigned_mk, Isa.Signed_mk, Sliceable.slice_int,
    Sliceable.slice_mk, Int.toNat_natCast, BitVec.ushiftRight_zero,
    show Int.toNat 0 = 0 from rfl,
    Int.shiftRight_zero, hres, IsaEq.eq_decide]
  simp only [hcf, hof]
  congr 1; congr 1; congr 1
  dsimp only [Int.toNat]
  split <;> simp_all [Isa.bv]

theorem Add_exact_false (w : Width) (a b : BitVec w.bits) :
    ∃ af : Bool,
      Spec.Add ⟨w.bits, a⟩ ⟨w.bits, b⟩ (Isa.bv 1 0x0) =
        (⟨w.bits, a + b⟩,
         ⟨1, BitVec.ofBool (decide (2 ^ w.bits ≤ a.toNat + b.toNat))⟩,
         ⟨1, BitVec.ofBool (decide ((a + b).toInt ≠ a.toInt + b.toInt))⟩,
         ⟨1, BitVec.ofBool af⟩) := by
  obtain ⟨af, h⟩ := Add_exact w a b false
  refine ⟨af, ?_⟩
  simpa using h

theorem Subtract_exact_false (w : Width) (a b : BitVec w.bits) :
    ∃ af : Bool,
      Subtract ⟨w.bits, a⟩ ⟨w.bits, b⟩ (Isa.bv 1 0x0) =
        (⟨w.bits, a - b⟩,
         ⟨1, BitVec.ofBool (decide (a.toNat < b.toNat))⟩,
         ⟨1, BitVec.ofBool (decide ((a - b).toInt ≠ a.toInt - b.toInt))⟩,
         ⟨1, BitVec.ofBool af⟩) := by
  obtain ⟨af, h⟩ := Subtract_exact w a b false
  refine ⟨af, ?_⟩
  simpa using h

/-! ## GPR & Vector Register Read/Write Lemmas -/

def gprBits (r : GPR) : Bits := Isa.bv 5 (gprIndex r).val

theorem gprIndex_inj (r₁ r₂ : GPR) : gprIndex r₁ = gprIndex r₂ ↔ r₁ = r₂ := by
  cases r₁ <;> cases r₂ <;> decide

theorem zmmIndex_inj (z₁ z₂ : Zmm) : zmmIndex z₁ = zmmIndex z₂ ↔ z₁ = z₂ := by
  cases z₁ <;> cases z₂ <;> decide

theorem ymmIndex_inj (y₁ y₂ : Ymm) : ymmIndex y₁ = ymmIndex y₂ ↔ y₁ = y₂ := by
  cases y₁ <;> cases y₂ <;> decide

theorem xmmIndex_inj (x₁ x₂ : XMM) : xmmIndex x₁ = xmmIndex x₂ ↔ x₁ = x₂ := by
  cases x₁ <;> cases x₂ <;> decide

theorem Read_GPR_run (σ : St) (h : Inv σ) (r : GPR) (n : Nat) :
    (Read_GPR (gprBits r) (n : Int)).run σ = .ok (⟨n, (σ.gpr (gprIndex r)).setWidth n⟩, σ) := by
  have h64 := In_64Bit_Mode_run σ h
  cases r <;>
    simp [Read_GPR, gprBits, gprIndex, h64, RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI,
      R8, R9, R10, R11, R12, R13, R14, R15, gprRead, Isa.bv, Sliceable.slice_mk]

theorem archMask_toBitVec (w : Width) :
    (archMask w).toBitVec = (BitVec.allOnes w.bits).setWidth 64 := by
  cases w <;> decide

theorem archTrunc_toBitVec (w : Width) (v : Word) :
    (archTrunc w v).toBitVec = (v.toBitVec.setWidth w.bits).setWidth 64 := by
  simp only [archTrunc, UInt64.toBitVec_and, archMask_toBitVec]
  cases w <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi;
     simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, Bool.and_comm])

theorem archTrunc_idem (w : Width) (v : Word) : archTrunc w (archTrunc w v) = archTrunc w v := by
  apply UInt64.eq_of_toBitVec_eq
  rw [archTrunc_toBitVec, archTrunc_toBitVec]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_setWidth, hi]

/-- Architectural 64-bit register merge for a `w`-bit write (`Merge_GPR` = `archWriteReg`). -/
def mergeRegVal (w : Width) (old : BitVec 64) (v : BitVec w.bits) : BitVec 64 :=
  match w with
  | .w64 => v.setWidth 64
  | .w32 => v.setWidth 64
  | .w8  => (old &&& 0xffffffffffffff00#64) ||| v.setWidth 64
  | .w16 => (old &&& 0xffffffffffff0000#64) ||| v.setWidth 64

theorem Merge_GPR_eq (w : Width) (old : BitVec 64) (v : BitVec w.bits) :
    Merge_GPR ⟨w.bits, v⟩ ⟨64, old⟩ = ⟨64, mergeRegVal w old v⟩ := by
  cases w
  · simp only [Merge_GPR, Id.run, pure, Isa.setSlice_mk, mergeRegVal, Width.bits,
      IsaEq.eq_decide, show ((8 : Nat) : Int) = 8 from rfl,
      show decide ((8 : Int) = 32) = false from rfl, Bool.false_eq_true, ite_false, Bits.mk_inj]
    change (old &&& ~~~((BitVec.allOnes 8).setWidth 64 <<< 0)) ||| ((v.setWidth 8).setWidth 64 <<< 0) =
      (old &&& 0xffffffffffffff00#64) ||| v.setWidth 64
    have hmask : ~~~((BitVec.allOnes 8).setWidth 64 <<< 0) = 0xffffffffffffff00#64 := by decide
    have hsw : (v.setWidth 8).setWidth 64 = v.setWidth 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h8 : i < 8
      · simp [hi, h8]
      · rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
        simp [hi, h8, BitVec.getLsbD_of_ge v i (by change 8 ≤ i; omega)]
    rw [hmask, BitVec.shiftLeft_zero, hsw]
  · simp only [Merge_GPR, Id.run, pure, Isa.setSlice_mk, mergeRegVal, Width.bits,
      IsaEq.eq_decide, show ((16 : Nat) : Int) = 16 from rfl,
      show decide ((16 : Int) = 32) = false from rfl, Bool.false_eq_true, ite_false, Bits.mk_inj]
    change (old &&& ~~~((BitVec.allOnes 16).setWidth 64 <<< 0)) ||| ((v.setWidth 16).setWidth 64 <<< 0) =
      (old &&& 0xffffffffffff0000#64) ||| v.setWidth 64
    have hmask : ~~~((BitVec.allOnes 16).setWidth 64 <<< 0) = 0xffffffffffff0000#64 := by decide
    have hsw : (v.setWidth 16).setWidth 64 = v.setWidth 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h16 : i < 16
      · simp [hi, h16]
      · rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
        simp [hi, h16, BitVec.getLsbD_of_ge v i (by change 16 ≤ i; omega)]
    rw [hmask, BitVec.shiftLeft_zero, hsw]
  · simp [Merge_GPR, Id.run, pure, Isa.Zero_Extend, mergeRegVal, Width.bits]
  · simp [Merge_GPR, Id.run, pure, mergeRegVal, Width.bits]

theorem archWriteReg_toBitVec (st : SpecState) (w : Width) (r : GPR) (v : Word) :
    ((archWriteReg st w r v).gprs r).toBitVec = mergeRegVal w (st.gprs r).toBitVec (archBv w v) := by
  cases w
  · simp only [archWriteReg, archTrunc, archMask, beq_self_eq_true, ↓reduceIte,
      UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_xor, mergeRegVal, archBv, Width.bits]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth,
      hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · have h1 : (0xff#64).getLsbD i = true := by revert i; decide
      have h2 : (0xffffffffffffff00#64).getLsbD i = false := by revert i; decide
      have h3 : (0xffffffffffffffff#64).getLsbD i = true := by revert i; decide
      simp [h8, h1, h2, h3]
    · have h1 : (0xff#64).getLsbD i = false := by revert i; decide
      have h2 : (0xffffffffffffff00#64).getLsbD i = true := by revert i; decide
      have h3 : (0xffffffffffffffff#64).getLsbD i = true := by revert i; decide
      simp [h8, h1, h2, h3]
  · simp only [archWriteReg, archTrunc, archMask, beq_self_eq_true, ↓reduceIte,
      UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_xor, mergeRegVal, archBv, Width.bits]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth,
      hi, decide_true, Bool.true_and]
    by_cases h16 : i < 16
    · have h1 : (0xffff#64).getLsbD i = true := by revert i; decide
      have h2 : (0xffffffffffff0000#64).getLsbD i = false := by revert i; decide
      have h3 : (0xffffffffffffffff#64).getLsbD i = true := by revert i; decide
      simp [h16, h1, h2, h3]
    · have h1 : (0xffff#64).getLsbD i = false := by revert i; decide
      have h2 : (0xffffffffffff0000#64).getLsbD i = true := by revert i; decide
      have h3 : (0xffffffffffffffff#64).getLsbD i = true := by revert i; decide
      simp [h16, h1, h2, h3]
  · simp only [archWriteReg, archTrunc_toBitVec, beq_self_eq_true, ↓reduceIte, mergeRegVal, archBv]
  · simp only [archWriteReg, beq_self_eq_true, ↓reduceIte, mergeRegVal, archBv, Width.bits]
    simp

theorem Write_GPR_run (σ : St) (h : Inv σ) (r : GPR) (w : Width) (v : BitVec w.bits) :
    (Write_GPR (gprBits r) ⟨w.bits, v⟩).run σ =
      .ok ((), { σ with gpr := update σ.gpr (gprIndex r) (mergeRegVal w (σ.gpr (gprIndex r)) v) }) := by
  have h64 := In_64Bit_Mode_run σ h
  cases r <;>
    simp (config := { decide := true }) only [Write_GPR, gprBits, gprIndex, h64, run_bind, Outcome.bind,
      RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15,
      RAX_write, RCX_write, RDX_write, RBX_write, RSP_write, RBP_write, RSI_write, RDI_write,
      R8_write, R9_write, R10_write, R11_write, R12_write, R13_write, R14_write, R15_write,
      gprRead, gprWrite, Merge_GPR_eq, Bits.as_mk, run_lift_ok, run_get, run_pure, run_modify,
      Isa.bv, IsaEq.eq_bits, ite_true, ite_false] <;>
    rfl

@[simp] theorem Read_Mask_zero (σ : St) :
    (Read_Mask (Isa.bv 3 0)).run σ = .ok (Isa.All_Ones 64, σ) := by
  simp [Read_Mask, Isa.bv]

theorem Read_ZMM_run (σ : St) (h : Inv σ) (z : Zmm) :
    (Read_ZMM (Isa.bv 5 z.code)).run σ = .ok (⟨512, σ.zmm (zmmIndex z)⟩, σ) := by
  have h64 := In_64Bit_Mode_run σ h
  have hlt : z.code < 32 := z.code_lt
  have hmod : z.code % 32 = z.code := Nat.mod_eq_of_lt hlt
  have hge0 : (0 : Int) ≤ (z.code : Int) := Int.natCast_nonneg _
  have hlt32 : (z.code : Int) < 32 := Int.ofNat_lt.mpr hlt
  simp only [Read_ZMM, run_bind, h64, Outcome.bind, ite_true, Isa.bv, Isa.Unsigned_mk,
    BitVec.toNat_ofNat, show (2 ^ 5 : Nat) = 32 from rfl, hmod, ZMM, regIndex, zmmIndex,
    run_get, run_pure, hge0, hlt32, Int.toNat_natCast]
  rfl

theorem Write_ZMM_run (σ : St) (h : Inv σ) (z : Zmm) (v : BitVec 512) :
    (Write_ZMM (Isa.bv 5 z.code) ⟨512, v⟩).run σ =
      .ok ((), { σ with zmm := update σ.zmm (zmmIndex z) v }) := by
  have h64 := In_64Bit_Mode_run σ h
  have hlt : z.code < 32 := z.code_lt
  have hmod : z.code % 32 = z.code := Nat.mod_eq_of_lt hlt
  have hge0 : (0 : Int) ≤ (z.code : Int) := Int.natCast_nonneg _
  have hlt32 : (z.code : Int) < 32 := Int.ofNat_lt.mpr hlt
  simp only [Write_ZMM, run_bind, h64, Outcome.bind, ite_true, Isa.bv, Isa.Unsigned_mk,
    BitVec.toNat_ofNat, show (2 ^ 5 : Nat) = 32 from rfl, hmod, ZMM_write, regIndex, zmmIndex,
    Bits.as_mk, run_lift_ok, run_modify, hge0, hlt32, Int.toNat_natCast]
  rfl

/-! ## Pure `forIn` / `Isa.intRange` Loop Lemmas for SIMD Operations -/

theorem intRange_eq_range (n : Nat) :
    Isa.intRange (0 : Int) ((n : Int) - 1) = (List.range n).map (fun i : Nat => (i : Int)) := by
  simp only [Isa.intRange]
  have hlen : ((n : Int) - 1 - 0 + 1).toNat = n := by omega
  rw [hlen]
  congr 1
  funext i
  omega

theorem forIn_intRange_Id {β : Type} (n : Nat) (init : β) (f : Nat → β → β) :
    Id.run (forIn (Isa.intRange 0 ((n : Int) - 1)) init
      (fun i acc => (pure (ForInStep.yield (f i.toNat acc)) : Id (ForInStep β)))) =
      (List.range n).foldl (fun acc i => f i acc) init := by
  rw [intRange_eq_range]
  suffices ∀ (xs : List Nat) (acc : β),
      Id.run (forIn (xs.map (fun i : Nat => (i : Int))) acc
        (fun i a => (pure (ForInStep.yield (f i.toNat a)) : Id (ForInStep β)))) =
        xs.foldl (fun a i => f i a) acc from this (List.range n) init
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    simp only [List.map_cons, List.forIn_cons, Id.run, pure, bind, Int.toNat_natCast, List.foldl_cons]
    exact ih (f x acc)

/-- Execute a pure `for i in Isa.intRange 0 (n - 1)` loop over `M` that only updates an accumulator. -/
theorem forIn_intRange_M {β : Type} (n : Nat) (init : β) (f : Nat → β → β) (σ : St) :
    (forIn (Isa.intRange 0 ((n : Int) - 1)) init
      (fun i acc => (pure (ForInStep.yield (f i.toNat acc)) : M (ForInStep β)))).run σ =
      .ok ((List.range n).foldl (fun acc i => f i acc) init, σ) := by
  rw [intRange_eq_range]
  suffices ∀ (xs : List Nat) (acc : β),
      (forIn (xs.map (fun i : Nat => (i : Int))) acc
        (fun i a => (pure (ForInStep.yield (f i.toNat a)) : M (ForInStep β)))).run σ =
        .ok (xs.foldl (fun a i => f i a) acc, σ) from this (List.range n) init
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    simp only [List.map_cons, List.forIn_cons, run_bind, run_pure, Outcome.bind, Int.toNat_natCast,
      List.foldl_cons]
    exact ih (f x acc)

/-- Bit-level characterization of a slice-insertion fold across `k` lanes of width `c`. -/
theorem setSlice_lane_fold_getLsbD (w c : Nat) (hc : 0 < c) (f : Nat → BitVec c) :
    ∀ (n b : Nat),
      ((List.range n).foldl
        (fun acc i =>
          (acc &&& ~~~((BitVec.allOnes c).setWidth w <<< (i * c))) |||
          ((f i).setWidth w <<< (i * c))) 0#w).getLsbD b =
        (decide (b < w) && decide (b < n * c) && (f (b / c)).getLsbD (b % c))
  | 0, b => by simp
  | n + 1, b => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      setSlice_lane_fold_getLsbD w c hc f n b]
    have hq_mod : (b / c) * c + b % c = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b c
    have hmod_lt : b % c < c := Nat.mod_lt b hc
    rcases Nat.lt_trichotomy (b / c) n with hlt | heq | hgt
    · have hb1 : b < n * c := by
        have h1 : b / c + 1 ≤ n := hlt
        have h2 := Nat.mul_le_mul_right c h1
        rw [Nat.add_mul, Nat.one_mul] at h2; omega
      have hb2 : b < (n + 1) * c := by rw [Nat.add_mul, Nat.one_mul]; omega
      by_cases hbw : b < w <;> simp [hb1, hb2, hbw]
    · have hb1 : ¬ (b < n * c) := by rw [← heq]; omega
      have hb2 : b < (n + 1) * c := by rw [Nat.add_mul, Nat.one_mul, ← heq]; omega
      have hsub : b - n * c = b % c := by rw [← heq]; omega
      by_cases hbw : b < w
      · have hmw : b % c < w := by omega
        simp [hb1, hb2, hsub, hmod_lt, hbw, hmw, heq]
      · simp [hbw]
    · have h1 : n + 1 ≤ b / c := hgt
      have h2 := Nat.mul_le_mul_right c h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      have hb1 : ¬ (b < n * c) := by omega
      have hb2 : ¬ (b < (n + 1) * c) := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hsub_ge : ¬ (b - n * c < c) := by omega
      simp only [hb1, hb2, decide_false, Bool.and_false, Bool.false_and, Bool.false_or]
      rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      simp

/-- Equivalence between Intel SDM's `Bits` slice-insertion loop over `n` lanes of width `c`
and any `BitVec w` whose bits agree lane-by-lane. -/
theorem bits_lane_fold_eq (w c n : Nat) (hc : 0 < c) (hw : n * c = w)
    (f : Nat → BitVec c) (target : BitVec w)
    (ht : ∀ (k : Nat), k < w → target.getLsbD k = (f (k / c)).getLsbD (k % c)) :
    (List.range n).foldl
      (fun (acc : Bits) (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (c : Int)) (c : Int) ⟨c, f i⟩)
      ⟨w, 0#w⟩ = ⟨w, target⟩ := by
  have hstep : ∀ (acc : BitVec w) (i : Nat),
      Isa.setSlice (⟨w, acc⟩ : Bits) ((i : Int) * (c : Int)) (c : Int) ⟨c, f i⟩ =
        ⟨w, (acc &&& ~~~((BitVec.allOnes c).setWidth w <<< (i * c))) |||
            ((f i).setWidth w <<< (i * c))⟩ := by
    intro acc i
    simp [Isa.setSlice_mk, Int.toNat_mul]
  have hfold : ∀ (xs : List Nat) (acc : BitVec w),
      xs.foldl (fun (a : Bits) (i : Nat) => Isa.setSlice a ((i : Int) * (c : Int)) (c : Int) ⟨c, f i⟩) ⟨w, acc⟩ =
        ⟨w, xs.foldl (fun a (i : Nat) =>
          (a &&& ~~~((BitVec.allOnes c).setWidth w <<< (i * c))) |||
          ((f i).setWidth w <<< (i * c))) acc⟩ := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [hstep]
      exact ih _
  rw [hfold, Bits.mk_inj]
  apply BitVec.eq_of_getLsbD_eq
  intro k _hk
  rw [setSlice_lane_fold_getLsbD w c hc f n k, hw, ht k _hk]
  simp [_hk]

theorem slice_allOnes (i : Nat) (hi : i < 64) :
    Sliceable.slice (Isa.All_Ones 64) (i : Int) 1 = Isa.bv 1 1 := by
  simp only [Isa.All_Ones, Isa.bv, Sliceable.slice_mk, Int.toNat_natCast, Int.toNat_one, Bits.mk_inj]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have : k = 0 := by omega
  subst this
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  simp [hi]

theorem archBv_eq (w : Width) (v : Word) : archBv w v = v.toBitVec.setWidth w.bits := rfl

theorem archBv_add (w : Width) (l r : Word) :
    archBv w (l + r) = archBv w l + archBv w r := by
  apply BitVec.eq_of_toNat_eq
  simp only [archBv, UInt64.toBitVec_add, BitVec.toNat_setWidth, BitVec.toNat_add]
  have hl := l.toBitVec.isLt; have hr := r.toBitVec.isLt
  cases w <;> dsimp only [Width.bits] at * <;> omega

theorem archBv_sub (w : Width) (l r : Word) :
    archBv w (l - r) = archBv w l - archBv w r := by
  apply BitVec.eq_of_toNat_eq
  simp only [archBv, UInt64.toBitVec_sub, BitVec.toNat_setWidth, BitVec.toNat_sub]
  have hl := l.toBitVec.isLt; have hr := r.toBitVec.isLt
  cases w <;> dsimp only [Width.bits] at * <;> omega

theorem archBv_and (w : Width) (l r : Word) :
    archBv w (l &&& r) = archBv w l &&& archBv w r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [archBv, UInt64.toBitVec_and, hi]

theorem archBv_or (w : Width) (l r : Word) :
    archBv w (l ||| r) = archBv w l ||| archBv w r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [archBv, UInt64.toBitVec_or, hi]

theorem archBv_xor (w : Width) (l r : Word) :
    archBv w (l ^^^ r) = archBv w l ^^^ archBv w r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [archBv, UInt64.toBitVec_xor, hi]

theorem archBv_not (w : Width) (v : Word) :
    archBv w (~~~v) = ~~~(archBv w v) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := by cases w <;> dsimp only [Width.bits] at hi <;> omega
  simp [archBv, UInt64.toBitVec_not, hi, hi64]

theorem archSignExt_toBitVec (w : Width) (v : Word) :
    (archSignExt w v).toBitVec = (archBv w v).signExtend 64 := by
  cases w
  · -- w8
    have h8 : (archTrunc .w8 v).toUInt8.toBitVec = archBv .w8 v := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [UInt64.toBitVec_toUInt8, archTrunc_toBitVec]
      simp [archBv, Width.bits, hk, show k < 64 by omega]
    have hlt : ((archTrunc .w8 v).toUInt8 < 0x80) ↔ ¬ (archBv .w8 v).msb := by
      rw [← h8]; generalize (archTrunc .w8 v).toUInt8 = b
      change (b.toBitVec.toNat < 128) ↔ ¬ b.toBitVec.msb
      rw [BitVec.msb_eq_toNat]; change (b.toBitVec.toNat < 128) ↔ ¬ (decide (128 ≤ b.toBitVec.toNat) = true)
      simp
    have hlo : (archTrunc .w8 v).toUInt8.toUInt64.toBitVec = (archBv .w8 v).setWidth 64 := by
      rw [← h8]; rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [archSignExt]
    by_cases hmsb : (archBv .w8 v).msb
    · have hnot : ¬ ((archTrunc .w8 v).toUInt8 < 0x80) := fun h => hlt.mp h hmsb
      simp only [hnot, ite_false, UInt64.toBitVec_or, hlo, BitVec.getLsbD_or,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
        show (0xffffffffffffff00 : UInt64).toBitVec = 0xffffffffffffff00#64 from rfl]
      by_cases hi8 : i < 8
      · have hmask : (0xffffffffffffff00#64).getLsbD i = false := by revert i; decide
        rw [hmask, ite_eq_left (show i < Width.w8.bits from hi8), Bool.or_false]
      · have hmask : (0xffffffffffffff00#64).getLsbD i = true := by revert i; decide
        rw [hmask, ite_eq_right (show ¬ i < Width.w8.bits from hi8), Bool.or_true, hmsb]
    · have hyes : (archTrunc .w8 v).toUInt8 < 0x80 := hlt.mpr hmsb
      simp only [hyes, ite_true, hlo, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
        decide_true, Bool.true_and]
      by_cases hi8 : i < 8
      · rw [ite_eq_left (show i < Width.w8.bits from hi8)]
      · rw [ite_eq_right (show ¬ i < Width.w8.bits from hi8), Bool.eq_false_iff.mpr hmsb,
          BitVec.getLsbD_of_ge _ _ (show Width.w8.bits ≤ i by change 8 ≤ i; omega)]
  · -- w16
    have h16 : (archTrunc .w16 v).toUInt16.toBitVec = archBv .w16 v := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [UInt64.toBitVec_toUInt16, archTrunc_toBitVec]
      simp [archBv, Width.bits, hk, show k < 64 by omega]
    have hlt : ((archTrunc .w16 v).toUInt16 < 0x8000) ↔ ¬ (archBv .w16 v).msb := by
      rw [← h16]; generalize (archTrunc .w16 v).toUInt16 = b
      change (b.toBitVec.toNat < 32768) ↔ ¬ b.toBitVec.msb
      rw [BitVec.msb_eq_toNat]; change (b.toBitVec.toNat < 32768) ↔ ¬ (decide (32768 ≤ b.toBitVec.toNat) = true)
      simp
    have hlo : (archTrunc .w16 v).toUInt16.toUInt64.toBitVec = (archBv .w16 v).setWidth 64 := by
      rw [← h16]; rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [archSignExt]
    by_cases hmsb : (archBv .w16 v).msb
    · have hnot : ¬ ((archTrunc .w16 v).toUInt16 < 0x8000) := fun h => hlt.mp h hmsb
      simp only [hnot, ite_false, UInt64.toBitVec_or, hlo, BitVec.getLsbD_or,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
        show (0xffffffffffff0000 : UInt64).toBitVec = 0xffffffffffff0000#64 from rfl]
      by_cases hi16 : i < 16
      · have hmask : (0xffffffffffff0000#64).getLsbD i = false := by revert i; decide
        rw [hmask, ite_eq_left (show i < Width.w16.bits from hi16), Bool.or_false]
      · have hmask : (0xffffffffffff0000#64).getLsbD i = true := by revert i; decide
        rw [hmask, ite_eq_right (show ¬ i < Width.w16.bits from hi16), Bool.or_true, hmsb]
    · have hyes : (archTrunc .w16 v).toUInt16 < 0x8000 := hlt.mpr hmsb
      simp only [hyes, ite_true, hlo, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
        decide_true, Bool.true_and]
      by_cases hi16 : i < 16
      · rw [ite_eq_left (show i < Width.w16.bits from hi16)]
      · rw [ite_eq_right (show ¬ i < Width.w16.bits from hi16), Bool.eq_false_iff.mpr hmsb,
          BitVec.getLsbD_of_ge _ _ (show Width.w16.bits ≤ i by change 16 ≤ i; omega)]
  · -- w32
    have h32 : (archTrunc .w32 v).toUInt32.toBitVec = archBv .w32 v := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [UInt64.toBitVec_toUInt32, archTrunc_toBitVec]
      simp [archBv, Width.bits, hk, show k < 64 by omega]
    have hlt : ((archTrunc .w32 v).toUInt32 < 0x80000000) ↔ ¬ (archBv .w32 v).msb := by
      rw [← h32]; generalize (archTrunc .w32 v).toUInt32 = b
      change (b.toBitVec.toNat < 2147483648) ↔ ¬ b.toBitVec.msb
      rw [BitVec.msb_eq_toNat]; change (b.toBitVec.toNat < 2147483648) ↔ ¬ (decide (2147483648 ≤ b.toBitVec.toNat) = true)
      simp
    have hlo : (archTrunc .w32 v).toUInt32.toUInt64.toBitVec = (archBv .w32 v).setWidth 64 := by
      rw [← h32]; rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [archSignExt]
    by_cases hmsb : (archBv .w32 v).msb
    · have hnot : ¬ ((archTrunc .w32 v).toUInt32 < 0x80000000) := fun h => hlt.mp h hmsb
      simp only [hnot, ite_false, UInt64.toBitVec_or, hlo, BitVec.getLsbD_or,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
        show (0xffffffff00000000 : UInt64).toBitVec = 0xffffffff00000000#64 from rfl]
      by_cases hi32 : i < 32
      · have hmask : (0xffffffff00000000#64).getLsbD i = false := by revert i; decide
        rw [hmask, ite_eq_left (show i < Width.w32.bits from hi32), Bool.or_false]
      · have hmask : (0xffffffff00000000#64).getLsbD i = true := by revert i; decide
        rw [hmask, ite_eq_right (show ¬ i < Width.w32.bits from hi32), Bool.or_true, hmsb]
    · have hyes : (archTrunc .w32 v).toUInt32 < 0x80000000 := hlt.mpr hmsb
      simp only [hyes, ite_true, hlo, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
        decide_true, Bool.true_and]
      by_cases hi32 : i < 32
      · rw [ite_eq_left (show i < Width.w32.bits from hi32)]
      · rw [ite_eq_right (show ¬ i < Width.w32.bits from hi32), Bool.eq_false_iff.mpr hmsb,
          BitVec.getLsbD_of_ge _ _ (show Width.w32.bits ≤ i by change 32 ≤ i; omega)]
  · -- w64
    simp [archSignExt, archTrunc_toBitVec, archBv, Width.bits]

end IxCCSdm.Proofs
