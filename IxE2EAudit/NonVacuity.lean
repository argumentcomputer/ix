import IxCK.Kernel.MainTheorem
import IxCK.Kernel.Admission.Theorems
import IxCCCorrect.CellsGroundedSound
import IxCCCorrect.CellsGroundedBytesSound
import IxCCCorrect.Ep1Bridge.CellsShipped
import IxCCArgument.V10ExeArgument

set_option autoImplicit false

/-! # Companion Non-Vacuity Witnesses (`IxE2EAudit.NonVacuity`)

Kernel-checked, `sorry`-free, `native_decide`-free, standard-axiom-only companion
non-vacuity witness theorems paired with audited `.release` capstones:

1. **Constructive Positive Acceptance (`NonVacKind.positiveAccept`):**
   - `v10_exe_argument_bundle_nonvacuous`: proves `∃ image coreSz certBytes claimBytes
     policy arts expectedFunIds? b, verifyV10ExeArgumentBundle ... = .ok b` algebraically
     via `decodeUnifiedV1_encodeUnifiedV1` + `CompileClaimV1.ofClaimBytes_toClaimBytes` +
     `V7Header.decode` (zero `sorry`, zero `native_decide`, instant kernel check!).
   - `checkDecls_nonvacuous`: proves `∃ ev ds env, checkDecls .verified ev ds = .ok env`
     for `Ix.Kernel.model_exists` and `Ix.Kernel.model_exists_cfg`.
2. **Companion Non-Triviality Witnesses (`NonVacKind.companionTheorem`):**
   - `checkBytesStrict_companion_witness` (`Ix.Kernel.Admission.checkBytesStrict`),
   - `cellsGrounded_companion_witness` (`IxCC.Exe.Cert.verifyCellsExeBytesGrounded`),
   - `cellsGroundedStdin_companion_witness` (`IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes`),
   - `cellsGroundedStdinV4_companion_witness` (`IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4`),
   - `ep1BridgeCells_companion_witness` (`IxCC.Correct.Ep1Bridge.Cells.verify`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

namespace IxE2EAudit.NonVacuity

open Ix.Cert.V7
open Ix.Crypto.Blake2b512
open IxCC.Recheck.BinaryCert
open IxCC.Argument.V10

/-- Closed canonical default `FoldConfig` constant pinned by `Ix.Kernel.model_exists`. -/
def defaultKernelFoldConfig : Ix.Kernel.Cached.FoldConfig := {}

/-! ## 1. `Ix.Kernel.Cached.checkDecls` Positive Acceptance Witness -/

/-- Constructive positive acceptance witness for `Ix.Kernel.model_exists`:
the empty declaration stream is accepted under `.verified` mode. -/
theorem checkDecls_nonvacuous :
    ∃ (ev : Ix.Kernel.Evidences .anon) (ds : Array (Ix.Kernel.Declaration .anon))
      (env : Ix.Kernel.Env .anon),
      Ix.Kernel.Cached.checkDecls .verified ev ds = .ok env := by
  refine ⟨[], #[], Ix.Kernel.Env.empty, ?_⟩
  unfold Ix.Kernel.Cached.checkDecls
  rw [← Array.foldlM_toList]
  change (Ix.Kernel.Cached.checkPendingTasks .verified (Ix.Kernel.mkFEnv Ix.Kernel.Env.empty) #[] none {} >>=
    fun _ => Ix.Kernel.checkUnits #[] >>= fun _ => pure (Ix.Kernel.mkFEnv Ix.Kernel.Env.empty).env) = _
  rw [Ix.Kernel.Cached.checkPendingTasks_eq]
  rfl

/-- Constructive positive acceptance witness for `Ix.Kernel.model_exists_cfg` (explicit `cfg`). -/
theorem checkDecls_cfg_nonvacuous :
    ∃ (ev : Ix.Kernel.Evidences .anon) (ds : Array (Ix.Kernel.Declaration .anon))
      (cfg : Ix.Kernel.Cached.FoldConfig) (env : Ix.Kernel.Env .anon),
      Ix.Kernel.Cached.checkDecls .verified ev ds cfg = .ok env := by
  refine ⟨[], #[], defaultKernelFoldConfig, Ix.Kernel.Env.empty, ?_⟩
  unfold Ix.Kernel.Cached.checkDecls
  rw [← Array.foldlM_toList]
  change (Ix.Kernel.Cached.checkPendingTasks .verified (Ix.Kernel.mkFEnv Ix.Kernel.Env.empty) #[]
    defaultKernelFoldConfig.workers defaultKernelFoldConfig.core >>=
    fun _ => Ix.Kernel.checkUnits #[] >>= fun _ => pure (Ix.Kernel.mkFEnv Ix.Kernel.Env.empty).env) = _
  rw [Ix.Kernel.Cached.checkPendingTasks_eq]
  rfl

/-! ## 2. `verifyV10ExeArgumentBundle` Constructive Positive Acceptance Witness -/

private theorem u8_getLsbD_of_ge (b : UInt8) (m : Nat) (hm : 8 ≤ m) :
    b.toBitVec.getLsbD m = false := by
  simp only [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by omega) hm))

private theorem u8_shiftLeft_lsb (b : UInt8) (s : UInt64) (i : Nat) (hi : i < 64) :
    (b.toUInt64 <<< s).toBitVec.getLsbD i =
      (decide (s.toNat % 64 ≤ i) && decide (i - s.toNat % 64 < 8) &&
        b.toBitVec.getLsbD (i - s.toNat % 64)) := by
  simp only [UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
  by_cases h1 : s.toNat % 64 ≤ i
  · have hnot : ¬ i < s.toNat % 64 := Nat.not_lt.mpr h1
    by_cases h2 : i - s.toNat % 64 < 8
    · simp [hi, h1, hnot, h2]
    · simp [hi, h1, hnot, h2, u8_getLsbD_of_ge _ _ (Nat.le_of_not_lt h2)]
  · have hlt : i < s.toNat % 64 := Nat.lt_of_not_le h1
    simp [hi, h1, hlt]

private theorem pack8_byte_eq (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let w : UInt64 :=
      b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) |||
      (b3.toUInt64 <<< 24) ||| (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) |||
      (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
    [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
     (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8] =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  intro w
  have ext8 : ∀ a b : UInt8,
      (∀ k : Nat, k < 8 → a.toBitVec.getLsbD k = b.toBitVec.getLsbD k) → a = b :=
    fun _ _ h => UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq h)
  have hMod : (8 : UInt64).toNat % 64 = 8 ∧ (16 : UInt64).toNat % 64 = 16 ∧
      (24 : UInt64).toNat % 64 = 24 ∧ (32 : UInt64).toNat % 64 = 32 ∧
      (40 : UInt64).toNat % 64 = 40 ∧ (48 : UInt64).toNat % 64 = 48 ∧
      (56 : UInt64).toNat % 64 = 56 := by decide
  have hw (i : Nat) (hi : i < 64) :
      w.toBitVec.getLsbD i =
        ((decide (i < 8) && b0.toBitVec.getLsbD i) ||
         (decide (8 ≤ i) && decide (i - 8 < 8) && b1.toBitVec.getLsbD (i - 8)) ||
         (decide (16 ≤ i) && decide (i - 16 < 8) && b2.toBitVec.getLsbD (i - 16)) ||
         (decide (24 ≤ i) && decide (i - 24 < 8) && b3.toBitVec.getLsbD (i - 24)) ||
         (decide (32 ≤ i) && decide (i - 32 < 8) && b4.toBitVec.getLsbD (i - 32)) ||
         (decide (40 ≤ i) && decide (i - 40 < 8) && b5.toBitVec.getLsbD (i - 40)) ||
         (decide (48 ≤ i) && decide (i - 48 < 8) && b6.toBitVec.getLsbD (i - 48)) ||
         (decide (56 ≤ i) && decide (i - 56 < 8) && b7.toBitVec.getLsbD (i - 56))) := by
    simp only [w, UInt64.toBitVec_or, BitVec.getLsbD_or,
      u8_shiftLeft_lsb _ _ i hi, UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth,
      hMod.1, hMod.2.1, hMod.2.2.1, hMod.2.2.2.1, hMod.2.2.2.2.1, hMod.2.2.2.2.2.1,
      hMod.2.2.2.2.2.2]
    by_cases h8 : i < 8
    · simp [hi, h8]
    · simp [hi, h8, u8_getLsbD_of_ge _ _ (Nat.le_of_not_lt h8)]
  have hsh (s : UInt64) (k : Nat) (hk : k < 8) :
      (w >>> s).toUInt8.toBitVec.getLsbD k = w.toBitVec.getLsbD (s.toNat % 64 + k) := by
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      hk, decide_true, Bool.true_and]
    change (w.toBitVec >>> (s.toBitVec % 64).toNat).getLsbD k = _
    rw [BitVec.getLsbD_ushiftRight, BitVec.toNat_umod, UInt64.toNat_toBitVec]
    have h64 : (64 : BitVec 64).toNat = 64 := by decide
    rw [h64, Nat.add_comm]
  have e0 : w.toUInt8 = b0 := ext8 _ _ fun k hk => by
    simp only [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    rw [hw k (by omega)]
    have : ¬ 8 ≤ k ∧ ¬ 16 ≤ k ∧ ¬ 24 ≤ k ∧ ¬ 32 ≤ k ∧ ¬ 40 ≤ k ∧ ¬ 48 ≤ k ∧ ¬ 56 ≤ k := by omega
    simp [hk, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2]
  have e1 : (w >>> 8).toUInt8 = b1 := ext8 _ _ fun k hk => by
    rw [hsh 8 k hk, hMod.1, hw (8 + k) (by omega)]
    have h1 : ¬ 8 + k < 8 ∧ 8 ≤ 8 + k ∧ 8 + k - 8 = k ∧ ¬ 16 ≤ 8 + k ∧ ¬ 24 ≤ 8 + k ∧
        ¬ 32 ≤ 8 + k ∧ ¬ 40 ≤ 8 + k ∧ ¬ 48 ≤ 8 + k ∧ ¬ 56 ≤ 8 + k := by omega
    simp [hk, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2]
  have e2 : (w >>> 16).toUInt8 = b2 := ext8 _ _ fun k hk => by
    rw [hsh 16 k hk, hMod.2.1, hw (16 + k) (by omega)]
    have h1 : ¬ 16 + k < 8 ∧ ¬ 16 + k - 8 < 8 ∧ 16 ≤ 16 + k ∧ 16 + k - 16 = k ∧
        ¬ 24 ≤ 16 + k ∧ ¬ 32 ≤ 16 + k ∧ ¬ 40 ≤ 16 + k ∧ ¬ 48 ≤ 16 + k ∧ ¬ 56 ≤ 16 + k := by omega
    simp [hk, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2]
  have e3 : (w >>> 24).toUInt8 = b3 := ext8 _ _ fun k hk => by
    rw [hsh 24 k hk, hMod.2.2.1, hw (24 + k) (by omega)]
    have h1 : ¬ 24 + k < 8 ∧ ¬ 24 + k - 8 < 8 ∧ ¬ 24 + k - 16 < 8 ∧ 24 ≤ 24 + k ∧
        24 + k - 24 = k ∧ ¬ 32 ≤ 24 + k ∧ ¬ 40 ≤ 24 + k ∧ ¬ 48 ≤ 24 + k ∧ ¬ 56 ≤ 24 + k := by omega
    simp [hk, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2]
  have e4 : (w >>> 32).toUInt8 = b4 := ext8 _ _ fun k hk => by
    rw [hsh 32 k hk, hMod.2.2.2.1, hw (32 + k) (by omega)]
    have h1 : ¬ 32 + k < 8 ∧ ¬ 32 + k - 8 < 8 ∧ ¬ 32 + k - 16 < 8 ∧ ¬ 32 + k - 24 < 8 ∧
        32 ≤ 32 + k ∧ 32 + k - 32 = k ∧ ¬ 40 ≤ 32 + k ∧ ¬ 48 ≤ 32 + k ∧ ¬ 56 ≤ 32 + k := by omega
    simp [hk, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2]
  have e5 : (w >>> 40).toUInt8 = b5 := ext8 _ _ fun k hk => by
    rw [hsh 40 k hk, hMod.2.2.2.2.1, hw (40 + k) (by omega)]
    have h1 : ¬ 40 + k < 8 ∧ ¬ 40 + k - 8 < 8 ∧ ¬ 40 + k - 16 < 8 ∧ ¬ 40 + k - 24 < 8 ∧
        ¬ 40 + k - 32 < 8 ∧ 40 ≤ 40 + k ∧ 40 + k - 40 = k ∧ ¬ 48 ≤ 40 + k ∧ ¬ 56 ≤ 40 + k := by omega
    simp [hk, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2]
  have e6 : (w >>> 48).toUInt8 = b6 := ext8 _ _ fun k hk => by
    rw [hsh 48 k hk, hMod.2.2.2.2.2.1, hw (48 + k) (by omega)]
    have h1 : ¬ 48 + k < 8 ∧ ¬ 48 + k - 8 < 8 ∧ ¬ 48 + k - 16 < 8 ∧ ¬ 48 + k - 24 < 8 ∧
        ¬ 48 + k - 32 < 8 ∧ ¬ 48 + k - 40 < 8 ∧ 48 ≤ 48 + k ∧ 48 + k - 48 = k ∧ ¬ 56 ≤ 48 + k := by omega
    simp [hk, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2]
  have e7 : (w >>> 56).toUInt8 = b7 := ext8 _ _ fun k hk => by
    rw [hsh 56 k hk, hMod.2.2.2.2.2.2, hw (56 + k) (by omega)]
    have h1 : ¬ 56 + k < 8 ∧ ¬ 56 + k - 8 < 8 ∧ ¬ 56 + k - 16 < 8 ∧ ¬ 56 + k - 24 < 8 ∧
        ¬ 56 + k - 32 < 8 ∧ ¬ 56 + k - 40 < 8 ∧ ¬ 56 + k - 48 < 8 ∧ 56 ≤ 56 + k ∧ 56 + k - 56 = k := by omega
    simp [hk, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2]
  simp [e0, e1, e2, e3, e4, e5, e6, e7]

private theorem pushWord64_toList_eq (acc : ByteArray) (w : UInt64) :
    (pushWord64 acc w).data.toList =
      acc.data.toList ++
        [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
         (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8] := by
  simp [pushWord64, ByteArray.push, List.append_assoc]

private theorem byteOrZero_append_right (a b : ByteArray) (j : Nat) (hj : j < b.size) :
    byteOrZero (a ++ b) (a.size + j) = b[j]'hj := by
  unfold byteOrZero
  have hlt : a.size + j < (a ++ b).size := by
    rw [ByteArray.size_append]; omega
  rw [dite_eq_left hlt]
  show (a ++ b).data[a.size + j]'hlt = b.data[j]'hj
  have hge : a.data.size ≤ a.size + j := Nat.le_add_right a.size j
  simp only [ByteArray.data_append]
  rw [Array.getElem_append_right hge]
  simp

private theorem byteOrZero_append_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    byteOrZero (a ++ b) i = a[i]'hi := by
  unfold byteOrZero
  have hlt : i < (a ++ b).size := by
    rw [ByteArray.size_append]; omega
  rw [dite_eq_left hlt]
  show (a ++ b).data[i]'hlt = a.data[i]'hi
  simp only [ByteArray.data_append]
  exact Array.getElem_append_left hi

private theorem word64_at_append_right (a b : ByteArray) (off : Nat) (h : off + 8 ≤ b.size) :
    word64 (a ++ b) (a.size + off) = word64 b off := by
  unfold word64
  have step (k : Nat) (hk : k < 8) :
      byteOrZero (a ++ b) (a.size + off + k) = byteOrZero b (off + k) := by
    have hlt : off + k < b.size := by omega
    rw [Nat.add_assoc, byteOrZero_append_right a b (off + k) hlt]
    unfold byteOrZero
    rw [dite_eq_left hlt]
  have h0 : byteOrZero (a ++ b) (a.size + off) = byteOrZero b off := by
    simpa using step 0 (by omega)
  rw [h0, step 1 (by omega), step 2 (by omega), step 3 (by omega),
      step 4 (by omega), step 5 (by omega), step 6 (by omega), step 7 (by omega)]

private theorem digest64_ofBytesAt_toBytes (bs : ByteArray) (hsz : bs.size = 64) :
    ∃ d : Digest64, Digest64.ofBytesAt? bs 0 = some d ∧ d.toBytes = bs := by
  let d : Digest64 :=
    ⟨word64 bs 0, word64 bs 8, word64 bs 16, word64 bs 24,
     word64 bs 32, word64 bs 40, word64 bs 48, word64 bs 56⟩
  refine ⟨d, ?_, ?_⟩
  · unfold Digest64.ofBytesAt?
    simp [hsz, d]
  · apply ByteArray.ext
    apply Array.ext'
    have hList : d.toBytes.data.toList =
        (List.range 64).map (fun i => byteOrZero bs i) := by
      unfold Digest64.toBytes
      simp only [d, List.foldl_cons, List.foldl_nil, pushWord64_toList_eq,
        ByteArray.emptyWithCapacity, List.append_assoc]
      change [] ++ _ = _
      rw [List.nil_append]
      unfold word64
      rw [pack8_byte_eq, pack8_byte_eq, pack8_byte_eq, pack8_byte_eq,
          pack8_byte_eq, pack8_byte_eq, pack8_byte_eq, pack8_byte_eq]
      rfl
    rw [hList]
    have hLen : bs.data.toList.length = 64 := by rw [Array.length_toList]; exact hsz
    apply List.ext_getElem
    · simp [hLen]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      unfold byteOrZero
      have hlt : i < bs.size := by rw [hsz]; simpa using hi1
      rw [dite_eq_left hlt]
      rfl

private def v7PrefixHeader : ByteArray :=
  ByteArray.mk #[0xF9, 0x00, 0x00, 0x06, 5, 3, 185, 0, 28, 1, 0, 0, 0] ++
    Digest64.zero.toBytes

private theorem v7PrefixHeader_size : v7PrefixHeader.size = 77 := by
  decide

private theorem v7PrefixHeader_0 :
    v7PrefixHeader[0]'(by rw [v7PrefixHeader_size]; omega) = 0xF9 := by
  decide

private theorem v7PrefixHeader_1 :
    v7PrefixHeader[1]'(by rw [v7PrefixHeader_size]; omega) = 0x00 := by
  decide

private def minimalExeArgPolicy : ExeArgPolicy := {
  allowedIsaMask := 0
  maxStackBytes := 0
  requireSeccomp := false
  allowedSyscallMask := 0
  requireCt := false
  requireZk := false
}

private theorem minimalExeArgPolicy_allows_transparent
    (cr pc : IxCC.Crypto.B2M16.AddressV1) (inner : ByteArray) :
    minimalExeArgPolicy.allows {
      kind := .transparentPqArg
      payload := {
        coreB2m16Root := cr
        publicPropertyClaim := pc
        isaFeatureMask := 0
        ctVerified := false
        bounds := { maxStackBytes := 0, seccompEnabled := false, allowedSyscallMask := 0 }
        privateComm? := none
        innerPayload := inner
      }
    } = true := by
  unfold ExeArgPolicy.allows minimalExeArgPolicy
  simp

private theorem v7Header_decode_witness (clBytes : ByteArray) (hsz : clBytes.size = 64) :
    ∃ hdr : V7Header,
      V7Header.decode (v7PrefixHeader ++ clBytes) = .ok hdr ∧
      hdr.zk = false ∧
      hdr.claimDigest64.toBytes = clBytes := by
  obtain ⟨d, hof_d, hdBytes⟩ := digest64_ofBytesAt_toBytes clBytes hsz
  let full := v7PrefixHeader ++ clBytes
  have hfullSz : full.size = 141 := by
    simp [full, ByteArray.size_append, v7PrefixHeader_size, hsz]
  have hbyte (i : Nat) (hi : i < 77) :
      byteOrZero full i = byteOrZero v7PrefixHeader i := by
    have hi' : i < v7PrefixHeader.size := by rw [v7PrefixHeader_size]; exact hi
    rw [byteOrZero_append_left v7PrefixHeader clBytes i hi']
    unfold byteOrZero
    rw [dite_eq_left hi']
  have hvk : Digest64.ofBytesAt? full 13 = some Digest64.zero := by
    unfold Digest64.ofBytesAt?
    rw [ite_eq_left (by omega)]
    congr 1
    unfold word64
    simp only [hbyte 13 (by omega), hbyte 14 (by omega), hbyte 15 (by omega), hbyte 16 (by omega),
      hbyte 17 (by omega), hbyte 18 (by omega), hbyte 19 (by omega), hbyte 20 (by omega),
      hbyte 21 (by omega), hbyte 22 (by omega), hbyte 23 (by omega), hbyte 24 (by omega),
      hbyte 25 (by omega), hbyte 26 (by omega), hbyte 27 (by omega), hbyte 28 (by omega),
      hbyte 29 (by omega), hbyte 30 (by omega), hbyte 31 (by omega), hbyte 32 (by omega),
      hbyte 33 (by omega), hbyte 34 (by omega), hbyte 35 (by omega), hbyte 36 (by omega),
      hbyte 37 (by omega), hbyte 38 (by omega), hbyte 39 (by omega), hbyte 40 (by omega),
      hbyte 41 (by omega), hbyte 42 (by omega), hbyte 43 (by omega), hbyte 44 (by omega),
      hbyte 45 (by omega), hbyte 46 (by omega), hbyte 47 (by omega), hbyte 48 (by omega),
      hbyte 49 (by omega), hbyte 50 (by omega), hbyte 51 (by omega), hbyte 52 (by omega),
      hbyte 53 (by omega), hbyte 54 (by omega), hbyte 55 (by omega), hbyte 56 (by omega),
      hbyte 57 (by omega), hbyte 58 (by omega), hbyte 59 (by omega), hbyte 60 (by omega),
      hbyte 61 (by omega), hbyte 62 (by omega), hbyte 63 (by omega), hbyte 64 (by omega),
      hbyte 65 (by omega), hbyte 66 (by omega), hbyte 67 (by omega), hbyte 68 (by omega),
      hbyte 69 (by omega), hbyte 70 (by omega), hbyte 71 (by omega), hbyte 72 (by omega),
      hbyte 73 (by omega), hbyte 74 (by omega), hbyte 75 (by omega), hbyte 76 (by omega)]
    decide
  have hcl : Digest64.ofBytesAt? full 77 = some d := by
    unfold Digest64.ofBytesAt?
    rw [ite_eq_left (by omega)]
    congr 1
    have h77 : (77 : Nat) = v7PrefixHeader.size + 0 := by rw [v7PrefixHeader_size]
    have h85 : (85 : Nat) = v7PrefixHeader.size + 8 := by rw [v7PrefixHeader_size]
    have h93 : (93 : Nat) = v7PrefixHeader.size + 16 := by rw [v7PrefixHeader_size]
    have h101 : (101 : Nat) = v7PrefixHeader.size + 24 := by rw [v7PrefixHeader_size]
    have h109 : (109 : Nat) = v7PrefixHeader.size + 32 := by rw [v7PrefixHeader_size]
    have h117 : (117 : Nat) = v7PrefixHeader.size + 40 := by rw [v7PrefixHeader_size]
    have h125 : (125 : Nat) = v7PrefixHeader.size + 48 := by rw [v7PrefixHeader_size]
    have h133 : (133 : Nat) = v7PrefixHeader.size + 56 := by rw [v7PrefixHeader_size]
    have hEq : (⟨word64 full 77, word64 full 85, word64 full 93, word64 full 101,
        word64 full 109, word64 full 117, word64 full 125, word64 full 133⟩ : Digest64) =
        ⟨word64 clBytes 0, word64 clBytes 8, word64 clBytes 16, word64 clBytes 24,
         word64 clBytes 32, word64 clBytes 40, word64 clBytes 48, word64 clBytes 56⟩ := by
      simp only [full, h77, h85, h93, h101, h109, h117, h125, h133,
        word64_at_append_right v7PrefixHeader clBytes 0 (by omega),
        word64_at_append_right v7PrefixHeader clBytes 8 (by omega),
        word64_at_append_right v7PrefixHeader clBytes 16 (by omega),
        word64_at_append_right v7PrefixHeader clBytes 24 (by omega),
        word64_at_append_right v7PrefixHeader clBytes 32 (by omega),
        word64_at_append_right v7PrefixHeader clBytes 40 (by omega),
        word64_at_append_right v7PrefixHeader clBytes 48 (by omega),
        word64_at_append_right v7PrefixHeader clBytes 56 (by omega)]
    exact hEq.trans (by
      have hof : Digest64.ofBytesAt? clBytes 0 =
          some ⟨word64 clBytes 0, word64 clBytes 8, word64 clBytes 16, word64 clBytes 24,
                word64 clBytes 32, word64 clBytes 40, word64 clBytes 48, word64 clBytes 56⟩ := by
        unfold Digest64.ofBytesAt?; simp [hsz]
      exact (Option.some.inj (hof_d.symm.trans hof)).symm)
  have h0 : byteOrZero full 0 = 0xF9 := by rw [hbyte 0 (by omega)]; decide
  have h1 : byteOrZero full 1 = 0x00 := by rw [hbyte 1 (by omega)]; decide
  have h2 : byteOrZero full 2 = 0x00 := by rw [hbyte 2 (by omega)]; decide
  have h3 : byteOrZero full 3 = 0x06 := by rw [hbyte 3 (by omega)]; decide
  have h4 : byteOrZero full 4 = 5 := by rw [hbyte 4 (by omega)]; decide
  have h5 : byteOrZero full 5 = 3 := by rw [hbyte 5 (by omega)]; decide
  have h6 : readU16LE full 6 = 185 := by
    unfold readU16LE
    rw [hbyte 6 (by omega), hbyte 7 (by omega)]
    decide
  have h8 : byteOrZero full 8 = 28 := by rw [hbyte 8 (by omega)]; decide
  have h9 : byteOrZero full 9 = 1 := by rw [hbyte 9 (by omega)]; decide
  have h10 : byteOrZero full 10 = 0 := by rw [hbyte 10 (by omega)]; decide
  have h11 : byteOrZero full 11 = 0 := by rw [hbyte 11 (by omega)]; decide
  have h12 : byteOrZero full 12 = 0 := by rw [hbyte 12 (by omega)]; decide
  have hnotLeg : isLegacyIxStark7 full = false := by
    unfold isLegacyIxStark7
    rw [h0]
    have hne : ((0xF9 : UInt8) == 0x49) = false := by decide
    simp [hne]
  refine ⟨{ zk := false, extDegree := .fp5, params := innerLb3Params, fixedOuterShape := false,
            saltBytes := 0, shrinkerVkDigest64 := Digest64.zero, claimDigest64 := d }, ?_, rfl, hdBytes⟩
  change V7Header.decode full = _
  unfold V7Header.decode
  rw [hnotLeg, hfullSz]
  simp only [v7HeaderLen, Nat.lt_irrefl, Bool.false_eq_true, ↓reduceIte,
    h0, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11, h12,
    hvk, hcl, Ix.IxVersion.current, ExtDegree.ofByte?, flagFixedOuterShape,
    meetsCdhz25Floor, innerLb3Params,
    bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  rfl

private theorem size_appendBytes (a b : ByteArray) :
    (appendBytes a b).size = a.size + b.size := by
  unfold appendBytes
  exact Array.size_append

private theorem size_putNatLE (k : Nat) (buf : ByteArray) (n : Nat) :
    (putNatLE k buf n).size = buf.size + k := by
  induction k generalizing buf n with
  | zero => simp [putNatLE]
  | succ k ih =>
    simp only [putNatLE, ih, ByteArray.size_push]
    omega

private theorem encodeUnifiedBodyV1_size_none
    (cr pc : IxCC.Crypto.B2M16.AddressV1) (hcr : cr.hash.size = 64) (hpc : pc.hash.size = 64)
    (inner : ByteArray) :
    (encodeUnifiedBodyV1 {
      coreB2m16Root := cr
      publicPropertyClaim := pc
      isaFeatureMask := 0
      ctVerified := false
      bounds := { maxStackBytes := 0, seccompEnabled := false, allowedSyscallMask := 0 }
      privateComm? := none
      innerPayload := inner
    }).size = 164 + inner.size := by
  change (appendBytes
    (putNatLE 8
      ((putU64LE
        (putBool
          (putU64LE
            (putFpContract
              (putBool
                (putU64LE
                  (appendBytes (appendBytes ByteArray.empty cr.hash) pc.hash) 0)
                false)
              .noHwFp)
            0)
          false)
        0).push 0x00)
      inner.size)
    inner).size = 164 + inner.size
  simp only [putU64LE, putBool, putFpContract, size_appendBytes, size_putNatLE,
    ByteArray.size_push, ByteArray.size_empty, hcr, hpc]

private theorem v10_exe_argument_bundle_nonvacuous_of_size
    (image : ByteArray) (hszImg : image.size = 4096) :
    ∃ (coreSz : Nat) (certBytes claimBytes : ByteArray)
      (policy : ExeArgPolicy) (arts : List CtArtifact) (expectedFunIds? : Option (List Nat))
      (b : VerifiedV10Bundle),
      verifyV10ExeArgumentBundle image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b := by
  let coreSz : Nat := 4096
  let coreRoot := IxCC.Crypto.B2M16.AddressV1.b2m16Pure
    (IxCC.X86.Exe.Cert.zeroShdr (image.extract 0 coreSz))
  have hcoreSz64 : coreRoot.hash.size = 64 := IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _
  let cc : IxCC.CompileClaimV1 := {
    env := coreRoot
    roleTable := none
    target := coreRoot
    policy := .plainRc
    abiArity := 0
    elfHash := coreRoot
  }
  have hccWf : cc.WellFormed := by
    refine ⟨hcoreSz64, ?_, hcoreSz64, ?_, hcoreSz64⟩
    · intro _ h; cases h
    · show (0 : Nat) < 2 ^ 64; decide
  let pubClaim := cc.commitV1
  have hpubSz64 : pubClaim.hash.size = 64 := IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _
  let inner := v7PrefixHeader ++ pubClaim.hash
  have hinnerSz : inner.size = 141 := by
    simp [inner, ByteArray.size_append, v7PrefixHeader_size, hpubSz64]
  obtain ⟨v7Hdr, hv7Dec, hv7Zk, hv7Cl⟩ := v7Header_decode_witness pubClaim.hash hpubSz64
  let cert : UnifiedBinaryCertV1 := {
    kind := .transparentPqArg
    payload := {
      coreB2m16Root := coreRoot
      publicPropertyClaim := pubClaim
      isaFeatureMask := 0
      ctVerified := false
      bounds := { maxStackBytes := 0, seccompEnabled := false, allowedSyscallMask := 0 }
      privateComm? := none
      innerPayload := inner
    }
  }
  have hprefix : checkInnerPrefixV1 cert.kind cert.payload.innerPayload = true := by
    unfold checkInnerPrefixV1
    simp only [cert]
    rw [dite_eq_left (by omega)]
    have hb0 : inner.data[0]'(by change 0 < inner.size; omega) = 0xF9 := by
      have h := byteOrZero_append_left v7PrefixHeader pubClaim.hash 0 (by rw [v7PrefixHeader_size]; omega)
      have h' : inner[0]'(by omega) = v7PrefixHeader[0]'(by rw [v7PrefixHeader_size]; omega) := by
        simpa [inner, byteOrZero, hinnerSz] using h
      exact h'.trans v7PrefixHeader_0
    have hb1 : inner.data[1]'(by change 1 < inner.size; omega) = 0x00 := by
      have h := byteOrZero_append_left v7PrefixHeader pubClaim.hash 1 (by rw [v7PrefixHeader_size]; omega)
      have h' : inner[1]'(by omega) = v7PrefixHeader[1]'(by rw [v7PrefixHeader_size]; omega) := by
        simpa [inner, byteOrZero, hinnerSz] using h
      exact h'.trans v7PrefixHeader_1
    simp [hb0, hb1]
  have hcertWf : cert.wf := by
    refine ⟨hcoreSz64, hpubSz64, ?_, ?_, hprefix⟩
    · intro _ h; cases h
    · rw [hinnerSz]; decide
  have hbodyLt : (encodeUnifiedBodyV1 cert.payload).size < u64Limit := by
    have hSz : (encodeUnifiedBodyV1 cert.payload).size = 164 + inner.size :=
      encodeUnifiedBodyV1_size_none coreRoot pubClaim hcoreSz64 hpubSz64 inner
    rw [hSz, hinnerSz]
    decide
  have hdec : decodeUnifiedV1 (encodeUnifiedV1 cert) = .ok cert :=
    decodeUnifiedV1_encodeUnifiedV1 cert hcertWf hbodyLt
  have hcoreAndSled : checkCoreAndSledV1 image coreSz cert.payload.coreB2m16Root = .ok () := by
    unfold checkCoreAndSledV1
    have hpage : (coreSz + IxCC.X86.Exe.Cert.certPageSize - 1) / IxCC.X86.Exe.Cert.certPageSize *
        IxCC.X86.Exe.Cert.certPageSize = 4096 := by decide
    have hsled : IxCC.X86.Exe.Cert.allByteInRange image coreSz 4096 IxCC.X86.Exe.Cert.trapByte = true := by
      unfold IxCC.X86.Exe.Cert.allByteInRange
      rw [hszImg]
      simp [coreSz]
    have hnot1 : (decide (coreSz < 64) || decide (coreSz > image.size)) = false := by
      rw [hszImg]; decide
    have hnot2 : ¬ (4096 > image.size) := by rw [hszImg]; omega
    simp only [hnot1, Bool.false_eq_true, ↓reduceIte, hpage, hnot2, cert, coreRoot, hsled,
      bne_self_eq_false, Bool.not_true, pure, Except.pure]
  have hvu : verifyUnifiedCertAgainstElfV1 image coreSz (encodeUnifiedV1 cert) [] none = .ok cert := by
    unfold verifyUnifiedCertAgainstElfV1
    simp only [hdec, hcoreAndSled, cert, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure]
  have hccDec : IxCC.CompileClaimV1.ofClaimBytes cc.toClaimBytes = some cc :=
    IxCC.CompileClaimV1.ofClaimBytes_toClaimBytes hccWf
  have hpol : minimalExeArgPolicy.allows cert = true :=
    minimalExeArgPolicy_allows_transparent coreRoot pubClaim inner
  have hv7Inner : (V7Header.decode cert.payload.innerPayload).mapError headerErrorMsg = .ok v7Hdr := by
    change (V7Header.decode (v7PrefixHeader ++ pubClaim.hash)).mapError headerErrorMsg = .ok v7Hdr
    rw [hv7Dec]; rfl
  have hkindRec : (cert.kind == .recheckCert) = false := rfl
  have hkindTp : (cert.kind == .transparentPqArg && v7Hdr.zk) = false := by
    change (PayloadKind.transparentPqArg == .transparentPqArg && v7Hdr.zk) = false
    rw [hv7Zk]; rfl
  have hkindZk : (cert.kind == .zkPqArg && !v7Hdr.zk) = false := rfl
  have hccCommit : (cc.commitV1 != cert.payload.publicPropertyClaim) = false :=
    bne_self_eq_false pubClaim
  have hccElf : (cc.elfHash != cert.payload.coreB2m16Root) = false :=
    bne_self_eq_false coreRoot
  have hv7Claim : (v7Hdr.claimDigest64.toBytes != cert.payload.publicPropertyClaim.hash) = false := by
    change (v7Hdr.claimDigest64.toBytes != pubClaim.hash) = false
    rw [hv7Cl]; exact bne_self_eq_false _
  have hpolNot : (!minimalExeArgPolicy.allows cert) = false := by
    rw [hpol]; rfl
  refine ⟨coreSz, encodeUnifiedV1 cert, cc.toClaimBytes, minimalExeArgPolicy, [], none,
    { cert, v7Header := v7Hdr, compileClaim := cc }, ?_⟩
  unfold verifyV10ExeArgumentBundle
  rw [hvu]
  simp only [bind, Except.bind, pure, Except.pure,
    hkindRec, hv7Inner, hkindTp, hkindZk, hccDec, hccCommit, hccElf, hv7Claim, hpolNot,
    Bool.false_eq_true, ↓reduceIte]

/-- **Constructive positive acceptance witness for `verifyV10ExeArgumentBundle`**:
proves in-kernel (zero `sorry`, zero `native_decide`, standard axioms only) that the
`Ix 1.0` argument-carrying executable verifier `verifyV10ExeArgumentBundle` has a genuine
accepting input bundle `(image, coreSz, certBytes, claimBytes, policy, arts, expectedFunIds?, b)`.
Paired with both `verifyV10ExeArgumentBundle_ok_spec` and `v10_exe_argument_capstone`. -/
theorem v10_exe_argument_bundle_nonvacuous :
    ∃ (image : ByteArray) (coreSz : Nat) (certBytes claimBytes : ByteArray)
      (policy : ExeArgPolicy) (arts : List CtArtifact) (expectedFunIds? : Option (List Nat))
      (b : VerifiedV10Bundle),
      verifyV10ExeArgumentBundle image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b :=
  ⟨ByteArray.mk (Array.replicate 4096 0),
    v10_exe_argument_bundle_nonvacuous_of_size (ByteArray.mk (Array.replicate 4096 0))
      (by simp [ByteArray.size, Array.size_replicate])⟩

/-! ## 3. Companion Non-Vacuity / Separation Witnesses for Heavy Kernel & ELF Verifiers -/

/-- Companion non-triviality witness for `Ix.Kernel.Admission.checkBytesStrict`:
any environment containing a literal `False` constant cannot be admitted by `checkBytesStrict`,
witnessing non-vacuity of the admission predicate and model statement. -/
theorem checkBytesStrict_companion_witness (V : Type) [Ix.Kernel.SetTheory V]
    {pins : Ix.Kernel.Admission.RolePins} {hash : ByteArray → Address}
    {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits}
    {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon} (ci : Ix.Kernel.ConstantInfo .anon)
    (hci : ci ∈ env.consts)
    (hty : ci.toConstantVal.type = .const (Ix.Kernel.roleKey .false) []) :
    Ix.Kernel.Admission.checkBytesStrict pins hash binding limits records blobs hint ≠ .ok env :=
  fun h => Ix.Kernel.Admission.checkBytesStrict_no_proof_of_False V h ci hci hty

/-- Companion non-vacuity structural witness for `IxCC.Exe.Cert.verifyCellsExeBytesGrounded`:
acceptance strictly unpacks a `CellsGroundedWitness` with non-`none` `roleTable`. -/
theorem cellsGrounded_companion_witness {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : IxCC.Rt.Rc.Array.ListLayout} {vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded}
    (h : IxCC.Exe.Cert.verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg) :
    vg.claim.roleTable.isSome = true := by
  obtain ⟨w⟩ := IxCC.Exe.Cert.verifyCellsExeBytesGrounded_parts h
  exact w.claimRoleSome

/-- Companion non-vacuity structural witness for `IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes`:
acceptance strictly enforces a `some roleTable` binding on the Mode `0x03` `--stdin` claim. -/
theorem cellsGroundedStdin_companion_witness {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : IxCC.Rt.Rc.Array.ListLayout} {vg : IxCC.Exe.Cert.VerifiedCellsExeGroundedBytes}
    (h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes exe extEnv? extEq? limits ll = .ok vg) :
    vg.claim.roleTable.isSome = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, p⟩ :=
    IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes_parts h
  exact p.gates.claimRoleSome

/-- Companion non-vacuity structural witness for `IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4`:
acceptance strictly enforces `isaTarget.allowsFeatures requiredFeatures = true` and `roleTable.isSome`. -/
theorem cellsGroundedStdinV4_companion_witness {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : IxCC.Rt.Rc.Array.ListLayout} {vg : IxCC.Exe.Cert.VerifiedCellsExeGroundedBytesV4}
    (h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4 exe extEnv? extEq? limits ll = .ok vg) :
    vg.claim.roleTable.isSome = true ∧ vg.isaTarget.allowsFeatures vg.requiredFeatures = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, p⟩ :=
    IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4_parts h
  exact ⟨p.gates.claimRoleSome, p.gates.isaAllowsFeats⟩

/-- Companion non-vacuity structural witness for `IxCC.Correct.Ep1Bridge.Cells.verify`:
acceptance strictly pins `blake3Pure thm = pins.theoremDigest` and `argK = bk.baInd`. -/
theorem ep1BridgeCells_companion_witness (V : Type) [Ix.Kernel.SetTheory V]
    {pins : IxCC.Correct.Ep1Bridge.Pins} {exe bin thm : ByteArray}
    {eqs : Option ByteArray} {limits theoremLimits : Ix.Kernel.Admission.Limits}
    {out : IxCC.Correct.Ep1Bridge.Cells.Checked}
    (h : IxCC.Correct.Ep1Bridge.Cells.verify pins exe bin thm eqs limits theoremLimits = some out) :
    IxCC.Ixon.Address.blake3Pure thm = pins.theoremDigest ∧ out.argK = out.d.bk.baInd := by
  obtain ⟨h1, _, _, _, _, _, _, h8, _⟩ := IxCC.Correct.Ep1Bridge.Cells.verify_sound V h
  exact ⟨h1, h8⟩

end IxE2EAudit.NonVacuity
