module

public import IxCK.ConIx.NbECache
public import IxCK.ConIx.ProofBlankHExpr
public import IxCK.Kernel.Verify.NativeCore
public import IxCK.Kernel.Rules.Transport
public import IxCK.Kernel.Verify.NativeTypes

@[expose] public section

/-!
# Bitwise, Epoch Disjointness, & Lazy-`let` Semantics (`IxCK.ConIx.Verify.NbELets`)

Foundational Sections 1–4 for `IxCK.ConIx.NbECache`, `IxCK.ConIx.NbERed`, and `IxCK.ConIx.NbE`:
1. **Bitwise & Disjoint 2-Epoch Bit-Packing Lemmas** (`packEpochHash_hi`, `packLimCaps_hi/lo`,
   `limCapsOk_sound`, `nextCrossEpoch_spec`, `nextTaskEpoch_spec`, `crossEpoch_ne_taskEpoch`,
   and array fill specs).
2. **Pure Homomorphic Lazy-`let` Semantics (`expandLets` & `NbELetInv`)**:
   `Expr.letsBelow`, `expandLets`, `NbELetStore.Wf`, `NbELetStore.push_spec`,
   `NbELetInv.push`, `NbELetStore.checkLetFVar_sound`, and exact commutation with
   `instantiate1`, `instantiateList`, `mkAppN`, and `getAppFn`/`getAppArgs`.
3. **Executable Memoized Helper Soundness**:
   `nbeExpandLetsDeep_spec`, `nbeWscopedMemoGo_sound`, and `nbeWscopedListMemoGo_sound`.

Strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Mode Key Role Level LevelParam Literal BinderMeta PropWhen
  Expr HExpr Env EnvExt StoreClosed SubstMemo InternCache
  hexprEqFO fvarBoundDeep hexprEqFO_toExpr Infer.lift_fvarBound)
open Ix.Kernel.Rules (Grade Infer)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Section 1: Bitwise, Epoch Disjointness, & Array Fill Helpers -/

theorem nbe_u32_or_zero (x : UInt32) : (x ||| (0 : UInt32)) = x := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp

theorem nbe_u64_or_zero (x : UInt64) : (x ||| (0 : UInt64)) = x := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp

theorem nbe_u8_or_zero (x : UInt8) : (x ||| (0 : UInt8)) = x := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp

theorem nbe_nat_blt_eq_true {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq_true_of_le h

theorem nat_blt_eq_false {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_lt.mpr h)

theorem nat_lt_of_blt_eq_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

theorem nat_le_of_blt_ne_true {a b : Nat} (h : ¬ Nat.blt a b = true) : b ≤ a := by
  by_cases hlt : a < b
  · exact absurd (nbe_nat_blt_eq_true hlt) h
  · omega

theorem expr_constsResolve_mono {md : Mode} {env₁ env₂ : Env md} (hext : EnvExt env₁ env₂) :
    ∀ {e : Expr md}, e.constsResolve env₁ = true → e.constsResolve env₂ = true := by
  have hkeep : ∀ k, (env₁.find? k).isSome = true → (env₂.find? k).isSome = true := by
    intro k hk
    cases hf : env₁.find? k with
    | none => rw [hf] at hk; exact nomatch hk
    | some ci => rw [hext.find hf]; rfl
  intro e
  induction e with
  | bvar _ | sort _ => intro h; exact h
  | const n _ => intro h; exact hkeep n h
  | fvar _ _ iht => intro h; exact iht h
  | lit l =>
    intro h
    cases l with
    | natVal _ =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact ⟨⟨hkeep _ h.1.1, hkeep _ h.1.2⟩, hkeep _ h.2⟩
    | strVal _ =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hkeep _ h.1.1.1.1.1.1.1.1.1, hkeep _ h.1.1.1.1.1.1.1.1.2⟩,
        hkeep _ h.1.1.1.1.1.1.1.2⟩, hkeep _ h.1.1.1.1.1.1.2⟩,
        hkeep _ h.1.1.1.1.1.2⟩, hkeep _ h.1.1.1.1.2⟩,
        hkeep _ h.1.1.1.2⟩, hkeep _ h.1.1.2⟩, hkeep _ h.1.2⟩, hkeep _ h.2⟩
  | app _ _ ihf iha | lam _ _ _ ihf iha | forallE _ _ _ ihf iha =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s _ _ ihs =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨hkeep s h.1, ihs h.2⟩

theorem array_getD_push_spec {α : Type} (a : Array α) (v d : α) (j : Nat)
    (hj : j < a.size + 1) :
    (a.push v).getD j d = if j < a.size then a.getD j d else v := by
  have h1 : (a.push v).getD j d = (a.push v)[j]'(by simp [hj]) := by
    simp [Array.getD, hj]
  rw [h1]
  by_cases hlt : j < a.size
  · rw [ite_eq_left hlt, Array.getElem_push_lt hlt]
    simp [Array.getD, hlt]
  · rw [ite_eq_right hlt]
    have hjeq : j = a.size := by omega
    subst hjeq
    exact Array.getElem_push_eq

theorem array_getD_range_eq {α : Type} (a : Array α) {base count rel : Nat}
    (hbound : base + count ≤ a.size) (hrel : rel < count) (d : α) :
    a.getD (base + rel) d = ((a.toList.drop base).take count)[rel]'(by
      rw [List.length_take, List.length_drop, Array.length_toList]; omega) := by
  have hlt : base + rel < a.size := by omega
  simp only [Array.getD, hlt, ↓reduceDIte, List.getElem_take, List.getElem_drop]
  rfl

theorem fvarLeaves_empty_of_zero {md : Mode} {e : Expr md}
    (h : fvarBoundDeep e = 0) : e.fvarLeaves = [] := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => rw [Expr.fvarLeaves.eq_def]
  | fvar _ _ _ => simp [fvarBoundDeep] at h
  | app f a ihf iha =>
    simp only [fvarBoundDeep, Nat.max_eq_zero_iff] at h
    rw [Expr.fvarLeaves.eq_def]; dsimp only; rw [ihf h.1, iha h.2]; rfl
  | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
    simp only [fvarBoundDeep, Nat.max_eq_zero_iff] at h
    rw [Expr.fvarLeaves.eq_def]; dsimp only; rw [iht h.1, ihb h.2]; rfl
  | letE ty v b _ iht ihv ihb =>
    simp only [fvarBoundDeep, Nat.max_eq_zero_iff] at h
    rw [Expr.fvarLeaves.eq_def]; dsimp only; rw [iht h.1.1, ihv h.1.2, ihb h.2]; rfl
  | proj _ _ s ihs =>
    dsimp only [fvarBoundDeep] at h
    rw [Expr.fvarLeaves.eq_def]; dsimp only; exact ihs h

theorem fvarsBelow_of_fvarRange_le {md : Mode} {d : Nat} :
    ∀ {e : Expr md}, e.fvarRange ≤ d → e.fvarsBelow d := by
  intro e
  induction e <;> intro h <;> simp_all [Expr.fvarRange, Expr.fvarsBelow, Nat.max_le] <;> omega

theorem instantiateList_bvar_arr_range_closed {md : Mode} {argsRev : Array (HExpr md)}
    {base count d i : Nat} (hbound : base + count ≤ argsRev.size)
    (hCl : ∀ v ∈ argsRev.toList, v.toExpr.bvarBound = 0) (hge : d ≤ i) :
    (Expr.bvar i).instantiateList (((argsRev.toList.drop base).take count).map HExpr.toExpr) d =
      if Nat.blt (i - d) count then (argsRev.getD (base + (i - d)) HExpr.dummy).toExpr
      else Expr.bvar (d + ((i - d) - count)) := by
  have hlen : ((argsRev.toList.drop base).take count).length = count := by
    rw [List.length_take, List.length_drop, Array.length_toList]; omega
  rw [Expr.instantiateList.eq_def]; dsimp only
  rw [ite_eq_right (Nat.not_lt.mpr hge)]
  by_cases hrel : i - d < count
  · have hrelB : Nat.blt (i - d) count = true := nbe_nat_blt_eq_true hrel
    have hltM : i - d < (((argsRev.toList.drop base).take count).map HExpr.toExpr).length := by
      rw [List.length_map, hlen]; exact hrel
    rw [dite_eq_left_of_eq_true (eq_true hltM), ite_eq_left hrelB]
    rw [array_getD_range_eq argsRev hbound hrel HExpr.dummy]
    have hmem : ((argsRev.toList.drop base).take count)[i - d]'(by rw [hlen]; exact hrel) ∈ argsRev.toList :=
      List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem ..))
    have hbb : (((argsRev.toList.drop base).take count)[i - d]'(by rw [hlen]; exact hrel)).toExpr.bvarBound ≤ d := by
      rw [hCl _ hmem]; exact Nat.zero_le d
    simp only [List.getElem_map]
    exact Expr.instantiateList_of_bvarBound_le _ _ d hbb
  · have hrelB : Nat.blt (i - d) count = false := nat_blt_eq_false (Nat.le_of_not_lt hrel)
    have hltM : ¬ (i - d < (((argsRev.toList.drop base).take count).map HExpr.toExpr).length) := by
      rw [List.length_map, hlen]; exact hrel
    rw [dite_eq_right_of_eq_false (eq_false hltM), ite_eq_right (by rw [hrelB]; decide)]
    rw [List.length_map, hlen]
    congr 1; omega

theorem beqU8_iff (a b : UInt8) : beqU8 a b = true ↔ a = b := by
  unfold beqU8
  constructor
  · intro h; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h))
  · intro h; subst h; exact Nat.beq_refl _

theorem beqU32_iff (a b : UInt32) : beqU32 a b = true ↔ a = b := by
  unfold beqU32
  constructor
  · intro h; exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h))
  · intro h; subst h; exact Nat.beq_refl _

theorem beqU64_iff (a b : UInt64) : beqU64 a b = true ↔ a = b := by
  unfold beqU64
  constructor
  · intro h; exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h))
  · intro h; subst h; exact Nat.beq_refl _

theorem u32Le_iff (a b : UInt32) : u32Le a b = true ↔ a.toNat ≤ b.toNat := by
  unfold u32Le
  exact ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

theorem u64Le_iff (a b : UInt64) : u64Le a b = true ↔ a.toNat ≤ b.toNat := by
  unfold u64Le
  exact ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

theorem packEpochHash_hi (ep : UInt32) (h : UInt64) :
    ((packEpochHash ep h) >>> (32 : UInt64)).toUInt32 = ep := by
  unfold packEpochHash
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  change (((ep.toUInt64 <<< (32 : UInt64) ||| (h >>> (32 : UInt64) ^^^ h &&& (0xFFFFFFFF : UInt64))) >>> (32 : UInt64)).toUInt32.toNat).testBit i = ep.toNat.testBit i
  by_cases hi : i < 32
  · have hlt64 : i + 32 < 64 := by omega
    have hhi0 : Nat.testBit (h.toNat >>> 32) (i + 32) = false := by
      rw [Nat.testBit_shiftRight]; exact Nat.testBit_lt_two_pow (by
        have hlt := h.toBitVec.isLt
        have hp : 2 ^ 64 ≤ 2 ^ (32 + (i + 32)) := Nat.pow_le_pow_right (by omega) (by omega)
        change h.toNat < 2 ^ 64 at hlt; omega)
    have hm0 : Nat.testBit 4294967295 (i + 32) = false :=
      Nat.testBit_lt_two_pow (by
        have hp : 2 ^ 32 ≤ 2 ^ (i + 32) := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_or,
               UInt64.toNat_shiftLeft, UInt64.toNat_xor, UInt64.toNat_and, UInt32.toNat_toUInt64,
               show (32 : UInt64).toNat % 64 = 32 from rfl,
               show (0xFFFFFFFF : UInt64).toNat = 4294967295 from rfl,
               Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
               Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
               Nat.testBit_shiftLeft,
               show 32 + i = i + 32 by omega, hlt64, hhi0, hm0,
               show 32 ≤ i + 32 by omega, Nat.add_sub_cancel, Bool.and_false, Bool.xor_false, Bool.or_false]
  · have hge : 32 ≤ i := Nat.le_of_not_lt hi
    have hep0 : ep.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
      have hlt := ep.toBitVec.isLt
      have hp : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      change ep.toNat < 2 ^ 32 at hlt; omega)
    have hlhs0 : (((ep.toUInt64 <<< (32 : UInt64) ||| (h >>> (32 : UInt64) ^^^ h &&& (0xFFFFFFFF : UInt64))) >>> (32 : UInt64)).toUInt32.toNat).testBit i = false := by
      rw [UInt64.toNat_toUInt32, Nat.testBit_mod_two_pow]; simp [hi]
    rw [hlhs0, hep0]

theorem packEpochHash_ep_eq {ep₁ ep₂ : UInt32} {h₁ h₂ : UInt64}
    (heq : packEpochHash ep₁ h₁ = packEpochHash ep₂ h₂) : ep₁ = ep₂ := by
  have h := congrArg (fun x : UInt64 => (x >>> (32 : UInt64)).toUInt32) heq
  rwa [packEpochHash_hi, packEpochHash_hi] at h

theorem packLimCaps_hi (lim caps : UInt32) :
    ((packLimCaps lim caps) >>> (32 : UInt64)).toUInt32 = lim := by
  unfold packLimCaps
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  change (((lim.toUInt64 <<< (32 : UInt64) ||| caps.toUInt64) >>> (32 : UInt64)).toUInt32.toNat).testBit i = lim.toNat.testBit i
  by_cases hi : i < 32
  · have hlt64 : 32 + i < 64 := by omega
    have hc0 : caps.toNat.testBit (32 + i) = false := Nat.testBit_lt_two_pow (by
      have hlt := caps.toBitVec.isLt
      have hp : 2 ^ 32 ≤ 2 ^ (32 + i) := Nat.pow_le_pow_right (by omega) (by omega)
      change caps.toNat < 2 ^ 32 at hlt; omega)
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_or,
               UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
               show (32 : UInt64).toNat % 64 = 32 from rfl,
               Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
               Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
               hlt64, hc0, show 32 ≤ 32 + i by omega, Nat.add_sub_cancel_left, Bool.or_false]
  · have hge : 32 ≤ i := Nat.le_of_not_lt hi
    have hlim0 : lim.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
      have hlt := lim.toBitVec.isLt
      have hp : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      change lim.toNat < 2 ^ 32 at hlt; omega)
    rw [UInt64.toNat_toUInt32, Nat.testBit_mod_two_pow, hlim0]; simp [hi]

theorem packLimCaps_lo (lim caps : UInt32) :
    (packLimCaps lim caps).toUInt32 = caps := by
  unfold packLimCaps
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  change ((lim.toUInt64 <<< (32 : UInt64) ||| caps.toUInt64).toUInt32.toNat).testBit i = caps.toNat.testBit i
  by_cases hi : i < 32
  · have hlt64 : i < 64 := by omega
    have hnotge : ¬ (32 ≤ i) := by omega
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
               show (32 : UInt64).toNat % 64 = 32 from rfl,
               Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
               Nat.testBit_or, Nat.testBit_shiftLeft, hlt64, hnotge, decide_false, Bool.false_and, Bool.false_or]
  · have hge : 32 ≤ i := Nat.le_of_not_lt hi
    have hcaps0 : caps.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
      have hlt := caps.toBitVec.isLt
      have hp : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      change caps.toNat < 2 ^ 32 at hlt; omega)
    rw [UInt64.toNat_toUInt32, Nat.testBit_mod_two_pow, hcaps0]; simp [hi]

theorem limCapsOk_sound {rl ec taskLim taskCaps : UInt32}
    (h : limCapsOk (packLimCaps rl ec) taskLim taskCaps = true) :
    rl.toNat ≤ taskLim.toNat ∧ nbeCapsOk ec taskCaps = true := by
  unfold limCapsOk at h
  rw [packLimCaps_hi, packLimCaps_lo, Bool.and_eq_true] at h
  exact ⟨(u32Le_iff rl taskLim).mp h.1, h.2⟩

/-- Cross-task epochs live strictly in `[1, 0x7FFFFFFF]`. -/
def ValidCrossEpoch (ep : UInt32) : Prop :=
  1 ≤ ep.toNat ∧ ep.toNat ≤ 0x7FFFFFFF

/-- Task-local epochs live strictly in `[0x80000001, 0xFFFFFFFF]`. -/
def ValidTaskEpoch (te : UInt32) : Prop :=
  0x80000001 ≤ te.toNat ∧ te.toNat ≤ 0xFFFFFFFF

theorem crossEpoch_ne_taskEpoch {ep te : UInt32}
    (h1 : ValidCrossEpoch ep) (h2 : ValidTaskEpoch te) : ep ≠ te := by
  intro heq; subst heq; unfold ValidCrossEpoch at h1; unfold ValidTaskEpoch at h2; omega

theorem validCrossEpoch_ne_zero {ep : UInt32} (h : ValidCrossEpoch ep) : ep ≠ (0 : UInt32) := by
  intro heq; subst heq; exact absurd h.1 (by decide)

theorem validTaskEpoch_ne_zero {te : UInt32} (h : ValidTaskEpoch te) : te ≠ (0 : UInt32) := by
  intro heq; subst heq; exact absurd h.1 (by decide)

theorem initEpoch32_validCross : ValidCrossEpoch initEpoch32 := by
  unfold ValidCrossEpoch initEpoch32; decide

theorem initTaskEpoch32_validTask : ValidTaskEpoch initTaskEpoch32 := by
  unfold ValidTaskEpoch initTaskEpoch32; decide

theorem nextCrossEpoch_spec {ep : UInt32} (h : ValidCrossEpoch ep) :
    let (ep', wrapped) := nextCrossEpoch ep
    ValidCrossEpoch ep' ∧ (wrapped = false → ep.toNat < ep'.toNat) := by
  unfold nextCrossEpoch maxCrossEpoch32
  by_cases hmax : (ep == (0x7FFFFFFF : UInt32)) = true
  · rw [ite_eq_left hmax]; dsimp only
    exact ⟨initEpoch32_validCross, fun hf => nomatch hf⟩
  · rw [ite_eq_right hmax]; dsimp only
    have hmaxB : ¬ (beqU32 ep (0x7FFFFFFF : UInt32) = true) := hmax
    have hne : ep.toNat ≠ 0x7FFFFFFF := fun heq =>
      hmaxB ((beqU32_iff _ _).mpr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq)))
    have ⟨hlo, hhi⟩ := h
    have hlt : ep.toNat < 0x7FFFFFFF := by omega
    have hadd : (ep + (1 : UInt32)).toNat = ep.toNat + 1 := by
      change (ep.toNat + 1) % 4294967296 = ep.toNat + 1; omega
    exact ⟨⟨by rw [hadd]; omega, by rw [hadd]; omega⟩, fun _ => by rw [hadd]; omega⟩

theorem nextTaskEpoch_spec {te : UInt32} (h : ValidTaskEpoch te) :
    let (te', wrapped) := nextTaskEpoch te
    ValidTaskEpoch te' ∧ (wrapped = false → te.toNat < te'.toNat) := by
  unfold nextTaskEpoch maxEpoch32
  by_cases hmax : (te == (0xFFFFFFFF : UInt32)) = true
  · rw [ite_eq_left hmax]; dsimp only
    exact ⟨initTaskEpoch32_validTask, fun hf => nomatch hf⟩
  · rw [ite_eq_right hmax]; dsimp only
    have hmaxB : ¬ (beqU32 te (0xFFFFFFFF : UInt32) = true) := hmax
    have hne : te.toNat ≠ 0xFFFFFFFF := fun heq =>
      hmaxB ((beqU32_iff _ _).mpr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq)))
    have ⟨hlo, hhi⟩ := h
    have hlt : te.toNat < 0xFFFFFFFF := by omega
    have hadd : (te + (1 : UInt32)).toNat = te.toNat + 1 := by
      change (te.toNat + 1) % 4294967296 = te.toNat + 1; omega
    exact ⟨⟨by rw [hadd]; omega, by rw [hadd]; omega⟩, fun _ => by rw [hadd]; omega⟩

theorem emptyU8_size (n : Nat) : (emptyU8 n).size = 0 := by unfold emptyU8; simp
theorem nbe_emptyU32_size (n : Nat) : (emptyU32 n).size = 0 := by unfold emptyU32; simp
theorem nbe_emptyU64_size (n : Nat) : (emptyU64 n).size = 0 := by unfold emptyU64; simp

theorem nbe_mkFill64_size (n : Nat) (v : UInt64) : (mkFill64 n v).size = n := by
  have hloop : ∀ (k : Nat) (acc : Array UInt64) (w : UInt64),
      (mkFill64Loop k acc w).size = acc.size + k := by
    intro k
    refine Nat.strongRecOn k fun k ih => ?_
    intro acc w
    match k with
    | 0 => simp [mkFill64Loop]
    | 1 => simp [mkFill64Loop]
    | m + 2 => unfold mkFill64Loop; rw [ih m (by omega)]; simp; omega
  unfold mkFill64
  rw [hloop n (emptyU64 n) (v ||| (0 : UInt64)), nbe_emptyU64_size]; omega

theorem nbe_mkFill32_size (n : Nat) (v : UInt32) : (mkFill32 n v).size = n := by
  have hloop : ∀ (k : Nat) (w : UInt32) (acc : Array UInt32),
      (mkFill32Loop w k acc).size = acc.size + k := by
    intro k
    refine Nat.strongRecOn k fun k ih => ?_
    intro w acc
    match k with
    | 0 => simp [mkFill32Loop]
    | 1 => simp [mkFill32Loop]
    | m + 2 => unfold mkFill32Loop; rw [ih m (by omega)]; simp; omega
  unfold mkFill32
  rw [hloop n (v ||| (0 : UInt32)) (emptyU32 n), nbe_emptyU32_size]; omega

theorem nbeMkFillHExpr_size (n : Nat) : (nbeMkFillHExpr n).size = n := by
  have hloop : ∀ (k : Nat) (acc : Array (HExpr .anon)),
      (nbeMkFillHExprLoop k acc).size = acc.size + k := by
    intro k
    refine Nat.strongRecOn k fun k ih => ?_
    intro acc
    match k with
    | 0 => simp [nbeMkFillHExprLoop]
    | 1 => simp [nbeMkFillHExprLoop]
    | m + 2 => unfold nbeMkFillHExprLoop; rw [ih m (by omega)]; simp; omega
  unfold nbeMkFillHExpr; rw [hloop n (Array.emptyWithCapacity n)]; simp

theorem nbeMkFillLvl_size (n : Nat) : (nbeMkFillLvl n).size = n := by
  have hloop : ∀ (k : Nat) (acc : Array Level),
      (nbeMkFillLvlLoop k acc).size = acc.size + k := by
    intro k
    refine Nat.strongRecOn k fun k ih => ?_
    intro acc
    match k with
    | 0 => simp [nbeMkFillLvlLoop]
    | 1 => simp [nbeMkFillLvlLoop]
    | m + 2 => unfold nbeMkFillLvlLoop; rw [ih m (by omega)]; simp; omega
  unfold nbeMkFillLvl; rw [hloop n (Array.emptyWithCapacity n)]; simp

theorem nbeMkFillLvlList_size (n : Nat) : (nbeMkFillLvlList n).size = n := by
  have hloop : ∀ (k : Nat) (acc : Array (List Level)),
      (nbeMkFillLvlListLoop k acc).size = acc.size + k := by
    intro k
    refine Nat.strongRecOn k fun k ih => ?_
    intro acc
    match k with
    | 0 => simp [nbeMkFillLvlListLoop]
    | 1 => simp [nbeMkFillLvlListLoop]
    | m + 2 => unfold nbeMkFillLvlListLoop; rw [ih m (by omega)]; simp; omega
  unfold nbeMkFillLvlList; rw [hloop n (Array.emptyWithCapacity n)]; simp

theorem nbe_mkFillU8_size (n : Nat) (v : UInt8) : (mkFillU8 n v).size = n := by
  have hloop : ∀ (k : Nat) (w : UInt8) (acc : Array UInt8),
      (mkFillU8Loop w k acc).size = acc.size + k := by
    intro k
    refine Nat.strongRecOn k fun k ih => ?_
    intro w acc
    match k with
    | 0 => simp [mkFillU8Loop]
    | 1 => simp [mkFillU8Loop]
    | m + 2 => unfold mkFillU8Loop; rw [ih m (by omega)]; simp; omega
  unfold mkFillU8
  rw [hloop n (v ||| (0 : UInt8)) (emptyU8 n), emptyU8_size]; omega

private theorem array_push_getD_zero {α : Type} (acc : Array α) (z : α)
    (hacc : ∀ j, acc.getD j z = z) (j : Nat) : (acc.push z).getD j z = z := by
  by_cases hj : j < acc.size + 1
  · rw [array_getD_push_spec acc z z j hj]
    by_cases hlt : j < acc.size
    · rw [ite_eq_left hlt]; exact hacc j
    · rw [ite_eq_right hlt]
  · simp [Array.getD, Array.size_push, hj]

theorem mkFill64_getD_zero (n i : Nat) :
    (mkFill64 n (0 : UInt64)).getD i (0 : UInt64) = (0 : UInt64) := by
  have hloop : ∀ (k : Nat) (acc : Array UInt64),
      (∀ j, acc.getD j (0 : UInt64) = (0 : UInt64)) →
      ∀ j, (mkFill64Loop k acc (0 : UInt64)).getD j (0 : UInt64) = (0 : UInt64) := by
    intro k
    refine Nat.strongRecOn k fun k ih => ?_
    intro acc hacc j
    match k with
    | 0 => exact hacc j
    | 1 => unfold mkFill64Loop; rw [nbe_u64_or_zero]; exact array_push_getD_zero acc 0 hacc j
    | m + 2 =>
      unfold mkFill64Loop; rw [nbe_u64_or_zero]
      exact ih m (by omega) _ (array_push_getD_zero _ 0 (array_push_getD_zero acc 0 hacc)) j
  unfold mkFill64; rw [nbe_u64_or_zero]
  exact hloop n (emptyU64 n) (fun j => by simp [Array.getD, nbe_emptyU64_size]) i

theorem mkFillU8_getD_zero (n i : Nat) :
    (mkFillU8 n (0 : UInt8)).getD i (0 : UInt8) = (0 : UInt8) := by
  have hloop : ∀ (k : Nat) (acc : Array UInt8),
      (∀ j, acc.getD j (0 : UInt8) = (0 : UInt8)) →
      ∀ j, (mkFillU8Loop (0 : UInt8) k acc).getD j (0 : UInt8) = (0 : UInt8) := by
    intro k
    refine Nat.strongRecOn k fun k ih => ?_
    intro acc hacc j
    match k with
    | 0 => exact hacc j
    | 1 => unfold mkFillU8Loop; rw [nbe_u8_or_zero]; exact array_push_getD_zero acc 0 hacc j
    | m + 2 =>
      unfold mkFillU8Loop; rw [nbe_u8_or_zero]
      exact ih m (by omega) _ (array_push_getD_zero _ 0 (array_push_getD_zero acc 0 hacc)) j
  unfold mkFillU8; rw [nbe_u8_or_zero]
  exact hloop n (emptyU8 n) (fun j => by simp [Array.getD, emptyU8_size]) i

/-! ## Section 2: Pure Homomorphic Lazy-`let` Semantics (`expandLets` & `NbELetInv`) -/

/-- Every lazy-`let` fvar (`idx ≥ nbeLetFVarBase`) occurring anywhere in `e` (including inside
regular fvar types) has index `< nbeLetFVarBase + n`. -/
def _root_.Ix.Kernel.Expr.letsBelow (n : Nat) : Expr .anon → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar idx ty =>
    (nbeLetFVarBase ≤ idx → idx - nbeLetFVarBase < n) ∧ letsBelow n ty
  | .app f a | .lam f a _ | .forallE f a _ =>
    letsBelow n f ∧ letsBelow n a
  | .letE ty v b _ =>
    letsBelow n ty ∧ letsBelow n v ∧ letsBelow n b
  | .proj _ _ sub => letsBelow n sub

theorem _root_.Ix.Kernel.Expr.letsBelow.mono {n m : Nat} (hle : n ≤ m) :
    ∀ {e : Expr .anon}, e.letsBelow n → e.letsBelow m := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
  | fvar _ _ iht => rintro ⟨h1, h2⟩; exact ⟨fun hge => Nat.lt_of_lt_of_le (h1 hge) hle, iht h2⟩
  | app _ _ ihf iha | lam _ _ _ ihf iha | forallE _ _ _ ihf iha =>
    rintro ⟨h1, h2⟩; exact ⟨ihf h1, iha h2⟩
  | letE _ _ _ _ iht ihv ihb => rintro ⟨h1, h2, h3⟩; exact ⟨iht h1, ihv h2, ihb h3⟩
  | proj _ _ _ ihs => intro h1; exact ihs h1

theorem letsBelow_zero_of_fvarBoundDeep_le :
    ∀ {e : Expr .anon}, fvarBoundDeep e ≤ nbeLetFVarBase → e.letsBelow 0 := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
  | fvar idx ty iht =>
    intro h; dsimp only [fvarBoundDeep] at h
    exact ⟨fun hge => by omega, iht (by omega)⟩
  | app _ _ ihf iha | lam _ _ _ ihf iha | forallE _ _ _ ihf iha =>
    intro h; dsimp only [fvarBoundDeep] at h
    exact ⟨ihf (by omega), iha (by omega)⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro h; dsimp only [fvarBoundDeep] at h
    exact ⟨iht (by omega), ihv (by omega), ihb (by omega)⟩
  | proj _ _ _ ihs => intro h; exact ihs h

theorem fvarBoundDeep_le_of_letsBelow_zero :
    ∀ {e : Expr .anon}, e.letsBelow 0 → fvarBoundDeep e ≤ nbeLetFVarBase := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; simp [fvarBoundDeep, nbeLetFVarBase]
  | fvar idx ty iht =>
    rintro ⟨h1, h2⟩
    have hlt : idx < nbeLetFVarBase := by
      by_cases hge : nbeLetFVarBase ≤ idx
      · have := h1 hge; omega
      · omega
    have hty := iht h2
    dsimp only [fvarBoundDeep]; omega
  | app _ _ ihf iha | lam _ _ _ ihf iha | forallE _ _ _ ihf iha =>
    rintro ⟨h1, h2⟩
    have h1' := ihf h1; have h2' := iha h2
    dsimp only [fvarBoundDeep]; omega
  | letE _ _ _ _ iht ihv ihb =>
    rintro ⟨h1, h2, h3⟩
    have h1' := iht h1; have h2' := ihv h2; have h3' := ihb h3
    dsimp only [fvarBoundDeep]; omega
  | proj _ _ _ ihs => intro h1; exact ihs h1

theorem letsBelow_zero_iff_hHasNoLetFVar {e : HExpr .anon} (he : e.Wf) :
    hHasNoLetFVar e = true ↔ e.toExpr.letsBelow 0 := by
  unfold hHasNoLetFVar
  constructor
  · intro h
    have hle : e.fvarBound ≤ nbeLetFVarBase := Nat.le_of_ble_eq_true h
    rw [he.fvarBound_eq] at hle
    exact letsBelow_zero_of_fvarBoundDeep_le hle
  · intro h
    have hle := fvarBoundDeep_le_of_letsBelow_zero h
    rw [← he.fvarBound_eq] at hle
    exact Nat.ble_eq_true_of_le hle

theorem letsBelow_zero_of_hHasNoLetFVar {e : HExpr .anon} (he : e.Wf)
    (hno : hHasNoLetFVar e = true) : e.toExpr.letsBelow 0 :=
  (letsBelow_zero_iff_hHasNoLetFVar he).mp hno

/-- One-layer expansion step for `expandLetsFuel` (mirrors `nbeExpandLetsStep`). -/
def expandLetsStep (recLet : Expr .anon → Expr .anon) (lets : NbELetStore) :
    Expr .anon → Expr .anon
  | .fvar idx ty =>
    match lets.getVal? idx with
    | some v => recLet v.toExpr
    | none => .fvar idx (expandLetsStep recLet lets ty)
  | .app f a => .app (expandLetsStep recLet lets f) (expandLetsStep recLet lets a)
  | .lam ty b bm => .lam (expandLetsStep recLet lets ty) (expandLetsStep recLet lets b) bm
  | .forallE ty b bm => .forallE (expandLetsStep recLet lets ty) (expandLetsStep recLet lets b) bm
  | .letE ty v b bm =>
    .letE (expandLetsStep recLet lets ty) (expandLetsStep recLet lets v)
          (expandLetsStep recLet lets b) bm
  | .proj s i sub => .proj s i (expandLetsStep recLet lets sub)
  | e => e

/-- Fuel-bounded homomorphic expansion of all lazy `let` fvars in `lets`. -/
def expandLetsFuel : Nat → NbELetStore → Expr .anon → Expr .anon
  | 0, _, e => e
  | fuel + 1, lets, e => expandLetsStep (expandLetsFuel fuel lets) lets e

/-- Canonical total expansion of all lazy `let` fvars stored in `lets`. -/
abbrev expandLets (lets : NbELetStore) (e : Expr .anon) : Expr .anon :=
  expandLetsFuel (lets.count.toNat + 1) lets e

/-- Structural acyclicity & well-formedness of `NbELetStore`. -/
structure _root_.Ix.ConIx.NbELetStore.Wf (lets : NbELetStore) : Prop where
  countLe    : lets.count.toNat ≤ nbeMaxLets
  valsSize   : lets.count.toNat ≤ lets.vals.size
  sizesEq    : lets.vals.size = lets.tys.size ∧ lets.tys.size = lets.depths.size
  entryWf    : ∀ k, k < lets.count.toNat →
    let v := lets.vals.getD k HExpr.dummy
    let t := lets.tys.getD k HExpr.dummy
    v.Wf ∧ t.Wf ∧ lets.getDepth k < nbeLetFVarBase ∧
    v.toExpr.letsBelow k ∧ t.toExpr.letsBelow k

theorem NbELetStore.getVal?_eq_some_iff {lets : NbELetStore} (hw : lets.Wf)
    {idx : Nat} {v : HExpr .anon} :
    lets.getVal? idx = some v ↔
      nbeLetFVarBase ≤ idx ∧ idx - nbeLetFVarBase < lets.count.toNat ∧
      lets.vals.getD (idx - nbeLetFVarBase) HExpr.dummy = v := by
  unfold NbELetStore.getVal?
  by_cases hlt : Nat.blt idx nbeLetFVarBase = true
  · rw [ite_eq_left hlt]
    have hlt' : idx < nbeLetFVarBase := nat_lt_of_blt_eq_true hlt
    exact ⟨(fun h => nomatch h), fun ⟨hge, _, _⟩ => by omega⟩
  · rw [ite_eq_right hlt]
    have hge : nbeLetFVarBase ≤ idx := nat_le_of_blt_ne_true hlt
    by_cases hk : idx - nbeLetFVarBase < lets.count.toNat
    · have hkv : idx - nbeLetFVarBase < lets.vals.size := Nat.lt_of_lt_of_le hk hw.valsSize
      have hc : (Nat.blt (idx - nbeLetFVarBase) lets.count.toNat &&
          Nat.blt (idx - nbeLetFVarBase) lets.vals.size) = true := by
        rw [Bool.and_eq_true]; exact ⟨nbe_nat_blt_eq_true hk, nbe_nat_blt_eq_true hkv⟩
      rw [ite_eq_left hc]
      exact ⟨fun h => ⟨hge, hk, Option.some.inj h⟩, fun ⟨_, _, heq⟩ => congrArg some heq⟩
    · have hc : (Nat.blt (idx - nbeLetFVarBase) lets.count.toNat &&
          Nat.blt (idx - nbeLetFVarBase) lets.vals.size) = false := by
        rw [nat_blt_eq_false (Nat.le_of_not_lt hk)]; rfl
      rw [ite_eq_right (by rw [hc]; decide)]
      exact ⟨(fun h => nomatch h), fun ⟨_, hlt2, _⟩ => absurd hlt2 hk⟩

theorem expandLetsStep_of_letsBelow0 (recLet : Expr .anon → Expr .anon) (lets : NbELetStore) :
    ∀ {e : Expr .anon}, e.letsBelow 0 → expandLetsStep recLet lets e = e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar idx ty iht =>
    rintro ⟨h1, h2⟩
    have hlt : idx < nbeLetFVarBase := by
      by_cases hge : nbeLetFVarBase ≤ idx
      · have := h1 hge; omega
      · omega
    have hnone : lets.getVal? idx = none := by
      unfold NbELetStore.getVal?; rw [ite_eq_left (nbe_nat_blt_eq_true hlt)]
    change (match lets.getVal? idx with
      | some v => recLet v.toExpr
      | none => .fvar idx (expandLetsStep recLet lets ty)) = .fvar idx ty
    rw [hnone]; exact congrArg (Expr.fvar idx) (iht h2)
  | app _ _ ihf iha => rintro ⟨h1, h2⟩; change Expr.app _ _ = _; rw [ihf h1, iha h2]
  | lam _ _ bm iht ihb => rintro ⟨h1, h2⟩; change Expr.lam _ _ bm = _; rw [iht h1, ihb h2]
  | forallE _ _ bm iht ihb => rintro ⟨h1, h2⟩; change Expr.forallE _ _ bm = _; rw [iht h1, ihb h2]
  | letE _ _ _ lm iht ihv ihb =>
    rintro ⟨h1, h2, h3⟩
    change Expr.letE (expandLetsStep recLet lets _) (expandLetsStep recLet lets _) (expandLetsStep recLet lets _) lm = _
    rw [iht h1, ihv h2, ihb h3]
  | proj s i _ ihs => intro h1; exact congrArg (Expr.proj s i) (ihs h1)

theorem expandLetsFuel_of_letsBelow0 (lets : NbELetStore) :
    ∀ (fuel : Nat) {e : Expr .anon}, e.letsBelow 0 → expandLetsFuel fuel lets e = e
  | 0, _, _ => rfl
  | fuel + 1, _, h => expandLetsStep_of_letsBelow0 (expandLetsFuel fuel lets) lets h

theorem expandLets_of_hHasNoLetFVar (lets : NbELetStore) {e : HExpr .anon}
    (he : e.Wf) (hno : hHasNoLetFVar e = true) :
    expandLets lets e.toExpr = e.toExpr :=
  expandLetsFuel_of_letsBelow0 lets _ (letsBelow_zero_of_hHasNoLetFVar he hno)

theorem expandLetsStep_congr {r₁ r₂ : Expr .anon → Expr .anon} {lets₁ lets₂ : NbELetStore} {k : Nat}
    (hget : ∀ idx, nbeLetFVarBase ≤ idx → idx - nbeLetFVarBase < k →
      lets₁.getVal? idx = lets₂.getVal? idx)
    (hrec : ∀ idx v, nbeLetFVarBase ≤ idx → idx - nbeLetFVarBase < k →
      lets₁.getVal? idx = some v → r₁ v.toExpr = r₂ v.toExpr) :
    ∀ {e : Expr .anon}, e.letsBelow k →
      expandLetsStep r₁ lets₁ e = expandLetsStep r₂ lets₂ e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar idx ty iht =>
    rintro ⟨h1, h2⟩
    change (match lets₁.getVal? idx with
      | some v => r₁ v.toExpr
      | none => .fvar idx (expandLetsStep r₁ lets₁ ty)) =
      (match lets₂.getVal? idx with
      | some v => r₂ v.toExpr
      | none => .fvar idx (expandLetsStep r₂ lets₂ ty))
    by_cases hge : nbeLetFVarBase ≤ idx
    · have hlt := h1 hge
      rw [← hget idx hge hlt]
      cases hv : lets₁.getVal? idx with
      | none => exact congrArg (Expr.fvar idx) (iht h2)
      | some v => exact hrec idx v hge hlt hv
    · have hlt : idx < nbeLetFVarBase := by omega
      have hn1 : lets₁.getVal? idx = none := by
        unfold NbELetStore.getVal?; rw [ite_eq_left (nbe_nat_blt_eq_true hlt)]
      have hn2 : lets₂.getVal? idx = none := by
        unfold NbELetStore.getVal?; rw [ite_eq_left (nbe_nat_blt_eq_true hlt)]
      rw [hn1, hn2]; exact congrArg (Expr.fvar idx) (iht h2)
  | app _ _ ihf iha => rintro ⟨h1, h2⟩; change Expr.app _ _ = Expr.app _ _; rw [ihf h1, iha h2]
  | lam _ _ bm iht ihb => rintro ⟨h1, h2⟩; change Expr.lam _ _ bm = Expr.lam _ _ bm; rw [iht h1, ihb h2]
  | forallE _ _ bm iht ihb => rintro ⟨h1, h2⟩; change Expr.forallE _ _ bm = Expr.forallE _ _ bm; rw [iht h1, ihb h2]
  | letE _ _ _ lm iht ihv ihb =>
    rintro ⟨h1, h2, h3⟩
    change Expr.letE (expandLetsStep r₁ lets₁ _) (expandLetsStep r₁ lets₁ _) (expandLetsStep r₁ lets₁ _) lm =
      Expr.letE (expandLetsStep r₂ lets₂ _) (expandLetsStep r₂ lets₂ _) (expandLetsStep r₂ lets₂ _) lm
    rw [iht h1, ihv h2, ihb h3]
  | proj s i _ ihs => intro h1; exact congrArg (Expr.proj s i) (ihs h1)

theorem expandLetsFuel_stab {lets : NbELetStore} (hw : lets.Wf) :
    ∀ (k m n : Nat), k < m → k < n →
      ∀ {e : Expr .anon}, e.letsBelow k →
        expandLetsFuel m lets e = expandLetsFuel n lets e := by
  intro k
  refine Nat.strongRecOn k fun k ih => ?_
  intro m n hm hn e he
  cases m with
  | zero => omega
  | succ m' =>
    cases n with
    | zero => omega
    | succ n' =>
      apply expandLetsStep_congr (k := k) (fun _ _ _ => rfl) _ he
      intro idx v hge hlt hv
      have ⟨_, hkc, hveq⟩ := (NbELetStore.getVal?_eq_some_iff hw).mp hv
      have hvb : v.toExpr.letsBelow (idx - nbeLetFVarBase) := by
        rw [← hveq]; exact (hw.entryWf _ hkc).2.2.2.1
      exact ih (idx - nbeLetFVarBase) hlt m' n' (by omega) (by omega) hvb

theorem expandLets_letFVar {lets : NbELetStore} (hw : lets.Wf) {idx : Nat} {ty : Expr .anon}
    {v : HExpr .anon} (hv : lets.getVal? idx = some v) :
    expandLets lets (.fvar idx ty) = expandLets lets v.toExpr := by
  have ⟨_, hkc, hveq⟩ := (NbELetStore.getVal?_eq_some_iff hw).mp hv
  change (match lets.getVal? idx with
    | some v => expandLetsFuel lets.count.toNat lets v.toExpr
    | none => .fvar idx (expandLets lets ty)) = expandLets lets v.toExpr
  rw [hv]; dsimp only
  have hvb : v.toExpr.letsBelow (idx - nbeLetFVarBase) := by
    rw [← hveq]; exact (hw.entryWf _ hkc).2.2.2.1
  exact expandLetsFuel_stab hw (idx - nbeLetFVarBase) lets.count.toNat (lets.count.toNat + 1)
    hkc (by omega) hvb

theorem expandLets_fvar_none (lets : NbELetStore) {idx : Nat} {ty : Expr .anon}
    (hnone : lets.getVal? idx = none) :
    expandLets lets (.fvar idx ty) = .fvar idx (expandLets lets ty) := by
  change (match lets.getVal? idx with
    | some v => expandLetsFuel lets.count.toNat lets v.toExpr
    | none => .fvar idx (expandLets lets ty)) = .fvar idx (expandLets lets ty)
  rw [hnone]

theorem expandLets_regFVar (lets : NbELetStore) {idx : Nat} {ty : Expr .anon}
    (hlt : idx < nbeLetFVarBase) :
    expandLets lets (.fvar idx ty) = .fvar idx (expandLets lets ty) :=
  expandLets_fvar_none lets (by unfold NbELetStore.getVal?; rw [ite_eq_left (nbe_nat_blt_eq_true hlt)])

theorem expandLets_app (lets : NbELetStore) (f a : Expr .anon) :
    expandLets lets (.app f a) = .app (expandLets lets f) (expandLets lets a) := rfl

theorem expandLets_lam (lets : NbELetStore) (ty b : Expr .anon) (bm : BinderMeta) :
    expandLets lets (.lam ty b bm) = .lam (expandLets lets ty) (expandLets lets b) bm := rfl

theorem expandLets_forallE (lets : NbELetStore) (ty b : Expr .anon) (bm : BinderMeta) :
    expandLets lets (.forallE ty b bm) = .forallE (expandLets lets ty) (expandLets lets b) bm := rfl

theorem expandLets_letE (lets : NbELetStore) (ty v b : Expr .anon) (lm : Ix.Kernel.LetMeta) :
    expandLets lets (.letE ty v b lm) =
      .letE (expandLets lets ty) (expandLets lets v) (expandLets lets b) lm := rfl

theorem expandLets_proj (lets : NbELetStore) (s : Key .anon) (i : Nat) (sub : Expr .anon) :
    expandLets lets (.proj s i sub) = .proj s i (expandLets lets sub) := rfl

theorem expandLets_bvar (lets : NbELetStore) (i : Nat) :
    expandLets lets (.bvar i) = .bvar i := rfl

theorem expandLets_sort (lets : NbELetStore) (u : Level) :
    expandLets lets (.sort u) = .sort u := rfl

theorem expandLets_const (lets : NbELetStore) (n : Key .anon) (us : List Level) :
    expandLets lets (.const n us) = .const n us := rfl

theorem expandLets_lit (lets : NbELetStore) (l : Literal) :
    expandLets lets (.lit l) = .lit l := rfl

theorem expandLetsFuel_noLetFVar {lets : NbELetStore} (hw : lets.Wf) :
    ∀ (k fuel : Nat), k < fuel → k ≤ lets.count.toNat →
      ∀ {e : Expr .anon}, e.letsBelow k →
        (expandLetsFuel fuel lets e).letsBelow 0 := by
  intro k
  refine Nat.strongRecOn k fun k ih => ?_
  intro fuel hkf hkle e he
  cases fuel with
  | zero => omega
  | succ fuel' =>
    have hstep : ∀ {x : Expr .anon}, x.letsBelow k →
        (expandLetsStep (expandLetsFuel fuel' lets) lets x).letsBelow 0 := by
      intro x
      induction x with
      | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
      | fvar idx ty iht =>
        rintro ⟨h1, h2⟩
        change (match lets.getVal? idx with
          | some v => expandLetsFuel fuel' lets v.toExpr
          | none => .fvar idx (expandLetsStep (expandLetsFuel fuel' lets) lets ty)).letsBelow 0
        cases hv : lets.getVal? idx with
        | none =>
          dsimp only
          refine ⟨fun hge => ?_, iht h2⟩
          have hlt : idx - nbeLetFVarBase < lets.count.toNat := Nat.lt_of_lt_of_le (h1 hge) hkle
          have hsome : lets.getVal? idx = some (lets.vals.getD (idx - nbeLetFVarBase) HExpr.dummy) :=
            (NbELetStore.getVal?_eq_some_iff hw).mpr ⟨hge, hlt, rfl⟩
          rw [hv] at hsome; exact nomatch hsome
        | some v =>
          dsimp only
          have ⟨hge, hkc, hveq⟩ := (NbELetStore.getVal?_eq_some_iff hw).mp hv
          have hlt := h1 hge
          have hvb : v.toExpr.letsBelow (idx - nbeLetFVarBase) := by
            rw [← hveq]; exact (hw.entryWf _ hkc).2.2.2.1
          exact ih (idx - nbeLetFVarBase) hlt fuel' (by omega) (by omega) hvb
      | app _ _ ihf iha => rintro ⟨h1, h2⟩; exact ⟨ihf h1, iha h2⟩
      | lam _ _ _ iht ihb => rintro ⟨h1, h2⟩; exact ⟨iht h1, ihb h2⟩
      | forallE _ _ _ iht ihb => rintro ⟨h1, h2⟩; exact ⟨iht h1, ihb h2⟩
      | letE _ _ _ _ iht ihv ihb => rintro ⟨h1, h2, h3⟩; exact ⟨iht h1, ihv h2, ihb h3⟩
      | proj _ _ _ ihs => intro h1; exact ihs h1
    exact hstep he

theorem expandLets_noLetFVar {lets : NbELetStore} (hw : lets.Wf)
    {e : Expr .anon} (he : e.letsBelow lets.count.toNat) :
    (expandLets lets e).letsBelow 0 :=
  expandLetsFuel_noLetFVar hw lets.count.toNat (lets.count.toNat + 1) (Nat.lt_succ_self _) (Nat.le_refl _) he

/-- Extension relation between two `NbELetStore`s in the same task (prefix agreement). -/
structure NbELetExt (lets₁ lets₂ : NbELetStore) : Prop where
  countLe : lets₁.count.toNat ≤ lets₂.count.toNat
  valsEq  : ∀ k, k < lets₁.count.toNat →
    lets₂.vals.getD k HExpr.dummy = lets₁.vals.getD k HExpr.dummy
  tysEq   : ∀ k, k < lets₁.count.toNat →
    lets₂.tys.getD k HExpr.dummy = lets₁.tys.getD k HExpr.dummy
  depthEq : ∀ k, k < lets₁.count.toNat →
    lets₂.getDepth k = lets₁.getDepth k

theorem NbELetExt.refl (lets : NbELetStore) : NbELetExt lets lets :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem NbELetExt.trans {a b c : NbELetStore} (h1 : NbELetExt a b) (h2 : NbELetExt b c) :
    NbELetExt a c :=
  ⟨Nat.le_trans h1.countLe h2.countLe,
   fun k hk => (h2.valsEq k (Nat.lt_of_lt_of_le hk h1.countLe)).trans (h1.valsEq k hk),
   fun k hk => (h2.tysEq k (Nat.lt_of_lt_of_le hk h1.countLe)).trans (h1.tysEq k hk),
   fun k hk => (h2.depthEq k (Nat.lt_of_lt_of_le hk h1.countLe)).trans (h1.depthEq k hk)⟩

theorem expandLets_ext_eq {lets₁ lets₂ : NbELetStore}
    (hw₁ : lets₁.Wf) (hw₂ : lets₂.Wf) (hext : NbELetExt lets₁ lets₂)
    {e : Expr .anon} (he : e.letsBelow lets₁.count.toNat) :
    expandLets lets₂ e = expandLets lets₁ e := by
  have hgo : ∀ (k : Nat), k ≤ lets₁.count.toNat →
      ∀ (f : Nat), k < f →
        ∀ {x : Expr .anon}, x.letsBelow k →
          expandLetsFuel f lets₂ x = expandLetsFuel f lets₁ x := by
    intro k
    refine Nat.strongRecOn k fun k ih => ?_
    intro hkle f hkf x hx
    cases f with
    | zero => omega
    | succ f' =>
      apply expandLetsStep_congr (k := k)
      · intro idx hge hlt
        have hlt1 : idx - nbeLetFVarBase < lets₁.count.toNat := Nat.lt_of_lt_of_le hlt hkle
        have hlt2 : idx - nbeLetFVarBase < lets₂.count.toNat := Nat.lt_of_lt_of_le hlt1 hext.countLe
        have h1 := (NbELetStore.getVal?_eq_some_iff hw₁).mpr ⟨hge, hlt1, rfl⟩
        have h2 := (NbELetStore.getVal?_eq_some_iff hw₂).mpr ⟨hge, hlt2, rfl⟩
        rw [h1, h2, hext.valsEq _ hlt1]
      · intro idx v hge hlt hv2
        have ⟨_, _, hveq2⟩ := (NbELetStore.getVal?_eq_some_iff hw₂).mp hv2
        have hlt1 : idx - nbeLetFVarBase < lets₁.count.toNat := Nat.lt_of_lt_of_le hlt hkle
        have hveq1 : lets₁.vals.getD (idx - nbeLetFVarBase) HExpr.dummy = v := by
          rw [← hext.valsEq _ hlt1]; exact hveq2
        have hvb : v.toExpr.letsBelow (idx - nbeLetFVarBase) := by
          rw [← hveq1]; exact (hw₁.entryWf _ hlt1).2.2.2.1
        exact ih (idx - nbeLetFVarBase) hlt (Nat.le_of_lt hlt1) f' (by omega) hvb
      · exact hx
  have h1 := expandLetsFuel_stab hw₂ lets₁.count.toNat (lets₂.count.toNat + 1) (lets₁.count.toNat + 1)
    (by have := hext.countLe; omega) (Nat.lt_succ_self _) he
  exact h1.trans (hgo lets₁.count.toNat (Nat.le_refl _) (lets₁.count.toNat + 1) (Nat.lt_succ_self _) he)

/-- Semantic invariant on `NbELetStore`. -/
structure NbELetInv (env : Env .anon) (lps : List LevelParam) (lets : NbELetStore) : Prop where
  wf : lets.Wf
  sem : ∀ k, k < lets.count.toNat →
    let v := expandLets lets (lets.vals.getD k HExpr.dummy).toExpr
    let t := expandLets lets (lets.tys.getD k HExpr.dummy).toExpr
    let d := lets.getDepth k
    v.bvarBound = 0 ∧
    fvarBoundDeep v ≤ d ∧ fvarBoundDeep t ≤ d ∧
    v.wscopedB d = true ∧ t.wscopedB d = true ∧
    v.constsResolve env = true ∧ t.constsResolve env = true ∧
    v.allLevelParamsDefined lps = true ∧
    Infer env .full d v t

theorem NbELetStore.empty_wf (cap : Nat) : (NbELetStore.empty cap).Wf where
  countLe    := by unfold NbELetStore.empty; simp [nbeMaxLets]
  valsSize   := by unfold NbELetStore.empty; simp
  sizesEq    := by unfold NbELetStore.empty; simp [nbeMkFillHExpr_size, nbe_mkFill32_size]
  entryWf    := fun k hk => by unfold NbELetStore.empty at hk; simp at hk

theorem NbELetInv.empty (env : Env .anon) (lps : List LevelParam) (cap : Nat) :
    NbELetInv env lps (NbELetStore.empty cap) where
  wf  := NbELetStore.empty_wf cap
  sem := fun k hk => by unfold NbELetStore.empty at hk; simp at hk

theorem NbELetStore.reset_wf {lets : NbELetStore} (h : lets.Wf) : lets.reset.Wf := by
  rcases lets with ⟨vs, ts, ds, cnt⟩
  refine ⟨by unfold NbELetStore.reset; simp [nbeMaxLets], by unfold NbELetStore.reset; simp,
          h.sizesEq, fun k hk => by unfold NbELetStore.reset at hk; simp at hk⟩

theorem NbELetInv.reset {env₁ env₂ : Env .anon} {lps₁ lps₂ : List LevelParam}
    {lets : NbELetStore} (h : NbELetInv env₁ lps₁ lets) :
    NbELetInv env₂ lps₂ lets.reset where
  wf  := NbELetStore.reset_wf h.wf
  sem := fun k hk => by rcases lets with ⟨vs, ts, ds, cnt⟩; unfold NbELetStore.reset at hk; simp at hk

theorem NbELetStore.push_spec {lets : NbELetStore} (hw : lets.Wf)
    {val ty : HExpr .anon} {depth : Nat}
    (hvWf : val.Wf) (htWf : ty.Wf)
    (hvBelow : val.toExpr.letsBelow lets.count.toNat)
    (htBelow : ty.toExpr.letsBelow lets.count.toNat) :
    let (lets', idx) := lets.push val ty depth
    lets'.Wf ∧ NbELetExt lets lets' ∧
    (idx ≠ 0 →
      idx = nbeLetFVarBase + lets.count.toNat ∧
      lets'.count.toNat = lets.count.toNat + 1 ∧
      depth < nbeLetFVarBase ∧
      lets'.getVal? idx = some val ∧
      lets'.tys.getD lets.count.toNat HExpr.dummy = ty ∧
      lets'.getDepth lets.count.toNat = depth) := by
  rcases lets with ⟨vs, ts, ds, cnt⟩
  unfold NbELetStore.push
  dsimp only
  by_cases hstop : (Nat.ble nbeMaxLets cnt.toNat || Nat.ble nbeLetFVarBase depth) = true
  · rw [ite_eq_left hstop]
    exact ⟨hw, NbELetExt.refl _, fun h0 => absurd rfl h0⟩
  · rw [ite_eq_right hstop]
    have hcntLt : cnt.toNat < nbeMaxLets := by
      have hnb : ¬ (Nat.ble nbeMaxLets cnt.toNat = true) := fun h => hstop (by simp [h])
      by_cases hlt : cnt.toNat < nbeMaxLets
      · exact hlt
      · exact absurd (Nat.ble_eq_true_of_le (Nat.le_of_not_lt hlt)) hnb
    have hdepLt : depth < nbeLetFVarBase := by
      have hnb : ¬ (Nat.ble nbeLetFVarBase depth = true) := fun h => hstop (by simp [h])
      by_cases hlt : depth < nbeLetFVarBase
      · exact hlt
      · exact absurd (Nat.ble_eq_true_of_le (Nat.le_of_not_lt hlt)) hnb
    have hcntAdd : (cnt + (1 : UInt32)).toNat = cnt.toNat + 1 := by
      change (cnt.toNat + 1) % 4294967296 = cnt.toNat + 1
      unfold nbeMaxLets at hcntLt; omega
    have hd32 : (UInt32.ofNat depth).toNat = depth := by
      rw [UInt32.toNat_ofNat']; unfold nbeLetFVarBase at hdepLt; exact Nat.mod_eq_of_lt (by omega)
    rw [nbe_u32_or_zero]
    have hsz := hw.sizesEq
    have hvalSz := hw.valsSize
    dsimp only at hsz hvalSz
    by_cases hinb : (Nat.blt cnt.toNat vs.size && Nat.blt cnt.toNat ts.size && Nat.blt cnt.toNat ds.size) = true
    · rw [ite_eq_left hinb]; dsimp only
      simp only [Bool.and_eq_true] at hinb
      have hvsLt : cnt.toNat < vs.size := nat_lt_of_blt_eq_true hinb.1.1
      have htsLt : cnt.toNat < ts.size := nat_lt_of_blt_eq_true hinb.1.2
      have hdsLt : cnt.toNat < ds.size := nat_lt_of_blt_eq_true hinb.2
      have hwf' : (NbELetStore.mk (vs.setIfInBounds cnt.toNat val) (ts.setIfInBounds cnt.toNat ty)
          (ds.setIfInBounds cnt.toNat (UInt32.ofNat depth)) (cnt + 1)).Wf := by
        refine ⟨by rw [hcntAdd]; omega, by simp [hcntAdd]; omega,
                ⟨by simp [hsz.1], by simp [hsz.2]⟩, fun k hk => ?_⟩
        rw [hcntAdd] at hk
        by_cases hkeq : k = cnt.toNat
        · subst hkeq
          rw [Ix.Kernel.array_getD_setIfInBounds_eq vs hvsLt,
              Ix.Kernel.array_getD_setIfInBounds_eq ts htsLt]
          unfold NbELetStore.getDepth
          rw [Ix.Kernel.array_getD_setIfInBounds_eq ds hdsLt, nbe_u32_or_zero, hd32]
          exact ⟨hvWf, htWf, hdepLt, hvBelow, htBelow⟩
        · have hklt : k < cnt.toNat := by omega
          rw [Ix.Kernel.array_getD_setIfInBounds_ne vs (by omega),
              Ix.Kernel.array_getD_setIfInBounds_ne ts (by omega)]
          unfold NbELetStore.getDepth
          rw [Ix.Kernel.array_getD_setIfInBounds_ne ds (by omega)]
          exact hw.entryWf k hklt
      have hext : NbELetExt ⟨vs, ts, ds, cnt⟩
          ⟨vs.setIfInBounds cnt.toNat val, ts.setIfInBounds cnt.toNat ty,
           ds.setIfInBounds cnt.toNat (UInt32.ofNat depth), cnt + 1⟩ :=
        ⟨by dsimp only; rw [hcntAdd]; omega,
         fun k hk => by dsimp only at hk ⊢; exact Ix.Kernel.array_getD_setIfInBounds_ne vs (by omega) val HExpr.dummy,
         fun k hk => by dsimp only at hk ⊢; exact Ix.Kernel.array_getD_setIfInBounds_ne ts (by omega) ty HExpr.dummy,
         fun k hk => by
           dsimp only at hk ⊢; unfold NbELetStore.getDepth
           rw [Ix.Kernel.array_getD_setIfInBounds_ne ds (by omega)]⟩
      refine ⟨hwf', hext, fun _ => ⟨rfl, hcntAdd, hdepLt, ?_, ?_, ?_⟩⟩
      · rw [NbELetStore.getVal?_eq_some_iff hwf']
        refine ⟨Nat.le_add_right _ _, by dsimp only; rw [Nat.add_sub_cancel_left, hcntAdd]; omega, ?_⟩
        dsimp only; rw [Nat.add_sub_cancel_left]
        exact Ix.Kernel.array_getD_setIfInBounds_eq vs hvsLt val HExpr.dummy
      · exact Ix.Kernel.array_getD_setIfInBounds_eq ts htsLt ty HExpr.dummy
      · simp [NbELetStore.getDepth, Ix.Kernel.array_getD_setIfInBounds_eq ds hdsLt, hd32]
    · rw [ite_eq_right hinb]; dsimp only
      have hcntEq : cnt.toNat = vs.size := by
        by_cases hlt : cnt.toNat < vs.size
        · exfalso
          have h1 : Nat.blt cnt.toNat vs.size = true := nbe_nat_blt_eq_true hlt
          have h2 : Nat.blt cnt.toNat ts.size = true := nbe_nat_blt_eq_true (by omega)
          have h3 : Nat.blt cnt.toNat ds.size = true := nbe_nat_blt_eq_true (by omega)
          exact hinb (by simp [h1, h2, h3])
        · omega
      have hwf' : (NbELetStore.mk (vs.push val) (ts.push ty) (ds.push (UInt32.ofNat depth)) (cnt + 1)).Wf := by
        refine ⟨by rw [hcntAdd]; omega, by simp [hcntAdd]; omega,
                ⟨by simp [hsz.1], by simp [hsz.2]⟩, fun k hk => ?_⟩
        rw [hcntAdd] at hk
        by_cases hkeq : k = cnt.toNat
        · subst hkeq
          rw [array_getD_push_spec vs val HExpr.dummy _ (by omega), ite_eq_right (by omega),
              array_getD_push_spec ts ty HExpr.dummy _ (by omega), ite_eq_right (by omega)]
          unfold NbELetStore.getDepth
          rw [array_getD_push_spec ds (UInt32.ofNat depth) (0 : UInt32) _ (by omega),
              ite_eq_right (by omega), nbe_u32_or_zero, hd32]
          exact ⟨hvWf, htWf, hdepLt, hvBelow, htBelow⟩
        · have hklt : k < cnt.toNat := by omega
          rw [array_getD_push_spec vs val HExpr.dummy k (by omega), ite_eq_left (by omega),
              array_getD_push_spec ts ty HExpr.dummy k (by omega), ite_eq_left (by omega)]
          unfold NbELetStore.getDepth
          rw [array_getD_push_spec ds (UInt32.ofNat depth) (0 : UInt32) k (by omega),
              ite_eq_left (by omega)]
          exact hw.entryWf k hklt
      have hext : NbELetExt ⟨vs, ts, ds, cnt⟩ ⟨vs.push val, ts.push ty, ds.push (UInt32.ofNat depth), cnt + 1⟩ :=
        ⟨by dsimp only; rw [hcntAdd]; omega,
         fun k hk => by dsimp only at hk ⊢; rw [array_getD_push_spec vs val HExpr.dummy k (by omega), ite_eq_left (by omega)],
         fun k hk => by dsimp only at hk ⊢; rw [array_getD_push_spec ts ty HExpr.dummy k (by omega), ite_eq_left (by omega)],
         fun k hk => by
           dsimp only at hk ⊢; unfold NbELetStore.getDepth
           rw [array_getD_push_spec ds (UInt32.ofNat depth) (0 : UInt32) k (by omega),
               ite_eq_left (by omega)]⟩
      refine ⟨hwf', hext, fun _ => ⟨rfl, hcntAdd, hdepLt, ?_, ?_, ?_⟩⟩
      · rw [NbELetStore.getVal?_eq_some_iff hwf']
        refine ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left, hcntAdd]; omega, ?_⟩
        rw [Nat.add_sub_cancel_left, array_getD_push_spec vs val HExpr.dummy _ (by omega),
            ite_eq_right (by omega)]
      · rw [array_getD_push_spec ts ty HExpr.dummy _ (by omega), ite_eq_right (by omega)]
      · unfold NbELetStore.getDepth
        rw [array_getD_push_spec ds (UInt32.ofNat depth) (0 : UInt32) _ (by omega),
            ite_eq_right (by omega), nbe_u32_or_zero, hd32]

theorem NbELetInv.push {env : Env .anon} {lps : List LevelParam} {lets : NbELetStore}
    (hinv : NbELetInv env lps lets)
    {val ty : HExpr .anon} {depth : Nat}
    (hvWf : val.Wf) (htWf : ty.Wf)
    (hvBelow : val.toExpr.letsBelow lets.count.toNat)
    (htBelow : ty.toExpr.letsBelow lets.count.toNat)
    (hLb : (expandLets lets val.toExpr).bvarBound = 0)
    (hFvV : fvarBoundDeep (expandLets lets val.toExpr) ≤ depth)
    (hFvT : fvarBoundDeep (expandLets lets ty.toExpr) ≤ depth)
    (hWsV : (expandLets lets val.toExpr).wscopedB depth = true)
    (hWsT : (expandLets lets ty.toExpr).wscopedB depth = true)
    (hCrV : (expandLets lets val.toExpr).constsResolve env = true)
    (hCrT : (expandLets lets ty.toExpr).constsResolve env = true)
    (hLpV : (expandLets lets val.toExpr).allLevelParamsDefined lps = true)
    (hInf : Infer env .full depth (expandLets lets val.toExpr) (expandLets lets ty.toExpr)) :
    let (lets', idx) := lets.push val ty depth
    NbELetInv env lps lets' ∧ NbELetExt lets lets' ∧
    (idx ≠ 0 →
      idx = nbeLetFVarBase + lets.count.toNat ∧
      lets'.count.toNat = lets.count.toNat + 1 ∧
      depth < nbeLetFVarBase ∧
      lets'.getVal? idx = some val ∧
      lets'.tys.getD lets.count.toNat HExpr.dummy = ty ∧
      lets'.getDepth lets.count.toNat = depth) := by
  have hsp := NbELetStore.push_spec hinv.wf (depth := depth) hvWf htWf hvBelow htBelow
  cases hpu : lets.push val ty depth with
  | mk lets' idx =>
    rw [hpu] at hsp; dsimp only at hsp ⊢
    obtain ⟨hwf', hext, hnz⟩ := hsp
    refine ⟨⟨hwf', fun k hk => ?_⟩, hext, hnz⟩
    by_cases hkOld : k < lets.count.toNat
    · have ⟨_, _, _, hvb, htb⟩ := hinv.wf.entryWf k hkOld
      have hvEq : lets'.vals.getD k HExpr.dummy = lets.vals.getD k HExpr.dummy := hext.valsEq k hkOld
      have htEq : lets'.tys.getD k HExpr.dummy = lets.tys.getD k HExpr.dummy := hext.tysEq k hkOld
      have hdEq : lets'.getDepth k = lets.getDepth k := hext.depthEq k hkOld
      rw [hvEq, htEq, hdEq,
          expandLets_ext_eq hinv.wf hwf' hext (hvb.mono (Nat.le_of_lt hkOld)),
          expandLets_ext_eq hinv.wf hwf' hext (htb.mono (Nat.le_of_lt hkOld))]
      exact hinv.sem k hkOld
    · have hidxNe : idx ≠ 0 := by
        intro h0
        rcases lets with ⟨vs, ts, ds, cnt⟩
        unfold NbELetStore.push at hpu; dsimp only at hpu hk hkOld
        split at hpu
        · obtain ⟨rfl, _⟩ := Prod.mk.inj hpu
          change k < cnt.toNat at hk; change ¬ (k < cnt.toNat) at hkOld; omega
        · split at hpu <;> (obtain ⟨_, rfl⟩ := Prod.mk.inj hpu; unfold nbeLetFVarBase at h0; omega)
      obtain ⟨hidx, hcnt', _, hgv, htyEq, hdepEq⟩ := hnz hidxNe
      have hkeq : k = lets.count.toNat := by omega
      subst hkeq
      have hvalEq : lets'.vals.getD lets.count.toNat HExpr.dummy = val := by
        have ⟨_, _, hv0⟩ := (NbELetStore.getVal?_eq_some_iff hwf').mp hgv
        rw [hidx, Nat.add_sub_cancel_left] at hv0; exact hv0
      rw [hvalEq, htyEq, hdepEq,
          expandLets_ext_eq hinv.wf hwf' hext hvBelow,
          expandLets_ext_eq hinv.wf hwf' hext htBelow]
      exact ⟨hLb, hFvV, hFvT, hWsV, hWsT, hCrV, hCrT, hLpV, hInf⟩

theorem NbELetStore.checkLetFVar_sound {env : Env .anon} {lps : List LevelParam}
    {lets : NbELetStore} (hinv : NbELetInv env lps lets) (hSC : StoreClosed env)
    {idx depth : Nat} {ty : HExpr .anon}
    (hchk : lets.checkLetFVar idx depth ty = true) :
    ∃ v : HExpr .anon,
      lets.getVal? idx = some v ∧
      expandLets lets (.fvar idx ty.toExpr) = expandLets lets v.toExpr ∧
      fvarBoundDeep (expandLets lets v.toExpr) ≤ depth ∧
      fvarBoundDeep (expandLets lets ty.toExpr) ≤ depth ∧
      (expandLets lets ty.toExpr).constsResolve env = true ∧
      (expandLets lets v.toExpr).constsResolve env = true ∧
      (expandLets lets v.toExpr).allLevelParamsDefined lps = true ∧
      Infer env .full depth (expandLets lets (.fvar idx ty.toExpr)) (expandLets lets ty.toExpr) := by
  unfold NbELetStore.checkLetFVar at hchk
  by_cases hlt : Nat.blt idx nbeLetFVarBase = true
  · rw [ite_eq_left hlt] at hchk; exact nomatch hchk
  · rw [ite_eq_right hlt] at hchk
    have hge : nbeLetFVarBase ≤ idx := nat_le_of_blt_ne_true hlt
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨hkc, _⟩, _⟩, hdle⟩, htyEq⟩ := hchk
    have hkc' : idx - nbeLetFVarBase < lets.count.toNat := nat_lt_of_blt_eq_true hkc
    have hdle' : lets.getDepth (idx - nbeLetFVarBase) ≤ depth := Nat.le_of_ble_eq_true hdle
    have htyTo : ty.toExpr = (lets.tys.getD (idx - nbeLetFVarBase) HExpr.dummy).toExpr :=
      hexprEqFO_toExpr htyEq
    let k := idx - nbeLetFVarBase
    let v := lets.vals.getD k HExpr.dummy
    have hgv : lets.getVal? idx = some v := (NbELetStore.getVal?_eq_some_iff hinv.wf).mpr ⟨hge, hkc', rfl⟩
    have hexp : expandLets lets (.fvar idx ty.toExpr) = expandLets lets v.toExpr :=
      expandLets_letFVar hinv.wf hgv
    obtain ⟨_, hfvV, hfvT, _, _, hcrV, hcrT, hlpV, hinf⟩ := hinv.sem k hkc'
    have htyExp : expandLets lets ty.toExpr = expandLets lets (lets.tys.getD k HExpr.dummy).toExpr := by
      rw [htyTo]
    refine ⟨v, hgv, hexp, Nat.le_trans hfvV hdle', by rw [htyExp]; exact Nat.le_trans hfvT hdle',
            by rw [htyExp]; exact hcrT, hcrV, hlpV, ?_⟩
    rw [hexp, htyExp]
    exact Infer.lift_fvarBound hSC hdle' hfvV hfvT hinf

/-! ## Section 3: Commutation of `expandLets` with `Expr` Operations -/

theorem instantiate1_letsBelow {n : Nat} {v : Expr .anon} (hv : v.letsBelow n) :
    ∀ {e : Expr .anon} (d : Nat), e.letsBelow n → (e.instantiate1 v d).letsBelow n := by
  intro e
  induction e with
  | bvar i =>
    intro d _; unfold Expr.instantiate1
    split
    · exact hv
    · split <;> trivial
  | sort _ | const _ _ | lit _ => intro _ _; trivial
  | fvar _ _ _ => intro _ h; exact h
  | app _ _ ihf iha => intro d ⟨h1, h2⟩; exact ⟨ihf d h1, iha d h2⟩
  | lam _ _ _ iht ihb => intro d ⟨h1, h2⟩; exact ⟨iht d h1, ihb (d + 1) h2⟩
  | forallE _ _ _ iht ihb => intro d ⟨h1, h2⟩; exact ⟨iht d h1, ihb (d + 1) h2⟩
  | letE _ _ _ _ iht ihv ihb => intro d ⟨h1, h2, h3⟩; exact ⟨iht d h1, ihv d h2, ihb (d + 1) h3⟩
  | proj _ _ _ ihs => intro d h1; exact ihs d h1

theorem instantiateList_letsBelow {n : Nat} {vs : List (Expr .anon)}
    (hvs : ∀ v ∈ vs, v.letsBelow n) (hCl : ∀ v ∈ vs, v.bvarBound = 0) :
    ∀ {e : Expr .anon} (d : Nat), e.letsBelow n → (e.instantiateList vs d).letsBelow n := by
  intro e
  induction e with
  | bvar i =>
    intro d _
    rw [Expr.instantiateList.eq_def]; dsimp only
    split
    · trivial
    · split
      · rename_i hlt
        have hmem : vs[i - d]'hlt ∈ vs := List.getElem_mem hlt
        rw [Expr.instantiateList_of_bvarBound_le _ _ d (by rw [hCl _ hmem]; exact Nat.zero_le d)]
        exact hvs _ hmem
      · trivial
  | sort _ | const _ _ | lit _ => intro d _; rw [Expr.instantiateList.eq_def]; trivial
  | fvar _ _ _ => intro d h; rw [Expr.instantiateList.eq_def]; exact h
  | app _ _ ihf iha => intro d ⟨h1, h2⟩; rw [Expr.instantiateList.eq_def]; exact ⟨ihf d h1, iha d h2⟩
  | lam _ _ _ iht ihb => intro d ⟨h1, h2⟩; rw [Expr.instantiateList.eq_def]; exact ⟨iht d h1, ihb (d + 1) h2⟩
  | forallE _ _ _ iht ihb => intro d ⟨h1, h2⟩; rw [Expr.instantiateList.eq_def]; exact ⟨iht d h1, ihb (d + 1) h2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro d ⟨h1, h2, h3⟩; rw [Expr.instantiateList.eq_def]; exact ⟨iht d h1, ihv d h2, ihb (d + 1) h3⟩
  | proj _ _ _ ihs => intro d h1; rw [Expr.instantiateList.eq_def]; exact ihs d h1

theorem expr_instantiate1_of_bvarBound_le {md : Mode} {v : Expr md} :
    ∀ {e : Expr md} {d : Nat}, e.bvarBound ≤ d → e.instantiate1 v d = e := by
  intro e
  induction e with
  | bvar i =>
    intro d hle; simp only [Expr.bvarBound] at hle
    unfold Expr.instantiate1
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | sort _ | const _ _ | lit _ | fvar _ _ => intro _ _; rfl
  | app _ _ ihf iha =>
    intro d hle; simp only [Expr.bvarBound, Nat.max_le] at hle
    simp only [Expr.instantiate1, ihf hle.1, iha hle.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro d hle; simp only [Expr.bvarBound, Nat.max_le] at hle
    simp only [Expr.instantiate1, iht hle.1, ihb (d := d + 1) (by omega)]
  | letE _ _ _ _ iht ihv ihb =>
    intro d hle; simp only [Expr.bvarBound, Nat.max_le] at hle
    simp only [Expr.instantiate1, iht hle.1.1, ihv hle.1.2, ihb (d := d + 1) (by omega)]
  | proj _ _ _ ihs => intro d hle; simp only [Expr.instantiate1, ihs hle]

theorem expandLets_instantiate1 {env : Env .anon} {lps : List LevelParam}
    {lets : NbELetStore} (hinv : NbELetInv env lps lets) {v : Expr .anon} :
    ∀ (e : Expr .anon) (d : Nat),
      expandLets lets (e.instantiate1 v d) =
        (expandLets lets e).instantiate1 (expandLets lets v) d := by
  intro e
  induction e with
  | bvar i =>
    intro d
    rw [expandLets_bvar]
    unfold Expr.instantiate1
    split
    · rfl
    · split <;> rw [expandLets_bvar]
  | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar idx ty _ =>
    intro d
    change expandLets lets (.fvar idx ty) = (expandLets lets (.fvar idx ty)).instantiate1 (expandLets lets v) d
    cases hgv : lets.getVal? idx with
    | some lv =>
      rw [expandLets_letFVar hinv.wf hgv]
      have ⟨_, hkc, hveq⟩ := (NbELetStore.getVal?_eq_some_iff hinv.wf).mp hgv
      have hlb : (expandLets lets lv.toExpr).bvarBound ≤ d := by
        rw [← hveq, (hinv.sem _ hkc).1]; exact Nat.zero_le d
      exact (expr_instantiate1_of_bvarBound_le hlb).symm
    | none => rw [expandLets_fvar_none lets hgv]; rfl
  | app _ _ ihf iha => intro d; simp only [Expr.instantiate1, expandLets_app, ihf d, iha d]
  | lam _ _ _ iht ihb => intro d; simp only [Expr.instantiate1, expandLets_lam, iht d, ihb (d + 1)]
  | forallE _ _ _ iht ihb => intro d; simp only [Expr.instantiate1, expandLets_forallE, iht d, ihb (d + 1)]
  | letE _ _ _ _ iht ihv ihb => intro d; simp only [Expr.instantiate1, expandLets_letE, iht d, ihv d, ihb (d + 1)]
  | proj _ _ _ ihs => intro d; simp only [Expr.instantiate1, expandLets_proj, ihs d]

theorem expandLets_instantiateList {env : Env .anon} {lps : List LevelParam}
    {lets : NbELetStore} (hinv : NbELetInv env lps lets)
    {vs : List (Expr .anon)} (hCl : ∀ v ∈ vs, (expandLets lets v).bvarBound = 0 ∧ v.bvarBound = 0) :
    ∀ (e : Expr .anon) (d : Nat),
      expandLets lets (e.instantiateList vs d) =
        (expandLets lets e).instantiateList (vs.map (expandLets lets)) d := by
  intro e
  induction e with
  | bvar i =>
    intro d
    rw [expandLets_bvar]
    have hl : (Expr.bvar i).instantiateList vs d =
        if i < d then .bvar i
        else if h : i - d < vs.length then (vs[i - d]'h).instantiateList (vs.take (i - d)) d
        else .bvar (i - vs.length) := by rw [Expr.instantiateList.eq_def]
    have hr : (Expr.bvar i).instantiateList (vs.map (expandLets lets)) d =
        if i < d then .bvar i
        else if h : i - d < (vs.map (expandLets lets)).length then
          ((vs.map (expandLets lets))[i - d]'h).instantiateList ((vs.map (expandLets lets)).take (i - d)) d
        else .bvar (i - (vs.map (expandLets lets)).length) := by rw [Expr.instantiateList.eq_def]
    rw [hl, hr]
    by_cases hilt : i < d
    · rw [ite_eq_left hilt, ite_eq_left hilt, expandLets_bvar]
    · rw [ite_eq_right hilt, ite_eq_right hilt]
      by_cases hlt : i - d < vs.length
      · have hltM : i - d < (vs.map (expandLets lets)).length := by rw [List.length_map]; exact hlt
        rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hltM)]
        have hmem : vs[i - d]'hlt ∈ vs := List.getElem_mem hlt
        rw [Expr.instantiateList_of_bvarBound_le _ _ d (by rw [(hCl _ hmem).2]; exact Nat.zero_le d),
            List.getElem_map,
            Expr.instantiateList_of_bvarBound_le _ _ d (by rw [(hCl _ hmem).1]; exact Nat.zero_le d)]
      · have hltM : ¬ (i - d < (vs.map (expandLets lets)).length) := by rw [List.length_map]; exact hlt
        rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_right_of_eq_false (eq_false hltM),
            List.length_map, expandLets_bvar]
  | sort _ =>
    intro d
    rw [expandLets_sort, Expr.instantiateList.eq_def, Expr.instantiateList.eq_def, expandLets_sort]
  | const _ _ =>
    intro d
    rw [expandLets_const, Expr.instantiateList.eq_def, Expr.instantiateList.eq_def, expandLets_const]
  | lit _ =>
    intro d
    rw [expandLets_lit, Expr.instantiateList.eq_def, Expr.instantiateList.eq_def, expandLets_lit]
  | fvar idx ty _ =>
    intro d
    have hl : (Expr.fvar idx ty).instantiateList vs d = .fvar idx ty := by rw [Expr.instantiateList.eq_def]
    rw [hl]
    cases hgv : lets.getVal? idx with
    | some lv =>
      rw [expandLets_letFVar hinv.wf hgv]
      have ⟨_, hkc, hveq⟩ := (NbELetStore.getVal?_eq_some_iff hinv.wf).mp hgv
      have hlb : (expandLets lets lv.toExpr).bvarBound ≤ d := by
        rw [← hveq, (hinv.sem _ hkc).1]; exact Nat.zero_le d
      exact (Expr.instantiateList_of_bvarBound_le _ _ d hlb).symm
    | none => rw [expandLets_fvar_none lets hgv, Expr.instantiateList.eq_def]
  | app f a ihf iha =>
    intro d
    have hl : (Expr.app f a).instantiateList vs d = .app (f.instantiateList vs d) (a.instantiateList vs d) := by
      rw [Expr.instantiateList.eq_def]
    have hr : (Expr.app (expandLets lets f) (expandLets lets a)).instantiateList (vs.map (expandLets lets)) d =
        .app ((expandLets lets f).instantiateList (vs.map (expandLets lets)) d)
             ((expandLets lets a).instantiateList (vs.map (expandLets lets)) d) := by
      rw [Expr.instantiateList.eq_def]
    rw [hl, expandLets_app, expandLets_app, hr, ihf d, iha d]
  | lam ty b bm iht ihb =>
    intro d
    have hl : (Expr.lam ty b bm).instantiateList vs d = .lam (ty.instantiateList vs d) (b.instantiateList vs (d + 1)) bm := by
      rw [Expr.instantiateList.eq_def]
    have hr : (Expr.lam (expandLets lets ty) (expandLets lets b) bm).instantiateList (vs.map (expandLets lets)) d =
        .lam ((expandLets lets ty).instantiateList (vs.map (expandLets lets)) d)
             ((expandLets lets b).instantiateList (vs.map (expandLets lets)) (d + 1)) bm := by
      rw [Expr.instantiateList.eq_def]
    rw [hl, expandLets_lam, expandLets_lam, hr, iht d, ihb (d + 1)]
  | forallE ty b bm iht ihb =>
    intro d
    have hl : (Expr.forallE ty b bm).instantiateList vs d = .forallE (ty.instantiateList vs d) (b.instantiateList vs (d + 1)) bm := by
      rw [Expr.instantiateList.eq_def]
    have hr : (Expr.forallE (expandLets lets ty) (expandLets lets b) bm).instantiateList (vs.map (expandLets lets)) d =
        .forallE ((expandLets lets ty).instantiateList (vs.map (expandLets lets)) d)
                 ((expandLets lets b).instantiateList (vs.map (expandLets lets)) (d + 1)) bm := by
      rw [Expr.instantiateList.eq_def]
    rw [hl, expandLets_forallE, expandLets_forallE, hr, iht d, ihb (d + 1)]
  | letE ty vl b lm iht ihv ihb =>
    intro d
    have hl : (Expr.letE ty vl b lm).instantiateList vs d =
        .letE (ty.instantiateList vs d) (vl.instantiateList vs d) (b.instantiateList vs (d + 1)) lm := by
      rw [Expr.instantiateList.eq_def]
    have hr : (Expr.letE (expandLets lets ty) (expandLets lets vl) (expandLets lets b) lm).instantiateList (vs.map (expandLets lets)) d =
        .letE ((expandLets lets ty).instantiateList (vs.map (expandLets lets)) d)
              ((expandLets lets vl).instantiateList (vs.map (expandLets lets)) d)
              ((expandLets lets b).instantiateList (vs.map (expandLets lets)) (d + 1)) lm := by
      rw [Expr.instantiateList.eq_def]
    rw [hl, expandLets_letE, expandLets_letE, hr, iht d, ihv d, ihb (d + 1)]
  | proj s i sub ihs =>
    intro d
    have hl : (Expr.proj s i sub).instantiateList vs d = .proj s i (sub.instantiateList vs d) := by
      rw [Expr.instantiateList.eq_def]
    have hr : (Expr.proj s i (expandLets lets sub)).instantiateList (vs.map (expandLets lets)) d =
        .proj s i ((expandLets lets sub).instantiateList (vs.map (expandLets lets)) d) := by
      rw [Expr.instantiateList.eq_def]
    rw [hl, expandLets_proj, expandLets_proj, hr, ihs d]

theorem expandLets_mkAppN (lets : NbELetStore) :
    ∀ (f : Expr .anon) (args : List (Expr .anon)),
      expandLets lets (Expr.mkAppN f args) =
        Expr.mkAppN (expandLets lets f) (args.map (expandLets lets))
  | _, [] => rfl
  | f, a :: rest => by
    simp only [Expr.mkAppN, List.map_cons]
    exact expandLets_mkAppN lets (.app f a) rest

theorem expandLets_getApp_of_nonLetFn (lets : NbELetStore) :
    ∀ (e : Expr .anon),
      (∀ idx ty, e.getAppFn = .fvar idx ty → lets.getVal? idx = none) →
      (expandLets lets e).getAppFn = expandLets lets e.getAppFn ∧
      (expandLets lets e).getAppArgs = e.getAppArgs.map (expandLets lets) := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro h
    have ⟨hf, ha⟩ := ihf h
    exact ⟨by simp only [expandLets_app, Expr.getAppFn, hf],
           by simp only [expandLets_app, Expr.getAppArgs, ha, List.map_append, List.map_cons, List.map_nil]⟩
  | fvar idx ty _ =>
    intro h
    have hnone := h idx ty rfl
    exact ⟨by simp only [Expr.getAppFn, expandLets_fvar_none lets hnone],
           by simp only [Expr.getAppArgs, expandLets_fvar_none lets hnone, List.map_nil]⟩
  | bvar _ | sort _ | const _ _ | lit _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ =>
    intro _; exact ⟨rfl, rfl⟩

/-! ## Section 4: Executable `nbeExpandLetsDeep_spec` & `nbeWscopedMemoGo_sound` -/

def ExpandLetsOp (lets : NbELetStore) (e : HExpr .anon) (_ : Nat) (v : HExpr .anon) (ch : Bool) : Prop :=
  v.Wf ∧ v.toExpr = expandLets lets e.toExpr ∧ (ch = false → v.toExpr = e.toExpr)

theorem nbeExpandLetsStep_spec (tag : Nat) {lets : NbELetStore} (hw : lets.Wf) (k : Nat)
    {recLet : HExpr .anon → SubstMemo .anon → InternCache .anon → Ix.Kernel.HSubstRes .anon}
    (hrec : ∀ {v : HExpr .anon} {sm : SubstMemo .anon} {inc : InternCache .anon},
      v.Wf → v.toExpr.letsBelow k → sm.OpOk (ExpandLetsOp lets) → inc.Wf →
      let r := recLet v sm inc
      r.val.Wf ∧ r.val.toExpr = expandLets lets v.toExpr ∧
      r.memo.OpOk (ExpandLetsOp lets) ∧ r.intern.Wf) :
    ∀ {e : HExpr .anon} {sm : SubstMemo .anon} {inc : InternCache .anon},
      e.Wf → e.toExpr.letsBelow (k + 1) →
      sm.OpOk (ExpandLetsOp lets) → inc.Wf →
      let r := nbeExpandLetsStep tag lets recLet e sm inc
      r.val.Wf ∧ r.val.toExpr = expandLets lets e.toExpr ∧
      (r.changed = false → r.val.toExpr = e.toExpr) ∧
      r.memo.OpOk (ExpandLetsOp lets) ∧ r.intern.Wf := by
  intro e
  induction e with
  | bvar h m i | sort h m u | const h m n us | lit h m l =>
    intro sm inc he _ hsm hinc
    unfold nbeExpandLetsStep; split <;> exact ⟨he, rfl, fun _ => rfl, hsm, hinc⟩
  | fvar h m idx ty iht =>
    intro sm inc he hbel hsm hinc
    unfold nbeExpandLetsStep
    by_cases hno : hHasNoLetFVar (.fvar h m idx ty) = true
    · rw [ite_eq_left hno]
      exact ⟨he, (expandLets_of_hHasNoLetFVar lets he hno).symm, fun _ => rfl, hsm, hinc⟩
    · rw [ite_eq_right hno]; dsimp only
      cases hgv : lets.getVal? idx with
      | some v =>
        dsimp only
        cases hhit : sm.getHit (.fvar h m idx ty) tag with
        | hit r ch =>
          have hop := sm.getHit_opOk hsm he hhit
          exact ⟨hop.1, hop.2.1, hop.2.2, hsm, hinc⟩
        | miss =>
          have ⟨hge, hkc, hveq⟩ := (NbELetStore.getVal?_eq_some_iff hw).mp hgv
          have hvWf : v.Wf := by rw [← hveq]; exact (hw.entryWf _ hkc).1
          have hvBel : v.toExpr.letsBelow (idx - nbeLetFVarBase) := by
            rw [← hveq]; exact (hw.entryWf _ hkc).2.2.2.1
          have hltK : idx - nbeLetFVarBase ≤ k := by have := hbel.1 hge; omega
          have hr := hrec hvWf (hvBel.mono hltK) hsm hinc
          cases hrv : recLet v sm inc with
          | mk v' ch' sm1 inc1 =>
            rw [hrv] at hr; dsimp only at hr ⊢
            obtain ⟨hv'Wf, hv'To, hsm1, hinc1⟩ := hr
            have hexp : v'.toExpr = expandLets lets (HExpr.fvar h m idx ty).toExpr := by
              rw [hv'To, HExpr.toExpr, expandLets_letFVar hw hgv]
            exact ⟨hv'Wf, hexp, (fun hf => nomatch hf),
                   SubstMemo.setFlag_opOk (d := tag) (ch := true) hsm1 he ⟨hv'Wf, hexp, fun hf => nomatch hf⟩, hinc1⟩
      | none =>
        dsimp only
        by_cases hnoT : hHasNoLetFVar ty = true
        · rw [ite_eq_left hnoT]
          have hexp : expandLets lets (HExpr.fvar h m idx ty).toExpr = (HExpr.fvar h m idx ty).toExpr := by
            rw [HExpr.toExpr, expandLets_fvar_none lets hgv, expandLets_of_hHasNoLetFVar lets he.inv_fvar hnoT]
          exact ⟨he, hexp.symm, fun _ => rfl, hsm, hinc⟩
        · rw [ite_eq_right hnoT]
          cases hhit : sm.getHit (.fvar h m idx ty) tag with
          | hit r ch =>
            have hop := sm.getHit_opOk hsm he hhit
            exact ⟨hop.1, hop.2.1, hop.2.2, hsm, hinc⟩
          | miss =>
            have hr := iht he.inv_fvar hbel.2 hsm hinc
            cases hrt : nbeExpandLetsStep tag lets recLet ty sm inc with
            | mk ty' ch' sm1 inc1 =>
              rw [hrt] at hr; dsimp only at hr ⊢
              obtain ⟨hty'Wf, hty'To, hty'Ch, hsm1, hinc1⟩ := hr
              have hexpF : expandLets lets (HExpr.fvar h m idx ty).toExpr = .fvar idx (expandLets lets ty.toExpr) :=
                expandLets_fvar_none lets hgv
              by_cases hnc : (!ch') = true
              · rw [ite_eq_left hnc]; dsimp only
                have hchF : ch' = false := Bool.not_eq_true' ch' ▸ hnc
                have htyEq : expandLets lets ty.toExpr = ty.toExpr := hty'To.symm.trans (hty'Ch hchF)
                have hexp : (HExpr.fvar h m idx ty).toExpr = expandLets lets (HExpr.fvar h m idx ty).toExpr := by
                  rw [hexpF, htyEq]; rfl
                exact ⟨he, hexp, fun _ => rfl,
                       SubstMemo.setFlag_opOk (d := tag) (ch := false) hsm1 he ⟨he, hexp, fun _ => rfl⟩, hinc1⟩
              · rw [ite_eq_right hnc]; dsimp only
                have hsp := InternCache.internFVar_spec hinc1 idx hty'Wf
                cases hfi : inc1.internFVar idx ty' with
                | mk res inc2 =>
                  rw [hfi] at hsp; dsimp only at hsp ⊢
                  have hresWf : res.Wf := hsp.1 ▸ HExpr.Wf.fvar idx hty'Wf
                  have hresTo : res.toExpr = expandLets lets (HExpr.fvar h m idx ty).toExpr := by
                    rw [hsp.1, HExpr.toExpr_mkFVar, hexpF, hty'To]
                  exact ⟨hresWf, hresTo, (fun hf => nomatch hf),
                         SubstMemo.setFlag_opOk (d := tag) (ch := true) hsm1 he ⟨hresWf, hresTo, fun hf => nomatch hf⟩, hsp.2⟩
  | app h m f a ihf iha =>
    intro sm inc he hbel hsm hinc
    unfold nbeExpandLetsStep
    by_cases hno : hHasNoLetFVar (.app h m f a) = true
    · rw [ite_eq_left hno]
      exact ⟨he, (expandLets_of_hHasNoLetFVar lets he hno).symm, fun _ => rfl, hsm, hinc⟩
    · rw [ite_eq_right hno]; dsimp only
      cases hhit : sm.getHit (.app h m f a) tag with
      | hit r ch =>
        have hop := sm.getHit_opOk hsm he hhit
        exact ⟨hop.1, hop.2.1, hop.2.2, hsm, hinc⟩
      | miss =>
        obtain ⟨hfWf, haWf⟩ := he.inv_app
        have hr1 := ihf hfWf hbel.1 hsm hinc
        cases hrf : nbeExpandLetsStep tag lets recLet f sm inc with
        | mk f' ch1 sm1 inc1 =>
          rw [hrf] at hr1; dsimp only at hr1 ⊢
          obtain ⟨hf'Wf, hf'To, hf'Ch, hsm1, hinc1⟩ := hr1
          have hr2 := iha haWf hbel.2 hsm1 hinc1
          cases hra : nbeExpandLetsStep tag lets recLet a sm1 inc1 with
          | mk a' ch2 sm2 inc2 =>
            rw [hra] at hr2; dsimp only at hr2 ⊢
            obtain ⟨ha'Wf, ha'To, ha'Ch, hsm2, hinc2⟩ := hr2
            by_cases hnc : (!ch1 && !ch2) = true
            · rw [ite_eq_left hnc]; dsimp only
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
              have hexp : (HExpr.app h m f a).toExpr = expandLets lets (HExpr.app h m f a).toExpr := by
                rw [HExpr.toExpr, expandLets_app, ← hf'To, ← ha'To, hf'Ch hnc.1, ha'Ch hnc.2]
              exact ⟨he, hexp, fun _ => rfl,
                     SubstMemo.setFlag_opOk (d := tag) (ch := false) hsm2 he ⟨he, hexp, fun _ => rfl⟩, hinc2⟩
            · rw [ite_eq_right hnc]; dsimp only
              have hsp := InternCache.internApp_spec hinc2 hf'Wf ha'Wf
              cases hia : inc2.internApp f' a' with
              | mk res inc3 =>
                rw [hia] at hsp; dsimp only at hsp ⊢
                have hresWf : res.Wf := hsp.1 ▸ HExpr.Wf.app hf'Wf ha'Wf
                have hresTo : res.toExpr = expandLets lets (HExpr.app h m f a).toExpr := by
                  rw [hsp.1, HExpr.toExpr_mkApp, HExpr.toExpr, expandLets_app, hf'To, ha'To]
                exact ⟨hresWf, hresTo, (fun hf => nomatch hf),
                       SubstMemo.setFlag_opOk (d := tag) (ch := true) hsm2 he ⟨hresWf, hresTo, fun hf => nomatch hf⟩, hsp.2⟩
  | lam h m ty b bm iht ihb =>
    intro sm inc he hbel hsm hinc
    unfold nbeExpandLetsStep
    by_cases hno : hHasNoLetFVar (.lam h m ty b bm) = true
    · rw [ite_eq_left hno]
      exact ⟨he, (expandLets_of_hHasNoLetFVar lets he hno).symm, fun _ => rfl, hsm, hinc⟩
    · rw [ite_eq_right hno]; dsimp only
      cases hhit : sm.getHit (.lam h m ty b bm) tag with
      | hit r ch =>
        have hop := sm.getHit_opOk hsm he hhit
        exact ⟨hop.1, hop.2.1, hop.2.2, hsm, hinc⟩
      | miss =>
        obtain ⟨htWf, hbWf⟩ := he.inv_lam
        have hr1 := iht htWf hbel.1 hsm hinc
        cases hrt : nbeExpandLetsStep tag lets recLet ty sm inc with
        | mk ty' ch1 sm1 inc1 =>
          rw [hrt] at hr1; dsimp only at hr1 ⊢
          obtain ⟨ht'Wf, ht'To, ht'Ch, hsm1, hinc1⟩ := hr1
          have hr2 := ihb hbWf hbel.2 hsm1 hinc1
          cases hrb : nbeExpandLetsStep tag lets recLet b sm1 inc1 with
          | mk b' ch2 sm2 inc2 =>
            rw [hrb] at hr2; dsimp only at hr2 ⊢
            obtain ⟨hb'Wf, hb'To, hb'Ch, hsm2, hinc2⟩ := hr2
            by_cases hnc : (!ch1 && !ch2) = true
            · rw [ite_eq_left hnc]; dsimp only
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
              have hexp : (HExpr.lam h m ty b bm).toExpr = expandLets lets (HExpr.lam h m ty b bm).toExpr := by
                rw [HExpr.toExpr, expandLets_lam, ← ht'To, ← hb'To, ht'Ch hnc.1, hb'Ch hnc.2]
              exact ⟨he, hexp, fun _ => rfl,
                     SubstMemo.setFlag_opOk (d := tag) (ch := false) hsm2 he ⟨he, hexp, fun _ => rfl⟩, hinc2⟩
            · rw [ite_eq_right hnc]; dsimp only
              have hsp := InternCache.internLam_spec hinc2 bm ht'Wf hb'Wf
              cases hil : inc2.internLam ty' b' bm with
              | mk res inc3 =>
                rw [hil] at hsp; dsimp only at hsp ⊢
                have hresWf : res.Wf := hsp.1 ▸ HExpr.Wf.lam bm ht'Wf hb'Wf
                have hresTo : res.toExpr = expandLets lets (HExpr.lam h m ty b bm).toExpr := by
                  rw [hsp.1, HExpr.toExpr_mkLam, HExpr.toExpr, expandLets_lam, ht'To, hb'To]
                exact ⟨hresWf, hresTo, (fun hf => nomatch hf),
                       SubstMemo.setFlag_opOk (d := tag) (ch := true) hsm2 he ⟨hresWf, hresTo, fun hf => nomatch hf⟩, hsp.2⟩
  | forallE h m ty b bm iht ihb =>
    intro sm inc he hbel hsm hinc
    unfold nbeExpandLetsStep
    by_cases hno : hHasNoLetFVar (.forallE h m ty b bm) = true
    · rw [ite_eq_left hno]
      exact ⟨he, (expandLets_of_hHasNoLetFVar lets he hno).symm, fun _ => rfl, hsm, hinc⟩
    · rw [ite_eq_right hno]; dsimp only
      cases hhit : sm.getHit (.forallE h m ty b bm) tag with
      | hit r ch =>
        have hop := sm.getHit_opOk hsm he hhit
        exact ⟨hop.1, hop.2.1, hop.2.2, hsm, hinc⟩
      | miss =>
        obtain ⟨htWf, hbWf⟩ := he.inv_forallE
        have hr1 := iht htWf hbel.1 hsm hinc
        cases hrt : nbeExpandLetsStep tag lets recLet ty sm inc with
        | mk ty' ch1 sm1 inc1 =>
          rw [hrt] at hr1; dsimp only at hr1 ⊢
          obtain ⟨ht'Wf, ht'To, ht'Ch, hsm1, hinc1⟩ := hr1
          have hr2 := ihb hbWf hbel.2 hsm1 hinc1
          cases hrb : nbeExpandLetsStep tag lets recLet b sm1 inc1 with
          | mk b' ch2 sm2 inc2 =>
            rw [hrb] at hr2; dsimp only at hr2 ⊢
            obtain ⟨hb'Wf, hb'To, hb'Ch, hsm2, hinc2⟩ := hr2
            by_cases hnc : (!ch1 && !ch2) = true
            · rw [ite_eq_left hnc]; dsimp only
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
              have hexp : (HExpr.forallE h m ty b bm).toExpr = expandLets lets (HExpr.forallE h m ty b bm).toExpr := by
                rw [HExpr.toExpr, expandLets_forallE, ← ht'To, ← hb'To, ht'Ch hnc.1, hb'Ch hnc.2]
              exact ⟨he, hexp, fun _ => rfl,
                     SubstMemo.setFlag_opOk (d := tag) (ch := false) hsm2 he ⟨he, hexp, fun _ => rfl⟩, hinc2⟩
            · rw [ite_eq_right hnc]; dsimp only
              have hsp := InternCache.internForallE_spec hinc2 bm ht'Wf hb'Wf
              cases hif : inc2.internForallE ty' b' bm with
              | mk res inc3 =>
                rw [hif] at hsp; dsimp only at hsp ⊢
                have hresWf : res.Wf := hsp.1 ▸ HExpr.Wf.forallE bm ht'Wf hb'Wf
                have hresTo : res.toExpr = expandLets lets (HExpr.forallE h m ty b bm).toExpr := by
                  rw [hsp.1, HExpr.toExpr_mkForallE, HExpr.toExpr, expandLets_forallE, ht'To, hb'To]
                exact ⟨hresWf, hresTo, (fun hf => nomatch hf),
                       SubstMemo.setFlag_opOk (d := tag) (ch := true) hsm2 he ⟨hresWf, hresTo, fun hf => nomatch hf⟩, hsp.2⟩
  | letE h m ty v b bm iht ihv ihb =>
    intro sm inc he hbel hsm hinc
    unfold nbeExpandLetsStep
    by_cases hno : hHasNoLetFVar (.letE h m ty v b bm) = true
    · rw [ite_eq_left hno]
      exact ⟨he, (expandLets_of_hHasNoLetFVar lets he hno).symm, fun _ => rfl, hsm, hinc⟩
    · rw [ite_eq_right hno]; dsimp only
      cases hhit : sm.getHit (.letE h m ty v b bm) tag with
      | hit r ch =>
        have hop := sm.getHit_opOk hsm he hhit
        exact ⟨hop.1, hop.2.1, hop.2.2, hsm, hinc⟩
      | miss =>
        obtain ⟨htWf, hvWf, hbWf⟩ := he.inv_letE
        have hr1 := iht htWf hbel.1 hsm hinc
        cases hrt : nbeExpandLetsStep tag lets recLet ty sm inc with
        | mk ty' ch1 sm1 inc1 =>
          rw [hrt] at hr1; dsimp only at hr1 ⊢
          obtain ⟨ht'Wf, ht'To, ht'Ch, hsm1, hinc1⟩ := hr1
          have hr2 := ihv hvWf hbel.2.1 hsm1 hinc1
          cases hrv : nbeExpandLetsStep tag lets recLet v sm1 inc1 with
          | mk v' ch2 sm2 inc2 =>
            rw [hrv] at hr2; dsimp only at hr2 ⊢
            obtain ⟨hv'Wf, hv'To, hv'Ch, hsm2, hinc2⟩ := hr2
            have hr3 := ihb hbWf hbel.2.2 hsm2 hinc2
            cases hrb : nbeExpandLetsStep tag lets recLet b sm2 inc2 with
            | mk b' ch3 sm3 inc3 =>
              rw [hrb] at hr3; dsimp only at hr3 ⊢
              obtain ⟨hb'Wf, hb'To, hb'Ch, hsm3, hinc3⟩ := hr3
              by_cases hnc : (!ch1 && !ch2 && !ch3) = true
              · rw [ite_eq_left hnc]; dsimp only
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
                have hexp : (HExpr.letE h m ty v b bm).toExpr = expandLets lets (HExpr.letE h m ty v b bm).toExpr := by
                  rw [HExpr.toExpr, expandLets_letE, ← ht'To, ← hv'To, ← hb'To,
                      ht'Ch hnc.1.1, hv'Ch hnc.1.2, hb'Ch hnc.2]
                exact ⟨he, hexp, fun _ => rfl,
                       SubstMemo.setFlag_opOk (d := tag) (ch := false) hsm3 he ⟨he, hexp, fun _ => rfl⟩, hinc3⟩
              · rw [ite_eq_right hnc]; dsimp only
                have hsp := InternCache.internLetE_spec hinc3 bm ht'Wf hv'Wf hb'Wf
                cases hil : inc3.internLetE ty' v' b' bm with
                | mk res inc4 =>
                  rw [hil] at hsp; dsimp only at hsp ⊢
                  have hresWf : res.Wf := hsp.1 ▸ HExpr.Wf.letE bm ht'Wf hv'Wf hb'Wf
                  have hresTo : res.toExpr = expandLets lets (HExpr.letE h m ty v b bm).toExpr := by
                    rw [hsp.1, HExpr.toExpr_mkLetE, HExpr.toExpr, expandLets_letE, ht'To, hv'To, hb'To]
                  exact ⟨hresWf, hresTo, (fun hf => nomatch hf),
                         SubstMemo.setFlag_opOk (d := tag) (ch := true) hsm3 he ⟨hresWf, hresTo, fun hf => nomatch hf⟩, hsp.2⟩
  | proj h m sn i sub ihs =>
    intro sm inc he hbel hsm hinc
    unfold nbeExpandLetsStep
    by_cases hno : hHasNoLetFVar (.proj h m sn i sub) = true
    · rw [ite_eq_left hno]
      exact ⟨he, (expandLets_of_hHasNoLetFVar lets he hno).symm, fun _ => rfl, hsm, hinc⟩
    · rw [ite_eq_right hno]; dsimp only
      cases hhit : sm.getHit (.proj h m sn i sub) tag with
      | hit r ch =>
        have hop := sm.getHit_opOk hsm he hhit
        exact ⟨hop.1, hop.2.1, hop.2.2, hsm, hinc⟩
      | miss =>
        have hr1 := ihs he.inv_proj hbel hsm hinc
        cases hrs : nbeExpandLetsStep tag lets recLet sub sm inc with
        | mk sub' ch1 sm1 inc1 =>
          rw [hrs] at hr1; dsimp only at hr1 ⊢
          obtain ⟨hs'Wf, hs'To, hs'Ch, hsm1, hinc1⟩ := hr1
          by_cases hnc : (!ch1) = true
          · rw [ite_eq_left hnc]; dsimp only
            have hchF : ch1 = false := Bool.not_eq_true' ch1 ▸ hnc
            have hexp : (HExpr.proj h m sn i sub).toExpr = expandLets lets (HExpr.proj h m sn i sub).toExpr := by
              rw [HExpr.toExpr, expandLets_proj, ← hs'To, hs'Ch hchF]
            exact ⟨he, hexp, fun _ => rfl,
                   SubstMemo.setFlag_opOk (d := tag) (ch := false) hsm1 he ⟨he, hexp, fun _ => rfl⟩, hinc1⟩
          · rw [ite_eq_right hnc]; dsimp only
            have hsp := InternCache.internProj_spec hinc1 sn i hs'Wf
            cases hip : inc1.internProj sn i sub' with
            | mk res inc2 =>
              rw [hip] at hsp; dsimp only at hsp ⊢
              have hresWf : res.Wf := hsp.1 ▸ HExpr.Wf.proj sn i hs'Wf
              have hresTo : res.toExpr = expandLets lets (HExpr.proj h m sn i sub).toExpr := by
                rw [hsp.1, HExpr.toExpr_mkProj, HExpr.toExpr, expandLets_proj, hs'To]
              exact ⟨hresWf, hresTo, (fun hf => nomatch hf),
                     SubstMemo.setFlag_opOk (d := tag) (ch := true) hsm1 he ⟨hresWf, hresTo, fun hf => nomatch hf⟩, hsp.2⟩

theorem nbeExpandLetsDeep_spec {lets : NbELetStore} (hw : lets.Wf) :
    ∀ (fuel : Nat) {e : HExpr .anon} {sm : SubstMemo .anon} {inc : InternCache .anon},
      e.Wf → e.toExpr.letsBelow fuel →
      sm.OpOk (ExpandLetsOp lets) → inc.Wf →
      let r := nbeExpandLetsDeep fuel lets e sm inc
      r.val.Wf ∧ r.val.toExpr = expandLets lets e.toExpr ∧
      r.memo.OpOk (ExpandLetsOp lets) ∧ r.intern.Wf
  | 0, e, sm, inc, he, hbel, hsm, hinc => by
    unfold nbeExpandLetsDeep
    exact ⟨he, (expandLetsFuel_of_letsBelow0 lets _ hbel).symm, hsm, hinc⟩
  | fuel + 1, e, sm, inc, he, hbel, hsm, hinc => by
    unfold nbeExpandLetsDeep
    have hst := nbeExpandLetsStep_spec 0 hw fuel
      (fun hvWf hvBel hsm0 hinc0 => nbeExpandLetsDeep_spec hw fuel hvWf hvBel hsm0 hinc0)
      he hbel hsm hinc
    exact ⟨hst.1, hst.2.1, hst.2.2.2.1, hst.2.2.2.2⟩

/-- Memo invariant for `nbeWscopedMemoGo`: caches `(e, d)` ONLY when `(expandLets lets e).wscopedB d = true`. -/
def NbEWscopedOp (lets : NbELetStore) (e : HExpr .anon) (d : Nat) (_ : HExpr .anon) (_ : Bool) : Prop :=
  (expandLets lets e.toExpr).wscopedB d = true

theorem wscopedB_mono {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) :
    ∀ {e : Expr .anon}, e.wscopedB d₁ = true → e.wscopedB d₂ = true := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rw [Expr.wscopedB.eq_def]
  | fvar idx ty _ =>
    intro h; rw [Expr.wscopedB.eq_def] at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨Nat.lt_of_lt_of_le h.1 hle, h.2⟩
  | app _ _ ihf iha | lam _ _ _ ihf iha | forallE _ _ _ ihf iha =>
    intro h; rw [Expr.wscopedB.eq_def] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro h; rw [Expr.wscopedB.eq_def] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj _ _ _ ihs =>
    intro h; rw [Expr.wscopedB.eq_def] at h ⊢
    exact ihs h

theorem wscopedB_of_fvarBoundDeep_zero :
    ∀ (d : Nat) {e : Expr .anon}, fvarBoundDeep e = 0 → e.wscopedB d = true := by
  intro d e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rw [Expr.wscopedB.eq_def]
  | fvar _ _ _ => intro h; simp [fvarBoundDeep] at h
  | app _ _ ihf iha | lam _ _ _ ihf iha | forallE _ _ _ ihf iha =>
    intro h; rw [Expr.wscopedB.eq_def]
    simp only [fvarBoundDeep, Nat.max_eq_zero_iff] at h
    simp [ihf h.1, iha h.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro h; rw [Expr.wscopedB.eq_def]
    simp only [fvarBoundDeep, Nat.max_eq_zero_iff] at h
    simp [iht h.1.1, ihv h.1.2, ihb h.2]
  | proj _ _ _ ihs =>
    intro h; rw [Expr.wscopedB.eq_def]; exact ihs h

theorem nbeWscopedMemoGo_sound {env : Env .anon} {lps : List LevelParam} {lets : NbELetStore}
    (hinv : NbELetInv env lps lets) :
    ∀ {e : HExpr .anon} {depth : Nat} {sm : SubstMemo .anon},
      e.Wf → depth ≤ nbeLetFVarBase → sm.OpOk (NbEWscopedOp lets) →
      let r := nbeWscopedMemoGo depth lets e sm
      (r.ok = true → (expandLets lets e.toExpr).wscopedB depth = true) ∧
      r.memo.OpOk (NbEWscopedOp lets) := by
  intro e
  induction e with
  | bvar h m i =>
    intro depth sm _ _ hsm
    exact ⟨fun _ => by rw [HExpr.toExpr, expandLets_bvar, Expr.wscopedB.eq_def], hsm⟩
  | sort h m u =>
    intro depth sm _ _ hsm
    exact ⟨fun _ => by rw [HExpr.toExpr, expandLets_sort, Expr.wscopedB.eq_def], hsm⟩
  | const h m n us =>
    intro depth sm _ _ hsm
    exact ⟨fun _ => by rw [HExpr.toExpr, expandLets_const, Expr.wscopedB.eq_def], hsm⟩
  | lit h m l =>
    intro depth sm _ _ hsm
    exact ⟨fun _ => by rw [HExpr.toExpr, expandLets_lit, Expr.wscopedB.eq_def], hsm⟩
  | fvar h m idx ty iht =>
    intro depth sm he hdLe hsm
    unfold nbeWscopedMemoGo; dsimp only
    by_cases h0 : Nat.beq (HExpr.fvarBound (.fvar h m idx ty)) 0 = true
    · rw [ite_eq_left h0]
      have hfz : fvarBoundDeep (HExpr.fvar h m idx ty).toExpr = 0 :=
        he.fvarBound_eq ▸ Nat.eq_of_beq_eq_true h0
      simp [HExpr.toExpr, fvarBoundDeep] at hfz
    · rw [ite_eq_right h0]
      by_cases hlt : Nat.blt idx depth = true
      · rw [ite_eq_left hlt]
        have hidxLt : idx < depth := nat_lt_of_blt_eq_true hlt
        have hreg : idx < nbeLetFVarBase := Nat.lt_of_lt_of_le hidxLt hdLe
        by_cases hfail : (hHasNoLetFVar ty && !Nat.ble (HExpr.fvarBound ty) idx) = true
        · rw [ite_eq_left hfail]; exact ⟨(fun hf => nomatch hf), hsm⟩
        · rw [ite_eq_right hfail]
          have h1 := iht he.inv_fvar (Nat.le_of_lt hreg) hsm
          cases hr : nbeWscopedMemoGo idx lets ty sm with
          | mk ok sm1 =>
            rw [hr] at h1; dsimp only at h1 ⊢
            refine ⟨fun hok => ?_, h1.2⟩
            rw [HExpr.toExpr, expandLets_regFVar lets hreg, Expr.wscopedB.eq_def]
            simp [hidxLt, h1.1 hok]
      · rw [ite_eq_right hlt]
        by_cases hge : Nat.ble nbeLetFVarBase idx = true
        · rw [ite_eq_left hge]
          have hge' : nbeLetFVarBase ≤ idx := Nat.le_of_ble_eq_true hge
          by_cases hokc : (Nat.blt (idx - nbeLetFVarBase) lets.count.toNat &&
              Nat.ble (lets.getDepth (idx - nbeLetFVarBase)) depth) = true
          · rw [ite_eq_left hokc]
            simp only [Bool.and_eq_true] at hokc
            have hkc : idx - nbeLetFVarBase < lets.count.toNat := nat_lt_of_blt_eq_true hokc.1
            have hdle : lets.getDepth (idx - nbeLetFVarBase) ≤ depth := Nat.le_of_ble_eq_true hokc.2
            have hgv : lets.getVal? idx = some (lets.vals.getD (idx - nbeLetFVarBase) HExpr.dummy) :=
              (NbELetStore.getVal?_eq_some_iff hinv.wf).mpr ⟨hge', hkc, rfl⟩
            refine ⟨fun _ => ?_, hsm⟩
            rw [HExpr.toExpr, expandLets_letFVar hinv.wf hgv]
            exact wscopedB_mono hdle (hinv.sem (idx - nbeLetFVarBase) hkc).2.2.2.1
          · rw [ite_eq_right hokc]; exact ⟨(fun hf => nomatch hf), hsm⟩
        · rw [ite_eq_right hge]; exact ⟨(fun hf => nomatch hf), hsm⟩
  | app h m f a ihf iha =>
    intro depth sm he hdLt hsm
    unfold nbeWscopedMemoGo; dsimp only
    by_cases h0 : Nat.beq (HExpr.fvarBound (.app h m f a)) 0 = true
    · rw [ite_eq_left h0]
      have hfz : fvarBoundDeep (HExpr.app h m f a).toExpr = 0 :=
        he.fvarBound_eq ▸ Nat.eq_of_beq_eq_true h0
      have hno : hHasNoLetFVar (.app h m f a) = true := by
        unfold hHasNoLetFVar; rw [Nat.eq_of_beq_eq_true h0]; decide
      refine ⟨fun _ => ?_, hsm⟩
      rw [expandLets_of_hHasNoLetFVar lets he hno]
      exact wscopedB_of_fvarBoundDeep_zero depth hfz
    · rw [ite_eq_right h0]
      cases hhit : sm.getHit (.app h m f a) depth with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
      | miss =>
        obtain ⟨hfWf, haWf⟩ := he.inv_app
        have h1 := ihf hfWf hdLt hsm
        cases hr1 : nbeWscopedMemoGo depth lets f sm with
        | mk ok1 sm1 =>
          rw [hr1] at h1; dsimp only at h1 ⊢
          cases ok1 with
          | false => exact ⟨(fun hf => nomatch hf), h1.2⟩
          | true =>
            dsimp only
            have h2 := iha haWf hdLt h1.2
            cases hr2 : nbeWscopedMemoGo depth lets a sm1 with
            | mk ok2 sm2 =>
              rw [hr2] at h2; dsimp only at h2 ⊢
              cases ok2 with
              | false => exact ⟨(fun hf => nomatch hf), h2.2⟩
              | true =>
                dsimp only
                have hop : NbEWscopedOp lets (.app h m f a) depth (.app h m f a) false := by
                  unfold NbEWscopedOp; rw [HExpr.toExpr, expandLets_app, Expr.wscopedB.eq_def]
                  simp [h1.1 rfl, h2.1 rfl]
                exact ⟨fun _ => hop, SubstMemo.set_opOk h2.2 he hop⟩
  | lam h m ty b bm iht ihb =>
    intro depth sm he hdLt hsm
    unfold nbeWscopedMemoGo; dsimp only
    by_cases h0 : Nat.beq (HExpr.fvarBound (.lam h m ty b bm)) 0 = true
    · rw [ite_eq_left h0]
      have hfz : fvarBoundDeep (HExpr.lam h m ty b bm).toExpr = 0 :=
        he.fvarBound_eq ▸ Nat.eq_of_beq_eq_true h0
      have hno : hHasNoLetFVar (.lam h m ty b bm) = true := by
        unfold hHasNoLetFVar; rw [Nat.eq_of_beq_eq_true h0]; decide
      refine ⟨fun _ => ?_, hsm⟩
      rw [expandLets_of_hHasNoLetFVar lets he hno]
      exact wscopedB_of_fvarBoundDeep_zero depth hfz
    · rw [ite_eq_right h0]
      cases hhit : sm.getHit (.lam h m ty b bm) depth with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
      | miss =>
        obtain ⟨htWf, hbWf⟩ := he.inv_lam
        have h1 := iht htWf hdLt hsm
        cases hr1 : nbeWscopedMemoGo depth lets ty sm with
        | mk ok1 sm1 =>
          rw [hr1] at h1; dsimp only at h1 ⊢
          cases ok1 with
          | false => exact ⟨(fun hf => nomatch hf), h1.2⟩
          | true =>
            dsimp only
            have h2 := ihb hbWf hdLt h1.2
            cases hr2 : nbeWscopedMemoGo depth lets b sm1 with
            | mk ok2 sm2 =>
              rw [hr2] at h2; dsimp only at h2 ⊢
              cases ok2 with
              | false => exact ⟨(fun hf => nomatch hf), h2.2⟩
              | true =>
                dsimp only
                have hop : NbEWscopedOp lets (.lam h m ty b bm) depth (.lam h m ty b bm) false := by
                  unfold NbEWscopedOp; rw [HExpr.toExpr, expandLets_lam, Expr.wscopedB.eq_def]
                  simp [h1.1 rfl, h2.1 rfl]
                exact ⟨fun _ => hop, SubstMemo.set_opOk h2.2 he hop⟩
  | forallE h m ty b bm iht ihb =>
    intro depth sm he hdLt hsm
    unfold nbeWscopedMemoGo; dsimp only
    by_cases h0 : Nat.beq (HExpr.fvarBound (.forallE h m ty b bm)) 0 = true
    · rw [ite_eq_left h0]
      have hfz : fvarBoundDeep (HExpr.forallE h m ty b bm).toExpr = 0 :=
        he.fvarBound_eq ▸ Nat.eq_of_beq_eq_true h0
      have hno : hHasNoLetFVar (.forallE h m ty b bm) = true := by
        unfold hHasNoLetFVar; rw [Nat.eq_of_beq_eq_true h0]; decide
      refine ⟨fun _ => ?_, hsm⟩
      rw [expandLets_of_hHasNoLetFVar lets he hno]
      exact wscopedB_of_fvarBoundDeep_zero depth hfz
    · rw [ite_eq_right h0]
      cases hhit : sm.getHit (.forallE h m ty b bm) depth with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
      | miss =>
        obtain ⟨htWf, hbWf⟩ := he.inv_forallE
        have h1 := iht htWf hdLt hsm
        cases hr1 : nbeWscopedMemoGo depth lets ty sm with
        | mk ok1 sm1 =>
          rw [hr1] at h1; dsimp only at h1 ⊢
          cases ok1 with
          | false => exact ⟨(fun hf => nomatch hf), h1.2⟩
          | true =>
            dsimp only
            have h2 := ihb hbWf hdLt h1.2
            cases hr2 : nbeWscopedMemoGo depth lets b sm1 with
            | mk ok2 sm2 =>
              rw [hr2] at h2; dsimp only at h2 ⊢
              cases ok2 with
              | false => exact ⟨(fun hf => nomatch hf), h2.2⟩
              | true =>
                dsimp only
                have hop : NbEWscopedOp lets (.forallE h m ty b bm) depth (.forallE h m ty b bm) false := by
                  unfold NbEWscopedOp; rw [HExpr.toExpr, expandLets_forallE, Expr.wscopedB.eq_def]
                  simp [h1.1 rfl, h2.1 rfl]
                exact ⟨fun _ => hop, SubstMemo.set_opOk h2.2 he hop⟩
  | letE h m ty v b bm iht ihv ihb =>
    intro depth sm he hdLt hsm
    unfold nbeWscopedMemoGo; dsimp only
    by_cases h0 : Nat.beq (HExpr.fvarBound (.letE h m ty v b bm)) 0 = true
    · rw [ite_eq_left h0]
      have hfz : fvarBoundDeep (HExpr.letE h m ty v b bm).toExpr = 0 :=
        he.fvarBound_eq ▸ Nat.eq_of_beq_eq_true h0
      have hno : hHasNoLetFVar (.letE h m ty v b bm) = true := by
        unfold hHasNoLetFVar; rw [Nat.eq_of_beq_eq_true h0]; decide
      refine ⟨fun _ => ?_, hsm⟩
      rw [expandLets_of_hHasNoLetFVar lets he hno]
      exact wscopedB_of_fvarBoundDeep_zero depth hfz
    · rw [ite_eq_right h0]
      cases hhit : sm.getHit (.letE h m ty v b bm) depth with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
      | miss =>
        obtain ⟨htWf, hvWf, hbWf⟩ := he.inv_letE
        have h1 := iht htWf hdLt hsm
        cases hr1 : nbeWscopedMemoGo depth lets ty sm with
        | mk ok1 sm1 =>
          rw [hr1] at h1; dsimp only at h1 ⊢
          cases ok1 with
          | false => exact ⟨(fun hf => nomatch hf), h1.2⟩
          | true =>
            dsimp only
            have h2 := ihv hvWf hdLt h1.2
            cases hr2 : nbeWscopedMemoGo depth lets v sm1 with
            | mk ok2 sm2 =>
              rw [hr2] at h2; dsimp only at h2 ⊢
              cases ok2 with
              | false => exact ⟨(fun hf => nomatch hf), h2.2⟩
              | true =>
                dsimp only
                have h3 := ihb hbWf hdLt h2.2
                cases hr3 : nbeWscopedMemoGo depth lets b sm2 with
                | mk ok3 sm3 =>
                  rw [hr3] at h3; dsimp only at h3 ⊢
                  cases ok3 with
                  | false => exact ⟨(fun hf => nomatch hf), h3.2⟩
                  | true =>
                    dsimp only
                    have hop : NbEWscopedOp lets (.letE h m ty v b bm) depth (.letE h m ty v b bm) false := by
                      unfold NbEWscopedOp; rw [HExpr.toExpr, expandLets_letE, Expr.wscopedB.eq_def]
                      simp [h1.1 rfl, h2.1 rfl, h3.1 rfl]
                    exact ⟨fun _ => hop, SubstMemo.set_opOk h3.2 he hop⟩
  | proj h m sn i sub ihs =>
    intro depth sm he hdLt hsm
    unfold nbeWscopedMemoGo; dsimp only
    by_cases h0 : Nat.beq (HExpr.fvarBound (.proj h m sn i sub)) 0 = true
    · rw [ite_eq_left h0]
      have hfz : fvarBoundDeep (HExpr.proj h m sn i sub).toExpr = 0 :=
        he.fvarBound_eq ▸ Nat.eq_of_beq_eq_true h0
      have hno : hHasNoLetFVar (.proj h m sn i sub) = true := by
        unfold hHasNoLetFVar; rw [Nat.eq_of_beq_eq_true h0]; decide
      refine ⟨fun _ => ?_, hsm⟩
      rw [expandLets_of_hHasNoLetFVar lets he hno]
      exact wscopedB_of_fvarBoundDeep_zero depth hfz
    · rw [ite_eq_right h0]
      cases hhit : sm.getHit (.proj h m sn i sub) depth with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
      | miss =>
        have h1 := ihs he.inv_proj hdLt hsm
        cases hr1 : nbeWscopedMemoGo depth lets sub sm with
        | mk ok1 sm1 =>
          rw [hr1] at h1; dsimp only at h1 ⊢
          cases ok1 with
          | false => exact ⟨(fun hf => nomatch hf), h1.2⟩
          | true =>
            have hop : NbEWscopedOp lets (.proj h m sn i sub) depth (.proj h m sn i sub) false := by
              unfold NbEWscopedOp; rw [HExpr.toExpr, expandLets_proj, Expr.wscopedB.eq_def]
              exact h1.1 rfl
            exact ⟨fun _ => hop, SubstMemo.set_opOk h1.2 he hop⟩

theorem nbeWscopedListMemoGo_sound {env : Env .anon} {lps : List LevelParam} {lets : NbELetStore}
    (hinv : NbELetInv env lps lets) {depth : Nat} (hdLe : depth ≤ nbeLetFVarBase) :
    ∀ {es : List (HExpr .anon)} {sm : SubstMemo .anon},
      (∀ e ∈ es, e.Wf) → sm.OpOk (NbEWscopedOp lets) →
      let r := nbeWscopedListMemoGo depth lets es sm
      (r.ok = true → ∀ e ∈ es, (expandLets lets e.toExpr).wscopedB depth = true) ∧
      r.memo.OpOk (NbEWscopedOp lets)
  | [], sm, _, hsm => ⟨(fun _ _ h => nomatch h), hsm⟩
  | e :: rest, sm, hall, hsm => by
    unfold nbeWscopedListMemoGo
    have heWf := hall e (List.mem_cons_self ..)
    have hrestWf : ∀ x ∈ rest, x.Wf := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    have h1 := nbeWscopedMemoGo_sound hinv heWf hdLe hsm
    cases hr1 : nbeWscopedMemoGo depth lets e sm with
    | mk ok1 sm1 =>
      rw [hr1] at h1; dsimp only at h1 ⊢
      cases ok1 with
      | false => exact ⟨(fun hf => nomatch hf), h1.2⟩
      | true =>
        have h2 := nbeWscopedListMemoGo_sound hinv hdLe hrestWf h1.2
        refine ⟨fun hok x hx => ?_, h2.2⟩
        rcases List.mem_cons.mp hx with rfl | hxm
        · exact h1.1 rfl
        · exact h2.1 hok x hxm

end Ix.ConIx.Verify
