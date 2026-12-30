module

public import IxCK.Kernel.Checker.Native
public import IxCK.Kernel.Verify.NativeCore
public import IxCK.Kernel.Verify.FinalCheck
public import IxCK.Kernel.Verify.Inductives.BlockRunFast
public import IxCK.Kernel.Verify.CoreFastThmBlind

set_option linter.unusedSimpArgs false

public section

/-!
# Declaration-Level Soundness for `Native` (`IxCK/Kernel/Checker/Native.lean`)

Proves:
1. `KeyTable.Inv`, `FinalHEnvInv`, `FinalHEnvAgree.of_caps`, `hSlotAdvance?` / `hSlotAdvanceRev?`,
   and `seqInstallList` preservation (both Mode 1 immortal `FinalHEnv` and Mode 2 sequential).
2. `LiftCache.Sound`, `UnliftCache.Sound`, `hOfExprMemo_spec`, `hLiftExprIC_spec`,
   `hToExprMemo_spec`, `hUnliftIfChanged_spec`, `hLiftConstInfoMemo_spec`, `hOfEnvAndPlanned_spec`.
3. Exact equivalence of all declaration-boundary guards (`hConstsResolveAtC`, `hIndShapeOkC`,
   `hStdAxiomOk`, `hNatOpGuard`, `hDivModEnvGuard`, `hAddedNoBackAux`, `hAddedRecCtorsOk`).
4. Exact equivalence of O(block) persistent-trie uniform inductive checker
   (`checkBlockWithTrie`) with W9's `UniformFast.checkBlockFast` / `checkBlockFast_rulesJ`.
5. `checkConstantValCached_rulesJ`, `certifyNatEqsCached_rulesJ`, `checkDivModCertsCached_rulesJ`.
6. Single-declaration and batch soundness into `Semantics.DeclRunJ`:
   - Mode 1: `checkDeclNative_noLateAux`, `checkDeclsNativeBatch_noLateAux`,
     `checkDeclNative_step`
   - Mode 2: `checkDeclNativeSeq_step`
   - Phase B: `checkHDeclPairCached_sound`
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics

/-! ## Section 1: `KeyTable.Inv`, `FinalHEnvInv`, Slot Advancement, and Sequential Install -/

private theorem array_getD_eq_getElem {α : Type} (a : Array α) {i : Nat}
    (hi : i < a.size) (d : α) : a.getD i d = a[i] := by
  simp [Array.getD, hi]

private theorem array_getD_of_ge {α : Type} (a : Array α) {i : Nat}
    (hi : a.size ≤ i) (d : α) : a.getD i d = d := by
  have hlt : ¬ (i < a.size) := Nat.not_lt.mpr hi
  simp [Array.getD, hlt]

private theorem u32_toNat_ofNat_of_lt {n : Nat} (h : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  show (BitVec.ofNat 32 n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem cfMkFillHConstInfoLoop_size {md : Mode} (v : HConstInfo md) :
    ∀ n (acc : Array (HConstInfo md)), (cfMkFillHConstInfoLoop v n acc).size = acc.size + n
  | 0, acc => by simp [cfMkFillHConstInfoLoop]
  | n + 1, acc => by
    unfold cfMkFillHConstInfoLoop; rw [cfMkFillHConstInfoLoop_size v n]; simp; omega

private theorem cfMkFillHConstInfo_size {md : Mode} (n : Nat) :
    (cfMkFillHConstInfo (md := md) n).size = n := by
  unfold cfMkFillHConstInfo; rw [cfMkFillHConstInfoLoop_size]; simp

private theorem cfMkFillOptRoleLoop_size {md : Mode} (v : Option (UInt32 × HConstInfo md)) :
    ∀ n (acc : Array (Option (UInt32 × HConstInfo md))),
      (cfMkFillOptRoleLoop v n acc).size = acc.size + n
  | 0, acc => by simp [cfMkFillOptRoleLoop]
  | n + 1, acc => by
    unfold cfMkFillOptRoleLoop; rw [cfMkFillOptRoleLoop_size v n]; simp; omega

private theorem cfMkFillOptRoleLoop_getD {md : Mode} (v : Option (UInt32 × HConstInfo md)) :
    ∀ n (acc : Array (Option (UInt32 × HConstInfo md))),
      (∀ i, acc.getD i v = v) → ∀ i, (cfMkFillOptRoleLoop v n acc).getD i v = v
  | 0, acc, h, i => h i
  | n + 1, acc, h, i => by
    unfold cfMkFillOptRoleLoop
    apply cfMkFillOptRoleLoop_getD v n (acc.push v)
    intro j
    by_cases hlt : j < acc.size
    · have hlt1 : j < (acc.push v).size := by rw [Array.size_push]; omega
      rw [array_getD_eq_getElem (acc.push v) hlt1, Array.getElem_push_lt hlt,
          ← array_getD_eq_getElem acc hlt v]
      exact h j
    · by_cases heq : j = acc.size
      · subst heq
        have hlt1 : acc.size < (acc.push v).size := by rw [Array.size_push]; exact Nat.lt_succ_self _
        rw [array_getD_eq_getElem (acc.push v) hlt1, Array.getElem_push_eq]
      · exact array_getD_of_ge (acc.push v) (by rw [Array.size_push]; omega) v

private theorem cfMkFillExprLoop_size {md : Mode} (v : Expr md) :
    ∀ n (acc : Array (Expr md)), (LiftCache.cfMkFillExprLoop v n acc).size = acc.size + n
  | 0, acc => by simp [LiftCache.cfMkFillExprLoop]
  | n + 1, acc => by
    unfold LiftCache.cfMkFillExprLoop; rw [cfMkFillExprLoop_size v n]; simp; omega

private theorem nat_land_two_pow_sub_one (x m : Nat) : x &&& (2 ^ m - 1) = x % 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases h : i < m <;> simp [h]

private theorem u32_and_mask_eq_mod (x : UInt32) {cap m : Nat}
    (hcap : cap = 2 ^ m) (hm : m ≤ 31) :
    (x &&& UInt32.ofNat (cap - 1)).toNat = x.toNat % cap := by
  have hlt : cap < 2 ^ 32 := by
    rw [hcap]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hm) (by decide)
  have hmlt : cap - 1 < 2 ^ 32 := by omega
  rw [UInt32.toNat_and, u32_toNat_ofNat_of_lt hmlt, hcap]
  exact nat_land_two_pow_sub_one x.toNat m

private theorem u32_next_probe {idx mask : UInt32} {cap m : Nat}
    (hcap : cap = 2 ^ m) (hm : m ≤ 31) (hmask : mask = UInt32.ofNat (cap - 1))
    (hidx : idx.toNat < cap) :
    ((idx + (1 : UInt32)) &&& mask).toNat = (idx.toNat + 1) % cap := by
  have hlt : cap < 2 ^ 32 := by
    rw [hcap]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hm) (by decide)
  rw [hmask, u32_and_mask_eq_mod _ hcap hm]
  have h1 : (idx + (1 : UInt32)).toNat = idx.toNat + 1 := by
    rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
  rw [h1]

private theorem countP_range_eq_zero_iff (n : Nat) (p : Nat → Bool) :
    (List.range n).countP p = 0 ↔ ∀ i < n, p i = false := by
  simp [List.countP_eq_zero]

private theorem countP_range_lt_exists_false {n : Nat} {p : Nat → Bool}
    (h : (List.range n).countP p < n) : ∃ i < n, p i = false := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil] at h
    cases hp : p n with
    | false => exact ⟨n, Nat.lt_succ_self n, hp⟩
    | true =>
      simp only [hp, ↓reduceIte] at h
      obtain ⟨i, hi, hpi⟩ := ih (by omega)
      exact ⟨i, by omega, hpi⟩

private theorem countP_range_set_true {n idx : Nat} {p q : Nat → Bool}
    (hidx : idx < n) (hp : p idx = false) (hq : q idx = true)
    (heq : ∀ i < n, i ≠ idx → q i = p i) :
    (List.range n).countP q = (List.range n).countP p + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil,
        List.countP_append, List.countP_cons, List.countP_nil]
    by_cases hlt : idx < n
    · have hne : n ≠ idx := by omega
      rw [heq n (Nat.lt_succ_self n) hne]
      have hih := ih hlt (fun i hi hni => heq i (by omega) hni)
      cases hpn : p n <;> simp [hpn] <;> omega
    · have hid : idx = n := by omega
      subst hid
      have hsame : (List.range idx).countP q = (List.range idx).countP p := by
        have hgo : ∀ m ≤ idx, (List.range m).countP q = (List.range m).countP p := by
          intro m hm; induction m with
          | zero => rfl
          | succ m ihm =>
            rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil,
                List.countP_append, List.countP_cons, List.countP_nil]
            rw [ihm (by omega), heq m (by omega) (by omega)]
        exact hgo idx (Nat.le_refl _)
      rw [hsame, hp, hq]; simp

private theorem probe_dist_add_mod {cap home i : Nat} (hcap : 0 < cap) (hhome : home < cap) (hi : i < cap) :
    (home + (i + cap - home) % cap) % cap = i := by
  by_cases hle : home ≤ i
  · have h1 : (i + cap - home) % cap = i - home := by
      have : i + cap - home = (i - home) + cap := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show home + (i - home) = i by omega, Nat.mod_eq_of_lt hi]
  · have h1 : (i + cap - home) % cap = i + cap - home := Nat.mod_eq_of_lt (by omega)
    rw [h1, show home + (i + cap - home) = i + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem probe_dist_of_step {cap home off : Nat} (_hcap : 0 < cap) (hhome : home < cap) (hoff : off < cap) :
    ((home + off) % cap + cap - home) % cap = off := by
  by_cases hlt : home + off < cap
  · rw [Nat.mod_eq_of_lt hlt]
    have : home + off + cap - home = off + cap := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hoff]
  · have h1 : (home + off) % cap = home + off - cap := by
      have h2 : (home + off) % cap = ((home + off - cap) + cap) % cap := by
        congr 1; omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show home + off - cap + cap - home = off by omega, Nat.mod_eq_of_lt hoff]

/-- Structural invariant for open-addressed linear-probing `KeyTable md`. -/
structure KeyTable.Inv {md : Mode} (t : KeyTable md) : Prop where
  capPow2 : ∃ m, t.cap.toNat = 2 ^ m ∧ 4 ≤ m ∧ m ≤ 31
  maskEq : t.mask = UInt32.ofNat (t.cap.toNat - 1)
  szH : t.hashes.size = t.cap.toNat
  szS : t.slots.size = t.cap.toNat
  szK : t.keys.size = t.cap.toNat
  szV : t.vals.size = t.cap.toNat
  lenEq : t.len.toNat = (List.range t.cap.toNat).countP (fun i => t.hashes.getD i 0 != 0)
  lenLt : t.len.toNat < t.cap.toNat
  hashOk : ∀ i < t.cap.toNat, t.hashes.getD i 0 ≠ 0 →
    t.hashes.getD i 0 = hNonZeroHash32 (hHashKey (t.keys.getD i (.role .nat)))
  nodupKeys : ∀ i j, i < t.cap.toNat → j < t.cap.toNat →
    t.hashes.getD i 0 ≠ 0 → t.hashes.getD j 0 ≠ 0 →
    t.keys.getD i (.role .nat) = t.keys.getD j (.role .nat) → i = j
  probeChain : ∀ i < t.cap.toNat, t.hashes.getD i 0 ≠ 0 →
    let home := (t.hashes.getD i 0 &&& t.mask).toNat
    ∀ step < (i + t.cap.toNat - home) % t.cap.toNat,
      t.hashes.getD ((home + step) % t.cap.toNat) 0 ≠ 0

private theorem KeyTable.Inv.cap_pos {md : Mode} {t : KeyTable md} (h : t.Inv) :
    0 < t.cap.toNat := by
  obtain ⟨m, hm, h4, _⟩ := h.capPow2
  rw [hm]; exact Nat.pow_pos (by omega)

private theorem KeyTable.Inv.cap_lt_u32 {md : Mode} {t : KeyTable md} (h : t.Inv) :
    t.cap.toNat < 2 ^ 32 := by
  obtain ⟨m, hm, _, h31⟩ := h.capPow2
  rw [hm]
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) h31) (by decide)

private theorem KeyTable.empty_inv {md : Mode} {capHint m : Nat}
    (hpow : capHint = 2 ^ m) (hm : m ≤ 31) :
    (KeyTable.empty (md := md) capHint).Inv ∧
    (KeyTable.empty (md := md) capHint).len.toNat = 0 ∧
    (KeyTable.empty (md := md) capHint).cap.toNat = if capHint < 16 then 16 else capHint := by
  unfold KeyTable.empty
  let cap := if Nat.blt capHint 16 then 16 else capHint
  have hcapEq : cap = if capHint < 16 then 16 else capHint := by
    change (if Nat.blt capHint 16 then 16 else capHint) = _
    unfold Nat.blt
    by_cases hlt : capHint < 16
    · rw [ite_eq_left (Nat.ble_eq_true_of_le hlt), ite_eq_left hlt]
    · rw [ite_eq_right (fun h => hlt (Nat.le_of_ble_eq_true h)), ite_eq_right hlt]
  have hpowC : ∃ m', cap = 2 ^ m' ∧ 4 ≤ m' ∧ m' ≤ 31 := by
    rw [hcapEq]
    by_cases hlt : capHint < 16
    · rw [ite_eq_left hlt]; exact ⟨4, rfl, Nat.le_refl 4, by omega⟩
    · rw [ite_eq_right hlt]
      refine ⟨m, hpow, ?_, hm⟩
      by_cases h4 : 4 ≤ m
      · exact h4
      · exfalso
        have hm3 : m ≤ 3 := by omega
        have hle8 : 2 ^ m ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hm3
        omega
  obtain ⟨m', hm', h4', h31'⟩ := hpowC
  have hcapLt : cap < 2 ^ 32 := by
    rw [hm']
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) h31') (by decide)
  have hcapToNat : (UInt32.ofNat cap).toNat = cap := u32_toNat_ofNat_of_lt hcapLt
  have h0cnt : (List.range cap).countP (fun i => (cfMkFillU32A cap 0).getD i 0 != 0) = 0 :=
    (countP_range_eq_zero_iff cap _).mpr (fun i _ => by rw [cfMkFillU32A_getD]; rfl)
  refine ⟨{
    capPow2 := ⟨m', hcapToNat.trans hm', h4', h31'⟩
    maskEq := by rw [hcapToNat]
    szH := by rw [cfMkFillU32A_size, hcapToNat]
    szS := by rw [cfMkFillU32B_size, hcapToNat]
    szK := by rw [cfMkFillKey_size, hcapToNat]
    szV := by rw [cfMkFillHConstInfo_size, hcapToNat]
    lenEq := by rw [hcapToNat, h0cnt]; rfl
    lenLt := by rw [hcapToNat]; change 0 < cap; rw [hm']; exact Nat.pow_pos (by omega)
    hashOk := fun i _ hne => absurd (cfMkFillU32A_getD cap 0 i) hne
    nodupKeys := fun i _ _ _ hne => absurd (cfMkFillU32A_getD cap 0 i) hne
    probeChain := fun i _ hne => absurd (cfMkFillU32A_getD cap 0 i) hne
  }, rfl, hcapToNat.trans hcapEq⟩

private theorem KeyTable.probeGetLoop_sound {md : Mode} {t : KeyTable md} (hinv : t.Inv)
    {k : Key md} {s : UInt32} {v : HConstInfo md} :
    ∀ fuel (idx : UInt32), idx.toNat < t.cap.toNat →
      KeyTable.probeGetLoop t.hashes t.slots t.keys t.vals t.mask
        (hNonZeroHash32 (hHashKey k)) k fuel idx = some (s, v) →
      ∃ i < t.cap.toNat, t.hashes.getD i 0 ≠ 0 ∧ t.keys.getD i (.role .nat) = k ∧
        t.slots.getD i 0 = s ∧ t.vals.getD i HConstInfo.dummy = v
  | 0, _, _, h => nomatch h
  | fuel + 1, idx, hidx, h => by
    unfold KeyTable.probeGetLoop at h
    by_cases h0 : (t.hashes.getD idx.toNat 0 == (0 : UInt32)) = true
    · rw [ite_eq_left h0] at h; exact nomatch h
    · rw [ite_eq_right h0] at h
      by_cases hm : (t.hashes.getD idx.toNat 0 == hNonZeroHash32 (hHashKey k) &&
          keyEqArr (t.keys.getD idx.toNat (.role .nat)) k) = true
      · rw [ite_eq_left hm] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        exact ⟨idx.toNat, hidx, hm.1 ▸ hNonZeroHash32_ne_zero _, keyEqArr_sound hm.2, rfl, rfl⟩
      · rw [ite_eq_right hm] at h
        obtain ⟨m, hcap, _, h31⟩ := hinv.capPow2
        have hnxt : ((idx + (1 : UInt32)) &&& t.mask).toNat < t.cap.toNat := by
          rw [u32_next_probe hcap h31 hinv.maskEq hidx]
          exact Nat.mod_lt _ hinv.cap_pos
        exact KeyTable.probeGetLoop_sound hinv fuel _ hnxt h

private theorem KeyTable.probeGetLoop_complete {md : Mode} {t : KeyTable md} (hinv : t.Inv)
    {k : Key md} {i : Nat} (hi : i < t.cap.toNat) (hh : t.hashes.getD i 0 ≠ 0)
    (hk : t.keys.getD i (.role .nat) = k) :
    let h := hNonZeroHash32 (hHashKey k)
    let home := (h &&& t.mask).toNat
    ∀ fuel off, off ≤ (i + t.cap.toNat - home) % t.cap.toNat →
      (i + t.cap.toNat - home) % t.cap.toNat - off < fuel →
      KeyTable.probeGetLoop t.hashes t.slots t.keys t.vals t.mask h k fuel
        (UInt32.ofNat ((home + off) % t.cap.toNat)) =
      some (t.slots.getD i 0, t.vals.getD i HConstInfo.dummy) := by
  intro h home fuel
  have hhashEq : t.hashes.getD i 0 = h := by rw [hinv.hashOk i hi hh, hk]
  obtain ⟨m, hcap, _, h31⟩ := hinv.capPow2
  have hpos := hinv.cap_pos
  have hltU := hinv.cap_lt_u32
  have hhomeLt : home < t.cap.toNat := by
    show (h &&& t.mask).toNat < t.cap.toNat
    rw [hinv.maskEq, u32_and_mask_eq_mod _ hcap h31]
    exact Nat.mod_lt _ hpos
  induction fuel with
  | zero => intro _ _ hlt; omega
  | succ fuel ih =>
    intro off hle hlt
    unfold KeyTable.probeGetLoop
    have hmodLt : (home + off) % t.cap.toNat < t.cap.toNat := Nat.mod_lt _ hpos
    have hidxNat : (UInt32.ofNat ((home + off) % t.cap.toNat)).toNat = (home + off) % t.cap.toNat :=
      u32_toNat_ofNat_of_lt (Nat.lt_trans hmodLt hltU)
    rw [hidxNat]
    by_cases heq : off = (i + t.cap.toNat - home) % t.cap.toNat
    · subst heq
      rw [probe_dist_add_mod hpos hhomeLt hi]
      have hne : (t.hashes.getD i 0 == (0 : UInt32)) = false := beq_false_of_ne hh
      have hmatch : (t.hashes.getD i 0 == h && keyEqArr (t.keys.getD i (.role .nat)) k) = true := by
        rw [hhashEq, hk, beq_self_eq_true, keyEqArr_refl]; rfl
      rw [ite_eq_right (by rw [hne]; decide), ite_eq_left hmatch]
    · have hstepLt : off < (i + t.cap.toNat - home) % t.cap.toNat := by omega
      have hch := hinv.probeChain i hi hh
      rw [hhashEq] at hch
      have hnz : t.hashes.getD ((home + off) % t.cap.toNat) 0 ≠ 0 := hch off hstepLt
      have hne0 : (t.hashes.getD ((home + off) % t.cap.toNat) 0 == (0 : UInt32)) = false :=
        beq_false_of_ne hnz
      have hneK : t.keys.getD ((home + off) % t.cap.toNat) (.role .nat) ≠ k := by
        intro hkeq
        have hiEq := hinv.nodupKeys ((home + off) % t.cap.toNat) i hmodLt hi hnz hh (hkeq.trans hk.symm)
        have hstepEq : off = (i + t.cap.toNat - home) % t.cap.toNat := by
          have hoffLt : off < t.cap.toNat := Nat.lt_trans hstepLt (Nat.mod_lt _ hpos)
          rw [← hiEq, probe_dist_of_step hpos hhomeLt hoffLt]
        exact heq hstepEq
      have hkm : (t.hashes.getD ((home + off) % t.cap.toNat) 0 == h &&
          keyEqArr (t.keys.getD ((home + off) % t.cap.toNat) (.role .nat)) k) = false := by
        cases hke : keyEqArr (t.keys.getD ((home + off) % t.cap.toNat) (.role .nat)) k with
        | false => simp
        | true => exact absurd (keyEqArr_sound hke) hneK
      rw [ite_eq_right (by rw [hne0]; decide), ite_eq_right (by rw [hkm]; decide)]
      have hnextEq : ((UInt32.ofNat ((home + off) % t.cap.toNat) + (1 : UInt32)) &&& t.mask) =
          UInt32.ofNat ((home + (off + 1)) % t.cap.toNat) := by
        apply u32_eq_of_toNat_eq
        rw [u32_next_probe hcap h31 hinv.maskEq (by rw [hidxNat]; exact hmodLt), hidxNat,
            u32_toNat_ofNat_of_lt (Nat.lt_trans (Nat.mod_lt _ hpos) hltU)]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [hnextEq]
      exact ih (off + 1) (by omega) (by omega)

theorem KeyTable.findSlot?_eq_some_iff {md : Mode} {t : KeyTable md} (hinv : t.Inv)
    (k : Key md) (s : UInt32) (v : HConstInfo md) :
    t.findSlot? k = some (s, v) ↔
    ∃ i < t.cap.toNat, t.hashes.getD i 0 ≠ 0 ∧ t.keys.getD i (.role .nat) = k ∧
      t.slots.getD i 0 = s ∧ t.vals.getD i HConstInfo.dummy = v := by
  unfold KeyTable.findSlot?; dsimp only
  obtain ⟨m, hcap, _, h31⟩ := hinv.capPow2
  have hpos := hinv.cap_pos
  have hltU := hinv.cap_lt_u32
  have hhomeLt : (hNonZeroHash32 (hHashKey k) &&& t.mask).toNat < t.cap.toNat := by
    rw [hinv.maskEq, u32_and_mask_eq_mod _ hcap h31]; exact Nat.mod_lt _ hpos
  constructor
  · exact KeyTable.probeGetLoop_sound hinv t.cap.toNat _ hhomeLt
  · rintro ⟨i, hi, hh, hk, hs, hv⟩
    have hidx0 : (hNonZeroHash32 (hHashKey k) &&& t.mask) =
        UInt32.ofNat (((hNonZeroHash32 (hHashKey k) &&& t.mask).toNat + 0) % t.cap.toNat) := by
      apply u32_eq_of_toNat_eq
      rw [Nat.add_zero, Nat.mod_eq_of_lt hhomeLt, u32_toNat_ofNat_of_lt (Nat.lt_trans hhomeLt hltU)]
    rw [hidx0, KeyTable.probeGetLoop_complete hinv hi hh hk t.cap.toNat 0 (Nat.zero_le _)
        (by rw [Nat.sub_zero]; exact Nat.mod_lt _ hpos), hs, hv]

private theorem KeyTable.probeGetValLoop_eq {md : Mode}
    (hashes slots : Array UInt32) (keys : Array (Key md)) (vals : Array (HConstInfo md))
    (mask h : UInt32) (k : Key md) :
    ∀ fuel idx,
      KeyTable.probeGetValLoop hashes keys vals mask h k fuel idx =
      (KeyTable.probeGetLoop hashes slots keys vals mask h k fuel idx).map Prod.snd
  | 0, _ => rfl
  | fuel + 1, idx => by
    unfold KeyTable.probeGetValLoop KeyTable.probeGetLoop; dsimp only
    by_cases h0 : (hashes.getD idx.toNat 0 == (0 : UInt32)) = true
    · rw [ite_eq_left h0, ite_eq_left h0]; rfl
    · rw [ite_eq_right h0, ite_eq_right h0]
      by_cases hm : (hashes.getD idx.toNat 0 == h && keyEqArr (keys.getD idx.toNat (.role .nat)) k) = true
      · rw [ite_eq_left hm, ite_eq_left hm]; rfl
      · rw [ite_eq_right hm, ite_eq_right hm]
        exact KeyTable.probeGetValLoop_eq hashes slots keys vals mask h k fuel _

theorem KeyTable.find?_eq {md : Mode} (t : KeyTable md) (k : Key md) :
    t.find? k = (t.findSlot? k).map Prod.snd :=
  KeyTable.probeGetValLoop_eq t.hashes t.slots t.keys t.vals t.mask
    (hNonZeroHash32 (hHashKey k)) k t.cap.toNat _

private theorem KeyTable.probeHasLoop_eq {md : Mode}
    (hashes slots : Array UInt32) (keys : Array (Key md)) (vals : Array (HConstInfo md))
    (mask h : UInt32) (limit : Nat) (k : Key md) :
    ∀ fuel idx,
      KeyTable.probeHasLoop hashes slots keys mask h limit k fuel idx =
      match KeyTable.probeGetLoop hashes slots keys vals mask h k fuel idx with
      | some p => Nat.ble p.1.toNat limit
      | none => false
  | 0, _ => rfl
  | fuel + 1, idx => by
    unfold KeyTable.probeHasLoop KeyTable.probeGetLoop; dsimp only
    by_cases h0 : (hashes.getD idx.toNat 0 == (0 : UInt32)) = true
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0]
      by_cases hm : (hashes.getD idx.toNat 0 == h && keyEqArr (keys.getD idx.toNat (.role .nat)) k) = true
      · rw [ite_eq_left hm, ite_eq_left hm]
      · rw [ite_eq_right hm, ite_eq_right hm]
        exact KeyTable.probeHasLoop_eq hashes slots keys vals mask h limit k fuel _

theorem KeyTable.hasWithin_eq {md : Mode} (t : KeyTable md) (limit : Nat) (k : Key md) :
    t.hasWithin limit k =
      match t.findSlot? k with
      | some p => Nat.ble p.1.toNat limit
      | none => false :=
  KeyTable.probeHasLoop_eq t.hashes t.slots t.keys t.vals t.mask
    (hNonZeroHash32 (hHashKey k)) limit k t.cap.toNat _

private theorem KeyTable.probeInsertLoop_spec {md : Mode} {k : Key md} {slot : UInt32}
    {v : HConstInfo md} :
    ∀ {t : KeyTable md}, t.Inv →
      t.len.toNat + 1 < t.cap.toNat →
      let h := hNonZeroHash32 (hHashKey k)
      let home := (h &&& t.mask).toNat
      ∀ fuel off, off < t.cap.toNat →
        (∀ s < off, t.hashes.getD ((home + s) % t.cap.toNat) 0 ≠ 0 ∧
                    t.keys.getD ((home + s) % t.cap.toNat) (.role .nat) ≠ k) →
        (∃ j, off ≤ j ∧ j < t.cap.toNat ∧ j - off < fuel ∧
          (t.hashes.getD ((home + j) % t.cap.toNat) 0 = 0 ∨
           t.keys.getD ((home + j) % t.cap.toNat) (.role .nat) = k)) →
        let t' := KeyTable.probeInsertLoop t h k slot v fuel (UInt32.ofNat ((home + off) % t.cap.toNat))
        t'.Inv ∧
        t'.cap = t.cap ∧
        t'.len.toNat ≤ t.len.toNat + 1 ∧
        (t.findSlot? k = none → t'.len.toNat = t.len.toNat + 1) ∧
        (t.findSlot? k ≠ none → t'.len.toNat = t.len.toNat) ∧
        t'.findSlot? k = some (slot, v) ∧
        ∀ k', k' ≠ k → t'.findSlot? k' = t.findSlot? k' := by
  intro t hinv hroom h home fuel
  obtain ⟨m, hcap, h4, h31⟩ := hinv.capPow2
  have hpos := hinv.cap_pos
  have hltU := hinv.cap_lt_u32
  have hhomeLt : home < t.cap.toNat := by
    show (h &&& t.mask).toNat < t.cap.toNat
    rw [hinv.maskEq, u32_and_mask_eq_mod _ hcap h31]; exact Nat.mod_lt _ hpos
  induction fuel with
  | zero => intro _ _ _ ⟨_, _, _, hlt, _⟩; omega
  | succ fuel ih =>
    intro off hoff hprev ⟨j, hjge, hjlt, hjf, hjok⟩
    unfold KeyTable.probeInsertLoop
    let idxNat := (home + off) % t.cap.toNat
    have hidxLt : idxNat < t.cap.toNat := Nat.mod_lt _ hpos
    have hidxU : (UInt32.ofNat idxNat).toNat = idxNat :=
      u32_toNat_ofNat_of_lt (Nat.lt_trans hidxLt hltU)
    rw [hidxU]
    by_cases h0 : (t.hashes.getD idxNat 0 == (0 : UInt32)) = true
    · rw [ite_eq_left h0]
      have hh0 : t.hashes.getD idxNat 0 = 0 := beq_iff_eq.mp h0
      have hkNotIn : ∀ i < t.cap.toNat, t.hashes.getD i 0 ≠ 0 → t.keys.getD i (.role .nat) ≠ k := by
        intro i hi hih hki
        have hhashI : t.hashes.getD i 0 = h := by rw [hinv.hashOk i hi hih, hki]
        have hdist : (i + t.cap.toNat - home) % t.cap.toNat ≠ off := by
          intro hdeq
          have hiEq : i = idxNat := by rw [← probe_dist_add_mod hpos hhomeLt hi, hdeq]
          exact hih (hiEq ▸ hh0)
        by_cases hltOff : (i + t.cap.toNat - home) % t.cap.toNat < off
        · have hp := (hprev _ hltOff).2
          rw [probe_dist_add_mod hpos hhomeLt hi] at hp
          exact hp hki
        · have hch := hinv.probeChain i hi hih
          dsimp only at hch
          rw [hhashI] at hch
          exact hch off (by change off < (i + t.cap.toNat - home) % t.cap.toNat; omega) hh0
      have hkNone : t.findSlot? k = none := by
        cases hf : t.findSlot? k with
        | none => rfl
        | some p =>
          obtain ⟨i, hi, hih, hki, _, _⟩ := (KeyTable.findSlot?_eq_some_iff hinv k p.1 p.2).mp hf
          exact absurd hki (hkNotIn i hi hih)
      rcases t with ⟨hs, ss, ks, vs, ln, cp, mk⟩
      dsimp only at hinv hroom hcap hpos hltU hhomeLt idxNat hidxLt hidxU hh0 hkNotIn hkNone hprev ⊢
      have horH : h ||| (0 : UInt32) = h := by
        apply u32_eq_of_toNat_eq; simp [UInt32.toNat_or]
      have horS : slot ||| (0 : UInt32) = slot := by
        apply u32_eq_of_toNat_eq; simp [UInt32.toNat_or]
      have hln1 : (ln + (1 : UInt32)).toNat = ln.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (Nat.lt_trans hroom hltU)]
      have hhnz : h ≠ 0 := hNonZeroHash32_ne_zero _
      have hinv' : (KeyTable.mk (hs.setIfInBounds idxNat (h ||| 0))
          (ss.setIfInBounds idxNat (slot ||| 0)) (ks.setIfInBounds idxNat k)
          (vs.setIfInBounds idxNat v) (ln + 1) cp mk).Inv := {
        capPow2 := hinv.capPow2
        maskEq := hinv.maskEq
        szH := by rw [Array.size_setIfInBounds]; exact hinv.szH
        szS := by rw [Array.size_setIfInBounds]; exact hinv.szS
        szK := by rw [Array.size_setIfInBounds]; exact hinv.szK
        szV := by rw [Array.size_setIfInBounds]; exact hinv.szV
        lenEq := by
          rw [hln1, hinv.lenEq]
          exact (countP_range_set_true
            (p := fun i => hs.getD i 0 != 0)
            (q := fun i => (hs.setIfInBounds idxNat (h ||| 0)).getD i 0 != 0)
            hidxLt
            (by rw [hh0]; rfl)
            (by rw [array_getD_setIfInBounds_eq hs (hinv.szH ▸ hidxLt), horH]; exact bne_iff_ne.mpr hhnz)
            (fun i _ hne => by rw [array_getD_setIfInBounds_ne hs hne])).symm
        lenLt := by rw [hln1]; exact hroom
        hashOk := fun i hi hne => by
          by_cases heq : i = idxNat
          · subst heq
            rw [array_getD_setIfInBounds_eq hs (hinv.szH ▸ hi),
                array_getD_setIfInBounds_eq ks (hinv.szK ▸ hi), horH]
          · rw [array_getD_setIfInBounds_ne hs heq] at hne ⊢
            rw [array_getD_setIfInBounds_ne ks heq]
            exact hinv.hashOk i hi hne
        nodupKeys := fun i j hi hj hih hjh hkeq => by
          by_cases hie : i = idxNat
          · subst hie
            by_cases hje : j = idxNat
            · exact hje.symm
            · rw [array_getD_setIfInBounds_eq ks (hinv.szK ▸ hi),
                  array_getD_setIfInBounds_ne ks hje] at hkeq
              rw [array_getD_setIfInBounds_ne hs hje] at hjh
              exact absurd hkeq.symm (hkNotIn j hj hjh)
          · by_cases hje : j = idxNat
            · subst hje
              rw [array_getD_setIfInBounds_ne ks hie,
                  array_getD_setIfInBounds_eq ks (hinv.szK ▸ hj)] at hkeq
              rw [array_getD_setIfInBounds_ne hs hie] at hih
              exact absurd hkeq (hkNotIn i hi hih)
            · rw [array_getD_setIfInBounds_ne hs hie] at hih
              rw [array_getD_setIfInBounds_ne hs hje] at hjh
              rw [array_getD_setIfInBounds_ne ks hie, array_getD_setIfInBounds_ne ks hje] at hkeq
              exact hinv.nodupKeys i j hi hj hih hjh hkeq
        probeChain := fun i hi hne step hstep => by
          by_cases hie : i = idxNat
          · subst hie
            dsimp only at hstep ⊢
            rw [array_getD_setIfInBounds_eq hs (hinv.szH ▸ hi), horH] at hstep ⊢
            have hdistEq : (idxNat + cp.toNat - home) % cp.toNat = off :=
              probe_dist_of_step hpos hhomeLt hoff
            rw [hdistEq] at hstep
            have hneStep : (home + step) % cp.toNat ≠ idxNat := by
              intro hEq
              have : step = off := by
                have := probe_dist_of_step hpos hhomeLt (Nat.lt_trans hstep hoff)
                rw [hEq, hdistEq] at this; exact this.symm
              omega
            rw [array_getD_setIfInBounds_ne hs hneStep]
            exact (hprev step hstep).1
          · dsimp only at hstep ⊢
            rw [array_getD_setIfInBounds_ne hs hie] at hne hstep ⊢
            by_cases hse : ((hs.getD i 0 &&& mk).toNat + step) % cp.toNat = idxNat
            · rw [hse, array_getD_setIfInBounds_eq hs (hinv.szH ▸ hidxLt), horH]; exact hhnz
            · rw [array_getD_setIfInBounds_ne hs hse]
              exact hinv.probeChain i hi hne step hstep
      }
      refine ⟨hinv', rfl, by rw [hln1]; exact Nat.le_refl _, fun _ => hln1,
        fun hne => absurd hkNone hne, ?_, ?_⟩
      · exact (KeyTable.findSlot?_eq_some_iff hinv' k slot v).mpr
          ⟨idxNat, hidxLt,
           by rw [array_getD_setIfInBounds_eq hs (hinv.szH ▸ hidxLt), horH]; exact hhnz,
           by rw [array_getD_setIfInBounds_eq ks (hinv.szK ▸ hidxLt)],
           by rw [array_getD_setIfInBounds_eq ss (hinv.szS ▸ hidxLt), horS],
           by rw [array_getD_setIfInBounds_eq vs (hinv.szV ▸ hidxLt)]⟩
      · intro k' hne'
        cases h1 : (KeyTable.mk hs ss ks vs ln cp mk).findSlot? k' with
        | some p =>
          obtain ⟨i, hi, hih, hki, hsi, hvi⟩ := (KeyTable.findSlot?_eq_some_iff hinv k' p.1 p.2).mp h1
          have hine : i ≠ idxNat := fun hEq => hih (hEq ▸ hh0)
          exact (KeyTable.findSlot?_eq_some_iff hinv' k' p.1 p.2).mpr
            ⟨i, hi, by rw [array_getD_setIfInBounds_ne hs hine]; exact hih,
             by rw [array_getD_setIfInBounds_ne ks hine]; exact hki,
             by rw [array_getD_setIfInBounds_ne ss hine]; exact hsi,
             by rw [array_getD_setIfInBounds_ne vs hine]; exact hvi⟩
        | none =>
          cases h2 : (KeyTable.mk (hs.setIfInBounds idxNat (h ||| 0))
              (ss.setIfInBounds idxNat (slot ||| 0)) (ks.setIfInBounds idxNat k)
              (vs.setIfInBounds idxNat v) (ln + 1) cp mk).findSlot? k' with
          | none => rfl
          | some p =>
            obtain ⟨i, hi, hih, hki, hsi, hvi⟩ := (KeyTable.findSlot?_eq_some_iff hinv' k' p.1 p.2).mp h2
            by_cases hine : i = idxNat
            · subst hine
              rw [array_getD_setIfInBounds_eq ks (hinv.szK ▸ hi)] at hki
              exact absurd hki.symm hne'
            · rw [array_getD_setIfInBounds_ne hs hine] at hih
              rw [array_getD_setIfInBounds_ne ks hine] at hki
              rw [array_getD_setIfInBounds_ne ss hine] at hsi
              rw [array_getD_setIfInBounds_ne vs hine] at hvi
              have hf := (KeyTable.findSlot?_eq_some_iff hinv k' p.1 p.2).mpr ⟨i, hi, hih, hki, hsi, hvi⟩
              rw [h1] at hf; exact nomatch hf
    · rw [ite_eq_right h0]
      have hnz : t.hashes.getD idxNat 0 ≠ 0 := fun heq => h0 (beq_iff_eq.mpr heq)
      by_cases hhit : (t.hashes.getD idxNat 0 == h && keyEqArr (t.keys.getD idxNat (.role .nat)) k) = true
      · rw [ite_eq_left hhit]
        simp only [Bool.and_eq_true, beq_iff_eq] at hhit
        have hki : t.keys.getD idxNat (.role .nat) = k := keyEqArr_sound hhit.2
        have hkSome : t.findSlot? k = some (t.slots.getD idxNat 0, t.vals.getD idxNat HConstInfo.dummy) :=
          (KeyTable.findSlot?_eq_some_iff hinv k _ _).mpr ⟨idxNat, hidxLt, hnz, hki, rfl, rfl⟩
        rcases t with ⟨hs, ss, ks, vs, ln, cp, mk⟩
        dsimp only at hinv hroom hcap hpos hltU hhomeLt idxNat hidxLt hidxU hnz hki hkSome ⊢
        have horS : slot ||| (0 : UInt32) = slot := by
          apply u32_eq_of_toNat_eq; simp [UInt32.toNat_or]
        have hinv' : (KeyTable.mk hs (ss.setIfInBounds idxNat (slot ||| 0)) ks
            (vs.setIfInBounds idxNat v) ln cp mk).Inv := {
          capPow2 := hinv.capPow2
          maskEq := hinv.maskEq
          szH := hinv.szH
          szS := by rw [Array.size_setIfInBounds]; exact hinv.szS
          szK := hinv.szK
          szV := by rw [Array.size_setIfInBounds]; exact hinv.szV
          lenEq := hinv.lenEq
          lenLt := hinv.lenLt
          hashOk := hinv.hashOk
          nodupKeys := hinv.nodupKeys
          probeChain := hinv.probeChain
        }
        refine ⟨hinv', rfl, Nat.le_succ _, (fun hn => by rw [hkSome] at hn; exact nomatch hn),
          (fun _ => rfl), ?_, ?_⟩
        · exact (KeyTable.findSlot?_eq_some_iff hinv' k slot v).mpr
            ⟨idxNat, hidxLt, hnz, hki,
             by rw [array_getD_setIfInBounds_eq ss (hinv.szS ▸ hidxLt), horS],
             by rw [array_getD_setIfInBounds_eq vs (hinv.szV ▸ hidxLt)]⟩
        · intro k' hne'
          cases h1 : (KeyTable.mk hs ss ks vs ln cp mk).findSlot? k' with
          | some p =>
            obtain ⟨i, hi, hih, hki', hsi, hvi⟩ := (KeyTable.findSlot?_eq_some_iff hinv k' p.1 p.2).mp h1
            have hine : i ≠ idxNat := fun hEq => hne' (hki' ▸ hEq ▸ hki)
            exact (KeyTable.findSlot?_eq_some_iff hinv' k' p.1 p.2).mpr
              ⟨i, hi, hih, hki',
               by rw [array_getD_setIfInBounds_ne ss hine]; exact hsi,
               by rw [array_getD_setIfInBounds_ne vs hine]; exact hvi⟩
          | none =>
            cases h2 : (KeyTable.mk hs (ss.setIfInBounds idxNat (slot ||| 0)) ks
                (vs.setIfInBounds idxNat v) ln cp mk).findSlot? k' with
            | none => rfl
            | some p =>
              obtain ⟨i, hi, hih, hki', hsi, hvi⟩ := (KeyTable.findSlot?_eq_some_iff hinv' k' p.1 p.2).mp h2
              have hine : i ≠ idxNat := fun hEq => hne' (hki' ▸ hEq ▸ hki)
              rw [array_getD_setIfInBounds_ne ss hine] at hsi
              rw [array_getD_setIfInBounds_ne vs hine] at hvi
              have hf := (KeyTable.findSlot?_eq_some_iff hinv k' p.1 p.2).mpr ⟨i, hi, hih, hki', hsi, hvi⟩
              rw [h1] at hf; exact nomatch hf
      · rw [ite_eq_right hhit]
        have hneK : t.keys.getD idxNat (.role .nat) ≠ k := by
          intro hki
          have h1 : t.hashes.getD idxNat 0 = h := by rw [hinv.hashOk idxNat hidxLt hnz, hki]
          exact hhit (by rw [h1, hki, beq_self_eq_true, keyEqArr_refl]; rfl)
        have hjgt : off < j := by
          by_cases hlt' : off < j
          · exact hlt'
          · exfalso
            have hjeq : j = off := by omega
            subst hjeq
            rcases hjok with h0j | hkj
            · exact hnz h0j
            · exact hneK hkj
        have hnextEq : ((UInt32.ofNat idxNat + (1 : UInt32)) &&& t.mask) =
            UInt32.ofNat ((home + (off + 1)) % t.cap.toNat) := by
          apply u32_eq_of_toNat_eq
          rw [u32_next_probe hcap h31 hinv.maskEq (by rw [hidxU]; exact hidxLt), hidxU,
              u32_toNat_ofNat_of_lt (Nat.lt_trans (Nat.mod_lt _ hpos) hltU)]
          change ((home + off) % t.cap.toNat + 1) % t.cap.toNat = _
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [hnextEq]
        exact ih (off + 1) (by omega)
          (fun s hs => by
            by_cases hlt' : s < off
            · exact hprev s hlt'
            · have hseq : s = off := by omega
              subst hseq; exact ⟨hnz, hneK⟩)
          ⟨j, by omega, hjlt, by omega, hjok⟩

private theorem KeyTable.probeInsert_from_home {md : Mode} {t : KeyTable md} (hinv : t.Inv)
    (hroom : t.len.toNat + 1 < t.cap.toNat) (k : Key md) (slot : UInt32) (v : HConstInfo md) :
    let h := hNonZeroHash32 (hHashKey k)
    let t' := KeyTable.probeInsertLoop t h k slot v t.cap.toNat (h &&& t.mask)
    t'.Inv ∧
    t'.cap = t.cap ∧
    t'.len.toNat ≤ t.len.toNat + 1 ∧
    (t.findSlot? k = none → t'.len.toNat = t.len.toNat + 1) ∧
    (t.findSlot? k ≠ none → t'.len.toNat = t.len.toNat) ∧
    t'.findSlot? k = some (slot, v) ∧
    ∀ k', k' ≠ k → t'.findSlot? k' = t.findSlot? k' := by
  intro h
  dsimp only
  obtain ⟨m, hcap, _, h31⟩ := hinv.capPow2
  have hpos := hinv.cap_pos
  have hltU := hinv.cap_lt_u32
  have hhomeLt : (h &&& t.mask).toNat < t.cap.toNat := by
    rw [hinv.maskEq, u32_and_mask_eq_mod _ hcap h31]; exact Nat.mod_lt _ hpos
  obtain ⟨e, heLt, he0⟩ := countP_range_lt_exists_false (hinv.lenEq ▸ hinv.lenLt)
  have heEq : t.hashes.getD e 0 = 0 := by
    cases h0 : (t.hashes.getD e 0 == (0 : UInt32)) with
    | true => exact beq_iff_eq.mp h0
    | false =>
      have : (t.hashes.getD e 0 != (0 : UInt32)) = true := by unfold bne; rw [h0]; rfl
      rw [this] at he0; exact nomatch he0
  have hidx0 : (h &&& t.mask) =
      UInt32.ofNat (((h &&& t.mask).toNat + 0) % t.cap.toNat) := by
    apply u32_eq_of_toNat_eq
    rw [Nat.add_zero, Nat.mod_eq_of_lt hhomeLt, u32_toNat_ofNat_of_lt (Nat.lt_trans hhomeLt hltU)]
  rw [hidx0]
  exact KeyTable.probeInsertLoop_spec hinv hroom t.cap.toNat 0 hpos
    (fun s hs => by omega)
    ⟨(e + t.cap.toNat - (h &&& t.mask).toNat) % t.cap.toNat,
      Nat.zero_le _, Nat.mod_lt _ hpos, by rw [Nat.sub_zero]; exact Nat.mod_lt _ hpos,
      Or.inl (by rw [probe_dist_add_mod hpos hhomeLt heLt]; exact heEq)⟩

private theorem KeyTable.rehashLoop_spec {md : Mode} {old : KeyTable md} (hold : old.Inv) :
    ∀ fuel i (dst : KeyTable md),
      i + fuel = old.cap.toNat →
      dst.Inv →
      dst.cap.toNat = old.cap.toNat * 2 →
      dst.len.toNat = (List.range i).countP (fun j => old.hashes.getD j 0 != 0) →
      (∀ k s v, dst.findSlot? k = some (s, v) ↔
        ∃ j < i, old.hashes.getD j 0 ≠ 0 ∧ old.keys.getD j (.role .nat) = k ∧
          old.slots.getD j 0 = s ∧ old.vals.getD j HConstInfo.dummy = v) →
      let dst' := KeyTable.rehashLoop old fuel i dst
      dst'.Inv ∧
      dst'.cap.toNat = old.cap.toNat * 2 ∧
      dst'.len.toNat = old.len.toNat ∧
      ∀ k, dst'.findSlot? k = old.findSlot? k := by
  intro fuel
  induction fuel with
  | zero =>
    intro i dst hsum hdst hcap2 hlen hiff
    have hi : i = old.cap.toNat := by omega
    subst hi
    unfold KeyTable.rehashLoop
    refine ⟨hdst, hcap2, by rw [hlen, hold.lenEq], fun k => ?_⟩
    cases h1 : old.findSlot? k with
    | some p =>
      exact (hiff k p.1 p.2).mpr ((KeyTable.findSlot?_eq_some_iff hold k p.1 p.2).mp h1)
    | none =>
      cases h2 : dst.findSlot? k with
      | none => rfl
      | some p =>
        have h3 := (KeyTable.findSlot?_eq_some_iff hold k p.1 p.2).mpr ((hiff k p.1 p.2).mp h2)
        rw [h1] at h3; exact nomatch h3
  | succ fuel ih =>
    intro i dst hsum hdst hcap2 hlen hiff
    unfold KeyTable.rehashLoop
    have hilt : i < old.cap.toNat := by omega
    rw [ite_eq_right (fun h => by have := Nat.le_of_ble_eq_true h; omega)]
    by_cases h0 : (old.hashes.getD i 0 == (0 : UInt32)) = true
    · rw [ite_eq_left h0]
      have hh0 : old.hashes.getD i 0 = 0 := beq_iff_eq.mp h0
      apply ih (i + 1) dst (by omega) hdst hcap2
      · rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, hh0]; simpa using hlen
      · intro k s v
        rw [hiff k s v]
        constructor
        · rintro ⟨j, hj, h1, h2, h3, h4⟩; exact ⟨j, by omega, h1, h2, h3, h4⟩
        · rintro ⟨j, hj, h1, h2, h3, h4⟩
          by_cases hje : j = i
          · subst hje; exact absurd hh0 h1
          · exact ⟨j, by omega, h1, h2, h3, h4⟩
    · rw [ite_eq_right h0]
      have hnz : old.hashes.getD i 0 ≠ 0 := fun heq => h0 (beq_iff_eq.mpr heq)
      have hsh : old.hashes.getD i 0 = hNonZeroHash32 (hHashKey (old.keys.getD i (.role .nat))) :=
        hold.hashOk i hilt hnz
      have hcntLe : (List.range i).countP (fun j => old.hashes.getD j 0 != 0) ≤ i :=
        Nat.le_trans (List.countP_le_length) (by simp)
      have hroom : dst.len.toNat + 1 < dst.cap.toNat := by
        have := hold.cap_pos; omega
      have hfresh : dst.findSlot? (old.keys.getD i (.role .nat)) = none := by
        cases hf : dst.findSlot? (old.keys.getD i (.role .nat)) with
        | none => rfl
        | some p =>
          obtain ⟨j, hj, hjnz, hjk, _, _⟩ := (hiff _ p.1 p.2).mp hf
          have := hold.nodupKeys j i (by omega) hilt hjnz hnz hjk
          omega
      have hpi := KeyTable.probeInsert_from_home hdst hroom (old.keys.getD i (.role .nat))
        (old.slots.getD i 0) (old.vals.getD i HConstInfo.dummy)
      rw [← hsh] at hpi
      obtain ⟨hdst', hcap', _, hlen', _, hhit', hother'⟩ := hpi
      apply ih (i + 1) _ (by omega) hdst' (by rw [hcap']; exact hcap2)
      · rw [hlen' hfresh, hlen, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil,
            bne_iff_ne.mpr hnz]
        rfl
      · intro k s v
        by_cases hke : k = old.keys.getD i (.role .nat)
        · subst hke
          rw [hhit']
          constructor
          · intro heq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
            exact ⟨i, Nat.lt_succ_self i, hnz, rfl, rfl, rfl⟩
          · rintro ⟨j, hj, hjnz, hjk, hjs, hjv⟩
            have hji := hold.nodupKeys j i (by omega) hilt hjnz hnz hjk
            subst hji; rw [hjs, hjv]
        · rw [hother' k hke, hiff k s v]
          constructor
          · rintro ⟨j, hj, h1, h2, h3, h4⟩; exact ⟨j, by omega, h1, h2, h3, h4⟩
          · rintro ⟨j, hj, h1, h2, h3, h4⟩
            by_cases hje : j = i
            · subst hje; exact absurd h2.symm hke
            · exact ⟨j, by omega, h1, h2, h3, h4⟩

private theorem KeyTable.rehash_spec {md : Mode} {t : KeyTable md} (hinv : t.Inv)
    (hm30 : t.cap.toNat ≤ 2 ^ 30) :
    t.rehash.Inv ∧
    t.rehash.cap.toNat = t.cap.toNat * 2 ∧
    t.rehash.len.toNat = t.len.toNat ∧
    ∀ k, t.rehash.findSlot? k = t.findSlot? k := by
  unfold KeyTable.rehash
  obtain ⟨m, hcap, h4, _⟩ := hinv.capPow2
  have hmLe30 : m ≤ 30 := by
    by_cases h30 : m ≤ 30
    · exact h30
    · exfalso
      have hge : 2 ^ 31 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      have : 2 ^ 31 = 2147483648 := by decide
      have : 2 ^ 30 = 1073741824 := by decide
      omega
  have hpow2 : t.cap.toNat * 2 = 2 ^ (m + 1) := by rw [hcap, Nat.pow_succ]
  obtain ⟨hempInv, hempLen, hempCap⟩ := KeyTable.empty_inv (md := md) hpow2 (by omega)
  have hge16 : ¬ (t.cap.toNat * 2 < 16) := by
    have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h4
    have : 2 ^ 4 = 16 := by decide
    omega
  rw [ite_eq_right hge16] at hempCap
  exact KeyTable.rehashLoop_spec hinv t.cap.toNat 0 (KeyTable.empty (t.cap.toNat * 2))
    (Nat.zero_add _) hempInv hempCap (by rw [hempLen]; rfl)
    (fun k s v => by
      constructor
      · intro hf
        obtain ⟨i, hi, hnz, _, _, _⟩ := (KeyTable.findSlot?_eq_some_iff hempInv k s v).mp hf
        have := cfMkFillU32A_getD (if Nat.blt (t.cap.toNat * 2) 16 then 16 else t.cap.toNat * 2) 0 i
        exact absurd this hnz
      · rintro ⟨j, hj, _⟩; omega)

theorem KeyTable.insert_spec {md : Mode} {t : KeyTable md} (hinv : t.Inv)
    (hlim : t.len.toNat < 1073741823) (k : Key md) (slot : UInt32) (v : HConstInfo md) :
    (t.insert k slot v).Inv ∧
    (t.insert k slot v).len.toNat ≤ t.len.toNat + 1 ∧
    (t.insert k slot v).findSlot? k = some (slot, v) ∧
    ∀ k', k' ≠ k → (t.insert k slot v).findSlot? k' = t.findSlot? k' := by
  unfold KeyTable.insert
  by_cases hrh : Nat.ble (t.cap.toNat * 5) ((t.len.toNat + 1) * 10) = true
  · rw [ite_eq_left hrh]
    have hle := Nat.le_of_ble_eq_true hrh
    obtain ⟨m, hcap, _, _⟩ := hinv.capPow2
    have hcap30 : t.cap.toNat ≤ 2 ^ 30 := by
      have : 2 ^ 30 = 1073741824 := by decide
      have hcapLt231 : t.cap.toNat < 2 ^ 31 := by
        have h231 : 2 ^ 31 = 2147483648 := by decide
        omega
      by_cases h30 : t.cap.toNat ≤ 2 ^ 30
      · exact h30
      · exfalso
        have hge : 2 ^ 31 ≤ 2 ^ m := by
          have hm31 : 31 ≤ m := by
            by_cases h31 : 31 ≤ m
            · exact h31
            · exfalso
              have : 2 ^ m ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) (by omega)
              omega
          exact Nat.pow_le_pow_right (by omega) hm31
        omega
    obtain ⟨hrInv, hrCap, hrLen, hrFind⟩ := KeyTable.rehash_spec hinv hcap30
    have hroom : t.rehash.len.toNat + 1 < t.rehash.cap.toNat := by
      have := hinv.lenLt; have := hinv.cap_pos; omega
    obtain ⟨hi', _, hlen', _, _, hhit', hother'⟩ :=
      KeyTable.probeInsert_from_home hrInv hroom k slot v
    exact ⟨hi', hrLen ▸ hlen', hhit', fun k' hne => (hother' k' hne).trans (hrFind k')⟩
  · rw [ite_eq_right hrh]
    have hgt : (t.len.toNat + 1) * 10 < t.cap.toNat * 5 := by
      by_cases hlt' : (t.len.toNat + 1) * 10 < t.cap.toNat * 5
      · exact hlt'
      · exfalso; exact hrh (Nat.ble_eq_true_of_le (by omega))
    have hroom : t.len.toNat + 1 < t.cap.toNat := by omega
    obtain ⟨hi', _, hlen', _, _, hhit', hother'⟩ :=
      KeyTable.probeInsert_from_home hinv hroom k slot v
    exact ⟨hi', hlen', hhit', hother'⟩

theorem KeyTable.insert_overwrite_spec {md : Mode} {t : KeyTable md} (hinv : t.Inv)
    (hlim : t.len.toNat < 1073741823) {k : Key md} (hex : t.findSlot? k ≠ none)
    (slot : UInt32) (v : HConstInfo md) :
    (t.insert k slot v).Inv ∧
    (t.insert k slot v).len.toNat = t.len.toNat ∧
    (t.insert k slot v).findSlot? k = some (slot, v) ∧
    ∀ k', k' ≠ k → (t.insert k slot v).findSlot? k' = t.findSlot? k' := by
  unfold KeyTable.insert
  by_cases hrh : Nat.ble (t.cap.toNat * 5) ((t.len.toNat + 1) * 10) = true
  · rw [ite_eq_left hrh]
    have hle := Nat.le_of_ble_eq_true hrh
    obtain ⟨m, hcap, _, _⟩ := hinv.capPow2
    have hcap30 : t.cap.toNat ≤ 2 ^ 30 := by
      have : 2 ^ 30 = 1073741824 := by decide
      have hcapLt231 : t.cap.toNat < 2 ^ 31 := by
        have h231 : 2 ^ 31 = 2147483648 := by decide
        omega
      by_cases h30 : t.cap.toNat ≤ 2 ^ 30
      · exact h30
      · exfalso
        have hge : 2 ^ 31 ≤ 2 ^ m := by
          have hm31 : 31 ≤ m := by
            by_cases h31 : 31 ≤ m
            · exact h31
            · exfalso
              have : 2 ^ m ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) (by omega)
              omega
          exact Nat.pow_le_pow_right (by omega) hm31
        omega
    obtain ⟨hrInv, hrCap, hrLen, hrFind⟩ := KeyTable.rehash_spec hinv hcap30
    have hroom : t.rehash.len.toNat + 1 < t.rehash.cap.toNat := by
      have := hinv.lenLt; have := hinv.cap_pos; omega
    obtain ⟨hi', _, _, _, hlenEq, hhit', hother'⟩ :=
      KeyTable.probeInsert_from_home hrInv hroom k slot v
    exact ⟨hi', (hlenEq (by rw [hrFind k]; exact hex)).trans hrLen,
      hhit', fun k' hne => (hother' k' hne).trans (hrFind k')⟩
  · rw [ite_eq_right hrh]
    have hgt : (t.len.toNat + 1) * 10 < t.cap.toNat * 5 := by
      by_cases hlt' : (t.len.toNat + 1) * 10 < t.cap.toNat * 5
      · exact hlt'
      · exfalso; exact hrh (Nat.ble_eq_true_of_le (by omega))
    have hroom : t.len.toNat + 1 < t.cap.toNat := by omega
    obtain ⟨hi', _, _, _, hlenEq, hhit', hother'⟩ :=
      KeyTable.probeInsert_from_home hinv hroom k slot v
    exact ⟨hi', hlenEq hex, hhit', hother'⟩

/-! ### 1.2 `FinalHEnvInv`, `FinalHEnv.insertSlot`, `FinalHEnvAgree.of_caps`, and Slot Stepping -/

/-- Structural well-formedness of an immortal or sequential `FinalHEnv md`. -/
structure FinalHEnvInv {md : Mode} (ctx : FinalHEnv md) : Prop where
  rolesSize : ctx.roles.size = 128
  tableInv : ctx.table.Inv
  wf : ∀ k p, ctx.findSlot? k = some p → p.2.Wf
  pos : ∀ k p, ctx.findSlot? k = some p → 1 ≤ p.1.toNat
  unique : ∀ k₁ k₂ p₁ p₂, ctx.findSlot? k₁ = some p₁ → ctx.findSlot? k₂ = some p₂ →
    p₁.1 = p₂.1 → k₁ = k₂

private theorem nextPow2Loop_pow2 :
    ∀ fuel target cur m, cur = 2 ^ m → m + fuel ≤ 34 →
      ∃ m', FinalHEnv.nextPow2Loop fuel target cur = 2 ^ m' ∧ m ≤ m' ∧ m' ≤ m + fuel
  | 0, _, cur, m, hcur, _ => ⟨m, hcur, Nat.le_refl _, Nat.le_refl _⟩
  | fuel + 1, target, cur, m, hcur, hbd => by
    unfold FinalHEnv.nextPow2Loop
    by_cases hle : Nat.ble target cur = true
    · rw [ite_eq_left hle]; exact ⟨m, hcur, Nat.le_refl _, by omega⟩
    · rw [ite_eq_right hle]
      obtain ⟨m', hm', h1, h2⟩ :=
        nextPow2Loop_pow2 fuel target (cur * 2) (m + 1) (by rw [hcur, Nat.pow_succ]) (by omega)
      exact ⟨m', hm', by omega, by omega⟩

private theorem nextPow2Loop_le_31 {target : Nat} (ht : target ≤ 2147483648) :
    ∃ m, FinalHEnv.nextPow2Loop 26 target 256 = 2 ^ m ∧ 8 ≤ m ∧ m ≤ 31 := by
  have hgo : ∀ fuel cur m, cur = 2 ^ m → cur ≤ 2 ^ 31 → target ≤ 2 ^ 31 →
      ∃ m', FinalHEnv.nextPow2Loop fuel target cur = 2 ^ m' ∧ m ≤ m' ∧ m' ≤ 31 := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur m hcur hle _
      have hm31 : m ≤ 31 := by
        by_cases h31 : m ≤ 31
        · exact h31
        · exfalso
          have : 2 ^ 32 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          have : 2 ^ 31 < 2 ^ 32 := by decide
          omega
      exact ⟨m, hcur, Nat.le_refl _, hm31⟩
    | succ fuel ih =>
      intro cur m hcur hle ht'
      unfold FinalHEnv.nextPow2Loop
      by_cases hleC : Nat.ble target cur = true
      · rw [ite_eq_left hleC]
        have hm31 : m ≤ 31 := by
          by_cases h31 : m ≤ 31
          · exact h31
          · exfalso
            have : 2 ^ 32 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
            have : 2 ^ 31 < 2 ^ 32 := by decide
            omega
        exact ⟨m, hcur, Nat.le_refl _, hm31⟩
      · rw [ite_eq_right hleC]
        have hlt : cur < target := by
          by_cases hlt' : cur < target
          · exact hlt'
          · exfalso; exact hleC (Nat.ble_eq_true_of_le (by omega))
        have hcur2 : cur * 2 ≤ 2 ^ 31 := by
          have hm30 : m ≤ 30 := by
            by_cases h30 : m ≤ 30
            · exact h30
            · exfalso
              have : 2 ^ 31 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
              omega
          rw [hcur, ← Nat.pow_succ]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        obtain ⟨m', hm', h1, h2⟩ := ih (cur * 2) (m + 1) (by rw [hcur, Nat.pow_succ]) hcur2 ht'
        exact ⟨m', hm', by omega, h2⟩
  have h231 : 2 ^ 31 = 2147483648 := by decide
  exact hgo 26 256 8 (by decide) (by decide) (by omega)

theorem FinalHEnv.empty_inv {md : Mode} {capHint m : Nat} (hpow : capHint = 2 ^ m) (hm : m ≤ 31)
    (natOps : Bool) :
    FinalHEnvInv (FinalHEnv.empty (md := md) capHint natOps) ∧
    (FinalHEnv.empty (md := md) capHint natOps).table.len.toNat = 0 ∧
    ∀ k, (FinalHEnv.empty (md := md) capHint natOps).findSlot? k = none := by
  obtain ⟨htInv, htLen, _⟩ := KeyTable.empty_inv (md := md) hpow hm
  have hnone : ∀ k, (FinalHEnv.empty (md := md) capHint natOps).findSlot? k = none := by
    intro k
    cases k with
    | role r =>
      unfold FinalHEnv.findSlot? FinalHEnv.empty; dsimp only
      exact cfMkFillOptRoleLoop_getD none 128 _ (fun j => array_getD_of_ge _ (by simp) none) r.toIdx
    | id _ | aux _ _ =>
      unfold FinalHEnv.findSlot? FinalHEnv.empty; dsimp only
      cases hf : (KeyTable.empty (md := md) capHint).findSlot? _ with
      | none => rfl
      | some p =>
        obtain ⟨i, _, hnz, _, _, _⟩ := (KeyTable.findSlot?_eq_some_iff htInv _ p.1 p.2).mp hf
        exact absurd (cfMkFillU32A_getD _ 0 i) hnz
  refine ⟨{
    rolesSize := by unfold FinalHEnv.empty; dsimp only; rw [cfMkFillOptRoleLoop_size]; simp
    tableInv := htInv
    wf := fun k p h => by rw [hnone k] at h; exact nomatch h
    pos := fun k p h => by rw [hnone k] at h; exact nomatch h
    unique := fun k₁ _ p₁ _ h => by rw [hnone k₁] at h; exact nomatch h
  }, htLen, hnone⟩

theorem FinalHEnv.find?_eq {md : Mode} (ctx : FinalHEnv md) (k : Key md) :
    ctx.find? k = (ctx.findSlot? k).map Prod.snd := by
  cases k with
  | role r =>
    unfold FinalHEnv.find? FinalHEnv.findSlot?; dsimp only
    cases ctx.roles.getD r.toIdx none <;> rfl
  | id _ | aux _ _ =>
    unfold FinalHEnv.find? FinalHEnv.findSlot?; dsimp only
    exact KeyTable.find?_eq ctx.table _

theorem FinalHEnv.hasAt_eq {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (k : Key md) :
    ctx.hasAt limit k = (ctx.indexedFind? limit k).isSome := by
  unfold FinalHEnv.hasAt FinalHEnv.indexedFind? FinalHEnv.findSlot?
  cases k with
  | role r =>
    dsimp only
    cases ctx.roles.getD r.toIdx none with
    | none => rfl
    | some p => dsimp only; cases Nat.ble p.1.toNat limit <;> rfl
  | id _ | aux _ _ =>
    dsimp only
    rw [KeyTable.hasWithin_eq]
    cases ctx.table.findSlot? _ with
    | none => rfl
    | some p => dsimp only; cases Nat.ble p.1.toNat limit <;> rfl

theorem FinalHEnv.refreshCaps_findSlot? {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (k : Key md) :
    (ctx.refreshCaps limit).findSlot? k = ctx.findSlot? k := by
  unfold FinalHEnv.refreshCaps; dsimp only
  split
  · rfl
  · split <;> rfl

theorem FinalHEnv.refreshCaps_roles {md : Mode} (ctx : FinalHEnv md) (limit : Nat) :
    (ctx.refreshCaps limit).roles = ctx.roles := by
  unfold FinalHEnv.refreshCaps; dsimp only
  split
  · rfl
  · split <;> rfl

theorem FinalHEnv.refreshCaps_table {md : Mode} (ctx : FinalHEnv md) (limit : Nat) :
    (ctx.refreshCaps limit).table = ctx.table := by
  unfold FinalHEnv.refreshCaps; dsimp only
  split
  · rfl
  · split <;> rfl

theorem FinalHEnv.refreshCaps_natOps {md : Mode} (ctx : FinalHEnv md) (limit : Nat) :
    (ctx.refreshCaps limit).natOps = ctx.natOps := by
  unfold FinalHEnv.refreshCaps; dsimp only
  split
  · rfl
  · split <;> rfl

theorem FinalHEnv.refreshCaps_inv {md : Mode} {ctx : FinalHEnv md} (hinv : FinalHEnvInv ctx)
    (limit : Nat) : FinalHEnvInv (ctx.refreshCaps limit) where
  rolesSize := by rw [FinalHEnv.refreshCaps_roles]; exact hinv.rolesSize
  tableInv := by rw [FinalHEnv.refreshCaps_table]; exact hinv.tableInv
  wf := fun k p h => hinv.wf k p (by rw [FinalHEnv.refreshCaps_findSlot?] at h; exact h)
  pos := fun k p h => hinv.pos k p (by rw [FinalHEnv.refreshCaps_findSlot?] at h; exact h)
  unique := fun k₁ k₂ p₁ p₂ h1 h2 hs =>
    hinv.unique k₁ k₂ p₁ p₂ (by rw [FinalHEnv.refreshCaps_findSlot?] at h1; exact h1)
      (by rw [FinalHEnv.refreshCaps_findSlot?] at h2; exact h2) hs

theorem FinalHEnv.insertSlot_spec {md : Mode} {ctx : FinalHEnv md} (hinv : FinalHEnvInv ctx)
    (hlim : ctx.table.len.toNat < 1073741823)
    {slot : Nat} (hsPos : 1 ≤ slot) (hsLt : slot < 2 ^ 32)
    (hsFresh : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≠ slot)
    {hci : HConstInfo md} (hwf : hci.Wf) :
    let ctx' := ctx.insertSlot (UInt32.ofNat slot) hci
    FinalHEnvInv ctx' ∧
    ctx'.natOps = ctx.natOps ∧
    ctx'.hasNat = ctx.hasNat ∧ ctx'.hasStr = ctx.hasStr ∧ ctx'.hasPUnit = ctx.hasPUnit ∧
    ctx'.table.len.toNat ≤ ctx.table.len.toNat + 1 ∧
    ctx'.findSlot? hci.name = some (UInt32.ofNat slot, hci) ∧
    ∀ k', k' ≠ hci.name → ctx'.findSlot? k' = ctx.findSlot? k' := by
  have hslotNat : (UInt32.ofNat slot).toNat = slot := u32_toNat_ofNat_of_lt hsLt
  rcases ctx with ⟨rs, tbl, hN, hS, hP, nO⟩
  have hrSz : rs.size = 128 := hinv.rolesSize
  have htInv : tbl.Inv := hinv.tableInv
  unfold FinalHEnv.insertSlot
  cases hk : hci.name with
  | role r =>
    dsimp only
    have hfindSelf : (FinalHEnv.mk (rs.setIfInBounds r.toIdx (some (UInt32.ofNat slot, hci)))
        tbl hN hS hP nO).findSlot? (.role r) = some (UInt32.ofNat slot, hci) := by
      unfold FinalHEnv.findSlot?; dsimp only
      rw [array_getD_setIfInBounds_eq rs (hrSz ▸ r.toIdx_lt)]
    have hfindOther : ∀ k', k' ≠ .role r →
        (FinalHEnv.mk (rs.setIfInBounds r.toIdx (some (UInt32.ofNat slot, hci)))
          tbl hN hS hP nO).findSlot? k' = (FinalHEnv.mk rs tbl hN hS hP nO).findSlot? k' := by
      intro k' hne
      cases k' with
      | role r' =>
        unfold FinalHEnv.findSlot?; dsimp only
        have hidxNe : r'.toIdx ≠ r.toIdx := fun h => hne (congrArg Key.role (Role.toIdx_inj h))
        rw [array_getD_setIfInBounds_ne rs hidxNe]
      | id _ | aux _ _ => rfl
    refine ⟨{
      rolesSize := by rw [Array.size_setIfInBounds]; exact hrSz
      tableInv := htInv
      wf := fun k p hp => by
        by_cases heq : k = .role r
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; exact hwf
        · rw [hfindOther k heq] at hp; exact hinv.wf k p hp
      pos := fun k p hp => by
        by_cases heq : k = .role r
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; rw [hslotNat]; exact hsPos
        · rw [hfindOther k heq] at hp; exact hinv.pos k p hp
      unique := fun k₁ k₂ p₁ p₂ h1 h2 hs => by
        by_cases he1 : k₁ = .role r
        · subst he1; rw [hfindSelf] at h1; obtain rfl := Option.some.inj h1
          by_cases he2 : k₂ = .role r
          · exact he2.symm
          · rw [hfindOther k₂ he2] at h2
            exact absurd (by rw [← hs, hslotNat]) (hsFresh k₂ p₂ h2)
        · rw [hfindOther k₁ he1] at h1
          by_cases he2 : k₂ = .role r
          · subst he2; rw [hfindSelf] at h2; obtain rfl := Option.some.inj h2
            exact absurd (by rw [hs, hslotNat]) (hsFresh k₁ p₁ h1)
          · rw [hfindOther k₂ he2] at h2; exact hinv.unique k₁ k₂ p₁ p₂ h1 h2 hs
    }, rfl, rfl, rfl, rfl, Nat.le_succ _, hfindSelf, hfindOther⟩
  | id a =>
    dsimp only
    obtain ⟨htInv', htLen', hhit, hother⟩ :=
      KeyTable.insert_spec htInv hlim (.id a) (UInt32.ofNat slot) hci
    have hfindSelf : (FinalHEnv.mk rs (tbl.insert (.id a) (UInt32.ofNat slot) hci)
        hN hS hP nO).findSlot? (.id a) = some (UInt32.ofNat slot, hci) := by
      unfold FinalHEnv.findSlot?; dsimp only; exact hhit
    have hfindOther : ∀ k', k' ≠ .id a →
        (FinalHEnv.mk rs (tbl.insert (.id a) (UInt32.ofNat slot) hci)
          hN hS hP nO).findSlot? k' = (FinalHEnv.mk rs tbl hN hS hP nO).findSlot? k' := by
      intro k' hne
      cases k' with
      | role _ => rfl
      | id _ | aux _ _ =>
        unfold FinalHEnv.findSlot?; dsimp only; exact hother _ hne
    refine ⟨{
      rolesSize := hrSz
      tableInv := htInv'
      wf := fun k p hp => by
        by_cases heq : k = .id a
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; exact hwf
        · rw [hfindOther k heq] at hp; exact hinv.wf k p hp
      pos := fun k p hp => by
        by_cases heq : k = .id a
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; rw [hslotNat]; exact hsPos
        · rw [hfindOther k heq] at hp; exact hinv.pos k p hp
      unique := fun k₁ k₂ p₁ p₂ h1 h2 hs => by
        by_cases he1 : k₁ = .id a
        · subst he1; rw [hfindSelf] at h1; obtain rfl := Option.some.inj h1
          by_cases he2 : k₂ = .id a
          · exact he2.symm
          · rw [hfindOther k₂ he2] at h2
            exact absurd (by rw [← hs, hslotNat]) (hsFresh k₂ p₂ h2)
        · rw [hfindOther k₁ he1] at h1
          by_cases he2 : k₂ = .id a
          · subst he2; rw [hfindSelf] at h2; obtain rfl := Option.some.inj h2
            exact absurd (by rw [hs, hslotNat]) (hsFresh k₁ p₁ h1)
          · rw [hfindOther k₂ he2] at h2; exact hinv.unique k₁ k₂ p₁ p₂ h1 h2 hs
    }, rfl, rfl, rfl, rfl, htLen', hfindSelf, hfindOther⟩
  | aux b t =>
    dsimp only
    obtain ⟨htInv', htLen', hhit, hother⟩ :=
      KeyTable.insert_spec htInv hlim (.aux b t) (UInt32.ofNat slot) hci
    have hfindSelf : (FinalHEnv.mk rs (tbl.insert (.aux b t) (UInt32.ofNat slot) hci)
        hN hS hP nO).findSlot? (.aux b t) = some (UInt32.ofNat slot, hci) := by
      unfold FinalHEnv.findSlot?; dsimp only; exact hhit
    have hfindOther : ∀ k', k' ≠ .aux b t →
        (FinalHEnv.mk rs (tbl.insert (.aux b t) (UInt32.ofNat slot) hci)
          hN hS hP nO).findSlot? k' = (FinalHEnv.mk rs tbl hN hS hP nO).findSlot? k' := by
      intro k' hne
      cases k' with
      | role _ => rfl
      | id _ | aux _ _ =>
        unfold FinalHEnv.findSlot?; dsimp only; exact hother _ hne
    refine ⟨{
      rolesSize := hrSz
      tableInv := htInv'
      wf := fun k p hp => by
        by_cases heq : k = .aux b t
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; exact hwf
        · rw [hfindOther k heq] at hp; exact hinv.wf k p hp
      pos := fun k p hp => by
        by_cases heq : k = .aux b t
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; rw [hslotNat]; exact hsPos
        · rw [hfindOther k heq] at hp; exact hinv.pos k p hp
      unique := fun k₁ k₂ p₁ p₂ h1 h2 hs => by
        by_cases he1 : k₁ = .aux b t
        · subst he1; rw [hfindSelf] at h1; obtain rfl := Option.some.inj h1
          by_cases he2 : k₂ = .aux b t
          · exact he2.symm
          · rw [hfindOther k₂ he2] at h2
            exact absurd (by rw [← hs, hslotNat]) (hsFresh k₂ p₂ h2)
        · rw [hfindOther k₁ he1] at h1
          by_cases he2 : k₂ = .aux b t
          · subst he2; rw [hfindSelf] at h2; obtain rfl := Option.some.inj h2
            exact absurd (by rw [hs, hslotNat]) (hsFresh k₁ p₁ h1)
          · rw [hfindOther k₂ he2] at h2; exact hinv.unique k₁ k₂ p₁ p₂ h1 h2 hs
    }, rfl, rfl, rfl, rfl, htLen', hfindSelf, hfindOther⟩

theorem FinalHEnv.insertSlot_overwrite_spec {md : Mode} {ctx : FinalHEnv md} (hinv : FinalHEnvInv ctx)
    (hlim : ctx.table.len.toNat < 1073741823)
    {slot : Nat} (hsPos : 1 ≤ slot) (hsLt : slot < 2 ^ 32)
    {hci : HConstInfo md}
    (hex : ∃ v₀, ctx.findSlot? hci.name = some (UInt32.ofNat slot, v₀))
    (hwf : hci.Wf) :
    let ctx' := ctx.insertSlot (UInt32.ofNat slot) hci
    FinalHEnvInv ctx' ∧
    ctx'.natOps = ctx.natOps ∧
    ctx'.hasNat = ctx.hasNat ∧ ctx'.hasStr = ctx.hasStr ∧ ctx'.hasPUnit = ctx.hasPUnit ∧
    ctx'.table.len.toNat = ctx.table.len.toNat ∧
    ctx'.findSlot? hci.name = some (UInt32.ofNat slot, hci) ∧
    ∀ k', k' ≠ hci.name → ctx'.findSlot? k' = ctx.findSlot? k' := by
  have hslotNat : (UInt32.ofNat slot).toNat = slot := u32_toNat_ofNat_of_lt hsLt
  obtain ⟨v₀, hv₀⟩ := hex
  have hsOther : ∀ k' p', k' ≠ hci.name → ctx.findSlot? k' = some p' → p'.1 ≠ UInt32.ofNat slot :=
    fun k' p' hne hp hs => hne (hinv.unique k' hci.name p' (UInt32.ofNat slot, v₀) hp hv₀ hs)
  rcases ctx with ⟨rs, tbl, hN, hS, hP, nO⟩
  have hrSz : rs.size = 128 := hinv.rolesSize
  have htInv : tbl.Inv := hinv.tableInv
  unfold FinalHEnv.insertSlot
  cases hk : hci.name with
  | role r =>
    dsimp only
    have hfindSelf : (FinalHEnv.mk (rs.setIfInBounds r.toIdx (some (UInt32.ofNat slot, hci)))
        tbl hN hS hP nO).findSlot? (.role r) = some (UInt32.ofNat slot, hci) := by
      unfold FinalHEnv.findSlot?; dsimp only
      rw [array_getD_setIfInBounds_eq rs (hrSz ▸ r.toIdx_lt)]
    have hfindOther : ∀ k', k' ≠ .role r →
        (FinalHEnv.mk (rs.setIfInBounds r.toIdx (some (UInt32.ofNat slot, hci)))
          tbl hN hS hP nO).findSlot? k' = (FinalHEnv.mk rs tbl hN hS hP nO).findSlot? k' := by
      intro k' hne
      cases k' with
      | role r' =>
        unfold FinalHEnv.findSlot?; dsimp only
        have hidxNe : r'.toIdx ≠ r.toIdx := fun h => hne (congrArg Key.role (Role.toIdx_inj h))
        rw [array_getD_setIfInBounds_ne rs hidxNe]
      | id _ | aux _ _ => rfl
    refine ⟨{
      rolesSize := by rw [Array.size_setIfInBounds]; exact hrSz
      tableInv := htInv
      wf := fun k p hp => by
        by_cases heq : k = .role r
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; exact hwf
        · rw [hfindOther k heq] at hp; exact hinv.wf k p hp
      pos := fun k p hp => by
        by_cases heq : k = .role r
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; rw [hslotNat]; exact hsPos
        · rw [hfindOther k heq] at hp; exact hinv.pos k p hp
      unique := fun k₁ k₂ p₁ p₂ h1 h2 hs => by
        by_cases he1 : k₁ = .role r
        · subst he1; rw [hfindSelf] at h1; obtain rfl := Option.some.inj h1
          by_cases he2 : k₂ = .role r
          · exact he2.symm
          · rw [hfindOther k₂ he2] at h2
            exact absurd hs.symm (hsOther k₂ p₂ (hk ▸ he2) h2)
        · rw [hfindOther k₁ he1] at h1
          by_cases he2 : k₂ = .role r
          · subst he2; rw [hfindSelf] at h2; obtain rfl := Option.some.inj h2
            exact absurd hs (hsOther k₁ p₁ (hk ▸ he1) h1)
          · rw [hfindOther k₂ he2] at h2; exact hinv.unique k₁ k₂ p₁ p₂ h1 h2 hs
    }, rfl, rfl, rfl, rfl, rfl, hfindSelf, hfindOther⟩
  | id a =>
    dsimp only
    have htblEx : tbl.findSlot? (.id a) ≠ none := by
      rw [hk] at hv₀; unfold FinalHEnv.findSlot? at hv₀; dsimp only at hv₀; rw [hv₀]; exact fun h => nomatch h
    obtain ⟨htInv', htLen', hhit, hother⟩ :=
      KeyTable.insert_overwrite_spec htInv hlim htblEx (UInt32.ofNat slot) hci
    have hfindSelf : (FinalHEnv.mk rs (tbl.insert (.id a) (UInt32.ofNat slot) hci)
        hN hS hP nO).findSlot? (.id a) = some (UInt32.ofNat slot, hci) := by
      unfold FinalHEnv.findSlot?; dsimp only; exact hhit
    have hfindOther : ∀ k', k' ≠ .id a →
        (FinalHEnv.mk rs (tbl.insert (.id a) (UInt32.ofNat slot) hci)
          hN hS hP nO).findSlot? k' = (FinalHEnv.mk rs tbl hN hS hP nO).findSlot? k' := by
      intro k' hne
      cases k' with
      | role _ => rfl
      | id _ | aux _ _ =>
        unfold FinalHEnv.findSlot?; dsimp only; exact hother _ hne
    refine ⟨{
      rolesSize := hrSz
      tableInv := htInv'
      wf := fun k p hp => by
        by_cases heq : k = .id a
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; exact hwf
        · rw [hfindOther k heq] at hp; exact hinv.wf k p hp
      pos := fun k p hp => by
        by_cases heq : k = .id a
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; rw [hslotNat]; exact hsPos
        · rw [hfindOther k heq] at hp; exact hinv.pos k p hp
      unique := fun k₁ k₂ p₁ p₂ h1 h2 hs => by
        by_cases he1 : k₁ = .id a
        · subst he1; rw [hfindSelf] at h1; obtain rfl := Option.some.inj h1
          by_cases he2 : k₂ = .id a
          · exact he2.symm
          · rw [hfindOther k₂ he2] at h2
            exact absurd hs.symm (hsOther k₂ p₂ (hk ▸ he2) h2)
        · rw [hfindOther k₁ he1] at h1
          by_cases he2 : k₂ = .id a
          · subst he2; rw [hfindSelf] at h2; obtain rfl := Option.some.inj h2
            exact absurd hs (hsOther k₁ p₁ (hk ▸ he1) h1)
          · rw [hfindOther k₂ he2] at h2; exact hinv.unique k₁ k₂ p₁ p₂ h1 h2 hs
    }, rfl, rfl, rfl, rfl, htLen', hfindSelf, hfindOther⟩
  | aux b t =>
    dsimp only
    have htblEx : tbl.findSlot? (.aux b t) ≠ none := by
      rw [hk] at hv₀; unfold FinalHEnv.findSlot? at hv₀; dsimp only at hv₀; rw [hv₀]; exact fun h => nomatch h
    obtain ⟨htInv', htLen', hhit, hother⟩ :=
      KeyTable.insert_overwrite_spec htInv hlim htblEx (UInt32.ofNat slot) hci
    have hfindSelf : (FinalHEnv.mk rs (tbl.insert (.aux b t) (UInt32.ofNat slot) hci)
        hN hS hP nO).findSlot? (.aux b t) = some (UInt32.ofNat slot, hci) := by
      unfold FinalHEnv.findSlot?; dsimp only; exact hhit
    have hfindOther : ∀ k', k' ≠ .aux b t →
        (FinalHEnv.mk rs (tbl.insert (.aux b t) (UInt32.ofNat slot) hci)
          hN hS hP nO).findSlot? k' = (FinalHEnv.mk rs tbl hN hS hP nO).findSlot? k' := by
      intro k' hne
      cases k' with
      | role _ => rfl
      | id _ | aux _ _ =>
        unfold FinalHEnv.findSlot?; dsimp only; exact hother _ hne
    refine ⟨{
      rolesSize := hrSz
      tableInv := htInv'
      wf := fun k p hp => by
        by_cases heq : k = .aux b t
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; exact hwf
        · rw [hfindOther k heq] at hp; exact hinv.wf k p hp
      pos := fun k p hp => by
        by_cases heq : k = .aux b t
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; rw [hslotNat]; exact hsPos
        · rw [hfindOther k heq] at hp; exact hinv.pos k p hp
      unique := fun k₁ k₂ p₁ p₂ h1 h2 hs => by
        by_cases he1 : k₁ = .aux b t
        · subst he1; rw [hfindSelf] at h1; obtain rfl := Option.some.inj h1
          by_cases he2 : k₂ = .aux b t
          · exact he2.symm
          · rw [hfindOther k₂ he2] at h2
            exact absurd hs.symm (hsOther k₂ p₂ (hk ▸ he2) h2)
        · rw [hfindOther k₁ he1] at h1
          by_cases he2 : k₂ = .aux b t
          · subst he2; rw [hfindSelf] at h2; obtain rfl := Option.some.inj h2
            exact absurd hs (hsOther k₁ p₁ (hk ▸ he1) h1)
          · rw [hfindOther k₂ he2] at h2; exact hinv.unique k₁ k₂ p₁ p₂ h1 h2 hs
    }, rfl, rfl, rfl, rfl, htLen', hfindSelf, hfindOther⟩

theorem HNoLateAux.of_bound {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    (hbd : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit) : HNoLateAux ctx limit :=
  fun _ _ => ⟨fun p hp => hbd _ p hp, fun _ p hp => hbd _ p hp⟩

private theorem hProjTable_toProjTableLoop_eq {md : Mode} (src : Array (HExpr md)) :
    ∀ fuel i (acc : Array (Expr md)),
      i + fuel = src.size → acc.size = i →
      (∀ j < i, acc.getD j (.bvar 0) = (src.getD j HExpr.dummy).toExpr) →
      HProjTable.toProjTableLoop src fuel i acc = src.map HExpr.toExpr
  | 0, i, acc, hsum, hsz, heq => by
    have hi : i = src.size := by omega
    subst hi
    unfold HProjTable.toProjTableLoop
    apply Array.ext
    · simp [hsz]
    · intro j hj1 hj2
      have hjLt : j < src.size := by simp at hj2; exact hj2
      have h0 := heq j hjLt
      rw [array_getD_eq_getElem acc (hsz ▸ hjLt), array_getD_eq_getElem src hjLt] at h0
      rw [Array.getElem_map]; exact h0
  | fuel + 1, i, acc, hsum, hsz, heq => by
    unfold HProjTable.toProjTableLoop
    rw [ite_eq_right (fun h => by have := Nat.le_of_ble_eq_true h; omega)]
    apply hProjTable_toProjTableLoop_eq src fuel (i + 1) (acc.push (src.getD i HExpr.dummy).toExpr)
      (by omega) (by simp [hsz])
    intro j hj
    by_cases hlt : j < i
    · have hlt' : j < acc.size := by omega
      have hlt1 : j < (acc.push (src.getD i HExpr.dummy).toExpr).size := by rw [Array.size_push]; omega
      rw [array_getD_eq_getElem _ hlt1, Array.getElem_push_lt hlt', ← array_getD_eq_getElem acc hlt' (.bvar 0)]
      exact heq j hlt
    · have hje : j = i := by omega
      subst hje; subst hsz
      have hlt1 : acc.size < (acc.push (src.getD acc.size HExpr.dummy).toExpr).size := by
        rw [Array.size_push]; exact Nat.lt_succ_self _
      rw [array_getD_eq_getElem _ hlt1, Array.getElem_push_eq]

private theorem hProjTable_toProjTable_bodies_eq {md : Mode} (tbl : HProjTable md) :
    tbl.toProjTable.bodies = tbl.bodies.map HExpr.toExpr := by
  unfold HProjTable.toProjTable; dsimp only
  exact hProjTable_toProjTableLoop_eq tbl.bodies tbl.bodies.size 0 _
    (Nat.zero_add _) (by simp) (fun _ h => by omega)

theorem FinalHEnvAgree.of_caps {md : Mode} {env : Env md} {ctx : FinalHEnv md} {limit : Nat}
    (hag : HEnvAgree ctx limit env) (hnla : HNoLateAux ctx limit)
    (hcaps : FinalHCapsMatch ctx env) : FinalHEnvAgree env ctx where
  find_of_isSome := fun {k} his => by
    have h1 := hag.1 k
    cases hif : ctx.indexedFind? limit k with
    | none => rw [hif] at h1; rw [← h1] at his; exact nomatch his
    | some hci =>
      rw [hif] at h1
      unfold FinalHEnv.indexedFind? at hif
      cases hfs : ctx.findSlot? k with
      | none => rw [hfs] at hif; exact nomatch hif
      | some p =>
        rw [hfs] at hif; dsimp only at hif
        by_cases hle : Nat.ble p.1.toNat limit = true
        · rw [ite_eq_left hle] at hif; obtain rfl := Option.some.inj hif
          have hcf : ctx.find? k = some p.2 := by rw [FinalHEnv.find?_eq, hfs]; rfl
          refine ⟨p.2, hcf, hag.2 k p.2 hcf, ?_⟩
          rw [← h1]; rfl
        · rw [ite_eq_right hle] at hif; exact nomatch hif
  find_wf := fun {k hci} _ h => hag.2 k hci h
  findProj_of_isSome := fun {T} i his => by
    have hisT : (ctx.indexedFind? limit T).isSome = true := by
      have h1 := hag.1 T
      cases hif : ctx.indexedFind? limit T with
      | none => rw [hif] at h1; rw [← h1] at his; exact nomatch his
      | some _ => rfl
    have hptEq : ctx.find? (projTableName T) = ctx.indexedFind? limit (projTableName T) := by
      rw [FinalHEnv.find?_eq]; unfold FinalHEnv.indexedFind?
      cases hfs : ctx.findSlot? (projTableName T) with
      | none => rfl
      | some p =>
        dsimp only
        have hle := (hnla T hisT).1 p hfs
        rw [ite_eq_left (Nat.ble_eq_true_of_le hle)]; rfl
    unfold FinalHEnv.findProj? Env.findProj?
    rw [hptEq, ← hag.1 (projTableName T)]
    cases ctx.indexedFind? limit (projTableName T) with
    | none => rfl
    | some hci =>
      cases hci with
      | projInfo tbl =>
        dsimp only [Option.map_some, HConstInfo.toConstInfo]
        rw [HProjTable.entry?_toProjEntry]
        unfold ProjTable.entry
        have hnumEq : tbl.toProjTable.numFields = tbl.numFields := rfl
        have hbodEq : tbl.toProjTable.bodies = tbl.bodies.map HExpr.toExpr := hProjTable_toProjTable_bodies_eq tbl
        rw [hnumEq, hbodEq]
        by_cases hlt : i < tbl.numFields
        · simp only [hlt, ↓reduceIte]
          congr 1
          have hbody : (tbl.bodies.getD i HExpr.dummy).toExpr = (tbl.bodies.map HExpr.toExpr).getD i default := by
            by_cases hib : i < tbl.bodies.size
            · have hib' : i < (tbl.bodies.map HExpr.toExpr).size := by rw [Array.size_map]; exact hib
              rw [array_getD_eq_getElem tbl.bodies hib, array_getD_eq_getElem (tbl.bodies.map HExpr.toExpr) hib']
              simp only [Array.getElem_map]
            · have hge : tbl.bodies.size ≤ i := Nat.le_of_not_lt hib
              rw [array_getD_of_ge tbl.bodies hge,
                  array_getD_of_ge (tbl.bodies.map HExpr.toExpr) (by rw [Array.size_map]; exact hge)]
              rfl
          cases tbl; simp only [HProjTable.toProjTable, ProjEntry.mk.injEq, true_and, and_true]; exact hbody
        · simp only [hlt, ↓reduceIte]
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ => rfl
  findProj_wf := fun {T i e} _ hfp => by
    unfold FinalHEnv.findProj? at hfp
    cases hf : ctx.find? (projTableName T) with
    | none => rw [hf] at hfp; exact nomatch hfp
    | some hci =>
      rw [hf] at hfp
      have hwf := hag.2 (projTableName T) hci hf
      cases hci with
      | projInfo tbl =>
        dsimp only at hfp
        unfold HProjTable.entry? at hfp
        by_cases hlt : Nat.blt i tbl.numFields = true
        · rw [ite_eq_left hlt] at hfp; obtain rfl := Option.some.inj hfp; exact hwf i
        · rw [ite_eq_right hlt] at hfp; exact nomatch hfp
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ =>
        exact nomatch hfp
  projFn_of_isSome := fun {T} j his => by
    have hisT : (ctx.indexedFind? limit T).isSome = true := by
      have h1 := hag.1 T
      cases hif : ctx.indexedFind? limit T with
      | none => rw [hif] at h1; rw [← h1] at his; exact nomatch his
      | some _ => rfl
    have hpfEq : ctx.find? (projFnName T j) = ctx.indexedFind? limit (projFnName T j) := by
      rw [FinalHEnv.find?_eq]; unfold FinalHEnv.indexedFind?
      cases hfs : ctx.findSlot? (projFnName T j) with
      | none => rfl
      | some p =>
        dsimp only
        have hle := (hnla T hisT).2 j p hfs
        rw [ite_eq_left (Nat.ble_eq_true_of_le hle)]; rfl
    rw [hpfEq, hag.1 (projFnName T j)]
  caps := hcaps

theorem HEnvAgree.refreshCaps {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (limit' : Nat) :
    HEnvAgree (ctx.refreshCaps limit') limit env := by
  refine ⟨fun k => ?_, fun k hci h => ?_⟩
  · unfold FinalHEnv.indexedFind?; rw [FinalHEnv.refreshCaps_findSlot?]; exact hag.1 k
  · rw [FinalHEnv.find?_eq, FinalHEnv.refreshCaps_findSlot?, ← FinalHEnv.find?_eq] at h; exact hag.2 k hci h

theorem HEnvAgree.step_insertSlot {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hinv : FinalHEnvInv ctx) (hag : HEnvAgree ctx limit env)
    (hbd : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit)
    (hlim : ctx.table.len.toNat < 1073741823) (hlimU : limit + 1 < 2 ^ 32)
    {ci : ConstantInfo md} {hci : HConstInfo md}
    (hwf : hci.Wf) (hto : hci.toConstInfo = ci) :
    let ctx' := ctx.insertSlot (UInt32.ofNat (limit + 1)) hci
    FinalHEnvInv ctx' ∧
    (∀ k p, ctx'.findSlot? k = some p → p.1.toNat ≤ limit + 1) ∧
    ctx'.table.len.toNat ≤ ctx.table.len.toNat + 1 ∧
    HEnvAgree ctx' (limit + 1) ⟨ci :: env.consts⟩ := by
  have hsFresh : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≠ limit + 1 := fun k p hp => by
    have := hbd k p hp; omega
  have hslotNat : (UInt32.ofNat (limit + 1)).toNat = limit + 1 := u32_toNat_ofNat_of_lt hlimU
  have hnameEq : hci.name = ci.name := by rw [← hto]; cases hci <;> rfl
  obtain ⟨hinv', _, _, _, _, hlen', hself, hother⟩ :=
    FinalHEnv.insertSlot_spec hinv hlim (by omega) hlimU hsFresh hwf
  refine ⟨hinv', fun k p hp => ?_, hlen', ⟨fun k => ?_, fun k hc h => ?_⟩⟩
  · by_cases heq : k = hci.name
    · subst heq; rw [hself] at hp; obtain rfl := Option.some.inj hp; rw [hslotNat]; exact Nat.le_refl _
    · rw [hother k heq] at hp; exact Nat.le_trans (hbd k p hp) (Nat.le_succ _)
  · unfold FinalHEnv.indexedFind?
    by_cases heq : k = ci.name
    · subst heq
      rw [← hnameEq, hself]; dsimp only
      rw [ite_eq_left (by rw [hslotNat]; exact Nat.ble_eq_true_of_le (Nat.le_refl _))]
      simp only [Option.map_some, hto, Env.find?, List.find?_cons, hnameEq, beq_self_eq_true]
    · rw [hother k (hnameEq ▸ heq)]
      have hbe : (ci.name == k) = false := beq_false_of_ne (Ne.symm heq)
      have hprev := hag.1 k
      unfold FinalHEnv.indexedFind? at hprev
      cases hfs : ctx.findSlot? k with
      | none =>
        rw [hfs] at hprev
        simp only [Env.find?, List.find?_cons, hbe] at hprev ⊢; exact hprev
      | some p =>
        rw [hfs] at hprev; dsimp only at hprev ⊢
        have hle := hbd k p hfs
        rw [ite_eq_left (Nat.ble_eq_true_of_le hle)] at hprev
        rw [ite_eq_left (Nat.ble_eq_true_of_le (Nat.le_trans hle (Nat.le_succ _)))]
        simp only [Env.find?, List.find?_cons, hbe] at hprev ⊢; exact hprev
  · rw [FinalHEnv.find?_eq] at h
    cases hfs : (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci).findSlot? k with
    | none => rw [hfs] at h; exact nomatch h
    | some p => rw [hfs] at h; obtain rfl := Option.some.inj h; exact hinv'.wf k p hfs

theorem hSlotAdvance?_eq_succ {md : Mode} {ctx : FinalHEnv md} {limit limit' : Nat}
    {ci : ConstantInfo md} (h : hSlotAdvance? ctx limit ci = some limit') :
    limit' = limit + 1 := by
  unfold hSlotAdvance? at h
  cases hf : ctx.findSlot? ci.name with
  | none => rw [hf] at h; exact nomatch h
  | some p =>
    rw [hf] at h; dsimp only at h
    by_cases hc : (Nat.beq p.1.toNat (limit + 1) && constantInfoEqFO p.2.toConstInfo ci) = true
    · rw [ite_eq_left hc] at h; exact (Option.some.inj h).symm
    · rw [ite_eq_right hc] at h; exact nomatch h

theorem HEnvAgree.step_slot {md : Mode} {ctx : FinalHEnv md} {limit limit' : Nat}
    {env : Env md} {ci : ConstantInfo md}
    (hinv : FinalHEnvInv ctx) (hag : HEnvAgree ctx limit env)
    (hsl : hSlotAdvance? ctx limit ci = some limit') :
    limit' = limit + 1 ∧ HEnvAgree ctx limit' ⟨ci :: env.consts⟩ := by
  have h1 := hSlotAdvance?_eq_succ hsl
  subst h1
  unfold hSlotAdvance? at hsl
  cases hf : ctx.findSlot? ci.name with
  | none => rw [hf] at hsl; exact nomatch hsl
  | some p =>
    rw [hf] at hsl; dsimp only at hsl
    by_cases hc : (Nat.beq p.1.toNat (limit + 1) && constantInfoEqFO p.2.toConstInfo ci) = true
    · rw [ite_eq_left hc] at hsl
      simp only [Bool.and_eq_true, natBeq_eq_true, constantInfoEqFO_eq, beq_iff_eq] at hc
      refine ⟨rfl, ⟨fun k => ?_, hag.2⟩⟩
      unfold FinalHEnv.indexedFind?
      by_cases heq : k = ci.name
      · subst heq
        rw [hf]; dsimp only
        rw [ite_eq_left (by rw [hc.1]; exact Nat.ble_eq_true_of_le (Nat.le_refl _))]
        simp only [Option.map_some, hc.2, Env.find?, List.find?_cons, beq_self_eq_true, ↓reduceIte]
      · have hbe : (ci.name == k) = false := beq_false_of_ne (Ne.symm heq)
        have hprev := hag.1 k
        unfold FinalHEnv.indexedFind? at hprev
        cases hfk : ctx.findSlot? k with
        | none =>
          rw [hfk] at hprev; simp only [Env.find?, List.find?_cons, hbe] at hprev ⊢; exact hprev
        | some pk =>
          rw [hfk] at hprev; dsimp only at hprev ⊢
          have hneS : pk.1.toNat ≠ limit + 1 := by
            intro hseq
            have hu := hinv.unique k ci.name pk p hfk hf (u32_eq_of_toNat_eq (hseq.trans hc.1.symm))
            exact heq hu
          by_cases hle : pk.1.toNat ≤ limit
          · rw [ite_eq_left (Nat.ble_eq_true_of_le hle)] at hprev
            rw [ite_eq_left (Nat.ble_eq_true_of_le (Nat.le_trans hle (Nat.le_succ _)))]
            simp only [Env.find?, List.find?_cons, hbe] at hprev ⊢; exact hprev
          · have hgt1 : ¬ (pk.1.toNat ≤ limit + 1) := by omega
            rw [ite_eq_right (fun h => hle (Nat.le_of_ble_eq_true h))] at hprev
            rw [ite_eq_right (fun h => hgt1 (Nat.le_of_ble_eq_true h))]
            simp only [Env.find?, List.find?_cons, hbe] at hprev ⊢; exact hprev
    · rw [ite_eq_right hc] at hsl; exact nomatch hsl

theorem hSlotAdvanceRev?_spec {md : Mode} {ctx : FinalHEnv md}
    (hinv : FinalHEnvInv ctx) :
    ∀ {added : List (ConstantInfo md)} {limit limit' : Nat} {env : Env md},
      HEnvAgree ctx limit env →
      hSlotAdvanceRev? ctx limit added = some limit' →
      limit ≤ limit' ∧
      HEnvAgree ctx limit' ⟨added ++ env.consts⟩ ∧
      (∀ k p, ctx.findSlot? k = some p → limit < p.1.toNat → p.1.toNat ≤ limit' →
        ∃ ci ∈ added, k = ci.name ∧ p.2.toConstInfo = ci)
  | [], limit, limit', env, hag, h => by
    obtain rfl := Option.some.inj h
    exact ⟨Nat.le_refl _, hag, fun _ _ _ h1 h2 => by omega⟩
  | ci :: rest, limit, limit', env, hag, h => by
    unfold hSlotAdvanceRev? at h
    cases hr : hSlotAdvanceRev? ctx limit rest with
    | none => rw [hr] at h; exact nomatch h
    | some lim1 =>
      rw [hr] at h; dsimp only at h
      obtain ⟨hle1, hag1, hmem1⟩ := hSlotAdvanceRev?_spec hinv hag hr
      obtain ⟨hlim', hag2⟩ := hag1.step_slot hinv h
      refine ⟨by omega, hag2, fun k p hk hgt hle => ?_⟩
      by_cases hc : p.1.toNat ≤ lim1
      · obtain ⟨ci0, hci0, hkn, heq0⟩ := hmem1 k p hk hgt hc
        exact ⟨ci0, List.mem_cons_of_mem ci hci0, hkn, heq0⟩
      · have hpeq : p.1.toNat = lim1 + 1 := by omega
        unfold hSlotAdvance? at h
        cases hf : ctx.findSlot? ci.name with
        | none => rw [hf] at h; exact nomatch h
        | some pci =>
          rw [hf] at h; dsimp only at h
          by_cases hcond : (Nat.beq pci.1.toNat (lim1 + 1) && constantInfoEqFO pci.2.toConstInfo ci) = true
          · simp only [Bool.and_eq_true, natBeq_eq_true, constantInfoEqFO_eq, beq_iff_eq] at hcond
            have hkEq := hinv.unique k ci.name p pci hk hf (u32_eq_of_toNat_eq (hpeq.trans hcond.1.symm))
            subst hkEq; rw [hf] at hk; obtain rfl := Option.some.inj hk
            exact ⟨ci, List.mem_cons_self, rfl, hcond.2⟩
          · rw [ite_eq_right hcond] at h; exact nomatch h

/-! ## Section 2: `LiftCache`, `UnliftCache`, Memoized Lifters, and `hOfEnvAndPlanned` -/

/-- Slotwise soundness for `LiftCache md`: every occupied slot stores a well-formed `HExpr`
whose erasure equals the stored `Expr` key. -/
@[expose] def LiftCache.Sound {md : Mode} (lc : LiftCache md) : Prop :=
  lc.hashes.size = lc.keys.size ∧
  lc.keys.size = lc.vals.size ∧
  ∀ i, lc.hashes.getD i 0 ≠ 0 →
    (lc.vals.getD i HExpr.dummy).Wf ∧
    (lc.vals.getD i HExpr.dummy).toExpr = lc.keys.getD i (.bvar 0)

theorem LiftCache.empty_sound {md : Mode} (cap : Nat) : (LiftCache.empty (md := md) cap).Sound := by
  unfold LiftCache.empty LiftCache.Sound; dsimp only
  refine ⟨by rw [cfMkFillU32_size, cfMkFillExprLoop_size]; simp,
          by rw [cfMkFillExprLoop_size, cfMkFillHExpr_size]; simp,
          fun i hne => absurd (cfMkFillU32_getD _ 0 i) hne⟩

theorem LiftCache.get?_sound {md : Mode} {lc : LiftCache md} (hlc : lc.Sound)
    {e : Expr md} {h : HExpr md} (hget : lc.get? e = some h) : h.Wf ∧ h.toExpr = e := by
  have hnz := hNonZeroHash32_ne_zero (exprShallowHashW e)
  have hway : ∀ idx, (lc.hashes.getD idx 0 == hNonZeroHash32 (exprShallowHashW e) &&
      exprEqFO (lc.keys.getD idx (.bvar 0)) e) = true →
      some (lc.vals.getD idx HExpr.dummy) = some h → h.Wf ∧ h.toExpr = e := by
    intro idx hcond heq
    simp only [Bool.and_eq_true, exprEqFO_eq, beq_iff_eq] at hcond
    obtain rfl := Option.some.inj heq
    obtain ⟨hwf, hto⟩ := hlc.2.2 idx (hcond.1 ▸ hnz)
    exact ⟨hwf, hto.trans hcond.2⟩
  unfold LiftCache.get? at hget; dsimp only at hget
  split at hget; · exact hway _ ‹_› hget
  split at hget; · exact hway _ ‹_› hget
  split at hget; · exact hway _ ‹_› hget
  split at hget; · exact hway _ ‹_› hget
  exact nomatch hget

theorem LiftCache.set_sound {md : Mode} {lc : LiftCache md} (hlc : lc.Sound)
    {e : Expr md} {v : HExpr md} (hvW : v.Wf) (hvE : v.toExpr = e) : (lc.set e v).Sound := by
  rcases lc with ⟨hs, ks, vs, m, clk⟩
  obtain ⟨hsz1, hsz2, hall⟩ := hlc
  unfold LiftCache.set; dsimp only
  refine ⟨by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz1,
          by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz2,
          fun i hne => ?_⟩
  generalize hidx : (if hs.getD _ 0 == 0 || _ then _ else _) = idx at hne ⊢
  by_cases hlt : idx < hs.size
  · by_cases hi : i = idx
    · subst hi
      rw [array_getD_setIfInBounds_eq ks (hsz1 ▸ hlt), array_getD_setIfInBounds_eq vs (hsz2 ▸ hsz1 ▸ hlt)]
      exact ⟨hvW, hvE⟩
    · rw [array_getD_setIfInBounds_ne hs hi] at hne
      rw [array_getD_setIfInBounds_ne ks hi, array_getD_setIfInBounds_ne vs hi]
      exact hall i hne
  · have hge : hs.size ≤ idx := Nat.le_of_not_lt hlt
    rw [array_getD_setIfInBounds_of_ge hs hge] at hne
    rw [array_getD_setIfInBounds_of_ge ks (hsz1 ▸ hge), array_getD_setIfInBounds_of_ge vs (hsz2 ▸ hsz1 ▸ hge)]
    exact hall i hne

theorem hOfExprMemo_spec {md : Mode} :
    ∀ (e : Expr md) (lc : LiftCache md), lc.Sound →
      (hOfExprMemo e lc).1.Wf ∧ (hOfExprMemo e lc).1.toExpr = e ∧ (hOfExprMemo e lc).2.Sound
  | .bvar i, lc, hlc => ⟨.bvar i, HExpr.toExpr_mkBVar i, hlc⟩
  | .sort u, lc, hlc => ⟨.sort u, HExpr.toExpr_mkSort u, hlc⟩
  | .const n us, lc, hlc => ⟨.const n us, HExpr.toExpr_mkConst n us, hlc⟩
  | .lit l, lc, hlc => ⟨.lit l, HExpr.toExpr_mkLit l, hlc⟩
  | .fvar idx ty, lc, hlc => by
    unfold hOfExprMemo
    cases hg : lc.get? (.fvar idx ty) with
    | some h =>
      obtain ⟨hw, he⟩ := LiftCache.get?_sound hlc hg; exact ⟨hw, he, hlc⟩
    | none =>
      obtain ⟨htW, htE, hlc1⟩ := hOfExprMemo_spec ty lc hlc
      have hrW : (HExpr.mkFVar idx (hOfExprMemo ty lc).1).Wf := .fvar idx htW
      have hrE : (HExpr.mkFVar idx (hOfExprMemo ty lc).1).toExpr = .fvar idx ty := by
        rw [HExpr.toExpr_mkFVar, htE]
      exact ⟨hrW, hrE, LiftCache.set_sound hlc1 hrW hrE⟩
  | .app f a, lc, hlc => by
    unfold hOfExprMemo
    cases hg : lc.get? (.app f a) with
    | some h => obtain ⟨hw, he⟩ := LiftCache.get?_sound hlc hg; exact ⟨hw, he, hlc⟩
    | none =>
      obtain ⟨hfW, hfE, hlc1⟩ := hOfExprMemo_spec f lc hlc
      obtain ⟨haW, haE, hlc2⟩ := hOfExprMemo_spec a (hOfExprMemo f lc).2 hlc1
      have hrW : (HExpr.mkApp (hOfExprMemo f lc).1 (hOfExprMemo a (hOfExprMemo f lc).2).1).Wf := .app hfW haW
      have hrE : (HExpr.mkApp (hOfExprMemo f lc).1 (hOfExprMemo a (hOfExprMemo f lc).2).1).toExpr = .app f a := by
        rw [HExpr.toExpr_mkApp, hfE, haE]
      exact ⟨hrW, hrE, LiftCache.set_sound hlc2 hrW hrE⟩
  | .lam ty b bm, lc, hlc => by
    unfold hOfExprMemo
    cases hg : lc.get? (.lam ty b bm) with
    | some h => obtain ⟨hw, he⟩ := LiftCache.get?_sound hlc hg; exact ⟨hw, he, hlc⟩
    | none =>
      obtain ⟨htW, htE, hlc1⟩ := hOfExprMemo_spec ty lc hlc
      obtain ⟨hbW, hbE, hlc2⟩ := hOfExprMemo_spec b (hOfExprMemo ty lc).2 hlc1
      have hrW : (HExpr.mkLam (hOfExprMemo ty lc).1 (hOfExprMemo b (hOfExprMemo ty lc).2).1 bm).Wf := .lam bm htW hbW
      have hrE : (HExpr.mkLam (hOfExprMemo ty lc).1 (hOfExprMemo b (hOfExprMemo ty lc).2).1 bm).toExpr = .lam ty b bm := by
        rw [HExpr.toExpr_mkLam, htE, hbE]
      exact ⟨hrW, hrE, LiftCache.set_sound hlc2 hrW hrE⟩
  | .forallE ty b bm, lc, hlc => by
    unfold hOfExprMemo
    cases hg : lc.get? (.forallE ty b bm) with
    | some h => obtain ⟨hw, he⟩ := LiftCache.get?_sound hlc hg; exact ⟨hw, he, hlc⟩
    | none =>
      obtain ⟨htW, htE, hlc1⟩ := hOfExprMemo_spec ty lc hlc
      obtain ⟨hbW, hbE, hlc2⟩ := hOfExprMemo_spec b (hOfExprMemo ty lc).2 hlc1
      have hrW : (HExpr.mkForallE (hOfExprMemo ty lc).1 (hOfExprMemo b (hOfExprMemo ty lc).2).1 bm).Wf := .forallE bm htW hbW
      have hrE : (HExpr.mkForallE (hOfExprMemo ty lc).1 (hOfExprMemo b (hOfExprMemo ty lc).2).1 bm).toExpr = .forallE ty b bm := by
        rw [HExpr.toExpr_mkForallE, htE, hbE]
      exact ⟨hrW, hrE, LiftCache.set_sound hlc2 hrW hrE⟩
  | .letE ty v b lm, lc, hlc => by
    unfold hOfExprMemo
    cases hg : lc.get? (.letE ty v b lm) with
    | some h => obtain ⟨hw, he⟩ := LiftCache.get?_sound hlc hg; exact ⟨hw, he, hlc⟩
    | none =>
      obtain ⟨htW, htE, hlc1⟩ := hOfExprMemo_spec ty lc hlc
      obtain ⟨hvW, hvE, hlc2⟩ := hOfExprMemo_spec v (hOfExprMemo ty lc).2 hlc1
      obtain ⟨hbW, hbE, hlc3⟩ := hOfExprMemo_spec b (hOfExprMemo v (hOfExprMemo ty lc).2).2 hlc2
      have hrW : (HExpr.mkLetE (hOfExprMemo ty lc).1 (hOfExprMemo v (hOfExprMemo ty lc).2).1
          (hOfExprMemo b (hOfExprMemo v (hOfExprMemo ty lc).2).2).1 lm).Wf := .letE lm htW hvW hbW
      have hrE : (HExpr.mkLetE (hOfExprMemo ty lc).1 (hOfExprMemo v (hOfExprMemo ty lc).2).1
          (hOfExprMemo b (hOfExprMemo v (hOfExprMemo ty lc).2).2).1 lm).toExpr = .letE ty v b lm := by
        rw [HExpr.toExpr_mkLetE, htE, hvE, hbE]
      exact ⟨hrW, hrE, LiftCache.set_sound hlc3 hrW hrE⟩
  | .proj s i sub, lc, hlc => by
    unfold hOfExprMemo
    cases hg : lc.get? (.proj s i sub) with
    | some h => obtain ⟨hw, he⟩ := LiftCache.get?_sound hlc hg; exact ⟨hw, he, hlc⟩
    | none =>
      obtain ⟨hsW, hsE, hlc1⟩ := hOfExprMemo_spec sub lc hlc
      have hrW : (HExpr.mkProj s i (hOfExprMemo sub lc).1).Wf := .proj s i hsW
      have hrE : (HExpr.mkProj s i (hOfExprMemo sub lc).1).toExpr = .proj s i sub := by
        rw [HExpr.toExpr_mkProj, hsE]
      exact ⟨hrW, hrE, LiftCache.set_sound hlc1 hrW hrE⟩

theorem hLiftExpr_spec {md : Mode} (e : Expr md) :
    (hLiftExpr e).Wf ∧ (hLiftExpr e).toExpr = e := by
  unfold hLiftExpr
  have h := hOfExprMemo_spec e (LiftCache.empty 1024) (LiftCache.empty_sound 1024)
  exact ⟨h.1, h.2.1⟩

theorem hOfExprMemoIC_spec {md : Mode} :
    ∀ (e : Expr md) (lc : LiftCache md) (ic : InternCache md),
      lc.Sound → ic.Wf →
      (hOfExprMemoIC e lc ic).1.Wf ∧
      (hOfExprMemoIC e lc ic).1.toExpr = e ∧
      (hOfExprMemoIC e lc ic).2.1.Sound ∧
      (hOfExprMemoIC e lc ic).2.2.Wf
  | .bvar i, lc, ic, hlc, hic => ⟨.bvar i, HExpr.toExpr_mkBVar i, hlc, hic⟩
  | .sort u, lc, ic, hlc, hic => ⟨.sort u, HExpr.toExpr_mkSort u, hlc, hic⟩
  | .const n us, lc, ic, hlc, hic => ⟨.const n us, HExpr.toExpr_mkConst n us, hlc, hic⟩
  | .lit l, lc, ic, hlc, hic => ⟨.lit l, HExpr.toExpr_mkLit l, hlc, hic⟩
  | .fvar idx ty, lc, ic, hlc, hic => by
    unfold hOfExprMemoIC
    cases hg : lc.get? (.fvar idx ty) with
    | some h => obtain ⟨hw, he⟩ := LiftCache.get?_sound hlc hg; exact ⟨hw, he, hlc, hic⟩
    | none =>
      dsimp only
      obtain ⟨htW, htE, hlc1, hic1⟩ := hOfExprMemoIC_spec ty lc ic hlc hic
      rcases h1 : hOfExprMemoIC ty lc ic with ⟨ht, lc1, ic1⟩
      rw [h1] at htW htE hlc1 hic1; dsimp only at htW htE hlc1 hic1 ⊢
      obtain ⟨hrEq, hic2⟩ := ic1.internFVar_spec hic1 idx htW
      have hrW : (ic1.internFVar idx ht).val.Wf := by rw [hrEq]; exact .fvar idx htW
      have hrE : (ic1.internFVar idx ht).val.toExpr = .fvar idx ty := by
        rw [hrEq, HExpr.toExpr_mkFVar, htE]
      exact ⟨hrW, hrE, LiftCache.set_sound hlc1 hrW hrE, hic2⟩
  | .app f a, lc, ic, hlc, hic => by
    unfold hOfExprMemoIC
    cases hg : lc.get? (.app f a) with
    | some h => obtain ⟨hw, he⟩ := LiftCache.get?_sound hlc hg; exact ⟨hw, he, hlc, hic⟩
    | none =>
      dsimp only
      obtain ⟨hfW, hfE, hlc1, hic1⟩ := hOfExprMemoIC_spec f lc ic hlc hic
      rcases h1 : hOfExprMemoIC f lc ic with ⟨hf, lc1, ic1⟩
      rw [h1] at hfW hfE hlc1 hic1; dsimp only at hfW hfE hlc1 hic1 ⊢
      obtain ⟨haW, haE, hlc2, hic2⟩ := hOfExprMemoIC_spec a lc1 ic1 hlc1 hic1
      rcases h2 : hOfExprMemoIC a lc1 ic1 with ⟨ha, lc2, ic2⟩
      rw [h2] at haW haE hlc2 hic2; dsimp only at haW haE hlc2 hic2 ⊢
      obtain ⟨hrEq, hic3⟩ := ic2.internApp_spec hic2 hfW haW
      have hrW : (ic2.internApp hf ha).val.Wf := by rw [hrEq]; exact .app hfW haW
      have hrE : (ic2.internApp hf ha).val.toExpr = .app f a := by rw [hrEq, HExpr.toExpr_mkApp, hfE, haE]
      exact ⟨hrW, hrE, LiftCache.set_sound hlc2 hrW hrE, hic3⟩
  | .lam ty b bm, lc, ic, hlc, hic => by
    unfold hOfExprMemoIC
    cases hg : lc.get? (.lam ty b bm) with
    | some h => obtain ⟨hw, he⟩ := LiftCache.get?_sound hlc hg; exact ⟨hw, he, hlc, hic⟩
    | none =>
      dsimp only
      obtain ⟨htW, htE, hlc1, hic1⟩ := hOfExprMemoIC_spec ty lc ic hlc hic
      rcases h1 : hOfExprMemoIC ty lc ic with ⟨ht, lc1, ic1⟩
      rw [h1] at htW htE hlc1 hic1; dsimp only at htW htE hlc1 hic1 ⊢
      obtain ⟨hbW, hbE, hlc2, hic2⟩ := hOfExprMemoIC_spec b lc1 ic1 hlc1 hic1
      rcases h2 : hOfExprMemoIC b lc1 ic1 with ⟨hb, lc2, ic2⟩
      rw [h2] at hbW hbE hlc2 hic2; dsimp only at hbW hbE hlc2 hic2 ⊢
      obtain ⟨hrEq, hic3⟩ := ic2.internLam_spec hic2 bm htW hbW
      have hrW : (ic2.internLam ht hb bm).val.Wf := by rw [hrEq]; exact .lam bm htW hbW
      have hrE : (ic2.internLam ht hb bm).val.toExpr = .lam ty b bm := by rw [hrEq, HExpr.toExpr_mkLam, htE, hbE]
      exact ⟨hrW, hrE, LiftCache.set_sound hlc2 hrW hrE, hic3⟩
  | .forallE ty b bm, lc, ic, hlc, hic => by
    unfold hOfExprMemoIC
    cases hg : lc.get? (.forallE ty b bm) with
    | some h => obtain ⟨hw, he⟩ := LiftCache.get?_sound hlc hg; exact ⟨hw, he, hlc, hic⟩
    | none =>
      dsimp only
      obtain ⟨htW, htE, hlc1, hic1⟩ := hOfExprMemoIC_spec ty lc ic hlc hic
      rcases h1 : hOfExprMemoIC ty lc ic with ⟨ht, lc1, ic1⟩
      rw [h1] at htW htE hlc1 hic1; dsimp only at htW htE hlc1 hic1 ⊢
      obtain ⟨hbW, hbE, hlc2, hic2⟩ := hOfExprMemoIC_spec b lc1 ic1 hlc1 hic1
      rcases h2 : hOfExprMemoIC b lc1 ic1 with ⟨hb, lc2, ic2⟩
      rw [h2] at hbW hbE hlc2 hic2; dsimp only at hbW hbE hlc2 hic2 ⊢
      obtain ⟨hrEq, hic3⟩ := ic2.internForallE_spec hic2 bm htW hbW
      have hrW : (ic2.internForallE ht hb bm).val.Wf := by rw [hrEq]; exact .forallE bm htW hbW
      have hrE : (ic2.internForallE ht hb bm).val.toExpr = .forallE ty b bm := by rw [hrEq, HExpr.toExpr_mkForallE, htE, hbE]
      exact ⟨hrW, hrE, LiftCache.set_sound hlc2 hrW hrE, hic3⟩
  | .letE ty v b lm, lc, ic, hlc, hic => by
    unfold hOfExprMemoIC
    cases hg : lc.get? (.letE ty v b lm) with
    | some h => obtain ⟨hw, he⟩ := LiftCache.get?_sound hlc hg; exact ⟨hw, he, hlc, hic⟩
    | none =>
      dsimp only
      obtain ⟨htW, htE, hlc1, hic1⟩ := hOfExprMemoIC_spec ty lc ic hlc hic
      rcases h1 : hOfExprMemoIC ty lc ic with ⟨ht, lc1, ic1⟩
      rw [h1] at htW htE hlc1 hic1; dsimp only at htW htE hlc1 hic1 ⊢
      obtain ⟨hvW, hvE, hlc2, hic2⟩ := hOfExprMemoIC_spec v lc1 ic1 hlc1 hic1
      rcases h2 : hOfExprMemoIC v lc1 ic1 with ⟨hv, lc2, ic2⟩
      rw [h2] at hvW hvE hlc2 hic2; dsimp only at hvW hvE hlc2 hic2 ⊢
      obtain ⟨hbW, hbE, hlc3, hic3⟩ := hOfExprMemoIC_spec b lc2 ic2 hlc2 hic2
      rcases h3 : hOfExprMemoIC b lc2 ic2 with ⟨hb, lc3, ic3⟩
      rw [h3] at hbW hbE hlc3 hic3; dsimp only at hbW hbE hlc3 hic3 ⊢
      obtain ⟨hrEq, hic4⟩ := ic3.internLetE_spec hic3 lm htW hvW hbW
      have hrW : (ic3.internLetE ht hv hb lm).val.Wf := by rw [hrEq]; exact .letE lm htW hvW hbW
      have hrE : (ic3.internLetE ht hv hb lm).val.toExpr = .letE ty v b lm := by
        rw [hrEq, HExpr.toExpr_mkLetE, htE, hvE, hbE]
      exact ⟨hrW, hrE, LiftCache.set_sound hlc3 hrW hrE, hic4⟩
  | .proj s i sub, lc, ic, hlc, hic => by
    unfold hOfExprMemoIC
    cases hg : lc.get? (.proj s i sub) with
    | some h => obtain ⟨hw, he⟩ := LiftCache.get?_sound hlc hg; exact ⟨hw, he, hlc, hic⟩
    | none =>
      dsimp only
      obtain ⟨hsW, hsE, hlc1, hic1⟩ := hOfExprMemoIC_spec sub lc ic hlc hic
      rcases h1 : hOfExprMemoIC sub lc ic with ⟨hs, lc1, ic1⟩
      rw [h1] at hsW hsE hlc1 hic1; dsimp only at hsW hsE hlc1 hic1 ⊢
      obtain ⟨hrEq, hic2⟩ := ic1.internProj_spec hic1 s i hsW
      have hrW : (ic1.internProj s i hs).val.Wf := by rw [hrEq]; exact .proj s i hsW
      have hrE : (ic1.internProj s i hs).val.toExpr = .proj s i sub := by rw [hrEq, HExpr.toExpr_mkProj, hsE]
      exact ⟨hrW, hrE, LiftCache.set_sound hlc1 hrW hrE, hic2⟩

theorem hLiftExprIC_spec {md : Mode} {env : Env md} (e : Expr md)
    {lc : LiftCache md} {c : CheckCache md} (hlc : lc.Sound) (hc : c.Ok env) :
    (hLiftExprIC e lc c).1.Wf ∧
    (hLiftExprIC e lc c).1.toExpr = e ∧
    (hLiftExprIC e lc c).2.1.Sound ∧
    (hLiftExprIC e lc c).2.2.Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  unfold hLiftExprIC; dsimp only
  obtain ⟨hW, hE, hlc1, hic1⟩ := hOfExprMemoIC_spec e lc ic hlc hc.internOk
  rcases h1 : hOfExprMemoIC e lc ic with ⟨h, lc1, ic1⟩
  rw [h1] at hW hE hlc1 hic1; dsimp only at hW hE hlc1 hic1 ⊢
  exact ⟨hW, hE, hlc1, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
    hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hc.substOk, hic1⟩⟩

/-- Slotwise soundness for `UnliftCache md`: every occupied slot maps a well-formed `HExpr`
to its exact erasure. -/
@[expose] def UnliftCache.Sound {md : Mode} (uc : UnliftCache md) : Prop :=
  uc.hashes.size = uc.keys.size ∧
  uc.keys.size = uc.vals.size ∧
  ∀ i, uc.hashes.getD i 0 ≠ 0 →
    (uc.keys.getD i HExpr.dummy).Wf ∧
    uc.vals.getD i (.bvar 0) = (uc.keys.getD i HExpr.dummy).toExpr

theorem UnliftCache.empty_sound {md : Mode} (cap : Nat) :
    (UnliftCache.empty (md := md) cap).Sound := by
  unfold UnliftCache.empty UnliftCache.Sound; dsimp only
  refine ⟨by rw [cfMkFillU32_size, cfMkFillHExpr_size],
          by rw [cfMkFillHExpr_size, cfMkFillExprLoop_size]; simp,
          fun i hne => absurd (cfMkFillU32_getD _ 0 i) hne⟩

theorem UnliftCache.getSlow?_sound {md : Mode} {uc : UnliftCache md} (huc : uc.Sound)
    {h : UInt32} (hnz : h ≠ 0) {base : Nat} {e : HExpr md} {r : Expr md}
    (he : e.Wf) (hget : uc.getSlow? h base e = some r) : r = e.toExpr := by
  have hway : ∀ idx, (uc.hashes.getD idx 0 == h &&
      hexprEqFO (uc.keys.getD idx HExpr.dummy) e) = true →
      some (uc.vals.getD idx (.bvar 0)) = some r → r = e.toExpr := by
    intro idx hcond heq
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain rfl := Option.some.inj heq
    obtain ⟨hkW, hvE⟩ := huc.2.2 idx (hcond.1 ▸ hnz)
    rw [hvE, hkW.eq_of_hexprEqFO he hcond.2]
  unfold UnliftCache.getSlow? at hget; dsimp only at hget
  split at hget; · exact nomatch hget
  split at hget; · exact hway _ ‹_› hget
  split at hget; · exact nomatch hget
  split at hget; · exact hway _ ‹_› hget
  split at hget; · exact hway _ ‹_› hget
  exact nomatch hget

theorem UnliftCache.getWithHash?_sound {md : Mode} {uc : UnliftCache md} (huc : uc.Sound)
    {eh : UInt64} {e : HExpr md} {r : Expr md} (he : e.Wf)
    (hget : uc.getWithHash? eh e = some r) : r = e.toExpr := by
  have hnz := hNonZeroHash32_ne_zero (eh ||| (0 : UInt64))
  have hway : ∀ idx, (uc.hashes.getD idx 0 == hNonZeroHash32 (eh ||| (0 : UInt64)) &&
      hexprEqFO (uc.keys.getD idx HExpr.dummy) e) = true →
      some (uc.vals.getD idx (.bvar 0)) = some r → r = e.toExpr := by
    intro idx hcond heq
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain rfl := Option.some.inj heq
    obtain ⟨hkW, hvE⟩ := huc.2.2 idx (hcond.1 ▸ hnz)
    rw [hvE, hkW.eq_of_hexprEqFO he hcond.2]
  unfold UnliftCache.getWithHash? at hget; dsimp only at hget
  split at hget; · exact nomatch hget
  split at hget; · exact hway _ ‹_› hget
  exact UnliftCache.getSlow?_sound huc hnz he hget

theorem UnliftCache.get?_sound {md : Mode} {uc : UnliftCache md} (huc : uc.Sound)
    {e : HExpr md} {r : Expr md} (he : e.Wf) (hget : uc.get? e = some r) : r = e.toExpr :=
  UnliftCache.getWithHash?_sound huc he hget

theorem UnliftCache.setWithHash_sound {md : Mode} {uc : UnliftCache md} (huc : uc.Sound)
    {eh : UInt64} {e : HExpr md} {v : Expr md} (heW : e.Wf) (hvE : v = e.toExpr) :
    (uc.setWithHash eh e v).Sound := by
  rcases uc with ⟨hs, ks, vs, m, clk⟩
  obtain ⟨hsz1, hsz2, hall⟩ := huc
  unfold UnliftCache.setWithHash; dsimp only
  refine ⟨by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz1,
          by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz2,
          fun i hne => ?_⟩
  generalize hidx : (if hs.getD _ 0 == 0 then _ else _) = idx at hne ⊢
  by_cases hlt : idx < hs.size
  · by_cases hi : i = idx
    · subst hi
      rw [array_getD_setIfInBounds_eq ks (hsz1 ▸ hlt), array_getD_setIfInBounds_eq vs (hsz2 ▸ hsz1 ▸ hlt)]
      exact ⟨heW, hvE⟩
    · rw [array_getD_setIfInBounds_ne hs hi] at hne
      rw [array_getD_setIfInBounds_ne ks hi, array_getD_setIfInBounds_ne vs hi]
      exact hall i hne
  · have hge : hs.size ≤ idx := Nat.le_of_not_lt hlt
    rw [array_getD_setIfInBounds_of_ge hs hge] at hne
    rw [array_getD_setIfInBounds_of_ge ks (hsz1 ▸ hge), array_getD_setIfInBounds_of_ge vs (hsz2 ▸ hsz1 ▸ hge)]
    exact hall i hne

theorem UnliftCache.set_sound {md : Mode} {uc : UnliftCache md} (huc : uc.Sound)
    {e : HExpr md} {v : Expr md} (heW : e.Wf) (hvE : v = e.toExpr) : (uc.set e v).Sound :=
  UnliftCache.setWithHash_sound huc heW hvE

theorem hToExprMemo_spec {md : Mode} :
    ∀ {e : HExpr md} (uc : UnliftCache md), e.Wf → uc.Sound →
      (hToExprMemo e uc).1 = e.toExpr ∧ (hToExprMemo e uc).2.Sound
  | .bvar _ _ _, uc, _, huc => ⟨rfl, huc⟩
  | .sort _ _ _, uc, _, huc => ⟨rfl, huc⟩
  | .const _ _ _ _, uc, _, huc => ⟨rfl, huc⟩
  | .lit _ _ _, uc, _, huc => ⟨rfl, huc⟩
  | .fvar hh mm idx ty, uc, heW, huc => by
    unfold hToExprMemo
    by_cases hsm : hIsSmallMeta mm = true
    · rw [ite_eq_left hsm]; exact ⟨rfl, huc⟩
    · rw [ite_eq_right hsm]
      cases hg : uc.getWithHash? hh (.fvar hh mm idx ty) with
      | some r => exact ⟨UnliftCache.getWithHash?_sound huc heW hg, huc⟩
      | none =>
        obtain ⟨htE, huc1⟩ := hToExprMemo_spec uc heW.inv_fvar huc
        have hrE : Expr.fvar idx (hToExprMemo ty uc).1 = (HExpr.fvar hh mm idx ty).toExpr := by
          simp [HExpr.toExpr, htE]
        exact ⟨hrE, UnliftCache.setWithHash_sound huc1 heW hrE⟩
  | .app hh mm f a, uc, heW, huc => by
    unfold hToExprMemo
    by_cases hsm : hIsSmallMeta mm = true
    · rw [ite_eq_left hsm]; exact ⟨rfl, huc⟩
    · rw [ite_eq_right hsm]
      cases hg : uc.getWithHash? hh (.app hh mm f a) with
      | some r => exact ⟨UnliftCache.getWithHash?_sound huc heW hg, huc⟩
      | none =>
        obtain ⟨hfE, huc1⟩ := hToExprMemo_spec uc heW.inv_app.1 huc
        obtain ⟨haE, huc2⟩ := hToExprMemo_spec (hToExprMemo f uc).2 heW.inv_app.2 huc1
        have hrE : Expr.app (hToExprMemo f uc).1 (hToExprMemo a (hToExprMemo f uc).2).1 =
            (HExpr.app hh mm f a).toExpr := by simp [HExpr.toExpr, hfE, haE]
        exact ⟨hrE, UnliftCache.setWithHash_sound huc2 heW hrE⟩
  | .lam hh mm ty b bm, uc, heW, huc => by
    unfold hToExprMemo
    by_cases hsm : hIsSmallMeta mm = true
    · rw [ite_eq_left hsm]; exact ⟨rfl, huc⟩
    · rw [ite_eq_right hsm]
      cases hg : uc.getWithHash? hh (.lam hh mm ty b bm) with
      | some r => exact ⟨UnliftCache.getWithHash?_sound huc heW hg, huc⟩
      | none =>
        obtain ⟨htE, huc1⟩ := hToExprMemo_spec uc heW.inv_lam.1 huc
        obtain ⟨hbE, huc2⟩ := hToExprMemo_spec (hToExprMemo ty uc).2 heW.inv_lam.2 huc1
        have hrE : Expr.lam (hToExprMemo ty uc).1 (hToExprMemo b (hToExprMemo ty uc).2).1 bm =
            (HExpr.lam hh mm ty b bm).toExpr := by simp [HExpr.toExpr, htE, hbE]
        exact ⟨hrE, UnliftCache.setWithHash_sound huc2 heW hrE⟩
  | .forallE hh mm ty b bm, uc, heW, huc => by
    unfold hToExprMemo
    by_cases hsm : hIsSmallMeta mm = true
    · rw [ite_eq_left hsm]; exact ⟨rfl, huc⟩
    · rw [ite_eq_right hsm]
      cases hg : uc.getWithHash? hh (.forallE hh mm ty b bm) with
      | some r => exact ⟨UnliftCache.getWithHash?_sound huc heW hg, huc⟩
      | none =>
        obtain ⟨htE, huc1⟩ := hToExprMemo_spec uc heW.inv_forallE.1 huc
        obtain ⟨hbE, huc2⟩ := hToExprMemo_spec (hToExprMemo ty uc).2 heW.inv_forallE.2 huc1
        have hrE : Expr.forallE (hToExprMemo ty uc).1 (hToExprMemo b (hToExprMemo ty uc).2).1 bm =
            (HExpr.forallE hh mm ty b bm).toExpr := by simp [HExpr.toExpr, htE, hbE]
        exact ⟨hrE, UnliftCache.setWithHash_sound huc2 heW hrE⟩
  | .letE hh mm ty v b lm, uc, heW, huc => by
    unfold hToExprMemo
    by_cases hsm : hIsSmallMeta mm = true
    · rw [ite_eq_left hsm]; exact ⟨rfl, huc⟩
    · rw [ite_eq_right hsm]
      cases hg : uc.getWithHash? hh (.letE hh mm ty v b lm) with
      | some r => exact ⟨UnliftCache.getWithHash?_sound huc heW hg, huc⟩
      | none =>
        obtain ⟨htW, hvW, hbW⟩ := heW.inv_letE
        obtain ⟨htE, huc1⟩ := hToExprMemo_spec uc htW huc
        obtain ⟨hvE, huc2⟩ := hToExprMemo_spec (hToExprMemo ty uc).2 hvW huc1
        obtain ⟨hbE, huc3⟩ := hToExprMemo_spec (hToExprMemo v (hToExprMemo ty uc).2).2 hbW huc2
        have hrE : Expr.letE (hToExprMemo ty uc).1 (hToExprMemo v (hToExprMemo ty uc).2).1
            (hToExprMemo b (hToExprMemo v (hToExprMemo ty uc).2).2).1 lm =
            (HExpr.letE hh mm ty v b lm).toExpr := by simp [HExpr.toExpr, htE, hvE, hbE]
        exact ⟨hrE, UnliftCache.setWithHash_sound huc3 heW hrE⟩
  | .proj hh mm s i sub, uc, heW, huc => by
    unfold hToExprMemo
    by_cases hsm : hIsSmallMeta mm = true
    · rw [ite_eq_left hsm]; exact ⟨rfl, huc⟩
    · rw [ite_eq_right hsm]
      cases hg : uc.getWithHash? hh (.proj hh mm s i sub) with
      | some r => exact ⟨UnliftCache.getWithHash?_sound huc heW hg, huc⟩
      | none =>
        obtain ⟨hsE, huc1⟩ := hToExprMemo_spec uc heW.inv_proj huc
        have hrE : Expr.proj s i (hToExprMemo sub uc).1 = (HExpr.proj hh mm s i sub).toExpr := by
          simp [HExpr.toExpr, hsE]
        exact ⟨hrE, UnliftCache.setWithHash_sound huc1 heW hrE⟩

theorem hUnliftIfChanged_spec {md : Mode} {orig : Expr md} {origH h : HExpr md} {uc : UnliftCache md}
    (hoW : origH.Wf) (hoE : origH.toExpr = orig) (hhW : h.Wf) (huc : uc.Sound) :
    (hUnliftIfChanged orig origH h uc).1 = h.toExpr ∧ (hUnliftIfChanged orig origH h uc).2.Sound := by
  unfold hUnliftIfChanged
  by_cases heq : hexprEqFO h origH = true
  · rw [ite_eq_left heq]
    have hEq := hhW.eq_of_hexprEqFO hoW heq
    exact ⟨by rw [hEq, hoE], huc⟩
  · rw [ite_eq_right heq]; exact hToExprMemo_spec uc hhW huc

private theorem hLiftExprListMemo_spec {md : Mode} :
    ∀ (es : List (Expr md)) (lc : LiftCache md), lc.Sound →
      (∀ h ∈ (hLiftExprListMemo es lc).1, h.Wf) ∧
      (hLiftExprListMemo es lc).1.map HExpr.toExpr = es ∧
      (hLiftExprListMemo es lc).2.Sound
  | [], lc, hlc => ⟨(fun _ h => nomatch h), rfl, hlc⟩
  | e :: es, lc, hlc => by
    unfold hLiftExprListMemo
    obtain ⟨hW, hE, hlc1⟩ := hOfExprMemo_spec e lc hlc
    obtain ⟨hsW, hsE, hlc2⟩ := hLiftExprListMemo_spec es (hOfExprMemo e lc).2 hlc1
    refine ⟨fun x hx => ?_, by simp [hE, hsE], hlc2⟩
    rcases List.mem_cons.mp hx with rfl | hm; exact hW; exact hsW x hm

private theorem hLiftRecRulesMemo_spec {md : Mode} :
    ∀ (rs : List (RecRule md)) (lc : LiftCache md), lc.Sound →
      (∀ r ∈ (hLiftRecRulesMemo rs lc).1, r.Wf) ∧
      HRecRule.toList (hLiftRecRulesMemo rs lc).1 = rs ∧
      (hLiftRecRulesMemo rs lc).2.Sound
  | [], lc, hlc => ⟨(fun _ h => nomatch h), rfl, hlc⟩
  | r :: rs, lc, hlc => by
    unfold hLiftRecRulesMemo
    cases hrf : r.fire with
    | inert =>
      dsimp only
      obtain ⟨hrW, hrE, hlc2⟩ := hOfExprMemo_spec r.rhs lc hlc
      obtain ⟨hrsW, hrsE, hlc3⟩ := hLiftRecRulesMemo_spec rs (hOfExprMemo r.rhs lc).2 hlc2
      refine ⟨fun x hx => ?_, ?_, hlc3⟩
      · rcases List.mem_cons.mp hx with rfl | hm
        · exact ⟨trivial, hrW⟩
        · exact hrsW x hm
      · simp only [HRecRule.toList, HRecRule.toRecRule, HRecRuleFire.toRecRuleFire, hrE, hrsE, ← hrf]
    | plain =>
      dsimp only
      obtain ⟨hrW, hrE, hlc2⟩ := hOfExprMemo_spec r.rhs lc hlc
      obtain ⟨hrsW, hrsE, hlc3⟩ := hLiftRecRulesMemo_spec rs (hOfExprMemo r.rhs lc).2 hlc2
      refine ⟨fun x hx => ?_, ?_, hlc3⟩
      · rcases List.mem_cons.mp hx with rfl | hm
        · exact ⟨trivial, hrW⟩
        · exact hrsW x hm
      · simp only [HRecRule.toList, HRecRule.toRecRule, HRecRuleFire.toRecRuleFire, hrE, hrsE, ← hrf]
    | nested lvls pins =>
      dsimp only
      obtain ⟨hpW, hpE, hlc1⟩ := hLiftExprListMemo_spec pins lc hlc
      obtain ⟨hrW, hrE, hlc2⟩ := hOfExprMemo_spec r.rhs (hLiftExprListMemo pins lc).2 hlc1
      obtain ⟨hrsW, hrsE, hlc3⟩ := hLiftRecRulesMemo_spec rs (hOfExprMemo r.rhs (hLiftExprListMemo pins lc).2).2 hlc2
      refine ⟨fun x hx => ?_, ?_, hlc3⟩
      · rcases List.mem_cons.mp hx with rfl | hm
        · exact ⟨hpW, hrW⟩
        · exact hrsW x hm
      · simp only [HRecRule.toList, HRecRule.toRecRule, HRecRuleFire.toRecRuleFire, hpE, hrE, hrsE, ← hrf]

private theorem hLiftProjBodiesMemo_spec {md : Mode} (src : Array (Expr md)) :
    ∀ fuel i (acc : Array (HExpr md)) (lc : LiftCache md),
      i + fuel = src.size → acc.size = i →
      (∀ j, (acc.getD j HExpr.dummy).Wf) →
      (∀ j < i, (acc.getD j HExpr.dummy).toExpr = src.getD j (.bvar 0)) →
      lc.Sound →
      (hLiftProjBodiesMemo src fuel i acc lc).1.size = src.size ∧
      (∀ j, ((hLiftProjBodiesMemo src fuel i acc lc).1.getD j HExpr.dummy).Wf) ∧
      (hLiftProjBodiesMemo src fuel i acc lc).1.map HExpr.toExpr = src ∧
      (hLiftProjBodiesMemo src fuel i acc lc).2.Sound
  | 0, i, acc, lc, hsum, hsz, hwf, heq, hlc => by
    have hi : i = src.size := by omega
    subst hi
    unfold hLiftProjBodiesMemo
    refine ⟨hsz, hwf, ?_, hlc⟩
    apply Array.ext
    · simp [hsz]
    · intro j hj1 hj2
      have h0 := heq j hj2
      rw [array_getD_eq_getElem acc (hsz ▸ hj2), array_getD_eq_getElem src hj2] at h0
      rw [Array.getElem_map]; exact h0
  | fuel + 1, i, acc, lc, hsum, hsz, hwf, heq, hlc => by
    unfold hLiftProjBodiesMemo
    have hilt : i < src.size := by omega
    rw [ite_eq_right (fun h => by have := Nat.le_of_ble_eq_true h; omega)]
    obtain ⟨hhW, hhE, hlc1⟩ := hOfExprMemo_spec (src.getD i (.bvar 0)) lc hlc
    apply hLiftProjBodiesMemo_spec src fuel (i + 1) (acc.push (hOfExprMemo (src.getD i (.bvar 0)) lc).1)
      (hOfExprMemo (src.getD i (.bvar 0)) lc).2 (by omega) (by simp [hsz])
    · intro j
      by_cases hlt : j < acc.size
      · have hlt1 : j < (acc.push (hOfExprMemo (src.getD i (.bvar 0)) lc).1).size := by rw [Array.size_push]; omega
        rw [array_getD_eq_getElem _ hlt1, Array.getElem_push_lt hlt, ← array_getD_eq_getElem acc hlt HExpr.dummy]
        exact hwf j
      · by_cases he : j = acc.size
        · subst he
          have hlt1 : acc.size < (acc.push (hOfExprMemo (src.getD i (.bvar 0)) lc).1).size := by
            rw [Array.size_push]; exact Nat.lt_succ_self _
          rw [array_getD_eq_getElem _ hlt1, Array.getElem_push_eq]
          exact hhW
        · rw [array_getD_of_ge _ (by rw [Array.size_push]; omega)]
          exact .bvar 0
    · intro j hj
      by_cases hlt : j < i
      · have hlt' : j < acc.size := by omega
        have hlt1 : j < (acc.push (hOfExprMemo (src.getD i (.bvar 0)) lc).1).size := by rw [Array.size_push]; omega
        rw [array_getD_eq_getElem _ hlt1, Array.getElem_push_lt hlt', ← array_getD_eq_getElem acc hlt' HExpr.dummy]
        exact heq j hlt
      · have hje : j = i := by omega
        subst hje; subst hsz
        have hlt1 : acc.size < (acc.push (hOfExprMemo (src.getD acc.size (.bvar 0)) lc).1).size := by
          rw [Array.size_push]; exact Nat.lt_succ_self _
        rw [array_getD_eq_getElem _ hlt1, Array.getElem_push_eq]
        exact hhE
    · exact hlc1

theorem hLiftConstInfoMemo_spec {md : Mode} (ci : ConstantInfo md) {lc : LiftCache md}
    (hlc : lc.Sound) :
    (hLiftConstInfoMemo ci lc).1.Wf ∧
    (hLiftConstInfoMemo ci lc).1.toConstInfo = ci ∧
    (hLiftConstInfoMemo ci lc).2.Sound := by
  cases ci with
  | axiomInfo cv =>
    unfold hLiftConstInfoMemo
    obtain ⟨hW, hE, h1⟩ := hOfExprMemo_spec cv.type lc hlc
    exact ⟨hW, by simp [HConstInfo.toConstInfo, HConstantVal.toConstantVal, hE], h1⟩
  | defnInfo cv v h =>
    unfold hLiftConstInfoMemo
    obtain ⟨htW, htE, h1⟩ := hOfExprMemo_spec cv.type lc hlc
    obtain ⟨hvW, hvE, h2⟩ := hOfExprMemo_spec v (hOfExprMemo cv.type lc).2 h1
    exact ⟨⟨htW, hvW⟩, by simp [HConstInfo.toConstInfo, HConstantVal.toConstantVal, htE, hvE], h2⟩
  | thmInfo cv v =>
    unfold hLiftConstInfoMemo
    obtain ⟨htW, htE, h1⟩ := hOfExprMemo_spec cv.type lc hlc
    obtain ⟨hvW, hvE, h2⟩ := hOfExprMemo_spec v (hOfExprMemo cv.type lc).2 h1
    exact ⟨⟨htW, hvW⟩, by simp [HConstInfo.toConstInfo, HConstantVal.toConstantVal, htE, hvE], h2⟩
  | indInfo cv nP =>
    unfold hLiftConstInfoMemo
    obtain ⟨hW, hE, h1⟩ := hOfExprMemo_spec cv.type lc hlc
    exact ⟨hW, by simp [HConstInfo.toConstInfo, HConstantVal.toConstantVal, hE], h1⟩
  | ctorInfo cv nP nF =>
    unfold hLiftConstInfoMemo
    obtain ⟨hW, hE, h1⟩ := hOfExprMemo_spec cv.type lc hlc
    exact ⟨⟨hW, rfl, rfl⟩, by simp [HConstInfo.toConstInfo, HConstantVal.toConstantVal, hE], h1⟩
  | recInfo cv mI rP rules =>
    unfold hLiftConstInfoMemo
    obtain ⟨htW, htE, h1⟩ := hOfExprMemo_spec cv.type lc hlc
    obtain ⟨hrW, hrE, h2⟩ := hLiftRecRulesMemo_spec rules (hOfExprMemo cv.type lc).2 h1
    exact ⟨⟨⟨htW, hrW⟩, rfl⟩, by simp [HConstInfo.toConstInfo, HConstantVal.toConstantVal, htE, hrE], h2⟩
  | projInfo tbl =>
    unfold hLiftConstInfoMemo
    have hinitSz : (((Array.emptyWithCapacity tbl.bodies.size).push (HExpr.dummy (md := md))).pop).size = 0 := by simp
    obtain ⟨_, hbsW, hbsMap, h1⟩ := hLiftProjBodiesMemo_spec tbl.bodies tbl.bodies.size 0
      (((Array.emptyWithCapacity tbl.bodies.size).push (HExpr.dummy (md := md))).pop) lc
      (Nat.zero_add _) hinitSz
      (fun j => by rw [array_getD_of_ge _ (by omega) HExpr.dummy]; exact .bvar 0)
      (fun j hj => by omega) hlc
    refine ⟨hbsW, ?_, h1⟩
    simp only [HConstInfo.toConstInfo, ConstantInfo.projInfo.injEq]
    cases tbl with
    | mk sn lps nP ct nF ss bds gds off =>
      have hbd := hProjTable_toProjTable_bodies_eq
        { structName := sn, levelParams := lps, numParams := nP, ctor := ct, numFields := nF
          structSort := ss
          bodies := (hLiftProjBodiesMemo bds bds.size 0
            (((Array.emptyWithCapacity bds.size).push (HExpr.dummy (md := md))).pop) lc).1
          guards := gds, off := off }
      simp only [HProjTable.toProjTable] at hbd ⊢
      simp only [ProjTable.mk.injEq, true_and, and_true]
      exact hbd.trans hbsMap

private theorem hInsertListMemo_spec {md : Mode} :
    ∀ (cis : List (ConstantInfo md)) (ctx : FinalHEnv md) (slot : Nat) (lc : LiftCache md),
      FinalHEnvInv ctx →
      1 ≤ slot →
      slot + cis.length ≤ 1073741823 →
      (∀ k p, ctx.findSlot? k = some p → p.1.toNat < slot) →
      ctx.table.len.toNat + cis.length < 1073741823 →
      lc.Sound →
      let res := hInsertListMemo ctx slot cis lc
      FinalHEnvInv res.1 ∧
      res.1.natOps = ctx.natOps ∧
      res.1.hasNat = ctx.hasNat ∧ res.1.hasStr = ctx.hasStr ∧ res.1.hasPUnit = ctx.hasPUnit ∧
      res.1.table.len.toNat ≤ ctx.table.len.toNat + cis.length ∧
      (∀ k p, res.1.findSlot? k = some p → p.1.toNat < slot + cis.length) ∧
      (∀ k p, ctx.findSlot? k = some p → res.1.findSlot? k = some p) ∧
      (∀ k, ctx.findSlot? k = none →
        match cis.find? (·.name == k) with
        | some ci => ∃ p, res.1.findSlot? k = some p ∧ slot ≤ p.1.toNat ∧ p.1.toNat < slot + cis.length ∧ p.2.toConstInfo = ci
        | none => res.1.findSlot? k = none) ∧
      res.2.Sound
  | [], ctx, slot, lc, hinv, _, _, hbd, _, hlc =>
    ⟨hinv, rfl, rfl, rfl, rfl, Nat.le_refl _, fun k p hp => by simpa using hbd k p hp,
     fun _ _ hp => hp, fun _ hnone => hnone, hlc⟩
  | ci :: rest, ctx, slot, lc, hinv, hsPos, hbound, hbd, hlenBd, hlc => by
    unfold hInsertListMemo
    have hszCons : (ci :: rest).length = rest.length + 1 := rfl
    cases hf : ctx.findSlot? ci.name with
    | none =>
      rw [ite_eq_left (by simp [hf])]
      obtain ⟨hhW, hhTo, hlc1⟩ := hLiftConstInfoMemo_spec ci hlc
      have hnameEq : (hLiftConstInfoMemo ci lc).1.name = ci.name := by
        rw [← hhTo]; cases (hLiftConstInfoMemo ci lc).1 <;> rfl
      have hsLt : slot < 2 ^ 32 := by omega
      have hslotNat : (UInt32.ofNat slot).toNat = slot := u32_toNat_ofNat_of_lt hsLt
      obtain ⟨hinv1, hno1, hN1, hS1, hP1, hlen1, hself1, hother1⟩ :=
        FinalHEnv.insertSlot_spec hinv (by omega) hsPos hsLt (fun k p hp => by have := hbd k p hp; omega) hhW
      have hbd1 : ∀ k p, (ctx.insertSlot (UInt32.ofNat slot) (hLiftConstInfoMemo ci lc).1).findSlot? k = some p →
          p.1.toNat < slot + 1 := by
        intro k p hp
        by_cases heq : k = ci.name
        · subst heq; rw [← hnameEq, hself1] at hp; obtain rfl := Option.some.inj hp; rw [hslotNat]; omega
        · rw [hother1 k (hnameEq ▸ heq)] at hp; have := hbd k p hp; omega
      obtain ⟨hinv2, hno2, hN2, hS2, hP2, hlen2, hbd2, hpres2, hnew2, hlc2⟩ :=
        hInsertListMemo_spec rest _ (slot + 1) _ hinv1 (by omega) (by omega) hbd1 (by omega) hlc1
      refine ⟨hinv2, hno2.trans hno1, hN2.trans hN1, hS2.trans hS1, hP2.trans hP1,
        Nat.le_trans hlen2 (by omega),
        fun k p hp => by have := hbd2 k p hp; omega,
        fun k p hp => by
          have hne : k ≠ ci.name := fun heq => by rw [heq, hf] at hp; exact nomatch hp
          exact hpres2 k p (by rw [hother1 k (hnameEq ▸ hne)]; exact hp),
        fun k hkNone => ?_, hlc2⟩
      simp only [List.find?_cons]
      by_cases hck : ci.name = k
      · subst hck
        rw [beq_self_eq_true]; dsimp only
        have hp1 := hpres2 ci.name _ (hnameEq ▸ hself1)
        exact ⟨_, hp1, by rw [hslotNat]; exact Nat.le_refl _, by rw [hslotNat]; omega, hhTo⟩
      · have hbf : (ci.name == k) = false := beq_false_of_ne hck
        rw [hbf]
        have hkNone1 : (ctx.insertSlot (UInt32.ofNat slot) (hLiftConstInfoMemo ci lc).1).findSlot? k = none := by
          rw [hother1 k (by rw [hnameEq]; exact Ne.symm hck)]; exact hkNone
        have hn := hnew2 k hkNone1
        cases hr : rest.find? (·.name == k) with
        | some ci0 =>
          rw [hr] at hn; obtain ⟨p, hp, h1, h2, h3⟩ := hn
          exact ⟨p, hp, by omega, by omega, h3⟩
        | none => rw [hr] at hn; exact hn
    | some p0 =>
      rw [ite_eq_right (by simp [hf])]
      obtain ⟨hinv2, hno2, hN2, hS2, hP2, hlen2, hbd2, hpres2, hnew2, hlc2⟩ :=
        hInsertListMemo_spec rest ctx (slot + 1) lc hinv (by omega) (by omega)
          (fun k p hp => by have := hbd k p hp; omega) (by omega) hlc
      refine ⟨hinv2, hno2, hN2, hS2, hP2, by omega,
        fun k p hp => by have := hbd2 k p hp; omega, hpres2, fun k hkNone => ?_, hlc2⟩
      simp only [List.find?_cons]
      have hne : ci.name ≠ k := fun heq => by rw [heq, hkNone] at hf; exact nomatch hf
      rw [beq_false_of_ne hne]
      have hn := hnew2 k hkNone
      cases hr : rest.find? (·.name == k) with
      | some ci0 =>
        rw [hr] at hn; obtain ⟨p, hp, h1, h2, h3⟩ := hn
        exact ⟨p, hp, by omega, by omega, h3⟩
      | none => rw [hr] at hn; exact hn

theorem hOfEnvAndPlanned_spec {md : Mode} (natOps : Bool) (env₀ : Env md)
    (plannedNew : List (ConstantInfo md))
    (hlim : env₀.consts.length + plannedNew.length < 1073741800) :
    let res := hOfEnvAndPlanned natOps env₀ plannedNew
    FinalHEnvInv res.1 ∧
    res.1.natOps = natOps ∧
    (∀ k p, res.1.findSlot? k = some p → p.1.toNat ≤ env₀.consts.length + plannedNew.length) ∧
    HEnvAgree res.1 env₀.consts.length env₀ ∧
    FinalHCapsMatch res.1 env₀ ∧
    res.2.Sound := by
  unfold hOfEnvAndPlanned; dsimp only
  let total := env₀.consts.length + plannedNew.length
  have htotLe : total * 2 + 16 ≤ 2147483648 := by omega
  obtain ⟨m, hcapPow, _, hm31⟩ := nextPow2Loop_le_31 htotLe
  obtain ⟨hempInv, hempLen, hempNone⟩ := FinalHEnv.empty_inv (md := md) hcapPow hm31 natOps
  obtain ⟨hinv1, hno1, hN1, hS1, hP1, hlen1, hbd1, _, hnew1, hlc1⟩ :=
    hInsertListMemo_spec env₀.consts _ 1 (LiftCache.empty 16384) hempInv (Nat.le_refl 1) (by omega)
      (fun k p hp => by rw [hempNone k] at hp; exact nomatch hp)
      (by rw [hempLen]; omega) (LiftCache.empty_sound 16384)
  rcases h1R : hInsertListMemo (FinalHEnv.empty (FinalHEnv.nextPow2Loop 26 (total * 2 + 16) 256) natOps)
      1 env₀.consts (LiftCache.empty 16384) with ⟨ctx1, lc1⟩
  rw [h1R] at hinv1 hno1 hN1 hS1 hP1 hlen1 hbd1 hnew1 hlc1
  dsimp only at hinv1 hno1 hN1 hS1 hP1 hlen1 hbd1 hnew1 hlc1 ⊢
  obtain ⟨hinv2, hno2, hN2, hS2, hP2, _, hbd2, hpres2, hnew2, hlc2⟩ :=
    hInsertListMemo_spec plannedNew ctx1 (env₀.consts.length + 1) lc1 hinv1 (by omega) (by omega)
      (fun k p hp => by have := hbd1 k p hp; omega)
      (by rw [hempLen] at hlen1; omega) hlc1
  rcases h2R : hInsertListMemo ctx1 (env₀.consts.length + 1) plannedNew lc1 with ⟨ctx2, lc2⟩
  rw [h2R] at hinv2 hno2 hN2 hS2 hP2 hbd2 hpres2 hnew2 hlc2
  dsimp only at hinv2 hno2 hN2 hS2 hP2 hbd2 hpres2 hnew2 hlc2 ⊢
  have hag2 : HEnvAgree ctx2 env₀.consts.length env₀ := by
    refine ⟨fun k => ?_, fun k hci h => by
      rw [FinalHEnv.find?_eq] at h
      cases hf : ctx2.findSlot? k with
      | none => rw [hf] at h; exact nomatch h
      | some p => rw [hf] at h; obtain rfl := Option.some.inj h; exact hinv2.wf k p hf⟩
    unfold FinalHEnv.indexedFind? Env.find?
    have hn1 := hnew1 k (hempNone k)
    cases hf : env₀.consts.find? (·.name == k) with
    | some ci =>
      rw [hf] at hn1; obtain ⟨p, hp1, _, hlt1, hto1⟩ := hn1
      rw [hpres2 k p hp1]; dsimp only
      rw [ite_eq_left (Nat.ble_eq_true_of_le (by omega))]
      simp [hto1]
    | none =>
      rw [hf] at hn1
      have hn2 := hnew2 k hn1
      cases hfp : plannedNew.find? (·.name == k) with
      | none => rw [hfp] at hn2; rw [hn2]; rfl
      | some ci2 =>
        rw [hfp] at hn2; obtain ⟨p, hp2, hge2, _, _⟩ := hn2
        rw [hp2]; dsimp only
        rw [ite_eq_right (fun h => by have := Nat.le_of_ble_eq_true h; omega)]; rfl
  have hcaps2 : FinalHCapsMatch (ctx2.refreshCaps env₀.consts.length) env₀ := by
    have hcaps0 : FinalHCapsMatch ctx2 Env.empty := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hN2, hN1]; rfl
      · rw [hS2, hS1]; rfl
      · rw [hP2, hP1]; rfl
    exact FinalHCapsMatch.refresh (limit := 0)
      (EnvExt.mk (fun {_ _} h => by cases h) (fun {_ _ _} h => by cases h))
      ⟨fun k => by
        unfold FinalHEnv.indexedFind?
        cases hf : ctx2.findSlot? k with
        | none => rfl
        | some p =>
          dsimp only
          have := hinv2.pos k p hf
          rw [ite_eq_right (fun h => by have := Nat.le_of_ble_eq_true h; omega)]; rfl,
       hag2.2⟩ hag2 hcaps0
  refine ⟨FinalHEnv.refreshCaps_inv hinv2 env₀.consts.length,
    (FinalHEnv.refreshCaps_natOps ctx2 env₀.consts.length).trans (hno2.trans hno1),
    fun k p hp => by
      rw [FinalHEnv.refreshCaps_findSlot?] at hp
      have := hbd2 k p hp; omega,
    hag2.refreshCaps env₀.consts.length, hcaps2, hlc2⟩

/-! ## Section 3: Declaration-Boundary Guard Equivalences -/

private theorem indexedFind?_isSome_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (k : Key md) :
    (ctx.indexedFind? limit k).isSome = (env.find? k).isSome := by
  rw [← hag.1 k]; cases ctx.indexedFind? limit k <;> rfl

private theorem indexedFind?_isNone_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (k : Key md) :
    (ctx.indexedFind? limit k).isNone = (env.find? k).isNone := by
  rw [← hag.1 k]; cases ctx.indexedFind? limit k <;> rfl

theorem hConstsResolveAtFlags_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) {natOk strOk : Bool}
    (hnat : natOk = true → natLitSupported env = true)
    (hstr : strOk = true → strLitSupported env = true) :
    ∀ {e : HExpr md}, hConstsResolveAtFlags ctx limit natOk strOk e = true → e.toExpr.constsResolve env = true := by
  intro e
  induction e with
  | bvar _ _ _ | sort _ _ _ => intro _; rfl
  | lit _ _ l =>
    cases l with
    | natVal _ =>
      intro h; unfold hConstsResolveAtFlags at h
      obtain ⟨h1, h2, h3⟩ := constsResolve_natLit_of_supported (hnat h)
      simp only [HExpr.toExpr, Expr.constsResolve, h1, h2, h3, Bool.and_self]
    | strVal _ =>
      intro h; unfold hConstsResolveAtFlags at h
      obtain ⟨hn, h1, h2, h3, h4, h5, h6, h7⟩ := constsResolve_strLit_of_supported (hstr h)
      obtain ⟨hn1, hn2, hn3⟩ := constsResolve_natLit_of_supported hn
      simp only [HExpr.toExpr, Expr.constsResolve, hn1, hn2, hn3, h1, h2, h3, h4, h5, h6, h7, Bool.and_self]
  | const _ _ n _ =>
    intro h; unfold hConstsResolveAtFlags at h
    rw [FinalHEnv.hasAt_eq, indexedFind?_isSome_eq hag] at h; exact h
  | fvar _ _ _ ty ih => intro h; exact ih h
  | app _ _ f a ihf iha =>
    intro h; unfold hConstsResolveAtFlags at h; simp only [Bool.and_eq_true] at h
    simp only [HExpr.toExpr, Expr.constsResolve, ihf h.1, iha h.2, Bool.and_self]
  | lam _ _ ty b _ iht ihb =>
    intro h; unfold hConstsResolveAtFlags at h; simp only [Bool.and_eq_true] at h
    simp only [HExpr.toExpr, Expr.constsResolve, iht h.1, ihb h.2, Bool.and_self]
  | forallE _ _ ty b _ iht ihb =>
    intro h; unfold hConstsResolveAtFlags at h; simp only [Bool.and_eq_true] at h
    simp only [HExpr.toExpr, Expr.constsResolve, iht h.1, ihb h.2, Bool.and_self]
  | letE _ _ ty v b _ iht ihv ihb =>
    intro h; unfold hConstsResolveAtFlags at h; simp only [Bool.and_eq_true] at h
    simp only [HExpr.toExpr, Expr.constsResolve, iht h.1.1, ihv h.1.2, ihb h.2, Bool.and_self]
  | proj _ _ sn _ sub ihs =>
    intro h; unfold hConstsResolveAtFlags at h
    simp only [Bool.and_eq_true, FinalHEnv.hasAt_eq, indexedFind?_isSome_eq hag] at h
    simp only [HExpr.toExpr, Expr.constsResolve, h.1, ihs h.2, Bool.and_self]

theorem hConstsResolveAt_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) {e : HExpr md}
    (h : hConstsResolveAt ctx limit e = true) : e.toExpr.constsResolve env = true :=
  hConstsResolveAtFlags_sound hag (fun hn => natLitSupportedAt_eq hag ▸ hn)
    (fun hs => strLitSupportedAt_eq hag ▸ hs) h

private def ResolveOp {md : Mode} (env : Env md) (e : HExpr md) (_ : Nat) (_ : HExpr md) (_ : Bool) : Prop :=
  e.toExpr.constsResolve env = true

private theorem hResolveRes_ite {md : Mode} {P : Prop} {Q : HExpr md → Nat → HExpr md → Bool → Prop}
    {c : Prop} [Decidable c] {x y : HResolveRes md}
    (ht : c → (x.ok = true → P) ∧ x.memo.OpOk Q)
    (hf : ¬c → (y.ok = true → P) ∧ y.memo.OpOk Q) :
    ((if c then x else y).ok = true → P) ∧ (if c then x else y).memo.OpOk Q := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact hf hc

private theorem hBoolMemoRes_ite {md : Mode} {P : Prop} {Q : HExpr md → Nat → HExpr md → Bool → Prop}
    {c : Prop} [Decidable c] {x y : HBoolMemoRes md}
    (ht : c → (x.ok = true → P) ∧ x.memo.OpOk Q)
    (hf : ¬c → (y.ok = true → P) ∧ y.memo.OpOk Q) :
    ((if c then x else y).ok = true → P) ∧ (if c then x else y).memo.OpOk Q := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact hf hc

private theorem hConstsResolveAtMemoGo_sound {md : Mode} {ctx : FinalHEnv md} {limit tag : Nat}
    {env : Env md} (hag : HEnvAgree ctx limit env) {natOk strOk : Bool}
    (hnat : natOk = true → natLitSupported env = true)
    (hstr : strOk = true → strLitSupported env = true) :
    ∀ {e : HExpr md} {sm : SubstMemo md}, e.Wf → sm.OpOk (ResolveOp env) →
      ((hConstsResolveAtMemoGo ctx limit tag natOk strOk e sm).ok = true → e.toExpr.constsResolve env = true) ∧
      (hConstsResolveAtMemoGo ctx limit tag natOk strOk e sm).memo.OpOk (ResolveOp env) := by
  intro e
  induction e with
  | bvar _ mm _ | sort _ mm _ =>
    intro sm _ hsm; unfold hConstsResolveAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨fun _ => rfl, hsm⟩
    · intro _; exact ⟨fun _ => rfl, hsm⟩
  | lit hh mm l =>
    intro sm _ hsm; unfold hConstsResolveAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨hConstsResolveAtFlags_sound hag hnat hstr, hsm⟩
    · intro _
      cases l with
      | natVal _ => exact ⟨fun h => hConstsResolveAtFlags_sound hag hnat hstr (e := .lit hh mm (.natVal _)) h, hsm⟩
      | strVal _ => exact ⟨fun h => hConstsResolveAtFlags_sound hag hnat hstr (e := .lit hh mm (.strVal _)) h, hsm⟩
  | const hh mm n us =>
    intro sm _ hsm; unfold hConstsResolveAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨hConstsResolveAtFlags_sound hag hnat hstr, hsm⟩
    · intro _; exact ⟨fun h => hConstsResolveAtFlags_sound hag hnat hstr (e := .const hh mm n us) h, hsm⟩
  | fvar hh mm idx ty ih =>
    intro sm heW hsm; unfold hConstsResolveAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨hConstsResolveAtFlags_sound hag hnat hstr, hsm⟩
    · intro _
      cases hg : sm.getHit (.fvar hh mm idx ty) tag with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
      | miss =>
        dsimp only
        obtain ⟨h1, hsm1⟩ := ih heW.inv_fvar hsm
        rcases hr : hConstsResolveAtMemoGo ctx limit tag natOk strOk ty sm with ⟨ok1, sm1⟩
        rw [hr] at h1 hsm1; dsimp only at h1 hsm1 ⊢
        cases ok1 with
        | false => exact ⟨(fun h => nomatch h), hsm1⟩
        | true =>
          have hok : (HExpr.fvar hh mm idx ty).toExpr.constsResolve env = true := h1 rfl
          exact ⟨fun _ => hok, sm1.set_opOk hsm1 heW hok⟩
  | app hh mm f a ihf iha =>
    intro sm heW hsm; unfold hConstsResolveAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨hConstsResolveAtFlags_sound hag hnat hstr, hsm⟩
    · intro _
      cases hg : sm.getHit (.app hh mm f a) tag with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
      | miss =>
        dsimp only
        obtain ⟨hf1, hsm1⟩ := ihf heW.inv_app.1 hsm
        rcases hr1 : hConstsResolveAtMemoGo ctx limit tag natOk strOk f sm with ⟨ok1, sm1⟩
        rw [hr1] at hf1 hsm1; dsimp only at hf1 hsm1 ⊢
        cases ok1 with
        | false => exact ⟨(fun h => nomatch h), hsm1⟩
        | true =>
          dsimp only
          obtain ⟨ha1, hsm2⟩ := iha heW.inv_app.2 hsm1
          rcases hr2 : hConstsResolveAtMemoGo ctx limit tag natOk strOk a sm1 with ⟨ok2, sm2⟩
          rw [hr2] at ha1 hsm2; dsimp only at ha1 hsm2 ⊢
          cases ok2 with
          | false => exact ⟨(fun h => nomatch h), hsm2⟩
          | true =>
            have hok : (HExpr.app hh mm f a).toExpr.constsResolve env = true := by
              simp only [HExpr.toExpr, Expr.constsResolve, hf1 rfl, ha1 rfl, Bool.and_self]
            exact ⟨fun _ => hok, sm2.set_opOk hsm2 heW hok⟩
  | lam hh mm ty b bm iht ihb =>
    intro sm heW hsm; unfold hConstsResolveAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨hConstsResolveAtFlags_sound hag hnat hstr, hsm⟩
    · intro _
      cases hg : sm.getHit (.lam hh mm ty b bm) tag with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
      | miss =>
        dsimp only
        obtain ⟨ht1, hsm1⟩ := iht heW.inv_lam.1 hsm
        rcases hr1 : hConstsResolveAtMemoGo ctx limit tag natOk strOk ty sm with ⟨ok1, sm1⟩
        rw [hr1] at ht1 hsm1; dsimp only at ht1 hsm1 ⊢
        cases ok1 with
        | false => exact ⟨(fun h => nomatch h), hsm1⟩
        | true =>
          dsimp only
          obtain ⟨hb1, hsm2⟩ := ihb heW.inv_lam.2 hsm1
          rcases hr2 : hConstsResolveAtMemoGo ctx limit tag natOk strOk b sm1 with ⟨ok2, sm2⟩
          rw [hr2] at hb1 hsm2; dsimp only at hb1 hsm2 ⊢
          cases ok2 with
          | false => exact ⟨(fun h => nomatch h), hsm2⟩
          | true =>
            have hok : (HExpr.lam hh mm ty b bm).toExpr.constsResolve env = true := by
              simp only [HExpr.toExpr, Expr.constsResolve, ht1 rfl, hb1 rfl, Bool.and_self]
            exact ⟨fun _ => hok, sm2.set_opOk hsm2 heW hok⟩
  | forallE hh mm ty b bm iht ihb =>
    intro sm heW hsm; unfold hConstsResolveAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨hConstsResolveAtFlags_sound hag hnat hstr, hsm⟩
    · intro _
      cases hg : sm.getHit (.forallE hh mm ty b bm) tag with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
      | miss =>
        dsimp only
        obtain ⟨ht1, hsm1⟩ := iht heW.inv_forallE.1 hsm
        rcases hr1 : hConstsResolveAtMemoGo ctx limit tag natOk strOk ty sm with ⟨ok1, sm1⟩
        rw [hr1] at ht1 hsm1; dsimp only at ht1 hsm1 ⊢
        cases ok1 with
        | false => exact ⟨(fun h => nomatch h), hsm1⟩
        | true =>
          dsimp only
          obtain ⟨hb1, hsm2⟩ := ihb heW.inv_forallE.2 hsm1
          rcases hr2 : hConstsResolveAtMemoGo ctx limit tag natOk strOk b sm1 with ⟨ok2, sm2⟩
          rw [hr2] at hb1 hsm2; dsimp only at hb1 hsm2 ⊢
          cases ok2 with
          | false => exact ⟨(fun h => nomatch h), hsm2⟩
          | true =>
            have hok : (HExpr.forallE hh mm ty b bm).toExpr.constsResolve env = true := by
              simp only [HExpr.toExpr, Expr.constsResolve, ht1 rfl, hb1 rfl, Bool.and_self]
            exact ⟨fun _ => hok, sm2.set_opOk hsm2 heW hok⟩
  | letE hh mm ty v b lm iht ihv ihb =>
    intro sm heW hsm; unfold hConstsResolveAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨hConstsResolveAtFlags_sound hag hnat hstr, hsm⟩
    · intro _
      cases hg : sm.getHit (.letE hh mm ty v b lm) tag with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
      | miss =>
        dsimp only
        obtain ⟨htW, hvW, hbW⟩ := heW.inv_letE
        obtain ⟨ht1, hsm1⟩ := iht htW hsm
        rcases hr1 : hConstsResolveAtMemoGo ctx limit tag natOk strOk ty sm with ⟨ok1, sm1⟩
        rw [hr1] at ht1 hsm1; dsimp only at ht1 hsm1 ⊢
        cases ok1 with
        | false => exact ⟨(fun h => nomatch h), hsm1⟩
        | true =>
          dsimp only
          obtain ⟨hv1, hsm2⟩ := ihv hvW hsm1
          rcases hr2 : hConstsResolveAtMemoGo ctx limit tag natOk strOk v sm1 with ⟨ok2, sm2⟩
          rw [hr2] at hv1 hsm2; dsimp only at hv1 hsm2 ⊢
          cases ok2 with
          | false => exact ⟨(fun h => nomatch h), hsm2⟩
          | true =>
            dsimp only
            obtain ⟨hb1, hsm3⟩ := ihb hbW hsm2
            rcases hr3 : hConstsResolveAtMemoGo ctx limit tag natOk strOk b sm2 with ⟨ok3, sm3⟩
            rw [hr3] at hb1 hsm3; dsimp only at hb1 hsm3 ⊢
            cases ok3 with
            | false => exact ⟨(fun h => nomatch h), hsm3⟩
            | true =>
              have hok : (HExpr.letE hh mm ty v b lm).toExpr.constsResolve env = true := by
                simp only [HExpr.toExpr, Expr.constsResolve, ht1 rfl, hv1 rfl, hb1 rfl, Bool.and_self]
              exact ⟨fun _ => hok, sm3.set_opOk hsm3 heW hok⟩
  | proj hh mm sn i sub ihs =>
    intro sm heW hsm; unfold hConstsResolveAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨hConstsResolveAtFlags_sound hag hnat hstr, hsm⟩
    · intro _
      cases hg : sm.getHit (.proj hh mm sn i sub) tag with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
      | miss =>
        dsimp only
        apply hResolveRes_ite
        · intro _; exact ⟨(fun h => nomatch h), hsm⟩
        · intro hsn
          have hsnT : (env.find? sn).isSome = true := by
            rw [← indexedFind?_isSome_eq hag, ← FinalHEnv.hasAt_eq]
            cases h0 : ctx.hasAt limit sn with
            | true => rfl
            | false => exact absurd (by simp [h0]) hsn
          obtain ⟨hs1, hsm1⟩ := ihs heW.inv_proj hsm
          rcases hr1 : hConstsResolveAtMemoGo ctx limit tag natOk strOk sub sm with ⟨ok1, sm1⟩
          rw [hr1] at hs1 hsm1; dsimp only at hs1 hsm1 ⊢
          cases ok1 with
          | false => exact ⟨(fun h => nomatch h), hsm1⟩
          | true =>
            have hok : (HExpr.proj hh mm sn i sub).toExpr.constsResolve env = true := by
              simp only [HExpr.toExpr, Expr.constsResolve, hsnT, hs1 rfl, Bool.and_self]
            exact ⟨fun _ => hok, sm1.set_opOk hsm1 heW hok⟩

theorem hConstsResolveAtC_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (hcaps : FinalHCapsMatch ctx env) {e : HExpr md} {c : CheckCache md}
    (heW : e.Wf) (hc : c.Ok env) :
    ((hConstsResolveAtC ctx limit e c).ok = true → e.toExpr.constsResolve env = true) ∧
    (hConstsResolveAtC ctx limit e c).cache.Ok env := by
  unfold hConstsResolveAtC; dsimp only
  have hnat : ctx.hasNat = true → natLitSupported env = true :=
    fun h => hcaps.1 ▸ h
  have hstr : ctx.hasStr = true → strLitSupported env = true :=
    fun h => hcaps.2.1 ▸ h
  by_cases hsm : hIsSmallMeta e.metaW = true
  · rw [ite_eq_left hsm]
    exact ⟨hConstsResolveAtFlags_sound hag hnat hstr, hc⟩
  · rw [ite_eq_right hsm]
    rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
    obtain ⟨hok, hsm'⟩ := hConstsResolveAtMemoGo_sound hag hnat hstr heW (sm.bump_opOk (ResolveOp env) hc.substOk)
    exact ⟨hok, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
      hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hsm'.baseInv, hc.internOk⟩⟩

theorem hAllExprsResolveAt_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) :
    ∀ {es : List (HExpr md)}, hAllExprsResolveAt ctx limit es = true →
      (es.map HExpr.toExpr).all (·.constsResolve env) = true
  | [], _ => rfl
  | e :: rest, h => by
    unfold hAllExprsResolveAt at h; simp only [Bool.and_eq_true] at h
    simp only [List.map_cons, List.all_cons, hConstsResolveAt_sound hag h.1,
      hAllExprsResolveAt_sound hag h.2, Bool.and_self]

theorem hAllNatOpEqsResolveAt_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) :
    ∀ {eqs : List (HExpr md × HExpr md)}, hAllNatOpEqsResolveAt ctx limit eqs = true →
      ∀ eq ∈ eqs, eq.1.toExpr.constsResolve env = true ∧ eq.2.toExpr.constsResolve env = true
  | [], _, _, hm => nomatch hm
  | eq :: rest, h, x, hx => by
    unfold hAllNatOpEqsResolveAt at h; simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨hConstsResolveAt_sound hag h.1.1, hConstsResolveAt_sound hag h.1.2⟩
    · exact hAllNatOpEqsResolveAt_sound hag h.2 x hrest

private theorem keyEqArr_eq_keyEqFO {md : Mode} (a b : Key md) : keyEqArr a b = keyEqFO a b := by
  rw [keyEqArr_eq, keyEqFO_eq]

private theorem hIndShapeHas_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (formers : List (Key md)) (k : Key md) :
    hIndShapeHas ctx limit formers k = ((env.find? k).isSome || formers.contains k) := by
  unfold hIndShapeHas; rw [indexedFind?_isSome_eq hag, keyListContainsFO_eq]

private def ShapeResolveOp {md : Mode} (env : Env md) (formers : List (Key md))
    (e : HExpr md) (_ : Nat) (_ : HExpr md) (_ : Bool) : Prop :=
  e.toExpr.constsResolveBy (fun k => (env.find? k).isSome || formers.contains k) = true

private theorem hConstsResolveShapeMemoGo_sound {md : Mode} {ctx : FinalHEnv md}
    {limit tag : Nat} {env : Env md} (hag : HEnvAgree ctx limit env) (formers : List (Key md)) :
    ∀ {e : HExpr md} {sm : SubstMemo md}, e.Wf → sm.OpOk (ShapeResolveOp env formers) →
      ((hConstsResolveShapeMemoGo ctx limit tag formers e sm).ok = true →
        e.toExpr.constsResolveBy (fun k => (env.find? k).isSome || formers.contains k) = true) ∧
      (hConstsResolveShapeMemoGo ctx limit tag formers e sm).memo.OpOk (ShapeResolveOp env formers) := by
  intro e
  induction e with
  | bvar _ _ _ | sort _ _ _ => intro sm _ hsm; exact ⟨fun _ => rfl, hsm⟩
  | lit _ _ l =>
    intro sm _ hsm; unfold hConstsResolveShapeMemoGo
    cases l with
    | natVal _ =>
      refine ⟨fun h => ?_, hsm⟩
      simp only [hIndShapeHas_eq hag] at h; exact h
    | strVal _ =>
      refine ⟨fun h => ?_, hsm⟩
      simp only [hIndShapeHas_eq hag] at h; exact h
  | const _ _ n _ =>
    intro sm _ hsm; unfold hConstsResolveShapeMemoGo
    refine ⟨fun h => ?_, hsm⟩
    rw [hIndShapeHas_eq hag] at h; exact h
  | fvar hh mm idx ty ih =>
    intro sm heW hsm; unfold hConstsResolveShapeMemoGo
    cases hg : sm.getHit (.fvar hh mm idx ty) tag with
    | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
    | miss =>
      dsimp only
      obtain ⟨h1, hsm1⟩ := ih heW.inv_fvar hsm
      rcases hr : hConstsResolveShapeMemoGo ctx limit tag formers ty sm with ⟨ok1, sm1⟩
      rw [hr] at h1 hsm1; dsimp only at h1 hsm1 ⊢
      cases ok1 with
      | false => exact ⟨(fun h => nomatch h), hsm1⟩
      | true =>
        have hok : (HExpr.fvar hh mm idx ty).toExpr.constsResolveBy
            (fun k => (env.find? k).isSome || formers.contains k) = true := h1 rfl
        exact ⟨fun _ => hok, sm1.set_opOk hsm1 heW hok⟩
  | app hh mm f a ihf iha =>
    intro sm heW hsm; unfold hConstsResolveShapeMemoGo
    cases hg : sm.getHit (.app hh mm f a) tag with
    | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
    | miss =>
      dsimp only
      obtain ⟨hf1, hsm1⟩ := ihf heW.inv_app.1 hsm
      rcases hr1 : hConstsResolveShapeMemoGo ctx limit tag formers f sm with ⟨ok1, sm1⟩
      rw [hr1] at hf1 hsm1; dsimp only at hf1 hsm1 ⊢
      cases ok1 with
      | false => exact ⟨(fun h => nomatch h), hsm1⟩
      | true =>
        dsimp only
        obtain ⟨ha1, hsm2⟩ := iha heW.inv_app.2 hsm1
        rcases hr2 : hConstsResolveShapeMemoGo ctx limit tag formers a sm1 with ⟨ok2, sm2⟩
        rw [hr2] at ha1 hsm2; dsimp only at ha1 hsm2 ⊢
        cases ok2 with
        | false => exact ⟨(fun h => nomatch h), hsm2⟩
        | true =>
          have hok : (HExpr.app hh mm f a).toExpr.constsResolveBy
              (fun k => (env.find? k).isSome || formers.contains k) = true := by
            simp only [HExpr.toExpr, Expr.constsResolveBy, hf1 rfl, ha1 rfl, Bool.and_self]
          exact ⟨fun _ => hok, sm2.set_opOk hsm2 heW hok⟩
  | lam hh mm ty b bm iht ihb =>
    intro sm heW hsm; unfold hConstsResolveShapeMemoGo
    cases hg : sm.getHit (.lam hh mm ty b bm) tag with
    | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
    | miss =>
      dsimp only
      obtain ⟨ht1, hsm1⟩ := iht heW.inv_lam.1 hsm
      rcases hr1 : hConstsResolveShapeMemoGo ctx limit tag formers ty sm with ⟨ok1, sm1⟩
      rw [hr1] at ht1 hsm1; dsimp only at ht1 hsm1 ⊢
      cases ok1 with
      | false => exact ⟨(fun h => nomatch h), hsm1⟩
      | true =>
        dsimp only
        obtain ⟨hb1, hsm2⟩ := ihb heW.inv_lam.2 hsm1
        rcases hr2 : hConstsResolveShapeMemoGo ctx limit tag formers b sm1 with ⟨ok2, sm2⟩
        rw [hr2] at hb1 hsm2; dsimp only at hb1 hsm2 ⊢
        cases ok2 with
        | false => exact ⟨(fun h => nomatch h), hsm2⟩
        | true =>
          have hok : (HExpr.lam hh mm ty b bm).toExpr.constsResolveBy
              (fun k => (env.find? k).isSome || formers.contains k) = true := by
            simp only [HExpr.toExpr, Expr.constsResolveBy, ht1 rfl, hb1 rfl, Bool.and_self]
          exact ⟨fun _ => hok, sm2.set_opOk hsm2 heW hok⟩
  | forallE hh mm ty b bm iht ihb =>
    intro sm heW hsm; unfold hConstsResolveShapeMemoGo
    cases hg : sm.getHit (.forallE hh mm ty b bm) tag with
    | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
    | miss =>
      dsimp only
      obtain ⟨ht1, hsm1⟩ := iht heW.inv_forallE.1 hsm
      rcases hr1 : hConstsResolveShapeMemoGo ctx limit tag formers ty sm with ⟨ok1, sm1⟩
      rw [hr1] at ht1 hsm1; dsimp only at ht1 hsm1 ⊢
      cases ok1 with
      | false => exact ⟨(fun h => nomatch h), hsm1⟩
      | true =>
        dsimp only
        obtain ⟨hb1, hsm2⟩ := ihb heW.inv_forallE.2 hsm1
        rcases hr2 : hConstsResolveShapeMemoGo ctx limit tag formers b sm1 with ⟨ok2, sm2⟩
        rw [hr2] at hb1 hsm2; dsimp only at hb1 hsm2 ⊢
        cases ok2 with
        | false => exact ⟨(fun h => nomatch h), hsm2⟩
        | true =>
          have hok : (HExpr.forallE hh mm ty b bm).toExpr.constsResolveBy
              (fun k => (env.find? k).isSome || formers.contains k) = true := by
            simp only [HExpr.toExpr, Expr.constsResolveBy, ht1 rfl, hb1 rfl, Bool.and_self]
          exact ⟨fun _ => hok, sm2.set_opOk hsm2 heW hok⟩
  | letE hh mm ty v b lm iht ihv ihb =>
    intro sm heW hsm; unfold hConstsResolveShapeMemoGo
    cases hg : sm.getHit (.letE hh mm ty v b lm) tag with
    | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
    | miss =>
      dsimp only
      obtain ⟨htW, hvW, hbW⟩ := heW.inv_letE
      obtain ⟨ht1, hsm1⟩ := iht htW hsm
      rcases hr1 : hConstsResolveShapeMemoGo ctx limit tag formers ty sm with ⟨ok1, sm1⟩
      rw [hr1] at ht1 hsm1; dsimp only at ht1 hsm1 ⊢
      cases ok1 with
      | false => exact ⟨(fun h => nomatch h), hsm1⟩
      | true =>
        dsimp only
        obtain ⟨hv1, hsm2⟩ := ihv hvW hsm1
        rcases hr2 : hConstsResolveShapeMemoGo ctx limit tag formers v sm1 with ⟨ok2, sm2⟩
        rw [hr2] at hv1 hsm2; dsimp only at hv1 hsm2 ⊢
        cases ok2 with
        | false => exact ⟨(fun h => nomatch h), hsm2⟩
        | true =>
          dsimp only
          obtain ⟨hb1, hsm3⟩ := ihb hbW hsm2
          rcases hr3 : hConstsResolveShapeMemoGo ctx limit tag formers b sm2 with ⟨ok3, sm3⟩
          rw [hr3] at hb1 hsm3; dsimp only at hb1 hsm3 ⊢
          cases ok3 with
          | false => exact ⟨(fun h => nomatch h), hsm3⟩
          | true =>
            have hok : (HExpr.letE hh mm ty v b lm).toExpr.constsResolveBy
                (fun k => (env.find? k).isSome || formers.contains k) = true := by
              simp only [HExpr.toExpr, Expr.constsResolveBy, ht1 rfl, hv1 rfl, hb1 rfl, Bool.and_self]
            exact ⟨fun _ => hok, sm3.set_opOk hsm3 heW hok⟩
  | proj hh mm sn i sub ihs =>
    intro sm heW hsm; unfold hConstsResolveShapeMemoGo
    apply hBoolMemoRes_ite
    · intro _; exact ⟨(fun h => nomatch h), hsm⟩
    · intro hsn
      have hsnT : ((env.find? sn).isSome || formers.contains sn) = true := by
        rw [← hIndShapeHas_eq hag]
        cases h0 : hIndShapeHas ctx limit formers sn with
        | true => rfl
        | false => exact absurd (by simp [h0]) hsn
      cases hg : sm.getHit (.proj hh mm sn i sub) tag with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
      | miss =>
        dsimp only
        obtain ⟨hs1, hsm1⟩ := ihs heW.inv_proj hsm
        rcases hr1 : hConstsResolveShapeMemoGo ctx limit tag formers sub sm with ⟨ok1, sm1⟩
        rw [hr1] at hs1 hsm1; dsimp only at hs1 hsm1 ⊢
        cases ok1 with
        | false => exact ⟨(fun h => nomatch h), hsm1⟩
        | true =>
          have hok : (HExpr.proj hh mm sn i sub).toExpr.constsResolveBy
              (fun k => (env.find? k).isSome || formers.contains k) = true := by
            simp only [HExpr.toExpr, Expr.constsResolveBy, hsnT, hs1 rfl, Bool.and_self]
          exact ⟨fun _ => hok, sm1.set_opOk hsm1 heW hok⟩

private theorem hIndShapeCtorsFresh_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env : Env md} (hag : HEnvAgree ctx limit env) (formers : List (Key md)) :
    ∀ ctors : List (Key md),
      hIndShapeCtorsFresh ctx limit formers ctors =
      ctors.all (fun c => (env.find? c).isNone && !formers.contains c)
  | [] => rfl
  | c :: rest => by
    unfold hIndShapeCtorsFresh
    rw [indexedFind?_isNone_eq hag, keyListContainsFO_eq, hIndShapeCtorsFresh_eq hag formers rest]
    simp only [List.all_cons, Bool.and_assoc]

private theorem hIndShapeBlockResolveC_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env : Env md} (hag : HEnvAgree ctx limit env) (formers : List (Key md)) :
    ∀ (block : List (ConstantInfo md)) (c : CheckCache md) (lc : LiftCache md),
      c.Ok env → lc.Sound →
      let res := hIndShapeBlockResolveC ctx limit formers block c lc
      (res.1 = true →
        block.all (fun ci => match ci with
          | .indInfo cv _ | .ctorInfo cv _ _ =>
            cv.type.constsResolveBy (fun k => (env.find? k).isSome || formers.contains k)
          | _ => true) = true) ∧
      res.2.1.Ok env ∧ res.2.2.Sound
  | [], c, lc, hc, hlc => ⟨fun _ => rfl, hc, hlc⟩
  | ci :: rest, c, lc, hc, hlc => by
    unfold hIndShapeBlockResolveC
    cases ci with
    | indInfo cv _ | ctorInfo cv _ _ =>
      obtain ⟨htyW, htyE, hlc1, hc1⟩ := hLiftExprIC_spec cv.type hlc hc
      rcases h1 : hLiftExprIC cv.type lc c with ⟨tyH, lc1, c1⟩
      simp only [h1] at htyW htyE hlc1 hc1 ⊢
      rcases c1 with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
      obtain ⟨hok, hsm1⟩ := hConstsResolveShapeMemoGo_sound (tag := 0) hag formers htyW
        (sm.bump_opOk (ShapeResolveOp env formers) hc1.substOk)
      rcases h2 : hConstsResolveShapeMemoGo ctx limit 0 formers tyH sm.bump with ⟨ok1, sm1⟩
      simp only [h2] at hok hsm1 ⊢
      have hc1' : (CheckCache.mk wc wcc wf inf iio ann deq lvl cty cval rb sm1 ic).Ok env :=
        ⟨hc1.whnfCoreOk, hc1.whnfCoreCheapOk, hc1.whnfOk, hc1.inferOk, hc1.inferIOOk, hc1.annotOk,
         hc1.defeqOk, hc1.lvlEquivOk, hc1.constTyOk, hc1.constValOk, hc1.ruleBodyOk, hsm1.baseInv, hc1.internOk⟩
      cases ok1 with
      | false => exact ⟨(fun h => nomatch h), hc1', hlc1⟩
      | true =>
        obtain ⟨hrest, hc2, hlc2⟩ := hIndShapeBlockResolveC_sound hag formers rest _ lc1 hc1' hlc1
        refine ⟨fun h => ?_, hc2, hlc2⟩
        simp only [List.all_cons, ← htyE, hok rfl, hrest h, Bool.and_self]
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
      obtain ⟨hrest, hc2, hlc2⟩ := hIndShapeBlockResolveC_sound hag formers rest c lc hc hlc
      exact ⟨fun h => by simp only [List.all_cons, Bool.true_and]; exact hrest h, hc2, hlc2⟩

theorem hIndShapeOkC_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (block : List (ConstantInfo md))
    {c : CheckCache md} {lc : LiftCache md} (hc : c.Ok env) (hlc : lc.Sound) :
    let res := hIndShapeOkC ctx limit block c lc
    (res.1 = true → indShapeOk env.find? block = true) ∧
    res.2.1.Ok env ∧ res.2.2.Sound := by
  unfold hIndShapeOkC; dsimp only
  by_cases hpre : (!(hIndShapeCtorsFresh ctx limit (indFormerNamesFO block) (indCtorNamesFO block) &&
      keysNodupFO (indCtorNamesFO block))) = true
  · rw [ite_eq_left hpre]; exact ⟨(fun h => nomatch h), hc, hlc⟩
  · rw [ite_eq_right hpre]
    have hpreT : (hIndShapeCtorsFresh ctx limit (indFormerNamesFO block) (indCtorNamesFO block) &&
        keysNodupFO (indCtorNamesFO block)) = true := by
      cases h0 : (hIndShapeCtorsFresh ctx limit (indFormerNamesFO block) (indCtorNamesFO block) &&
          keysNodupFO (indCtorNamesFO block)) with
      | true => rfl
      | false => exact absurd (by simp [h0]) hpre
    simp only [Bool.and_eq_true, hIndShapeCtorsFresh_eq hag, keysNodupFO_eq,
      indFormerNamesFO_eq, indCtorNamesFO_eq] at hpreT
    obtain ⟨hblk, hc', hlc'⟩ := hIndShapeBlockResolveC_sound hag (indFormerNamesFO block) block c lc hc hlc
    refine ⟨fun h => ?_, hc', hlc'⟩
    unfold indShapeOk
    simp only [Bool.and_eq_true, hpreT.1, hpreT.2, and_true]
    have hblk' := hblk h
    rw [indFormerNamesFO_eq] at hblk'
    have hshEq : (fun k => (env.find? k).isSome || (indFormerNames block).contains k) =
        indShapeHas env.find? block := rfl
    rw [hshEq] at hblk'
    clear hpre hpreT hblk hc' hlc' h hshEq
    revert hblk'
    generalize indShapeHas env.find? block = f
    induction block with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hx
      cases x <;> simp only [List.all_cons, Bool.and_eq_true, Bool.true_and] at hx ⊢
      · exact ih hx
      · exact ih hx
      · exact ih hx
      · exact ⟨hx.1, ih hx.2⟩
      · exact ⟨hx.1, ih hx.2⟩
      · exact ih hx
      · exact ih hx

private theorem hOptIsEqA_eq {md : Mode} (o : Option (HConstInfo md)) :
    hOptIsEqA o = optIsEqAFO (o.map HConstInfo.toConstInfo) := by
  cases o <;> rfl

theorem hStdAxiomOk_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (cvA : ConstantVal md) :
    hStdAxiomOk ctx limit cvA = stdAxiomOk env cvA := by
  have hstd := stdAxiomOkIdx_eq (mkTrieOfEnv_agree env) cvA
  rw [← hstd]
  unfold hStdAxiomOk stdAxiomOkIdx
  simp only [keyEqArr_eq_keyEqFO, hOptIsEqA_eq, mkTrieOfEnv_agree env, ← hag.1]
  by_cases hp : keyEqFO cvA.name propextName = true
  · rw [ite_eq_left hp, ite_eq_left hp]
    cases ctx.indexedFind? limit iffName with
    | none => simp
    | some c1 =>
      cases c1 <;> try simp [HConstInfo.toConstInfo]
      cases ctx.indexedFind? limit iffIntroName with
      | none => simp
      | some c2 =>
        cases c2 <;> try simp [HConstInfo.toConstInfo]
        cases ctx.indexedFind? limit iffRecName with
        | none => simp
        | some c3 => cases c3 <;> simp [HConstInfo.toConstInfo, HConstantVal.toConstantVal]
  · rw [ite_eq_right hp, ite_eq_right hp]
    by_cases hc : keyEqFO cvA.name choiceName = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      cases ctx.indexedFind? limit nonemptyName with
      | none => simp
      | some c1 =>
        cases c1 <;> try simp [HConstInfo.toConstInfo]
        cases ctx.indexedFind? limit nonemptyIntroName with
        | none => simp
        | some c2 =>
          cases c2 <;> try simp [HConstInfo.toConstInfo]
          cases ctx.indexedFind? limit nonemptyRecName with
          | none => simp
          | some c3 => cases c3 <;> simp [HConstInfo.toConstInfo, HConstantVal.toConstantVal]
    · rw [ite_eq_right hc, ite_eq_right hc]

private theorem hIsConstNil_eq {md : Mode} (k : Key md) (e : HExpr md) :
    hIsConstNil k e = (e.toExpr == Expr.const k []) := by
  cases e with
  | const _ _ n us =>
    cases us with
    | nil =>
      rw [hIsConstNil, keyEqArr_eq]
      by_cases h : n = k
      · subst h; simp [HExpr.toExpr]
      · have h1 : (n == k) = false := beq_false_of_ne h
        have h2 : (Expr.const n [] == Expr.const k []) = false :=
          beq_false_of_ne (fun heq => h (Expr.const.inj heq).1)
        simp [HExpr.toExpr, h1, h2]
    | cons _ _ => simp [hIsConstNil, HExpr.toExpr]
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    simp [hIsConstNil, HExpr.toExpr]

private theorem hIsSortOne_eq {md : Mode} (e : HExpr md) :
    hIsSortOne e = (e.toExpr == Expr.sort (.succ .zero)) := by
  cases e with
  | sort _ _ u =>
    cases u with
    | succ v => cases v <;> simp [hIsSortOne, HExpr.toExpr]
    | _ => simp [hIsSortOne, HExpr.toExpr]
  | bvar _ _ _ | fvar _ _ _ _ | const _ _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    simp [hIsSortOne, HExpr.toExpr]

private theorem hNatOpCod_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (c : Key md) (e : HExpr md) :
    hNatOpCod ctx limit c e = natOpCodIdx (mkTrieOfEnv env) 0 c e.toExpr := by
  unfold hNatOpCod natOpCodIdx
  simp only [keyEqArr_eq_keyEqFO, hIsConstNil_eq, mkTrieOfEnv_agree env, ← hag.1]
  cases ctx.indexedFind? limit boolName with
  | none => simp
  | some ci =>
    cases ci <;> simp [HConstInfo.toConstInfo, HConstantVal.toConstantVal, HConstInfo.toConstantVal,
      HProjTable.toProjTable, ConstantInfo.toConstantVal, hIsSortOne_eq]

private theorem hNatOpTyPinned_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (c : Key md) (ty : HExpr md) :
    hNatOpTyPinned ctx limit c ty = natOpTyPinnedIdx (mkTrieOfEnv env) 0 c ty.toExpr := by
  unfold hNatOpTyPinned natOpTyPinnedIdx
  simp only [keyEqArr_eq_keyEqFO]
  by_cases hp : keyEqFO c natPredName = true
  · rw [ite_eq_left hp, ite_eq_left hp]
    cases ty with
    | forallE _ _ dom body _ => simp [HExpr.toExpr, hIsConstNil_eq, hNatOpCod_eq hag]
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
    | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => rfl
  · rw [ite_eq_right hp, ite_eq_right hp]
    cases ty with
    | forallE _ _ dom inner _ =>
      simp only [HExpr.toExpr, hIsConstNil_eq]
      cases inner with
      | forallE _ _ dom2 body _ => simp [HExpr.toExpr, hIsConstNil_eq, hNatOpCod_eq hag]
      | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
      | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => simp [HExpr.toExpr]
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
    | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => rfl

private theorem hNatOpStoredOk_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (n : Key md) :
    hNatOpStoredOk ctx limit n = natOpStoredOkIdx (mkTrieOfEnv env) 0 n := by
  unfold hNatOpStoredOk natOpStoredOkIdx
  rw [mkTrieOfEnv_agree env, ← hag.1]
  cases ctx.indexedFind? limit n with
  | none => rfl
  | some ci =>
    cases ci with
    | defnInfo cv _ _ => simp [HConstInfo.toConstInfo, HConstantVal.toConstantVal, hNatOpTyPinned_eq hag]
    | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ | projInfo _ => rfl

theorem hAllNatOpStoredOk_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (ns : List (Key md)) :
    hAllNatOpStoredOk ctx limit ns = ns.all (natOpStoredOk env) := by
  rw [← allNatOpStoredOkIdx_eq (mkTrieOfEnv_agree env)]
  induction ns with
  | nil => rfl
  | cons n rest ih =>
    unfold hAllNatOpStoredOk allNatOpStoredOkIdx
    rw [hNatOpStoredOk_eq hag, ih]

private theorem hAllNatOpDefsEmpty_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (ns : List (Key md)) :
    hAllNatOpDefsEmpty ctx limit ns = allNatOpDefsEmptyIdx (mkTrieOfEnv env) 0 ns := by
  induction ns with
  | nil => rfl
  | cons n rest ih =>
    unfold hAllNatOpDefsEmpty allNatOpDefsEmptyIdx
    rw [ih, mkTrieOfEnv_agree env, ← hag.1]
    cases ctx.indexedFind? limit n with
    | none => rfl
    | some ci => cases ci <;> rfl

theorem hNatOpGuard_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (c : Key md) :
    hNatOpGuard ctx limit c = natOpGuard env c := by
  rw [← natOpGuardIdx_eq (mkTrieOfEnv_agree env)]
  unfold hNatOpGuard natOpGuardIdx
  simp only [natLitSupportedAt_eq hag, natLitSupportedIdx_eq (mkTrieOfEnv_agree env),
    hAllNatOpDefsEmpty_eq hag, keyEqArr_eq_keyEqFO, mkTrieOfEnv_agree env, ← hag.1]
  cases ctx.indexedFind? limit boolTrueName with
  | none => simp
  | some c1 =>
    dsimp only [Option.map_some]
    rw [← c1.toConstInfo_toConstantVal]
    cases ctx.indexedFind? limit boolFalseName with
    | none => simp
    | some c2 => dsimp only [Option.map_some]; rw [← c2.toConstInfo_toConstantVal]; rfl

theorem hDivModEnvGuard_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (c : Key md) :
    hDivModEnvGuard ctx limit c = divModEnvGuard env c := by
  rw [← divModEnvGuardIdx_eq (mkTrieOfEnv_agree env)]
  unfold hDivModEnvGuard divModEnvGuardIdx
  simp only [hNatOpGuard_eq hag, natOpGuardIdx_eq (mkTrieOfEnv_agree env),
    hAllNatOpStoredOk_eq hag, allNatOpStoredOkIdx_eq (mkTrieOfEnv_agree env),
    natOpDepsFO_eq, hOptIsEqA_eq, mkTrieOfEnv_agree env, ← hag.1]
  cases ctx.indexedFind? limit boolTrueName with
  | none => simp
  | some c1 =>
    cases ctx.indexedFind? limit boolFalseName with
    | none => simp
    | some c2 =>
      cases c1 <;> cases c2 <;> simp [HConstInfo.toConstInfo, HConstantVal.toConstantVal,
        HConstInfo.toConstantVal, ConstantInfo.toConstantVal, hIsConstNil_eq]

theorem hAddedNoBackAux_spec {md : Mode} {ctx : FinalHEnv md} {limit : Nat} :
    ∀ {added : List (ConstantInfo md)},
      hAddedNoBackAux ctx limit added = true →
      ∀ ci ∈ added, hAddedNoBackAuxOne ctx limit ci = true
  | [], _, _, h => nomatch h
  | c :: rest, h, x, hx => by
    unfold hAddedNoBackAux at h; simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hr
    · exact h.1
    · exact hAddedNoBackAux_spec h.2 x hr

theorem hAddedRecCtorsOk_spec {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) :
    ∀ {added : List (ConstantInfo md)},
      hAddedRecCtorsOk ctx limit added = true →
      ∀ c ∈ added, ∀ cv mI rP rules, c = .recInfo cv mI rP rules →
        ∀ rl ∈ rules, (env.find? rl.ctor).isSome = true
  | [], _, _, h, _, _, _, _, _, _, _ => nomatch h
  | x :: rest, h, c, hc, cv, mI, rP, rules, hrec, rl, hrl => by
    unfold hAddedRecCtorsOk at h; simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hr
    · subst hrec
      have hgo : ∀ {rs : List (RecRule md)},
          hAllRecRulesCtorsResolve ctx limit rs = true → rl ∈ rs → (env.find? rl.ctor).isSome = true := by
        intro rs; induction rs with
        | nil => intro _ hm; exact nomatch hm
        | cons y ys ihy =>
          intro hy hm; unfold hAllRecRulesCtorsResolve at hy
          simp only [Bool.and_eq_true, indexedFind?_isSome_eq hag] at hy
          rcases List.mem_cons.mp hm with rfl | hys; exact hy.1; exact ihy hy.2 hys
      exact hgo h.1 hrl
    · exact hAddedRecCtorsOk_spec hag h.2 c hr cv mI rP rules hrec rl hrl

theorem RecCtorsResolved.of_hAdded {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env env' : Env md} (hag' : HEnvAgree ctx limit env') (hrc : RecCtorsResolved env)
    {added : List (ConstantInfo md)} (hsplit : env'.consts = added ++ env.consts)
    (hkeep : ∀ k, (env.find? k).isSome = true → (env'.find? k).isSome = true)
    (hok : hAddedRecCtorsOk ctx limit added = true) : RecCtorsResolved env' := by
  intro c hc cv mI rP rules hrec rl hrl
  rw [hsplit] at hc
  rcases List.mem_append.mp hc with hnew | hold
  · exact hAddedRecCtorsOk_spec hag' hok c hnew cv mI rP rules hrec rl hrl
  · exact hkeep rl.ctor (hrc c hold cv mI rP rules hrec rl hrl)

/-! ## Section 4: Persistent-Trie Inductive Checkers Equal `checkNativeFast` / `checkModeledFO` -/

theorem overlayListChrono_eq {md : Mode} :
    ∀ (trie : FinalTrie md) (cis : List (ConstantInfo md)),
      overlayListChrono trie cis = trie.overlayList cis.reverse
  | trie, [] => rfl
  | trie, ci :: rest => by
    unfold overlayListChrono
    rw [overlayListChrono_eq, List.reverse_cons]
    have hgo : ∀ (t : FinalTrie md) (l : List (ConstantInfo md)) (x : ConstantInfo md),
        (t.overlay x).overlayList l = t.overlayList (l ++ [x]) := by
      intro t l x; induction l with
      | nil => rfl
      | cons y ys ih => simp only [List.cons_append, FinalTrie.overlayList, ih]
    exact hgo trie rest.reverse ci

theorem mkTrieOfEnv_append {md : Mode} (env : Env md) (added : List (ConstantInfo md)) :
    mkTrieOfEnv ⟨added ++ env.consts⟩ = overlayListChrono (mkTrieOfEnv env) added.reverse := by
  rw [overlayListChrono_eq, List.reverse_reverse]
  unfold mkTrieOfEnv
  induction added with
  | nil => rfl
  | cons ci rest ih =>
    simp only [List.cons_append, FinalTrie.overlayList, ih]

private theorem consBlockIndsFO_append {md : Mode} (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) (a b : List (ConstantInfo md)),
      consBlockIndsFO p₁ isRec cvTas i ⟨a ++ b⟩ =
        ⟨(consBlockIndsFO p₁ isRec cvTas i ⟨a⟩).consts ++ b⟩
  | [], _, _, _ => rfl
  | cvTa :: rest, i, a, b =>
    consBlockIndsFO_append p₁ isRec rest (i + 1) (.indInfo cvTa (blockCapsAtFO p₁ i isRec) :: a) b

private theorem checkBlockIndsFast_append {md : Mode} {env : Env md} {trie : FinalTrie md}
    {p : BlockParts md} {isRec natOps : Bool} {e₁ : Env md} {cvTas : List (ConstantVal md)}
    {p₁ : BlockShape md}
    (h : checkBlockIndsFast Env.empty trie p isRec natOps = .ok (e₁, cvTas, p₁)) :
    checkBlockIndsFast env trie p isRec natOps = .ok (⟨e₁.consts ++ env.consts⟩, cvTas, p₁) := by
  unfold checkBlockIndsFast at h ⊢
  cases hm : p.members with
  | nil => simp [hm] at h
  | cons ms0 rest =>
    simp only [hm] at h ⊢
    cases ht : checkBlockTeleFast trie p.nP ms0 natOps with
    | error _ => simp [ht] at h
    | ok r0 =>
      simp only [ht] at h ⊢
      cases hr : checkBlockTelesFast trie p.nP natOps rest with
      | error _ => simp [hr] at h
      | ok cvs =>
        simp only [hr] at h ⊢
        cases ha : checkBlockAgreeFast trie p.nP r0.1 r0.2 natOps cvs with
        | error _ => simp [ha] at h
        | ok _ =>
          simp only [ha] at h ⊢
          have hEq := SilentM.ok.inj h
          have he₁ := congrArg Prod.fst hEq
          have hcv := congrArg (fun x => x.2.1) hEq
          have hp₁ := congrArg (fun x => x.2.2) hEq
          subst he₁; subst hcv; subst hp₁
          have happ := consBlockIndsFO_append (blockWithSortFO p.toBlockShape r0.2) isRec
            (r0.1 :: mapCVPairFstFO cvs) 0 [] env.consts
          simp only [List.nil_append] at happ
          dsimp only
          exact congrArg (fun x => SilentM.ok (x, r0.1 :: mapCVPairFstFO cvs,
            blockWithSortFO p.toBlockShape r0.2)) happ

private theorem consSumCtors_append {md : Mode} (nP : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)) (a b : List (ConstantInfo md)),
      consSumCtors nP cs ⟨a ++ b⟩ = ⟨(consSumCtors nP cs ⟨a⟩).consts ++ b⟩
  | [], _, _ => rfl
  | c :: rest, a, b => consSumCtors_append nP rest (.ctorInfo c.1 nP c.2 :: a) b

private theorem consBlockCtors_append {md : Mode} (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) (a b : List (ConstantInfo md)),
      consBlockCtors nP css ⟨a ++ b⟩ = ⟨(consBlockCtors nP css ⟨a⟩).consts ++ b⟩
  | [], _, _ => rfl
  | cs :: rest, a, b => by
    unfold consBlockCtors
    rw [consSumCtors_append nP cs a b]
    exact consBlockCtors_append nP rest (consSumCtors nP cs ⟨a⟩).consts b

private theorem consBlockRecsTIdx_append {md : Mode} (trie : FinalTrie md) (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md)))
      (a b : List (ConstantInfo md)),
      consBlockRecsTIdx trie p m out ⟨a ++ b⟩ =
        ⟨(consBlockRecsTIdx trie p m out ⟨a⟩).consts ++ b⟩
  | _, [], _, _ => rfl
  | m, (cv, M, rhss) :: rest, a, b =>
    consBlockRecsTIdx_append trie p (m + 1) rest
      (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
        (tgtStoredRulesIdx trie cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss) :: a) b

private theorem checkStructProjTableTrie_eq {md : Mode} (env : Env md) (added : List (ConstantInfo md))
    (T C : Key md) (lps : List LevelParam) (nP nF : Nat) (resSort : Level)
    (guards : List Level) (off : Nat) (cvCa : ConstantVal md) :
    match checkStructProjTableTrie (mkTrieOfEnv ⟨added ++ env.consts⟩) T C lps nP nF resSort guards off cvCa added,
          checkStructProjTableFast T C lps nP nF resSort guards off cvCa ⟨added ++ env.consts⟩ with
    | .ok added', .ok env' => env' = ⟨added' ++ env.consts⟩
    | .error _, .error _ => True
    | _, _ => False := by
  unfold checkStructProjTableTrie checkStructProjTableFast; dsimp only
  cases structProjBodiesFO T nP nF cvCa.type with
  | none => trivial
  | some bodies =>
    dsimp only
    by_cases h1 : (!(Nat.beq bodies.size nF && allProjBodyOkIdx lps (mkTrieOfEnv ⟨added ++ env.consts⟩) nP bodies.toList)) = true
    · rw [ite_eq_left h1, ite_eq_left h1]; trivial
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : (!allProjFnFreeIdx (mkTrieOfEnv ⟨added ++ env.consts⟩) T nF) = true
      · rw [ite_eq_left h2, ite_eq_left h2]; trivial
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : (indexedFind? (mkTrieOfEnv ⟨added ++ env.consts⟩) 0 (projTableName T)).isSome = true
        · rw [ite_eq_left h3, ite_eq_left h3]; trivial
        · rw [ite_eq_right h3, ite_eq_right h3]; rfl

private theorem checkBlockTablesTrie_sound {md : Mode} (p : BlockShape md) (lps : List LevelParam)
    (env : Env md) :
    ∀ (ms : List (MemberShape md)) (ctorsAss : List (List (ConstantVal md × Nat)))
      (sortsss : List (List (List Level))) (added added' : List (ConstantInfo md)),
      checkBlockTablesTrie p lps ms ctorsAss sortsss
        (mkTrieOfEnv ⟨added ++ env.consts⟩) added = .ok added' →
      checkBlockTablesFast p lps ms ctorsAss sortsss ⟨added ++ env.consts⟩ =
        .ok ⟨added' ++ env.consts⟩
  | [], _, _, added, added', h => by
    unfold checkBlockTablesTrie at h; obtain rfl := SilentM.ok.inj h; rfl
  | ms :: restM, ctorsAss, sortsss, added, added', h => by
    cases ctorsAss with
    | nil =>
      simp only [checkBlockTablesTrie] at h; obtain rfl := SilentM.ok.inj h; rfl
    | cons ctorsA restC =>
      cases sortsss with
      | nil =>
        simp only [checkBlockTablesTrie] at h; obtain rfl := SilentM.ok.inj h; rfl
      | cons sortss restS =>
        cases ctorsA with
        | nil =>
          simp only [checkBlockTablesTrie, checkBlockTablesFast] at h ⊢
          exact checkBlockTablesTrie_sound p lps env restM restC restS added added' h
        | cons cA restCA =>
          cases restCA with
          | cons _ _ =>
            simp only [checkBlockTablesTrie, checkBlockTablesFast] at h ⊢
            exact checkBlockTablesTrie_sound p lps env restM restC restS added added' h
          | nil =>
            cases sortss with
            | nil =>
              simp only [checkBlockTablesTrie, checkBlockTablesFast] at h ⊢
              exact checkBlockTablesTrie_sound p lps env restM restC restS added added' h
            | cons sorts restSO =>
              cases restSO with
              | cons _ _ =>
                simp only [checkBlockTablesTrie, checkBlockTablesFast] at h ⊢
                exact checkBlockTablesTrie_sound p lps env restM restC restS added added' h
              | nil =>
                simp only [checkBlockTablesTrie, checkBlockTablesFast] at h ⊢
                by_cases hn0 : Nat.beq ms.nIdx 0 = true
                · rw [ite_eq_left hn0] at h ⊢
                  have hproj := checkStructProjTableTrie_eq env added ms.cvT.name cA.1.name lps
                    p.nP cA.2 p.resSort (structProjGuardsFO cA.1.type p.nP cA.2 sorts) 1 cA.1
                  cases h1 : checkStructProjTableTrie (mkTrieOfEnv ⟨added ++ env.consts⟩)
                      ms.cvT.name cA.1.name lps p.nP cA.2 p.resSort
                      (structProjGuardsFO cA.1.type p.nP cA.2 sorts) 1 cA.1 added with
                  | error _ => rw [h1] at h; exact nomatch h
                  | ok added1 =>
                    rw [h1] at h hproj
                    cases h2 : checkStructProjTableFast ms.cvT.name cA.1.name lps p.nP cA.2
                        p.resSort (structProjGuardsFO cA.1.type p.nP cA.2 sorts) 1 cA.1
                        ⟨added ++ env.consts⟩ with
                    | error _ => rw [h2] at hproj; exact False.elim hproj
                    | ok env1 =>
                      rw [h2] at hproj
                      rw [hproj]
                      unfold checkStructProjTableTrie at h1
                      cases hpb : structProjBodiesFO ms.cvT.name p.nP cA.2 cA.1.type with
                      | none => simp only [hpb] at h1; exact nomatch h1
                      | some bodies =>
                        simp only [hpb] at h1
                        split at h1; · exact nomatch h1
                        split at h1; · exact nomatch h1
                        split at h1; · exact nomatch h1
                        obtain rfl := SilentM.ok.inj h1
                        dsimp only at h
                        exact checkBlockTablesTrie_sound p lps env restM restC restS _ added' h
                · rw [ite_eq_right hn0] at h ⊢
                  exact checkBlockTablesTrie_sound p lps env restM restC restS added added' h

/-- Exact equivalence between O(block) `checkBlockWithTrie` and W9's `UniformFast.checkBlockFast`. -/
theorem checkBlockWithTrie_sound {md : Mode} {env : Env md} {block : List (ConstantInfo md)}
    {p₀ : BlockParts md} {natOps : Bool} {added : List (ConstantInfo md)}
    (h : checkBlockWithTrie (mkTrieOfEnv env) block p₀ natOps = .ok added) :
    checkBlockFast env block p₀ natOps = .ok ⟨added ++ env.consts⟩ := by
  unfold checkBlockWithTrie at h
  unfold checkBlockFast checkBlockPassFast checkBlockTailFast
  dsimp only at h ⊢
  by_cases h1 : (!(keysNodupFO (mapCtorNames (blockAllCtorsFO p₀.members)) &&
      keysNodupFO (blockMemberNamesFO p₀.members))) = true
  · rw [ite_eq_left h1] at h; exact nomatch h
  rw [ite_eq_right h1] at h ⊢
  by_cases h2 : (keyListContainsFO (blockMemberNamesFO p₀.members) boolTrueName ||
      keyListContainsFO (blockMemberNamesFO p₀.members) boolFalseName) = true
  · rw [ite_eq_left h2] at h; exact nomatch h
  rw [ite_eq_right h2] at h ⊢
  cases hi : checkBlockIndsFast Env.empty (mkTrieOfEnv env) p₀ (blockRawRecFO p₀) natOps with
  | error _ => rw [hi] at h; exact nomatch h
  | ok r1 =>
    obtain ⟨added₁, cvTas, p₁⟩ := r1
    rw [hi] at h
    rw [checkBlockIndsFast_append (env := env) hi]
    dsimp only at h ⊢
    rw [← mkTrieOfEnv_append env added₁.consts] at h
    cases hc : checkBlockCtorsFast (mkTrieOfEnv env) (mkTrieOfEnv ⟨added₁.consts ++ env.consts⟩)
        (p₀.complete p₁).toBlockShape natOps (p₀.complete p₁).members cvTas with
    | error _ => rw [hc] at h; exact nomatch h
    | ok r2 =>
      obtain ⟨ctorsAs, sortsss, singleCtorSub⟩ := r2
      simp only [hc] at h ⊢
      cases hn : blockNestCtxFO (p₀.complete p₁).toBlockShape cvTas
          (mkTrieOfEnv ⟨added₁.consts ++ env.consts⟩) with
      | error _ => rw [hn] at h; exact nomatch h
      | ok r3 =>
        obtain ⟨ctx, holes⟩ := r3
        simp only [hn] at h ⊢
        cases hcl : checkBlockClassesFast (mkTrieOfEnv ⟨added₁.consts ++ env.consts⟩)
            (p₀.complete p₁).toBlockShape ctx.params ctorsAs natOps with
        | error _ => rw [hcl] at h; exact nomatch h
        | ok r4 =>
          obtain ⟨rd, Ms, auxList⟩ := r4
          simp only [hcl] at h ⊢
          cases hp : checkBlockPositivityFast (mkTrieOfEnv ⟨added₁.consts ++ env.consts⟩)
              (p₀.complete p₁) cvTas ctorsAs natOps with
          | error _ => rw [hp] at h; exact nomatch h
          | ok r5 =>
            obtain ⟨kinds, nfs, pos⟩ := r5
            simp only [hp] at h ⊢
            cases hs : nestSeedsFO ctx natOps (classSeedsFO ctx holes Ms) pos with
            | error _ => rw [hs] at h; exact nomatch h
            | ok st =>
              simp only [hs] at h ⊢
              cases hix : checkBlockIdxSortsFast (mkTrieOfEnv ⟨added₁.consts ++ env.consts⟩)
                  (p₀.complete p₁).toBlockShape natOps (p₀.complete p₁).members cvTas with
              | error _ => rw [hix] at h; exact nomatch h
              | ok _ =>
                simp only [hix] at h ⊢
                have hcb := consBlockCtors_append (p₀.complete p₁).nP ctorsAs added₁.consts env.consts
                rw [hcb]
                rw [← mkTrieOfEnv_append env (consBlockCtors (p₀.complete p₁).nP ctorsAs added₁).consts] at h
                cases hg : genRecCheckFast
                    (mkTrieOfEnv ⟨(consBlockCtors (p₀.complete p₁).nP ctorsAs added₁).consts ++ env.consts⟩)
                    (p₀.complete p₁).toBlockShape (blockNestedBitFO (p₀.complete p₁).toBlockShape kinds)
                    singleCtorSub ctx.params st.ctorNfsRev.reverse rd Ms auxList cvTas block natOps with
                | error _ => rw [hg] at h; exact nomatch h
                | ok r6 =>
                  obtain ⟨out, trieR, feR⟩ := r6
                  simp only [hg] at h ⊢
                  cases hst : streamRecsCheckFast trieR (p₀.complete p₁).toBlockShape
                      auxList.length natOps (p₀.complete p₁).recs out with
                  | error _ => rw [hst] at h; exact nomatch h
                  | ok _ =>
                    simp only [hst] at h ⊢
                    have hcr := consBlockRecsTIdx_append
                      (mkTrieOfEnv ⟨(consBlockCtors (p₀.complete p₁).nP ctorsAs added₁).consts ++ env.consts⟩)
                      (p₀.complete p₁).toBlockShape 0 out
                      (consBlockCtors (p₀.complete p₁).nP ctorsAs added₁).consts env.consts
                    rw [hcr]
                    rw [← mkTrieOfEnv_append env
                      (consBlockRecsTIdx
                        (mkTrieOfEnv ⟨(consBlockCtors (p₀.complete p₁).nP ctorsAs added₁).consts ++ env.consts⟩)
                        (p₀.complete p₁).toBlockShape 0 out
                        (consBlockCtors (p₀.complete p₁).nP ctorsAs added₁)).consts] at h
                    exact checkBlockTablesTrie_sound (p₀.complete p₁).toBlockShape
                      (blockLpsFO (p₀.complete p₁).toBlockShape) env
                      (p₀.complete p₁).members ctorsAs sortsss _ added h

/-- **Soundness of `checkBlockWithTrie`** for any `RulesPack J`, delegating directly to W9's
`BlockRun.checkBlockFast_rulesJ`. -/
theorem checkBlockWithTrie_rulesJ {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {natOps : Bool} {env : Env md} (hSC : StoreClosed env) {block : List (ConstantInfo md)}
    {nP : Nat} {p₀ : BlockParts md} {added : List (ConstantInfo md)}
    (hparts : blockParts?FO nP block = some p₀)
    (h : checkBlockWithTrie (mkTrieOfEnv env) block p₀ natOps = .ok added) :
    DeclUniformRunJ J Rules.Red env block nP ⟨added ++ env.consts⟩ ∧
    StoreClosed ⟨added ++ env.consts⟩ :=
  BlockRun.checkBlockFast_rulesJ hJ hSC hparts (checkBlockWithTrie_sound h)

/-- **Theorem-blind soundness of `checkBlockWithTrie`**, delegating directly to
`checkBlockFast_rulesJND` (`Verify/CoreFastThmBlind.lean`). -/
theorem checkBlockWithTrie_rulesJND {md : Mode} {natOps : Bool} {env : Env md}
    (hSC : StoreClosed env) {block : List (ConstantInfo md)}
    {nP : Nat} {p₀ : BlockParts md} {added : List (ConstantInfo md)}
    (hparts : blockParts?FO nP block = some p₀)
    (h : checkBlockWithTrie (mkTrieOfEnv env) block p₀ natOps = .ok added) :
    DeclUniformRunJ Semantics.rulesJND Rules.RedND env block nP ⟨added ++ env.consts⟩ ∧
    StoreClosed ⟨added ++ env.consts⟩ :=
  BlockRun.checkBlockFast_rulesJND hSC hparts (checkBlockWithTrie_sound h)

/-! ## Section 5: `HNoLateAux` Steps, Helper Inversions, Basis & Sequential Installation -/

private theorem find_mono_cons_of_none {md : Mode} {env : Env md} {ci : ConstantInfo md}
    (hnone : (env.find? ci.name).isNone = true) :
    ∀ {k v}, env.find? k = some v → (Env.mk (ci :: env.consts)).find? k = some v := by
  intro k v hf
  have hne : ci.name ≠ k := by
    intro heq; subst heq; rw [hf] at hnone; exact nomatch hnone
  have hbe : (ci.name == k) = false := beq_false_of_ne hne
  simp only [Env.find?, List.find?_cons, hbe] at hf ⊢
  exact hf

theorem hEnvAgree_mono_find {md : Mode} {ctx : FinalHEnv md} {limit limit' : Nat}
    {env env' : Env md} (hag : HEnvAgree ctx limit env) (hag' : HEnvAgree ctx limit' env')
    (hle : limit ≤ limit') {k : Key md} {ci : ConstantInfo md}
    (h : env.find? k = some ci) : env'.find? k = some ci := by
  have h1 := hag.1 k
  have h2 := hag'.1 k
  rw [h] at h1
  unfold FinalHEnv.indexedFind? at h1 h2
  cases hf : ctx.findSlot? k with
  | none => rw [hf] at h1; exact nomatch h1
  | some p =>
    rw [hf] at h1 h2; dsimp only at h1 h2
    by_cases hp : Nat.ble p.1.toNat limit = true
    · rw [ite_eq_left hp] at h1
      have hp' : Nat.ble p.1.toNat limit' = true :=
        Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true hp) hle)
      rw [ite_eq_left hp'] at h2
      rw [← h2, h1]
    · rw [ite_eq_right hp] at h1; exact nomatch h1

theorem FinalHEnv.findSlot?_of_eq {md : Mode} {c1 c2 : FinalHEnv md}
    (hr : c1.roles = c2.roles) (ht : c1.table = c2.table) (k : Key md) :
    c1.findSlot? k = c2.findSlot? k := by
  unfold FinalHEnv.findSlot?
  cases k with
  | role r => rw [hr]
  | id _ | aux _ _ => rw [ht]

theorem FinalHEnv.inv_of_eq {md : Mode} {c1 c2 : FinalHEnv md}
    (hinv : FinalHEnvInv c1) (hr : c2.roles = c1.roles) (ht : c2.table = c1.table) :
    FinalHEnvInv c2 where
  rolesSize := by rw [hr]; exact hinv.rolesSize
  tableInv := by rw [ht]; exact hinv.tableInv
  wf := fun k p h => hinv.wf k p (by rw [← FinalHEnv.findSlot?_of_eq hr ht k]; exact h)
  pos := fun k p h => hinv.pos k p (by rw [← FinalHEnv.findSlot?_of_eq hr ht k]; exact h)
  unique := fun k1 k2 p1 p2 h1 h2 hs =>
    hinv.unique k1 k2 p1 p2
      (by rw [← FinalHEnv.findSlot?_of_eq hr ht k1]; exact h1)
      (by rw [← FinalHEnv.findSlot?_of_eq hr ht k2]; exact h2) hs

theorem HEnvAgree.of_eq {md : Mode} {c1 c2 : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree c1 limit env) (hr : c2.roles = c1.roles) (ht : c2.table = c1.table) :
    HEnvAgree c2 limit env := by
  refine ⟨fun k => ?_, fun k hci h => ?_⟩
  · unfold FinalHEnv.indexedFind?; rw [FinalHEnv.findSlot?_of_eq hr ht k]; exact hag.1 k
  · rw [FinalHEnv.find?_eq, FinalHEnv.findSlot?_of_eq hr ht k, ← FinalHEnv.find?_eq] at h; exact hag.2 k hci h

theorem HNoLateAux.of_eq {md : Mode} {c1 c2 : FinalHEnv md} {limit : Nat}
    (hnla : HNoLateAux c1 limit) (hr : c2.roles = c1.roles) (ht : c2.table = c1.table) :
    HNoLateAux c2 limit := by
  intro T hT
  have hT1 : (c1.indexedFind? limit T).isSome = true := by
    unfold FinalHEnv.indexedFind? at hT ⊢; rw [FinalHEnv.findSlot?_of_eq hr ht T] at hT; exact hT
  obtain ⟨h1, h2⟩ := hnla T hT1
  exact ⟨fun p hp => h1 p (by rw [← FinalHEnv.findSlot?_of_eq hr ht]; exact hp),
         fun i p hp => h2 i p (by rw [← FinalHEnv.findSlot?_of_eq hr ht]; exact hp)⟩

private theorem hIndexedFind?_isSome_of_le {md : Mode} {ctx : FinalHEnv md} {limit limit' : Nat}
    (hle : limit ≤ limit') {k : Key md}
    (h : (ctx.indexedFind? limit k).isSome = true) :
    (ctx.indexedFind? limit' k).isSome = true := by
  unfold FinalHEnv.indexedFind? at h ⊢
  cases hf : ctx.findSlot? k with
  | none => rw [hf] at h; exact nomatch h
  | some p =>
    rw [hf] at h; dsimp only at h ⊢
    by_cases hp : Nat.ble p.1.toNat limit = true
    · rw [ite_eq_left (Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true hp) hle))]; rfl
    · rw [ite_eq_right hp] at h; exact nomatch h

private theorem FinalHCapsMatch.refresh_of_mono {md : Mode} {ctx : FinalHEnv md} {limit' : Nat}
    {env₀ env' : Env md}
    (hnatM : natLitSupported env₀ = true → natLitSupported env' = true)
    (hstrM : strLitSupported env₀ = true → strLitSupported env' = true)
    (hpuM : punitReady env₀ = true → punitReady env' = true)
    (hag' : HEnvAgree ctx limit' env') (hcaps₀ : FinalHCapsMatch ctx env₀) :
    FinalHCapsMatch (ctx.refreshCaps limit') env' := by
  have hor : ∀ (a b : Bool), (a = true → b = true) → (a || b) = b := by
    intro a b hab; cases a <;> cases b <;> simp_all
  unfold FinalHEnv.refreshCaps
  by_cases hall : (ctx.hasNat && ctx.hasStr && ctx.hasPUnit) = true
  · rw [ite_eq_left hall]; simp only [Bool.and_eq_true] at hall
    exact ⟨by rw [hall.1.1, hnatM (hcaps₀.1 ▸ hall.1.1)],
           by rw [hall.1.2, hstrM (hcaps₀.2.1 ▸ hall.1.2)],
           by rw [hall.2, hpuM (hcaps₀.2.2 ▸ hall.2)]⟩
  · rw [ite_eq_right hall]
    have hn : (ctx.hasNat || ctx.natLitSupportedAt limit') = natLitSupported env' := by
      rw [hcaps₀.1, natLitSupportedAt_eq hag']; exact hor _ _ hnatM
    have hs : (ctx.hasStr || ctx.strLitSupportedAt limit') = strLitSupported env' := by
      rw [hcaps₀.2.1, strLitSupportedAt_eq hag']; exact hor _ _ hstrM
    have hp : (ctx.hasPUnit || ctx.punitReadyAt limit') = punitReady env' := by
      rw [hcaps₀.2.2, punitReadyAt_eq hag']; exact hor _ _ hpuM
    dsimp only
    by_cases hsame : (boolEqFO (ctx.hasNat || ctx.natLitSupportedAt limit') ctx.hasNat &&
        boolEqFO (ctx.hasStr || ctx.strLitSupportedAt limit') ctx.hasStr &&
        boolEqFO (ctx.hasPUnit || ctx.punitReadyAt limit') ctx.hasPUnit) = true
    · rw [ite_eq_left hsame]
      simp only [Bool.and_eq_true, boolEqFO_eq, beq_iff_eq] at hsame
      exact ⟨hsame.1.1.symm.trans hn, hsame.1.2.symm.trans hs, hsame.2.symm.trans hp⟩
    · rw [ite_eq_right hsame]; exact ⟨hn, hs, hp⟩

private theorem FinalHCapsMatch.refresh_of_ext {md : Mode} {ctx : FinalHEnv md} {limit' : Nat}
    {env₀ env' : Env md} (hfind : ∀ {k ci}, env₀.find? k = some ci → env'.find? k = some ci)
    (hag' : HEnvAgree ctx limit' env') (hcaps₀ : FinalHCapsMatch ctx env₀) :
    FinalHCapsMatch (ctx.refreshCaps limit') env' := by
  have hnatM : natLitSupported env₀ = true → natLitSupported env' = true := by
    intro h; unfold natLitSupported at h ⊢; simp only [Bool.and_eq_true] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases hf : env₀.find? natName with
      | none => rw [hf] at h1; exact nomatch h1
      | some _ => rw [hfind hf]; rw [hf] at h1; exact h1
    · cases hf : env₀.find? natZeroName with
      | none => rw [hf] at h2; exact nomatch h2
      | some _ => rw [hfind hf]; rw [hf] at h2; exact h2
    · cases hf : env₀.find? natSuccName with
      | none => rw [hf] at h3; exact nomatch h3
      | some _ => rw [hfind hf]; rw [hf] at h3; exact h3
  have hstrM : strLitSupported env₀ = true → strLitSupported env' = true := by
    have hpin : ∀ (k : Key md) (p : Option (ConstantInfo md) → Bool),
        p none = false → p (env₀.find? k) = true → p (env'.find? k) = true := by
      intro k p hnone hp
      cases hf : env₀.find? k with
      | none => rw [hf, hnone] at hp; exact nomatch hp
      | some _ => rw [hfind hf]; rw [hf] at hp; exact hp
    intro h; unfold strLitSupported at h ⊢; simp only [Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    exact ⟨⟨⟨⟨⟨⟨⟨hnatM h0,
      hpin stringName _ rfl h1⟩, hpin stringOfListName _ rfl h2⟩,
      hpin listName _ rfl h3⟩, hpin listNilName _ rfl h4⟩,
      hpin listConsName _ rfl h5⟩, hpin charName _ rfl h6⟩,
      hpin charOfNatName _ rfl h7⟩
  have hpuM : punitReady env₀ = true → punitReady env' = true := by
    intro h; unfold punitReady at h ⊢; simp only [Bool.and_eq_true] at h ⊢
    refine ⟨?_, ?_⟩
    · cases hf : env₀.find? punitName with
      | none => rw [hf] at h; exact nomatch h.1
      | some _ => rw [hfind hf]; rw [hf] at h; exact h.1
    · cases hf : env₀.find? punitRecName with
      | none => rw [hf] at h; exact nomatch h.2
      | some _ => rw [hfind hf]; rw [hf] at h; exact h.2
  exact FinalHCapsMatch.refresh_of_mono hnatM hstrM hpuM hag' hcaps₀

theorem FinalHCapsMatch.refresh_of_insertSlot {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env : Env md} {ci : ConstantInfo md} {hci : HConstInfo md}
    (hinv : FinalHEnvInv ctx) (hag : HEnvAgree ctx limit env)
    (hbd : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit)
    (hlim : ctx.table.len.toNat < 1073741823) (hlimU : limit + 1 < 2 ^ 32)
    (hnone : (env.find? ci.name).isNone = true)
    (hwf : hci.Wf) (hto : hci.toConstInfo = ci) (hcaps : FinalHCapsMatch ctx env) :
    let ctx2 := (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci).refreshCaps (limit + 1)
    FinalHEnvInv ctx2 ∧
    ctx2.natOps = ctx.natOps ∧
    (∀ k p, ctx2.findSlot? k = some p → p.1.toNat ≤ limit + 1) ∧
    ctx2.table.len.toNat ≤ ctx.table.len.toNat + 1 ∧
    HEnvAgree ctx2 (limit + 1) ⟨ci :: env.consts⟩ ∧
    FinalHCapsMatch ctx2 ⟨ci :: env.consts⟩ := by
  have hsFresh : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≠ limit + 1 := fun k p hp => by
    have := hbd k p hp; omega
  obtain ⟨_, hno1, hN1, hS1, hP1, _, _, _⟩ :=
    FinalHEnv.insertSlot_spec hinv hlim (by omega) hlimU hsFresh hwf
  obtain ⟨hinv1, hbd1, hlen1, hag1⟩ :=
    HEnvAgree.step_insertSlot hinv hag hbd hlim hlimU hwf hto
  have hcaps1 : FinalHCapsMatch (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci) env :=
    ⟨hN1.trans hcaps.1, hS1.trans hcaps.2.1, hP1.trans hcaps.2.2⟩
  refine ⟨FinalHEnv.refreshCaps_inv hinv1 _,
    (FinalHEnv.refreshCaps_natOps _ _).trans hno1,
    fun k p hp => hbd1 k p (by rw [← FinalHEnv.refreshCaps_findSlot? _ (limit + 1)]; exact hp),
    by rw [FinalHEnv.refreshCaps_table]; exact hlen1,
    hag1.refreshCaps _,
    FinalHCapsMatch.refresh_of_ext (find_mono_cons_of_none hnone) hag1 hcaps1⟩

/-! ### `HNoLateAux` backward step lemmas -/

private theorem checkConstantValCached_not_projFnShape {md : Mode} {fuel : Nat} {pre : Bool}
    {ctx : FinalHEnv md} {limit : Nat} {cv : ConstantVal md}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {res : CheckValRes md}
    (h : checkConstantValCached fuel pre ctx limit cv c lc uc = .ok res) :
    res.cv.name = cv.name ∧ cv.name.isProjFnShape = false := by
  unfold checkConstantValCached at h
  by_cases h1 : (ctx.indexedFind? limit cv.name).isSome = true
  · rw [ite_eq_left h1] at h; exact nomatch h
  rw [ite_eq_right h1] at h
  by_cases h2 : keyListContainsFO reservedBasisNames cv.name = true
  · rw [ite_eq_left h2] at h; exact nomatch h
  rw [ite_eq_right h2] at h
  by_cases h3 : keyIsProjFnShapeFO cv.name = true
  · rw [ite_eq_left h3] at h; exact nomatch h
  rw [ite_eq_right h3] at h
  have hnp : cv.name.isProjFnShape = false := by
    rw [keyIsProjFnShapeFO_eq] at h3
    cases h0 : cv.name.isProjFnShape with
    | false => rfl
    | true => exact absurd h0 h3
  by_cases h4 : (!natListNodupFO cv.levelParams) = true
  · rw [ite_eq_left h4] at h; exact nomatch h
  rw [ite_eq_right h4] at h; dsimp only at h
  by_cases h5 : (!HExpr.looseBVarsBounded 0 (hLiftExprIC cv.type lc c).1) = true
  · rw [ite_eq_left h5] at h; exact nomatch h
  rw [ite_eq_right h5] at h
  by_cases h6 : HExpr.hasFvar (hLiftExprIC cv.type lc c).1 = true
  · rw [ite_eq_left h6] at h; exact nomatch h
  rw [ite_eq_right h6] at h
  by_cases h7 : (!(hConstsResolveAtC ctx limit (hLiftExprIC cv.type lc c).1 (hLiftExprIC cv.type lc c).2.2).ok) = true
  · rw [ite_eq_left h7] at h; exact nomatch h
  rw [ite_eq_right h7] at h
  cases hann : annotateCached fuel ctx pre 0 (hLiftExprIC cv.type lc c).1
      (hConstsResolveAtC ctx limit (hLiftExprIC cv.type lc c).1 (hLiftExprIC cv.type lc c).2.2).cache with
  | err => simp only [hann] at h; exact nomatch h
  | ok ty' c1 =>
    simp only [hann] at h
    split at h
    · exact nomatch h
    · cases hinf : inferCached fuel ctx 0 ty' c1 with
      | err => simp only [hinf] at h; exact nomatch h
      | ok sty c2 =>
        simp only [hinf] at h
        cases hso : ensureSortCached fuel ctx 0 sty c2 with
        | err => simp only [hso] at h; exact nomatch h
        | ok _ c3 =>
          simp only [hso] at h
          obtain rfl := SilentM.ok.inj h
          exact ⟨rfl, hnp⟩

private theorem checkConstantValFast_not_projFnShape {md : Mode} {trie : FinalTrie md}
    {cv cv' : ConstantVal md} {natOps : Bool}
    (h : checkConstantValFast trie cv natOps = .ok cv') :
    cv'.name = cv.name ∧ cv.name.isProjFnShape = false := by
  unfold checkConstantValFast at h
  by_cases h1 : (indexedFind? trie 0 cv.name).isSome = true
  · rw [ite_eq_left h1] at h; exact nomatch h
  rw [ite_eq_right h1] at h
  by_cases h2 : keyListContainsFO reservedBasisNames cv.name = true
  · rw [ite_eq_left h2] at h; exact nomatch h
  rw [ite_eq_right h2] at h
  by_cases h3 : keyIsProjFnShapeFO cv.name = true
  · rw [ite_eq_left h3] at h; exact nomatch h
  rw [ite_eq_right h3] at h
  have hnp : cv.name.isProjFnShape = false := by
    rw [keyIsProjFnShapeFO_eq] at h3
    cases h0 : cv.name.isProjFnShape with
    | false => rfl
    | true => exact absurd h0 h3
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases hann : annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) false 0 cv.type with
  | error _ => simp only [hann] at h; exact nomatch h
  | ok ty' =>
    simp only [hann] at h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    cases hinf : inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 ty' with
    | error _ => simp only [hinf] at h; exact nomatch h
    | ok sty =>
      simp only [hinf] at h
      cases hso : ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 sty with
      | error _ => simp only [hso] at h; exact nomatch h
      | ok _ =>
        simp only [hso] at h; obtain rfl := SilentM.ok.inj h; exact ⟨rfl, hnp⟩

private theorem checkMemberValFast_not_projFnShape {md : Mode} {bn : List (Key md)}
    {trie : FinalTrie md} {cv cv' : ConstantVal md} {natOps : Bool}
    (h : checkMemberValFast bn trie cv natOps = .ok cv') :
    cv'.name = cv.name ∧ cv.name.isProjFnShape = false := by
  unfold checkMemberValFast at h
  cases hcc : checkConstantValFast trie cv natOps with
  | error _ => simp only [hcc] at h; exact nomatch h
  | ok cvA =>
    simp only [hcc] at h
    obtain ⟨hn, hnp⟩ := checkConstantValFast_not_projFnShape hcc
    split at h; · exact nomatch h
    cases hf : indexedFind? trie 0 (auxKey cvA.name .model) with
    | none => simp only [hf] at h; exact nomatch h
    | some ci =>
      simp only [hf] at h
      cases ci with
      | defnInfo cvm _ _ =>
        dsimp only at h
        split at h
        · obtain rfl := SilentM.ok.inj h; exact ⟨hn, hnp⟩
        · exact nomatch h
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
        exact nomatch h

private theorem normCtorValFast_name {md : Mode} {trie : FinalTrie md} {T : Key md}
    {nP nF : Nat} {cvC cvCa cvOut : ConstantVal md} {natOps : Bool}
    (hname : cvCa.name = cvC.name)
    (h : normCtorValFast trie T nP nF cvC cvCa natOps = .ok cvOut) :
    cvOut.name = cvC.name := by
  unfold normCtorValFast at h
  cases h1 : stripPisFO nP cvCa.type with
  | none => simp only [h1] at h; exact nomatch h
  | some p =>
    simp only [h1] at h
    cases h2 : openPisAtFvarsFO nP cvCa.type 0 with
    | none => simp only [h2] at h; exact nomatch h
    | some q =>
      simp only [h2] at h
      cases h3 : normFieldDomsFast trie T natOps nP nF q.2 with
      | error _ => simp only [h3] at h; exact nomatch h
      | ok r =>
        simp only [h3] at h
        split at h
        · obtain rfl := SilentM.ok.inj h; exact hname
        · exact (checkConstantValFast_not_projFnShape h).1

private theorem checkSumCtorFast_not_projFnShape {md : Mode} {t0 t1 : FinalTrie md}
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat} {rs : Level} {ip lg : Bool}
    {cvC : ConstantVal md} {nF : Nat} {cvTa cvCa : ConstantVal md} {natOps : Bool}
    {sorts : List Level}
    (h : checkSumCtorFast t0 t1 T lps nP nIdx rs ip lg cvC nF cvTa natOps = .ok (cvCa, sorts)) :
    cvCa.name.isProjFnShape = false := by
  unfold checkSumCtorFast at h
  cases hcc : checkConstantValFast t1 cvC natOps with
  | error _ => simp only [hcc] at h; exact nomatch h
  | ok cvCa0 =>
    simp only [hcc] at h
    obtain ⟨hn, hnp⟩ := checkConstantValFast_not_projFnShape hcc
    cases hnm : normCtorValFast t1 T nP nF cvC cvCa0 natOps with
    | error _ => simp only [hnm] at h; exact nomatch h
    | ok cvCa1 =>
      simp only [hnm] at h
      have hnmEq := normCtorValFast_name hn hnm
      cases hst : stripPisFO (nP + nF) cvCa1.type with
      | none => simp only [hst] at h; exact nomatch h
      | some p =>
        simp only [hst] at h
        split at h; · exact nomatch h
        cases hcq : openPisAtFvarsFO nP cvCa1.type 0 with
        | none => simp only [hcq] at h; exact nomatch h
        | some cq =>
          simp only [hcq] at h
          cases htq : openPisAtFvarsFO nP cvTa.type 0 with
          | none => simp only [htq] at h; exact nomatch h
          | some tq =>
            simp only [htq] at h
            cases hd : checkStructDomsAtFast t1 0 cq.1 (mapFvarTypeD tq.1) natOps nP with
            | error _ => simp only [hd] at h; exact nomatch h
            | ok _ =>
              simp only [hd] at h
              cases hxq : openPisAtFvarsFO nF cq.2 nP with
              | none => simp only [hxq] at h; exact nomatch h
              | some xq =>
                simp only [hxq] at h
                split at h; · exact nomatch h
                split at h; · exact nomatch h
                split at h; · exact nomatch h
                cases hs : checkStructFieldSortsIFast t1 ip lg rs nP xq.1
                    (xq.2.getAppArgsFast.drop nP) natOps nF with
                | error _ => simp only [hs] at h; exact nomatch h
                | ok _ =>
                  simp only [hs] at h
                  obtain ⟨rfl, _⟩ := Prod.mk.inj (SilentM.ok.inj h)
                  rw [hnmEq]; exact hnp

private theorem checkSumCtorsFast_not_projFnShape {md : Mode} {t0 t1 : FinalTrie md}
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat} {rs : Level} {ip lg : Bool}
    {cvTa : ConstantVal md} {natOps : Bool} :
    ∀ {ctors : List (ConstantVal md × Nat)} {ctorsA : List (ConstantVal md × Nat)} {ss : List (List Level)},
      checkSumCtorsFast t0 t1 T lps nP nIdx rs ip lg cvTa natOps ctors = .ok (ctorsA, ss) →
      ∀ c ∈ ctorsA, c.1.name.isProjFnShape = false
  | [], _, _, h, _, hm => by
    obtain ⟨rfl, _⟩ := Prod.mk.inj (SilentM.ok.inj h); exact nomatch hm
  | c :: rest, ctorsA, ss, h, x, hx => by
    unfold checkSumCtorsFast at h
    cases h1 : checkSumCtorFast t0 t1 T lps nP nIdx rs ip lg c.1 c.2 cvTa natOps with
    | error _ => simp only [h1] at h; exact nomatch h
    | ok r1 =>
      simp only [h1] at h
      cases hrest : checkSumCtorsFast t0 t1 T lps nP nIdx rs ip lg cvTa natOps rest with
      | error _ => simp only [hrest] at h; exact nomatch h
      | ok r2 =>
        simp only [hrest] at h
        obtain ⟨rfl, _⟩ := Prod.mk.inj (SilentM.ok.inj h)
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact checkSumCtorFast_not_projFnShape h1
        · exact checkSumCtorsFast_not_projFnShape hrest x hxr

private theorem basis_declsA_not_projFnShape {md : Mode} (kind : BasisKind) :
    ∀ ci ∈ (kind.declsA (md := md)), ci.name.isProjFnShape = false := by
  cases kind <;> intro ci hci <;>
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hci
  · rcases hci with rfl | rfl | rfl <;> rfl
  · rcases hci with rfl | rfl | rfl | rfl <;> rfl
  · rcases hci with rfl | rfl | rfl <;> rfl
  · rcases hci with rfl | rfl <;> rfl
  · rcases hci with rfl | rfl <;> rfl
  · rcases hci with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem HNoLateAux.step_nonProjShape {md : Mode} {ctx : FinalHEnv md} {limit limit' : Nat}
    {ci : ConstantInfo md} (hinv : FinalHEnvInv ctx)
    (hsl : hSlotAdvance? ctx limit ci = some limit')
    (hnp : ci.name.isProjFnShape = false) (hnla' : HNoLateAux ctx limit') :
    HNoLateAux ctx limit := by
  have hsucc := hSlotAdvance?_eq_succ hsl
  subst hsucc
  unfold hSlotAdvance? at hsl
  cases hf : ctx.findSlot? ci.name with
  | none => rw [hf] at hsl; exact nomatch hsl
  | some pci =>
    rw [hf] at hsl; dsimp only at hsl
    by_cases hcond : (Nat.beq pci.1.toNat (limit + 1) && constantInfoEqFO pci.2.toConstInfo ci) = true
    · simp only [Bool.and_eq_true, natBeq_eq_true, constantInfoEqFO_eq, beq_iff_eq] at hcond
      intro T hT
      have hT' := hIndexedFind?_isSome_of_le (Nat.le_succ limit) hT
      obtain ⟨hpt, hpf⟩ := hnla' T hT'
      refine ⟨fun p hp => ?_, fun i p hp => ?_⟩
      · have hle := hpt p hp
        by_cases heq : p.1.toNat = limit + 1
        · have hk := hinv.unique (projTableName T) ci.name p pci hp hf
            (u32_eq_of_toNat_eq (heq.trans hcond.1.symm))
          rw [← hk] at hnp; exact nomatch hnp
        · omega
      · have hle := hpf i p hp
        by_cases heq : p.1.toNat = limit + 1
        · have hk := hinv.unique (projFnName T i) ci.name p pci hp hf
            (u32_eq_of_toNat_eq (heq.trans hcond.1.symm))
          rw [← hk] at hnp; exact nomatch hnp
        · omega
    · rw [ite_eq_right hcond] at hsl; exact nomatch hsl

private theorem hSlotAdvanceRev?_mem {md : Mode} {ctx : FinalHEnv md}
    (hinv : FinalHEnvInv ctx) :
    ∀ {added : List (ConstantInfo md)} {limit limit' : Nat},
      hSlotAdvanceRev? ctx limit added = some limit' →
      limit ≤ limit' ∧
      (∀ k p, ctx.findSlot? k = some p → limit < p.1.toNat → p.1.toNat ≤ limit' →
        ∃ ci ∈ added, k = ci.name ∧ p.2.toConstInfo = ci)
  | [], limit, limit', h => by
    obtain rfl := Option.some.inj h
    exact ⟨Nat.le_refl _, fun _ _ _ h1 h2 => by omega⟩
  | ci :: rest, limit, limit', h => by
    unfold hSlotAdvanceRev? at h
    cases hr : hSlotAdvanceRev? ctx limit rest with
    | none => rw [hr] at h; exact nomatch h
    | some lim1 =>
      rw [hr] at h; dsimp only at h
      obtain ⟨hle1, hmem1⟩ := hSlotAdvanceRev?_mem hinv hr
      have hsucc := hSlotAdvance?_eq_succ h
      refine ⟨by omega, fun k p hk hgt hle => ?_⟩
      by_cases hc : p.1.toNat ≤ lim1
      · obtain ⟨ci0, hci0, hkn, heq0⟩ := hmem1 k p hk hgt hc
        exact ⟨ci0, List.mem_cons_of_mem ci hci0, hkn, heq0⟩
      · have hpeq : p.1.toNat = lim1 + 1 := by omega
        unfold hSlotAdvance? at h
        cases hf : ctx.findSlot? ci.name with
        | none => rw [hf] at h; exact nomatch h
        | some pci =>
          rw [hf] at h; dsimp only at h
          by_cases hcond : (Nat.beq pci.1.toNat (lim1 + 1) && constantInfoEqFO pci.2.toConstInfo ci) = true
          · simp only [Bool.and_eq_true, natBeq_eq_true, constantInfoEqFO_eq, beq_iff_eq] at hcond
            have hkEq := hinv.unique k ci.name p pci hk hf (u32_eq_of_toNat_eq (hpeq.trans hcond.1.symm))
            subst hkEq; rw [hf] at hk; obtain rfl := Option.some.inj hk
            exact ⟨ci, List.mem_cons_self, rfl, hcond.2⟩
          · rw [ite_eq_right hcond] at h; exact nomatch h

theorem HNoLateAux.step_added_shape {md : Mode} {ctx : FinalHEnv md} {limit limit' : Nat}
    {added : List (ConstantInfo md)}
    (hinv : FinalHEnvInv ctx)
    (hsl : hSlotAdvanceRev? ctx limit added = some limit')
    (hnb : hAddedNoBackAux ctx limit added = true)
    (hnla' : HNoLateAux ctx limit') :
    HNoLateAux ctx limit := by
  obtain ⟨hle, hmem⟩ := hSlotAdvanceRev?_mem hinv hsl
  intro T hT
  have hT' := hIndexedFind?_isSome_of_le hle hT
  obtain ⟨hpt, hpf⟩ := hnla' T hT'
  refine ⟨fun p hp => ?_, fun i p hp => ?_⟩
  · have hle' := hpt p hp
    by_cases hgt : limit < p.1.toNat
    · obtain ⟨ci, hciMem, hkn, _⟩ := hmem (projTableName T) p hp hgt hle'
      have hone := hAddedNoBackAux_spec hnb ci hciMem
      cases ci with
      | projInfo tbl =>
        dsimp only [hAddedNoBackAuxOne] at hone
        have hTeq : tbl.structName = T := projTableName_inj hkn.symm
        rw [hTeq] at hone
        cases h0 : ctx.indexedFind? limit T with
        | none => rw [h0] at hT; exact nomatch hT
        | some _ => rw [h0] at hone; exact nomatch hone
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
        dsimp only [hAddedNoBackAuxOne] at hone
        rw [keyIsProjFnShapeFO_eq] at hone
        rw [← hkn] at hone; exact nomatch hone
    · omega
  · have hle' := hpf i p hp
    by_cases hgt : limit < p.1.toNat
    · obtain ⟨ci, hciMem, hkn, _⟩ := hmem (projFnName T i) p hp hgt hle'
      have hone := hAddedNoBackAux_spec hnb ci hciMem
      cases ci with
      | projInfo _ => exact nomatch hkn
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
        dsimp only [hAddedNoBackAuxOne] at hone
        rw [keyIsProjFnShapeFO_eq] at hone
        rw [← hkn] at hone; exact nomatch hone
    · omega

/-! ### Helper inversions for cached declaration checks -/

theorem checkConstantValCached_rulesJ {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {pre : Bool} {cv : ConstantVal md}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {res : CheckValRes md}
    (hc : c.Ok env) (hlc : lc.Sound) (huc : uc.Sound)
    (h : checkConstantValCached fuel pre ctx limit cv c lc uc = .ok res) :
    ∃ type', res.cv = { cv with type := type' } ∧
      res.typeH.Wf ∧ res.typeH.toExpr = type' ∧
      res.cache.Ok env ∧ res.lc.Sound ∧ res.uc.Sound ∧
      ConstantValRunJ J env cv type' := by
  unfold checkConstantValCached at h
  simp only [keyListContainsFO_eq, keyIsProjFnShapeFO_eq, natListNodupFO_eq,
    indexedFind?_isSome_eq hag] at h
  by_cases hdup : (env.find? cv.name).isSome = true
  · rw [ite_eq_left hdup] at h; exact nomatch h
  rw [ite_eq_right hdup] at h
  have hnone : (env.find? cv.name).isNone = true := by
    cases hf : env.find? cv.name with
    | none => rfl
    | some _ => rw [hf] at hdup; exact absurd rfl hdup
  by_cases hres : reservedBasisNames.contains cv.name = true
  · rw [ite_eq_left hres] at h; exact nomatch h
  rw [ite_eq_right hres] at h
  have hresF : reservedBasisNames.contains cv.name = false := by
    cases hr : reservedBasisNames.contains cv.name with
    | false => rfl
    | true => exact absurd hr hres
  by_cases hpsh : cv.name.isProjFnShape = true
  · rw [ite_eq_left hpsh] at h; exact nomatch h
  rw [ite_eq_right hpsh] at h
  have hpshF : cv.name.isProjFnShape = false := by
    cases hp : cv.name.isProjFnShape with
    | false => rfl
    | true => exact absurd hp hpsh
  by_cases hnd : LevelParam.nodup cv.levelParams = true
  case neg => simp [hnd] at h
  simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨htyW, htyE, hlc1, hc0⟩ := hLiftExprIC_spec cv.type hlc hc
  rcases hlift : hLiftExprIC cv.type lc c with ⟨tyH, lc1, cache0⟩
  simp only [hlift] at htyW htyE hlc1 hc0 h
  rw [htyW.looseBVarsBounded_eq 0, htyE] at h
  by_cases hlb : cv.type.looseBVarsBounded 0 = true
  case neg => simp [hlb] at h
  simp only [hlb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  rw [htyW.hasFvar_eq, htyE] at h
  by_cases hfv : cv.type.hasFvar = true
  · rw [ite_eq_left hfv] at h; exact nomatch h
  rw [ite_eq_right hfv] at h
  have hfvF : cv.type.hasFvar = false := by
    cases hf : cv.type.hasFvar with
    | false => rfl
    | true => exact absurd hf hfv
  obtain ⟨hcrImp, hc0'⟩ := hConstsResolveAtC_sound hag hfa.caps htyW hc0
  rcases hrc0 : hConstsResolveAtC ctx limit tyH cache0 with ⟨resOk, c0⟩
  simp only [hrc0] at hcrImp hc0' h
  by_cases hok : resOk = true
  case neg => simp [hok] at h
  simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have hcr0 : tyH.toExpr.constsResolve env = true := hcrImp hok
  cases hann : annotateCached fuel ctx pre 0 tyH c0 with
  | err => simp only [hann] at h; exact nomatch h
  | ok typeH c1 =>
    simp only [hann] at h
    obtain ⟨hty'W, hcr', hAnnR, hc1⟩ := annotateCached_sound hfa hwf hrc hnop htyW hcr0 hc0' hann
    rw [htyE] at hAnnR
    by_cases hlp : (hAllLevelParamsDefined cv.levelParams typeH &&
        Bool.casesOn (motive := fun _ => Bool) pre
          (hAllLevelParamsDefined cv.levelParams tyH) true) = true
    case neg => simp [hlp] at h
    simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hlp2 : typeH.toExpr.allLevelParamsDefined cv.levelParams = true := by
      have h1 := (Bool.and_eq_true _ _).mp hlp |>.1
      rw [hAllLevelParamsDefined_eq cv.levelParams hty'W] at h1; exact h1
    cases hinf : inferCached fuel ctx 0 typeH c1 with
    | err => simp only [hinf] at h; exact nomatch h
    | ok stype c2 =>
      simp only [hinf] at h
      obtain ⟨hstyW, hstyRes, hInfR, hc2⟩ := inferCached_sound hfa hwf hrc hnop hty'W hcr' hc1 hinf
      cases hsort : ensureSortCached fuel ctx 0 stype c2 with
      | err => simp only [hsort] at h; exact nomatch h
      | ok u c3 =>
        simp only [hsort] at h
        obtain ⟨hSortR, hc3⟩ := ensureSortCached_sound hfa hwf hrc hnop hstyW hstyRes hc2 hsort
        obtain ⟨hUnE, huc1⟩ := hUnliftIfChanged_spec htyW htyE hty'W huc
        rcases hunl : hUnliftIfChanged cv.type tyH typeH uc with ⟨typeE, uc1⟩
        simp only [hunl] at hUnE huc1 h
        obtain rfl := SilentM.ok.inj h
        exact ⟨typeH.toExpr, by simp [hUnE], hty'W, rfl, hc3, hlc1, huc1,
          hnone, hresF, hpshF, hnd, hlb, hfvF,
          hJ.annot env 0 cv.type typeH.toExpr hAnnR,
          hlp2, hcr', stype.toExpr, u,
          hJ.infer env 0 typeH.toExpr stype.toExpr hInfR,
          hJ.sort env 0 stype.toExpr u hSortR⟩

theorem certifyNatEqsCached_rulesJ {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalHEnv md} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} :
    ∀ {eqs : List (HExpr md × HExpr md)} {c c' : CheckCache md},
      (∀ eq ∈ eqs, eq.1.Wf ∧ eq.2.Wf ∧
        eq.1.toExpr.constsResolve env = true ∧ eq.2.toExpr.constsResolve env = true) →
      c.Ok env →
      certifyNatEqsCached fuel ctx eqs c = .ok true c' →
      c'.Ok env ∧ NatEqsRunJ J env (eqs.map fun p => (p.1.toExpr, p.2.toExpr))
  | [], _, _, _, hc, h => by
    cases h; exact ⟨hc, fun _ hm => nomatch hm⟩
  | eq :: rest, c, c', hres, hc, h => by
    unfold certifyNatEqsCached at h
    cases hde : isDefEqCached fuel ctx 2 eq.1 eq.2 c with
    | err => simp only [hde] at h; exact nomatch h
    | ok b c1 =>
      simp only [hde] at h
      cases b with
      | false => exact nomatch h
      | true =>
        obtain ⟨h1W, h2W, h1C, h2C⟩ := hres eq List.mem_cons_self
        obtain ⟨hc1, hdeR⟩ := isDefEqCached_sound hfa hwf hrc hnop h1W h2W h1C h2C hc hde
        obtain ⟨hc', hrestJ⟩ := certifyNatEqsCached_rulesJ hJ hfa hwf hrc hnop
          (fun x hx => hres x (List.mem_cons_of_mem eq hx)) hc1 h
        refine ⟨hc', fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he'
        · exact hJ.defeq env 2 eq.1.toExpr eq.2.toExpr (hdeR rfl)
        · exact hrestJ e he'

private theorem constsResolve_divModCertApplied' {md : Mode} {env : Env md} {proofS : Expr md}
    {hyps : List (Expr md)} (hnat : natLitSupported env = true)
    (hp : proofS.constsResolve env = true)
    (hh : hyps.all (·.constsResolve env) = true) :
    (divModCertApplied proofS hyps).constsResolve env = true := by
  have hn : (env.find? natName).isSome = true := (constsResolve_natLit_of_supported hnat).1
  have hbase : (Expr.app (.app proofS (.fvar 0 (.const natName [])))
      (.fvar 1 (.const natName []))).constsResolve env = true := by
    simp only [Expr.constsResolve, hp, hn, Bool.and_self]
  unfold divModCertApplied
  cases hyps with
  | nil => exact hbase
  | cons h1 rest =>
    cases rest with
    | nil =>
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hh
      simp only [Expr.constsResolve, hp, hn, hh, Bool.and_self]
    | cons h2 rest2 =>
      cases rest2 with
      | nil =>
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hh
        simp only [Expr.constsResolve, hp, hn, hh.1, hh.2, Bool.and_self]
      | cons _ _ => exact hbase

private theorem hDivModCertApplied_spec {md : Mode} {proofS : HExpr md} {hyps : List (HExpr md)}
    (hpW : proofS.Wf) (hhW : ∀ h ∈ hyps, h.Wf) :
    (hDivModCertApplied proofS hyps).Wf ∧
    (hDivModCertApplied proofS hyps).toExpr = divModCertApplied proofS.toExpr (hyps.map HExpr.toExpr) := by
  have hbaseW : (HExpr.mkApp (HExpr.mkApp proofS (HExpr.mkFVar 0 (HExpr.mkConst natName [])))
      (HExpr.mkFVar 1 (HExpr.mkConst natName []))).Wf :=
    HExpr.Wf.app (HExpr.Wf.app hpW (HExpr.Wf.fvar 0 (HExpr.Wf.const _ _)))
      (HExpr.Wf.fvar 1 (HExpr.Wf.const _ _))
  unfold hDivModCertApplied divModCertApplied
  cases hyps with
  | nil => exact ⟨hbaseW, by simp⟩
  | cons h1 rest =>
    cases rest with
    | nil =>
      have h1W := hhW h1 List.mem_cons_self
      exact ⟨HExpr.Wf.app hbaseW (HExpr.Wf.fvar 2 h1W), by simp⟩
    | cons h2 rest2 =>
      cases rest2 with
      | nil =>
        have h1W := hhW h1 List.mem_cons_self
        have h2W := hhW h2 (List.mem_cons_of_mem h1 List.mem_cons_self)
        exact ⟨HExpr.Wf.app (HExpr.Wf.app hbaseW (HExpr.Wf.fvar 2 h1W)) (HExpr.Wf.fvar 3 h2W), by simp⟩
      | cons _ _ => exact ⟨hbaseW, by simp⟩

private theorem checkDivModAppliedCached_rulesJ {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalHEnv md} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {pre : Bool} {applied rhs : HExpr md} {c c' : CheckCache md} {ok : Bool}
    (hAppW : applied.Wf) (hRhsW : rhs.Wf)
    (hAppRes : applied.toExpr.constsResolve env = true)
    (hRhsRes : rhs.toExpr.constsResolve env = true)
    (hc : c.Ok env)
    (h : checkDivModAppliedCached fuel pre ctx applied rhs c = .ok ok c') :
    c'.Ok env ∧
    (ok = true → ∃ appliedA tp, J.annot env 4 applied.toExpr appliedA ∧
      J.infer env 4 appliedA tp ∧ J.defeq env 4 tp rhs.toExpr) := by
  unfold checkDivModAppliedCached at h
  cases hann : annotateCached fuel ctx pre 4 applied c with
  | err => simp only [hann] at h; exact nomatch h
  | ok appliedA c1 =>
    simp only [hann] at h
    obtain ⟨hAW, hARes, hAnnR, hc1⟩ := annotateCached_sound hfa hwf hrc hnop hAppW hAppRes hc hann
    cases hinf : inferCached fuel ctx 4 appliedA c1 with
    | err => simp only [hinf] at h; exact nomatch h
    | ok tp c2 =>
      simp only [hinf] at h
      obtain ⟨hTpW, hTpRes, hInfR, hc2⟩ := inferCached_sound hfa hwf hrc hnop hAW hARes hc1 hinf
      obtain ⟨hc', hdeR⟩ := isDefEqCached_sound hfa hwf hrc hnop hTpW hRhsW hTpRes hRhsRes hc2 h
      exact ⟨hc', fun hok => ⟨appliedA.toExpr, tp.toExpr,
        hJ.annot env 4 applied.toExpr appliedA.toExpr hAnnR,
        hJ.infer env 4 appliedA.toExpr tp.toExpr hInfR,
        hJ.defeq env 4 tp.toExpr rhs.toExpr (hdeR hok)⟩⟩

private theorem map_toExpr_map_hLiftExpr {md : Mode} :
    ∀ xs : List (Expr md), (xs.map hLiftExpr).map HExpr.toExpr = xs
  | [] => rfl
  | a :: as => by simp only [List.map_cons, (hLiftExpr_spec a).2, map_toExpr_map_hLiftExpr as]

theorem checkDivModCertsCached_rulesJ {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {pre : Bool} {c : Key md} {annVal : Expr md}
    (hnat : natLitSupported env = true) :
    ∀ {stmts : List (List (Expr md) × Expr md)} {proofs : List (Expr md)}
      {cache cache' : CheckCache md},
      cache.Ok env →
      checkDivModCertsCached fuel pre ctx limit c annVal stmts proofs cache = .ok true cache' →
      cache'.Ok env ∧
      (stmts.zip proofs).all (fun p => divModCertGuard env c annVal p.1.1 p.1.2 p.2) = true ∧
      DivModCertsJ J env c annVal stmts proofs
  | [], [], _, _, hc, h => by cases h; exact ⟨hc, rfl, .nil⟩
  | [], _ :: _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h
  | (hyps, eqE) :: srest, proof :: prest, cache, cache', hc, h => by
    unfold checkDivModCertsCached at h
    dsimp only at h
    have hsp := hLiftExpr_spec (exprSubstConstAllFO c annVal proof)
    have hrhs := hLiftExpr_spec (exprSubstConst0FO c annVal eqE)
    have hhypsW : ∀ x ∈ (substConst0List c annVal hyps).map hLiftExpr, x.Wf := by
      intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact (hLiftExpr_spec y).1
    have hhypsMap : ((substConst0List c annVal hyps).map hLiftExpr).map HExpr.toExpr =
        hyps.map (Expr.substConst0 c annVal) := by
      rw [substConst0List_eq, map_toExpr_map_hLiftExpr]
    by_cases hcond : (HExpr.looseBVarsBounded 0 (hLiftExpr (exprSubstConstAllFO c annVal proof)) &&
        !HExpr.hasFvar (hLiftExpr (exprSubstConstAllFO c annVal proof)) &&
        hAllLevelParamsDefined [] (hLiftExpr (exprSubstConstAllFO c annVal proof)) &&
        hConstsResolveAt ctx limit (hLiftExpr (exprSubstConstAllFO c annVal proof)) &&
        hAllExprsResolveAt ctx limit ((substConst0List c annVal hyps).map hLiftExpr) &&
        hConstsResolveAt ctx limit (hLiftExpr (exprSubstConst0FO c annVal eqE))) = true
    · rw [ite_eq_left hcond] at h
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨⟨⟨hlb, hfv⟩, hlp⟩, hspR⟩, hhypsR⟩, hrhsR⟩ := hcond
      rw [hsp.1.looseBVarsBounded_eq 0, hsp.2, exprSubstConstAllFO_eq] at hlb
      rw [hsp.1.hasFvar_eq, hsp.2, exprSubstConstAllFO_eq] at hfv
      rw [hAllLevelParamsDefined_eq [] hsp.1, hsp.2, exprSubstConstAllFO_eq] at hlp
      have hspRes : (Expr.substConstAll c annVal proof).constsResolve env = true := by
        have := hConstsResolveAt_sound hag hspR; rw [hsp.2, exprSubstConstAllFO_eq] at this; exact this
      have hhypsRes : (hyps.map (Expr.substConst0 c annVal)).all (·.constsResolve env) = true := by
        have := hAllExprsResolveAt_sound hag hhypsR; rw [hhypsMap] at this; exact this
      have hrhsRes : (Expr.substConst0 c annVal eqE).constsResolve env = true := by
        have := hConstsResolveAt_sound hag hrhsR; rw [hrhs.2, exprSubstConst0FO_eq] at this; exact this
      have hg : divModCertGuard env c annVal hyps eqE proof = true := by
        unfold divModCertGuard; simp only [hlb, hfv, hlp, hspRes, hhypsRes, hrhsRes, Bool.and_self]
      obtain ⟨hAppW, hAppE0⟩ := hDivModCertApplied_spec hsp.1 hhypsW
      have hAppE : (hDivModCertApplied (hLiftExpr (exprSubstConstAllFO c annVal proof))
          ((substConst0List c annVal hyps).map hLiftExpr)).toExpr =
          divModCertApplied (Expr.substConstAll c annVal proof) (hyps.map (Expr.substConst0 c annVal)) := by
        rw [hAppE0, hsp.2, exprSubstConstAllFO_eq, hhypsMap]
      have hAppRes : (hDivModCertApplied (hLiftExpr (exprSubstConstAllFO c annVal proof))
          ((substConst0List c annVal hyps).map hLiftExpr)).toExpr.constsResolve env = true := by
        rw [hAppE]; exact constsResolve_divModCertApplied' hnat hspRes hhypsRes
      have hRhsE : (hLiftExpr (exprSubstConst0FO c annVal eqE)).toExpr =
          Expr.substConst0 c annVal eqE := by rw [hrhs.2, exprSubstConst0FO_eq]
      have hRhsRes' : (hLiftExpr (exprSubstConst0FO c annVal eqE)).toExpr.constsResolve env = true := by
        rw [hRhsE]; exact hrhsRes
      split at h
      · exact nomatch h
      · rename_i c1 hst
        have hstep : c1.Ok env ∧ ∃ appliedA tp,
            J.annot env 4
              (hDivModCertApplied (hLiftExpr (exprSubstConstAllFO c annVal proof))
                ((substConst0List c annVal hyps).map hLiftExpr)).toExpr appliedA ∧
            J.infer env 4 appliedA tp ∧
            J.defeq env 4 tp (hLiftExpr (exprSubstConst0FO c annVal eqE)).toExpr := by
          cases pre with
          | false =>
            simp only [Bool.not_false, ↓reduceIte] at hst
            obtain ⟨hc1, himp⟩ := checkDivModAppliedCached_rulesJ hJ hfa hwf hrc hnop
              hAppW hrhs.1 hAppRes hRhsRes' hc hst
            exact ⟨hc1, himp rfl⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst
            cases ha1 : checkDivModAppliedCached fuel true ctx
                (hDivModCertApplied (hLiftExpr (exprSubstConstAllFO c annVal proof))
                  ((substConst0List c annVal hyps).map hLiftExpr))
                (hLiftExpr (exprSubstConst0FO c annVal eqE)) cache with
            | err =>
              simp only [ha1] at hst
              obtain ⟨hc1, himp⟩ := checkDivModAppliedCached_rulesJ hJ hfa hwf hrc hnop
                hAppW hrhs.1 hAppRes hRhsRes' (CheckCache.Ok.empty env) hst
              exact ⟨hc1, himp rfl⟩
            | ok ok1 c0 =>
              simp only [ha1] at hst
              obtain ⟨hc0, himp0⟩ := checkDivModAppliedCached_rulesJ hJ hfa hwf hrc hnop
                hAppW hrhs.1 hAppRes hRhsRes' hc ha1
              cases ok1 with
              | true => cases hst; exact ⟨hc0, himp0 rfl⟩
              | false =>
                obtain ⟨hc1, himp1⟩ := checkDivModAppliedCached_rulesJ hJ hfa hwf hrc hnop
                  hAppW hrhs.1 hAppRes hRhsRes' hc0 hst
                exact ⟨hc1, himp1 rfl⟩
        obtain ⟨hc1, appliedA, tp, hA, hI, hD⟩ := hstep
        rw [hAppE] at hA; rw [hRhsE] at hD
        obtain ⟨hc', hrestG, hrestJ⟩ :=
          checkDivModCertsCached_rulesJ hJ hfa hag hwf hrc hnop hnat hc1 h
        exact ⟨hc',
          by simp only [List.zip_cons_cons, List.all_cons, hg, hrestG, Bool.and_self],
          .cons hg hA hI hD hrestJ⟩
      · exact nomatch h
    · rw [ite_eq_right hcond] at h; exact nomatch h

theorem checkDivModEvidenceCached_rulesJ {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx ctxGuard : FinalHEnv md} {indTrie : FinalTrie md} {limit limit2 : Nat} {env env2 : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env) (hag2 : HEnvAgree ctxGuard limit2 env2)
    (hcaps : FinalHCapsMatch ctx env) (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {pre : Bool} {ev : Evidences md} {c : Key md} {value' : Expr md}
    {cache cache' : CheckCache md} (hc : cache.Ok env)
    (h : checkDivModEvidenceCached fuel pre ev ctx ctxGuard indTrie limit limit2 c value' cache = .ok cache') :
    cache'.Ok env ∧ divModEnvGuard env2 c = true ∧
    ∃ proofs,
      ((divModCertStmts c).zip proofs).all (fun p => divModCertGuard env c value' p.1.1 p.1.2 p.2) = true ∧
      DivModCertsJ J env c value' (divModCertStmts c) proofs := by
  unfold checkDivModEvidenceCached at h
  simp only [evidenceProofsFO_eq, divModCertStmtsFO_eq] at h
  rw [hcaps.1, hDivModEnvGuard_eq hag2] at h
  by_cases hdg : (natLitSupported env && divModEnvGuard env2 c) = true
  case neg => rw [ite_eq_right hdg] at h; exact nomatch h
  rw [ite_eq_left hdg] at h
  obtain ⟨hnatEnv, hdg'⟩ := (Bool.and_eq_true _ _).mp hdg
  cases hp : evidenceProofs ev c with
  | none => simp only [hp] at h; exact nomatch h
  | some proofs =>
    simp only [hp] at h
    by_cases hloc : evidenceLocalIdx indTrie 0 c value' proofs = true
    case neg => rw [ite_eq_right hloc] at h; exact nomatch h
    rw [ite_eq_left hloc] at h
    cases hcs : checkDivModCertsCached fuel pre ctx limit c value' (divModCertStmts c) proofs cache with
    | err => simp only [hcs] at h; exact nomatch h
    | ok okc c1 =>
      simp only [hcs] at h
      cases okc with
      | false => exact nomatch h
      | true =>
        obtain rfl := SilentM.ok.inj h
        obtain ⟨hc1, hcg, hcj⟩ :=
          checkDivModCertsCached_rulesJ hJ hfa hag hwf hrc hnop hnatEnv hc hcs
        exact ⟨hc1, hdg', proofs, hcg, hcj⟩

/-! ### Basis installation (Mode 1) & sequential installation (Mode 2) -/

private theorem installBasisListH_noLateAux {md : Mode} {ctx : FinalHEnv md}
    (hinv : FinalHEnvInv ctx) :
    ∀ {cis : List (ConstantInfo md)} {limit limit' : Nat} {env env' : Env md}
      {tr tr' : FinalTrie md},
      (∀ ci ∈ cis, ci.name.isProjFnShape = false) →
      installBasisListH ctx (limit, env, tr) cis = .ok (limit', env', tr') →
      limit ≤ limit' ∧
      (HNoLateAux ctx limit' → HNoLateAux ctx limit)
  | [], limit, limit', _, _, _, _, _, h => by
    have ht := SilentM.ok.inj h
    have hl : limit = limit' := congrArg Prod.fst ht
    subst hl; exact ⟨Nat.le_refl _, id⟩
  | ci :: rest, limit, limit', env, env', tr, tr', hnp, h => by
    unfold installBasisListH at h
    cases h1 : installBasisDeclH ctx (limit, env, tr) ci with
    | error _ => simp only [h1] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨limit1, env1, tr1⟩ := st1
      simp only [h1] at h
      unfold installBasisDeclH at h1; dsimp only at h1
      by_cases hnone : (ctx.indexedFind? limit ci.name).isNone = true
      · rw [ite_eq_left hnone] at h1
        cases hsl : hSlotAdvance? ctx limit ci with
        | none => simp only [hsl] at h1; exact nomatch h1
        | some lim1 =>
          simp only [hsl] at h1
          have ht := SilentM.ok.inj h1
          have hl1 : lim1 = limit1 := congrArg Prod.fst ht
          subst hl1
          have hsucc := hSlotAdvance?_eq_succ hsl
          obtain ⟨hleR, hnlaR⟩ := installBasisListH_noLateAux hinv
            (fun x hx => hnp x (List.mem_cons_of_mem ci hx)) h
          exact ⟨by omega, fun hn => HNoLateAux.step_nonProjShape hinv hsl
            (hnp ci List.mem_cons_self) (hnlaR hn)⟩
      · rw [ite_eq_right hnone] at h1; exact nomatch h1

private theorem installBasisListH_sound {md : Mode} {ctx : FinalHEnv md}
    (hinv : FinalHEnvInv ctx) :
    ∀ {cis : List (ConstantInfo md)} {limit limit' : Nat} {env env' : Env md}
      {tr tr' : FinalTrie md},
      HEnvAgree ctx limit env → tr = mkTrieOfEnv env →
      installBasisListH ctx (limit, env, tr) cis = .ok (limit', env', tr') →
      limit ≤ limit' ∧
      HEnvAgree ctx limit' env' ∧
      tr' = mkTrieOfEnv env' ∧
      env'.consts = cis.reverse ++ env.consts ∧
      BasisInstallRun env cis env'
  | [], limit, limit', env, env', tr, tr', hag, htr, h => by
    have ht := SilentM.ok.inj h
    have hl : limit = limit' := congrArg Prod.fst ht
    have he : env = env' := congrArg (fun p => p.2.1) ht
    have htrE : tr = tr' := congrArg (fun p => p.2.2) ht
    subst hl; subst he; subst htrE
    exact ⟨Nat.le_refl _, hag, htr, rfl, rfl⟩
  | ci :: rest, limit, limit', env, env', tr, tr', hag, htr, h => by
    unfold installBasisListH at h
    cases h1 : installBasisDeclH ctx (limit, env, tr) ci with
    | error _ => simp only [h1] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨limit1, env1, tr1⟩ := st1
      simp only [h1] at h
      unfold installBasisDeclH at h1; dsimp only at h1
      rw [indexedFind?_isNone_eq hag] at h1
      by_cases hnone : (env.find? ci.name).isNone = true
      · rw [ite_eq_left hnone] at h1
        cases hsl : hSlotAdvance? ctx limit ci with
        | none => simp only [hsl] at h1; exact nomatch h1
        | some lim1 =>
          simp only [hsl] at h1
          have ht := SilentM.ok.inj h1
          have hl1 : lim1 = limit1 := congrArg Prod.fst ht
          have he1 : (⟨ci :: env.consts⟩ : Env md) = env1 := congrArg (fun p => p.2.1) ht
          have htr1 : tr.overlay ci = tr1 := congrArg (fun p => p.2.2) ht
          subst hl1; subst he1; subst htr1
          obtain ⟨hsucc, hag1⟩ := hag.step_slot hinv hsl
          have htr1Eq : tr.overlay ci = mkTrieOfEnv ⟨ci :: env.consts⟩ := by rw [htr]; rfl
          obtain ⟨hleR, hag', htr', hrev, hbr⟩ := installBasisListH_sound hinv hag1 htr1Eq h
          refine ⟨by omega, hag', htr', ?_, hnone, hbr⟩
          rw [hrev, List.reverse_cons, List.append_assoc, List.singleton_append]
      · rw [ite_eq_right hnone] at h1; exact nomatch h1

theorem checkBasisDeclCached_noLateAux {md : Mode} {st st' : CachedCheckState md}
    (hinv : FinalHEnvInv st.ctx) {kind : BasisKind}
    (h : checkBasisDeclCached st kind = .ok st') :
    st'.ctx.roles = st.ctx.roles ∧ st'.ctx.table = st.ctx.table ∧
    st.limit ≤ st'.limit ∧ (HNoLateAux st.ctx st'.limit → HNoLateAux st.ctx st.limit) := by
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩
  unfold checkBasisDeclCached at h; dsimp only at h
  have hwrap : ∀ {r : SilentM md (Nat × Env md × FinalTrie md)},
      (∀ {l1 e1 t1}, r = .ok (l1, e1, t1) →
        limit ≤ l1 ∧ (HNoLateAux ctx l1 → HNoLateAux ctx limit)) →
      (match r with
        | .error _ => .error ()
        | .ok (l1, e1, t1) => .ok ⟨ctx.refreshCaps l1, l1, e1, t1, cache, lc, uc, arena⟩ : SilentM md _) =
        .ok st' →
      st'.ctx.roles = ctx.roles ∧ st'.ctx.table = ctx.table ∧
      limit ≤ st'.limit ∧ (HNoLateAux ctx st'.limit → HNoLateAux ctx limit) := by
    intro r hr hm
    cases hrr : r with
    | error _ => simp only [hrr] at hm; exact nomatch hm
    | ok v =>
      obtain ⟨l1, e1, t1⟩ := v; simp only [hrr] at hm
      obtain rfl := SilentM.ok.inj hm
      obtain ⟨hle, hnla⟩ := hr hrr
      exact ⟨FinalHEnv.refreshCaps_roles ctx l1, FinalHEnv.refreshCaps_table ctx l1, hle, hnla⟩
  refine hwrap (fun h1 => ?_) h
  by_cases hq : basisKindIsQuotFO kind = true
  · rw [ite_eq_left hq] at h1
    by_cases he : hOptIsEqA (ctx.indexedFind? limit eqName) = true
    · rw [ite_eq_left he] at h1
      exact installBasisListH_noLateAux hinv (basis_declsA_not_projFnShape kind) h1
    · rw [ite_eq_right he] at h1; exact nomatch h1
  · rw [ite_eq_right hq] at h1
    exact installBasisListH_noLateAux hinv (basis_declsA_not_projFnShape kind) h1

theorem checkBasisDeclCached_sound {md : Mode} {st st' : CachedCheckState md}
    (hinv : FinalHEnvInv st.ctx) {kind : BasisKind}
    (hag : HEnvAgree st.ctx st.limit st.env) (htrie : st.indTrie = mkTrieOfEnv st.env)
    (hcaps : FinalHCapsMatch st.ctx st.env) (hrc : RecCtorsResolved st.env)
    (h : checkBasisDeclCached st kind = .ok st') :
    st'.ctx.roles = st.ctx.roles ∧ st'.ctx.table = st.ctx.table ∧ st'.ctx.natOps = st.ctx.natOps ∧
    st.limit ≤ st'.limit ∧ HEnvAgree st.ctx st'.limit st'.env ∧
    st'.indTrie = mkTrieOfEnv st'.env ∧ FinalHCapsMatch st'.ctx st'.env ∧
    RecCtorsResolved st'.env ∧ st'.cache = st.cache ∧ st'.lc = st.lc ∧ st'.uc = st.uc ∧
    DeclBasisRun st.env kind st'.env := by
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩
  unfold checkBasisDeclCached at h; dsimp only at h
  simp only [basisKindIsQuotFO_eq, hOptIsEqA_eq, optIsEqAFO_eq, hag.1 eqName] at h
  have hwrap : ∀ {r : SilentM md (Nat × Env md × FinalTrie md)},
      (∀ {l1 e1 t1}, r = .ok (l1, e1, t1) →
        limit ≤ l1 ∧ HEnvAgree ctx l1 e1 ∧ t1 = mkTrieOfEnv e1 ∧
        e1.consts = kind.declsA.reverse ++ env.consts ∧ DeclBasisRun env kind e1) →
      (match r with
        | .error _ => .error ()
        | .ok (l1, e1, t1) => .ok ⟨ctx.refreshCaps l1, l1, e1, t1, cache, lc, uc, arena⟩ : SilentM md _) =
        .ok st' →
      st'.ctx.roles = ctx.roles ∧ st'.ctx.table = ctx.table ∧ st'.ctx.natOps = ctx.natOps ∧
      limit ≤ st'.limit ∧ HEnvAgree ctx st'.limit st'.env ∧
      st'.indTrie = mkTrieOfEnv st'.env ∧ FinalHCapsMatch st'.ctx st'.env ∧
      RecCtorsResolved st'.env ∧ st'.cache = cache ∧ st'.lc = lc ∧ st'.uc = uc ∧
      DeclBasisRun env kind st'.env := by
    intro r hr hm
    cases hrr : r with
    | error _ => simp only [hrr] at hm; exact nomatch hm
    | ok v =>
      obtain ⟨l1, e1, t1⟩ := v; simp only [hrr] at hm
      obtain rfl := SilentM.ok.inj hm
      obtain ⟨hle, hag1, ht1, hrev, hbr⟩ := hr hrr
      have hcaps' := FinalHCapsMatch.refresh_of_ext (hEnvAgree_mono_find hag hag1 hle) hag1 hcaps
      have hrc' : RecCtorsResolved e1 := by
        cases e1 with
        | mk cs => dsimp only at hrev; subst hrev; exact RecCtorsResolved.of_basisList hrc kind
      exact ⟨FinalHEnv.refreshCaps_roles ctx l1, FinalHEnv.refreshCaps_table ctx l1,
        FinalHEnv.refreshCaps_natOps ctx l1, hle, hag1, ht1, hcaps', hrc', rfl, rfl, rfl, hbr⟩
  refine hwrap (fun h1 => ?_) h
  by_cases hq : (kind == .quotK) = true
  · rw [ite_eq_left hq] at h1
    obtain rfl := eq_of_beq hq
    by_cases he : (env.find? eqName == some eqA) = true
    · rw [ite_eq_left he] at h1
      obtain ⟨hle, hag', ht', hrev, hch⟩ := installBasisListH_sound hinv hag htrie h1
      exact ⟨hle, hag', ht', hrev, fun _ => eq_of_beq he, hch⟩
    · rw [ite_eq_right he] at h1; exact nomatch h1
  · rw [ite_eq_right hq] at h1
    obtain ⟨hle, hag', ht', hrev, hch⟩ := installBasisListH_sound hinv hag htrie h1
    have hne : kind ≠ .quotK := fun hk => hq (beq_iff_eq.mpr hk)
    exact ⟨hle, hag', ht', hrev, fun hk => absurd hk hne, hch⟩

private theorem seqInstallList_core {md : Mode} (env₀ : Env md) :
    ∀ {cis : List (ConstantInfo md)} {ctx ctx' : FinalHEnv md} {limit limit' : Nat}
      {env env' : Env md} {tr tr' : FinalTrie md} {lc lc' : LiftCache md},
      FinalHEnvInv ctx →
      (∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit) →
      ctx.table.len.toNat ≤ limit →
      HEnvAgree ctx limit env →
      tr = mkTrieOfEnv env →
      FinalHCapsMatch ctx env₀ →
      (∀ {k v}, env₀.find? k = some v → env.find? k = some v) →
      lc.Sound →
      seqInstallList ctx limit env tr lc cis = .ok (ctx', limit', env', tr', lc') →
      FinalHEnvInv ctx' ∧
      ctx'.natOps = ctx.natOps ∧
      limit ≤ limit' ∧
      (∀ k p, ctx'.findSlot? k = some p → p.1.toNat ≤ limit') ∧
      ctx'.table.len.toNat ≤ limit' ∧
      HEnvAgree ctx' limit' env' ∧
      tr' = mkTrieOfEnv env' ∧
      FinalHCapsMatch ctx' env' ∧
      lc'.Sound ∧
      env'.consts = cis.reverse ++ env.consts ∧
      (∀ {k v}, env.find? k = some v → env'.find? k = some v) ∧
      BasisInstallRun env cis env'
  | [], ctx, ctx', limit, limit', env, env', tr, tr', lc, lc',
      hinv, hbd, hlen, hag, htr, hcaps₀, hfind₀, hlc, h => by
    unfold seqInstallList at h
    have ht := SilentM.ok.inj h
    have hcEq : ctx.refreshCaps limit = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : env = env' := congrArg (fun p => p.2.2.1) ht
    have htrEq : tr = tr' := congrArg (fun p => p.2.2.2.1) ht
    have hlcEq : lc = lc' := congrArg (fun p => p.2.2.2.2) ht
    subst hcEq; subst hlEq; subst heEq; subst htrEq; subst hlcEq
    exact ⟨FinalHEnv.refreshCaps_inv hinv limit,
      FinalHEnv.refreshCaps_natOps ctx limit,
      Nat.le_refl _,
      fun k p hp => hbd k p (by rw [← FinalHEnv.refreshCaps_findSlot? ctx limit]; exact hp),
      by rw [FinalHEnv.refreshCaps_table]; exact hlen,
      hag.refreshCaps limit, htr,
      FinalHCapsMatch.refresh_of_ext hfind₀ hag hcaps₀,
      hlc, rfl, id, rfl⟩
  | ci :: rest, ctx, ctx', limit, limit', env, env', tr, tr', lc, lc',
      hinv, hbd, hlen, hag, htr, hcaps₀, hfind₀, hlc, h => by
    unfold seqInstallList at h
    by_cases hlim : Nat.ble 1073741823 limit = true
    · rw [ite_eq_left hlim] at h; exact nomatch h
    rw [ite_eq_right hlim] at h
    have hlimLt : limit < 1073741823 := by
      cases hle : Nat.ble 1073741823 limit with
      | true => exact absurd hle hlim
      | false =>
        have : ¬ (1073741823 ≤ limit) := fun h0 => by rw [Nat.ble_eq_true_of_le h0] at hle; exact nomatch hle
        omega
    rw [indexedFind?_isSome_eq hag] at h
    by_cases hdup : (env.find? ci.name).isSome = true
    · rw [ite_eq_left hdup] at h; exact nomatch h
    rw [ite_eq_right hdup] at h; dsimp only at h
    have hnone : (env.find? ci.name).isNone = true := by
      cases hf : env.find? ci.name with
      | none => rfl
      | some _ => rw [hf] at hdup; exact absurd rfl hdup
    obtain ⟨hhW, hhTo, hlc1⟩ := hLiftConstInfoMemo_spec ci hlc
    rcases hli : hLiftConstInfoMemo ci lc with ⟨hci, lc1⟩
    simp only [hli] at hhW hhTo hlc1 h
    have hsFresh : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≠ limit + 1 := fun k p hp => by
      have := hbd k p hp; omega
    obtain ⟨_, hno1, hN1, hS1, hP1, _, _, _⟩ :=
      FinalHEnv.insertSlot_spec hinv (by omega) (by omega) (by omega) hsFresh hhW
    obtain ⟨hinv1, hbd1, hlen1, hag1⟩ :=
      HEnvAgree.step_insertSlot hinv hag hbd (by omega) (by omega) hhW hhTo
    have hcaps1 : FinalHCapsMatch (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci) env₀ :=
      ⟨hN1.trans hcaps₀.1, hS1.trans hcaps₀.2.1, hP1.trans hcaps₀.2.2⟩
    have hfindStep : ∀ {k v}, env.find? k = some v → (Env.mk (ci :: env.consts)).find? k = some v :=
      find_mono_cons_of_none hnone
    have hfind1 : ∀ {k v}, env₀.find? k = some v → (Env.mk (ci :: env.consts)).find? k = some v :=
      fun hf => hfindStep (hfind₀ hf)
    have htr1 : tr.overlay ci = mkTrieOfEnv ⟨ci :: env.consts⟩ := by rw [htr]; rfl
    obtain ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hlc', hrev, hfindR, hbr⟩ :=
      seqInstallList_core env₀ hinv1 hbd1 (by omega) hag1 htr1 hcaps1 hfind1 hlc1 h
    refine ⟨hinv', hno'.trans hno1, by omega, hbd', hlen', hag', htr', hcaps', hlc', ?_,
      fun hf => hfindR (hfindStep hf), hnone, hbr⟩
    rw [hrev, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem seqInstallList_spec {md : Mode} {cis : List (ConstantInfo md)}
    {ctx ctx' : FinalHEnv md} {limit limit' : Nat} {env env' : Env md}
    {tr tr' : FinalTrie md} {lc lc' : LiftCache md}
    (hinv : FinalHEnvInv ctx) (hbd : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit)
    (hlen : ctx.table.len.toNat ≤ limit) (hag : HEnvAgree ctx limit env)
    (htr : tr = mkTrieOfEnv env) (hcaps : FinalHCapsMatch ctx env) (hlc : lc.Sound)
    (h : seqInstallList ctx limit env tr lc cis = .ok (ctx', limit', env', tr', lc')) :
    FinalHEnvInv ctx' ∧ ctx'.natOps = ctx.natOps ∧ limit ≤ limit' ∧
    (∀ k p, ctx'.findSlot? k = some p → p.1.toNat ≤ limit') ∧ ctx'.table.len.toNat ≤ limit' ∧
    HEnvAgree ctx' limit' env' ∧ tr' = mkTrieOfEnv env' ∧ FinalHCapsMatch ctx' env' ∧
    lc'.Sound ∧ env'.consts = cis.reverse ++ env.consts ∧
    (∀ {k v}, env.find? k = some v → env'.find? k = some v) ∧ BasisInstallRun env cis env' :=
  seqInstallList_core env hinv hbd hlen hag htr hcaps id hlc h

theorem seqInstallBasis_sound {md : Mode} {st st' : CachedCheckState md} {kind : BasisKind}
    (hinv : FinalHEnvInv st.ctx) (hbd : ∀ k p, st.ctx.findSlot? k = some p → p.1.toNat ≤ st.limit)
    (hlen : st.ctx.table.len.toNat ≤ st.limit) (hag : HEnvAgree st.ctx st.limit st.env)
    (htr : st.indTrie = mkTrieOfEnv st.env) (hcaps : FinalHCapsMatch st.ctx st.env)
    (hrc : RecCtorsResolved st.env) (hlc : st.lc.Sound)
    (h : seqInstallBasis st kind = .ok st') :
    FinalHEnvInv st'.ctx ∧ st'.ctx.natOps = st.ctx.natOps ∧ st.limit ≤ st'.limit ∧
    (∀ k p, st'.ctx.findSlot? k = some p → p.1.toNat ≤ st'.limit) ∧
    st'.ctx.table.len.toNat ≤ st'.limit ∧
    HEnvAgree st'.ctx st'.limit st'.env ∧ st'.indTrie = mkTrieOfEnv st'.env ∧
    FinalHCapsMatch st'.ctx st'.env ∧ RecCtorsResolved st'.env ∧
    st'.cache = st.cache ∧ st'.lc.Sound ∧ st'.uc = st.uc ∧
    DeclBasisRun st.env kind st'.env := by
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩
  unfold seqInstallBasis at h; dsimp only at h
  simp only [basisKindIsQuotFO_eq, hOptIsEqA_eq, optIsEqAFO_eq, hag.1 eqName] at h
  by_cases hok : (!(kind == .quotK) || (env.find? eqName == some eqA)) = true
  case neg => simp [hok] at h
  simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hseq : seqInstallList ctx limit env indTrie lc kind.declsA with
  | error _ => simp only [hseq] at h; exact nomatch h
  | ok r =>
    obtain ⟨ctx', limit', env', indTrie', lc'⟩ := r
    simp only [hseq] at h
    obtain rfl := SilentM.ok.inj h
    obtain ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hlc', hrev, _, hbr⟩ :=
      seqInstallList_spec hinv hbd hlen hag htr hcaps hlc hseq
    have hrc' : RecCtorsResolved env' := by
      cases env' with
      | mk cs => dsimp only at hrev; subst hrev; exact RecCtorsResolved.of_basisList hrc kind
    have hq : kind = .quotK → env.find? eqName = some eqA := by
      intro hk; subst hk
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_or] at hok
      exact eq_of_beq hok
    exact ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc', rfl, hlc', rfl, hq, hbr⟩

/-! ## Section 6: Single-Decl, Batch, Sequential & Phase-B Soundness into `Semantics.DeclRunJ` -/

private theorem defnTailCached_state {md : Mode} {ctx2 : FinalHEnv md} {limit2 : Nat}
    {env2 : Env md} {tr2 : FinalTrie md} {lc2 : LiftCache md} {uc2 : UnliftCache md}
    {arena : DualArena md}
    {natStep : SilentM md (CheckCache md)} {cond : Bool}
    {divFn : CheckCache md → SilentM md (CheckCache md)} {st' : CachedCheckState md}
    (h : (match natStep with
      | .error _ => .error ()
      | .ok c5 =>
        if cond then
          match divFn c5 with
          | .ok c6 => .ok ⟨ctx2, limit2, env2, tr2, c6, lc2, uc2, arena⟩
          | .error _ => .error ()
        else .ok ⟨ctx2, limit2, env2, tr2, c5, lc2, uc2, arena⟩ : SilentM md (CachedCheckState md)) = .ok st') :
    st'.ctx = ctx2 ∧ st'.limit = limit2 ∧ st'.env = env2 ∧ st'.indTrie = tr2 ∧
    st'.lc = lc2 ∧ st'.uc = uc2 := by
  cases natStep with
  | error _ => exact nomatch h
  | ok c5 =>
    cases cond with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := SilentM.ok.inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | true =>
      simp only [ite_true] at h
      cases hd : divFn c5 with
      | error _ => simp only [hd] at h; exact nomatch h
      | ok c6 => simp only [hd] at h; obtain rfl := SilentM.ok.inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Backward `HNoLateAux` preservation for a single Mode-1 `checkDeclNative` step. -/
theorem checkDeclNative_noLateAux {md : Mode} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {st st' : CachedCheckState md} {d : Declaration md}
    (hinv : FinalHEnvInv st.ctx)
    (h : checkDeclNative fuel pre ev st d = .ok st') :
    st'.ctx.roles = st.ctx.roles ∧ st'.ctx.table = st.ctx.table ∧
    st.limit ≤ st'.limit ∧
    (HNoLateAux st.ctx st'.limit → HNoLateAux st.ctx st.limit) := by
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩
  dsimp only at hinv ⊢
  unfold checkDeclNative at h; dsimp only at h
  by_cases hanc : declAnchorOkFO d = true
  case neg => simp [hanc] at h
  simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases d with
  | defnDecl cv value hint =>
    dsimp only at h
    by_cases hct : keyIsCompilerTrustFO cv.name = true
    · rw [ite_eq_left hct] at h; exact nomatch h
    rw [ite_eq_right hct] at h
    cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok rcv =>
      simp only [hccv] at h
      obtain ⟨hcvn, hcvnp⟩ := checkConstantValCached_not_projFnShape hccv
      rcases hvl : hLiftExprIC value rcv.lc rcv.cache with ⟨valH, lc2, c1i⟩
      simp only [hvl] at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      rcases hcr : hConstsResolveAtC ctx limit valH c1i with ⟨resOk, c1a⟩
      simp only [hcr] at h
      split at h; · exact nomatch h
      cases hann : annotateCached fuel ctx pre 0 valH c1a with
      | err => simp only [hann] at h; exact nomatch h
      | ok jvH c2 =>
        simp only [hann] at h
        split at h; · exact nomatch h
        cases hinf : inferCached fuel ctx 0 jvH c2 with
        | err => simp only [hinf] at h; exact nomatch h
        | ok vtype c3 =>
          simp only [hinf] at h
          cases hde : isDefEqCached fuel ctx 0 vtype rcv.typeH c3 with
          | err => simp only [hde] at h; exact nomatch h
          | ok b c4 =>
            simp only [hde] at h
            cases b with
            | false => exact nomatch h
            | true =>
              rcases hunl : hUnliftIfChanged value valH jvH rcv.uc with ⟨jv, uc2⟩
              simp only [hunl] at h
              cases hsl : hSlotAdvance? ctx limit (.defnInfo rcv.cv jv hint) with
              | none => simp only [hsl] at h; exact nomatch h
              | some limit2 =>
                simp only [hsl] at h
                obtain ⟨hctxEq, hlimEq, _, _, _, _⟩ := defnTailCached_state h
                have hsucc := hSlotAdvance?_eq_succ hsl
                rw [hctxEq, hlimEq]
                exact ⟨FinalHEnv.refreshCaps_roles ctx limit2, FinalHEnv.refreshCaps_table ctx limit2,
                  by omega, HNoLateAux.step_nonProjShape hinv hsl (by show rcv.cv.name.isProjFnShape = false; rw [hcvn]; exact hcvnp)⟩
  | thmDecl cv value =>
    dsimp only at h
    by_cases hct : keyIsCompilerTrustFO cv.name = true
    · rw [ite_eq_left hct] at h; exact nomatch h
    rw [ite_eq_right hct] at h
    cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok rcv =>
      simp only [hccv] at h
      obtain ⟨hcvn, hcvnp⟩ := checkConstantValCached_not_projFnShape hccv
      cases hst : inferCached fuel ctx 0 rcv.typeH rcv.cache with
      | err => simp only [hst] at h; exact nomatch h
      | ok stype c2 =>
        simp only [hst] at h
        cases hso : ensureSortCached fuel ctx 0 stype c2 with
        | err => simp only [hso] at h; exact nomatch h
        | ok u c3 =>
          simp only [hso] at h
          split at h; · exact nomatch h
          rcases hvl : hLiftExprIC value rcv.lc c3 with ⟨valH, lc2, c3i⟩
          simp only [hvl] at h
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          rcases hcr : hConstsResolveAtC ctx limit valH c3i with ⟨resOk, c3a⟩
          simp only [hcr] at h
          split at h; · exact nomatch h
          cases hann : annotateCached fuel ctx pre 0 valH c3a with
          | err => simp only [hann] at h; exact nomatch h
          | ok jvH c4 =>
            simp only [hann] at h
            split at h; · exact nomatch h
            cases hinf : inferCached fuel ctx 0 jvH c4 with
            | err => simp only [hinf] at h; exact nomatch h
            | ok vtype c5 =>
              simp only [hinf] at h
              cases hde : isDefEqCached fuel ctx 0 vtype rcv.typeH c5 with
              | err => simp only [hde] at h; exact nomatch h
              | ok b c6 =>
                simp only [hde] at h
                cases b with
                | false => exact nomatch h
                | true =>
                  rcases hunl : hUnliftIfChanged value valH jvH rcv.uc with ⟨jv, uc2⟩
                  simp only [hunl] at h
                  cases hsl : hSlotAdvance? ctx limit (.thmInfo rcv.cv jv) with
                  | none => simp only [hsl] at h; exact nomatch h
                  | some lim' =>
                    simp only [hsl] at h
                    obtain rfl := SilentM.ok.inj h
                    have hsucc := hSlotAdvance?_eq_succ hsl
                    exact ⟨FinalHEnv.refreshCaps_roles ctx lim', FinalHEnv.refreshCaps_table ctx lim',
                      by dsimp only; omega, HNoLateAux.step_nonProjShape hinv hsl (by show rcv.cv.name.isProjFnShape = false; rw [hcvn]; exact hcvnp)⟩
  | opaqueDecl cv value =>
    dsimp only at h
    by_cases hct : keyIsCompilerTrustOpaqueFO cv.name = true
    · rw [ite_eq_left hct] at h
      split at h
      · split at h; · exact nomatch h
        rcases hvl : hOfExprMemo value lc with ⟨valH, lc1⟩
        simp only [hvl] at h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc1 uc with
        | error _ => simp only [hccv] at h; exact nomatch h
        | ok rcv =>
          simp only [hccv] at h; obtain rfl := SilentM.ok.inj h
          exact ⟨rfl, rfl, Nat.le_refl _, id⟩
      · exact nomatch h
    rw [ite_eq_right hct] at h
    by_cases hcta : keyIsCompilerTrustAxiomFO cv.name = true
    · rw [ite_eq_left hcta] at h; exact nomatch h
    rw [ite_eq_right hcta] at h
    cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok rcv =>
      simp only [hccv] at h
      obtain ⟨hcvn, hcvnp⟩ := checkConstantValCached_not_projFnShape hccv
      rcases hvl : hLiftExprIC value rcv.lc rcv.cache with ⟨valH, lc2, c1i⟩
      simp only [hvl] at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      rcases hcr : hConstsResolveAtC ctx limit valH c1i with ⟨resOk, c1a⟩
      simp only [hcr] at h
      split at h; · exact nomatch h
      cases hann : annotateCached fuel ctx pre 0 valH c1a with
      | err => simp only [hann] at h; exact nomatch h
      | ok jvH c2 =>
        simp only [hann] at h
        split at h; · exact nomatch h
        cases hinf : inferCached fuel ctx 0 jvH c2 with
        | err => simp only [hinf] at h; exact nomatch h
        | ok vtype c3 =>
          simp only [hinf] at h
          cases hde : isDefEqCached fuel ctx 0 vtype rcv.typeH c3 with
          | err => simp only [hde] at h; exact nomatch h
          | ok b c4 =>
            simp only [hde] at h
            cases b with
            | false => exact nomatch h
            | true =>
              cases hsl : hSlotAdvance? ctx limit (.axiomInfo rcv.cv) with
              | none => simp only [hsl] at h; exact nomatch h
              | some lim' =>
                simp only [hsl] at h
                obtain rfl := SilentM.ok.inj h
                have hsucc := hSlotAdvance?_eq_succ hsl
                exact ⟨FinalHEnv.refreshCaps_roles ctx lim', FinalHEnv.refreshCaps_table ctx lim',
                  by dsimp only; omega, HNoLateAux.step_nonProjShape hinv hsl (by show rcv.cv.name.isProjFnShape = false; rw [hcvn]; exact hcvnp)⟩
  | axiomDecl cv =>
    dsimp only at h
    by_cases hqs : keyEqArr cv.name quotSoundName = true
    · rw [ite_eq_left hqs] at h
      split at h
      · obtain rfl := SilentM.ok.inj h; exact ⟨rfl, rfl, Nat.le_refl _, id⟩
      · exact nomatch h
    rw [ite_eq_right hqs] at h
    by_cases hct : keyIsCompilerTrustAxiomFO cv.name = true
    · rw [ite_eq_left hct] at h
      split at h
      · split at h; · exact nomatch h
        split at h
        · cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
          | error _ => simp only [hccv] at h; exact nomatch h
          | ok rcv => simp only [hccv] at h; obtain rfl := SilentM.ok.inj h; exact ⟨rfl, rfl, Nat.le_refl _, id⟩
        · split at h; · exact nomatch h
          rcases hty : hOfExprMemo cv.type lc with ⟨tyH, lc1⟩
          simp only [hty] at h
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          obtain rfl := SilentM.ok.inj h; exact ⟨rfl, rfl, Nat.le_refl _, id⟩
      · exact nomatch h
    rw [ite_eq_right hct] at h
    by_cases hcto : keyIsCompilerTrustOpaqueFO cv.name = true
    · rw [ite_eq_left hcto] at h; exact nomatch h
    rw [ite_eq_right hcto] at h
    cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok rcv =>
      simp only [hccv] at h
      obtain ⟨hcvn, hcvnp⟩ := checkConstantValCached_not_projFnShape hccv
      by_cases hstd : hStdAxiomOk ctx limit rcv.cv = true
      · rw [ite_eq_left hstd] at h
        cases hsl : hSlotAdvance? ctx limit (.axiomInfo rcv.cv) with
        | none => simp only [hsl] at h; exact nomatch h
        | some lim' =>
          simp only [hsl] at h; obtain rfl := SilentM.ok.inj h
          have hsucc := hSlotAdvance?_eq_succ hsl
          exact ⟨FinalHEnv.refreshCaps_roles ctx lim', FinalHEnv.refreshCaps_table ctx lim',
            by dsimp only; omega, HNoLateAux.step_nonProjShape hinv hsl (by show rcv.cv.name.isProjFnShape = false; rw [hcvn]; exact hcvnp)⟩
      · rw [ite_eq_right hstd] at h
        split at h; · exact nomatch h
        split at h
        · obtain rfl := SilentM.ok.inj h; exact ⟨rfl, rfl, Nat.le_refl _, id⟩
        · exact nomatch h
  | basisDecl kind =>
    exact checkBasisDeclCached_noLateAux (st := ⟨ctx, limit, env, indTrie, cache.bumpIntern, lc, uc, arena.resetLocal⟩) hinv h
  | indDecl block nP =>
    dsimp only at h
    rcases hsh : hIndShapeOkC ctx limit block cache.bumpIntern lc with ⟨shapeOk, cache0, lc0⟩
    simp only [hsh] at h
    by_cases hok : shapeOk = true
    case neg => simp [hok] at h
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hpin : basisPinHitFO block with
    | some kind =>
      simp only [hpin] at h
      exact checkBasisDeclCached_noLateAux (st := ⟨ctx, limit, env, indTrie, cache0, lc0, uc, arena.resetLocal⟩) hinv h
    | none =>
      simp only [hpin] at h
      by_cases hnp : indParamsOkFO nP block = true
      case neg => rw [ite_eq_right hnp] at h; exact nomatch h
      rw [ite_eq_left hnp] at h
      cases hparts : blockParts?FO nP block with
      | none => simp only [hparts] at h; exact nomatch h
      | some p =>
        simp only [hparts] at h
        cases hrr : checkBlockWithTrie indTrie block p ctx.natOps with
        | error _ => simp only [hrr] at h; exact nomatch h
        | ok added =>
          simp only [hrr] at h
          by_cases hnb : hAddedNoBackAux ctx limit added = true
          case neg => simp [hnb] at h
          simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hsl : hSlotAdvanceRev? ctx limit added with
          | none => simp only [hsl] at h; exact nomatch h
          | some lim' =>
            simp only [hsl] at h
            split at h
            · obtain rfl := SilentM.ok.inj h
              obtain ⟨hle, _⟩ := hSlotAdvanceRev?_mem hinv hsl
              exact ⟨FinalHEnv.refreshCaps_roles ctx lim', FinalHEnv.refreshCaps_table ctx lim',
                hle, HNoLateAux.step_added_shape hinv hsl hnb⟩
            · exact nomatch h
  | quotDecl k cv =>
    dsimp only at h
    split at h
    · cases k with
      | type => exact checkBasisDeclCached_noLateAux (st := ⟨ctx, limit, env, indTrie, cache.bumpIntern, lc, uc, arena.resetLocal⟩) hinv h
      | ctor | lift | ind | sound =>
        obtain rfl := SilentM.ok.inj h; exact ⟨rfl, rfl, Nat.le_refl _, id⟩
    · exact nomatch h

/-- Backward `HNoLateAux` preservation across Mode-1 `checkDeclsNativeBatch`. -/
theorem checkDeclsNativeBatch_noLateAux {md : Mode} {fuel : Nat} {pre : Bool} {ev : Evidences md} :
    ∀ {ds : List (Declaration md)} {st st' : CachedCheckState md},
      FinalHEnvInv st.ctx →
      checkDeclsNativeBatch fuel pre ev st ds = .ok st' →
      st'.ctx.roles = st.ctx.roles ∧ st'.ctx.table = st.ctx.table ∧
      st.limit ≤ st'.limit ∧
      (HNoLateAux st.ctx st'.limit → HNoLateAux st.ctx st.limit)
  | [], _, _, _, h => by
    obtain rfl := SilentM.ok.inj h; exact ⟨rfl, rfl, Nat.le_refl _, id⟩
  | d :: ds, st, st', hinv, h => by
    unfold checkDeclsNativeBatch at h
    cases hd : checkDeclNative fuel pre ev st d with
    | error _ => simp only [hd] at h; exact nomatch h
    | ok st1 =>
      simp only [hd] at h
      obtain ⟨hr1, ht1, hle1, hnla1⟩ := checkDeclNative_noLateAux hinv hd
      have hinv1 : FinalHEnvInv st1.ctx := FinalHEnv.inv_of_eq hinv hr1 ht1
      obtain ⟨hr2, ht2, hle2, hnla2⟩ := checkDeclsNativeBatch_noLateAux hinv1 h
      refine ⟨hr2.trans hr1, ht2.trans ht1, Nat.le_trans hle1 hle2, fun hn => ?_⟩
      exact hnla1 (HNoLateAux.of_eq (hnla2 (HNoLateAux.of_eq hn hr1 ht1)) hr1.symm ht1.symm)

private theorem map_pair_toExpr_hLiftExpr {md : Mode} :
    ∀ eqs : List (Expr md × Expr md),
      ((eqs.map fun p => (hLiftExpr p.1, hLiftExpr p.2)).map fun p => (p.1.toExpr, p.2.toExpr)) = eqs
  | [] => rfl
  | p :: rest => by
    simp only [List.map_cons, (hLiftExpr_spec p.1).2, (hLiftExpr_spec p.2).2,
      map_pair_toExpr_hLiftExpr rest]

/-- **Per-declaration step soundness for Mode-1 `checkDeclNative`**:
every accepted declaration against immortal read-only `st.ctx` (`FinalHEnv`) preserves all
invariants (`FinalHEnvInv`, `HEnvAgree`, `indTrie = mkTrieOfEnv env`, `FinalHCapsMatch`,
`RecCtorsResolved`, `lc.Sound`, `uc.Sound`, and `st'.cache.Ok st.env`, weakened to `st'.env`
in `NativeRef` via `CheckCache.Ok.weaken`) and produces either an inert no-op or a
`Semantics.DeclRunJ J` step. -/
theorem checkDeclNative_step {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {st st' : CachedCheckState md} {d : Declaration md}
    (hinv : FinalHEnvInv st.ctx)
    (hag : HEnvAgree st.ctx st.limit st.env) (hnla : HNoLateAux st.ctx st.limit)
    (htrie : st.indTrie = mkTrieOfEnv st.env) (hcaps : FinalHCapsMatch st.ctx st.env)
    (hwf : EnvWF st.env) (hrc : RecCtorsResolved st.env)
    (hnop : st.ctx.natOps = true → NatOpGuardInv st.env)
    (hc : st.cache.Ok st.env) (hlc : st.lc.Sound) (huc : st.uc.Sound)
    (h : checkDeclNative fuel pre ev st d = .ok st') :
    st'.ctx.roles = st.ctx.roles ∧ st'.ctx.table = st.ctx.table ∧ st'.ctx.natOps = st.ctx.natOps ∧
    st.limit ≤ st'.limit ∧ HEnvAgree st.ctx st'.limit st'.env ∧
    st'.indTrie = mkTrieOfEnv st'.env ∧ FinalHCapsMatch st'.ctx st'.env ∧
    RecCtorsResolved st'.env ∧ st'.cache.Ok st.env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
    (st'.env = st.env ∨
     DeclRunJ J
       (DeclUniformRunJ J Rules.Red st.env)
       st.env d st'.env) := by
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩
  dsimp only at hinv hag hnla htrie hcaps hwf hrc hnop hc hlc huc ⊢
  have hfa : FinalHEnvAgree env ctx := FinalHEnvAgree.of_caps hag hnla hcaps
  have hSC : StoreClosed env := StoreClosed.of_envWF hwf
  have hcB : cache.bumpIntern.Ok env := hc.bumpIntern
  unfold checkDeclNative at h; dsimp only at h
  by_cases hanc : declAnchorOkFO d = true
  case neg => simp [hanc] at h
  simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  simp only [keyListContainsFO_eq, evidenceDefeqOkFO_eq, natOpDepsFO_eq, natOpEquationsFO_eq,
    anchorMismatch?FO_eq, keyEqArr_eq, quotSoundAxiomCanonEqFO_eq, natListNodupFO_eq,
    basisPinHitFO_eq, indParamsOkFO_eq, quotPinHitFO_eq,
    keyIsCompilerTrustFO_eq, keyIsCompilerTrustAxiomFO_eq,
    keyIsCompilerTrustOpaqueFO_eq, keyIsTrustCompilerFO_eq] at h
  cases d with
  | defnDecl cv value hint =>
    dsimp only at h
    by_cases hct : cv.name.isCompilerTrust = true
    · rw [ite_eq_left hct] at h; exact nomatch h
    rw [ite_eq_right hct] at h
    cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok rcv =>
      simp only [hccv] at h
      obtain ⟨type', hcvEq, hty'W, hty'E, hc1, hlc1, huc1, hcvJ⟩ :=
        checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hcB hlc huc hccv
      have htypeRes : type'.constsResolve env = true := hcvJ.2.2.2.2.2.2.2.2.1
      obtain ⟨hvalW, hvalE, hlc2, hc1i⟩ := hLiftExprIC_spec value hlc1 hc1
      rcases hvl : hLiftExprIC value rcv.lc rcv.cache with ⟨valH, lc2, c1i⟩
      simp only [hvl] at hvalW hvalE hlc2 hc1i h
      rw [hvalW.looseBVarsBounded_eq 0, hvalE] at h
      by_cases hlbv : value.looseBVarsBounded 0 = true
      case neg => simp [hlbv] at h
      simp only [hlbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rw [hvalW.hasFvar_eq, hvalE] at h
      by_cases hfvv : value.hasFvar = true
      · rw [ite_eq_left hfvv] at h; exact nomatch h
      rw [ite_eq_right hfvv] at h
      have hfvvF : value.hasFvar = false := by
        cases hf : value.hasFvar with
        | false => rfl
        | true => exact absurd hf hfvv
      obtain ⟨hcrImp, hc1a⟩ := hConstsResolveAtC_sound hag hfa.caps hvalW hc1i
      rcases hcr : hConstsResolveAtC ctx limit valH c1i with ⟨resOk, c1a⟩
      simp only [hcr] at hcrImp hc1a h
      by_cases hrok : resOk = true
      case neg => simp [hrok] at h
      simp only [hrok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hcr0 : valH.toExpr.constsResolve env = true := hcrImp hrok
      cases hann : annotateCached fuel ctx pre 0 valH c1a with
      | err => simp only [hann] at h; exact nomatch h
      | ok jvH c2 =>
        simp only [hann] at h
        obtain ⟨hjvW, hjvRes, hAnnV, hc2⟩ := annotateCached_sound hfa hwf hrc hnop hvalW hcr0 hc1a hann
        rw [hvalE] at hAnnV
        by_cases hlpv : (hAllLevelParamsDefined rcv.cv.levelParams jvH &&
            Bool.casesOn (motive := fun _ => Bool) pre
              (hAllLevelParamsDefined rcv.cv.levelParams valH) true) = true
        case neg => simp [hlpv] at h
        simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hlpv2 : jvH.toExpr.allLevelParamsDefined cv.levelParams = true := by
          have h1 := (Bool.and_eq_true _ _).mp hlpv |>.1
          rw [hcvEq, hAllLevelParamsDefined_eq cv.levelParams hjvW] at h1; exact h1
        cases hinf : inferCached fuel ctx 0 jvH c2 with
        | err => simp only [hinf] at h; exact nomatch h
        | ok vtype c3 =>
          simp only [hinf] at h
          obtain ⟨hvtyW, hvtyRes, hInfV, hc3⟩ := inferCached_sound hfa hwf hrc hnop hjvW hjvRes hc2 hinf
          cases hde : isDefEqCached fuel ctx 0 vtype rcv.typeH c3 with
          | err => simp only [hde] at h; exact nomatch h
          | ok b c4 =>
            simp only [hde] at h
            cases b with
            | false => exact nomatch h
            | true =>
              obtain ⟨hc4, hDefV⟩ := isDefEqCached_sound hfa hwf hrc hnop hvtyW hty'W hvtyRes (hty'E ▸ htypeRes) hc3 hde
              obtain ⟨hjvE, huc2⟩ := hUnliftIfChanged_spec hvalW hvalE hjvW huc1
              rcases hunl : hUnliftIfChanged value valH jvH rcv.uc with ⟨jv, uc2⟩
              simp only [hunl] at hjvE huc2 h
              cases hsl : hSlotAdvance? ctx limit (.defnInfo rcv.cv jv hint) with
              | none => simp only [hsl] at h; exact nomatch h
              | some limit2 =>
                simp only [hsl] at h
                obtain ⟨hsucc, hag2⟩ := hag.step_slot hinv hsl
                subst hsucc
                have hcaps2 := FinalHCapsMatch.refresh_of_ext (hEnvAgree_mono_find hag hag2 (Nat.le_succ limit)) hag2 hcaps
                have hrc2 : RecCtorsResolved ⟨.defnInfo rcv.cv jv hint :: env.consts⟩ :=
                  hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
                have htr2 : indTrie.overlay (.defnInfo rcv.cv jv hint) =
                    mkTrieOfEnv ⟨.defnInfo rcv.cv jv hint :: env.consts⟩ := by rw [htrie]; rfl
                have hvfJ : ValueFrontRunJ J env cv value type' jv :=
                  ⟨hlbv, hfvvF, hJ.annot env 0 value jv (hjvE ▸ hAnnV),
                    hjvE ▸ hlpv2, hjvE ▸ hjvRes, vtype.toExpr,
                    hJ.infer env 0 jv vtype.toExpr (hjvE ▸ hInfV),
                    hJ.defeq env 0 vtype.toExpr type' (hty'E ▸ hDefV rfl)⟩
                have hcvName : rcv.cv.name = cv.name := by rw [hcvEq]
                have hnatStep : ∃ c5, c5.Ok env ∧
                    (natOpNames.contains cv.name = true →
                      natOpGuard ⟨.defnInfo rcv.cv jv hint :: env.consts⟩ cv.name = true ∧
                      (natOpDeps cv.name).all (natOpStoredOk ⟨.defnInfo rcv.cv jv hint :: env.consts⟩) = true ∧
                      NatEqsRunJ J env
                        ((natOpEquations 0 cv.name).map fun eq =>
                          (Expr.substConst0 cv.name jv eq.1, Expr.substConst0 cv.name jv eq.2))) ∧
                    ((if natDivModNames.contains cv.name then
                        match checkDivModEvidenceCached fuel pre ev ctx ctx indTrie limit (limit + 1)
                            cv.name jv c5 with
                        | .ok c6 => .ok ⟨ctx.refreshCaps (limit + 1), limit + 1,
                            ⟨.defnInfo rcv.cv jv hint :: env.consts⟩,
                            indTrie.overlay (.defnInfo rcv.cv jv hint), c6, lc2, uc2, arena.resetLocal.cycleDeclScratch rcv.typeH⟩
                        | .error _ => .error ()
                      else .ok ⟨ctx.refreshCaps (limit + 1), limit + 1,
                          ⟨.defnInfo rcv.cv jv hint :: env.consts⟩,
                          indTrie.overlay (.defnInfo rcv.cv jv hint), c5, lc2, uc2, arena.resetLocal.cycleDeclScratch rcv.typeH⟩) :
                      SilentM md (CachedCheckState md)) = .ok st' := by
                  rw [hcvName] at h
                  by_cases hno : natOpNames.contains cv.name = true
                  · rw [ite_eq_left hno] at h
                    by_cases hev : evidenceDefeqOk ev cv.name = true
                    case neg => simp [hev] at h
                    simp only [hev, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    rw [hNatOpGuard_eq hag2, hAllNatOpStoredOk_eq hag2, substNatOpEqs_eq] at h
                    by_cases hg : (natOpGuard ⟨.defnInfo rcv.cv jv hint :: env.consts⟩ cv.name &&
                        (natOpDeps cv.name).all (natOpStoredOk ⟨.defnInfo rcv.cv jv hint :: env.consts⟩)) = true
                    case neg => simp [hg] at h
                    simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨hg1, hg2⟩ := (Bool.and_eq_true _ _).mp hg
                    by_cases heqr : hAllNatOpEqsResolveAt ctx limit
                        (((natOpEquations 0 cv.name).map fun eq =>
                          (Expr.substConst0 cv.name jv eq.1, Expr.substConst0 cv.name jv eq.2)).map
                            fun p => (hLiftExpr p.1, hLiftExpr p.2)) = true
                    case neg =>
                      have heqrF := Bool.eq_false_iff.mpr heqr
                      simp only [heqrF, Bool.not_false, ↓reduceIte] at h
                      exact nomatch h
                    simp only [heqr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    cases hcert : certifyNatEqsCached fuel ctx
                        (((natOpEquations 0 cv.name).map fun eq =>
                          (Expr.substConst0 cv.name jv eq.1, Expr.substConst0 cv.name jv eq.2)).map
                            fun p => (hLiftExpr p.1, hLiftExpr p.2)) c4 with
                    | err => simp only [hcert] at h; exact nomatch h
                    | ok okB c5 =>
                      simp only [hcert] at h
                      cases okB with
                      | false => exact nomatch h
                      | true =>
                        dsimp only at h
                        have heqW : ∀ eq ∈ (((natOpEquations 0 cv.name).map fun eq =>
                            (Expr.substConst0 cv.name jv eq.1, Expr.substConst0 cv.name jv eq.2)).map
                              fun p => (hLiftExpr p.1, hLiftExpr p.2)),
                            eq.1.Wf ∧ eq.2.Wf ∧ eq.1.toExpr.constsResolve env = true ∧
                            eq.2.toExpr.constsResolve env = true := by
                          intro eq heq
                          obtain ⟨p, _, rfl⟩ := List.mem_map.mp heq
                          obtain ⟨h1C, h2C⟩ := hAllNatOpEqsResolveAt_sound hag heqr _ heq
                          exact ⟨(hLiftExpr_spec p.1).1, (hLiftExpr_spec p.2).1, h1C, h2C⟩
                        obtain ⟨hc5, hneqJ⟩ := certifyNatEqsCached_rulesJ hJ hfa hwf hrc hnop heqW hc4 hcert
                        rw [map_pair_toExpr_hLiftExpr] at hneqJ
                        exact ⟨c5, hc5, fun _ => ⟨hg1, hg2, hneqJ⟩, h⟩
                  · rw [ite_eq_right hno] at h; dsimp only at h
                    exact ⟨c4, hc4, fun hc0 => absurd hc0 hno, h⟩
                obtain ⟨c5, hc5, hnatJ, hdiv⟩ := hnatStep
                by_cases hdm : natDivModNames.contains cv.name = true
                · rw [ite_eq_left hdm] at hdiv
                  cases hde2 : checkDivModEvidenceCached fuel pre ev ctx ctx indTrie limit (limit + 1)
                      cv.name jv c5 with
                  | error _ => simp only [hde2] at hdiv; exact nomatch hdiv
                  | ok c6 =>
                    simp only [hde2] at hdiv
                    obtain rfl := SilentM.ok.inj hdiv
                    obtain ⟨hc6, hdg', proofs, hcg, hcj⟩ :=
                      checkDivModEvidenceCached_rulesJ hJ hfa hag hag2 hcaps hwf hrc hnop hc5 hde2
                    exact ⟨FinalHEnv.refreshCaps_roles ctx _, FinalHEnv.refreshCaps_table ctx _,
                      FinalHEnv.refreshCaps_natOps ctx _, Nat.le_succ limit, hag2, htr2, hcaps2,
                      hrc2, hc6, hlc2, huc2,
                      Or.inr ⟨type', jv, hcvJ, hvfJ, by rw [hcvEq], hnatJ,
                        fun _ => ⟨hdg', proofs, hcg, hcj⟩⟩⟩
                · rw [ite_eq_right hdm] at hdiv
                  obtain rfl := SilentM.ok.inj hdiv
                  exact ⟨FinalHEnv.refreshCaps_roles ctx _, FinalHEnv.refreshCaps_table ctx _,
                    FinalHEnv.refreshCaps_natOps ctx _, Nat.le_succ limit, hag2, htr2, hcaps2,
                    hrc2, hc5, hlc2, huc2,
                    Or.inr ⟨type', jv, hcvJ, hvfJ, by rw [hcvEq], hnatJ,
                      fun hc0 => absurd hc0 hdm⟩⟩
  | thmDecl cv value =>
    dsimp only at h
    by_cases hct : cv.name.isCompilerTrust = true
    · rw [ite_eq_left hct] at h; exact nomatch h
    rw [ite_eq_right hct] at h
    cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok rcv =>
      simp only [hccv] at h
      obtain ⟨type', hcvEq, hty'W, hty'E, hc1, hlc1, huc1, hcvJ⟩ :=
        checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hcB hlc huc hccv
      have htypeRes : type'.constsResolve env = true := hcvJ.2.2.2.2.2.2.2.2.1
      cases hst : inferCached fuel ctx 0 rcv.typeH rcv.cache with
      | err => simp only [hst] at h; exact nomatch h
      | ok stype c2 =>
        simp only [hst] at h
        obtain ⟨hstyW, hstyRes, hStR, hc2⟩ :=
          inferCached_sound hfa hwf hrc hnop hty'W (hty'E ▸ htypeRes) hc1 hst
        cases hso : ensureSortCached fuel ctx 0 stype c2 with
        | err => simp only [hso] at h; exact nomatch h
        | ok u c3 =>
          simp only [hso] at h
          obtain ⟨hSortR, hc3⟩ := ensureSortCached_sound hfa hwf hrc hnop hstyW hstyRes hc2 hso
          by_cases hz0 : Level.isAlwaysZero u = true
          case neg => simp [hz0] at h
          simp only [hz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hvalW, hvalE, hlc2, hc3i⟩ := hLiftExprIC_spec value hlc1 hc3
          rcases hvl : hLiftExprIC value rcv.lc c3 with ⟨valH, lc2, c3i⟩
          simp only [hvl] at hvalW hvalE hlc2 hc3i h
          rw [hvalW.looseBVarsBounded_eq 0, hvalE] at h
          by_cases hlbv : value.looseBVarsBounded 0 = true
          case neg => simp [hlbv] at h
          simp only [hlbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          rw [hvalW.hasFvar_eq, hvalE] at h
          by_cases hfvv : value.hasFvar = true
          · rw [ite_eq_left hfvv] at h; exact nomatch h
          rw [ite_eq_right hfvv] at h
          have hfvvF : value.hasFvar = false := by
            cases hf : value.hasFvar with
            | false => rfl
            | true => exact absurd hf hfvv
          obtain ⟨hcrImp, hc3a⟩ := hConstsResolveAtC_sound hag hfa.caps hvalW hc3i
          rcases hcr : hConstsResolveAtC ctx limit valH c3i with ⟨resOk, c3a⟩
          simp only [hcr] at hcrImp hc3a h
          by_cases hrok : resOk = true
          case neg => simp [hrok] at h
          simp only [hrok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          have hcr0 : valH.toExpr.constsResolve env = true := hcrImp hrok
          cases hann : annotateCached fuel ctx pre 0 valH c3a with
          | err => simp only [hann] at h; exact nomatch h
          | ok jvH c4 =>
            simp only [hann] at h
            obtain ⟨hjvW, hjvRes, hAnnV, hc4⟩ := annotateCached_sound hfa hwf hrc hnop hvalW hcr0 hc3a hann
            rw [hvalE] at hAnnV
            by_cases hlpv : (hAllLevelParamsDefined rcv.cv.levelParams jvH &&
                Bool.casesOn (motive := fun _ => Bool) pre
                  (hAllLevelParamsDefined rcv.cv.levelParams valH) true) = true
            case neg => simp [hlpv] at h
            simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have hlpv2 : jvH.toExpr.allLevelParamsDefined cv.levelParams = true := by
              have h1 := (Bool.and_eq_true _ _).mp hlpv |>.1
              rw [hcvEq, hAllLevelParamsDefined_eq cv.levelParams hjvW] at h1; exact h1
            cases hinf : inferCached fuel ctx 0 jvH c4 with
            | err => simp only [hinf] at h; exact nomatch h
            | ok vtype c5 =>
              simp only [hinf] at h
              obtain ⟨hvtyW, hvtyRes, hInfV, hc5⟩ := inferCached_sound hfa hwf hrc hnop hjvW hjvRes hc4 hinf
              cases hde : isDefEqCached fuel ctx 0 vtype rcv.typeH c5 with
              | err => simp only [hde] at h; exact nomatch h
              | ok b c6 =>
                simp only [hde] at h
                cases b with
                | false => exact nomatch h
                | true =>
                  obtain ⟨hc6, hDefV⟩ :=
                    isDefEqCached_sound hfa hwf hrc hnop hvtyW hty'W hvtyRes (hty'E ▸ htypeRes) hc5 hde
                  obtain ⟨hjvE, huc2⟩ := hUnliftIfChanged_spec hvalW hvalE hjvW huc1
                  rcases hunl : hUnliftIfChanged value valH jvH rcv.uc with ⟨jv, uc2⟩
                  simp only [hunl] at hjvE huc2 h
                  cases hsl : hSlotAdvance? ctx limit (.thmInfo rcv.cv jv) with
                  | none => simp only [hsl] at h; exact nomatch h
                  | some lim' =>
                    simp only [hsl] at h
                    obtain rfl := SilentM.ok.inj h
                    obtain ⟨hsucc, hag'⟩ := hag.step_slot hinv hsl
                    subst hsucc
                    have hcaps' := FinalHCapsMatch.refresh_of_ext (hEnvAgree_mono_find hag hag' (Nat.le_succ limit)) hag' hcaps
                    have hrc' : RecCtorsResolved ⟨.thmInfo rcv.cv jv :: env.consts⟩ :=
                      hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
                    have htr' : indTrie.overlay (.thmInfo rcv.cv jv) =
                        mkTrieOfEnv ⟨.thmInfo rcv.cv jv :: env.consts⟩ := by rw [htrie]; rfl
                    exact ⟨FinalHEnv.refreshCaps_roles ctx _, FinalHEnv.refreshCaps_table ctx _,
                      FinalHEnv.refreshCaps_natOps ctx _, Nat.le_succ limit, hag', htr', hcaps',
                      hrc', hc6, hlc2, huc2,
                      Or.inr ⟨type', jv, hcvJ,
                        ⟨stype.toExpr, u,
                          hJ.infer env 0 type' stype.toExpr (hty'E ▸ hStR),
                          hJ.sort env 0 stype.toExpr u hSortR,
                          hJ.isZero u (Level.isAlwaysZero_sound hz0)⟩,
                        ⟨hlbv, hfvvF, hJ.annot env 0 value jv (hjvE ▸ hAnnV),
                          hjvE ▸ hlpv2, hjvE ▸ hjvRes, vtype.toExpr,
                          hJ.infer env 0 jv vtype.toExpr (hjvE ▸ hInfV),
                          hJ.defeq env 0 vtype.toExpr type' (hty'E ▸ hDefV rfl)⟩,
                        by rw [hcvEq, hJ.thmValue value jv]⟩⟩
  | opaqueDecl cv value =>
    dsimp only at h
    by_cases hct : cv.name.isCompilerTrustOpaque = true
    · rw [ite_eq_left hct] at h
      split at h
      · split at h; · exact nomatch h
        obtain ⟨_, _, hlc1⟩ := hOfExprMemo_spec value lc hlc
        rcases hvl : hOfExprMemo value lc with ⟨valH, lc1⟩
        simp only [hvl] at hlc1 h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc1 uc with
        | error _ => simp only [hccv] at h; exact nomatch h
        | ok rcv =>
          simp only [hccv] at h
          obtain ⟨_, _, _, _, hc1, hlc2, huc1, _⟩ :=
            checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hcB hlc1 huc hccv
          obtain rfl := SilentM.ok.inj h
          exact ⟨rfl, rfl, rfl, Nat.le_refl _, hag, htrie, hcaps, hrc, hc1, hlc2, huc1, Or.inl rfl⟩
      · exact nomatch h
    rw [ite_eq_right hct] at h
    by_cases hcta : cv.name.isCompilerTrustAxiom = true
    · rw [ite_eq_left hcta] at h; exact nomatch h
    rw [ite_eq_right hcta] at h
    cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok rcv =>
      simp only [hccv] at h
      obtain ⟨type', hcvEq, hty'W, hty'E, hc1, hlc1, huc1, hcvJ⟩ :=
        checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hcB hlc huc hccv
      have htypeRes : type'.constsResolve env = true := hcvJ.2.2.2.2.2.2.2.2.1
      obtain ⟨hvalW, hvalE, hlc2, hc1i⟩ := hLiftExprIC_spec value hlc1 hc1
      rcases hvl : hLiftExprIC value rcv.lc rcv.cache with ⟨valH, lc2, c1i⟩
      simp only [hvl] at hvalW hvalE hlc2 hc1i h
      rw [hvalW.looseBVarsBounded_eq 0, hvalE] at h
      by_cases hlbv : value.looseBVarsBounded 0 = true
      case neg => simp [hlbv] at h
      simp only [hlbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rw [hvalW.hasFvar_eq, hvalE] at h
      by_cases hfvv : value.hasFvar = true
      · rw [ite_eq_left hfvv] at h; exact nomatch h
      rw [ite_eq_right hfvv] at h
      have hfvvF : value.hasFvar = false := by
        cases hf : value.hasFvar with
        | false => rfl
        | true => exact absurd hf hfvv
      obtain ⟨hcrImp, hc1a⟩ := hConstsResolveAtC_sound hag hfa.caps hvalW hc1i
      rcases hcr : hConstsResolveAtC ctx limit valH c1i with ⟨resOk, c1a⟩
      simp only [hcr] at hcrImp hc1a h
      by_cases hrok : resOk = true
      case neg => simp [hrok] at h
      simp only [hrok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hcr0 : valH.toExpr.constsResolve env = true := hcrImp hrok
      cases hann : annotateCached fuel ctx pre 0 valH c1a with
      | err => simp only [hann] at h; exact nomatch h
      | ok jvH c2 =>
        simp only [hann] at h
        obtain ⟨hjvW, hjvRes, hAnnV, hc2⟩ := annotateCached_sound hfa hwf hrc hnop hvalW hcr0 hc1a hann
        rw [hvalE] at hAnnV
        by_cases hlpv : (hAllLevelParamsDefined rcv.cv.levelParams jvH &&
            Bool.casesOn (motive := fun _ => Bool) pre
              (hAllLevelParamsDefined rcv.cv.levelParams valH) true) = true
        case neg => simp [hlpv] at h
        simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hlpv2 : jvH.toExpr.allLevelParamsDefined cv.levelParams = true := by
          have h1 := (Bool.and_eq_true _ _).mp hlpv |>.1
          rw [hcvEq, hAllLevelParamsDefined_eq cv.levelParams hjvW] at h1; exact h1
        cases hinf : inferCached fuel ctx 0 jvH c2 with
        | err => simp only [hinf] at h; exact nomatch h
        | ok vtype c3 =>
          simp only [hinf] at h
          obtain ⟨hvtyW, hvtyRes, hInfV, hc3⟩ := inferCached_sound hfa hwf hrc hnop hjvW hjvRes hc2 hinf
          cases hde : isDefEqCached fuel ctx 0 vtype rcv.typeH c3 with
          | err => simp only [hde] at h; exact nomatch h
          | ok b c4 =>
            simp only [hde] at h
            cases b with
            | false => exact nomatch h
            | true =>
              obtain ⟨hc4, hDefV⟩ :=
                isDefEqCached_sound hfa hwf hrc hnop hvtyW hty'W hvtyRes (hty'E ▸ htypeRes) hc3 hde
              cases hsl : hSlotAdvance? ctx limit (.axiomInfo rcv.cv) with
              | none => simp only [hsl] at h; exact nomatch h
              | some lim' =>
                simp only [hsl] at h
                obtain rfl := SilentM.ok.inj h
                obtain ⟨hsucc, hag'⟩ := hag.step_slot hinv hsl
                subst hsucc
                have hcaps' := FinalHCapsMatch.refresh_of_ext (hEnvAgree_mono_find hag hag' (Nat.le_succ limit)) hag' hcaps
                have hrc' : RecCtorsResolved ⟨.axiomInfo rcv.cv :: env.consts⟩ :=
                  hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
                have htr' : indTrie.overlay (.axiomInfo rcv.cv) =
                    mkTrieOfEnv ⟨.axiomInfo rcv.cv :: env.consts⟩ := by rw [htrie]; rfl
                exact ⟨FinalHEnv.refreshCaps_roles ctx _, FinalHEnv.refreshCaps_table ctx _,
                  FinalHEnv.refreshCaps_natOps ctx _, Nat.le_succ limit, hag', htr', hcaps',
                  hrc', hc4, hlc2, huc1,
                  Or.inr ⟨type', jvH.toExpr, hcvJ,
                    ⟨hlbv, hfvvF, hJ.annot env 0 value jvH.toExpr hAnnV,
                      hlpv2, hjvRes, vtype.toExpr,
                      hJ.infer env 0 jvH.toExpr vtype.toExpr hInfV,
                      hJ.defeq env 0 vtype.toExpr type' (hty'E ▸ hDefV rfl)⟩,
                    by rw [hcvEq]⟩⟩
  | axiomDecl cv =>
    dsimp only at h
    by_cases hqs : (cv.name == quotSoundName) = true
    · rw [ite_eq_left hqs] at h
      split at h
      · obtain rfl := SilentM.ok.inj h
        exact ⟨rfl, rfl, rfl, Nat.le_refl _, hag, htrie, hcaps, hrc, hcB, hlc, huc, Or.inl rfl⟩
      · exact nomatch h
    rw [ite_eq_right hqs] at h
    by_cases hct : cv.name.isCompilerTrustAxiom = true
    · rw [ite_eq_left hct] at h
      split at h
      · split at h; · exact nomatch h
        split at h
        · cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
          | error _ => simp only [hccv] at h; exact nomatch h
          | ok rcv =>
            simp only [hccv] at h
            obtain ⟨_, _, _, _, hc1, hlc1, huc1, _⟩ :=
              checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hcB hlc huc hccv
            obtain rfl := SilentM.ok.inj h
            exact ⟨rfl, rfl, rfl, Nat.le_refl _, hag, htrie, hcaps, hrc, hc1, hlc1, huc1, Or.inl rfl⟩
        · split at h; · exact nomatch h
          obtain ⟨_, _, hlc1⟩ := hOfExprMemo_spec cv.type lc hlc
          rcases hty : hOfExprMemo cv.type lc with ⟨tyH, lc1⟩
          simp only [hty] at hlc1 h
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          obtain rfl := SilentM.ok.inj h
          exact ⟨rfl, rfl, rfl, Nat.le_refl _, hag, htrie, hcaps, hrc, hcB, hlc1, huc, Or.inl rfl⟩
      · exact nomatch h
    rw [ite_eq_right hct] at h
    by_cases hcto : cv.name.isCompilerTrustOpaque = true
    · rw [ite_eq_left hcto] at h; exact nomatch h
    rw [ite_eq_right hcto] at h
    cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok rcv =>
      simp only [hccv] at h
      obtain ⟨type', hcvEq, _, _, hc1, hlc1, huc1, hcvJ⟩ :=
        checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hcB hlc huc hccv
      rw [hStdAxiomOk_eq hag] at h
      by_cases hstd : stdAxiomOk env rcv.cv = true
      · rw [ite_eq_left hstd] at h
        cases hsl : hSlotAdvance? ctx limit (.axiomInfo rcv.cv) with
        | none => simp only [hsl] at h; exact nomatch h
        | some lim' =>
          simp only [hsl] at h
          obtain rfl := SilentM.ok.inj h
          obtain ⟨hsucc, hag'⟩ := hag.step_slot hinv hsl
          subst hsucc
          have hcaps' := FinalHCapsMatch.refresh_of_ext (hEnvAgree_mono_find hag hag' (Nat.le_succ limit)) hag' hcaps
          have hrc' : RecCtorsResolved ⟨.axiomInfo rcv.cv :: env.consts⟩ :=
            hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
          have htr' : indTrie.overlay (.axiomInfo rcv.cv) =
              mkTrieOfEnv ⟨.axiomInfo rcv.cv :: env.consts⟩ := by rw [htrie]; rfl
          exact ⟨FinalHEnv.refreshCaps_roles ctx _, FinalHEnv.refreshCaps_table ctx _,
            FinalHEnv.refreshCaps_natOps ctx _, Nat.le_succ limit, hag', htr', hcaps',
            hrc', hc1, hlc1, huc1,
            Or.inr (Or.inr ⟨type', hcvJ, Or.inl ⟨by rw [hcvEq] at hstd; exact hstd, by rw [hcvEq]⟩⟩)⟩
      · rw [ite_eq_right hstd] at h
        split at h; · exact nomatch h
        split at h
        · obtain rfl := SilentM.ok.inj h
          exact ⟨rfl, rfl, rfl, Nat.le_refl _, hag, htrie, hcaps, hrc, hc1, hlc1, huc1, Or.inl rfl⟩
        · exact nomatch h
  | basisDecl kind =>
    obtain ⟨hr, ht, hno, hle, hag', htr', hcaps', hrc', hcE, hlcE, hucE, hbr⟩ :=
      checkBasisDeclCached_sound (st := ⟨ctx, limit, env, indTrie, cache.bumpIntern, lc, uc, arena.resetLocal⟩)
        hinv hag htrie hcaps hrc h
    exact ⟨hr, ht, hno, hle, hag', htr', hcaps', hrc', hcE ▸ hcB, hlcE ▸ hlc, hucE ▸ huc, Or.inr hbr⟩
  | indDecl block nP =>
    dsimp only at h
    obtain ⟨hshImp, hc0, hlc0⟩ := hIndShapeOkC_sound hag block hcB hlc
    rcases hsh : hIndShapeOkC ctx limit block cache.bumpIntern lc with ⟨shapeOk, cache0, lc0⟩
    simp only [hsh] at hshImp hc0 hlc0 h
    by_cases hok : shapeOk = true
    case neg => simp [hok] at h
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hpin : basisPinHit block with
    | some kind =>
      simp only [hpin] at h
      obtain ⟨hr, ht, hno, hle, hag', htr', hcaps', hrc', hcE, hlcE, hucE, hbr⟩ :=
        checkBasisDeclCached_sound (st := ⟨ctx, limit, env, indTrie, cache0, lc0, uc, arena.resetLocal⟩)
          hinv hag htrie hcaps hrc h
      refine ⟨hr, ht, hno, hle, hag', htr', hcaps', hrc', hcE ▸ hc0, hlcE ▸ hlc0, hucE ▸ huc, Or.inr ?_⟩
      show (match basisPinHit block with | some kind => DeclBasisRun env kind st'.env | none => _)
      rw [hpin]; exact hbr
    | none =>
      simp only [hpin] at h
      by_cases hnp : indParamsOk nP block = true
      case neg => rw [ite_eq_right hnp] at h; exact nomatch h
      rw [ite_eq_left hnp] at h
      have hfinish : ∀ added,
          DeclUniformRunJ J Rules.Red env block nP ⟨added ++ env.consts⟩ →
          ((if !hAddedNoBackAux ctx limit added then .error ()
            else
              match hSlotAdvanceRev? ctx limit added with
              | some limit' =>
                if hAddedRecCtorsOk ctx limit' added then
                  .ok ⟨ctx.refreshCaps limit', limit', ⟨added ++ env.consts⟩,
                       overlayListChrono (mkTrieOfEnv env) added.reverse, cache0, lc0, uc, arena.resetLocal⟩
                else .error ()
              | none => .error ()) : SilentM md (CachedCheckState md)) = .ok st' →
          st'.ctx.roles = ctx.roles ∧ st'.ctx.table = ctx.table ∧ st'.ctx.natOps = ctx.natOps ∧
          limit ≤ st'.limit ∧ HEnvAgree ctx st'.limit st'.env ∧
          st'.indTrie = mkTrieOfEnv st'.env ∧ FinalHCapsMatch st'.ctx st'.env ∧
          RecCtorsResolved st'.env ∧ st'.cache.Ok env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
          (st'.env = env ∨
           DeclRunJ J
             (DeclUniformRunJ J Rules.Red env)
             env (.indDecl block nP) st'.env) := by
        intro added hind hfin
        by_cases hnb : hAddedNoBackAux ctx limit added = true
        case neg => simp [hnb] at hfin
        simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfin
        cases hsl : hSlotAdvanceRev? ctx limit added with
        | none => simp only [hsl] at hfin; exact nomatch hfin
        | some lim' =>
          simp only [hsl] at hfin
          by_cases hrcOk : hAddedRecCtorsOk ctx lim' added = true
          case neg => rw [ite_eq_right hrcOk] at hfin; exact nomatch hfin
          rw [ite_eq_left hrcOk] at hfin
          obtain rfl := SilentM.ok.inj hfin
          obtain ⟨hle', hag', _⟩ := hSlotAdvanceRev?_spec hinv hag hsl
          have hcaps' := FinalHCapsMatch.refresh_of_ext (hEnvAgree_mono_find hag hag' hle') hag' hcaps
          have hkeep : ∀ k, (env.find? k).isSome = true →
              ((Env.mk (added ++ env.consts)).find? k).isSome = true := by
            intro k hk
            cases hf : env.find? k with
            | none => rw [hf] at hk; exact nomatch hk
            | some ci => rw [hEnvAgree_mono_find hag hag' hle' hf]; rfl
          have hrc' : RecCtorsResolved ⟨added ++ env.consts⟩ :=
            RecCtorsResolved.of_hAdded hag' hrc rfl hkeep hrcOk
          have htr' : overlayListChrono (mkTrieOfEnv env) added.reverse = mkTrieOfEnv ⟨added ++ env.consts⟩ := by
            rw [mkTrieOfEnv_append]
          refine ⟨FinalHEnv.refreshCaps_roles ctx lim', FinalHEnv.refreshCaps_table ctx lim',
            FinalHEnv.refreshCaps_natOps ctx lim', hle', hag', htr', hcaps', hrc',
            hc0, hlc0, huc, Or.inr ?_⟩
          show (match basisPinHit block with
            | some kind => DeclBasisRun env kind ⟨added ++ env.consts⟩
            | none => DeclUniformRunJ J Rules.Red env block nP ⟨added ++ env.consts⟩)
          rw [hpin]; exact hind
      rw [htrie] at h
      cases hparts : blockParts?FO nP block with
      | none => simp only [hparts] at h; exact nomatch h
      | some p =>
        simp only [hparts] at h
        cases hres : checkBlockWithTrie (mkTrieOfEnv env) block p ctx.natOps with
        | error _ => simp only [hres] at h; exact nomatch h
        | ok added =>
          simp only [hres] at h
          exact hfinish added (checkBlockWithTrie_rulesJ hJ hSC hparts hres).1 h
  | quotDecl k cv =>
    dsimp only at h
    by_cases hqp : quotPinHit k cv = true
    case neg => rw [ite_eq_right hqp] at h; exact nomatch h
    rw [ite_eq_left hqp] at h
    cases k with
    | type =>
      obtain ⟨hr, ht, hno, hle, hag', htr', hcaps', hrc', hcE, hlcE, hucE, hbr⟩ :=
        checkBasisDeclCached_sound (st := ⟨ctx, limit, env, indTrie, cache.bumpIntern, lc, uc, arena.resetLocal⟩)
          hinv hag htrie hcaps hrc h
      exact ⟨hr, ht, hno, hle, hag', htr', hcaps', hrc', hcE ▸ hcB, hlcE ▸ hlc, hucE ▸ huc, Or.inr hbr⟩
    | ctor | lift | ind | sound =>
      obtain rfl := SilentM.ok.inj h
      exact ⟨rfl, rfl, rfl, Nat.le_refl _, hag, htrie, hcaps, hrc, hcB, hlc, huc, Or.inl rfl⟩

private theorem ne_projTableName_of_shape {md : Mode} {k : Key md}
    (h : k.isProjFnShape = false) (T : Key md) : k ≠ projTableName T := by
  intro hEq; rw [hEq] at h; exact nomatch h

private theorem basisDeclsA_not_projFnShape {md : Mode} (kind : BasisKind) :
    (kind.declsA (md := md)).all (fun c => !c.name.isProjFnShape) = true := by
  cases kind <;> cases md <;> decide

private theorem basisInstallRun_envExt_cf {md : Mode} :
    ∀ {cis : List (ConstantInfo md)} {env env' : Env md},
      BasisInstallRun env cis env' →
      (∀ c ∈ cis, c.name.isProjFnShape = false) →
      EnvExt env env'
  | [], env, _, h, _ => h ▸ EnvExt.refl env
  | ci :: _rest, _env, _, ⟨hnone, hrest⟩, hall =>
    (EnvExt.cons (Option.isNone_iff_eq_none.mp hnone)
      (fun _ => ne_projTableName_of_shape (hall ci List.mem_cons_self) _)).trans
      (basisInstallRun_envExt_cf hrest (fun c hc => hall c (List.mem_cons_of_mem _ hc)))

private theorem declBasisRun_envExt_cf {md : Mode} {env env' : Env md} {kind : BasisKind}
    (h : DeclBasisRun env kind env') : EnvExt env env' :=
  basisInstallRun_envExt_cf h.2 (fun c hc => by
    have h1 := List.all_eq_true.mp (basisDeclsA_not_projFnShape (md := md) kind) c hc
    cases hb : c.name.isProjFnShape with
    | false => rfl
    | true => rw [hb] at h1; exact nomatch h1)

/-- **Per-declaration step soundness for Mode-2 sequential `checkDeclNativeSeq`**
(no upfront `planned` list required; inserts newly checked constants directly into `st.ctx`). -/
theorem checkDeclNativeSeq_step {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {st st' : CachedCheckState md} {d : Declaration md}
    (hinv : FinalHEnvInv st.ctx)
    (hbd : ∀ k p, st.ctx.findSlot? k = some p → p.1.toNat ≤ st.limit)
    (hlen : st.ctx.table.len.toNat ≤ st.limit)
    (hag : HEnvAgree st.ctx st.limit st.env)
    (htrie : st.indTrie = mkTrieOfEnv st.env) (hcaps : FinalHCapsMatch st.ctx st.env)
    (hwf : EnvWF st.env) (hrc : RecCtorsResolved st.env)
    (hnop : st.ctx.natOps = true → NatOpGuardInv st.env)
    (hc : st.cache.Ok st.env) (hlc : st.lc.Sound) (huc : st.uc.Sound)
    (h : checkDeclNativeSeq fuel pre ev st d = .ok st') :
    FinalHEnvInv st'.ctx ∧ st'.ctx.natOps = st.ctx.natOps ∧
    st.limit ≤ st'.limit ∧
    (∀ k p, st'.ctx.findSlot? k = some p → p.1.toNat ≤ st'.limit) ∧
    st'.ctx.table.len.toNat ≤ st'.limit ∧
    HEnvAgree st'.ctx st'.limit st'.env ∧
    st'.indTrie = mkTrieOfEnv st'.env ∧ FinalHCapsMatch st'.ctx st'.env ∧
    RecCtorsResolved st'.env ∧ st'.cache.Ok st'.env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
    (st'.env = st.env ∨
     DeclRunJ J
       (DeclUniformRunJ J Rules.Red st.env)
       st.env d st'.env) := by
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩
  dsimp only at hinv hbd hlen hag htrie hcaps hwf hrc hnop hc hlc huc ⊢
  have hnla : HNoLateAux ctx limit := HNoLateAux.of_bound hbd
  have hfa : FinalHEnvAgree env ctx := FinalHEnvAgree.of_caps hag hnla hcaps
  have hSC : StoreClosed env := StoreClosed.of_envWF hwf
  have hcB : cache.bumpIntern.Ok env := hc.bumpIntern
  unfold checkDeclNativeSeq at h; dsimp only at h
  by_cases hlim : Nat.ble 1073741823 limit = true
  · rw [ite_eq_left hlim] at h; exact nomatch h
  rw [ite_eq_right hlim] at h
  have hlimLt : limit < 1073741823 := by
    cases h0 : Nat.ble 1073741823 limit with
    | true => exact absurd h0 hlim
    | false =>
      have : ¬ (1073741823 ≤ limit) := fun h1 => by rw [Nat.ble_eq_true_of_le h1] at h0; exact nomatch h0
      omega
  by_cases hanc : declAnchorOkFO d = true
  case neg => simp [hanc] at h
  simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  simp only [keyListContainsFO_eq, evidenceDefeqOkFO_eq, natOpDepsFO_eq, natOpEquationsFO_eq,
    anchorMismatch?FO_eq, keyEqArr_eq, quotSoundAxiomCanonEqFO_eq, natListNodupFO_eq,
    basisPinHitFO_eq, indParamsOkFO_eq, quotPinHitFO_eq,
    keyIsCompilerTrustFO_eq, keyIsCompilerTrustAxiomFO_eq,
    keyIsCompilerTrustOpaqueFO_eq, keyIsTrustCompilerFO_eq] at h
  cases d with
  | defnDecl cv value hint =>
    dsimp only at h
    by_cases hct : cv.name.isCompilerTrust = true
    · rw [ite_eq_left hct] at h; exact nomatch h
    rw [ite_eq_right hct] at h
    cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok rcv =>
      simp only [hccv] at h
      obtain ⟨type', hcvEq, hty'W, hty'E, hc1, hlc1, huc1, hcvJ⟩ :=
        checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hcB hlc huc hccv
      have hnone : (env.find? cv.name).isNone = true := hcvJ.1
      have htypeRes : type'.constsResolve env = true := hcvJ.2.2.2.2.2.2.2.2.1
      obtain ⟨hvalW, hvalE, hlc2, hc1i⟩ := hLiftExprIC_spec value hlc1 hc1
      rcases hvl : hLiftExprIC value rcv.lc rcv.cache with ⟨valH, lc2, c1i⟩
      simp only [hvl] at hvalW hvalE hlc2 hc1i h
      rw [hvalW.looseBVarsBounded_eq 0, hvalE] at h
      by_cases hlbv : value.looseBVarsBounded 0 = true
      case neg => simp [hlbv] at h
      simp only [hlbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rw [hvalW.hasFvar_eq, hvalE] at h
      by_cases hfvv : value.hasFvar = true
      · rw [ite_eq_left hfvv] at h; exact nomatch h
      rw [ite_eq_right hfvv] at h
      have hfvvF : value.hasFvar = false := by
        cases hf : value.hasFvar with
        | false => rfl
        | true => exact absurd hf hfvv
      obtain ⟨hcrImp, hc1a⟩ := hConstsResolveAtC_sound hag hfa.caps hvalW hc1i
      rcases hcr : hConstsResolveAtC ctx limit valH c1i with ⟨resOk, c1a⟩
      simp only [hcr] at hcrImp hc1a h
      by_cases hrok : resOk = true
      case neg => simp [hrok] at h
      simp only [hrok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hcr0 : valH.toExpr.constsResolve env = true := hcrImp hrok
      cases hann : annotateCached fuel ctx pre 0 valH c1a with
      | err => simp only [hann] at h; exact nomatch h
      | ok jvH c2 =>
        simp only [hann] at h
        obtain ⟨hjvW, hjvRes, hAnnV, hc2⟩ := annotateCached_sound hfa hwf hrc hnop hvalW hcr0 hc1a hann
        rw [hvalE] at hAnnV
        by_cases hlpv : (hAllLevelParamsDefined rcv.cv.levelParams jvH &&
            Bool.casesOn (motive := fun _ => Bool) pre
              (hAllLevelParamsDefined rcv.cv.levelParams valH) true) = true
        case neg => simp [hlpv] at h
        simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hlpv2 : jvH.toExpr.allLevelParamsDefined cv.levelParams = true := by
          have h1 := (Bool.and_eq_true _ _).mp hlpv |>.1
          rw [hcvEq, hAllLevelParamsDefined_eq cv.levelParams hjvW] at h1; exact h1
        cases hinf : inferCached fuel ctx 0 jvH c2 with
        | err => simp only [hinf] at h; exact nomatch h
        | ok vtype c3 =>
          simp only [hinf] at h
          obtain ⟨hvtyW, hvtyRes, hInfV, hc3⟩ := inferCached_sound hfa hwf hrc hnop hjvW hjvRes hc2 hinf
          cases hde : isDefEqCached fuel ctx 0 vtype rcv.typeH c3 with
          | err => simp only [hde] at h; exact nomatch h
          | ok b c4 =>
            simp only [hde] at h
            cases b with
            | false => exact nomatch h
            | true =>
              obtain ⟨hc4, hDefV⟩ :=
                isDefEqCached_sound hfa hwf hrc hnop hvtyW hty'W hvtyRes (hty'E ▸ htypeRes) hc3 hde
              obtain ⟨hjvE, huc2⟩ := hUnliftIfChanged_spec hvalW hvalE hjvW huc1
              rcases hunl : hUnliftIfChanged value valH jvH rcv.uc with ⟨jv, uc2⟩
              simp only [hunl] at hjvE huc2 h
              have hcvName : rcv.cv.name = cv.name := by rw [hcvEq]
              have hciW : (HConstInfo.defnInfo ⟨rcv.cv.name, rcv.cv.levelParams, rcv.typeH⟩ jvH hint).Wf :=
                ⟨hty'W, hjvW⟩
              have hciTo : (HConstInfo.defnInfo ⟨rcv.cv.name, rcv.cv.levelParams, rcv.typeH⟩ jvH hint).toConstInfo =
                  .defnInfo rcv.cv jv hint := by
                simp only [HConstInfo.toConstInfo, HConstantVal.toConstantVal, hty'E, hjvE, hcvEq]
              obtain ⟨hinv2, hno2, hbd2, hlen2, hag2, hcaps2⟩ :=
                FinalHCapsMatch.refresh_of_insertSlot hinv hag hbd (by omega) (by omega)
                  (by show (env.find? rcv.cv.name).isNone = true; rw [hcvName]; exact hnone)
                  hciW hciTo hcaps
              have hrc2 : RecCtorsResolved ⟨.defnInfo rcv.cv jv hint :: env.consts⟩ :=
                hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
              have htr2 : indTrie.overlay (.defnInfo rcv.cv jv hint) =
                  mkTrieOfEnv ⟨.defnInfo rcv.cv jv hint :: env.consts⟩ := by rw [htrie]; rfl
              have hvfJ : ValueFrontRunJ J env cv value type' jv :=
                ⟨hlbv, hfvvF, hJ.annot env 0 value jv (hjvE ▸ hAnnV),
                  hjvE ▸ hlpv2, hjvE ▸ hjvRes, vtype.toExpr,
                  hJ.infer env 0 jv vtype.toExpr (hjvE ▸ hInfV),
                  hJ.defeq env 0 vtype.toExpr type' (hty'E ▸ hDefV rfl)⟩
              rw [hcvName] at h
              by_cases hfast : (natOpNames.contains cv.name || natDivModNames.contains cv.name) = true
              · simp only [hfast, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                have hnatStep : ∃ c5, c5.Ok env ∧
                    (natOpNames.contains cv.name = true →
                      natOpGuard ⟨.defnInfo rcv.cv jv hint :: env.consts⟩ cv.name = true ∧
                      (natOpDeps cv.name).all (natOpStoredOk ⟨.defnInfo rcv.cv jv hint :: env.consts⟩) = true ∧
                      NatEqsRunJ J env
                        ((natOpEquations 0 cv.name).map fun eq =>
                          (Expr.substConst0 cv.name jv eq.1, Expr.substConst0 cv.name jv eq.2))) ∧
                    ((if natDivModNames.contains cv.name then
                        match checkDivModEvidenceCached fuel pre ev ctx
                            ((ctx.insertSlot (UInt32.ofNat (limit + 1))
                              (.defnInfo ⟨cv.name, rcv.cv.levelParams, rcv.typeH⟩ jvH hint)).refreshCaps (limit + 1))
                            indTrie limit (limit + 1) cv.name jv c5 with
                        | .ok c6 => .ok ⟨(ctx.insertSlot (UInt32.ofNat (limit + 1))
                              (.defnInfo ⟨cv.name, rcv.cv.levelParams, rcv.typeH⟩ jvH hint)).refreshCaps (limit + 1),
                            limit + 1, ⟨.defnInfo rcv.cv jv hint :: env.consts⟩,
                            indTrie.overlay (.defnInfo rcv.cv jv hint), c6, lc2, uc2, arena.resetLocal.cycleDeclScratch rcv.typeH⟩
                        | .error _ => .error ()
                      else .ok ⟨(ctx.insertSlot (UInt32.ofNat (limit + 1))
                            (.defnInfo ⟨cv.name, rcv.cv.levelParams, rcv.typeH⟩ jvH hint)).refreshCaps (limit + 1),
                          limit + 1, ⟨.defnInfo rcv.cv jv hint :: env.consts⟩,
                          indTrie.overlay (.defnInfo rcv.cv jv hint), c5, lc2, uc2, arena.resetLocal.cycleDeclScratch rcv.typeH⟩) :
                      SilentM md (CachedCheckState md)) = .ok st' := by
                  rw [hcvName] at hag2
                  by_cases hno : natOpNames.contains cv.name = true
                  · rw [ite_eq_left hno] at h
                    by_cases hev : evidenceDefeqOk ev cv.name = true
                    case neg => simp [hev] at h
                    simp only [hev, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    rw [hNatOpGuard_eq hag2, hAllNatOpStoredOk_eq hag2, substNatOpEqs_eq] at h
                    by_cases hg : (natOpGuard ⟨.defnInfo rcv.cv jv hint :: env.consts⟩ cv.name &&
                        (natOpDeps cv.name).all (natOpStoredOk ⟨.defnInfo rcv.cv jv hint :: env.consts⟩)) = true
                    case neg => simp [hg] at h
                    simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨hg1, hg2⟩ := (Bool.and_eq_true _ _).mp hg
                    by_cases heqr : hAllNatOpEqsResolveAt ctx limit
                        (((natOpEquations 0 cv.name).map fun eq =>
                          (Expr.substConst0 cv.name jv eq.1, Expr.substConst0 cv.name jv eq.2)).map
                            fun p => (hLiftExpr p.1, hLiftExpr p.2)) = true
                    case neg =>
                      have heqrF := Bool.eq_false_iff.mpr heqr
                      simp only [heqrF, Bool.not_false, ↓reduceIte] at h
                      exact nomatch h
                    simp only [heqr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    cases hcert : certifyNatEqsCached fuel ctx
                        (((natOpEquations 0 cv.name).map fun eq =>
                          (Expr.substConst0 cv.name jv eq.1, Expr.substConst0 cv.name jv eq.2)).map
                            fun p => (hLiftExpr p.1, hLiftExpr p.2)) c4 with
                    | err => simp only [hcert] at h; exact nomatch h
                    | ok okB c5 =>
                      simp only [hcert] at h
                      cases okB with
                      | false => exact nomatch h
                      | true =>
                        dsimp only at h
                        have heqW : ∀ eq ∈ (((natOpEquations 0 cv.name).map fun eq =>
                            (Expr.substConst0 cv.name jv eq.1, Expr.substConst0 cv.name jv eq.2)).map
                              fun p => (hLiftExpr p.1, hLiftExpr p.2)),
                            eq.1.Wf ∧ eq.2.Wf ∧ eq.1.toExpr.constsResolve env = true ∧
                            eq.2.toExpr.constsResolve env = true := by
                          intro eq heq
                          obtain ⟨p, _, rfl⟩ := List.mem_map.mp heq
                          obtain ⟨h1C, h2C⟩ := hAllNatOpEqsResolveAt_sound hag heqr _ heq
                          exact ⟨(hLiftExpr_spec p.1).1, (hLiftExpr_spec p.2).1, h1C, h2C⟩
                        obtain ⟨hc5, hneqJ⟩ := certifyNatEqsCached_rulesJ hJ hfa hwf hrc hnop heqW hc4 hcert
                        rw [map_pair_toExpr_hLiftExpr] at hneqJ
                        exact ⟨c5, hc5, fun _ => ⟨hg1, hg2, hneqJ⟩, h⟩
                  · rw [ite_eq_right hno] at h; dsimp only at h
                    exact ⟨c4, hc4, fun hc0 => absurd hc0 hno, h⟩
                obtain ⟨c5, hc5, hnatJ, hdiv⟩ := hnatStep
                rw [hcvName] at hinv2 hno2 hbd2 hlen2 hag2 hcaps2
                have hextDef : EnvExt env ⟨.defnInfo rcv.cv jv hint :: env.consts⟩ :=
                  EnvExt.cons (by show env.find? rcv.cv.name = none; rw [hcvName]; exact Option.isNone_iff_eq_none.mp hnone)
                    (fun _ => ne_projTableName_of_shape (by show rcv.cv.name.isProjFnShape = false; rw [hcvName]; exact hcvJ.2.2.1) _)
                by_cases hdm : natDivModNames.contains cv.name = true
                · rw [ite_eq_left hdm] at hdiv
                  cases hde2 : checkDivModEvidenceCached fuel pre ev ctx
                      ((ctx.insertSlot (UInt32.ofNat (limit + 1))
                        (.defnInfo ⟨cv.name, rcv.cv.levelParams, rcv.typeH⟩ jvH hint)).refreshCaps (limit + 1))
                      indTrie limit (limit + 1) cv.name jv c5 with
                  | error _ => simp only [hde2] at hdiv; exact nomatch hdiv
                  | ok c6 =>
                    simp only [hde2] at hdiv
                    obtain rfl := SilentM.ok.inj hdiv
                    obtain ⟨hc6, hdg', proofs, hcg, hcj⟩ :=
                      checkDivModEvidenceCached_rulesJ hJ hfa hag hag2 hcaps hwf hrc hnop hc5 hde2
                    exact ⟨hinv2, hno2, Nat.le_succ limit, hbd2, by dsimp only; omega, hag2, htr2, hcaps2,
                      hrc2, hc6.weaken hextDef, hlc2, huc2,
                      Or.inr ⟨type', jv, hcvJ, hvfJ, by rw [hcvEq], hnatJ,
                        fun _ => ⟨hdg', proofs, hcg, hcj⟩⟩⟩
                · rw [ite_eq_right hdm] at hdiv
                  obtain rfl := SilentM.ok.inj hdiv
                  exact ⟨hinv2, hno2, Nat.le_succ limit, hbd2, by dsimp only; omega, hag2, htr2, hcaps2,
                    hrc2, hc5.weaken hextDef, hlc2, huc2,
                    Or.inr ⟨type', jv, hcvJ, hvfJ, by rw [hcvEq], hnatJ,
                      fun hc0 => absurd hc0 hdm⟩⟩
              · have hfastF : (natOpNames.contains cv.name || natDivModNames.contains cv.name) = false := by
                  cases hb : (natOpNames.contains cv.name || natDivModNames.contains cv.name) with
                  | false => rfl
                  | true => exact absurd hb hfast
                obtain ⟨hnoF, hdmF⟩ := Bool.or_eq_false_iff.mp hfastF
                simp only [hfastF, Bool.not_false, ↓reduceIte] at h
                obtain rfl := SilentM.ok.inj h
                rw [hcvName] at hinv2 hno2 hbd2 hlen2 hag2 hcaps2
                have hextDef : EnvExt env ⟨.defnInfo rcv.cv jv hint :: env.consts⟩ :=
                  EnvExt.cons (by show env.find? rcv.cv.name = none; rw [hcvName]; exact Option.isNone_iff_eq_none.mp hnone)
                    (fun _ => ne_projTableName_of_shape (by show rcv.cv.name.isProjFnShape = false; rw [hcvName]; exact hcvJ.2.2.1) _)
                exact ⟨hinv2, hno2, Nat.le_succ limit, hbd2, by dsimp only; omega, hag2, htr2, hcaps2,
                  hrc2, hc4.weaken hextDef, hlc2, huc2,
                  Or.inr ⟨type', jv, hcvJ, hvfJ, by rw [hcvEq],
                    (fun hc0 => by rw [hnoF] at hc0; exact nomatch hc0),
                    (fun hc0 => by rw [hdmF] at hc0; exact nomatch hc0)⟩⟩
  | thmDecl cv value =>
    dsimp only at h
    by_cases hct : cv.name.isCompilerTrust = true
    · rw [ite_eq_left hct] at h; exact nomatch h
    rw [ite_eq_right hct] at h
    cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok rcv =>
      simp only [hccv] at h
      obtain ⟨type', hcvEq, hty'W, hty'E, hc1, hlc1, huc1, hcvJ⟩ :=
        checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hcB hlc huc hccv
      have hnone : (env.find? cv.name).isNone = true := hcvJ.1
      have htypeRes : type'.constsResolve env = true := hcvJ.2.2.2.2.2.2.2.2.1
      cases hst : inferCached fuel ctx 0 rcv.typeH rcv.cache with
      | err => simp only [hst] at h; exact nomatch h
      | ok stype c2 =>
        simp only [hst] at h
        obtain ⟨hstyW, hstyRes, hStR, hc2⟩ :=
          inferCached_sound hfa hwf hrc hnop hty'W (hty'E ▸ htypeRes) hc1 hst
        cases hso : ensureSortCached fuel ctx 0 stype c2 with
        | err => simp only [hso] at h; exact nomatch h
        | ok u c3 =>
          simp only [hso] at h
          obtain ⟨hSortR, hc3⟩ := ensureSortCached_sound hfa hwf hrc hnop hstyW hstyRes hc2 hso
          by_cases hz0 : Level.isAlwaysZero u = true
          case neg => simp [hz0] at h
          simp only [hz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hvalW, hvalE, hlc2, hc3i⟩ := hLiftExprIC_spec value hlc1 hc3
          rcases hvl : hLiftExprIC value rcv.lc c3 with ⟨valH, lc2, c3i⟩
          simp only [hvl] at hvalW hvalE hlc2 hc3i h
          rw [hvalW.looseBVarsBounded_eq 0, hvalE] at h
          by_cases hlbv : value.looseBVarsBounded 0 = true
          case neg => simp [hlbv] at h
          simp only [hlbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          rw [hvalW.hasFvar_eq, hvalE] at h
          by_cases hfvv : value.hasFvar = true
          · rw [ite_eq_left hfvv] at h; exact nomatch h
          rw [ite_eq_right hfvv] at h
          have hfvvF : value.hasFvar = false := by
            cases hf : value.hasFvar with
            | false => rfl
            | true => exact absurd hf hfvv
          obtain ⟨hcrImp, hc3a⟩ := hConstsResolveAtC_sound hag hfa.caps hvalW hc3i
          rcases hcr : hConstsResolveAtC ctx limit valH c3i with ⟨resOk, c3a⟩
          simp only [hcr] at hcrImp hc3a h
          by_cases hrok : resOk = true
          case neg => simp [hrok] at h
          simp only [hrok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          have hcr0 : valH.toExpr.constsResolve env = true := hcrImp hrok
          cases hann : annotateCached fuel ctx pre 0 valH c3a with
          | err => simp only [hann] at h; exact nomatch h
          | ok jvH c4 =>
            simp only [hann] at h
            obtain ⟨hjvW, hjvRes, hAnnV, hc4⟩ := annotateCached_sound hfa hwf hrc hnop hvalW hcr0 hc3a hann
            rw [hvalE] at hAnnV
            by_cases hlpv : (hAllLevelParamsDefined rcv.cv.levelParams jvH &&
                Bool.casesOn (motive := fun _ => Bool) pre
                  (hAllLevelParamsDefined rcv.cv.levelParams valH) true) = true
            case neg => simp [hlpv] at h
            simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have hlpv2 : jvH.toExpr.allLevelParamsDefined cv.levelParams = true := by
              have h1 := (Bool.and_eq_true _ _).mp hlpv |>.1
              rw [hcvEq, hAllLevelParamsDefined_eq cv.levelParams hjvW] at h1; exact h1
            cases hinf : inferCached fuel ctx 0 jvH c4 with
            | err => simp only [hinf] at h; exact nomatch h
            | ok vtype c5 =>
              simp only [hinf] at h
              obtain ⟨hvtyW, hvtyRes, hInfV, hc5⟩ := inferCached_sound hfa hwf hrc hnop hjvW hjvRes hc4 hinf
              cases hde : isDefEqCached fuel ctx 0 vtype rcv.typeH c5 with
              | err => simp only [hde] at h; exact nomatch h
              | ok b c6 =>
                simp only [hde] at h
                cases b with
                | false => exact nomatch h
                | true =>
                  obtain ⟨hc6, hDefV⟩ :=
                    isDefEqCached_sound hfa hwf hrc hnop hvtyW hty'W hvtyRes (hty'E ▸ htypeRes) hc5 hde
                  obtain ⟨hjvE, huc2⟩ := hUnliftIfChanged_spec hvalW hvalE hjvW huc1
                  rcases hunl : hUnliftIfChanged value valH jvH rcv.uc with ⟨jv, uc2⟩
                  simp only [hunl] at hjvE huc2 h
                  obtain rfl := SilentM.ok.inj h
                  have hciW : (HConstInfo.thmInfo ⟨rcv.cv.name, rcv.cv.levelParams, rcv.typeH⟩ jvH).Wf :=
                    ⟨hty'W, hjvW⟩
                  have hciTo : (HConstInfo.thmInfo ⟨rcv.cv.name, rcv.cv.levelParams, rcv.typeH⟩ jvH).toConstInfo =
                      .thmInfo rcv.cv jv := by
                    simp only [HConstInfo.toConstInfo, HConstantVal.toConstantVal, hty'E, hjvE, hcvEq]
                  obtain ⟨hinv', hno', hbd', hlen', hag', hcaps'⟩ :=
                    FinalHCapsMatch.refresh_of_insertSlot hinv hag hbd (by omega) (by omega)
                      (by show (env.find? rcv.cv.name).isNone = true; rw [hcvEq]; exact hnone)
                      hciW hciTo hcaps
                  have hrc' : RecCtorsResolved ⟨.thmInfo rcv.cv jv :: env.consts⟩ :=
                    hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
                  have htr' : indTrie.overlay (.thmInfo rcv.cv jv) =
                      mkTrieOfEnv ⟨.thmInfo rcv.cv jv :: env.consts⟩ := by rw [htrie]; rfl
                  have hextThm : EnvExt env ⟨.thmInfo rcv.cv jv :: env.consts⟩ :=
                    EnvExt.cons (by show env.find? rcv.cv.name = none; rw [hcvEq]; exact Option.isNone_iff_eq_none.mp hnone)
                      (fun _ => ne_projTableName_of_shape (by show rcv.cv.name.isProjFnShape = false; rw [hcvEq]; exact hcvJ.2.2.1) _)
                  exact ⟨hinv', hno', Nat.le_succ limit, hbd', by dsimp only; omega, hag', htr', hcaps',
                    hrc', hc6.weaken hextThm, hlc2, huc2,
                    Or.inr ⟨type', jv, hcvJ,
                      ⟨stype.toExpr, u,
                        hJ.infer env 0 type' stype.toExpr (hty'E ▸ hStR),
                        hJ.sort env 0 stype.toExpr u hSortR,
                        hJ.isZero u (Level.isAlwaysZero_sound hz0)⟩,
                      ⟨hlbv, hfvvF, hJ.annot env 0 value jv (hjvE ▸ hAnnV),
                        hjvE ▸ hlpv2, hjvE ▸ hjvRes, vtype.toExpr,
                        hJ.infer env 0 jv vtype.toExpr (hjvE ▸ hInfV),
                        hJ.defeq env 0 vtype.toExpr type' (hty'E ▸ hDefV rfl)⟩,
                      by rw [hcvEq, hJ.thmValue value jv]⟩⟩
  | opaqueDecl cv value =>
    dsimp only at h
    by_cases hct : cv.name.isCompilerTrustOpaque = true
    · rw [ite_eq_left hct] at h
      split at h
      · split at h; · exact nomatch h
        obtain ⟨_, _, hlc1⟩ := hOfExprMemo_spec value lc hlc
        rcases hvl : hOfExprMemo value lc with ⟨valH, lc1⟩
        simp only [hvl] at hlc1 h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc1 uc with
        | error _ => simp only [hccv] at h; exact nomatch h
        | ok rcv =>
          simp only [hccv] at h
          obtain ⟨_, _, _, _, hc1, hlc2, huc1, _⟩ :=
            checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hcB hlc1 huc hccv
          obtain rfl := SilentM.ok.inj h
          exact ⟨hinv, rfl, Nat.le_refl _, hbd, hlen, hag, htrie, hcaps, hrc, hc1, hlc2, huc1, Or.inl rfl⟩
      · exact nomatch h
    rw [ite_eq_right hct] at h
    by_cases hcta : cv.name.isCompilerTrustAxiom = true
    · rw [ite_eq_left hcta] at h; exact nomatch h
    rw [ite_eq_right hcta] at h
    cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok rcv =>
      simp only [hccv] at h
      obtain ⟨type', hcvEq, hty'W, hty'E, hc1, hlc1, huc1, hcvJ⟩ :=
        checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hcB hlc huc hccv
      have hnone : (env.find? cv.name).isNone = true := hcvJ.1
      have htypeRes : type'.constsResolve env = true := hcvJ.2.2.2.2.2.2.2.2.1
      obtain ⟨hvalW, hvalE, hlc2, hc1i⟩ := hLiftExprIC_spec value hlc1 hc1
      rcases hvl : hLiftExprIC value rcv.lc rcv.cache with ⟨valH, lc2, c1i⟩
      simp only [hvl] at hvalW hvalE hlc2 hc1i h
      rw [hvalW.looseBVarsBounded_eq 0, hvalE] at h
      by_cases hlbv : value.looseBVarsBounded 0 = true
      case neg => simp [hlbv] at h
      simp only [hlbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rw [hvalW.hasFvar_eq, hvalE] at h
      by_cases hfvv : value.hasFvar = true
      · rw [ite_eq_left hfvv] at h; exact nomatch h
      rw [ite_eq_right hfvv] at h
      have hfvvF : value.hasFvar = false := by
        cases hf : value.hasFvar with
        | false => rfl
        | true => exact absurd hf hfvv
      obtain ⟨hcrImp, hc1a⟩ := hConstsResolveAtC_sound hag hfa.caps hvalW hc1i
      rcases hcr : hConstsResolveAtC ctx limit valH c1i with ⟨resOk, c1a⟩
      simp only [hcr] at hcrImp hc1a h
      by_cases hrok : resOk = true
      case neg => simp [hrok] at h
      simp only [hrok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hcr0 : valH.toExpr.constsResolve env = true := hcrImp hrok
      cases hann : annotateCached fuel ctx pre 0 valH c1a with
      | err => simp only [hann] at h; exact nomatch h
      | ok jvH c2 =>
        simp only [hann] at h
        obtain ⟨hjvW, hjvRes, hAnnV, hc2⟩ := annotateCached_sound hfa hwf hrc hnop hvalW hcr0 hc1a hann
        rw [hvalE] at hAnnV
        by_cases hlpv : (hAllLevelParamsDefined rcv.cv.levelParams jvH &&
            Bool.casesOn (motive := fun _ => Bool) pre
              (hAllLevelParamsDefined rcv.cv.levelParams valH) true) = true
        case neg => simp [hlpv] at h
        simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hlpv2 : jvH.toExpr.allLevelParamsDefined cv.levelParams = true := by
          have h1 := (Bool.and_eq_true _ _).mp hlpv |>.1
          rw [hcvEq, hAllLevelParamsDefined_eq cv.levelParams hjvW] at h1; exact h1
        cases hinf : inferCached fuel ctx 0 jvH c2 with
        | err => simp only [hinf] at h; exact nomatch h
        | ok vtype c3 =>
          simp only [hinf] at h
          obtain ⟨hvtyW, hvtyRes, hInfV, hc3⟩ := inferCached_sound hfa hwf hrc hnop hjvW hjvRes hc2 hinf
          cases hde : isDefEqCached fuel ctx 0 vtype rcv.typeH c3 with
          | err => simp only [hde] at h; exact nomatch h
          | ok b c4 =>
            simp only [hde] at h
            cases b with
            | false => exact nomatch h
            | true =>
              obtain ⟨hc4, hDefV⟩ :=
                isDefEqCached_sound hfa hwf hrc hnop hvtyW hty'W hvtyRes (hty'E ▸ htypeRes) hc3 hde
              obtain rfl := SilentM.ok.inj h
              have hciW : (HConstInfo.axiomInfo ⟨rcv.cv.name, rcv.cv.levelParams, rcv.typeH⟩).Wf := hty'W
              have hciTo : (HConstInfo.axiomInfo ⟨rcv.cv.name, rcv.cv.levelParams, rcv.typeH⟩).toConstInfo =
                  .axiomInfo rcv.cv := by
                simp only [HConstInfo.toConstInfo, HConstantVal.toConstantVal, hty'E, hcvEq]
              obtain ⟨hinv', hno', hbd', hlen', hag', hcaps'⟩ :=
                FinalHCapsMatch.refresh_of_insertSlot hinv hag hbd (by omega) (by omega)
                  (by show (env.find? rcv.cv.name).isNone = true; rw [hcvEq]; exact hnone)
                  hciW hciTo hcaps
              have hrc' : RecCtorsResolved ⟨.axiomInfo rcv.cv :: env.consts⟩ :=
                hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
              have htr' : indTrie.overlay (.axiomInfo rcv.cv) =
                  mkTrieOfEnv ⟨.axiomInfo rcv.cv :: env.consts⟩ := by rw [htrie]; rfl
              have hextOp : EnvExt env ⟨.axiomInfo rcv.cv :: env.consts⟩ :=
                EnvExt.cons (by show env.find? rcv.cv.name = none; rw [hcvEq]; exact Option.isNone_iff_eq_none.mp hnone)
                  (fun _ => ne_projTableName_of_shape (by show rcv.cv.name.isProjFnShape = false; rw [hcvEq]; exact hcvJ.2.2.1) _)
              exact ⟨hinv', hno', Nat.le_succ limit, hbd', by dsimp only; omega, hag', htr', hcaps',
                hrc', hc4.weaken hextOp, hlc2, huc1,
                Or.inr ⟨type', jvH.toExpr, hcvJ,
                  ⟨hlbv, hfvvF, hJ.annot env 0 value jvH.toExpr hAnnV,
                    hlpv2, hjvRes, vtype.toExpr,
                    hJ.infer env 0 jvH.toExpr vtype.toExpr hInfV,
                    hJ.defeq env 0 vtype.toExpr type' (hty'E ▸ hDefV rfl)⟩,
                  by rw [hcvEq]⟩⟩
  | axiomDecl cv =>
    dsimp only at h
    by_cases hqs : (cv.name == quotSoundName) = true
    · rw [ite_eq_left hqs] at h
      split at h
      · obtain rfl := SilentM.ok.inj h
        exact ⟨hinv, rfl, Nat.le_refl _, hbd, hlen, hag, htrie, hcaps, hrc, hcB, hlc, huc, Or.inl rfl⟩
      · exact nomatch h
    rw [ite_eq_right hqs] at h
    by_cases hct : cv.name.isCompilerTrustAxiom = true
    · rw [ite_eq_left hct] at h
      split at h
      · split at h; · exact nomatch h
        split at h
        · cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
          | error _ => simp only [hccv] at h; exact nomatch h
          | ok rcv =>
            simp only [hccv] at h
            obtain ⟨_, _, _, _, hc1, hlc1, huc1, _⟩ :=
              checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hcB hlc huc hccv
            obtain rfl := SilentM.ok.inj h
            exact ⟨hinv, rfl, Nat.le_refl _, hbd, hlen, hag, htrie, hcaps, hrc, hc1, hlc1, huc1, Or.inl rfl⟩
        · split at h; · exact nomatch h
          obtain ⟨_, _, hlc1⟩ := hOfExprMemo_spec cv.type lc hlc
          rcases hty : hOfExprMemo cv.type lc with ⟨tyH, lc1⟩
          simp only [hty] at hlc1 h
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          obtain rfl := SilentM.ok.inj h
          exact ⟨hinv, rfl, Nat.le_refl _, hbd, hlen, hag, htrie, hcaps, hrc, hcB, hlc1, huc, Or.inl rfl⟩
      · exact nomatch h
    rw [ite_eq_right hct] at h
    by_cases hcto : cv.name.isCompilerTrustOpaque = true
    · rw [ite_eq_left hcto] at h; exact nomatch h
    rw [ite_eq_right hcto] at h
    cases hccv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok rcv =>
      simp only [hccv] at h
      obtain ⟨type', hcvEq, hty'W, hty'E, hc1, hlc1, huc1, hcvJ⟩ :=
        checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hcB hlc huc hccv
      have hnone : (env.find? cv.name).isNone = true := hcvJ.1
      rw [hStdAxiomOk_eq hag] at h
      by_cases hstd : stdAxiomOk env rcv.cv = true
      · rw [ite_eq_left hstd] at h
        obtain rfl := SilentM.ok.inj h
        have hciW : (HConstInfo.axiomInfo ⟨rcv.cv.name, rcv.cv.levelParams, rcv.typeH⟩).Wf := hty'W
        have hciTo : (HConstInfo.axiomInfo ⟨rcv.cv.name, rcv.cv.levelParams, rcv.typeH⟩).toConstInfo =
            .axiomInfo rcv.cv := by
          simp only [HConstInfo.toConstInfo, HConstantVal.toConstantVal, hty'E, hcvEq]
        obtain ⟨hinv', hno', hbd', hlen', hag', hcaps'⟩ :=
          FinalHCapsMatch.refresh_of_insertSlot hinv hag hbd (by omega) (by omega)
            (by show (env.find? rcv.cv.name).isNone = true; rw [hcvEq]; exact hnone)
            hciW hciTo hcaps
        have hrc' : RecCtorsResolved ⟨.axiomInfo rcv.cv :: env.consts⟩ :=
          hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
        have htr' : indTrie.overlay (.axiomInfo rcv.cv) =
            mkTrieOfEnv ⟨.axiomInfo rcv.cv :: env.consts⟩ := by rw [htrie]; rfl
        have hextAx : EnvExt env ⟨.axiomInfo rcv.cv :: env.consts⟩ :=
          EnvExt.cons (by show env.find? rcv.cv.name = none; rw [hcvEq]; exact Option.isNone_iff_eq_none.mp hnone)
            (fun _ => ne_projTableName_of_shape (by show rcv.cv.name.isProjFnShape = false; rw [hcvEq]; exact hcvJ.2.2.1) _)
        exact ⟨hinv', hno', Nat.le_succ limit, hbd', by dsimp only; omega, hag', htr', hcaps',
          hrc', hc1.weaken hextAx, hlc1, huc1,
          Or.inr (Or.inr ⟨type', hcvJ, Or.inl ⟨by rw [hcvEq] at hstd; exact hstd, by rw [hcvEq]⟩⟩)⟩
      · rw [ite_eq_right hstd] at h
        split at h; · exact nomatch h
        split at h
        · obtain rfl := SilentM.ok.inj h
          exact ⟨hinv, rfl, Nat.le_refl _, hbd, hlen, hag, htrie, hcaps, hrc, hc1, hlc1, huc1, Or.inl rfl⟩
        · exact nomatch h
  | basisDecl kind =>
    obtain ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc', hcE, hlc', hucE, hbr⟩ :=
      seqInstallBasis_sound (st := ⟨ctx, limit, env, indTrie, cache.bumpIntern, lc, uc, arena.resetLocal⟩)
        hinv hbd hlen hag htrie hcaps hrc hlc h
    exact ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc',
      hcE.symm ▸ (hcB.weaken (declBasisRun_envExt_cf hbr)), hlc', hucE ▸ huc, Or.inr hbr⟩
  | indDecl block nP =>
    dsimp only at h
    obtain ⟨_, hc0, hlc0⟩ := hIndShapeOkC_sound hag block hcB hlc
    rcases hsh : hIndShapeOkC ctx limit block cache.bumpIntern lc with ⟨shapeOk, cache0, lc0⟩
    simp only [hsh] at hc0 hlc0 h
    by_cases hok : shapeOk = true
    case neg => simp [hok] at h
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hpin : basisPinHit block with
    | some kind =>
      simp only [hpin] at h
      obtain ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc', hcE, hlc', hucE, hbr⟩ :=
        seqInstallBasis_sound (st := ⟨ctx, limit, env, indTrie, cache0, lc0, uc, arena.resetLocal⟩)
          hinv hbd hlen hag htrie hcaps hrc hlc0 h
      refine ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc',
        hcE.symm ▸ (hc0.weaken (declBasisRun_envExt_cf hbr)), hlc', hucE ▸ huc, Or.inr ?_⟩
      show (match basisPinHit block with | some kind => DeclBasisRun env kind st'.env | none => _)
      rw [hpin]; exact hbr
    | none =>
      simp only [hpin] at h
      by_cases hnp : indParamsOk nP block = true
      case neg => rw [ite_eq_right hnp] at h; exact nomatch h
      rw [ite_eq_left hnp] at h
      cases hparts : blockParts?FO nP block with
      | none => simp only [hparts] at h; exact nomatch h
      | some p =>
        simp only [hparts] at h
        rw [htrie] at h
        cases hres : checkBlockWithTrie (mkTrieOfEnv env) block p ctx.natOps with
        | error _ => simp only [hres] at h; exact nomatch h
        | ok added =>
          simp only [hres] at h
          by_cases hnb : hAddedNoBackAux ctx limit added = true
          case neg => simp [hnb] at h
          simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hseq : seqInstallList ctx limit env (mkTrieOfEnv env) lc0 added.reverse with
          | error _ => rw [hseq] at h; exact nomatch h
          | ok r =>
            obtain ⟨ctx', limit', env', indTrie', lc'⟩ := r
            rw [hseq] at h; dsimp only at h
            by_cases hrcOk : hAddedRecCtorsOk ctx' limit' added = true
            case neg => rw [ite_eq_right hrcOk] at h; exact nomatch h
            rw [ite_eq_left hrcOk] at h
            obtain rfl := SilentM.ok.inj h
            obtain ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hlc', hrev, hkeepV, _⟩ :=
              seqInstallList_spec hinv hbd hlen hag rfl hcaps hlc0 hseq
            have hconstEq : env'.consts = added ++ env.consts := by
              rw [hrev, List.reverse_reverse]
            have hkeep : ∀ k, (env.find? k).isSome = true → (env'.find? k).isSome = true := by
              intro k hk
              cases hf : env.find? k with
              | none => rw [hf] at hk; exact nomatch hk
              | some ci => rw [hkeepV hf]; rfl
            have hrc' : RecCtorsResolved env' :=
              RecCtorsResolved.of_hAdded hag' hrc hconstEq hkeep hrcOk
            have hind : DeclUniformRunJ J Rules.Red env block nP env' := by
              have h1 := (checkBlockWithTrie_rulesJ hJ hSC hparts hres).1
              cases env' with | mk cs => dsimp only at hconstEq; subst hconstEq; exact h1
            have hext : EnvExt env env' :=
              DeclUniformRunJ.envExt hind
            refine ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc',
              hc0.weaken hext, hlc', huc, Or.inr ?_⟩
            show (match basisPinHit block with
              | some kind => DeclBasisRun env kind env'
              | none => DeclUniformRunJ J Rules.Red env block nP env')
            rw [hpin]; exact hind
  | quotDecl k cv =>
    dsimp only at h
    by_cases hqp : quotPinHit k cv = true
    case neg => rw [ite_eq_right hqp] at h; exact nomatch h
    rw [ite_eq_left hqp] at h
    cases k with
    | type =>
      obtain ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc', hcE, hlc', hucE, hbr⟩ :=
        seqInstallBasis_sound (st := ⟨ctx, limit, env, indTrie, cache.bumpIntern, lc, uc, arena.resetLocal⟩)
          hinv hbd hlen hag htrie hcaps hrc hlc h
      exact ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc',
        hcE.symm ▸ (hcB.weaken (declBasisRun_envExt_cf hbr)), hlc', hucE ▸ huc, Or.inr hbr⟩
    | ctor | lift | ind | sound =>
      obtain rfl := SilentM.ok.inj h
      exact ⟨hinv, rfl, Nat.le_refl _, hbd, hlen, hag, htrie, hcaps, hrc, hcB, hlc, huc, Or.inl rfl⟩

/-- **Phase-B direct `HExpr` declaration-pair soundness** (`checkHDeclPairCached`):
proves that checking a pre-lifted `(tyH, valH)` pair directly against an immortal read-only
(`mprotect(PROT_READ)`-safe) `FinalHEnv` with a warm thread-local `CheckCache` implies full
kernel typing, sort, `Prop` (when `isThm = true`), and definitional equality judgements in `Rules`. -/
theorem checkHDeclPairCached_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md} {limit : Nat}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {pre isThm : Bool} {lps : List LevelParam} {tyH valH : HExpr md}
    {cache cache' : CheckCache md}
    (htyW : tyH.Wf) (hvalW : valH.Wf) (hc : cache.Ok env)
    (h : checkHDeclPairCached fuel pre isThm ctx limit lps tyH valH cache = .ok true cache') :
    cache'.Ok env ∧
    LevelParam.nodup lps = true ∧
    tyH.toExpr.looseBVarsBounded 0 = true ∧ tyH.toExpr.hasFvar = false ∧
    valH.toExpr.looseBVarsBounded 0 = true ∧ valH.toExpr.hasFvar = false ∧
    ∃ tyA valA stype vtype : Expr md, ∃ u : Level,
      tyA.allLevelParamsDefined lps = true ∧ valA.allLevelParamsDefined lps = true ∧
      Rules.Annot 0 tyH.toExpr tyA ∧
      Rules.Infer env .full 0 tyA stype ∧
      Rules.Red env 0 stype (.sort u) ∧
      (isThm = true → ∀ φ, Level.eval φ u = 0) ∧
      Rules.Annot 0 valH.toExpr valA ∧
      Rules.Infer env .full 0 valA vtype ∧
      Rules.DefEq env 0 vtype tyA := by
  unfold checkHDeclPairCached at h; dsimp only at h
  have hcB : cache.bumpIntern.Ok env := hc.bumpIntern
  rw [natListNodupFO_eq] at h
  by_cases hnd : LevelParam.nodup lps = true
  case neg => simp [hnd] at h
  simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  rw [htyW.looseBVarsBounded_eq 0, htyW.hasFvar_eq] at h
  by_cases htyG : (!tyH.toExpr.looseBVarsBounded 0 || tyH.toExpr.hasFvar) = true
  · rw [ite_eq_left htyG] at h; exact nomatch h
  rw [ite_eq_right htyG] at h
  have htyGF : (!tyH.toExpr.looseBVarsBounded 0 || tyH.toExpr.hasFvar) = false := by
    cases hb : (!tyH.toExpr.looseBVarsBounded 0 || tyH.toExpr.hasFvar) with
    | false => rfl
    | true => exact absurd hb htyG
  obtain ⟨hlbT0, hfvT⟩ := Bool.or_eq_false_iff.mp htyGF
  have hlbT : tyH.toExpr.looseBVarsBounded 0 = true := by
    cases h0 : tyH.toExpr.looseBVarsBounded 0 with
    | true => rfl
    | false => rw [h0] at hlbT0; exact nomatch hlbT0
  obtain ⟨htyImp, hc0⟩ := hConstsResolveAtC_sound hag hfa.caps htyW hcB
  rcases hrc0 : hConstsResolveAtC ctx limit tyH cache.bumpIntern with ⟨tyOk, c0⟩
  simp only [hrc0] at htyImp hc0 h
  by_cases htyok : tyOk = true
  case neg => simp [htyok] at h
  simp only [htyok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have htyRes0 : tyH.toExpr.constsResolve env = true := htyImp htyok
  cases hannT : annotateCached fuel ctx pre 0 tyH c0 with
  | err => simp only [hannT] at h; exact nomatch h
  | ok tyA c1 =>
    simp only [hannT] at h
    obtain ⟨htyAW, htyARes, hAnnT, hc1⟩ := annotateCached_sound hfa hwf hrc hnop htyW htyRes0 hc0 hannT
    rw [hAllLevelParamsDefined_eq lps htyAW] at h
    by_cases hlpT : tyA.toExpr.allLevelParamsDefined lps = true
    case neg => simp [hlpT] at h
    simp only [hlpT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hinfT : inferCached fuel ctx 0 tyA c1 with
    | err => simp only [hinfT] at h; exact nomatch h
    | ok stype c2 =>
      simp only [hinfT] at h
      obtain ⟨hstyW, hstyRes, hInfT, hc2⟩ := inferCached_sound hfa hwf hrc hnop htyAW htyARes hc1 hinfT
      cases hso : ensureSortCached fuel ctx 0 stype c2 with
      | err => simp only [hso] at h; exact nomatch h
      | ok u c3 =>
        simp only [hso] at h
        obtain ⟨hSortT, hc3⟩ := ensureSortCached_sound hfa hwf hrc hnop hstyW hstyRes hc2 hso
        by_cases hthm : (isThm && !Level.isAlwaysZero u) = true
        · rw [ite_eq_left hthm] at h; exact nomatch h
        rw [ite_eq_right hthm] at h
        have hthmZ : isThm = true → ∀ φ, Level.eval φ u = 0 := by
          intro his
          have hz : Level.isAlwaysZero u = true := by
            cases h0 : Level.isAlwaysZero u with
            | true => rfl
            | false => exact absurd (by simp [his, h0]) hthm
          exact Level.isAlwaysZero_sound hz
        rw [hvalW.looseBVarsBounded_eq 0, hvalW.hasFvar_eq] at h
        by_cases hvalG : (!valH.toExpr.looseBVarsBounded 0 || valH.toExpr.hasFvar) = true
        · rw [ite_eq_left hvalG] at h; exact nomatch h
        rw [ite_eq_right hvalG] at h
        have hvalGF : (!valH.toExpr.looseBVarsBounded 0 || valH.toExpr.hasFvar) = false := by
          cases hb : (!valH.toExpr.looseBVarsBounded 0 || valH.toExpr.hasFvar) with
          | false => rfl
          | true => exact absurd hb hvalG
        obtain ⟨hlbV0, hfvV⟩ := Bool.or_eq_false_iff.mp hvalGF
        have hlbV : valH.toExpr.looseBVarsBounded 0 = true := by
          cases h0 : valH.toExpr.looseBVarsBounded 0 with
          | true => rfl
          | false => rw [h0] at hlbV0; exact nomatch hlbV0
        obtain ⟨hvalImp, hc3a⟩ := hConstsResolveAtC_sound hag hfa.caps hvalW hc3
        rcases hrcV : hConstsResolveAtC ctx limit valH c3 with ⟨valOk, c3a⟩
        simp only [hrcV] at hvalImp hc3a h
        by_cases hvalok : valOk = true
        case neg => simp [hvalok] at h
        simp only [hvalok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hvalRes0 : valH.toExpr.constsResolve env = true := hvalImp hvalok
        cases hannV : annotateCached fuel ctx pre 0 valH c3a with
        | err => simp only [hannV] at h; exact nomatch h
        | ok valA c4 =>
          simp only [hannV] at h
          obtain ⟨hvalAW, hvalARes, hAnnV, hc4⟩ := annotateCached_sound hfa hwf hrc hnop hvalW hvalRes0 hc3a hannV
          rw [hAllLevelParamsDefined_eq lps hvalAW] at h
          by_cases hlpV : valA.toExpr.allLevelParamsDefined lps = true
          case neg => simp [hlpV] at h
          simp only [hlpV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hinfV : inferCached fuel ctx 0 valA c4 with
          | err => simp only [hinfV] at h; exact nomatch h
          | ok vtype c5 =>
            simp only [hinfV] at h
            obtain ⟨hvtyW, hvtyRes, hInfV, hc5⟩ := inferCached_sound hfa hwf hrc hnop hvalAW hvalARes hc4 hinfV
            obtain ⟨hc', hDefV⟩ := isDefEqCached_sound hfa hwf hrc hnop hvtyW htyAW hvtyRes htyARes hc5 h
            exact ⟨hc', hnd, hlbT, hfvT, hlbV, hfvV,
              tyA.toExpr, valA.toExpr, stype.toExpr, vtype.toExpr, u,
              hlpT, hlpV, hAnnT, hInfT, hSortT, hthmZ, hAnnV, hInfV, hDefV rfl⟩

/-- Pure syntactic relation for `hThmFastAnnot?` (outer `∀`-telescope over `!exprHasBLP` domains/body). -/
inductive ThmFastRel {md : Mode} : Expr md → Expr md → Prop where
  | leaf {e : Expr md} (hblp : exprHasBLP e = false) : ThmFastRel e e
  | forallE {ty body body' : Expr md} {bm : BinderMeta}
      (hblp : exprHasBLP ty = false) (hb : ThmFastRel body body') :
      ThmFastRel (.forallE ty body bm) (.forallE ty body' { bm with pw := .ifAllZero [] })

private theorem ThmFastRel.eq_exprThmFastAnnot {md : Mode} :
    ∀ {a b : Expr md}, ThmFastRel a b → b = exprThmFastAnnot a
  | .forallE _ _ _, _, .leaf hblp => nomatch hblp
  | .bvar _, _, .leaf _ | .fvar _ _, _, .leaf _ | .sort _, _, .leaf _ | .const _ _, _, .leaf _
  | .app _ _, _, .leaf _ | .lam _ _ _, _, .leaf _ | .letE _ _ _ _, _, .leaf _
  | .lit _, _, .leaf _ | .proj _ _ _, _, .leaf _ => rfl
  | .forallE _ _ _, _, .forallE _ hb => by
    simp only [exprThmFastAnnot, hb.eq_exprThmFastAnnot]

private def exprForallDepth {md : Mode} : Expr md → Nat
  | .forallE _ b _ => exprForallDepth b + 1
  | _ => 0

private theorem exprForallDepth_inst1_fvar {md : Mode} {d : Nat} {ty : Expr md} :
    ∀ (e : Expr md) (k : Nat), exprForallDepth (e.instantiate1 (.fvar d ty) k) = exprForallDepth e
  | .bvar i, k => by unfold Expr.instantiate1; split; rfl; split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ | .app _ _, _
  | .lam _ _ _, _ | .letE _ _ _ _, _ | .proj _ _ _, _ => rfl
  | .forallE _ b _, k => by
    simp only [Expr.instantiate1, exprForallDepth, exprForallDepth_inst1_fvar b (k + 1)]

private theorem expr_fvarRange_zero_of_hasFvar_false {md : Mode} :
    ∀ (e : Expr md), e.hasFvar = false → e.fvarRange = 0
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar _ _, h => nomatch h
  | .app f a, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.fvarRange, expr_fvarRange_zero_of_hasFvar_false f h.1, expr_fvarRange_zero_of_hasFvar_false a h.2]
  | .lam t b _, h | .forallE t b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.fvarRange, expr_fvarRange_zero_of_hasFvar_false t h.1, expr_fvarRange_zero_of_hasFvar_false b h.2]
  | .letE t v b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.fvarRange, expr_fvarRange_zero_of_hasFvar_false t h.1.1,
      expr_fvarRange_zero_of_hasFvar_false v h.1.2, expr_fvarRange_zero_of_hasFvar_false b h.2]
  | .proj _ _ sub, h => expr_fvarRange_zero_of_hasFvar_false sub h

private theorem exprHasBLP_inst1_nt {md : Mode} {v : Expr md} (hv : exprHasBLP v = false) :
    ∀ (e : Expr md) (k : Nat), exprHasBLP e = false → exprHasBLP (e.instantiate1 v k) = false
  | .bvar i, k, _ => by unfold Expr.instantiate1; split; exact hv; split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, k, h => by
    simp only [exprHasBLP, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, exprHasBLP, exprHasBLP_inst1_nt hv f k h.1, exprHasBLP_inst1_nt hv a k h.2, Bool.or_self]
  | .lam _ _ _, _, h | .forallE _ _ _, _, h | .letE _ _ _ _, _, h | .proj _ _ _, _, h => nomatch h

private theorem ThmFastRel.inst1 {md : Mode} {v : Expr md} (hv : exprHasBLP v = false) :
    ∀ {a b : Expr md} (k : Nat), ThmFastRel a b → ThmFastRel (a.instantiate1 v k) (b.instantiate1 v k)
  | _, _, k, .leaf hblp => .leaf (exprHasBLP_inst1_nt hv _ k hblp)
  | _, _, k, .forallE hblp hb =>
    .forallE (exprHasBLP_inst1_nt hv _ k hblp) (hb.inst1 hv (k + 1))

private theorem ThmFastRel.looseBVarsBounded {md : Mode} :
    ∀ {a b : Expr md} (k : Nat), ThmFastRel a b → b.looseBVarsBounded k = a.looseBVarsBounded k
  | _, _, _, .leaf _ => rfl
  | _, _, k, .forallE _ hb => by
    simp only [Expr.looseBVarsBounded, hb.looseBVarsBounded (k + 1)]

private theorem ThmFastRel.hasFvar {md : Mode} :
    ∀ {a b : Expr md}, ThmFastRel a b → b.hasFvar = a.hasFvar
  | _, _, .leaf _ => rfl
  | _, _, .forallE _ hb => by simp only [Expr.hasFvar, hb.hasFvar]

private theorem ThmFastRel.fvarRange {md : Mode} :
    ∀ {a b : Expr md}, ThmFastRel a b → b.fvarRange = a.fvarRange
  | _, _, .leaf _ => rfl
  | _, _, .forallE _ hb => by simp only [Expr.fvarRange, hb.fvarRange]

private theorem ThmFastRel.allLevelParamsDefined {md : Mode} (lps : List LevelParam) :
    ∀ {a b : Expr md}, ThmFastRel a b →
      a.allLevelParamsDefined lps = true → b.allLevelParamsDefined lps = true
  | _, _, .leaf _, h => h
  | _, _, .forallE _ hb, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, hb.allLevelParamsDefined lps h.1.2⟩, by simp [PropWhen.paramsDefined_ifAllZero]⟩

private theorem abstract1_instantiate1_fvar_closed {md : Mode} {d : Nat} {ty : Expr md} :
    ∀ (e : Expr md) (k : Nat), e.fvarRange ≤ d → e.looseBVarsBounded (k + 1) = true →
      (e.instantiate1 (.fvar d ty) k).abstract1 d k = e
  | .bvar i, k, _, hlb => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    unfold Expr.instantiate1
    by_cases heq : i = k
    · subst heq; simp [Expr.abstract1]
    · have hlt : ¬ (i > k) := by omega
      simp [heq, hlt, Expr.abstract1]
  | .fvar idx ty', k, hfv, _ => by
    simp only [Expr.fvarRange] at hfv
    have hne : idx ≠ d := by omega
    simp [Expr.instantiate1, Expr.abstract1, hne]
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, k, hfv, hlb => by
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, Expr.abstract1,
      abstract1_instantiate1_fvar_closed f k hfv.1 hlb.1,
      abstract1_instantiate1_fvar_closed a k hfv.2 hlb.2]
  | .lam t b _, k, hfv, hlb | .forallE t b _, k, hfv, hlb => by
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, Expr.abstract1,
      abstract1_instantiate1_fvar_closed t k hfv.1 hlb.1,
      abstract1_instantiate1_fvar_closed b (k + 1) hfv.2 hlb.2]
  | .letE t v b _, k, hfv, hlb => by
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, Expr.abstract1,
      abstract1_instantiate1_fvar_closed t k hfv.1.1 hlb.1.1,
      abstract1_instantiate1_fvar_closed v k hfv.1.2 hlb.1.2,
      abstract1_instantiate1_fvar_closed b (k + 1) hfv.2 hlb.2]
  | .proj s i sub, k, hfv, hlb => by
    simp only [Expr.fvarRange] at hfv
    simp only [Expr.looseBVarsBounded] at hlb
    simp only [Expr.instantiate1, Expr.abstract1,
      abstract1_instantiate1_fvar_closed sub k hfv hlb]

private theorem fvarRange_inst1_fvar {md : Mode} {d : Nat} {ty : Expr md}
    (hty : ty.fvarRange ≤ d) :
    ∀ (e : Expr md) (k : Nat), e.fvarRange ≤ d → (e.instantiate1 (.fvar d ty) k).fvarRange ≤ d + 1
  | .bvar i, k, _ => by
    unfold Expr.instantiate1
    split
    · simp only [Expr.fvarRange]; omega
    · split <;> simp [Expr.fvarRange]
  | .fvar idx _, _, hfv => by simp only [Expr.instantiate1, Expr.fvarRange] at hfv ⊢; omega
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => by simp [Expr.instantiate1, Expr.fvarRange]
  | .app f a, k, hfv => by
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
    exact ⟨fvarRange_inst1_fvar hty f k hfv.1, fvarRange_inst1_fvar hty a k hfv.2⟩
  | .lam t b _, k, hfv | .forallE t b _, k, hfv => by
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
    exact ⟨fvarRange_inst1_fvar hty t k hfv.1, fvarRange_inst1_fvar hty b (k + 1) hfv.2⟩
  | .letE t v b _, k, hfv => by
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
    exact ⟨⟨fvarRange_inst1_fvar hty t k hfv.1.1, fvarRange_inst1_fvar hty v k hfv.1.2⟩,
      fvarRange_inst1_fvar hty b (k + 1) hfv.2⟩
  | .proj _ _ sub, k, hfv => fvarRange_inst1_fvar hty sub k hfv

theorem annot_refl_no_blp {md : Mode} {d : Nat} :
    ∀ {e : Expr md}, exprHasBLP e = false → e.fvarRange ≤ d → Rules.Annot d e e
  | .bvar _, _, _ => .bvar
  | .fvar _ _, _, hfv => .fvar (by simp [Expr.fvarRange] at hfv; omega)
  | .sort _, _, _ => .sort
  | .const _ _, _, _ => .const
  | .lit _, _, _ => .lit
  | .app f a, hblp, hfv => by
    simp only [exprHasBLP, Bool.or_eq_false_iff] at hblp
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    exact .app (annot_refl_no_blp hblp.1 hfv.1) (annot_refl_no_blp hblp.2 hfv.2)
  | .lam _ _ _, hblp, _ | .forallE _ _ _, hblp, _ | .letE _ _ _ _, hblp, _ | .proj _ _ _, hblp, _ =>
    nomatch hblp

theorem annot_refl_no_blp_zero {md : Mode} {e : Expr md}
    (hblp : exprHasBLP e = false) (hfv : e.hasFvar = false) : Rules.Annot 0 e e :=
  annot_refl_no_blp hblp (by have h0 := expr_fvarRange_zero_of_hasFvar_false e hfv; omega)

private theorem ThmFastRel.annot {md : Mode} (n : Nat) :
    ∀ {a b : Expr md} {d : Nat}, exprForallDepth a ≤ n → ThmFastRel a b →
      a.fvarRange ≤ d → a.looseBVarsBounded 0 = true → Rules.Annot d a b
  | _, _, _, _, .leaf hblp, hfv, _ => annot_refl_no_blp hblp hfv
  | .forallE ty body bm, .forallE _ body' _, d, hdep, .forallE hblp hb, hfv, hlb => by
    cases n with
    | zero => simp [exprForallDepth] at hdep
    | succ m =>
      simp only [exprForallDepth] at hdep
      simp only [Expr.fvarRange, Nat.max_le] at hfv
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
      have htyA : Rules.Annot d ty ty := annot_refl_no_blp hblp hfv.1
      have hfvB : (body.instantiate1 (.fvar d ty) 0).fvarRange ≤ d + 1 :=
        fvarRange_inst1_fvar hfv.1 body 0 hfv.2
      have hlbB : (body.instantiate1 (.fvar d ty) 0).looseBVarsBounded 0 = true :=
        looseBVarsBounded_instantiate1 body 0 hlb.2
      have hblpFv : exprHasBLP (Expr.fvar d ty) = false := rfl
      have hbInst := hb.inst1 hblpFv 0
      have hdepB : exprForallDepth (body.instantiate1 (.fvar d ty) 0) ≤ m := by
        rw [exprForallDepth_inst1_fvar]; omega
      have hbA := ThmFastRel.annot m hdepB hbInst hfvB hlbB
      have habs : (body'.instantiate1 (.fvar d ty) 0).abstract1 d 0 = body' :=
        abstract1_instantiate1_fvar_closed body' 0 (hb.fvarRange.symm ▸ hfv.2)
          (hb.looseBVarsBounded 1 ▸ hlb.2)
      have hres := Rules.Annot.forallE (d := d) (mb := bm) (pw := .ifAllZero []) htyA hbA
      rwa [habs] at hres

theorem hThmFastAnnot?_spec {md : Mode} :
    ∀ {e e' : HExpr md}, e.Wf → hThmFastAnnot? e = some e' →
      e'.Wf ∧
      e'.toExpr = exprThmFastAnnot e.toExpr ∧
      (e.toExpr.hasFvar = false → e.toExpr.looseBVarsBounded 0 = true →
        Rules.Annot 0 e.toExpr e'.toExpr) ∧
      (∀ k, e'.toExpr.looseBVarsBounded k = e.toExpr.looseBVarsBounded k) ∧
      e'.toExpr.hasFvar = e.toExpr.hasFvar ∧
      (∀ lps, e.toExpr.allLevelParamsDefined lps = true → e'.toExpr.allLevelParamsDefined lps = true) := by
  have hrel : ∀ {e e' : HExpr md}, e.Wf → hThmFastAnnot? e = some e' →
      e'.Wf ∧ ThmFastRel e.toExpr e'.toExpr := by
    intro e
    induction e with
    | forallE hh mm ty body bm _ ihb =>
      intro e' heW h
      unfold hThmFastAnnot? at h
      by_cases ht : HExpr.hasBLP ty = true
      · rw [ite_eq_left ht] at h; exact nomatch h
      rw [ite_eq_right ht] at h
      have htF : exprHasBLP ty.toExpr = false := by
        rw [← heW.inv_forallE.1.hasBLP_eq]
        cases h0 : HExpr.hasBLP ty <;> simp_all
      cases hb : hThmFastAnnot? body with
      | none => rw [hb] at h; exact nomatch h
      | some body' =>
        rw [hb] at h; dsimp only at h
        obtain ⟨hbW, hbR⟩ := ihb heW.inv_forallE.2 hb
        by_cases hsame : (pwEqFO bm.pw (.ifAllZero []) && hexprEqFO body body') = true
        · rw [ite_eq_left hsame] at h; cases h
          simp only [Bool.and_eq_true, pwEqFO_eq] at hsame
          have hpw : bm.pw = .ifAllZero [] := eq_of_beq hsame.1
          have hbe : body = body' := HExpr.Wf.eq_of_hexprEqFO heW.inv_forallE.2 hbW hsame.2
          subst hbe
          have hbm : ({ bm with pw := .ifAllZero [] } : BinderMeta) = bm := by
            cases bm; simp_all
          exact ⟨heW, hbm ▸ .forallE htF hbR⟩
        · rw [ite_eq_right hsame] at h; cases h
          exact ⟨.forallE _ heW.inv_forallE.1 hbW, .forallE htF hbR⟩
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _ | lam _ _ _ _ _
      | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
      intro e' heW h
      unfold hThmFastAnnot? at h
      split at h
      · exact nomatch h
      · rename_i hnf
        cases h
        exact ⟨heW, .leaf (by
          rw [← heW.hasBLP_eq]
          cases h0 : HExpr.hasBLP _ <;> simp_all)⟩
  intro e e' heW h
  obtain ⟨he'W, hr⟩ := hrel heW h
  refine ⟨he'W, hr.eq_exprThmFastAnnot, fun hfv hlb => ?_, fun k => hr.looseBVarsBounded k, hr.hasFvar, fun lps hl => hr.allLevelParamsDefined lps hl⟩
  have hfr0 : e.toExpr.fvarRange ≤ 0 := by
    have h0 : e.toExpr.fvarRange = 0 := expr_fvarRange_zero_of_hasFvar_false e.toExpr hfv
    omega
  exact ThmFastRel.annot (exprForallDepth e.toExpr) (Nat.le_refl _) hr hfr0 hlb

end Ix.Kernel
