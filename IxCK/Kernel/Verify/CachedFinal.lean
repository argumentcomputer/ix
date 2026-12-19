module

public import IxCK.Kernel.Checker.CachedFinal
public import IxCK.Kernel.Verify.CachedFinalCore
public import IxCK.Kernel.Verify.FinalCheck

set_option linter.unusedSimpArgs false

public section

/-!
# Declaration-Level Soundness for `CachedFinal` (`IxCK/Kernel/Checker/CachedFinal.lean`)

Proves:
1. `KeyTable.Inv`, `FinalHEnvInv`, `FinalHEnvAgree.of_caps`, `hSlotAdvance?` / `hSlotAdvanceRev?`,
   and `seqInstallList` preservation (both Mode 1 immortal `FinalHEnv` and Mode 2 sequential).
2. `LiftCache.Sound`, `UnliftCache.Sound`, `hOfExprMemo_spec`, `hLiftExprIC_spec`,
   `hToExprMemo_spec`, `hUnliftIfChanged_spec`, `hLiftConstInfoMemo_spec`, `hOfEnvAndPlanned_spec`.
3. Exact equivalence of all declaration-boundary guards (`hConstsResolveAtC`, `hIndShapeOkC`,
   `hStdAxiomOk`, `hNatOpGuard`, `hDivModEnvGuard`, `hAddedNoBackAux`, `hAddedRecCtorsOk`).
4. Exact equivalence of O(block) persistent-trie inductive checkers (`checkNativeWithTrie`,
   `checkModeledWithTrie`) with `checkNativeFast` and `checkModeledFO`.
5. `checkConstantValCached_rulesJ`, `certifyNatEqsCached_rulesJ`, `checkDivModCertsCached_rulesJ`.
6. Single-declaration and batch soundness into `Semantics.DeclRunJ`:
   - Mode 1: `checkDeclCachedFinal_noLateAux`, `checkDeclsCachedFinalBatch_noLateAux`,
     `checkDeclCachedFinal_step`
   - Mode 2: `checkDeclCachedFinalSeq_step`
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
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ => rfl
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
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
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
  rcases c with ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  unfold hLiftExprIC; dsimp only
  obtain ⟨hW, hE, hlc1, hic1⟩ := hOfExprMemoIC_spec e lc ic hlc hc.internOk
  rcases h1 : hOfExprMemoIC e lc ic with ⟨h, lc1, ic1⟩
  rw [h1] at hW hE hlc1 hic1; dsimp only at hW hE hlc1 hic1 ⊢
  exact ⟨hW, hE, hlc1, ⟨hc.whnfCoreOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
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

theorem UnliftCache.get?_sound {md : Mode} {uc : UnliftCache md} (huc : uc.Sound)
    {e : HExpr md} {r : Expr md} (he : e.Wf) (hget : uc.get? e = some r) : r = e.toExpr := by
  have hnz := hNonZeroHash32_ne_zero (e.hash ||| (0 : UInt64))
  have hway : ∀ idx, (uc.hashes.getD idx 0 == hNonZeroHash32 (e.hash ||| (0 : UInt64)) &&
      hexprEqFO (uc.keys.getD idx HExpr.dummy) e) = true →
      some (uc.vals.getD idx (.bvar 0)) = some r → r = e.toExpr := by
    intro idx hcond heq
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain rfl := Option.some.inj heq
    obtain ⟨hkW, hvE⟩ := huc.2.2 idx (hcond.1 ▸ hnz)
    rw [hvE, hkW.eq_of_hexprEqFO he hcond.2]
  unfold UnliftCache.get? at hget; dsimp only at hget
  split at hget; · exact hway _ ‹_› hget
  split at hget; · exact hway _ ‹_› hget
  split at hget; · exact hway _ ‹_› hget
  split at hget; · exact hway _ ‹_› hget
  exact nomatch hget

theorem UnliftCache.set_sound {md : Mode} {uc : UnliftCache md} (huc : uc.Sound)
    {e : HExpr md} {v : Expr md} (heW : e.Wf) (hvE : v = e.toExpr) : (uc.set e v).Sound := by
  rcases uc with ⟨hs, ks, vs, m, clk⟩
  obtain ⟨hsz1, hsz2, hall⟩ := huc
  unfold UnliftCache.set; dsimp only
  refine ⟨by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz1,
          by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz2,
          fun i hne => ?_⟩
  generalize hidx : (if hs.getD _ 0 == 0 || _ then _ else _) = idx at hne ⊢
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

theorem hToExprMemo_spec {md : Mode} :
    ∀ {e : HExpr md} (uc : UnliftCache md), e.Wf → uc.Sound →
      (hToExprMemo e uc).1 = e.toExpr ∧ (hToExprMemo e uc).2.Sound
  | .bvar _ _ _, uc, _, huc => ⟨rfl, huc⟩
  | .sort _ _ _, uc, _, huc => ⟨rfl, huc⟩
  | .const _ _ _ _, uc, _, huc => ⟨rfl, huc⟩
  | .lit _ _ _, uc, _, huc => ⟨rfl, huc⟩
  | .fvar hh mm idx ty, uc, heW, huc => by
    unfold hToExprMemo
    cases hg : uc.get? (.fvar hh mm idx ty) with
    | some r => exact ⟨UnliftCache.get?_sound huc heW hg, huc⟩
    | none =>
      obtain ⟨htE, huc1⟩ := hToExprMemo_spec uc heW.inv_fvar huc
      have hrE : Expr.fvar idx (hToExprMemo ty uc).1 = (HExpr.fvar hh mm idx ty).toExpr := by
        simp [HExpr.toExpr, htE]
      exact ⟨hrE, UnliftCache.set_sound huc1 heW hrE⟩
  | .app hh mm f a, uc, heW, huc => by
    unfold hToExprMemo
    cases hg : uc.get? (.app hh mm f a) with
    | some r => exact ⟨UnliftCache.get?_sound huc heW hg, huc⟩
    | none =>
      obtain ⟨hfE, huc1⟩ := hToExprMemo_spec uc heW.inv_app.1 huc
      obtain ⟨haE, huc2⟩ := hToExprMemo_spec (hToExprMemo f uc).2 heW.inv_app.2 huc1
      have hrE : Expr.app (hToExprMemo f uc).1 (hToExprMemo a (hToExprMemo f uc).2).1 =
          (HExpr.app hh mm f a).toExpr := by simp [HExpr.toExpr, hfE, haE]
      exact ⟨hrE, UnliftCache.set_sound huc2 heW hrE⟩
  | .lam hh mm ty b bm, uc, heW, huc => by
    unfold hToExprMemo
    cases hg : uc.get? (.lam hh mm ty b bm) with
    | some r => exact ⟨UnliftCache.get?_sound huc heW hg, huc⟩
    | none =>
      obtain ⟨htE, huc1⟩ := hToExprMemo_spec uc heW.inv_lam.1 huc
      obtain ⟨hbE, huc2⟩ := hToExprMemo_spec (hToExprMemo ty uc).2 heW.inv_lam.2 huc1
      have hrE : Expr.lam (hToExprMemo ty uc).1 (hToExprMemo b (hToExprMemo ty uc).2).1 bm =
          (HExpr.lam hh mm ty b bm).toExpr := by simp [HExpr.toExpr, htE, hbE]
      exact ⟨hrE, UnliftCache.set_sound huc2 heW hrE⟩
  | .forallE hh mm ty b bm, uc, heW, huc => by
    unfold hToExprMemo
    cases hg : uc.get? (.forallE hh mm ty b bm) with
    | some r => exact ⟨UnliftCache.get?_sound huc heW hg, huc⟩
    | none =>
      obtain ⟨htE, huc1⟩ := hToExprMemo_spec uc heW.inv_forallE.1 huc
      obtain ⟨hbE, huc2⟩ := hToExprMemo_spec (hToExprMemo ty uc).2 heW.inv_forallE.2 huc1
      have hrE : Expr.forallE (hToExprMemo ty uc).1 (hToExprMemo b (hToExprMemo ty uc).2).1 bm =
          (HExpr.forallE hh mm ty b bm).toExpr := by simp [HExpr.toExpr, htE, hbE]
      exact ⟨hrE, UnliftCache.set_sound huc2 heW hrE⟩
  | .letE hh mm ty v b lm, uc, heW, huc => by
    unfold hToExprMemo
    cases hg : uc.get? (.letE hh mm ty v b lm) with
    | some r => exact ⟨UnliftCache.get?_sound huc heW hg, huc⟩
    | none =>
      obtain ⟨htW, hvW, hbW⟩ := heW.inv_letE
      obtain ⟨htE, huc1⟩ := hToExprMemo_spec uc htW huc
      obtain ⟨hvE, huc2⟩ := hToExprMemo_spec (hToExprMemo ty uc).2 hvW huc1
      obtain ⟨hbE, huc3⟩ := hToExprMemo_spec (hToExprMemo v (hToExprMemo ty uc).2).2 hbW huc2
      have hrE : Expr.letE (hToExprMemo ty uc).1 (hToExprMemo v (hToExprMemo ty uc).2).1
          (hToExprMemo b (hToExprMemo v (hToExprMemo ty uc).2).2).1 lm =
          (HExpr.letE hh mm ty v b lm).toExpr := by simp [HExpr.toExpr, htE, hvE, hbE]
      exact ⟨hrE, UnliftCache.set_sound huc3 heW hrE⟩
  | .proj hh mm s i sub, uc, heW, huc => by
    unfold hToExprMemo
    cases hg : uc.get? (.proj hh mm s i sub) with
    | some r => exact ⟨UnliftCache.get?_sound huc heW hg, huc⟩
    | none =>
      obtain ⟨hsE, huc1⟩ := hToExprMemo_spec uc heW.inv_proj huc
      have hrE : Expr.proj s i (hToExprMemo sub uc).1 = (HExpr.proj hh mm s i sub).toExpr := by
        simp [HExpr.toExpr, hsE]
      exact ⟨hrE, UnliftCache.set_sound huc1 heW hrE⟩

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
    exact ⟨hW, by simp [HConstInfo.toConstInfo, HConstantVal.toConstantVal, hE], h1⟩
  | recInfo cv mI rP rules =>
    unfold hLiftConstInfoMemo
    obtain ⟨htW, htE, h1⟩ := hOfExprMemo_spec cv.type lc hlc
    obtain ⟨hrW, hrE, h2⟩ := hLiftRecRulesMemo_spec rules (hOfExprMemo cv.type lc).2 h1
    exact ⟨⟨htW, hrW⟩, by simp [HConstInfo.toConstInfo, HConstantVal.toConstantVal, htE, hrE], h2⟩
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
    (hag : HEnvAgree ctx limit env) {e : HExpr md} {c : CheckCache md}
    (heW : e.Wf) (hc : c.Ok env) :
    ((hConstsResolveAtC ctx limit e c).ok = true → e.toExpr.constsResolve env = true) ∧
    (hConstsResolveAtC ctx limit e c).cache.Ok env := by
  unfold hConstsResolveAtC; dsimp only
  have hnat : ctx.natLitSupportedAt limit = true → natLitSupported env = true :=
    fun h => natLitSupportedAt_eq hag ▸ h
  have hstr : ctx.strLitSupportedAt limit = true → strLitSupported env = true :=
    fun h => strLitSupportedAt_eq hag ▸ h
  by_cases hsm : hIsSmallMeta e.metaW = true
  · rw [ite_eq_left hsm]
    exact ⟨hConstsResolveAtFlags_sound hag hnat hstr, hc⟩
  · rw [ite_eq_right hsm]
    rcases c with ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
    obtain ⟨hok, hsm'⟩ := hConstsResolveAtMemoGo_sound hag hnat hstr heW (sm.bump_opOk (ResolveOp env) hc.substOk)
    exact ⟨hok, ⟨hc.whnfCoreOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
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

theorem hConstsResolveShallowAtFlags_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env : Env md} (hag : HEnvAgree ctx limit env) {natOk strOk : Bool}
    (hnat : natOk = true → natLitSupported env = true)
    (hstr : strOk = true → strLitSupported env = true) :
    ∀ {e : HExpr md}, hConstsResolveShallowAtFlags ctx limit natOk strOk e = true →
      e.toExpr.constsResolveShallow env = true := by
  intro e
  induction e with
  | bvar _ _ _ | sort _ _ _ | fvar _ _ _ _ => intro _; rfl
  | lit _ _ l =>
    cases l with
    | natVal _ =>
      intro h; unfold hConstsResolveShallowAtFlags at h
      obtain ⟨h1, h2, h3⟩ := constsResolve_natLit_of_supported (hnat h)
      simp only [HExpr.toExpr, Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
        h1, h2, h3, Bool.and_self]
    | strVal _ =>
      intro h; unfold hConstsResolveShallowAtFlags at h
      obtain ⟨hn, h1, h2, h3, h4, h5, h6, h7⟩ := constsResolve_strLit_of_supported (hstr h)
      obtain ⟨hn1, hn2, hn3⟩ := constsResolve_natLit_of_supported hn
      simp only [HExpr.toExpr, Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
        hn1, hn2, hn3, h1, h2, h3, h4, h5, h6, h7, Bool.and_self]
  | const _ _ n _ =>
    intro h; unfold hConstsResolveShallowAtFlags at h
    rw [FinalHEnv.hasAt_eq, indexedFind?_isSome_eq hag] at h; exact h
  | app _ _ f a ihf iha =>
    intro h; unfold hConstsResolveShallowAtFlags at h; simp only [Bool.and_eq_true] at h
    simp only [HExpr.toExpr, Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve] at ihf iha ⊢
    simp only [ihf h.1, iha h.2, Bool.and_self]
  | lam _ _ ty b _ iht ihb =>
    intro h; unfold hConstsResolveShallowAtFlags at h; simp only [Bool.and_eq_true] at h
    simp only [HExpr.toExpr, Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve] at iht ihb ⊢
    simp only [iht h.1, ihb h.2, Bool.and_self]
  | forallE _ _ ty b _ iht ihb =>
    intro h; unfold hConstsResolveShallowAtFlags at h; simp only [Bool.and_eq_true] at h
    simp only [HExpr.toExpr, Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve] at iht ihb ⊢
    simp only [iht h.1, ihb h.2, Bool.and_self]
  | letE _ _ ty v b _ iht ihv ihb =>
    intro h; unfold hConstsResolveShallowAtFlags at h; simp only [Bool.and_eq_true] at h
    simp only [HExpr.toExpr, Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve] at iht ihv ihb ⊢
    simp only [iht h.1.1, ihv h.1.2, ihb h.2, Bool.and_self]
  | proj _ _ sn _ sub ihs =>
    intro h; unfold hConstsResolveShallowAtFlags at h
    simp only [Bool.and_eq_true, FinalHEnv.hasAt_eq, indexedFind?_isSome_eq hag] at h
    simp only [HExpr.toExpr, Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve] at ihs ⊢
    simp only [h.1, ihs h.2, Bool.and_self]

private def ResolveShallowOp {md : Mode} (env : Env md) (e : HExpr md) (_ : Nat) (_ : HExpr md) (_ : Bool) : Prop :=
  e.toExpr.constsResolveShallow env = true

private theorem hConstsResolveShallowAtMemoGo_sound {md : Mode} {ctx : FinalHEnv md} {limit tag : Nat}
    {env : Env md} (hag : HEnvAgree ctx limit env) {natOk strOk : Bool}
    (hnat : natOk = true → natLitSupported env = true)
    (hstr : strOk = true → strLitSupported env = true) :
    ∀ {e : HExpr md} {sm : SubstMemo md}, e.Wf → sm.OpOk (ResolveShallowOp env) →
      ((hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk e sm).ok = true →
        e.toExpr.constsResolveShallow env = true) ∧
      (hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk e sm).memo.OpOk (ResolveShallowOp env) := by
  intro e
  induction e with
  | bvar _ _ _ | sort _ _ _ | fvar _ _ _ _ =>
    intro sm _ hsm; unfold hConstsResolveShallowAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨fun _ => rfl, hsm⟩
    · intro _; exact ⟨fun _ => rfl, hsm⟩
  | lit hh mm l =>
    intro sm _ hsm; unfold hConstsResolveShallowAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨hConstsResolveShallowAtFlags_sound hag hnat hstr, hsm⟩
    · intro _
      cases l with
      | natVal _ => exact ⟨fun h => hConstsResolveShallowAtFlags_sound hag hnat hstr (e := .lit hh mm (.natVal _)) h, hsm⟩
      | strVal _ => exact ⟨fun h => hConstsResolveShallowAtFlags_sound hag hnat hstr (e := .lit hh mm (.strVal _)) h, hsm⟩
  | const hh mm n us =>
    intro sm _ hsm; unfold hConstsResolveShallowAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨hConstsResolveShallowAtFlags_sound hag hnat hstr, hsm⟩
    · intro _; exact ⟨fun h => hConstsResolveShallowAtFlags_sound hag hnat hstr (e := .const hh mm n us) h, hsm⟩
  | app hh mm f a ihf iha =>
    intro sm heW hsm; unfold hConstsResolveShallowAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨hConstsResolveShallowAtFlags_sound hag hnat hstr, hsm⟩
    · intro _
      cases hg : sm.getHit (.app hh mm f a) tag with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
      | miss =>
        dsimp only
        obtain ⟨hf1, hsm1⟩ := ihf heW.inv_app.1 hsm
        rcases hr1 : hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk f sm with ⟨ok1, sm1⟩
        rw [hr1] at hf1 hsm1; dsimp only at hf1 hsm1 ⊢
        cases ok1 with
        | false => exact ⟨(fun h => nomatch h), hsm1⟩
        | true =>
          dsimp only
          obtain ⟨ha1, hsm2⟩ := iha heW.inv_app.2 hsm1
          rcases hr2 : hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk a sm1 with ⟨ok2, sm2⟩
          rw [hr2] at ha1 hsm2; dsimp only at ha1 hsm2 ⊢
          cases ok2 with
          | false => exact ⟨(fun h => nomatch h), hsm2⟩
          | true =>
            have hok : (HExpr.app hh mm f a).toExpr.constsResolveShallow env = true := by
              have h1 := hf1 rfl; have h2 := ha1 rfl
              simp only [HExpr.toExpr, Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve] at h1 h2 ⊢
              simp only [h1, h2, Bool.and_self]
            exact ⟨fun _ => hok, sm2.set_opOk hsm2 heW hok⟩
  | lam hh mm ty b bm iht ihb =>
    intro sm heW hsm; unfold hConstsResolveShallowAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨hConstsResolveShallowAtFlags_sound hag hnat hstr, hsm⟩
    · intro _
      cases hg : sm.getHit (.lam hh mm ty b bm) tag with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
      | miss =>
        dsimp only
        obtain ⟨ht1, hsm1⟩ := iht heW.inv_lam.1 hsm
        rcases hr1 : hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk ty sm with ⟨ok1, sm1⟩
        rw [hr1] at ht1 hsm1; dsimp only at ht1 hsm1 ⊢
        cases ok1 with
        | false => exact ⟨(fun h => nomatch h), hsm1⟩
        | true =>
          dsimp only
          obtain ⟨hb1, hsm2⟩ := ihb heW.inv_lam.2 hsm1
          rcases hr2 : hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk b sm1 with ⟨ok2, sm2⟩
          rw [hr2] at hb1 hsm2; dsimp only at hb1 hsm2 ⊢
          cases ok2 with
          | false => exact ⟨(fun h => nomatch h), hsm2⟩
          | true =>
            have hok : (HExpr.lam hh mm ty b bm).toExpr.constsResolveShallow env = true := by
              have h1 := ht1 rfl; have h2 := hb1 rfl
              simp only [HExpr.toExpr, Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve] at h1 h2 ⊢
              simp only [h1, h2, Bool.and_self]
            exact ⟨fun _ => hok, sm2.set_opOk hsm2 heW hok⟩
  | forallE hh mm ty b bm iht ihb =>
    intro sm heW hsm; unfold hConstsResolveShallowAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨hConstsResolveShallowAtFlags_sound hag hnat hstr, hsm⟩
    · intro _
      cases hg : sm.getHit (.forallE hh mm ty b bm) tag with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
      | miss =>
        dsimp only
        obtain ⟨ht1, hsm1⟩ := iht heW.inv_forallE.1 hsm
        rcases hr1 : hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk ty sm with ⟨ok1, sm1⟩
        rw [hr1] at ht1 hsm1; dsimp only at ht1 hsm1 ⊢
        cases ok1 with
        | false => exact ⟨(fun h => nomatch h), hsm1⟩
        | true =>
          dsimp only
          obtain ⟨hb1, hsm2⟩ := ihb heW.inv_forallE.2 hsm1
          rcases hr2 : hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk b sm1 with ⟨ok2, sm2⟩
          rw [hr2] at hb1 hsm2; dsimp only at hb1 hsm2 ⊢
          cases ok2 with
          | false => exact ⟨(fun h => nomatch h), hsm2⟩
          | true =>
            have hok : (HExpr.forallE hh mm ty b bm).toExpr.constsResolveShallow env = true := by
              have h1 := ht1 rfl; have h2 := hb1 rfl
              simp only [HExpr.toExpr, Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve] at h1 h2 ⊢
              simp only [h1, h2, Bool.and_self]
            exact ⟨fun _ => hok, sm2.set_opOk hsm2 heW hok⟩
  | letE hh mm ty v b lm iht ihv ihb =>
    intro sm heW hsm; unfold hConstsResolveShallowAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨hConstsResolveShallowAtFlags_sound hag hnat hstr, hsm⟩
    · intro _
      cases hg : sm.getHit (.letE hh mm ty v b lm) tag with
      | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm heW hg, hsm⟩
      | miss =>
        dsimp only
        obtain ⟨htW, hvW, hbW⟩ := heW.inv_letE
        obtain ⟨ht1, hsm1⟩ := iht htW hsm
        rcases hr1 : hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk ty sm with ⟨ok1, sm1⟩
        rw [hr1] at ht1 hsm1; dsimp only at ht1 hsm1 ⊢
        cases ok1 with
        | false => exact ⟨(fun h => nomatch h), hsm1⟩
        | true =>
          dsimp only
          obtain ⟨hv1, hsm2⟩ := ihv hvW hsm1
          rcases hr2 : hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk v sm1 with ⟨ok2, sm2⟩
          rw [hr2] at hv1 hsm2; dsimp only at hv1 hsm2 ⊢
          cases ok2 with
          | false => exact ⟨(fun h => nomatch h), hsm2⟩
          | true =>
            dsimp only
            obtain ⟨hb1, hsm3⟩ := ihb hbW hsm2
            rcases hr3 : hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk b sm2 with ⟨ok3, sm3⟩
            rw [hr3] at hb1 hsm3; dsimp only at hb1 hsm3 ⊢
            cases ok3 with
            | false => exact ⟨(fun h => nomatch h), hsm3⟩
            | true =>
              have hok : (HExpr.letE hh mm ty v b lm).toExpr.constsResolveShallow env = true := by
                have h1 := ht1 rfl; have h2 := hv1 rfl; have h3 := hb1 rfl
                simp only [HExpr.toExpr, Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve] at h1 h2 h3 ⊢
                simp only [h1, h2, h3, Bool.and_self]
              exact ⟨fun _ => hok, sm3.set_opOk hsm3 heW hok⟩
  | proj hh mm sn i sub ihs =>
    intro sm heW hsm; unfold hConstsResolveShallowAtMemoGo; dsimp only [HExpr.metaW]
    apply hResolveRes_ite
    · intro _; exact ⟨hConstsResolveShallowAtFlags_sound hag hnat hstr, hsm⟩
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
          rcases hr1 : hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk sub sm with ⟨ok1, sm1⟩
          rw [hr1] at hs1 hsm1; dsimp only at hs1 hsm1 ⊢
          cases ok1 with
          | false => exact ⟨(fun h => nomatch h), hsm1⟩
          | true =>
            have hok : (HExpr.proj hh mm sn i sub).toExpr.constsResolveShallow env = true := by
              have h1 := hs1 rfl
              simp only [HExpr.toExpr, Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve] at h1 ⊢
              simp only [hsnT, h1, Bool.and_self]
            exact ⟨fun _ => hok, sm1.set_opOk hsm1 heW hok⟩

theorem hConstsResolveShallowAtC_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env : Env md} (hag : HEnvAgree ctx limit env) {e : HExpr md} {c : CheckCache md}
    (heW : e.Wf) (hc : c.Ok env) :
    ((hConstsResolveShallowAtC ctx limit e c).ok = true → e.toExpr.constsResolveShallow env = true) ∧
    (hConstsResolveShallowAtC ctx limit e c).cache.Ok env := by
  unfold hConstsResolveShallowAtC; dsimp only
  have hnat : ctx.natLitSupportedAt limit = true → natLitSupported env = true :=
    fun h => natLitSupportedAt_eq hag ▸ h
  have hstr : ctx.strLitSupportedAt limit = true → strLitSupported env = true :=
    fun h => strLitSupportedAt_eq hag ▸ h
  by_cases hsm : hIsSmallMeta e.metaW = true
  · rw [ite_eq_left hsm]
    exact ⟨hConstsResolveShallowAtFlags_sound hag hnat hstr, hc⟩
  · rw [ite_eq_right hsm]
    rcases c with ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
    obtain ⟨hok, hsm'⟩ := hConstsResolveShallowAtMemoGo_sound hag hnat hstr heW
      (sm.bump_opOk (ResolveShallowOp env) hc.substOk)
    exact ⟨hok, ⟨hc.whnfCoreOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
      hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hsm'.baseInv, hc.internOk⟩⟩

private theorem constsResolveBy_eq_constsResolve_cons {md : Mode} {env : Env md}
    {ci : ConstantInfo md} :
    ∀ e : Expr md,
      e.constsResolveBy (fun k => (env.find? k).isSome || [ci.name].contains k) =
      e.constsResolve ⟨ci :: env.consts⟩ := by
  have hhas : ∀ k, ((env.find? k).isSome || [ci.name].contains k) =
      ((⟨ci :: env.consts⟩ : Env md).find? k).isSome := by
    intro k
    rw [Env.find?_cons]
    by_cases hck : ci.name = k
    · subst hck; simp
    · simp only [hck, ↓reduceIte, List.contains_cons, List.contains_nil, Bool.or_false]
      have : (k == ci.name) = false := beq_false_of_ne (Ne.symm hck)
      rw [this, Bool.or_false]
  intro e
  induction e with
  | bvar _ | sort _ => rfl
  | const n _ => simp only [Expr.constsResolveBy, Expr.constsResolve, hhas]
  | lit l => cases l <;> simp only [Expr.constsResolveBy, Expr.constsResolve, hhas]
  | fvar _ ty ih => exact ih
  | app f a ihf iha => simp only [Expr.constsResolveBy, Expr.constsResolve, ihf, iha]
  | lam ty b _ iht ihb => simp only [Expr.constsResolveBy, Expr.constsResolve, iht, ihb]
  | forallE ty b _ iht ihb => simp only [Expr.constsResolveBy, Expr.constsResolve, iht, ihb]
  | letE ty v b _ iht ihv ihb => simp only [Expr.constsResolveBy, Expr.constsResolve, iht, ihv, ihb]
  | proj s _ sub ihs =>
    simp only [Expr.constsResolveBy, Expr.constsResolve, ihs]; rw [hhas]

theorem hConstsResolveAtAllowC_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env : Env md} (hag : HEnvAgree ctx limit env) {ci : ConstantInfo md} {e : HExpr md}
    {c : CheckCache md} (heW : e.Wf) (hc : c.Ok env) :
    ((hConstsResolveAtAllowC ctx limit ci.name e c).ok = true →
      e.toExpr.constsResolve ⟨ci :: env.consts⟩ = true) ∧
    (hConstsResolveAtAllowC ctx limit ci.name e c).cache.Ok env := by
  unfold hConstsResolveAtAllowC
  rcases c with ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  obtain ⟨hok, hsm'⟩ := hConstsResolveShapeMemoGo_sound (tag := 0) hag [ci.name] heW
    (sm.bump_opOk (ShapeResolveOp env [ci.name]) hc.substOk)
  exact ⟨fun h => by rw [← constsResolveBy_eq_constsResolve_cons]; exact hok h,
    ⟨hc.whnfCoreOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
     hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hsm'.baseInv, hc.internOk⟩⟩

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
      rcases c1 with ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
      obtain ⟨hok, hsm1⟩ := hConstsResolveShapeMemoGo_sound (tag := 0) hag formers htyW
        (sm.bump_opOk (ShapeResolveOp env formers) hc1.substOk)
      rcases h2 : hConstsResolveShapeMemoGo ctx limit 0 formers tyH sm.bump with ⟨ok1, sm1⟩
      simp only [h2] at hok hsm1 ⊢
      have hc1' : (CheckCache.mk wc wf inf iio ann deq lvl cty cval rb sm1 ic).Ok env :=
        ⟨hc1.whnfCoreOk, hc1.whnfOk, hc1.inferOk, hc1.inferIOOk, hc1.annotOk,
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
    | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ => rfl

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

private theorem overlaySumCtors_eq {md : Mode} (nP : Nat) :
    ∀ (ctors : List (ConstantVal md × Nat)) (env : Env md) (added : List (ConstantInfo md)),
      let res := overlaySumCtors nP ctors (mkTrieOfEnv ⟨added ++ env.consts⟩) added
      res.1 = mkTrieOfEnv (consSumCtors nP ctors ⟨added ++ env.consts⟩) ∧
      ⟨res.2 ++ env.consts⟩ = consSumCtors nP ctors ⟨added ++ env.consts⟩
  | [], env, added => ⟨rfl, rfl⟩
  | c :: cs, env, added => by
    unfold overlaySumCtors consSumCtors
    exact overlaySumCtors_eq nP cs env (.ctorInfo c.1 nP c.2 :: added)

private theorem checkSumIndTrie_eq {md : Mode} (env : Env md) (p : InductiveShape md)
    (isRec natOps : Bool) :
    match checkSumIndTrie (mkTrieOfEnv env) p isRec natOps, checkSumIndFast env p isRec natOps with
    | .ok (t1, indCi, cvTa, p'), .ok (env1, cvTa', p'') =>
      t1 = mkTrieOfEnv env1 ∧ env1 = ⟨indCi :: env.consts⟩ ∧ cvTa = cvTa' ∧ p' = p''
    | .error _, .error _ => True
    | _, _ => False := by
  unfold checkSumIndTrie checkSumIndFast; dsimp only
  cases checkConstantValFast (mkTrieOfEnv env) p.cvT natOps with
  | error _ => simp only
  | ok cvTa₀ =>
    dsimp only
    cases checkSumTeleFast (mkTrieOfEnv env) p.cvT (p.nP + p.nIdx) cvTa₀ natOps with
    | error _ => simp only
    | ok r =>
      dsimp only
      cases stripPisFO (p.nP + p.nIdx) r.1.type with
      | none => simp only
      | some sp =>
        dsimp only
        by_cases h : exprEqFO sp.2 (Expr.sort r.2) = true
        · rw [ite_eq_left h, ite_eq_left h]; exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [ite_eq_right h, ite_eq_right h]; trivial

private theorem checkNativeRecTrie_eq {md : Mode} (env : Env md) (p : NativeParts md)
    (cvTa : ConstantVal md) (ctorsA : List (ConstantVal md × Nat)) (natOps : Bool) :
    checkNativeRecTrie (mkTrieOfEnv env) p cvTa ctorsA natOps =
    checkNativeRecFast env p cvTa ctorsA natOps := rfl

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

private theorem checkNativeTableTrie_eq {md : Mode} (env : Env md) (added : List (ConstantInfo md))
    (p : NativeParts md) (ctorsA : List (ConstantVal md × Nat)) (sortss : List (List Level)) :
    match checkNativeTableTrie (mkTrieOfEnv ⟨added ++ env.consts⟩) p ctorsA sortss added,
          checkNativeTableFast p ctorsA sortss ⟨added ++ env.consts⟩ with
    | .ok added', .ok env' => env' = ⟨added' ++ env.consts⟩
    | .error _, .error _ => True
    | _, _ => False := by
  unfold checkNativeTableTrie checkNativeTableFast
  cases ctorsA with
  | nil => rfl
  | cons cA restC =>
    cases restC with
    | cons _ _ => rfl
    | nil =>
      cases sortss with
      | nil => rfl
      | cons sorts restS =>
        cases restS with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          by_cases h : Nat.beq p.nIdx 0 = true
          · rw [ite_eq_left h, ite_eq_left h]
            exact checkStructProjTableTrie_eq env added p.cvT.name cA.1.name p.cvT.levelParams p.nP cA.2 p.resSort _ 1 cA.1
          · rw [ite_eq_right h, ite_eq_right h]

private theorem checkNativePassTrie_eq {md : Mode} (env : Env md) (p₀ : NativeParts md)
    (isRec natOps : Bool) :
    match checkNativePassTrie (mkTrieOfEnv env) p₀ isRec natOps,
          checkNativePassFast env p₀ isRec natOps with
    | .ok (qt, s1), .ok (qf, s2) =>
      qt.trie₁ = mkTrieOfEnv qf.env₁ ∧ qf.env₁ = ⟨qt.indCi :: env.consts⟩ ∧
      qt.cvTa = qf.cvTa ∧ qt.p = qf.p ∧ qt.ctorsA = qf.ctorsA ∧ qt.sortss = qf.sortss ∧ s1 = s2
    | .error _, .error _ => True
    | _, _ => False := by
  have hind := checkSumIndTrie_eq env p₀.toInductiveShape isRec natOps
  unfold checkNativePassTrie checkNativePassFast
  cases h1 : checkSumIndTrie (mkTrieOfEnv env) p₀.toInductiveShape isRec natOps with
  | error _ =>
    cases h2 : checkSumIndFast env p₀.toInductiveShape isRec natOps with
    | error _ => trivial
    | ok _ => simp only [h1, h2] at hind
  | ok _ =>
    cases h2 : checkSumIndFast env p₀.toInductiveShape isRec natOps with
    | error _ => simp only [h1, h2] at hind
    | ok _ =>
      simp only [h1, h2] at hind ⊢
      obtain ⟨ht1, henv1, hcv, hp⟩ := hind
      rw [ht1, hcv, hp]
      cases checkSumCtorsFast (mkTrieOfEnv _) (mkTrieOfEnv _) _ _ _ _ _ _ _ _ natOps _ with
      | error _ => trivial
      | ok r =>
        dsimp only
        cases classifyFixKindsFast _ _ _ _ r.1 with
        | error _ => trivial
        | ok kinds => exact ⟨rfl, henv1, rfl, rfl, rfl, rfl, rfl⟩

private theorem checkNativeTailTrie_eq {md : Mode} (env : Env md)
    (qt : NativeTriePass md) (qf : NativePass md (Env md)) (natOps : Bool)
    (ht1 : qt.trie₁ = mkTrieOfEnv qf.env₁) (henv1 : qf.env₁ = ⟨qt.indCi :: env.consts⟩)
    (hcv : qt.cvTa = qf.cvTa) (hp : qt.p = qf.p)
    (hct : qt.ctorsA = qf.ctorsA) (hso : qt.sortss = qf.sortss) :
    match checkNativeTailTrie (mkTrieOfEnv env) qt natOps,
          checkNativeTailFast env qf natOps with
    | .ok added, .ok env' => env' = ⟨added ++ env.consts⟩
    | .error _, .error _ => True
    | _, _ => False := by
  unfold checkNativeTailTrie checkNativeTailFast; dsimp only
  rw [ht1, hcv, hp, hct, hso]
  by_cases h1 : (qf.p.large && !qf.p.resSort.isNeverZero && decide (2 ≤ qf.p.ctors.length)) = true
  · rw [ite_eq_left h1, ite_eq_left h1]; trivial
  · rw [ite_eq_right h1, ite_eq_right h1]
    cases openPisAtFvarsFO (qf.p.nP + qf.p.nIdx) qf.cvTa.type 0 with
    | none => trivial
    | some tq =>
      dsimp only
      cases checkStructFieldSortsIFast (mkTrieOfEnv qf.env₁) true false qf.p.resSort qf.p.nP
          (tq.1.drop qf.p.nP) [] natOps qf.p.nIdx with
      | error _ => trivial
      | ok _ =>
        dsimp only
        by_cases h2 : (!nativeFieldsOkIdx (mkTrieOfEnv env) qf.p.cvT.name qf.p.cvT.levelParams qf.p.nP qf.p.nIdx qf.ctorsA qf.p.kinds) = true
        · rw [ite_eq_left h2, ite_eq_left h2]; trivial
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : (!nativeRulesOkFast qf.p.cvR.name (levelParamsToLevels qf.p.cvR.levelParams) .never
              qf.p.nP qf.p.ctors.length qf.ctorsA qf.p.kinds qf.p.rhss qf.p.cvR.type) = true
          · rw [ite_eq_left h3, ite_eq_left h3]; trivial
          · rw [ite_eq_right h3, ite_eq_right h3]
            have hov := overlaySumCtors_eq qf.p.nP qf.ctorsA env [qt.indCi]
            dsimp only [List.singleton_append] at hov
            rw [← henv1] at hov
            rcases hovR : overlaySumCtors qf.p.nP qf.ctorsA (mkTrieOfEnv qf.env₁) [qt.indCi] with ⟨trie₂, added₂⟩
            rw [hovR] at hov; dsimp only at hov ⊢
            rw [hov.1, checkNativeRecTrie_eq]
            cases checkNativeRecFast (consSumCtors qf.p.nP qf.ctorsA qf.env₁) qf.p qf.cvTa qf.ctorsA natOps with
            | error _ => trivial
            | ok rr =>
              dsimp only
              by_cases h4 : (!allRecRulePlain rr.1.type qf.p.majorIdx qf.p.rulePrefix qf.p.nP qf.ctorsA) = true
              · rw [ite_eq_left h4, ite_eq_left h4]; trivial
              · rw [ite_eq_right h4, ite_eq_right h4]
                let recCi : ConstantInfo md := .recInfo rr.1 qf.p.majorIdx qf.p.rulePrefix
                  (sumRulesIdx (mkTrieOfEnv (consSumCtors qf.p.nP qf.ctorsA qf.env₁)) rr.1.name
                    qf.p.nP qf.p.majorIdx qf.p.rulePrefix rr.1.type qf.ctorsA rr.2)
                have htab := checkNativeTableTrie_eq env (recCi :: added₂) qf.p qf.ctorsA qf.sortss
                have hcsEq : (⟨recCi :: (consSumCtors qf.p.nP qf.ctorsA qf.env₁).consts⟩ : Env md) =
                    ⟨(recCi :: added₂) ++ env.consts⟩ := by
                  rw [← hov.2]; rfl
                have htrEq : (mkTrieOfEnv (consSumCtors qf.p.nP qf.ctorsA qf.env₁)).overlay recCi =
                    mkTrieOfEnv ⟨(recCi :: added₂) ++ env.consts⟩ := by
                  rw [← hov.2]; rfl
                rw [hcsEq, htrEq]; exact htab

theorem checkNativeWithTrie_sound {md : Mode} {env : Env md} {p₀ : NativeParts md}
    {natOps : Bool} {added : List (ConstantInfo md)}
    (h : checkNativeWithTrie (mkTrieOfEnv env) p₀ natOps = .ok added) :
    checkNativeFast env p₀ natOps = .ok ⟨added ++ env.consts⟩ := by
  unfold checkNativeWithTrie at h
  unfold checkNativeFast
  by_cases hnd : (!keysNodupFO (mapCtorNames p₀.ctors)) = true
  · rw [ite_eq_left hnd] at h; exact nomatch h
  · rw [ite_eq_right hnd] at h; rw [ite_eq_right hnd]
    have hp1 := checkNativePassTrie_eq env p₀ (nativeRawRecFO p₀) natOps
    cases h1 : checkNativePassTrie (mkTrieOfEnv env) p₀ (nativeRawRecFO p₀) natOps with
    | error _ => simp only [h1] at h; exact nomatch h
    | ok r1 =>
      cases h2 : checkNativePassFast env p₀ (nativeRawRecFO p₀) natOps with
      | error _ => simp only [h1, h2] at hp1
      | ok r2 =>
        simp only [h1, h2] at hp1 h ⊢
        obtain ⟨ht1, henv1, hcv, hp, hct, hso, hsetEq⟩ := hp1
        rw [hsetEq] at h
        by_cases hset : r2.2 = true
        · rw [ite_eq_left hset] at h; rw [ite_eq_left hset]
          have htl := checkNativeTailTrie_eq env r1.1 r2.1 natOps ht1 henv1 hcv hp hct hso
          rw [h] at htl
          cases htf : checkNativeTailFast env r2.1 natOps with
          | error _ => rw [htf] at htl; exact False.elim htl
          | ok e' => rw [htf] at htl; rw [htl]
        · rw [ite_eq_right hset] at h; rw [ite_eq_right hset]
          rw [hp] at h
          have hp2 := checkNativePassTrie_eq env p₀ (nativeIsRecFO r2.1.p.kinds) natOps
          cases h3 : checkNativePassTrie (mkTrieOfEnv env) p₀ (nativeIsRecFO r2.1.p.kinds) natOps with
          | error _ => simp only [h3] at h; exact nomatch h
          | ok r3 =>
            cases h4 : checkNativePassFast env p₀ (nativeIsRecFO r2.1.p.kinds) natOps with
            | error _ => simp only [h3, h4] at hp2
            | ok r4 =>
              simp only [h3, h4] at hp2 h ⊢
              obtain ⟨ht1', henv1', hcv', hp', hct', hso', hsetEq'⟩ := hp2
              rw [hsetEq'] at h
              by_cases hset' : r4.2 = true
              · rw [ite_eq_left hset'] at h; rw [ite_eq_left hset']
                have htl := checkNativeTailTrie_eq env r3.1 r4.1 natOps ht1' henv1' hcv' hp' hct' hso'
                rw [h] at htl
                cases htf : checkNativeTailFast env r4.1 natOps with
                | error _ => rw [htf] at htl; exact False.elim htl
                | ok e' => rw [htf] at htl; rw [htl]
              · rw [ite_eq_right hset'] at h; exact nomatch h

private theorem checkIndMembersTrie_eq {md : Mode} (blockNames : List (Key md)) (caps : IndCaps md)
    (natOps : Bool) (env : Env md) :
    ∀ (cis added : List (ConstantInfo md)),
      match checkIndMembersTrie blockNames caps natOps (mkTrieOfEnv ⟨added ++ env.consts⟩) added cis,
            checkIndMembersFast blockNames caps natOps ⟨added ++ env.consts⟩ cis with
      | .ok (t', added'), .ok env' => t' = mkTrieOfEnv env' ∧ env' = ⟨added' ++ env.consts⟩
      | .error _, .error _ => True
      | _, _ => False
  | [], added => ⟨rfl, rfl⟩
  | ci :: rest, added => by
    unfold checkIndMembersTrie checkIndMembersFast checkIndMemberTrie checkIndMemberFast
    cases checkMemberValFast blockNames (mkTrieOfEnv ⟨added ++ env.consts⟩) ci.toConstantVal natOps with
    | error _ => trivial
    | ok cvA =>
      dsimp only
      cases ci with
      | indInfo _ _ =>
        exact checkIndMembersTrie_eq blockNames caps natOps env rest (.indInfo cvA caps :: added)
      | ctorInfo _ nP nF =>
        exact checkIndMembersTrie_eq blockNames caps natOps env rest (.ctorInfo cvA nP nF :: added)
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | recInfo _ _ _ _ | projInfo _ => trivial

private theorem provisionRecsTrie_eq {md : Mode} (blockNames : List (Key md)) (natOps : Bool) :
    ∀ (recs : List (ConstantInfo md)) (env : Env md),
      match provisionRecsTrie blockNames natOps (mkTrieOfEnv env) recs,
            provisionRecsFast blockNames natOps env recs with
      | .ok (tSelf, chk1), .ok (eSelf, chk2) => tSelf = mkTrieOfEnv eSelf ∧ chk1 = chk2
      | .error _, .error _ => True
      | _, _ => False
  | [], env => ⟨rfl, rfl⟩
  | ci :: rest, env => by
    unfold provisionRecsTrie provisionRecsFast
    cases ci with
    | recInfo _ mI rP rules =>
      cases checkMemberValFast blockNames (mkTrieOfEnv env) _ natOps with
      | error _ => trivial
      | ok cvA =>
        dsimp only
        have hih := provisionRecsTrie_eq blockNames natOps rest ⟨.recInfo cvA mI rP [] :: env.consts⟩
        have htr : mkTrieOfEnv ⟨.recInfo cvA mI rP [] :: env.consts⟩ =
            (mkTrieOfEnv env).overlay (.recInfo cvA mI rP []) := rfl
        rw [htr] at hih
        cases h1 : provisionRecsTrie blockNames natOps ((mkTrieOfEnv env).overlay (.recInfo cvA mI rP [])) rest with
        | error _ =>
          cases h2 : provisionRecsFast blockNames natOps ⟨.recInfo cvA mI rP [] :: env.consts⟩ rest with
          | error _ => trivial
          | ok _ => simp only [h1, h2] at hih
        | ok _ =>
          cases h2 : provisionRecsFast blockNames natOps ⟨.recInfo cvA mI rP [] :: env.consts⟩ rest with
          | error _ => simp only [h1, h2] at hih
          | ok _ => simp only [h1, h2] at hih ⊢; obtain ⟨ht, hc⟩ := hih; exact ⟨ht, congrArg _ hc⟩
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ => trivial

private theorem installModeledRecsTrie_eq {md : Mode} (trie₂ trieSelf : FinalTrie md)
    (blockNames : List (Key md)) (natOps : Bool) (env : Env md) :
    ∀ (chk : List (ConstantVal md × Nat × Nat × List (RecRule md))) (added : List (ConstantInfo md)),
      match installModeledRecsTrie trie₂ trieSelf blockNames natOps added chk,
            installModeledRecsFast trie₂ trieSelf blockNames natOps ⟨added ++ env.consts⟩ chk with
      | .ok added', .ok env' => env' = ⟨added' ++ env.consts⟩
      | .error _, .error _ => True
      | _, _ => False
  | [], added => rfl
  | c :: rest, added => by
    unfold installModeledRecsTrie installModeledRecsFast
    cases checkIotaRulesFast trie₂ trieSelf blockNames c.1.name c.1.levelParams c.1.type
        c.2.1 c.2.2.1 natOps 0 c.2.2.2 with
    | error _ => trivial
    | ok rules' =>
      dsimp only
      exact installModeledRecsTrie_eq trie₂ trieSelf blockNames natOps env rest
        (.recInfo c.1 c.2.1 c.2.2.1 rules' :: added)

theorem checkModeledWithTrie_sound {md : Mode} {env : Env md} {block : List (ConstantInfo md)}
    {natOps : Bool} {added : List (ConstantInfo md)}
    (h : checkModeledWithTrie (mkTrieOfEnv env) block natOps = .ok added) :
    checkModeledFO env block natOps = .ok ⟨added ++ env.consts⟩ := by
  unfold checkModeledWithTrie at h
  unfold checkModeledFO checkIndRecsFast
  by_cases hrf : (!recsFormSuffixFO block) = true
  · rw [ite_eq_left hrf] at h; exact nomatch h
  · rw [ite_eq_right hrf] at h; rw [ite_eq_right hrf]
    have hm := checkIndMembersTrie_eq (mapConstNames block) {} natOps env (filterNonRecs block) []
    dsimp only [List.nil_append] at hm
    cases h1 : checkIndMembersTrie (mapConstNames block) {} natOps (mkTrieOfEnv env) [] (filterNonRecs block) with
    | error _ => simp only [h1] at h; exact nomatch h
    | ok m1 =>
      cases h2 : checkIndMembersFast (mapConstNames block) {} natOps env (filterNonRecs block) with
      | error _ => simp only [h1, h2] at hm
      | ok e2 =>
        simp only [h1, h2] at hm h ⊢
        obtain ⟨ht2, henv2⟩ := hm
        cases hrecs : filterRecs block with
        | nil =>
          simp only [hrecs] at h ⊢
          obtain rfl := SilentM.ok.inj h; rw [henv2]
        | cons r rs =>
          simp only [hrecs, ht2] at h ⊢
          by_cases heq : (!optIsEqAFO (indexedFind? (mkTrieOfEnv e2) 0 eqName)) = true
          · rw [ite_eq_left heq] at h; exact nomatch h
          · rw [ite_eq_right heq] at h; rw [ite_eq_right heq]
            have hp := provisionRecsTrie_eq (mapConstNames block) natOps (r :: rs) e2
            cases h3 : provisionRecsTrie (mapConstNames block) natOps (mkTrieOfEnv e2) (r :: rs) with
            | error _ => simp only [h3] at h; exact nomatch h
            | ok p1 =>
              cases h4 : provisionRecsFast (mapConstNames block) natOps e2 (r :: rs) with
              | error _ => simp only [h3, h4] at hp
              | ok p2 =>
                simp only [h3, h4] at hp h ⊢
                obtain ⟨htS, hchkEq⟩ := hp
                rw [htS, hchkEq] at h
                have hi := installModeledRecsTrie_eq (mkTrieOfEnv e2) (mkTrieOfEnv p2.1)
                  (mapConstNames block) natOps env p2.2 m1.2
                rw [← henv2] at hi
                rw [h] at hi
                cases h5 : installModeledRecsFast (mkTrieOfEnv e2) (mkTrieOfEnv p2.1)
                    (mapConstNames block) natOps e2 p2.2 with
                | error _ => rw [h5] at hi; exact False.elim hi
                | ok envOut => rw [h5] at hi; rw [hi]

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

private theorem overlaySumCtors_shape {md : Mode} {nP : Nat} :
    ∀ {ctorsA : List (ConstantVal md × Nat)} {trie : FinalTrie md} {added : List (ConstantInfo md)},
      (∀ c ∈ ctorsA, c.1.name.isProjFnShape = false) →
      (∀ ci ∈ added, ci.name.isProjFnShape = false) →
      ∀ ci ∈ (overlaySumCtors nP ctorsA trie added).2, ci.name.isProjFnShape = false
  | [], _, _, _, hadd, ci, hci => hadd ci hci
  | c :: cs, trie, added, hct, hadd, ci, hci =>
    overlaySumCtors_shape (fun x hx => hct x (List.mem_cons_of_mem c hx))
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxa
        · exact hct c List.mem_cons_self
        · exact hadd x hxa) ci hci

private theorem checkNativePassTrie_shape {md : Mode} {trie : FinalTrie md} {p₀ : NativeParts md}
    {isRec natOps : Bool} {q : NativeTriePass md} {s : Bool}
    (h : checkNativePassTrie trie p₀ isRec natOps = .ok (q, s)) :
    q.indCi.name.isProjFnShape = false ∧ ∀ c ∈ q.ctorsA, c.1.name.isProjFnShape = false := by
  unfold checkNativePassTrie at h
  cases hind : checkSumIndTrie trie p₀.toInductiveShape isRec natOps with
  | error _ => simp only [hind] at h; exact nomatch h
  | ok r1 =>
    obtain ⟨t1, indCi, cvTa, p1⟩ := r1
    simp only [hind] at h
    have hindNp : indCi.name.isProjFnShape = false := by
      unfold checkSumIndTrie at hind
      cases hcc : checkConstantValFast trie p₀.toInductiveShape.cvT natOps with
      | error _ => simp only [hcc] at hind; exact nomatch hind
      | ok cvTa0 =>
        simp only [hcc] at hind
        obtain ⟨hn, hnp⟩ := checkConstantValFast_not_projFnShape hcc
        cases htel : checkSumTeleFast trie p₀.toInductiveShape.cvT
            (p₀.toInductiveShape.nP + p₀.toInductiveShape.nIdx) cvTa0 natOps with
        | error _ => simp only [htel] at hind; exact nomatch hind
        | ok rt =>
          simp only [htel] at hind
          have hcvn : rt.1.name = p₀.toInductiveShape.cvT.name := by
            have hfb : ∀ {out : ConstantVal md × Level},
                checkSumTeleFallbackFast trie p₀.toInductiveShape.cvT
                  (p₀.toInductiveShape.nP + p₀.toInductiveShape.nIdx) cvTa0 natOps = .ok out →
                out.1.name = p₀.toInductiveShape.cvT.name := by
              intro out hfb
              unfold checkSumTeleFallbackFast at hfb
              cases hw : whnfTelescopeFast trie natOps 0
                  (p₀.toInductiveShape.nP + p₀.toInductiveShape.nIdx) cvTa0.type with
              | error _ => simp only [hw] at hfb; exact nomatch hfb
              | ok r =>
                simp only [hw] at hfb
                cases hc2 : checkConstantValFast trie
                    { p₀.toInductiveShape.cvT with type := closeTelescope r.1 0 (.sort r.2) } natOps with
                | error _ => simp only [hc2] at hfb; exact nomatch hfb
                | ok cvTa =>
                  simp only [hc2] at hfb
                  have heq : cvTa = out.1 := congrArg Prod.fst (SilentM.ok.inj hfb)
                  rw [← heq]; exact (checkConstantValFast_not_projFnShape hc2).1
            unfold checkSumTeleFast at htel
            cases hst : stripPisFO (p₀.toInductiveShape.nP + p₀.toInductiveShape.nIdx) cvTa0.type with
            | none => simp only [hst] at htel; exact hfb htel
            | some sp =>
              simp only [hst] at htel
              cases h2 : sp.2 with
              | sort _ =>
                simp only [h2] at htel
                have heq : cvTa0 = rt.1 := congrArg Prod.fst (SilentM.ok.inj htel)
                rw [← heq]; exact hn
              | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
              | letE _ _ _ _ | lit _ | proj _ _ _ =>
                simp only [h2] at htel; exact hfb htel
          cases hsp : stripPisFO (p₀.toInductiveShape.nP + p₀.toInductiveShape.nIdx) rt.1.type with
          | none => simp only [hsp] at hind; exact nomatch hind
          | some _ =>
            simp only [hsp] at hind
            split at hind
            · have hinj := SilentM.ok.inj hind
              have hciEq : ConstantInfo.indInfo rt.1 (nativeCapsAtFO (inductiveShapeWithSortFO p₀.toInductiveShape rt.2) isRec) = indCi :=
                congrArg (fun x => x.2.1) hinj
              rw [← hciEq]; show rt.1.name.isProjFnShape = false; rw [hcvn]; exact hnp
            · exact nomatch hind
    cases hct : checkSumCtorsFast t1 t1 (p₀.complete p1).cvT.name (p₀.complete p1).cvT.levelParams
        (p₀.complete p1).nP (p₀.complete p1).nIdx (p₀.complete p1).resSort (p₀.complete p1).isProp
        (p₀.complete p1).large cvTa natOps (p₀.complete p1).ctors with
    | error _ => simp only [hct] at h; exact nomatch h
    | ok r2 =>
      simp only [hct] at h
      cases hfk : classifyFixKindsFast (p₀.complete p1).cvT.name (p₀.complete p1).cvT.levelParams
          (p₀.complete p1).nP (p₀.complete p1).nIdx r2.1 with
      | error _ => simp only [hfk] at h; exact nomatch h
      | ok kinds =>
        simp only [hfk] at h
        obtain ⟨rfl, _⟩ := Prod.mk.inj (SilentM.ok.inj h)
        exact ⟨hindNp, checkSumCtorsFast_not_projFnShape hct⟩

private theorem checkNativeTableTrie_shape {md : Mode} {trie : FinalTrie md}
    {p : NativeParts md} {ctorsA : List (ConstantVal md × Nat)}
    {sortss : List (List Level)} {added out : List (ConstantInfo md)}
    (hadd : ∀ ci ∈ added, ci.name.isProjFnShape = false)
    (h : checkNativeTableTrie trie p ctorsA sortss added = .ok out) :
    ∀ ci ∈ out, ci.name.isProjFnShape = false ∨ ∃ tbl, ci = .projInfo tbl := by
  unfold checkNativeTableTrie at h
  cases ctorsA with
  | nil => obtain rfl := SilentM.ok.inj h; exact fun ci hci => Or.inl (hadd ci hci)
  | cons cA cs =>
    cases cs with
    | cons _ _ => obtain rfl := SilentM.ok.inj h; exact fun ci hci => Or.inl (hadd ci hci)
    | nil =>
      cases sortss with
      | nil => obtain rfl := SilentM.ok.inj h; exact fun ci hci => Or.inl (hadd ci hci)
      | cons s ss =>
        cases ss with
        | cons _ _ => obtain rfl := SilentM.ok.inj h; exact fun ci hci => Or.inl (hadd ci hci)
        | nil =>
          dsimp only at h
          by_cases hni : Nat.beq p.nIdx 0 = true
          · rw [ite_eq_left hni] at h
            unfold checkStructProjTableTrie at h
            cases hpb : structProjBodiesFO p.cvT.name p.nP cA.2 cA.1.type with
            | none => simp only [hpb] at h; exact nomatch h
            | some bodies =>
              simp only [hpb] at h
              split at h; · exact nomatch h
              split at h; · exact nomatch h
              split at h; · exact nomatch h
              obtain rfl := SilentM.ok.inj h
              intro ci hci
              rcases List.mem_cons.mp hci with rfl | hrest
              · exact Or.inr ⟨_, rfl⟩
              · exact Or.inl (hadd ci hrest)
          · rw [ite_eq_right hni] at h
            obtain rfl := SilentM.ok.inj h; exact fun ci hci => Or.inl (hadd ci hci)

private theorem checkNativeTailTrie_shape {md : Mode} {trie : FinalTrie md} {q : NativeTriePass md}
    {natOps : Bool} {added : List (ConstantInfo md)}
    (hi : q.indCi.name.isProjFnShape = false) (hc : ∀ c ∈ q.ctorsA, c.1.name.isProjFnShape = false)
    (h : checkNativeTailTrie trie q natOps = .ok added) :
    ∀ ci ∈ added, ci.name.isProjFnShape = false ∨ ∃ tbl, ci = .projInfo tbl := by
  unfold checkNativeTailTrie at h; dsimp only at h
  split at h; · exact nomatch h
  cases hop : openPisAtFvarsFO (q.p.nP + q.p.nIdx) q.cvTa.type 0 with
  | none => simp only [hop] at h; exact nomatch h
  | some tq =>
    simp only [hop] at h
    cases hfs : checkStructFieldSortsIFast q.trie₁ true false q.p.resSort q.p.nP
        (tq.1.drop q.p.nP) [] natOps q.p.nIdx with
    | error _ => simp only [hfs] at h; exact nomatch h
    | ok _ =>
      simp only [hfs] at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      cases hrec : checkNativeRecTrie (overlaySumCtors q.p.nP q.ctorsA q.trie₁ [q.indCi]).1
          q.p q.cvTa q.ctorsA natOps with
      | error _ => simp only [hrec] at h; exact nomatch h
      | ok r =>
        simp only [hrec] at h
        have hrecNp : r.1.name.isProjFnShape = false := by
          unfold checkNativeRecTrie at hrec
          split at hrec
          · split at hrec
            · cases hcc : checkConstantValFast (overlaySumCtors q.p.nP q.ctorsA q.trie₁ [q.indCi]).1
                  q.p.cvR natOps with
              | error _ => simp only [hcc] at hrec; exact nomatch hrec
              | ok cvRi =>
                simp only [hcc] at hrec
                obtain ⟨_, hnp⟩ := checkConstantValFast_not_projFnShape hcc
                cases hst : structRecTyRFast q.p.cvT.name q.p.cvT.levelParams q.p.elim q.p.large
                    q.p.nP q.p.nIdx q.cvTa.type (nativeCtors4FO q.ctorsA q.p.kinds) with
                | none => simp only [hst] at hrec; exact nomatch hrec
                | some recTy =>
                  simp only [hst] at hrec
                  split at hrec
                  · cases hinf : inferFinal fastCheckFuel
                        (mkFinalEnvAt0With natOps (overlaySumCtors q.p.nP q.ctorsA q.trie₁ [q.indCi]).1) 0 recTy with
                    | error _ => simp only [hinf] at hrec; exact nomatch hrec
                    | ok sty =>
                      simp only [hinf] at hrec
                      cases hso : ensureSortFinal fastCheckFuel
                          (mkFinalEnvAt0With natOps (overlaySumCtors q.p.nP q.ctorsA q.trie₁ [q.indCi]).1) 0 sty with
                      | error _ => simp only [hso] at hrec; exact nomatch hrec
                      | ok _ =>
                        simp only [hso] at hrec
                        cases hde : isDefEqFinal fastCheckFuel
                            (mkFinalEnvAt0With natOps (overlaySumCtors q.p.nP q.ctorsA q.trie₁ [q.indCi]).1)
                            0 cvRi.type recTy with
                        | error _ => simp only [hde] at hrec; exact nomatch hrec
                        | ok b =>
                          simp only [hde] at hrec
                          cases b with
                          | false => exact nomatch hrec
                          | true =>
                            simp only [↓reduceIte] at hrec
                            split at hrec
                            · exact nomatch hrec
                            · have hinj := SilentM.ok.inj hrec
                              have heq : (ConstantVal.mk q.p.cvR.name q.p.cvR.levelParams recTy) = r.1 :=
                                congrArg Prod.fst hinj
                              rw [← heq]; exact hnp
                  · exact nomatch hrec
            · exact nomatch hrec
          · exact nomatch hrec
        split at h; · exact nomatch h
        have hbase : ∀ ci ∈ (ConstantInfo.recInfo r.1 q.p.majorIdx q.p.rulePrefix
            (sumRulesIdx (overlaySumCtors q.p.nP q.ctorsA q.trie₁ [q.indCi]).1
              r.1.name q.p.nP q.p.majorIdx q.p.rulePrefix r.1.type q.ctorsA r.2) ::
            (overlaySumCtors q.p.nP q.ctorsA q.trie₁ [q.indCi]).2),
            ci.name.isProjFnShape = false := by
          intro ci hci
          rcases List.mem_cons.mp hci with rfl | hrest
          · exact hrecNp
          · exact overlaySumCtors_shape hc (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h0; exact hi; exact nomatch h0) ci hrest
        exact checkNativeTableTrie_shape hbase h

private theorem checkNativeWithTrie_added_shape {md : Mode} {trie : FinalTrie md}
    {p₀ : NativeParts md} {natOps : Bool} {added : List (ConstantInfo md)}
    (h : checkNativeWithTrie trie p₀ natOps = .ok added) :
    ∀ ci ∈ added, ci.name.isProjFnShape = false ∨ ∃ tbl, ci = .projInfo tbl := by
  unfold checkNativeWithTrie at h
  split at h; · exact nomatch h
  cases hp1 : checkNativePassTrie trie p₀ (nativeRawRecFO p₀) natOps with
  | error _ => simp only [hp1] at h; exact nomatch h
  | ok r1 =>
    simp only [hp1] at h
    obtain ⟨hi1, hc1⟩ := checkNativePassTrie_shape hp1
    split at h
    · exact checkNativeTailTrie_shape hi1 hc1 h
    · cases hp2 : checkNativePassTrie trie p₀ (nativeIsRecFO r1.1.p.kinds) natOps with
      | error _ => simp only [hp2] at h; exact nomatch h
      | ok r2 =>
        simp only [hp2] at h
        obtain ⟨hi2, hc2⟩ := checkNativePassTrie_shape hp2
        split at h
        · exact checkNativeTailTrie_shape hi2 hc2 h
        · exact nomatch h

private theorem checkIndMembersTrie_shape {md : Mode} {bn : List (Key md)} {caps : IndCaps md}
    {natOps : Bool} :
    ∀ {trie trie' : FinalTrie md} {added added' cis : List (ConstantInfo md)},
      (∀ ci ∈ added, ci.name.isProjFnShape = false) →
      checkIndMembersTrie bn caps natOps trie added cis = .ok (trie', added') →
      ∀ ci ∈ added', ci.name.isProjFnShape = false
  | _, _, _, _, [], hadd, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h); exact hadd
  | trie, trie', added, added', ci :: rest, hadd, h => by
    unfold checkIndMembersTrie checkIndMemberTrie at h
    cases hcm : checkMemberValFast bn trie ci.toConstantVal natOps with
    | error _ => simp only [hcm] at h; exact nomatch h
    | ok cvA =>
      simp only [hcm] at h
      obtain ⟨hn, hnp⟩ := checkMemberValFast_not_projFnShape hcm
      cases ci with
      | indInfo _ _ =>
        exact checkIndMembersTrie_shape (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hr
          · show cvA.name.isProjFnShape = false; rw [hn]; exact hnp
          · exact hadd x hr) h
      | ctorInfo _ _ _ =>
        exact checkIndMembersTrie_shape (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hr
          · show cvA.name.isProjFnShape = false; rw [hn]; exact hnp
          · exact hadd x hr) h
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
        exact nomatch h

private theorem provisionRecsTrie_shape {md : Mode} {bn : List (Key md)} {natOps : Bool} :
    ∀ {trie trieSelf : FinalTrie md} {recs : List (ConstantInfo md)}
      {chk : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      provisionRecsTrie bn natOps trie recs = .ok (trieSelf, chk) →
      ∀ c ∈ chk, c.1.name.isProjFnShape = false
  | _, _, [], _, h, _, hm => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h); exact nomatch hm
  | trie, trieSelf, ci :: rest, chk, h, x, hx => by
    unfold provisionRecsTrie at h
    cases ci with
    | recInfo cv mI rP rules =>
      dsimp only [ConstantInfo.toConstantVal] at h
      cases hcm : checkMemberValFast bn trie cv natOps with
      | error _ => simp only [hcm] at h; exact nomatch h
      | ok cvA =>
        simp only [hcm] at h
        obtain ⟨hn, hnp⟩ := checkMemberValFast_not_projFnShape hcm
        cases hrest : provisionRecsTrie bn natOps (trie.overlay (.recInfo cvA mI rP [])) rest with
        | error _ => simp only [hrest] at h; exact nomatch h
        | ok r =>
          simp only [hrest] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact hn ▸ hnp
          · exact provisionRecsTrie_shape hrest x hxr
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ =>
      exact nomatch h

private theorem installModeledRecsTrie_shape {md : Mode} {t2 tS : FinalTrie md}
    {bn : List (Key md)} {natOps : Bool} :
    ∀ {added added' : List (ConstantInfo md)}
      {chk : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      (∀ ci ∈ added, ci.name.isProjFnShape = false) →
      (∀ c ∈ chk, c.1.name.isProjFnShape = false) →
      installModeledRecsTrie t2 tS bn natOps added chk = .ok added' →
      ∀ ci ∈ added', ci.name.isProjFnShape = false
  | _, _, [], hadd, _, h => by obtain rfl := SilentM.ok.inj h; exact hadd
  | added, added', c :: rest, hadd, hchk, h => by
    unfold installModeledRecsTrie at h
    cases hio : checkIotaRulesFast t2 tS bn c.1.name c.1.levelParams c.1.type c.2.1 c.2.2.1 natOps 0 c.2.2.2 with
    | error _ => simp only [hio] at h; exact nomatch h
    | ok rules' =>
      simp only [hio] at h
      exact installModeledRecsTrie_shape
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hr; exact hchk c List.mem_cons_self; exact hadd x hr)
        (fun x hx => hchk x (List.mem_cons_of_mem c hx)) h

private theorem checkModeledWithTrie_added_shape {md : Mode} {trie : FinalTrie md}
    {block added : List (ConstantInfo md)} {natOps : Bool}
    (h : checkModeledWithTrie trie block natOps = .ok added) :
    ∀ ci ∈ added, ci.name.isProjFnShape = false := by
  unfold checkModeledWithTrie at h; dsimp only at h
  split at h; · exact nomatch h
  cases hm : checkIndMembersTrie (mapConstNames block) {} natOps trie [] (filterNonRecs block) with
  | error _ => simp only [hm] at h; exact nomatch h
  | ok r1 =>
    simp only [hm] at h
    have h1 := checkIndMembersTrie_shape (fun _ h0 => False.elim (List.not_mem_nil h0)) hm
    cases hrecs : filterRecs block with
    | nil => simp only [hrecs] at h; obtain rfl := SilentM.ok.inj h; exact h1
    | cons r rs =>
      simp only [hrecs] at h
      split at h; · exact nomatch h
      cases hp : provisionRecsTrie (mapConstNames block) natOps r1.1 (r :: rs) with
      | error _ => simp only [hp] at h; exact nomatch h
      | ok r2 =>
        simp only [hp] at h
        exact installModeledRecsTrie_shape h1 (provisionRecsTrie_shape hp) h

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
    (hsh : ∀ ci ∈ added, ci.name.isProjFnShape = false ∨ ∃ tbl, ci = .projInfo tbl)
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
      rcases hsh ci hciMem with hnp | ⟨tbl, rfl⟩
      · rw [← hkn] at hnp; exact nomatch hnp
      · have hTeq : tbl.structName = T := projTableName_inj hkn.symm
        have hnone := hAddedNoBackAux_spec hnb (.projInfo tbl) hciMem
        dsimp only [hAddedNoBackAuxOne] at hnone
        rw [hTeq] at hnone
        cases h0 : ctx.indexedFind? limit T with
        | none => rw [h0] at hT; exact nomatch hT
        | some _ => rw [h0] at hnone; exact nomatch hnone
    · omega
  · have hle' := hpf i p hp
    by_cases hgt : limit < p.1.toNat
    · obtain ⟨ci, hciMem, hkn, _⟩ := hmem (projFnName T i) p hp hgt hle'
      rcases hsh ci hciMem with hnp | ⟨tbl, rfl⟩
      · rw [← hkn] at hnp; exact nomatch hnp
      · exact nomatch hkn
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
  obtain ⟨hcrImp, hc0'⟩ := hConstsResolveAtC_sound hag htyW hc0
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
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc⟩
  unfold checkBasisDeclCached at h; dsimp only at h
  have hwrap : ∀ {r : SilentM md (Nat × Env md × FinalTrie md)},
      (∀ {l1 e1 t1}, r = .ok (l1, e1, t1) →
        limit ≤ l1 ∧ (HNoLateAux ctx l1 → HNoLateAux ctx limit)) →
      (match r with
        | .error _ => .error ()
        | .ok (l1, e1, t1) => .ok ⟨ctx.refreshCaps l1, l1, e1, t1, cache, lc, uc⟩ : SilentM md _) =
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
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc⟩
  unfold checkBasisDeclCached at h; dsimp only at h
  simp only [basisKindIsQuotFO_eq, hOptIsEqA_eq, optIsEqAFO_eq, hag.1 eqName] at h
  have hwrap : ∀ {r : SilentM md (Nat × Env md × FinalTrie md)},
      (∀ {l1 e1 t1}, r = .ok (l1, e1, t1) →
        limit ≤ l1 ∧ HEnvAgree ctx l1 e1 ∧ t1 = mkTrieOfEnv e1 ∧
        e1.consts = kind.declsA.reverse ++ env.consts ∧ DeclBasisRun env kind e1) →
      (match r with
        | .error _ => .error ()
        | .ok (l1, e1, t1) => .ok ⟨ctx.refreshCaps l1, l1, e1, t1, cache, lc, uc⟩ : SilentM md _) =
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
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc⟩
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
    {natStep : SilentM md (CheckCache md)} {cond : Bool}
    {divFn : CheckCache md → SilentM md (CheckCache md)} {st' : CachedCheckState md}
    (h : (match natStep with
      | .error _ => .error ()
      | .ok c5 =>
        if cond then
          match divFn c5 with
          | .ok c6 => .ok ⟨ctx2, limit2, env2, tr2, c6, lc2, uc2⟩
          | .error _ => .error ()
        else .ok ⟨ctx2, limit2, env2, tr2, c5, lc2, uc2⟩ : SilentM md (CachedCheckState md)) = .ok st') :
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

/-- Backward `HNoLateAux` preservation for a single Mode-1 `checkDeclCachedFinal` step. -/
theorem checkDeclCachedFinal_noLateAux {md : Mode} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {st st' : CachedCheckState md} {d : Declaration md}
    (hinv : FinalHEnvInv st.ctx)
    (h : checkDeclCachedFinal fuel pre ev st d = .ok st') :
    st'.ctx.roles = st.ctx.roles ∧ st'.ctx.table = st.ctx.table ∧
    st.limit ≤ st'.limit ∧
    (HNoLateAux st.ctx st'.limit → HNoLateAux st.ctx st.limit) := by
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc⟩
  dsimp only at hinv ⊢
  unfold checkDeclCachedFinal at h; dsimp only at h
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
    exact checkBasisDeclCached_noLateAux (st := ⟨ctx, limit, env, indTrie, cache.bumpIntern, lc, uc⟩) hinv h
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
      exact checkBasisDeclCached_noLateAux (st := ⟨ctx, limit, env, indTrie, cache0, lc0, uc⟩) hinv h
    | none =>
      simp only [hpin] at h
      by_cases hnp : indParamsOkFO nP block = true
      case neg => rw [ite_eq_right hnp] at h; exact nomatch h
      rw [ite_eq_left hnp] at h
      have hcont : ∀ (r : SilentM md (List (ConstantInfo md))),
          (∀ added, r = .ok added →
            ∀ ci ∈ added, ci.name.isProjFnShape = false ∨ ∃ tbl, ci = .projInfo tbl) →
          (match r with
            | .error _ => .error ()
            | .ok added =>
              if !hAddedNoBackAux ctx limit added then .error ()
              else
                match hSlotAdvanceRev? ctx limit added with
                | some limit' =>
                  if hAddedRecCtorsOk ctx limit' added then
                    .ok ⟨ctx.refreshCaps limit', limit', ⟨added ++ env.consts⟩,
                         overlayListChrono indTrie added.reverse, cache0, lc0, uc⟩
                  else .error ()
                | none => .error () : SilentM md (CachedCheckState md)) = .ok st' →
          st'.ctx.roles = ctx.roles ∧ st'.ctx.table = ctx.table ∧
          limit ≤ st'.limit ∧ (HNoLateAux ctx st'.limit → HNoLateAux ctx limit) := by
        intro r hr hm
        cases hrr : r with
        | error _ => simp only [hrr] at hm; exact nomatch hm
        | ok added =>
          simp only [hrr] at hm
          by_cases hnb : hAddedNoBackAux ctx limit added = true
          case neg => simp [hnb] at hm
          simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
          cases hsl : hSlotAdvanceRev? ctx limit added with
          | none => simp only [hsl] at hm; exact nomatch hm
          | some lim' =>
            simp only [hsl] at hm
            split at hm
            · obtain rfl := SilentM.ok.inj hm
              obtain ⟨hle, _⟩ := hSlotAdvanceRev?_mem hinv hsl
              exact ⟨FinalHEnv.refreshCaps_roles ctx lim', FinalHEnv.refreshCaps_table ctx lim',
                hle, HNoLateAux.step_added_shape hinv hsl hnb (hr added hrr)⟩
            · exact nomatch hm
      refine hcont _ (fun added hr => ?_) h
      cases hnp2 : nativeParts?FO nP block with
      | none =>
        simp only [hnp2] at hr
        exact fun ci hci => Or.inl (checkModeledWithTrie_added_shape hr ci hci)
      | some p =>
        simp only [hnp2] at hr
        split at hr
        · exact fun ci hci => Or.inl (checkModeledWithTrie_added_shape hr ci hci)
        · exact checkNativeWithTrie_added_shape hr
  | quotDecl k cv =>
    dsimp only at h
    split at h
    · cases k with
      | type => exact checkBasisDeclCached_noLateAux (st := ⟨ctx, limit, env, indTrie, cache.bumpIntern, lc, uc⟩) hinv h
      | ctor | lift | ind | sound =>
        obtain rfl := SilentM.ok.inj h; exact ⟨rfl, rfl, Nat.le_refl _, id⟩
    · exact nomatch h

/-- Backward `HNoLateAux` preservation across Mode-1 `checkDeclsCachedFinalBatch`. -/
theorem checkDeclsCachedFinalBatch_noLateAux {md : Mode} {fuel : Nat} {pre : Bool} {ev : Evidences md} :
    ∀ {ds : List (Declaration md)} {st st' : CachedCheckState md},
      FinalHEnvInv st.ctx →
      checkDeclsCachedFinalBatch fuel pre ev st ds = .ok st' →
      st'.ctx.roles = st.ctx.roles ∧ st'.ctx.table = st.ctx.table ∧
      st.limit ≤ st'.limit ∧
      (HNoLateAux st.ctx st'.limit → HNoLateAux st.ctx st.limit)
  | [], _, _, _, h => by
    obtain rfl := SilentM.ok.inj h; exact ⟨rfl, rfl, Nat.le_refl _, id⟩
  | d :: ds, st, st', hinv, h => by
    unfold checkDeclsCachedFinalBatch at h
    cases hd : checkDeclCachedFinal fuel pre ev st d with
    | error _ => simp only [hd] at h; exact nomatch h
    | ok st1 =>
      simp only [hd] at h
      obtain ⟨hr1, ht1, hle1, hnla1⟩ := checkDeclCachedFinal_noLateAux hinv hd
      have hinv1 : FinalHEnvInv st1.ctx := FinalHEnv.inv_of_eq hinv hr1 ht1
      obtain ⟨hr2, ht2, hle2, hnla2⟩ := checkDeclsCachedFinalBatch_noLateAux hinv1 h
      refine ⟨hr2.trans hr1, ht2.trans ht1, Nat.le_trans hle1 hle2, fun hn => ?_⟩
      exact hnla1 (HNoLateAux.of_eq (hnla2 (HNoLateAux.of_eq hn hr1 ht1)) hr1.symm ht1.symm)

private theorem map_pair_toExpr_hLiftExpr {md : Mode} :
    ∀ eqs : List (Expr md × Expr md),
      ((eqs.map fun p => (hLiftExpr p.1, hLiftExpr p.2)).map fun p => (p.1.toExpr, p.2.toExpr)) = eqs
  | [] => rfl
  | p :: rest => by
    simp only [List.map_cons, (hLiftExpr_spec p.1).2, (hLiftExpr_spec p.2).2,
      map_pair_toExpr_hLiftExpr rest]

/-- **Per-declaration step soundness for Mode-1 `checkDeclCachedFinal`**:
every accepted declaration against immortal read-only `st.ctx` (`FinalHEnv`) preserves all
invariants (`FinalHEnvInv`, `HEnvAgree`, `indTrie = mkTrieOfEnv env`, `FinalHCapsMatch`,
`RecCtorsResolved`, `lc.Sound`, `uc.Sound`, and `st'.cache.Ok st.env`, weakened to `st'.env`
in `CachedFinalRef` via `CheckCache.Ok.weaken`) and produces either an inert no-op or a
`Semantics.DeclRunJ J` step. -/
theorem checkDeclCachedFinal_step {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {st st' : CachedCheckState md} {d : Declaration md}
    (hinv : FinalHEnvInv st.ctx)
    (hag : HEnvAgree st.ctx st.limit st.env) (hnla : HNoLateAux st.ctx st.limit)
    (htrie : st.indTrie = mkTrieOfEnv st.env) (hcaps : FinalHCapsMatch st.ctx st.env)
    (hwf : EnvWF st.env) (hrc : RecCtorsResolved st.env)
    (hnop : st.ctx.natOps = true → NatOpGuardInv st.env)
    (hc : st.cache.Ok st.env) (hlc : st.lc.Sound) (huc : st.uc.Sound)
    (h : checkDeclCachedFinal fuel pre ev st d = .ok st') :
    st'.ctx.roles = st.ctx.roles ∧ st'.ctx.table = st.ctx.table ∧ st'.ctx.natOps = st.ctx.natOps ∧
    st.limit ≤ st'.limit ∧ HEnvAgree st.ctx st'.limit st'.env ∧
    st'.indTrie = mkTrieOfEnv st'.env ∧ FinalHCapsMatch st'.ctx st'.env ∧
    RecCtorsResolved st'.env ∧ st'.cache.Ok st.env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
    (st'.env = st.env ∨
     DeclRunJ J
       (fun b nP e₂ =>
         (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ J st.env p₀ e₂) ∨
         DeclIndRunJ J st.env b e₂)
       st.env d st'.env) := by
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc⟩
  dsimp only at hinv hag hnla htrie hcaps hwf hrc hnop hc hlc huc ⊢
  have hfa : FinalHEnvAgree env ctx := FinalHEnvAgree.of_caps hag hnla hcaps
  have hSC : StoreClosed env := StoreClosed.of_envWF hwf
  have hcB : cache.bumpIntern.Ok env := hc.bumpIntern
  unfold checkDeclCachedFinal at h; dsimp only at h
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
      obtain ⟨hcrImp, hc1a⟩ := hConstsResolveAtC_sound hag hvalW hc1i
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
                            indTrie.overlay (.defnInfo rcv.cv jv hint), c6, lc2, uc2⟩
                        | .error _ => .error ()
                      else .ok ⟨ctx.refreshCaps (limit + 1), limit + 1,
                          ⟨.defnInfo rcv.cv jv hint :: env.consts⟩,
                          indTrie.overlay (.defnInfo rcv.cv jv hint), c5, lc2, uc2⟩) :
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
          obtain ⟨hcrImp, hc3a⟩ := hConstsResolveAtC_sound hag hvalW hc3i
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
      obtain ⟨hcrImp, hc1a⟩ := hConstsResolveAtC_sound hag hvalW hc1i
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
      checkBasisDeclCached_sound (st := ⟨ctx, limit, env, indTrie, cache.bumpIntern, lc, uc⟩)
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
        checkBasisDeclCached_sound (st := ⟨ctx, limit, env, indTrie, cache0, lc0, uc⟩)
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
          ((∃ p₀, nativeParts? nP block = some p₀ ∧ DeclNativeRunJ J env p₀ ⟨added ++ env.consts⟩) ∨
            DeclIndRunJ J env block ⟨added ++ env.consts⟩) →
          ((if !hAddedNoBackAux ctx limit added then .error ()
            else
              match hSlotAdvanceRev? ctx limit added with
              | some limit' =>
                if hAddedRecCtorsOk ctx limit' added then
                  .ok ⟨ctx.refreshCaps limit', limit', ⟨added ++ env.consts⟩,
                       overlayListChrono (mkTrieOfEnv env) added.reverse, cache0, lc0, uc⟩
                else .error ()
              | none => .error ()) : SilentM md (CachedCheckState md)) = .ok st' →
          st'.ctx.roles = ctx.roles ∧ st'.ctx.table = ctx.table ∧ st'.ctx.natOps = ctx.natOps ∧
          limit ≤ st'.limit ∧ HEnvAgree ctx st'.limit st'.env ∧
          st'.indTrie = mkTrieOfEnv st'.env ∧ FinalHCapsMatch st'.ctx st'.env ∧
          RecCtorsResolved st'.env ∧ st'.cache.Ok env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
          (st'.env = env ∨
           DeclRunJ J
             (fun b nP e₂ =>
               (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ J env p₀ e₂) ∨
               DeclIndRunJ J env b e₂)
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
            | none =>
              (∃ p₀, nativeParts? nP block = some p₀ ∧ DeclNativeRunJ J env p₀ ⟨added ++ env.consts⟩) ∨
              DeclIndRunJ J env block ⟨added ++ env.consts⟩)
          rw [hpin]; exact hind
      rw [nativeParts?FO_eq, htrie] at h
      cases hnat : nativeParts? nP block with
      | some p =>
        simp only [hnat] at h
        by_cases hmod : (ctx.indexedFind? limit (auxKey p.cvT.name .model)).isSome = true
        · rw [ite_eq_left hmod] at h
          cases hres : checkModeledWithTrie (mkTrieOfEnv env) block ctx.natOps with
          | error _ => simp only [hres] at h; exact nomatch h
          | ok added =>
            simp only [hres] at h
            have hfast := checkModeledWithTrie_sound hres
            rw [checkModeledFO_eq_nat ctx.natOps] at hfast
            exact hfinish added
              (Or.inr (checkModeledFast_rulesJ (fastOpsPackNat_of_rulesPack ctx.natOps hJ fastCheckFuel false) hSC hfast)) h
        · rw [ite_eq_right hmod] at h
          cases hres : checkNativeWithTrie (mkTrieOfEnv env) p ctx.natOps with
          | error _ => simp only [hres] at h; exact nomatch h
          | ok added =>
            simp only [hres] at h
            have hfast := checkNativeWithTrie_sound hres
            rw [checkNativeFast_eq_nat ctx.natOps] at hfast
            exact hfinish added
              (Or.inl ⟨p, hnat, checkNative_fast_rulesJ (fastOpsPackNat_of_rulesPack ctx.natOps hJ fastCheckFuel false) hSC hfast⟩) h
      | none =>
        simp only [hnat] at h
        cases hres : checkModeledWithTrie (mkTrieOfEnv env) block ctx.natOps with
        | error _ => simp only [hres] at h; exact nomatch h
        | ok added =>
          simp only [hres] at h
          have hfast := checkModeledWithTrie_sound hres
          rw [checkModeledFO_eq_nat ctx.natOps] at hfast
          exact hfinish added
            (Or.inr (checkModeledFast_rulesJ (fastOpsPackNat_of_rulesPack ctx.natOps hJ fastCheckFuel false) hSC hfast)) h
  | quotDecl k cv =>
    dsimp only at h
    by_cases hqp : quotPinHit k cv = true
    case neg => rw [ite_eq_right hqp] at h; exact nomatch h
    rw [ite_eq_left hqp] at h
    cases k with
    | type =>
      obtain ⟨hr, ht, hno, hle, hag', htr', hcaps', hrc', hcE, hlcE, hucE, hbr⟩ :=
        checkBasisDeclCached_sound (st := ⟨ctx, limit, env, indTrie, cache.bumpIntern, lc, uc⟩)
          hinv hag htrie hcaps hrc h
      exact ⟨hr, ht, hno, hle, hag', htr', hcaps', hrc', hcE ▸ hcB, hlcE ▸ hlc, hucE ▸ huc, Or.inr hbr⟩
    | ctor | lift | ind | sound =>
      obtain rfl := SilentM.ok.inj h
      exact ⟨rfl, rfl, rfl, Nat.le_refl _, hag, htrie, hcaps, hrc, hcB, hlc, huc, Or.inl rfl⟩

/-! ## Section 5: Cached Native & Modeled Inductive Soundness (`checkNativeCached` / `checkModeledCached`) -/

/-! ### 5.1 Environment invariants (`NatOpGuardInv`, `EnvWF`) and `EnvExtAddProj` cache weakening -/

private theorem env_find?_cons_ne {md : Mode} {env : Env md} {c : ConstantInfo md} {k : Key md}
    (hne : k ≠ c.name) : (⟨c :: env.consts⟩ : Env md).find? k = env.find? k := by
  rw [Env.find?_cons, if_neg (Ne.symm hne)]

private theorem ne_projTableName_of_shape {md : Mode} {k : Key md}
    (h : k.isProjFnShape = false) (T : Key md) : k ≠ projTableName T := by
  intro hEq; rw [hEq] at h; exact nomatch h

private def cfRulesJ {md : Mode} : Judgements md where
  annot := fun _ d e e' => Rules.Annot d e e'
  infer := fun env d e t => Rules.Infer env .full d e t
  defeq := fun env d a b => Rules.DefEq env d a b
  sort := fun env d t u => Rules.Red env d t (.sort u)
  isZero := fun u => ∀ φ : LevelParam → Nat, Level.eval φ u = 0
  thmValue := fun _ v' => v'

private theorem cfRulesPack {md : Mode} : RulesPack (cfRulesJ (md := md)) where
  annot _ _ _ _ h := h
  infer _ _ _ _ h := h
  defeq _ _ _ _ h := h
  sort _ _ _ _ h := h
  isZero _ h := h
  thmValue _ _ := rfl

private theorem natOpGuard_ext_cf {md : Mode} {env env' : Env md} (hext : EnvExt env env')
    {c : Key md} (hg : natOpGuard env c = true) : natOpGuard env' c = true := by
  have hopt : ∀ (k : Key md) (p : Option (ConstantInfo md) → Bool),
      p none = false → p (env.find? k) = true → p (env'.find? k) = true := by
    intro k p hp hk
    cases hf : env.find? k with
    | none => rw [hf, hp] at hk; exact nomatch hk
    | some ci => rw [hext.find hf]; rw [hf] at hk; exact hk
  unfold natOpGuard at hg ⊢
  simp only [Bool.and_eq_true] at hg ⊢
  obtain ⟨⟨hnat, hdeps⟩, hbool⟩ := hg
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold natLitSupported at hnat ⊢
    simp only [Bool.and_eq_true] at hnat ⊢
    exact ⟨⟨hopt natName natIndOk rfl hnat.1.1, hopt natZeroName natZeroOk rfl hnat.1.2⟩,
      hopt natSuccName natSuccOk rfl hnat.2⟩
  · rw [List.all_eq_true] at hdeps ⊢
    intro n hn
    exact hopt n (fun o => match o with | some (.defnInfo cv _ _) => cv.levelParams.isEmpty | _ => false)
      rfl (hdeps n hn)
  · by_cases hbc : (c = natBeqName || c = natBleName || natDivModNames.contains c) = true
    · simp only [hbc, ↓reduceIte, Bool.and_eq_true] at hbool ⊢
      exact ⟨hopt boolTrueName (fun o => match o with | some ci => ci.toConstantVal.levelParams.isEmpty | none => false) rfl hbool.1,
        hopt boolFalseName (fun o => match o with | some ci => ci.toConstantVal.levelParams.isEmpty | none => false) rfl hbool.2⟩
    · simp only [hbc, ↓reduceIte] at hbool ⊢; rfl

theorem NatOpGuardInv.cons_nonDefn {md : Mode} {env : Env md} {ci : ConstantInfo md}
    (hnop : NatOpGuardInv env) (hext : EnvExt env ⟨ci :: env.consts⟩)
    (hnd : ∀ cv v h, ci ≠ .defnInfo cv v h) : NatOpGuardInv ⟨ci :: env.consts⟩ := by
  intro c hmem hst
  have hst0 : natOpStored env c = true := by
    unfold natOpStored at hst ⊢
    rw [Env.find?_cons] at hst
    by_cases heq : ci.name = c
    · rw [if_pos heq] at hst
      cases ci with
      | defnInfo cv v h => exact absurd rfl (hnd cv v h)
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
        exact nomatch hst
    · rw [if_neg heq] at hst; exact hst
  exact natOpGuard_ext_cf hext (hnop c hmem hst0)

private theorem envWF_cons_indInfo {md : Mode} {env : Env md} (hwf : EnvWF env)
    {cv : ConstantVal md} {caps : IndCaps md}
    (hfv : cv.type.hasFvar = false) (hlp : cv.type.allLevelParamsDefined cv.levelParams = true)
    (hcr : cv.type.constsResolve env = true) (hlb : cv.type.looseBVarsBounded 0 = true)
    (hcaps : IndCapsWF (.indInfo cv caps)) :
    EnvWF ⟨.indInfo cv caps :: env.consts⟩ :=
  EnvWF.cons hwf
    ⟨hfv, hlp, Expr.constsResolve_mono hcr, hlb,
      (fun _ _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h), (fun _ h => nomatch h), hcaps⟩

private theorem envWF_cons_ctorInfo {md : Mode} {env : Env md} (hwf : EnvWF env)
    {cv : ConstantVal md} {nP nF : Nat}
    (hfv : cv.type.hasFvar = false) (hlp : cv.type.allLevelParamsDefined cv.levelParams = true)
    (hcr : cv.type.constsResolve env = true) (hlb : cv.type.looseBVarsBounded 0 = true) :
    EnvWF ⟨.ctorInfo cv nP nF :: env.consts⟩ :=
  EnvWF.cons hwf
    ⟨hfv, hlp, Expr.constsResolve_mono hcr, hlb,
      (fun _ _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h), (fun _ h => nomatch h),
      (fun _ _ h => nomatch h)⟩

private theorem envWF_cons_recInfo_empty {md : Mode} {env : Env md} (hwf : EnvWF env)
    {cv : ConstantVal md} {mI rP : Nat}
    (hfv : cv.type.hasFvar = false) (hlp : cv.type.allLevelParamsDefined cv.levelParams = true)
    (hcr : cv.type.constsResolve env = true) (hlb : cv.type.looseBVarsBounded 0 = true) :
    EnvWF ⟨.recInfo cv mI rP [] :: env.consts⟩ :=
  EnvWF.cons hwf
    ⟨hfv, hlp, Expr.constsResolve_mono hcr, hlb,
      (fun _ _ _ h => nomatch h),
      (fun _ _ _ _ h _ hr => by obtain ⟨_, _, _, rfl⟩ := ConstantInfo.recInfo.inj h; exact nomatch hr),
      (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩

/-- Environment extension `env → env'` preserving every lookup and every stored structure's
projection table EXCEPT possibly one newly-populated structure `T₀` that had no table, no
η-projection functions (when `0 < etaFields`), and no recursor targeting `T₀` in `env`.
Used to weaken warm `CheckCache` across `checkNativeTableCached` (`env₂ → env₄`) with zero flushes. -/
structure EnvExtAddProj {md : Mode} (T₀ : Key md) (env env' : Env md) : Prop where
  find : ∀ {k : Key md} {c : ConstantInfo md}, env.find? k = some c → env'.find? k = some c
  tables_ne : ∀ {T : Key md} {cv : ConstantVal md} {caps : IndCaps md},
    T ≠ T₀ → env.find? T = some (.indInfo cv caps) →
      env'.find? (projTableName T) = env.find? (projTableName T)
  noTable : env.find? (projTableName T₀) = none
  noEtaSlots : ∀ {cv : ConstantVal md} {caps : IndCaps md},
    env.find? T₀ = some (.indInfo cv caps) → caps.eta = true → 0 < caps.etaFields →
      env.find? (projFnName T₀ 0) = none
  noRecTo : ∀ {recName : Key md} {cv : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)}
      {rl : RecRule md} {cvj : ConstantVal md} {cnP cnF : Nat} {tus : List Level},
      env.find? recName = some (.recInfo cv mI rP rules) →
      rl ∈ rules →
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
      (cvj.type.piResult).getAppFn = .const T₀ tus → False

namespace EnvExtAddProj

variable {md : Mode} {T₀ : Key md} {env env' : Env md}

theorem findProj? (h : EnvExtAddProj T₀ env env') {sn : Key md} {i : Nat} {entry : ProjEntry md}
    (hp : env.findProj? sn i = some entry) : env'.findProj? sn i = some entry := by
  unfold Env.findProj? at hp ⊢
  cases hf : env.find? (projTableName sn) with
  | none => rw [hf] at hp; exact nomatch hp
  | some c => rw [h.find hf]; rw [hf] at hp; exact hp

theorem towerSlotsAll_eq_ne (h : EnvExtAddProj T₀ env env') {T : Key md} {cv : ConstantVal md}
    {caps : IndCaps md} (hne : T ≠ T₀) (hT : env.find? T = some (.indInfo cv caps)) (nF : Nat) :
    towerSlotsAll env' T nF = towerSlotsAll env T nF := by
  unfold towerSlotsAll Env.findProj?; simp only [h.tables_ne hne hT]

theorem etaProjs_eq_ne (h : EnvExtAddProj T₀ env env') {T : Key md} {cv : ConstantVal md}
    {caps : IndCaps md} (hne : T ≠ T₀) (hT : env.find? T = some (.indInfo cv caps))
    (us : List Level) (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaProjs env' T us targs b nF = etaProjs env T us targs b nF := by
  unfold etaProjs; rw [h.towerSlotsAll_eq_ne hne hT]

theorem etaFabArgsE_eq_ne (h : EnvExtAddProj T₀ env env') {T : Key md} {cv : ConstantVal md}
    {caps : IndCaps md} (hne : T ≠ T₀) (hT : env.find? T = some (.indInfo cv caps))
    (us : List Level) (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaFabArgsE env' T us targs b nF = etaFabArgsE env T us targs b nF := by
  unfold etaFabArgsE; rw [h.etaProjs_eq_ne hne hT]

theorem towerSlotsAll_false_of_pos (h : EnvExtAddProj T₀ env env') {nF : Nat} (hpos : 0 < nF) :
    towerSlotsAll env T₀ nF = false := by
  unfold towerSlotsAll
  cases hts : (List.range nF).all (fun i => (env.findProj? T₀ i).isSome) with
  | false => rfl
  | true =>
    have h0 := List.all_eq_true.mp hts 0 (List.mem_range.mpr hpos)
    unfold Env.findProj? at h0; rw [h.noTable] at h0; exact nomatch h0

theorem recSlotsAll_false_of_pos (h : EnvExtAddProj T₀ env env')
    {cv : ConstantVal md} {caps : IndCaps md}
    (hT : env.find? T₀ = some (.indInfo cv caps)) (heta : caps.eta = true)
    (hpos : 0 < caps.etaFields) : recSlotsAll env T₀ caps.etaFields = false := by
  cases hrs : recSlotsAll env T₀ caps.etaFields with
  | false => rfl
  | true =>
    unfold recSlotsAll at hrs
    have h0 := List.all_eq_true.mp hrs 0 (List.mem_range.mpr hpos)
    rw [h.noEtaSlots hT heta hpos] at h0; exact nomatch h0

theorem opt_mono (h : EnvExtAddProj T₀ env env') {p : Option (ConstantInfo md) → Bool} {k : Key md}
    (hk : p (env.find? k) = true) (hp : p none = false) : p (env'.find? k) = true := by
  cases hf : env.find? k with
  | none => rw [hf, hp] at hk; exact nomatch hk
  | some c => rw [h.find hf]; rw [hf] at hk; exact hk

theorem recSlotsAll_mono (h : EnvExtAddProj T₀ env env') {T : Key md} {nF : Nat}
    (hs : recSlotsAll env T nF = true) : recSlotsAll env' T nF = true := by
  unfold recSlotsAll at hs ⊢; rw [List.all_eq_true] at hs ⊢
  intro j hj; have hj' := hs j hj
  cases hf : env.find? (projFnName T j) with
  | none => rw [hf] at hj'; exact nomatch hj'
  | some c => rw [h.find hf]; rw [hf] at hj'; exact hj'

theorem natLitSupported_mono (h : EnvExtAddProj T₀ env env') (hs : natLitSupported env = true) :
    natLitSupported env' = true := by
  unfold natLitSupported at hs ⊢; simp only [Bool.and_eq_true] at hs ⊢
  exact ⟨⟨h.opt_mono (p := natIndOk) hs.1.1 rfl, h.opt_mono (p := natZeroOk) hs.1.2 rfl⟩,
    h.opt_mono (p := natSuccOk) hs.2 rfl⟩

theorem strLitSupported_mono (h : EnvExtAddProj T₀ env env') (hs : strLitSupported env = true) :
    strLitSupported env' = true := by
  unfold strLitSupported at hs ⊢; simp only [Bool.and_eq_true] at hs ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨hn, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hs
  exact ⟨⟨⟨⟨⟨⟨⟨h.natLitSupported_mono hn, h.opt_mono (p := stringTyOk) h1 rfl⟩,
    h.opt_mono (p := stringOfListTyOk) h2 rfl⟩, h.opt_mono (p := listTyOk) h3 rfl⟩,
    h.opt_mono (p := listNilTyOk) h4 rfl⟩, h.opt_mono (p := listConsTyOk) h5 rfl⟩,
    h.opt_mono (p := charTyOk) h6 rfl⟩, h.opt_mono (p := charOfNatTyOk) h7 rfl⟩

theorem natOpStored_mono (h : EnvExtAddProj T₀ env env') {c : Key md} (hs : natOpStored env c = true) :
    natOpStored env' c = true := by
  unfold natOpStored at hs ⊢
  cases hf : env.find? c with
  | none => rw [hf] at hs; exact nomatch hs
  | some ci => rw [h.find hf]; rw [hf] at hs; exact hs

theorem unfoldDefinition_mono (h : EnvExtAddProj T₀ env env') {e e' : Expr md}
    (hu : unfoldDefinition env e = some e') : unfoldDefinition env' e = some e' := by
  unfold unfoldDefinition at hu ⊢
  split at hu
  · rename_i n _ _
    cases hf : env.find? n with
    | none => rw [hf] at hu; exact nomatch hu
    | some c => rw [h.find hf]; rw [hf] at hu; exact hu
  · exact nomatch hu

theorem isUnitLikeTy_mono (h : EnvExtAddProj T₀ env env') {e : Expr md} (hs : isUnitLikeTy env e = true) :
    isUnitLikeTy env' e = true := by
  cases e with
  | const c us =>
    unfold isUnitLikeTy at hs ⊢; simp only [Bool.and_eq_true] at hs ⊢
    obtain ⟨⟨hc, h1⟩, h2⟩ := hs
    refine ⟨⟨hc, ?_⟩, ?_⟩
    · cases hf : env.find? punitName with
      | none => rw [hf] at h1; exact nomatch h1
      | some ci => rw [h.find hf]; rw [hf] at h1; exact h1
    · cases hf : env.find? punitRecName with
      | none => rw [hf] at h2; exact nomatch h2
      | some ci => rw [h.find hf]; rw [hf] at h2; exact h2
  | _ => exact nomatch hs

theorem headTypePW_mono (h : EnvExtAddProj T₀ env env') {e : Expr md} {n : Nat} {pw : PropWhen}
    (hs : headTypePW env.find? e n = some pw) : headTypePW env'.find? e n = some pw := by
  cases e with
  | const I us =>
    unfold headTypePW at hs ⊢; try dsimp only at hs ⊢
    cases hf : env.find? I with
    | none => rw [hf] at hs; exact nomatch hs
    | some c => rw [h.find hf]; rw [hf] at hs; exact hs
  | fvar => exact hs
  | _ => exact nomatch hs

theorem typeSortPW_mono (h : EnvExtAddProj T₀ env env') {T : Expr md} {pw : PropWhen}
    (hs : typeSortPW env.find? T = some pw) : typeSortPW env'.find? T = some pw := by
  by_cases h1 : ∃ ty b m, T = .forallE ty b m
  · obtain ⟨ty, b, m, rfl⟩ := h1; exact hs
  by_cases h2 : ∃ u, T = .sort u
  · obtain ⟨u, rfl⟩ := h2; exact hs
  have h1' : ∀ ty b m, T ≠ .forallE ty b m := fun ty b m e => h1 ⟨ty, b, m, e⟩
  have h2' : ∀ u, T ≠ .sort u := fun u e => h2 ⟨u, e⟩
  rw [typeSortPW_other h1' h2'] at hs ⊢
  exact h.headTypePW_mono hs

theorem headProofPW_mono (h : EnvExtAddProj T₀ env env') {e : Expr md} {pw : PropWhen}
    (hs : headProofPW env.find? e = some pw) : headProofPW env'.find? e = some pw := by
  cases e with
  | const c us =>
    unfold headProofPW at hs ⊢; try dsimp only at hs ⊢
    cases hf : env.find? c with
    | none => rw [hf] at hs; exact nomatch hs
    | some ci =>
      rw [h.find hf]; rw [hf] at hs
      by_cases htw : ci.isTowerEntry = true
      · simp [htw] at hs
      · by_cases hl : us.length = ci.toConstantVal.levelParams.length
        · simp only [htw, hl, if_true, if_false, Bool.false_eq_true] at hs ⊢
          rcases ht : typeSortPW env.find? ci.toConstantVal.type with _ | pw'
          · rw [ht] at hs; exact nomatch hs
          · rw [h.typeSortPW_mono ht]; rw [ht] at hs; exact hs
        · simp [htw, hl] at hs
  | fvar i ty => exact h.typeSortPW_mono hs
  | _ => exact hs

theorem isProofFast_mono (h : EnvExtAddProj T₀ env env') {a : Expr md}
    (hs : isProofFast env.find? a = true) : isProofFast env'.find? a = true := by
  unfold isProofFast at hs ⊢
  have key : ∀ pw, proofPW env.find? a = some pw → proofPW env'.find? a = some pw := by
    intro pw hp
    by_cases hl : ∃ ty b m, a = .lam ty b m
    · obtain ⟨ty, b, m, rfl⟩ := hl; exact hp
    have hl' : ∀ ty b m, a ≠ .lam ty b m := fun ty b m e => hl ⟨ty, b, m, e⟩
    rw [proofPW_other hl'] at hp ⊢; exact h.headProofPW_mono hp
  rcases hp : proofPW env.find? a with _ | pw
  · rw [hp] at hs; exact nomatch hs
  · rw [key pw hp]; rw [hp] at hs; exact hs

theorem constsResolve_mono (h : EnvExtAddProj T₀ env env') {e : Expr md}
    (hr : e.constsResolve env = true) : e.constsResolve env' = true :=
  Expr.constsResolve_of_find (fun n hn => by
    cases hf : env.find? n with
    | none => rw [hf] at hn; exact nomatch hn
    | some ci => rw [h.find hf]; rfl) hr

end EnvExtAddProj

mutual

theorem red_weaken_addProjTable {md : Mode} {T₀ : Key md} {env env' : Env md}
    (h : EnvExtAddProj T₀ env env') :
    ∀ {d : Nat} {e e' : Expr md}, Rules.Red env d e e' → Rules.Red env' d e e'
  | _, _, _, .refl => .refl
  | _, _, _, .trans h₁ h₂ => .trans (red_weaken_addProjTable h h₁) (red_weaken_addProjTable h h₂)
  | _, _, _, .appFn h₁ => .appFn (red_weaken_addProjTable h h₁)
  | _, _, _, .projArg h₁ => .projArg (red_weaken_addProjTable h h₁)
  | _, _, _, .appArg h₁ => .appArg (red_weaken_addProjTable h h₁)
  | _, _, _, .betaGate hnev => .betaGate hnev
  | _, _, _, .beta hta hd => .beta (infer_weaken_addProjTable h hta) (defEq_weaken_addProjTable h hd)
  | _, _, _, .delta hu => .delta (h.unfoldDefinition_mono hu)
  | _, _, _, .deltaThm hf hlen hvf hvb hinf hde hinfT hred hz =>
    .deltaThm (h.find hf) hlen hvf hvb (infer_weaken_addProjTable h hinf)
      (defEq_weaken_addProjTable h hde) (infer_weaken_addProjTable h hinfT)
      (red_weaken_addProjTable h hred) hz
  | _, _, _, .eqProof hhead hfE hp hwp hbp hlp ha hda hb hdb hTT hred hv =>
    .eqProof hhead (h.find hfE) (infer_weaken_addProjTable h hp) hwp hbp hlp
      (infer_weaken_addProjTable h ha) (defEq_weaken_addProjTable h hda)
      (infer_weaken_addProjTable h hb) (defEq_weaken_addProjTable h hdb)
      (infer_weaken_addProjTable h hTT) (red_weaken_addProjTable h hred) hv
  | _, _, _, .defEqClosed hsp haf hab hbf hbb ha'f ha'b hb'f hb'b hia hra hib hrb hde =>
    .defEqClosed hsp haf hab hbf hbb ha'f ha'b hb'f hb'b
      (infer_weaken_addProjTable h hia) (red_weaken_addProjTable h hra)
      (infer_weaken_addProjTable h hib) (red_weaken_addProjTable h hrb)
      (defEq_weaken_addProjTable h hde)
  | _, _, _, .natLit hs => .natLit (h.natLitSupported_mono hs)
  | _, _, _, .natZeroLit hs => .natZeroLit (h.natLitSupported_mono hs)
  | _, _, _, .strLit hs => .strLit (h.strLitSupported_mono hs)
  | _, _, _, .strLitFold hs => .strLitFold (h.strLitSupported_mono hs)
  | _, _, _, .natSucc hs hw hn => .natSucc (h.natLitSupported_mono hs) (red_weaken_addProjTable h hw) hn
  | _, _, _, .natPred hst hw hn => .natPred (h.natOpStored_mono hst) (red_weaken_addProjTable h hw) hn
  | _, _, _, .natOp hc hst hwa hn₁ hwb hn₂ hr =>
    .natOp hc (h.natOpStored_mono hst) (red_weaken_addProjTable h hwa) hn₁
      (red_weaken_addProjTable h hwb) hn₂ hr
  | _, _, _, .natAddSucc hs ht =>
    .natAddSucc (h.natLitSupported_mono hs) (h.opt_mono (p := Rules.natAddTyOk) ht rfl)
  | _, _, _, .natAddZero hs ht hw hn =>
    .natAddZero (h.natLitSupported_mono hs) (h.opt_mono (p := Rules.natAddTyOk) ht rfl)
      (red_weaken_addProjTable h hw) hn
  | _, _, _, .proj hent hhead hi hlen hus hfire hctor hcerts =>
    .proj (h.findProj? hent) hhead hi hlen hus hfire (h.find hctor)
      (certs_weaken_addProjTable h hcerts)
  | _, _, _, .iota hhead hrec hlen hus hmajor hmhead hctor hrule hmlen hfire hlv hparams
      hcertR hcertC hres hidx =>
    .iota hhead (h.find hrec) hlen hus (red_weaken_addProjTable h hmajor) hmhead (h.find hctor)
      hrule hmlen hfire hlv (fun hc => defEqList_weaken_addProjTable h (hparams hc))
      (certs_weaken_addProjTable h hcertR) (certs_weaken_addProjTable h hcertC) hres
      (fun hne => defEqList_weaken_addProjTable h (hidx hne))
  | _, _, _, .rescueK hrec hk hctor hres hind htm htmaj hthead hlv hnP hfab hws hb hlv' hcerts
      htf hdt hpi =>
    .rescueK (h.find hrec) hk (h.find hctor) hres (h.find hind)
      (infer_weaken_addProjTable h htm) (red_weaken_addProjTable h htmaj) hthead hlv hnP hfab
      hws hb hlv' (certs_weaken_addProjTable h hcerts)
      (infer_weaken_addProjTable h htf) (defEq_weaken_addProjTable h hdt)
      (defEq_weaken_addProjTable h hpi)
  | _, _, _, .rescueEta (T := T) hrec heta hctor hres hind htm htmaj hthead hlen hlv hnz hfab
      hws hb hlv' hcerts hproj hpi => by
    by_cases hT : T = T₀
    · exact False.elim (h.noRecTo hrec List.mem_cons_self hctor (hT ▸ hres))
    · exact .rescueEta (h.find hrec) heta (h.find hctor) hres (h.find hind)
        (infer_weaken_addProjTable h htm) (red_weaken_addProjTable h htmaj) hthead hlen hlv hnz
        (by rw [h.etaFabArgsE_eq_ne hT hind]; exact hfab)
        hws hb hlv'
        (by rw [h.etaFabArgsE_eq_ne hT hind]; exact certs_weaken_addProjTable h hcerts)
        (fun hno => etaProjCerts_weaken_addProjTable h (hproj (by rw [h.towerSlotsAll_eq_ne hT hind] at hno; exact hno)))
        (defEq_weaken_addProjTable h hpi)
  | _, _, _, .rescueAnd hrec hctor hres hind htm htmaj hthead hlen hlv hslots hfab hws hb hlv'
      hcerts htf hdt hpi =>
    .rescueAnd (h.find hrec) (h.find hctor) hres (h.find hind)
      (infer_weaken_addProjTable h htm) (red_weaken_addProjTable h htmaj) hthead hlen hlv
      (fun j hj => let ⟨e, hfe, hct, hnP, hnF, hfire⟩ := hslots j hj
                   ⟨e, h.findProj? hfe, hct, hnP, hnF, hfire⟩)
      hfab hws hb hlv' (certs_weaken_addProjTable h hcerts)
      (infer_weaken_addProjTable h htf) (defEq_weaken_addProjTable h hdt)
      (defEq_weaken_addProjTable h hpi)

theorem defEq_weaken_addProjTable {md : Mode} {T₀ : Key md} {env env' : Env md}
    (h : EnvExtAddProj T₀ env env') :
    ∀ {d : Nat} {a b : Expr md}, Rules.DefEq env d a b → Rules.DefEq env' d a b
  | _, _, _, .refl => .refl
  | _, _, _, .symm h₁ => .symm (defEq_weaken_addProjTable h h₁)
  | _, _, _, .redL hr h₁ => .redL (red_weaken_addProjTable h hr) (defEq_weaken_addProjTable h h₁)
  | _, _, _, .sort hl => .sort hl
  | _, _, _, .fvar => .fvar
  | _, _, _, .const hl => .const hl
  | _, _, _, .natZero => .natZero
  | _, _, _, .natSucc h₁ => .natSucc (defEq_weaken_addProjTable h h₁)
  | _, _, _, .natOffset hs ht ha hb h₁ =>
    .natOffset (h.natLitSupported_mono hs)
      (fun h' => h.opt_mono (p := Rules.natAddTyOk) (ht h') rfl) ha hb
      (defEq_weaken_addProjTable h h₁)
  | _, _, _, .forallE hty hbody hpw =>
    .forallE (defEq_weaken_addProjTable h hty) (defEq_weaken_addProjTable h hbody) hpw
  | _, _, _, .lam hty hbody hpw =>
    .lam (defEq_weaken_addProjTable h hty) (defEq_weaken_addProjTable h hbody) hpw
  | _, _, _, .app hf ha => .app (defEq_weaken_addProjTable h hf) (defEq_weaken_addProjTable h ha)
  | _, _, _, .proj h₁ => .proj (defEq_weaken_addProjTable h h₁)
  | _, _, _, .eta htb hwtb hty hbody hpw =>
    .eta (infer_weaken_addProjTable h htb) (red_weaken_addProjTable h hwtb)
      (defEq_weaken_addProjTable h hty) (defEq_weaken_addProjTable h hbody) hpw
  | _, _, _, .proofFast h₁ h₂ => .proofFast (h.isProofFast_mono h₁) (h.isProofFast_mono h₂)
  | _, _, _, .proofIrrel hta htta hu hu0 htb httb hv hv0 =>
    .proofIrrel (infer_weaken_addProjTable h hta) (infer_weaken_addProjTable h htta)
      (red_weaken_addProjTable h hu) hu0 (infer_weaken_addProjTable h htb)
      (infer_weaken_addProjTable h httb) (red_weaken_addProjTable h hv) hv0
  | _, _, _, .unitLike hta hwta hua htb hwtb hub =>
    .unitLike (infer_weaken_addProjTable h hta) (red_weaken_addProjTable h hwta)
      (h.isUnitLikeTy_mono hua) (infer_weaken_addProjTable h htb)
      (red_weaken_addProjTable h hwtb) (h.isUnitLikeTy_mono hub)
  | _, _, _, .structEta (T := T) (caps := caps) htb hwtb hhead hctor hlen hthead hind heta hetaCtor
      hresT hresc htlen hlv hlps hslots hus hcerts hproj hparams hfields => by
    by_cases hT : T = T₀
    · cases hnf : caps.etaFields with
      | zero =>
        have htow : towerSlotsAll env' T 0 = true := rfl
        have hprojs : ∀ us' targs b, etaProjs env' T us' targs b 0 = etaProjs env T us' targs b 0 := by
          intro us' targs b; unfold etaProjs; rfl
        exact .structEta (infer_weaken_addProjTable h htb) (red_weaken_addProjTable h hwtb)
          hhead (h.find hctor) hlen hthead (h.find hind) heta hetaCtor hresT hresc htlen hlv hlps
          (by rw [hnf, htow]; rfl) hus (certs_weaken_addProjTable h hcerts)
          (fun hno => by rw [hnf, htow] at hno; exact nomatch hno)
          (defEqList_weaken_addProjTable h hparams)
          (by rw [hnf, hprojs, ← hnf]; exact defEqList_weaken_addProjTable h hfields)
      | succ m =>
        have hpos : 0 < caps.etaFields := by rw [hnf]; exact Nat.zero_lt_succ m
        have hind0 : env.find? T₀ = some (.indInfo _ caps) := hT ▸ hind
        rw [hT, h.towerSlotsAll_false_of_pos hpos, h.recSlotsAll_false_of_pos hind0 heta hpos] at hslots
        exact nomatch hslots
    · refine .structEta (infer_weaken_addProjTable h htb) (red_weaken_addProjTable h hwtb)
        hhead (h.find hctor) hlen hthead (h.find hind) heta hetaCtor hresT hresc htlen hlv hlps
        ?_ hus (certs_weaken_addProjTable h hcerts)
        (fun hno => etaProjCerts_weaken_addProjTable h (hproj (by rw [h.towerSlotsAll_eq_ne hT hind] at hno; exact hno)))
        (defEqList_weaken_addProjTable h hparams)
        (by rw [h.etaProjs_eq_ne hT hind]; exact defEqList_weaken_addProjTable h hfields)
      rw [h.towerSlotsAll_eq_ne hT hind]
      rcases Bool.or_eq_true_iff.mp hslots with ht | hr
      · rw [ht]; rfl
      · rw [h.recSlotsAll_mono hr, Bool.or_true]
  | _, _, _, .structUnit hta hwta hthead hind hunit hresT htlen hlv htb hwtb hd' hcerts =>
    .structUnit (infer_weaken_addProjTable h hta) (red_weaken_addProjTable h hwta) hthead
      (h.find hind) hunit hresT htlen hlv (infer_weaken_addProjTable h htb)
      (red_weaken_addProjTable h hwtb) (defEq_weaken_addProjTable h hd')
      (certs_weaken_addProjTable h hcerts)
  | _, _, _, .proofIrrelTy hta htta hu hu0 htb hd' =>
    .proofIrrelTy (infer_weaken_addProjTable h hta) (infer_weaken_addProjTable h htta)
      (red_weaken_addProjTable h hu) hu0 (infer_weaken_addProjTable h htb)
      (defEq_weaken_addProjTable h hd')
  | _, _, _, .unitLikeTy hta hwta hthead hind hunit htlen hcerts hkind htb hd' =>
    .unitLikeTy (infer_weaken_addProjTable h hta) (red_weaken_addProjTable h hwta) hthead
      (h.find hind) hunit htlen (certs_weaken_addProjTable h hcerts)
      (hkind.imp id (h.isUnitLikeTy_mono)) (infer_weaken_addProjTable h htb)
      (defEq_weaken_addProjTable h hd')
  | _, _, _, .structEtaTy (T := T) hhead hctor hlen hind heta hetaCtor hpos htow hta hwta hcerts
      htb hd' hfields => by
    by_cases hT : T = T₀
    · rw [hT, h.towerSlotsAll_false_of_pos hpos] at htow; exact nomatch htow
    · exact .structEtaTy hhead (h.find hctor) hlen (h.find hind) heta hetaCtor hpos
        (by rw [h.towerSlotsAll_eq_ne hT hind]; exact htow)
        (infer_weaken_addProjTable h hta) (red_weaken_addProjTable h hwta)
        (certs_weaken_addProjTable h hcerts) (infer_weaken_addProjTable h htb)
        (defEq_weaken_addProjTable h hd') (defEqList_weaken_addProjTable h hfields)
  | _, _, _, .eqProof hfE haf hab hbf hbb hpf hpb hp ha hda hb hdb hTT hred hv =>
    .eqProof (h.find hfE) haf hab hbf hbb hpf hpb
      (infer_weaken_addProjTable h hp) (infer_weaken_addProjTable h ha)
      (defEq_weaken_addProjTable h hda) (infer_weaken_addProjTable h hb)
      (defEq_weaken_addProjTable h hdb) (infer_weaken_addProjTable h hTT)
      (red_weaken_addProjTable h hred) hv
  | _, _, _, .instClosed hlen haLv hbLv haf hab hbf hbb hde =>
    .instClosed hlen haLv hbLv haf hab hbf hbb (defEq_weaken_addProjTable h hde)
  | _, _, _, .transClosed hbf hbb hb'f hb'b hib hpb hab hbc =>
    .transClosed hbf hbb hb'f hb'b (infer_weaken_addProjTable h hib)
      (piRed_weaken_addProjTable h hpb) (defEq_weaken_addProjTable h hab)
      (defEq_weaken_addProjTable h hbc)

theorem infer_weaken_addProjTable {md : Mode} {T₀ : Key md} {env env' : Env md}
    (h : EnvExtAddProj T₀ env env') :
    ∀ {g : Rules.Grade} {d : Nat} {e t : Expr md}, Rules.Infer env g d e t → Rules.Infer env' g d e t
  | _, _, _, _, .sort => .sort
  | _, _, _, _, .fvar hi => .fvar hi
  | _, _, _, _, .const hf htower hus => .const (h.find hf) htower hus
  | _, _, _, _, .natLit hs => .natLit (h.natLitSupported_mono hs)
  | _, _, _, _, .strLit hs => .strLit (h.strLitSupported_mono hs)
  | _, _, _, _, .forallE hs hu hbs hv hz =>
    .forallE (infer_weaken_addProjTable h hs) (red_weaken_addProjTable h hu)
      (infer_weaken_addProjTable h hbs) (red_weaken_addProjTable h hv) hz
  | _, _, _, _, .lam hs hu hbt hchain hbtt hv hz =>
    .lam (fun hg => infer_weaken_addProjTable h (hs hg)) (fun hg => red_weaken_addProjTable h (hu hg))
      (infer_weaken_addProjTable h hbt) hchain
      (fun hn => infer_weaken_addProjTable h (hbtt hn))
      (fun hn => red_weaken_addProjTable h (hv hn)) hz
  | _, _, _, _, .lamPW hs hu hbt hnone hts =>
    .lamPW (fun hg => infer_weaken_addProjTable h (hs hg)) (fun hg => red_weaken_addProjTable h (hu hg))
      (infer_weaken_addProjTable h hbt) hnone (h.typeSortPW_mono hts)
  | _, _, _, _, .app htf hw hta hd' =>
    .app (infer_weaken_addProjTable h htf) (red_weaken_addProjTable h hw)
      (infer_weaken_addProjTable h hta) (defEq_weaken_addProjTable h hd')
  | _, _, _, _, .appSkip htf hw hnev =>
    .appSkip (infer_weaken_addProjTable h htf) (red_weaken_addProjTable h hw) hnev
  | _, _, _, _, .proj htpe hte hhead hent hlen hus hprop =>
    .proj (infer_weaken_addProjTable h htpe) (red_weaken_addProjTable h hte) hhead
      (h.findProj? hent) hlen hus hprop

theorem certs_weaken_addProjTable {md : Mode} {T₀ : Key md} {env env' : Env md}
    (h : EnvExtAddProj T₀ env env') :
    ∀ {d : Nat} {lic : Bool} {ty : Expr md} {args : List (Expr md)},
      Rules.Certs env d lic ty args → Rules.Certs env' d lic ty args
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .skip hlic hnev hrest => .skip hlic hnev (certs_weaken_addProjTable h hrest)
  | _, _, _, _, .cert hta hd' hrest =>
    .cert (infer_weaken_addProjTable h hta) (defEq_weaken_addProjTable h hd')
      (certs_weaken_addProjTable h hrest)

theorem defEqList_weaken_addProjTable {md : Mode} {T₀ : Key md} {env env' : Env md}
    (h : EnvExtAddProj T₀ env env') :
    ∀ {d : Nat} {as bs : List (Expr md)}, Rules.DefEqList env d as bs → Rules.DefEqList env' d as bs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h₁ hs => .cons (defEq_weaken_addProjTable h h₁) (defEqList_weaken_addProjTable h hs)

theorem etaProjCerts_weaken_addProjTable {md : Mode} {T₀ : Key md} {env env' : Env md}
    (h : EnvExtAddProj T₀ env env') :
    ∀ {d : Nat} {T : Key md} {us' : List Level} {targs : List (Expr md)} {b : Expr md}
      {lpsT : List LevelParam} {idxs : List Nat},
      Rules.EtaProjCerts env d T us' targs b lpsT idxs →
        Rules.EtaProjCerts env' d T us' targs b lpsT idxs
  | _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, .cons hf hlps hstrip hcerts hrest =>
    .cons (h.find hf) hlps hstrip (certs_weaken_addProjTable h hcerts)
      (etaProjCerts_weaken_addProjTable h hrest)

theorem piRed_weaken_addProjTable {md : Mode} {T₀ : Key md} {env env' : Env md}
    (h : EnvExtAddProj T₀ env env') :
    ∀ {d : Nat} {e e' : Expr md}, Rules.PiRed env d e e' → Rules.PiRed env' d e e'
  | _, _, _, .ofRed hr => .ofRed (red_weaken_addProjTable h hr)
  | _, _, _, .app hf ha => .app (piRed_weaken_addProjTable h hf) (piRed_weaken_addProjTable h ha)
  | _, _, _, .forallE hws hA hB =>
    .forallE hws (piRed_weaken_addProjTable h hA) (piRed_weaken_addProjTable h hB)
  | _, _, _, .lam hws hA hB =>
    .lam hws (piRed_weaken_addProjTable h hA) (piRed_weaken_addProjTable h hB)

end

theorem CheckCache.Ok.weaken_addProjTable {md : Mode} {T₀ : Key md} {env env' : Env md}
    {c : CheckCache md} (h : EnvExtAddProj T₀ env env') (hc : c.Ok env) : c.Ok env' where
  whnfCoreOk := hc.whnfCoreOk.mono fun _ _ _ _ ⟨hred, hfv, hcr⟩ =>
    ⟨red_weaken_addProjTable h hred, hfv, h.constsResolve_mono hcr⟩
  whnfOk     := hc.whnfOk.mono fun _ _ _ _ ⟨hred, hfv, hcr⟩ =>
    ⟨red_weaken_addProjTable h hred, hfv, h.constsResolve_mono hcr⟩
  inferOk    := hc.inferOk.mono fun _ _ _ _ ⟨hinf, hfv, hcr⟩ =>
    ⟨infer_weaken_addProjTable h hinf, hfv, h.constsResolve_mono hcr⟩
  inferIOOk  := hc.inferIOOk.mono fun _ _ _ _ ⟨hinf, hfv, hcr⟩ =>
    ⟨infer_weaken_addProjTable h hinf, hfv, h.constsResolve_mono hcr⟩
  annotOk    := hc.annotOk.mono (fun hcr => h.constsResolve_mono hcr)
  defeqOk    := hc.defeqOk.mono (fun hde => defEq_weaken_addProjTable h hde)
  lvlEquivOk := hc.lvlEquivOk
  constTyOk  := hc.constTyOk.mono fun _ _ _ _ ⟨ci, hf, ht, heq, hcr⟩ =>
    ⟨ci, h.find hf, ht, heq, h.constsResolve_mono hcr⟩
  constValOk := hc.constValOk.mono fun _ _ _ _ ⟨cv, val, hint, hf, heq, hcr⟩ =>
    ⟨cv, val, hint, h.find hf, heq, h.constsResolve_mono hcr⟩
  ruleBodyOk := hc.ruleBodyOk.mono fun _ _ _ _ _ ⟨cv, mI, rP, rules, rl, hf, hrl, heq, hcr⟩ =>
    ⟨cv, mI, rP, rules, rl, h.find hf, hrl, heq, h.constsResolve_mono hcr⟩
  substOk    := hc.substOk
  internOk   := hc.internOk

/-! ### 5.2 Cached native inductive soundness (`checkNativeCached_sound`) -/

private theorem HEnvAgree.indexedFind?_wf {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env : Env md} (hag : HEnvAgree ctx limit env) {k : Key md} {hci : HConstInfo md}
    (h : ctx.indexedFind? limit k = some hci) : hci.Wf := by
  unfold FinalHEnv.indexedFind? at h
  cases hfs : ctx.findSlot? k with
  | none => rw [hfs] at h; exact nomatch h
  | some p =>
    rw [hfs] at h; dsimp only at h
    split at h
    · obtain rfl := Option.some.inj h
      exact hag.2 k p.2 (by rw [FinalHEnv.find?_eq, hfs]; rfl)
    · exact nomatch h

private theorem hConstsResolveAtC_sound_at {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env envC : Env md} (hag : HEnvAgree ctx limit env) {e : HExpr md} {c : CheckCache md}
    (heW : e.Wf) (hc : c.Ok envC) :
    ((hConstsResolveAtC ctx limit e c).ok = true → e.toExpr.constsResolve env = true) ∧
    (hConstsResolveAtC ctx limit e c).cache.Ok envC := by
  unfold hConstsResolveAtC; dsimp only
  have hnat : ctx.natLitSupportedAt limit = true → natLitSupported env = true :=
    fun h => natLitSupportedAt_eq hag ▸ h
  have hstr : ctx.strLitSupportedAt limit = true → strLitSupported env = true :=
    fun h => strLitSupportedAt_eq hag ▸ h
  by_cases hsm : hIsSmallMeta e.metaW = true
  · rw [ite_eq_left hsm]; exact ⟨hConstsResolveAtFlags_sound hag hnat hstr, hc⟩
  · rw [ite_eq_right hsm]
    rcases c with ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
    obtain ⟨hok, hsm'⟩ := hConstsResolveAtMemoGo_sound hag hnat hstr heW
      (sm.bump_opOk (ResolveOp env) hc.substOk)
    exact ⟨hok, ⟨hc.whnfCoreOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
      hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hsm'.baseInv, hc.internOk⟩⟩

private theorem hConstsResolveShallowAtC_sound_at {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env envC : Env md} (hag : HEnvAgree ctx limit env) {e : HExpr md} {c : CheckCache md}
    (heW : e.Wf) (hc : c.Ok envC) :
    ((hConstsResolveShallowAtC ctx limit e c).ok = true → e.toExpr.constsResolveShallow env = true) ∧
    (hConstsResolveShallowAtC ctx limit e c).cache.Ok envC := by
  unfold hConstsResolveShallowAtC; dsimp only
  have hnat : ctx.natLitSupportedAt limit = true → natLitSupported env = true :=
    fun h => natLitSupportedAt_eq hag ▸ h
  have hstr : ctx.strLitSupportedAt limit = true → strLitSupported env = true :=
    fun h => strLitSupportedAt_eq hag ▸ h
  by_cases hsm : hIsSmallMeta e.metaW = true
  · rw [ite_eq_left hsm]; exact ⟨hConstsResolveShallowAtFlags_sound hag hnat hstr, hc⟩
  · rw [ite_eq_right hsm]
    rcases c with ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
    obtain ⟨hok, hsm'⟩ := hConstsResolveShallowAtMemoGo_sound hag hnat hstr heW
      (sm.bump_opOk (ResolveShallowOp env) hc.substOk)
    exact ⟨hok, ⟨hc.whnfCoreOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
      hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hsm'.baseInv, hc.internOk⟩⟩

private theorem recRuleKOfH_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (ctor : Key md) :
    recRuleKOfH ctx limit ctor = recRuleKOf env.find? ctor := by
  unfold recRuleKOfH recRuleKOf
  have hf := hag.1 ctor
  cases h1 : ctx.indexedFind? limit ctor with
  | none => rw [h1] at hf; rw [← hf]; rfl
  | some hci =>
    rw [h1] at hf; rw [← hf]
    have hwf := hag.indexedFind?_wf h1
    cases hci with
    | ctorInfo cvj nP cnF =>
      dsimp only [Option.map_some, HConstInfo.toConstInfo, HConstantVal.toConstantVal]
      obtain ⟨hprW, hprE⟩ := hPiResult_spec hwf
      obtain ⟨hfnW, hfnE⟩ := hGetAppFn_spec hprW
      rw [← hprE, ← hfnE]
      cases hhd : hGetAppFn (hPiResult cvj.type) with
      | const _ _ T _ =>
        dsimp only [HExpr.toExpr]
        have hfT := hag.1 T
        cases h2 : ctx.indexedFind? limit T with
        | none => rw [h2] at hfT; rw [← hfT]; rfl
        | some hciT =>
          rw [h2] at hfT; rw [← hfT]
          cases hciT <;> simp [HConstInfo.toConstInfo, natBeq_eq_beq]
      | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
      | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ | projInfo _ => rfl

private theorem recRuleEtaOfH_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (recName ctor : Key md) :
    recRuleEtaOfH ctx limit recName ctor = recRuleEtaOf env.find? recName ctor := by
  unfold recRuleEtaOfH recRuleEtaOf
  have hf := hag.1 ctor
  cases h1 : ctx.indexedFind? limit ctor with
  | none => rw [h1] at hf; rw [← hf]; rfl
  | some hci =>
    rw [h1] at hf; rw [← hf]
    have hwf := hag.indexedFind?_wf h1
    cases hci with
    | ctorInfo cvj nP cnF =>
      dsimp only [Option.map_some, HConstInfo.toConstInfo, HConstantVal.toConstantVal]
      obtain ⟨hprW, hprE⟩ := hPiResult_spec hwf
      obtain ⟨hfnW, hfnE⟩ := hGetAppFn_spec hprW
      rw [← hprE, ← hfnE]
      cases hhd : hGetAppFn (hPiResult cvj.type) with
      | const _ _ T _ =>
        dsimp only [HExpr.toExpr]
        have hfT := hag.1 T
        cases h2 : ctx.indexedFind? limit T with
        | none => rw [h2] at hfT; rw [← hfT]; rfl
        | some hciT =>
          rw [h2] at hfT; rw [← hfT]
          cases hciT <;> simp [HConstInfo.toConstInfo, HConstantVal.toConstantVal,
            optKeyEqFO_eq, keyIsProjFnShapeFO_eq, natListEqFO_eq]
      | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
      | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ | projInfo _ => rfl

private theorem recRuleBitsH_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (recName : Key md) (rl : RecRule md) :
    recRuleBitsH ctx limit recName rl = recRuleBits env.find? recName rl := by
  unfold recRuleBitsH recRuleBits
  rw [recRuleKOfH_eq hag, recRuleEtaOfH_eq hag]

private theorem sumRulesH_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (recName : Key md) (nP mI rP : Nat) (recTy : Expr md) :
    ∀ (cs : List (ConstantVal md × Nat)) (rhss : List (Expr md)),
      sumRulesH ctx limit recName nP mI rP recTy cs rhss =
        sumRules env.find? recName nP mI rP recTy cs rhss
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, rhs :: rhss => by
    unfold sumRulesH sumRules; dsimp only
    rw [recRuleBitsH_eq hag, recRulePlainFO_eq, sumRulesH_eq hag recName nP mI rP recTy cs rhss]

private theorem allProjFnFreeH_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) (T : Key md) :
    ∀ n : Nat, allProjFnFreeH ctx limit T n =
      (List.range n).all (fun j => (env.find? (projFnName T j)).isNone)
  | 0 => rfl
  | n + 1 => by
    unfold allProjFnFreeH
    rw [allProjFnFreeH_eq hag T n, List.range_succ, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, FinalHEnv.hasAt_eq, indexedFind?_isSome_eq hag]
    cases env.find? (projFnName T n) <;> rfl

private theorem openPisAtFvars_len {md : Mode} :
    ∀ (n : Nat) (e : Expr md) (i : Nat) (xs : List (Expr md)) (r : Expr md),
      openPisAtFvars n e i = some (xs, r) → xs.length = n
  | 0, _, _, xs, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, e, i, xs, r, h => by
    cases e with
    | forallE ty body _ =>
      simp only [openPisAtFvars] at h
      cases h1 : openPisAtFvars n (body.instantiate1 (.fvar i ty)) (i + 1) with
      | none => rw [h1] at h; exact nomatch h
      | some p =>
        rw [h1] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, openPisAtFvars_len n _ (i + 1) p.1 p.2 h1]
    | _ => simp only [openPisAtFvars] at h; exact nomatch h

private theorem hAllExprsResolveAtCLift_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env : Env md} (hag : HEnvAgree ctx limit env) :
    ∀ (es : List (Expr md)) (c : CheckCache md) (lc : LiftCache md),
      c.Ok env → lc.Sound →
      let r := hAllExprsResolveAtCLift ctx limit es c lc
      (r.ok = true → ∀ e ∈ es, e.constsResolve env = true) ∧
      r.cache.Ok env ∧ r.lc.Sound
  | [], c, lc, hc, hlc => ⟨(fun _ _ h => nomatch h), hc, hlc⟩
  | e :: rest, c, lc, hc, hlc => by
    unfold hAllExprsResolveAtCLift
    obtain ⟨heW, heE, hlc1, hc1⟩ := hLiftExprIC_spec e hlc hc
    rcases hl : hLiftExprIC e lc c with ⟨eH, lc1, c1⟩
    simp only [hl] at heW heE hlc1 hc1 ⊢
    obtain ⟨hok, hc2⟩ := hConstsResolveAtC_sound hag heW hc1
    rcases hr : hConstsResolveAtC ctx limit eH c1 with ⟨ok, c2⟩
    simp only [hr] at hok hc2 ⊢
    cases ok with
    | false => exact ⟨(fun h => nomatch h), hc2, hlc1⟩
    | true =>
      obtain ⟨hrest, hc3, hlc3⟩ := hAllExprsResolveAtCLift_sound hag rest c2 lc1 hc2 hlc1
      refine ⟨fun h x hx => ?_, hc3, hlc3⟩
      rcases List.mem_cons.mp hx with rfl | hm
      · exact heE ▸ hok rfl
      · exact hrest h x hm

private theorem hAllExprsResolveShallowC_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env envC : Env md} (hag : HEnvAgree ctx limit env) :
    ∀ (es : List (Expr md)) (c : CheckCache md) (lc : LiftCache md),
      c.Ok envC → lc.Sound →
      let r := hAllExprsResolveShallowC ctx limit es c lc
      (r.ok = true → es.all (·.constsResolveShallow env) = true) ∧
      r.cache.Ok envC ∧ r.lc.Sound
  | [], c, lc, hc, hlc => ⟨fun _ => rfl, hc, hlc⟩
  | e :: rest, c, lc, hc, hlc => by
    unfold hAllExprsResolveShallowC
    obtain ⟨heW, heE, hlc1, hc1⟩ := hLiftExprIC_spec e hlc hc
    rcases hl : hLiftExprIC e lc c with ⟨eH, lc1, c1⟩
    simp only [hl] at heW heE hlc1 hc1 ⊢
    obtain ⟨hok, hc2⟩ := hConstsResolveShallowAtC_sound_at hag heW hc1
    rcases hr : hConstsResolveShallowAtC ctx limit eH c1 with ⟨ok, c2⟩
    simp only [hr] at hok hc2 ⊢
    cases ok with
    | false => exact ⟨(fun h => nomatch h), hc2, hlc1⟩
    | true =>
      obtain ⟨hrest, hc3, hlc3⟩ := hAllExprsResolveShallowC_sound hag rest c2 lc1 hc2 hlc1
      exact ⟨fun h => by simp only [List.all_cons, ← heE, hok rfl, hrest h, Bool.and_self], hc3, hlc3⟩

private theorem hAllFvarTypeDResolveShallowC_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env envC : Env md} (hag : HEnvAgree ctx limit env) :
    ∀ (es : List (Expr md)) (c : CheckCache md) (lc : LiftCache md),
      c.Ok envC → lc.Sound →
      let r := hAllFvarTypeDResolveShallowC ctx limit es c lc
      (r.ok = true → es.all (fun a => a.fvarTypeD.constsResolveShallow env) = true) ∧
      r.cache.Ok envC ∧ r.lc.Sound
  | [], c, lc, hc, hlc => ⟨fun _ => rfl, hc, hlc⟩
  | a :: rest, c, lc, hc, hlc => by
    unfold hAllFvarTypeDResolveShallowC
    obtain ⟨heW, heE, hlc1, hc1⟩ := hLiftExprIC_spec a.fvarTypeD hlc hc
    rcases hl : hLiftExprIC a.fvarTypeD lc c with ⟨eH, lc1, c1⟩
    simp only [hl] at heW heE hlc1 hc1 ⊢
    obtain ⟨hok, hc2⟩ := hConstsResolveShallowAtC_sound_at hag heW hc1
    rcases hr : hConstsResolveShallowAtC ctx limit eH c1 with ⟨ok, c2⟩
    simp only [hr] at hok hc2 ⊢
    cases ok with
    | false => exact ⟨(fun h => nomatch h), hc2, hlc1⟩
    | true =>
      obtain ⟨hrest, hc3, hlc3⟩ := hAllFvarTypeDResolveShallowC_sound hag rest c2 lc1 hc2 hlc1
      exact ⟨fun h => by simp only [List.all_cons, ← heE, hok rfl, hrest h, Bool.and_self], hc3, hlc3⟩

private theorem whnfTelescopeCached_ok {md : Mode} {ctx : FinalHEnv md} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : ctx.natOps = true → NatOpGuardInv env) {fuel : Nat} :
    ∀ (i n : Nat) {eH : HExpr md} {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md}
      {r : WhnfTeleRes md},
      eH.Wf → eH.toExpr.constsResolve env = true →
      c.Ok env → lc.Sound → uc.Sound →
      whnfTelescopeCached fuel ctx i n eH c lc uc = .ok r →
      r.cache.Ok env ∧ r.lc.Sound ∧ r.uc.Sound
  | i, 0, eH, c, lc, uc, r, heW, heRes, hc, hlc, huc, h => by
    unfold whnfTelescopeCached at h
    cases hw : whnfCached fuel ctx i eH c with
    | err => simp only [hw] at h; exact nomatch h
    | ok w c1 =>
      simp only [hw] at h
      obtain ⟨_, _, _, _, hc1⟩ := whnfCached_sound hfa hwf hrc hnop heW heRes hc hw
      cases hs : hExprAsSort? w with
      | none => simp only [hs] at h; exact nomatch h
      | some s => simp only [hs] at h; obtain rfl := SilentM.ok.inj h; exact ⟨hc1, hlc, huc⟩
  | i, n + 1, eH, c, lc, uc, r, heW, heRes, hc, hlc, huc, h => by
    unfold whnfTelescopeCached at h
    cases hw : whnfCached fuel ctx i eH c with
    | err => simp only [hw] at h; exact nomatch h
    | ok w c1 =>
      simp only [hw] at h
      obtain ⟨hwW, hwRes, _, _, hc1⟩ := whnfCached_sound hfa hwf hrc hnop heW heRes hc hw
      cases hf : hExprAsForall? w with
      | none => simp only [hf] at h; exact nomatch h
      | some p =>
        simp only [hf] at h
        cases w with
        | forallE _ _ ty body bm =>
          obtain rfl := Option.some.inj hf
          obtain ⟨htW, hbW⟩ := hwW.inv_forallE
          simp only [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true] at hwRes
          obtain ⟨_, huc1⟩ := hToExprMemo_spec uc htW huc
          rcases hto : hToExprMemo ty uc with ⟨domE, uc1⟩
          simp only [hto] at huc1 h
          obtain ⟨hfvVal, hc1a⟩ := CheckCache.internFVarC_spec hc1 i htW
          rcases hfv : c1.internFVarC i ty with ⟨fv, c1a⟩
          simp only [hfv] at hfvVal hc1a h
          have hfvW : fv.Wf := hfvVal ▸ .fvar i htW
          have hfvE : fv.toExpr = .fvar i ty.toExpr := by rw [hfvVal]; rfl
          obtain ⟨hboW, hboE, hc2⟩ := c1a.inst1C_spec hc1a hbW hfvW 0
          rcases hbo : c1a.inst1C body fv 0 with ⟨bodyOpen, c2⟩
          simp only [hbo] at hboW hboE hc2 h
          have hboRes : bodyOpen.toExpr.constsResolve env = true := by
            rw [hboE, hfvE]; exact Expr.constsResolve_instantiate1 hwRes.1 0 hwRes.2
          cases hr : whnfTelescopeCached fuel ctx (i + 1) n bodyOpen c2 lc uc1 with
          | error _ => simp only [hr] at h; exact nomatch h
          | ok r1 =>
            simp only [hr] at h; obtain rfl := SilentM.ok.inj h
            obtain ⟨hc', hlc', huc'⟩ := whnfTelescopeCached_ok hfa hwf hrc hnop (i + 1) n hboW hboRes hc2 hlc huc1 hr
            exact ⟨hc', hlc', huc'⟩
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
        | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch hf

private theorem checkSumIndPreFallback_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {pre : Bool} {p : InductiveShape md} {tyH₀ : HExpr md}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {r : SumIndPreRes md}
    (htyW : tyH₀.Wf) (htyRes : tyH₀.toExpr.constsResolve env = true)
    (hc : c.Ok env) (hlc : lc.Sound) (huc : uc.Sound)
    (h : checkSumIndPreFallback fuel pre ctx limit p tyH₀ c lc uc = .ok r) :
    ∃ s bs ty,
      ConstantValCheckJ J env { p.cvT with type := ty } r.cvTa ∧
      r.cvTa.type.stripPis (p.nP + p.nIdx) = some (bs, .sort s) ∧
      r.p₁ = p.withSort s ∧
      r.tyH.Wf ∧ r.tyH.toExpr = r.cvTa.type ∧
      r.cache.Ok env ∧ r.lc.Sound ∧ r.uc.Sound := by
  unfold checkSumIndPreFallback at h
  cases hwt : whnfTelescopeCached fuel ctx 0 (p.nP + p.nIdx) tyH₀ c lc uc with
  | error _ => simp only [hwt] at h; exact nomatch h
  | ok wt =>
    simp only [hwt] at h
    obtain ⟨hc1, hlc1, huc1⟩ := whnfTelescopeCached_ok hfa hwf hrc hnop 0 (p.nP + p.nIdx) htyW htyRes hc hlc huc hwt
    cases hccv : checkConstantValCached fuel pre ctx limit
        { p.cvT with type := closeTelescope wt.bs 0 (.sort wt.sort) } wt.cache wt.lc wt.uc with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok r2 =>
      simp only [hccv] at h
      obtain ⟨type', hcvEq, hty'W, hty'E, hc2, hlc2, huc2, hcvJ⟩ :=
        checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hc1 hlc1 huc1 hccv
      rw [stripPisFO_eq] at h
      cases hst : r2.cv.type.stripPis (p.nP + p.nIdx) with
      | none => simp only [hst] at h; exact nomatch h
      | some pr =>
        obtain ⟨bs, tbody⟩ := pr
        simp only [hst] at h
        rw [exprEqFO_eq] at h
        by_cases heq : (tbody == .sort wt.sort) = true
        case neg => rw [ite_eq_right heq] at h; exact nomatch h
        rw [ite_eq_left heq] at h
        obtain rfl := SilentM.ok.inj h
        have htb : tbody = .sort wt.sort := beq_iff_eq.mp heq
        exact ⟨wt.sort, bs, closeTelescope wt.bs 0 (.sort wt.sort),
          ⟨type', hcvJ, hcvEq⟩, htb ▸ hst, inductiveShapeWithSortFO_eq p wt.sort,
          hty'W, by rw [hcvEq]; exact hty'E, hc2, hlc2, huc2⟩

private theorem checkSumIndPreCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {pre : Bool} {p : InductiveShape md}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {r : SumIndPreRes md}
    (hc : c.Ok env) (hlc : lc.Sound) (huc : uc.Sound)
    (h : checkSumIndPreCached fuel pre ctx limit p c lc uc = .ok r) :
    ∃ (cvTa₀ : ConstantVal md) (s : Level) (bs : List (Expr md × BinderMeta)),
      ConstantValCheckJ J env p.cvT cvTa₀ ∧
      (r.cvTa = cvTa₀ ∨ ∃ ty, ConstantValCheckJ J env { p.cvT with type := ty } r.cvTa) ∧
      r.cvTa.type.stripPis (p.nP + p.nIdx) = some (bs, .sort s) ∧
      r.p₁ = p.withSort s ∧
      r.tyH.Wf ∧ r.tyH.toExpr = r.cvTa.type ∧
      r.cache.Ok env ∧ r.lc.Sound ∧ r.uc.Sound := by
  unfold checkSumIndPreCached at h
  cases hccv : checkConstantValCached fuel pre ctx limit p.cvT c lc uc with
  | error _ => simp only [hccv] at h; exact nomatch h
  | ok r0 =>
    simp only [hccv] at h
    obtain ⟨type0, hcvEq0, hty0W, hty0E, hc0, hlc0, huc0, hcvJ0⟩ :=
      checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hc hlc huc hccv
    have hcvCheck0 : ConstantValCheckJ J env p.cvT r0.cv := ⟨type0, hcvJ0, hcvEq0⟩
    have hty0Res : r0.typeH.toExpr.constsResolve env = true := hty0E ▸ hcvJ0.2.2.2.2.2.2.2.2.1
    rw [stripPisFO_eq] at h
    cases hst : r0.cv.type.stripPis (p.nP + p.nIdx) with
    | none =>
      simp only [hst] at h
      obtain ⟨s, bs, ty, hcv1, hst1, hp1, htw, hte, hc1, hlc1, huc1⟩ :=
        checkSumIndPreFallback_sound hJ hfa hag hwf hrc hnop hty0W hty0Res hc0 hlc0 huc0 h
      exact ⟨r0.cv, s, bs, hcvCheck0, Or.inr ⟨ty, hcv1⟩, hst1, hp1, htw, hte, hc1, hlc1, huc1⟩
    | some pr =>
      obtain ⟨bs, tbody⟩ := pr
      simp only [hst] at h
      cases tbody with
      | sort s =>
        obtain rfl := SilentM.ok.inj h
        exact ⟨r0.cv, s, bs, hcvCheck0, Or.inl rfl, hst, inductiveShapeWithSortFO_eq p s,
          hty0W, by rw [hcvEq0]; exact hty0E, hc0, hlc0, huc0⟩
      | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ =>
        obtain ⟨s, bs', ty, hcv1, hst1, hp1, htw, hte, hc1, hlc1, huc1⟩ :=
          checkSumIndPreFallback_sound hJ hfa hag hwf hrc hnop hty0W hty0Res hc0 hlc0 huc0 h
        exact ⟨r0.cv, s, bs', hcvCheck0, Or.inr ⟨ty, hcv1⟩, hst1, hp1, htw, hte, hc1, hlc1, huc1⟩

private theorem checkStructDomsAtCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel off : Nat} {fvs doms : List (Expr md)} :
    ∀ (n : Nat) {c : CheckCache md} {lc : LiftCache md} {r : CacheLcRes md},
      c.Ok env → lc.Sound →
      checkStructDomsAtCached fuel ctx limit off fvs doms n c lc = .ok r →
      StructDomsJ J env off fvs doms n ∧ r.cache.Ok env ∧ r.lc.Sound
  | 0, c, lc, r, hc, hlc, h => by
    obtain rfl := SilentM.ok.inj h
    exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), hc, hlc⟩
  | j + 1, c, lc, r, hc, hlc, h => by
    unfold checkStructDomsAtCached at h
    cases ha : fvs[j]? with
    | none => simp only [ha] at h; exact nomatch h
    | some a =>
      simp only [ha] at h
      cases hb : doms[j]? with
      | none => simp only [hb] at h; exact nomatch h
      | some b =>
        simp only [hb] at h
        rw [exprEqFO_eq] at h
        by_cases heq : (a.fvarTypeD == b) = true
        · rw [ite_eq_left heq] at h
          have hab : a.fvarTypeD = b := beq_iff_eq.mp heq
          obtain ⟨hrest, hc', hlc'⟩ := checkStructDomsAtCached_sound hJ hfa hag hwf hrc hnop j hc hlc h
          refine ⟨fun i hi => ?_, hc', hlc'⟩
          by_cases hij : i < j
          · exact hrest i hij
          · have hje : i = j := by omega
            subst hje
            exact ⟨a, b, ha, hb, hab ▸ hJ.defeq env (off + i) a.fvarTypeD a.fvarTypeD Rules.DefEq.refl⟩
        · rw [ite_eq_right heq] at h
          obtain ⟨haW, haE, hlc1, hc1⟩ := hLiftExprIC_spec a.fvarTypeD hlc hc
          rcases hl1 : hLiftExprIC a.fvarTypeD lc c with ⟨aH, lc1, c1⟩
          simp only [hl1] at haW haE hlc1 hc1 h
          obtain ⟨hbW, hbE, hlc2, hc2⟩ := hLiftExprIC_spec b hlc1 hc1
          rcases hl2 : hLiftExprIC b lc1 c1 with ⟨bH, lc2, c2⟩
          simp only [hl2] at hbW hbE hlc2 hc2 h
          obtain ⟨hcrA, hc2a⟩ := hConstsResolveAtC_sound hag haW hc2
          rcases hrA : hConstsResolveAtC ctx limit aH c2 with ⟨okA, c2a⟩
          simp only [hrA] at hcrA hc2a h
          cases okA with
          | false => exact nomatch h
          | true =>
            obtain ⟨hcrB, hc2b⟩ := hConstsResolveAtC_sound hag hbW hc2a
            rcases hrB : hConstsResolveAtC ctx limit bH c2a with ⟨okB, c2b⟩
            simp only [hrB] at hcrB hc2b h
            cases okB with
            | false => exact nomatch h
            | true =>
              cases hde : isDefEqCached fuel ctx (off + j) aH bH c2b with
              | err => simp only [hde] at h; exact nomatch h
              | ok okD c3 =>
                simp only [hde] at h
                cases okD with
                | false => exact nomatch h
                | true =>
                  obtain ⟨hc3, hDef⟩ := isDefEqCached_sound hfa hwf hrc hnop haW hbW (hcrA rfl) (hcrB rfl) hc2b hde
                  obtain ⟨hrest, hc', hlc'⟩ := checkStructDomsAtCached_sound hJ hfa hag hwf hrc hnop j hc3 hlc2 h
                  refine ⟨fun i hi => ?_, hc', hlc'⟩
                  by_cases hij : i < j
                  · exact hrest i hij
                  · have hje : i = j := by omega
                    subst hje
                    exact ⟨a, b, ha, hb, hJ.defeq env (off + i) a.fvarTypeD b (haE ▸ hbE ▸ hDef rfl)⟩

/-! ### Direct zero-`exprMetaFO` Phase-A helper equivalence lemmas -/

private theorem natBlt_eq_decide_local (a b : Nat) : Nat.blt a b = decide (a < b) := by
  unfold Nat.blt
  cases h : Nat.ble (a + 1) b with
  | true => exact (decide_eq_true (Nat.le_of_ble_eq_true h)).symm
  | false =>
    exact (decide_eq_false (fun hlt => by
      have : Nat.ble (a + 1) b = true := Nat.ble_eq_true_of_le hlt
      rw [this] at h; exact nomatch h)).symm

private theorem natBle_eq_decide_local (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b with
  | true => exact (decide_eq_true (Nat.le_of_ble_eq_true h)).symm
  | false =>
    exact (decide_eq_false (fun hle => by
      have : Nat.ble a b = true := Nat.ble_eq_true_of_le hle
      rw [this] at h; exact nomatch h)).symm

private theorem exprInst1Direct_eq {md : Mode} (v : Expr md) :
    ∀ (e : Expr md) (d : Nat), exprInst1Direct v d e = e.instantiate1 v d
  | .bvar i, d => by
    unfold exprInst1Direct Expr.instantiate1
    simp only [natBeq_eq_beq, natBlt_eq_decide_local]
    by_cases h1 : i = d
    · subst h1; simp
    · by_cases h2 : d < i
      · simp [h1, h2]
      · simp [h1, h2, show ¬ i > d from h2]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, d => by
    simp only [exprInst1Direct, Expr.instantiate1, exprInst1Direct_eq v f d, exprInst1Direct_eq v a d]
  | .lam ty body bm, d => by
    simp only [exprInst1Direct, Expr.instantiate1, exprInst1Direct_eq v ty d,
      exprInst1Direct_eq v body (d + 1)]
  | .forallE ty body bm, d => by
    simp only [exprInst1Direct, Expr.instantiate1, exprInst1Direct_eq v ty d,
      exprInst1Direct_eq v body (d + 1)]
  | .letE ty val body lm, d => by
    simp only [exprInst1Direct, Expr.instantiate1, exprInst1Direct_eq v ty d,
      exprInst1Direct_eq v val d, exprInst1Direct_eq v body (d + 1)]
  | .proj s i sub, d => by
    simp only [exprInst1Direct, Expr.instantiate1, exprInst1Direct_eq v sub d]

private theorem exprInstListClosedDirect_eq {md : Mode} {vs : List (Expr md)} {nVs : Nat}
    (hsz : nVs = vs.length) (hcl : ∀ u ∈ vs, u.looseBVarsBounded 0 = true) :
    ∀ (e : Expr md) (d : Nat), exprInstListClosedDirect vs nVs d e = e.instantiateList vs d
  | .bvar i, d => by
    unfold exprInstListClosedDirect Expr.instantiateList
    rw [natBlt_eq_decide_local, listNthExpr?_eq_getElem?]
    by_cases hlt : i < d
    · simp [hlt]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hin : i - d < vs.length
      · simp only [List.getElem?_eq_getElem hin, dif_pos hin]
        exact (Expr.instantiateList_eq_self
          (Expr.looseBVarsBounded_mono (Nat.zero_le d) (hcl _ (List.getElem_mem hin)))).symm
      · simp only [List.getElem?_eq_none (Nat.le_of_not_lt hin), dif_neg hin, hsz]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by
    unfold exprInstListClosedDirect Expr.instantiateList; rfl
  | .app f a, d => by
    simp only [exprInstListClosedDirect, Expr.instantiateList,
      exprInstListClosedDirect_eq hsz hcl f d, exprInstListClosedDirect_eq hsz hcl a d]
  | .lam ty body bm, d => by
    simp only [exprInstListClosedDirect, Expr.instantiateList,
      exprInstListClosedDirect_eq hsz hcl ty d, exprInstListClosedDirect_eq hsz hcl body (d + 1)]
  | .forallE ty body bm, d => by
    simp only [exprInstListClosedDirect, Expr.instantiateList,
      exprInstListClosedDirect_eq hsz hcl ty d, exprInstListClosedDirect_eq hsz hcl body (d + 1)]
  | .letE ty val body lm, d => by
    simp only [exprInstListClosedDirect, Expr.instantiateList,
      exprInstListClosedDirect_eq hsz hcl ty d, exprInstListClosedDirect_eq hsz hcl val d,
      exprInstListClosedDirect_eq hsz hcl body (d + 1)]
  | .proj s i sub, d => by
    simp only [exprInstListClosedDirect, Expr.instantiateList,
      exprInstListClosedDirect_eq hsz hcl sub d]

private theorem exprLiftGoDirect_eq {md : Mode} (amount : Nat) :
    ∀ (e : Expr md) (c : Nat), exprLiftGoDirect amount c e = e.liftLooseBVars amount c
  | .bvar i, c => by
    unfold exprLiftGoDirect Expr.liftLooseBVars
    rw [natBle_eq_decide_local]
    by_cases hle : c ≤ i <;> simp [hle]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp only [exprLiftGoDirect, Expr.liftLooseBVars, exprLiftGoDirect_eq amount f c,
      exprLiftGoDirect_eq amount a c]
  | .lam ty body bm, c => by
    simp only [exprLiftGoDirect, Expr.liftLooseBVars, exprLiftGoDirect_eq amount ty c,
      exprLiftGoDirect_eq amount body (c + 1)]
  | .forallE ty body bm, c => by
    simp only [exprLiftGoDirect, Expr.liftLooseBVars, exprLiftGoDirect_eq amount ty c,
      exprLiftGoDirect_eq amount body (c + 1)]
  | .letE ty val body lm, c => by
    simp only [exprLiftGoDirect, Expr.liftLooseBVars, exprLiftGoDirect_eq amount ty c,
      exprLiftGoDirect_eq amount val c, exprLiftGoDirect_eq amount body (c + 1)]
  | .proj s i sub, c => by
    simp only [exprLiftGoDirect, Expr.liftLooseBVars, exprLiftGoDirect_eq amount sub c]

private theorem exprLiftLooseBVars_zero_local {md : Mode} :
    ∀ (e : Expr md) (c : Nat), e.liftLooseBVars 0 c = e
  | .bvar i, c => by unfold Expr.liftLooseBVars; split <;> simp
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp only [Expr.liftLooseBVars, exprLiftLooseBVars_zero_local f c, exprLiftLooseBVars_zero_local a c]
  | .lam ty b m, c => by
    simp only [Expr.liftLooseBVars, exprLiftLooseBVars_zero_local ty c, exprLiftLooseBVars_zero_local b (c + 1)]
  | .forallE ty b m, c => by
    simp only [Expr.liftLooseBVars, exprLiftLooseBVars_zero_local ty c, exprLiftLooseBVars_zero_local b (c + 1)]
  | .letE ty v b m, c => by
    simp only [Expr.liftLooseBVars, exprLiftLooseBVars_zero_local ty c,
      exprLiftLooseBVars_zero_local v c, exprLiftLooseBVars_zero_local b (c + 1)]
  | .proj _ _ s, c => by
    simp only [Expr.liftLooseBVars, exprLiftLooseBVars_zero_local s c]

private theorem exprLiftDirect_eq {md : Mode} (amount c : Nat) (e : Expr md) :
    exprLiftDirect amount c e = e.liftLooseBVars amount c := by
  unfold exprLiftDirect
  by_cases h0 : amount = 0
  · subst h0; simp [exprLiftLooseBVars_zero_local]
  · simp [natBeq_eq_beq, h0, exprLiftGoDirect_eq]

private theorem mapLiftLooseBVarsDirect_eq {md : Mode} (amount cutoff : Nat) :
    ∀ (es : List (Expr md)),
      mapLiftLooseBVarsDirect amount cutoff es = es.map (Expr.liftLooseBVars amount cutoff)
  | [] => rfl
  | e :: rest => by
    simp only [mapLiftLooseBVarsDirect, List.map_cons, exprLiftDirect_eq,
      mapLiftLooseBVarsDirect_eq amount cutoff rest]

private theorem exprInst1LiftDirect_eq {md : Mode} (v : Expr md) :
    ∀ (e : Expr md) (d : Nat), exprInst1LiftDirect v d e = e.instantiate1Lift v d
  | .bvar i, d => by
    unfold exprInst1LiftDirect Expr.instantiate1Lift
    simp only [natBeq_eq_beq, natBlt_eq_decide_local, exprLiftDirect_eq]
    by_cases h1 : i = d
    · subst h1; simp
    · by_cases h2 : d < i
      · simp [h1, h2]
      · simp [h1, h2, show ¬ i > d from h2]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, d => by
    simp only [exprInst1LiftDirect, Expr.instantiate1Lift, exprInst1LiftDirect_eq v f d,
      exprInst1LiftDirect_eq v a d]
  | .lam ty body bm, d => by
    simp only [exprInst1LiftDirect, Expr.instantiate1Lift, exprInst1LiftDirect_eq v ty d,
      exprInst1LiftDirect_eq v body (d + 1)]
  | .forallE ty body bm, d => by
    simp only [exprInst1LiftDirect, Expr.instantiate1Lift, exprInst1LiftDirect_eq v ty d,
      exprInst1LiftDirect_eq v body (d + 1)]
  | .letE ty val body lm, d => by
    simp only [exprInst1LiftDirect, Expr.instantiate1Lift, exprInst1LiftDirect_eq v ty d,
      exprInst1LiftDirect_eq v val d, exprInst1LiftDirect_eq v body (d + 1)]
  | .proj s i sub, d => by
    simp only [exprInst1LiftDirect, Expr.instantiate1Lift, exprInst1LiftDirect_eq v sub d]

private theorem exprAbstract1Direct_eq {md : Mode} (d : Nat) :
    ∀ (e : Expr md) (k : Nat), exprAbstract1Direct d k e = e.abstract1 d k
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar idx _, k => by
    unfold exprAbstract1Direct Expr.abstract1
    simp only [natBeq_eq_beq]; by_cases h : idx = d <;> simp [h]
  | .app f a, k => by
    simp only [exprAbstract1Direct, Expr.abstract1, exprAbstract1Direct_eq d f k,
      exprAbstract1Direct_eq d a k]
  | .lam ty body bm, k => by
    simp only [exprAbstract1Direct, Expr.abstract1, exprAbstract1Direct_eq d ty k,
      exprAbstract1Direct_eq d body (k + 1)]
  | .forallE ty body bm, k => by
    simp only [exprAbstract1Direct, Expr.abstract1, exprAbstract1Direct_eq d ty k,
      exprAbstract1Direct_eq d body (k + 1)]
  | .letE ty val body lm, k => by
    simp only [exprAbstract1Direct, Expr.abstract1, exprAbstract1Direct_eq d ty k,
      exprAbstract1Direct_eq d val k, exprAbstract1Direct_eq d body (k + 1)]
  | .proj s i sub, k => by
    simp only [exprAbstract1Direct, Expr.abstract1, exprAbstract1Direct_eq d sub k]

private theorem exprHasLooseBVarDirect_eq {md : Mode} :
    ∀ (e : Expr md) (i : Nat), exprHasLooseBVarDirect i e = e.hasLooseBVar i
  | .bvar j, i => by
    unfold exprHasLooseBVarDirect Expr.hasLooseBVar
    rw [natBeq_eq_beq]
    by_cases h : j = i
    · subst h; rfl
    · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, i => by
    simp only [exprHasLooseBVarDirect, Expr.hasLooseBVar, exprHasLooseBVarDirect_eq f i,
      exprHasLooseBVarDirect_eq a i]
  | .lam ty b _, i => by
    simp only [exprHasLooseBVarDirect, Expr.hasLooseBVar, exprHasLooseBVarDirect_eq ty i,
      exprHasLooseBVarDirect_eq b (i + 1)]
  | .forallE ty b _, i => by
    simp only [exprHasLooseBVarDirect, Expr.hasLooseBVar, exprHasLooseBVarDirect_eq ty i,
      exprHasLooseBVarDirect_eq b (i + 1)]
  | .letE ty v b _, i => by
    simp only [exprHasLooseBVarDirect, Expr.hasLooseBVar, exprHasLooseBVarDirect_eq ty i,
      exprHasLooseBVarDirect_eq v i, exprHasLooseBVarDirect_eq b (i + 1)]
  | .proj _ _ sub, i => by
    simp only [exprHasLooseBVarDirect, Expr.hasLooseBVar, exprHasLooseBVarDirect_eq sub i]

private theorem openPisAtFvarsAccDirect_eq {md : Mode} :
    ∀ (n : Nat) (e : Expr md) (i : Nat) (fvsRev : List (Expr md)) (nVs : Nat),
      nVs = fvsRev.length →
      (∀ u ∈ fvsRev, ∃ idx ty, u = .fvar idx ty) →
      openPisAtFvarsAccDirect n e i fvsRev nVs = openPisAtFvars n (e.instantiateList fvsRev 0) i
  | 0, e, i, fvsRev, nVs, hsz, hfvs => by
    have hcl : ∀ u ∈ fvsRev, u.looseBVarsBounded 0 = true := fun u hu => by
      obtain ⟨_, _, rfl⟩ := hfvs u hu; rfl
    unfold openPisAtFvarsAccDirect openPisAtFvars
    by_cases h0 : nVs = 0
    · have hnil : fvsRev = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h0; subst hnil
      simp [Expr.instantiateList_nil]
    · simp only [natBeq_eq_beq, h0, beq_iff_eq, ↓reduceIte, exprInstListClosedDirect_eq hsz hcl]
  | n + 1, e, i, fvsRev, nVs, hsz, hfvs => by
    have hcl : ∀ u ∈ fvsRev, u.looseBVarsBounded 0 = true := fun u hu => by
      obtain ⟨_, _, rfl⟩ := hfvs u hu; rfl
    cases e with
    | forallE dom body bm =>
      unfold openPisAtFvarsAccDirect
      dsimp only
      have hdom : (if Nat.beq nVs 0 then dom else exprInstListClosedDirect fvsRev nVs 0 dom) =
          dom.instantiateList fvsRev 0 := by
        by_cases h0 : nVs = 0
        · have hnil : fvsRev = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst h0; subst hnil; simp [Expr.instantiateList_nil]
        · simp only [natBeq_eq_beq, h0, beq_iff_eq, ↓reduceIte, exprInstListClosedDirect_eq hsz hcl]
      rw [hdom]
      let dom' := dom.instantiateList fvsRev 0
      let fv := Expr.fvar i dom'
      have hsz' : nVs + 1 = (fv :: fvsRev).length := by simp [hsz]
      have hfvs' : ∀ u ∈ fv :: fvsRev, ∃ idx ty, u = .fvar idx ty := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact ⟨i, dom', rfl⟩
        · exact hfvs u hmem
      have ih := openPisAtFvarsAccDirect_eq n body (i + 1) (fv :: fvsRev) (nVs + 1) hsz' hfvs'
      rw [Expr.instantiateList_cons] at ih
      rw [ih]
      simp only [Expr.instantiateList, openPisAtFvars, dom', fv]
      cases openPisAtFvars n ((body.instantiateList fvsRev 1).instantiate1 (Expr.fvar i (dom.instantiateList fvsRev 0)) 0) (i + 1) <;> rfl
    | bvar j =>
      unfold openPisAtFvarsAccDirect Expr.instantiateList
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      by_cases hin : j < fvsRev.length
      · rw [dif_pos hin]
        obtain ⟨idx, ty, hfv⟩ := hfvs fvsRev[j] (List.getElem_mem hin)
        rw [hfv, Expr.instantiateList_eq_self rfl]; rfl
      · rw [dif_neg hin]; rfl
    | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      unfold openPisAtFvarsAccDirect Expr.instantiateList openPisAtFvars; rfl

private theorem openPisAtFvarsDirect_eq {md : Mode} (n : Nat) (e : Expr md) (i : Nat) :
    openPisAtFvarsDirect n e i = openPisAtFvars n e i := by
  unfold openPisAtFvarsDirect
  rw [openPisAtFvarsAccDirect_eq n e i [] 0 rfl (fun _ h => nomatch h), Expr.instantiateList_nil]

private theorem instPisAtDirect_eq {md : Mode} :
    ∀ (as : List (Expr md)) (e : Expr md), instPisAtDirect as e = e.instPisAt as
  | [], e => rfl
  | a :: as, e => by
    cases e with
    | forallE dom body bm =>
      unfold instPisAtDirect Expr.instPisAt; dsimp only
      rw [exprInst1Direct_eq, instPisAtDirect_eq as (body.instantiate1 a 0)]
      cases (body.instantiate1 a 0).instPisAt as <;> rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rfl

private theorem instLamsAtDirect_eq {md : Mode} :
    ∀ (as : List (Expr md)) (e : Expr md), instLamsAtDirect as e = e.instLamsAt as
  | [], e => rfl
  | a :: as, e => by
    cases e with
    | lam dom body bm =>
      unfold instLamsAtDirect Expr.instLamsAt; dsimp only
      rw [exprInst1Direct_eq, instLamsAtDirect_eq as (body.instantiate1 a 0)]
      cases (body.instantiate1 a 0).instLamsAt as <;> rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rfl

private theorem instPisAtLiftDirect_eq_fo {md : Mode} :
    ∀ (as : List (Expr md)) (e : Expr md), instPisAtLiftDirect as e = instPisAtLiftFO as e
  | [], _ => rfl
  | a :: as, e => by
    cases e with
    | forallE dom body bm =>
      unfold instPisAtLiftDirect instPisAtLiftFO; dsimp only
      rw [exprInst1LiftDirect_eq, instantiate1LiftFO_eq, instPisAtLiftDirect_eq_fo as]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rfl

private theorem structProjBodiesGoDirect_eq_fo {md : Mode} (T : Key md) :
    ∀ (k i : Nat) (e : Expr md), structProjBodiesGoDirect T k i e = structProjBodiesGoFO T k i e
  | 0, _, _ => rfl
  | k + 1, i, e => by
    cases e with
    | forallE fdom body bm =>
      unfold structProjBodiesGoDirect structProjBodiesGoFO; dsimp only
      rw [exprInst1LiftDirect_eq, instantiate1LiftFO_eq, structProjBodiesGoDirect_eq_fo T k (i + 1)]
      rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rfl

private theorem structProjBodiesDirect_eq {md : Mode} (T : Key md) (nP nF : Nat) (cty : Expr md) :
    structProjBodiesDirect T nP nF cty = structProjBodies T nP nF cty := by
  have h : structProjBodiesDirect T nP nF cty = structProjBodiesFO T nP nF cty := by
    unfold structProjBodiesDirect structProjBodiesFO
    rw [instPisAtLiftDirect_eq_fo]
    cases instPisAtLiftFO (mkBVarDescAcc (nP + 1) nP []) cty with
    | none => rfl
    | some r => dsimp only; rw [structProjBodiesGoDirect_eq_fo]; rfl
  exact h.trans (structProjBodiesFO_eq T nP nF cty)

private theorem hasLooseBVarFO_eq_spec {md : Mode} :
    ∀ (e : Expr md) (i : Nat), hasLooseBVarFO i e = e.hasLooseBVar i
  | e, i => by
    have hb : ∀ (e : Expr md) (i : Nat), hasLooseBVarFO i e = e.hasLooseBVarB i := by
      intro e
      induction e with
      | bvar j =>
        intro i; unfold hasLooseBVarFO Expr.hasLooseBVarB
        rw [bvarBoundFO_eq, Expr.bvarB_eq]
        by_cases hle : (Expr.bvar (md := md) j).bvarBound ≤ i
        · rw [if_pos (Nat.ble_eq_true_of_le hle), if_pos hle]
        · rw [if_neg (fun h => hle (Nat.le_of_ble_eq_true h)), if_neg hle]; dsimp only; exact natBeq_eq_beq i j
      | fvar _ _ | sort _ | const _ _ | lit _ =>
        intro i; unfold hasLooseBVarFO Expr.hasLooseBVarB
        rw [bvarBoundFO_eq, Expr.bvarB_eq]
        have h0 : (0 : Nat) ≤ i := Nat.zero_le i
        simp [Nat.ble_eq_true_of_le h0, Expr.bvarBound]
      | app f a ihf iha =>
        intro i; unfold hasLooseBVarFO Expr.hasLooseBVarB
        rw [bvarBoundFO_eq, Expr.bvarB_eq]
        by_cases hle : (Expr.app f a).bvarBound ≤ i
        · rw [if_pos (Nat.ble_eq_true_of_le hle), if_pos hle]
        · rw [if_neg (fun h => hle (Nat.le_of_ble_eq_true h)), if_neg hle]; dsimp only; rw [ihf i, iha i]
      | lam ty b m iht ihb =>
        intro i; unfold hasLooseBVarFO Expr.hasLooseBVarB
        rw [bvarBoundFO_eq, Expr.bvarB_eq]
        by_cases hle : (Expr.lam ty b m).bvarBound ≤ i
        · rw [if_pos (Nat.ble_eq_true_of_le hle), if_pos hle]
        · rw [if_neg (fun h => hle (Nat.le_of_ble_eq_true h)), if_neg hle]; dsimp only; rw [iht i, ihb (i + 1)]
      | forallE ty b m iht ihb =>
        intro i; unfold hasLooseBVarFO Expr.hasLooseBVarB
        rw [bvarBoundFO_eq, Expr.bvarB_eq]
        by_cases hle : (Expr.forallE ty b m).bvarBound ≤ i
        · rw [if_pos (Nat.ble_eq_true_of_le hle), if_pos hle]
        · rw [if_neg (fun h => hle (Nat.le_of_ble_eq_true h)), if_neg hle]; dsimp only; rw [iht i, ihb (i + 1)]
      | letE ty v b m iht ihv ihb =>
        intro i; unfold hasLooseBVarFO Expr.hasLooseBVarB
        rw [bvarBoundFO_eq, Expr.bvarB_eq]
        by_cases hle : (Expr.letE ty v b m).bvarBound ≤ i
        · rw [if_pos (Nat.ble_eq_true_of_le hle), if_pos hle]
        · rw [if_neg (fun h => hle (Nat.le_of_ble_eq_true h)), if_neg hle]; dsimp only; rw [iht i, ihv i, ihb (i + 1)]
      | proj s k sub ihs =>
        intro i; unfold hasLooseBVarFO Expr.hasLooseBVarB
        rw [bvarBoundFO_eq, Expr.bvarB_eq]
        by_cases hle : (Expr.proj s k sub).bvarBound ≤ i
        · rw [if_pos (Nat.ble_eq_true_of_le hle), if_pos hle]
        · rw [if_neg (fun h => hle (Nat.le_of_ble_eq_true h)), if_neg hle]; dsimp only; rw [ihs i]
    exact (hb e i).trans (Expr.hasLooseBVarB_eq i e)

private theorem structUsedLaterDirect_eq_fo {md : Mode} (cty : Expr md) (nP j : Nat) :
    structUsedLaterDirect cty nP j = structUsedLaterFO cty nP j := by
  unfold structUsedLaterDirect structUsedLaterFO
  cases stripPisFO (nP + j + 1) cty with
  | none => rfl
  | some p => dsimp only; rw [exprHasLooseBVarDirect_eq, hasLooseBVarFO_eq_spec]

private theorem structProjGuardFoldDirect_eq_fo {md : Mode} (cty : Expr md) (nP : Nat)
    (sorts : List Level) (base : Level) :
    ∀ j, structProjGuardFoldDirect cty nP sorts base j = structProjGuardFold cty nP sorts base j
  | 0 => rfl
  | j + 1 => by
    unfold structProjGuardFoldDirect structProjGuardFold
    rw [structProjGuardFoldDirect_eq_fo cty nP sorts base j, structUsedLaterDirect_eq_fo]

private theorem structProjGuardsAccDirect_eq_fo {md : Mode} (cty : Expr md) (nP : Nat)
    (sorts : List Level) :
    ∀ i acc, structProjGuardsAccDirect cty nP sorts i acc = structProjGuardsAcc cty nP sorts i acc
  | 0, _ => rfl
  | i + 1, acc => by
    unfold structProjGuardsAccDirect structProjGuardsAcc
    rw [structProjGuardFoldDirect_eq_fo, structProjGuardsAccDirect_eq_fo cty nP sorts i]

private theorem structProjGuardsDirect_eq {md : Mode} (cty : Expr md) (nP nF : Nat)
    (sorts : List Level) :
    structProjGuardsDirect cty nP nF sorts = structProjGuards cty nP nF sorts :=
  (structProjGuardsAccDirect_eq_fo cty nP sorts nF []).trans (structProjGuardsFO_eq cty nP nF sorts)

private theorem recCtorKindsAccDirect_eq_fo {md : Mode} (T : Key md) (lps : List LevelParam)
    (nP nIdx : Nat) (cty : Expr md) (cbs : List (Expr md × BinderMeta)) :
    ∀ i acc, recCtorKindsAccDirect T lps nP nIdx cty cbs i acc = recCtorKindsAcc T lps nP nIdx cty cbs i acc
  | 0, _ => rfl
  | i + 1, acc => by
    unfold recCtorKindsAccDirect recCtorKindsAcc
    simp only [structUsedLaterDirect_eq_fo]
    exact recCtorKindsAccDirect_eq_fo T lps nP nIdx cty cbs i _

private theorem mapRecCtorKindsDirect_eq_fo {md : Mode} (T : Key md) (lps : List LevelParam)
    (nP nIdx : Nat) :
    ∀ cs, mapRecCtorKindsDirect T lps nP nIdx cs = mapRecCtorKinds T lps nP nIdx cs
  | [] => rfl
  | c :: rest => by
    unfold mapRecCtorKindsDirect mapRecCtorKinds recCtorKindsDirect recCtorKindsFO
    cases stripPisFO (nP + c.2) c.1.type with
    | none => rfl
    | some p =>
      dsimp only
      rw [recCtorKindsAccDirect_eq_fo, mapRecCtorKindsDirect_eq_fo T lps nP nIdx rest]
      rfl

private theorem classifyFixKindsDirect_eq {md : Mode} (T : Key md) (lps : List LevelParam)
    (nP nIdx : Nat) (ctorsA : List (ConstantVal md × Nat)) :
    classifyFixKindsDirect T lps nP nIdx ctorsA =
      (classifyFixKinds T lps nP nIdx ctorsA : SilentM md (List (List RecFieldKind))) := by
  have h : classifyFixKindsDirect T lps nP nIdx ctorsA = classifyFixKindsFast T lps nP nIdx ctorsA := by
    unfold classifyFixKindsDirect classifyFixKindsFast
    rw [mapRecCtorKindsDirect_eq_fo]
    rfl
  exact h.trans (classifyFixKindsFast_eq T lps nP nIdx ctorsA)

private theorem structMinorTyRDirect_eq_fo {md : Mode} (C : Key md) (lps : List LevelParam)
    (nP nF o : Nat) (pw : PropWhen) (cty : Expr md) (recIdx : List Nat) :
    structMinorTyRDirect C lps nP nF o pw cty recIdx = structMinorTyRFast C lps nP nF o pw cty recIdx := by
  unfold structMinorTyRDirect structMinorTyRFast
  simp only [exprLiftDirect_eq, liftLooseBVarsFO_eq, mapLiftLooseBVarsDirect_eq, mapLiftLooseBVars_eq]
  rfl

private theorem structMinorsPisRDirect_eq_fo {md : Mode} (lps : List LevelParam) (nP : Nat)
    (pw : PropWhen) :
    ∀ (cs : List (Key md × Nat × Expr md × List Nat)) (o : Nat) (body : Expr md),
      structMinorsPisRDirect lps nP pw cs o body = structMinorsPisRFast lps nP pw cs o body
  | [], _, _ => rfl
  | (C, nF, cty, recIdx) :: cs, o, body => by
    unfold structMinorsPisRDirect structMinorsPisRFast
    rw [structMinorTyRDirect_eq_fo]
    cases structMinorTyRFast C lps nP nF o pw cty recIdx with
    | none => rfl
    | some mty => dsimp only; rw [structMinorsPisRDirect_eq_fo lps nP pw cs (o + 1) body]; rfl

private theorem structMinorsLamsRDirect_eq_fo {md : Mode} (lps : List LevelParam) (nP : Nat)
    (pw : PropWhen) :
    ∀ (cs : List (Key md × Nat × Expr md × List Nat)) (o : Nat) (body : Expr md),
      structMinorsLamsRDirect lps nP pw cs o body = structMinorsLamsRFast lps nP pw cs o body
  | [], _, _ => rfl
  | (C, nF, cty, recIdx) :: cs, o, body => by
    unfold structMinorsLamsRDirect structMinorsLamsRFast
    rw [structMinorTyRDirect_eq_fo]
    cases structMinorTyRFast C lps nP nF o pw cty recIdx with
    | none => rfl
    | some mty => dsimp only; rw [structMinorsLamsRDirect_eq_fo lps nP pw cs (o + 1) body]; rfl

private theorem structRecTyRDirect_eq {md : Mode} (T : Key md) (lps : List LevelParam)
    (elim : LevelParam) (large : Bool) (nP nIdx : Nat) (tty : Expr md)
    (ctors : List (Key md × Nat × Expr md × List Nat)) :
    structRecTyRDirect T lps elim large nP nIdx tty ctors =
      structRecTyR T lps elim large nP nIdx tty ctors := by
  have h : structRecTyRDirect T lps elim large nP nIdx tty ctors =
      structRecTyRFast T lps elim large nP nIdx tty ctors := by
    unfold structRecTyRDirect structRecTyRFast
    simp only [exprLiftDirect_eq, liftLooseBVarsFO_eq, structMinorsPisRDirect_eq_fo]
    rfl
  exact h.trans (structRecTyRFast_eq T lps elim large nP nIdx tty ctors)

private theorem structRecRhsRDirect_eq {md : Mode} (T : Key md) (lps : List LevelParam)
    (elim : LevelParam) (large : Bool) (nP nIdx : Nat) (tty : Expr md)
    (ctors : List (Key md × Nat × Expr md × List Nat))
    (recC : Key md) (rlvls : List Level) (j : Nat) :
    structRecRhsRDirect T lps elim large nP nIdx tty ctors recC rlvls j =
      structRecRhsR T lps elim large nP nIdx tty ctors recC rlvls j := by
  have h : structRecRhsRDirect T lps elim large nP nIdx tty ctors recC rlvls j =
      structRecRhsRFast T lps elim large nP nIdx tty ctors recC rlvls j := by
    unfold structRecRhsRDirect structRecRhsRFast
    simp only [exprLiftDirect_eq, liftLooseBVarsFO_eq, structMinorsLamsRDirect_eq_fo]
    rfl
  exact h.trans (structRecRhsRFast_eq T lps elim large nP nIdx tty ctors recC rlvls j)

private theorem nativeRulePrefixOkDirect_eq_fo {md : Mode} (recTy : Expr md) (nP n j nF : Nat)
    (rhs : Expr md) :
    nativeRulePrefixOkDirect recTy nP n j nF rhs = nativeRulePrefixOkFast recTy nP n j nF rhs := by
  unfold nativeRulePrefixOkDirect nativeRulePrefixOkFast
  simp only [exprLiftDirect_eq, liftLooseBVarsFO_eq]
  rfl

private theorem nativeRulesOkAtDirect_eq_fo {md : Mode} (recC : Key md) (rlvls : List Level)
    (pw : PropWhen) (nP n : Nat) (cs : List (ConstantVal md × Nat))
    (kinds : List (List RecFieldKind)) (rhss : List (Expr md)) (recTy : Expr md) :
    ∀ j, nativeRulesOkAtDirect recC rlvls pw nP n cs kinds rhss recTy j =
      nativeRulesOkAtFast recC rlvls pw nP n cs kinds rhss recTy j
  | 0 => rfl
  | j + 1 => by
    unfold nativeRulesOkAtDirect nativeRulesOkAtFast
    rw [nativeRulesOkAtDirect_eq_fo recC rlvls pw nP n cs kinds rhss recTy j]
    simp only [nativeRulePrefixOkDirect_eq_fo]
    rfl

private theorem nativeRulesOkDirect_eq {md : Mode} (recC : Key md) (rlvls : List Level)
    (pw : PropWhen) (nP n : Nat) (cs : List (ConstantVal md × Nat))
    (kinds : List (List RecFieldKind)) (rhss : List (Expr md)) (recTy : Expr md) :
    nativeRulesOkDirect recC rlvls pw nP n cs kinds rhss recTy =
      nativeRulesOk recC rlvls pw nP n cs kinds rhss recTy := by
  have h : nativeRulesOkDirect recC rlvls pw nP n cs kinds rhss recTy =
      nativeRulesOkFast recC rlvls pw nP n cs kinds rhss recTy := by
    unfold nativeRulesOkDirect nativeRulesOkFast
    rw [nativeRulesOkAtDirect_eq_fo]
  exact h.trans (nativeRulesOkFast_eq recC rlvls pw nP n cs kinds rhss recTy)

private theorem instSpineDirect_eq {md : Mode} :
    ∀ (vs : List (Expr md)) (t : Nat) (e : Expr md),
      instSpineDirect vs t e = Expr.instSpine vs t e
  | [], _, _ => rfl
  | a :: as, t, e => by
    unfold instSpineDirect Expr.instSpine
    rw [exprInst1Direct_eq, instSpineDirect_eq as (t - 1)]

private theorem mapInstSpineBlockDirect_eq {md : Mode} (blockNames : List (Key md))
    (vals : List (Expr md)) (top : Nat) :
    ∀ ps, mapInstSpineBlockDirect blockNames vals top ps =
      ps.map (fun p => Expr.instSpine vals top (p.renameConsts (fun n => if blockNames.contains n then auxKey n .model else n)))
  | [] => rfl
  | p :: rest => by
    unfold mapInstSpineBlockDirect
    rw [instSpineDirect_eq, renameConstsBlock_eq, mapInstSpineBlockDirect_eq blockNames vals top rest]
    rfl

private theorem mapInstSpinePlainDirect_eq {md : Mode} (vals : List (Expr md)) (top : Nat) :
    ∀ ps, mapInstSpinePlainDirect vals top ps = ps.map (fun p => Expr.instSpine vals top p)
  | [] => rfl
  | p :: rest => by
    unfold mapInstSpinePlainDirect
    rw [instSpineDirect_eq, mapInstSpinePlainDirect_eq vals top rest]
    rfl

private theorem normPosDomCached_ok {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {T : Key md} :
    ∀ (d n : Nat) {e : Expr md} {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md}
      {r : NormPosDomRes md},
      c.Ok env → lc.Sound → uc.Sound →
      normPosDomCached fuel ctx limit T d n e c lc uc = .ok r →
      r.cache.Ok env ∧ r.lc.Sound ∧ r.uc.Sound
  | _, 0, _, _, _, _, _, _, _, _, h => nomatch h
  | d, n + 1, e, c, lc, uc, r, hc, hlc, huc, h => by
    unfold normPosDomCached at h
    by_cases hm : (!exprMentionsConstFO T e) = true
    · rw [ite_eq_left hm] at h; obtain rfl := SilentM.ok.inj h; exact ⟨hc, hlc, huc⟩
    · rw [ite_eq_right hm] at h
      obtain ⟨heW, heE, hlc1, hc1⟩ := hLiftExprIC_spec e hlc hc
      rcases hl : hLiftExprIC e lc c with ⟨eH, lc1, c1⟩
      simp only [hl] at heW heE hlc1 hc1 h
      obtain ⟨hcr, hc1a⟩ := hConstsResolveAtC_sound hag heW hc1
      rcases hr : hConstsResolveAtC ctx limit eH c1 with ⟨okE, c1a⟩
      simp only [hr] at hcr hc1a h
      cases okE with
      | false => exact nomatch h
      | true =>
        cases hw : whnfCached fuel ctx d eH c1a with
        | err => simp only [hw] at h; exact nomatch h
        | ok w c2 =>
          simp only [hw] at h
          obtain ⟨hwW, _, _, _, hc2⟩ := whnfCached_sound hfa hwf hrc hnop heW (hcr rfl) hc1a hw
          obtain ⟨_, huc1⟩ := hUnliftIfChanged_spec heW heE hwW huc
          rcases hu : hUnliftIfChanged e eH w uc with ⟨wE, uc1⟩
          simp only [hu] at huc1 h
          by_cases hm2 : (!exprMentionsConstFO T wE) = true
          · rw [ite_eq_left hm2] at h; obtain rfl := SilentM.ok.inj h; exact ⟨hc2, hlc1, huc1⟩
          · rw [ite_eq_right hm2] at h
            cases wE with
            | forallE dom body bm =>
              dsimp only at h
              by_cases hmd : exprMentionsConstFO T dom = true
              · rw [ite_eq_left hmd] at h; exact nomatch h
              · rw [ite_eq_right hmd] at h
                cases hrec : normPosDomCached fuel ctx limit T (d + 1) n
                    (exprInst1Direct (.fvar d dom) 0 body) c2 lc1 uc1 with
                | error _ => simp only [hrec] at h; exact nomatch h
                | ok r1 =>
                  simp only [hrec] at h
                  obtain ⟨hc3, hlc3, huc3⟩ := normPosDomCached_ok hfa hag hwf hrc hnop (d + 1) n hc2 hlc1 huc1 hrec
                  by_cases hch : (!r1.changed) = true
                  · rw [ite_eq_left hch] at h; obtain rfl := SilentM.ok.inj h; exact ⟨hc3, hlc3, huc3⟩
                  · rw [ite_eq_right hch] at h; obtain rfl := SilentM.ok.inj h; exact ⟨hc3, hlc3, huc3⟩
            | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
            | letE _ _ _ _ | lit _ | proj _ _ _ =>
              obtain rfl := SilentM.ok.inj h; exact ⟨hc2, hlc1, huc1⟩

private theorem normFieldDomsCached_ok {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {T : Key md} :
    ∀ (i n : Nat) {e : Expr md} {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md}
      {r : NormFieldDomsRes md},
      c.Ok env → lc.Sound → uc.Sound →
      normFieldDomsCached fuel ctx limit T i n e c lc uc = .ok r →
      r.cache.Ok env ∧ r.lc.Sound ∧ r.uc.Sound
  | _, 0, _, c, lc, uc, r, hc, hlc, huc, h => by
    obtain rfl := SilentM.ok.inj h; exact ⟨hc, hlc, huc⟩
  | i, n + 1, e, c, lc, uc, r, hc, hlc, huc, h => by
    unfold normFieldDomsCached at h
    cases e with
    | forallE dom body bm =>
      cases hd : normPosDomCached fuel ctx limit T i 1024 dom c lc uc with
      | error _ => simp only [hd] at h; exact nomatch h
      | ok rd =>
        simp only [hd] at h
        obtain ⟨hc1, hlc1, huc1⟩ := normPosDomCached_ok hfa hag hwf hrc hnop i 1024 hc hlc huc hd
        cases hr : normFieldDomsCached fuel ctx limit T (i + 1) n
            (exprInst1Direct (.fvar i dom) 0 body) rd.cache rd.lc rd.uc with
        | error _ => simp only [hr] at h; exact nomatch h
        | ok rr =>
          simp only [hr] at h; obtain rfl := SilentM.ok.inj h
          obtain ⟨hc2, hlc2, huc2⟩ := normFieldDomsCached_ok hfa hag hwf hrc hnop (i + 1) n hc1 hlc1 huc1 hr
          exact ⟨hc2, hlc2, huc2⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => exact nomatch h

private theorem normCtorValCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {pre : Bool} {T : Key md} {nP nF : Nat}
    {cvC cvCa : ConstantVal md} {cTyH : HExpr md}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {r : CheckValRes md}
    (hcv0W : cTyH.Wf) (hcv0E : cTyH.toExpr = cvCa.type)
    (hc : c.Ok env) (hlc : lc.Sound) (huc : uc.Sound)
    (h : normCtorValCached fuel pre ctx limit T nP nF cvC cvCa cTyH c lc uc = .ok r) :
    (r.cv = cvCa ∨ ∃ ty', ConstantValCheckJ J env { cvC with type := ty' } r.cv) ∧
    r.typeH.Wf ∧ r.typeH.toExpr = r.cv.type ∧
    r.cache.Ok env ∧ r.lc.Sound ∧ r.uc.Sound := by
  unfold normCtorValCached at h
  cases hst : stripPisFO nP cvCa.type with
  | none => simp only [hst] at h; exact nomatch h
  | some p =>
    simp only [hst] at h
    cases hop : openPisAtFvarsDirect nP cvCa.type 0 with
    | none => simp only [hop] at h; exact nomatch h
    | some q =>
      simp only [hop] at h
      cases hnf : normFieldDomsCached fuel ctx limit T nP nF q.2 c lc uc with
      | error _ => simp only [hnf] at h; exact nomatch h
      | ok rn =>
        simp only [hnf] at h
        obtain ⟨hc1, hlc1, huc1⟩ := normFieldDomsCached_ok hfa hag hwf hrc hnop nP nF hc hlc huc hnf
        by_cases hch : (!rn.changed) = true
        · rw [ite_eq_left hch] at h; obtain rfl := SilentM.ok.inj h
          exact ⟨Or.inl rfl, hcv0W, hcv0E, hc1, hlc1, huc1⟩
        · rw [ite_eq_right hch] at h
          by_cases heq : exprEqFO (closeTelescope (zipParamBinders q.1 p.1 ++ rn.bs) 0 rn.rest) cvCa.type = true
          · rw [ite_eq_left heq] at h; obtain rfl := SilentM.ok.inj h
            exact ⟨Or.inl rfl, hcv0W, hcv0E, hc1, hlc1, huc1⟩
          · rw [ite_eq_right heq] at h
            obtain ⟨type', hcvEq, hty'W, hty'E, hc2, hlc2, huc2, hcvJ⟩ :=
              checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hc1 hlc1 huc1 h
            exact ⟨Or.inr ⟨_, ⟨type', hcvJ, hcvEq⟩⟩, hty'W, by rw [hcvEq]; exact hty'E, hc2, hlc2, huc2⟩

private theorem checkStructFieldSortsICached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {isProp large : Bool} {s : Level} {nP : Nat} {fvs idxArgs : List (Expr md)} :
    ∀ (n : Nat) {c : CheckCache md} {lc : LiftCache md} {r : FieldSortsRes md},
      c.Ok env → lc.Sound →
      checkStructFieldSortsICached fuel ctx limit isProp large s nP fvs idxArgs n c lc = .ok r →
      FieldSortsJ J env isProp large s nP fvs idxArgs n r.sorts ∧
      (∀ i < n, ∀ fv, fvs[i]? = some fv → fv.fvarTypeD.constsResolve env = true) ∧
      r.cache.Ok env ∧ r.lc.Sound
  | 0, c, lc, r, hc, hlc, h => by
    obtain rfl := SilentM.ok.inj h
    exact ⟨⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩,
      fun _ hi => absurd hi (Nat.not_lt_zero _), hc, hlc⟩
  | j + 1, c, lc, r, hc, hlc, h => by
    unfold checkStructFieldSortsICached at h
    cases hfv : fvs[j]? with
    | none => simp only [hfv] at h; exact nomatch h
    | some fv =>
      simp only [hfv] at h
      obtain ⟨htyW, htyE, hlc1, hc1⟩ := hLiftExprIC_spec fv.fvarTypeD hlc hc
      rcases hl : hLiftExprIC fv.fvarTypeD lc c with ⟨tyH, lc1, c1⟩
      simp only [hl] at htyW htyE hlc1 hc1 h
      obtain ⟨hcrImp, hc1a⟩ := hConstsResolveAtC_sound hag htyW hc1
      rcases hcr : hConstsResolveAtC ctx limit tyH c1 with ⟨okRes, c1a⟩
      simp only [hcr] at hcrImp hc1a h
      cases okRes with
      | false => exact nomatch h
      | true =>
        have hfvRes : fv.fvarTypeD.constsResolve env = true := htyE ▸ hcrImp rfl
        cases hinf : inferCached fuel ctx (nP + j) tyH c1a with
        | err => simp only [hinf] at h; exact nomatch h
        | ok sty c2 =>
          simp only [hinf] at h
          obtain ⟨hstyW, hstyRes, hInfR, hc2⟩ := inferCached_sound hfa hwf hrc hnop htyW (hcrImp rfl) hc1a hinf
          cases hso : ensureSortCached fuel ctx (nP + j) sty c2 with
          | err => simp only [hso] at h; exact nomatch h
          | ok u c3 =>
            simp only [hso] at h
            obtain ⟨hSortR, hc3⟩ := ensureSortCached_sound hfa hwf hrc hnop hstyW hstyRes hc2 hso
            have hlvl : (isProp = false → ∀ φ, Level.eval φ u ≤ Level.eval φ s) ∧
                (isProp = true → large = true → (∀ φ, Level.eval φ u = 0) ∨ idxArgs.contains fv = true) ∧
                (match checkStructFieldSortsICached fuel ctx limit isProp large s nP fvs idxArgs j c3 lc1 with
                 | .error _ => .error ()
                 | .ok rr => .ok ⟨rr.sorts ++ [u], rr.cache, rr.lc⟩ : SilentM md (FieldSortsRes md)) = .ok r := by
              cases isProp with
              | false =>
                simp only [Bool.not_false, ↓reduceIte, levelEqFO_eq] at h
                by_cases heq : (u == s) = true
                · rw [ite_eq_left heq] at h
                  have hus : u = s := beq_iff_eq.mp heq
                  exact ⟨fun _ φ => hus ▸ Nat.le_refl _, (fun hf => nomatch hf), h⟩
                · rw [ite_eq_right heq] at h
                  cases hleq : Level.leqPure fastCheckFuel u s with
                  | none => simp only [hleq] at h; exact nomatch h
                  | some b =>
                    cases b with
                    | false => simp only [hleq] at h; exact nomatch h
                    | true =>
                      simp only [hleq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      exact ⟨fun _ => Level.leqPure_sound hleq, (fun hf => nomatch hf), h⟩
              | true =>
                cases large with
                | false =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  exact ⟨(fun hf => nomatch hf), (fun _ hf => nomatch hf), h⟩
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, levelIsZeroFO_eq,
                    exprListContainsFO_eq] at h
                  by_cases hz : (Level.isZero u || idxArgs.contains fv) = true
                  · simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    refine ⟨(fun hf => nomatch hf), fun _ _ => ?_, h⟩
                    rcases Bool.or_eq_true _ _ |>.mp hz with h0 | hc0
                    · exact Or.inl (fun φ => by
                        unfold Level.isZero at h0
                        rw [← Level.eval_simplify, of_decide_eq_true h0]; rfl)
                    · exact Or.inr hc0
                  · simp only [hz, Bool.not_false, ↓reduceIte] at h; exact nomatch h
            obtain ⟨hleq, hprop, hrestM⟩ := hlvl
            cases hrest : checkStructFieldSortsICached fuel ctx limit isProp large s nP fvs idxArgs j c3 lc1 with
            | error _ => simp only [hrest] at hrestM; exact nomatch hrestM
            | ok rr =>
              simp only [hrest] at hrestM; obtain rfl := SilentM.ok.inj hrestM
              obtain ⟨⟨hlenR, hallR⟩, hresR, hc', hlc'⟩ :=
                checkStructFieldSortsICached_sound hJ hfa hag hwf hrc hnop j hc3 hlc1 hrest
              refine ⟨⟨by simp [hlenR], fun i hi => ?_⟩, fun i hi fv' hfv' => ?_, hc', hlc'⟩
              · by_cases hij : i < j
                · obtain ⟨fv', ty', u', h1, h2, h3, h4, h5, h6⟩ := hallR i hij
                  exact ⟨fv', ty', u', h1, by rw [List.getElem?_append_left (by omega)]; exact h2,
                    h3, h4, h5, h6⟩
                · have hje : i = j := by omega
                  subst hje
                  exact ⟨fv, sty.toExpr, u, hfv,
                    by rw [List.getElem?_append_right (by omega), hlenR, Nat.sub_self]; rfl,
                    hJ.infer env (nP + i) fv.fvarTypeD sty.toExpr (htyE ▸ hInfR),
                    hJ.sort env (nP + i) sty.toExpr u hSortR, hleq, hprop⟩
              · by_cases hij : i < j
                · exact hresR i hij fv' hfv'
                · have hje : i = j := by omega
                  subst hje; rw [hfv] at hfv'; obtain rfl := Option.some.inj hfv'; exact hfvRes


private theorem annot_wscoped_cf {md : Mode} {d : Nat} {e e' : Expr md} (h : Rules.Annot d e e') :
    Expr.WScoped d e → Expr.WScoped d e' := by
  induction h with
  | bvar | fvar _ | sort | const | lit => exact id
  | app _ _ ihf iha =>
    intro hw; simp only [Expr.WScoped] at hw ⊢; exact ⟨ihf hw.1, iha hw.2⟩
  | forallE _ _ ihty ihbody =>
    intro hw; simp only [Expr.WScoped] at hw ⊢
    have hwty' := ihty hw.1
    exact ⟨hwty', WScoped.abstract1 0 (ihbody (hwty'.instantiate1 0 hw.2))⟩
  | lam _ _ ihty ihbody =>
    intro hw; simp only [Expr.WScoped] at hw ⊢
    have hwty' := ihty hw.1
    exact ⟨hwty', WScoped.abstract1 0 (ihbody (hwty'.instantiate1 0 hw.2))⟩
  | proj _ ih =>
    intro hw; simp only [Expr.WScoped] at hw ⊢; exact ih hw
  | letE _ ih =>
    intro hw; simp only [Expr.WScoped] at hw
    exact ih (Expr.WScoped.instantiate1_gen hw.2.1 0 hw.2.2)
  | letE' _ _ ihv ihb =>
    intro hw; simp only [Expr.WScoped] at hw
    exact ihb (Expr.WScoped.instantiate1_gen (ihv hw.2.1) 0 hw.2.2)

private theorem annot_lbb0_cf {md : Mode} {d : Nat} {e e' : Expr md} (h : Rules.Annot d e e') :
    e.looseBVarsBounded 0 = true → e'.looseBVarsBounded 0 = true := by
  induction h with
  | bvar | fvar _ | sort | const | lit => exact id
  | app _ _ ihf iha =>
    intro hb; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    exact ⟨ihf hb.1, iha hb.2⟩
  | forallE _ _ ihty ihbody =>
    intro hb; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    exact ⟨ihty hb.1, looseBVarsBounded_abstract1 _ 0 (ihbody (looseBVarsBounded_instantiate1 _ 0 hb.2))⟩
  | lam _ _ ihty ihbody =>
    intro hb; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    exact ⟨ihty hb.1, looseBVarsBounded_abstract1 _ 0 (ihbody (looseBVarsBounded_instantiate1 _ 0 hb.2))⟩
  | proj _ ih => exact ih
  | letE _ ih =>
    intro hb; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    exact ih (Expr.looseBVarsBounded_instantiate1_gen hb.1.2 hb.2)
  | letE' _ _ ihv ihb =>
    intro hb; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    exact ihb (Expr.looseBVarsBounded_instantiate1_gen (ihv hb.1.2) hb.2)

private theorem checkConstantValCached_wf_fields {md : Mode}
    {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {pre : Bool} {cv : ConstantVal md}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {res : CheckValRes md}
    (hc : c.Ok env) (hlc : lc.Sound) (huc : uc.Sound)
    (h : checkConstantValCached fuel pre ctx limit cv c lc uc = .ok res) :
    res.cv.name = cv.name ∧
    (env.find? res.cv.name).isNone = true ∧
    res.cv.name.isProjFnShape = false ∧
    res.cv.type.hasFvar = false ∧
    res.cv.type.allLevelParamsDefined res.cv.levelParams = true ∧
    res.cv.type.constsResolve env = true ∧
    res.cv.type.looseBVarsBounded 0 = true := by
  obtain ⟨type', hcvEq, _, _, _, _, _, hcvJ⟩ :=
    checkConstantValCached_rulesJ cfRulesPack hfa hag hwf hrc hnop hc hlc huc h
  obtain ⟨hnone, _, hpsh, _, hlb, hfv, hann, hlp, hcr, _⟩ := hcvJ
  rw [hcvEq]
  refine ⟨rfl, hnone, hpsh, ?_, hlp, hcr, annot_lbb0_cf hann hlb⟩
  exact Expr.not_hasFvar_of_fvarsBelow_zero
    ((annot_wscoped_cf hann (Expr.WScoped.of_not_hasFvar hfv)).fvarsBelow)

private theorem checkSumIndPreCached_wf_fields {md : Mode}
    {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {pre : Bool} {p : InductiveShape md}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {r : SumIndPreRes md}
    (hc : c.Ok env) (hlc : lc.Sound) (huc : uc.Sound)
    (h : checkSumIndPreCached fuel pre ctx limit p c lc uc = .ok r) :
    r.cvTa.name = p.cvT.name ∧
    (env.find? r.cvTa.name).isNone = true ∧
    r.cvTa.name.isProjFnShape = false ∧
    r.cvTa.type.hasFvar = false ∧
    r.cvTa.type.allLevelParamsDefined r.cvTa.levelParams = true ∧
    r.cvTa.type.constsResolve env = true ∧
    r.cvTa.type.looseBVarsBounded 0 = true := by
  obtain ⟨cvTa₀, _, _, hcv0, hor, _, _, _, _, _, _, _⟩ :=
    checkSumIndPreCached_sound cfRulesPack hfa hag hwf hrc hnop hc hlc huc h
  have extract : ∀ (cv0 : ConstantVal md) {cvA : ConstantVal md}, cv0.name = p.cvT.name →
      ConstantValCheckJ (cfRulesJ (md := md)) env cv0 cvA →
      cvA.name = p.cvT.name ∧ (env.find? cvA.name).isNone = true ∧ cvA.name.isProjFnShape = false ∧
      cvA.type.hasFvar = false ∧ cvA.type.allLevelParamsDefined cvA.levelParams = true ∧
      cvA.type.constsResolve env = true ∧ cvA.type.looseBVarsBounded 0 = true := by
    intro cv0 cvA hn ⟨type', ⟨hnone, _, hpsh, _, hlb, hfv, hann, hlp, hcr, _⟩, hcvA⟩
    rw [hcvA]
    refine ⟨hn, hnone, hpsh, ?_, hlp, hcr, annot_lbb0_cf hann hlb⟩
    exact Expr.not_hasFvar_of_fvarsBelow_zero
      ((annot_wscoped_cf hann (Expr.WScoped.of_not_hasFvar hfv)).fvarsBelow)
  rcases hor with rfl | ⟨ty, hcv1⟩
  · exact extract p.cvT rfl hcv0
  · exact extract { p.cvT with type := ty } rfl hcv1

private theorem checkSumCtorCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx₁ : FinalHEnv md} {limit₁ : Nat} {env₁ : Env md}
    (hfa : FinalHEnvAgree env₁ ctx₁) (hag : HEnvAgree ctx₁ limit₁ env₁)
    (hwf : EnvWF env₁) (hrc : RecCtorsResolved env₁) (hnop : ctx₁.natOps = true → NatOpGuardInv env₁)
    {fuel : Nat} {pre : Bool} {T : Key md} {lps : List LevelParam} {nP nIdx : Nat}
    {resSort : Level} {isProp large : Bool} {cvTa : ConstantVal md} {tfvs : List (Expr md)}
    {trest : Expr md} (htq : openPisAtFvars nP cvTa.type 0 = some (tfvs, trest))
    {cvC : ConstantVal md} {nF : Nat}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {r : SumCtorRes md}
    (hc : c.Ok env₁) (hlc : lc.Sound) (huc : uc.Sound)
    (h : checkSumCtorCached fuel pre ctx₁ limit₁ T lps nP nIdx resSort isProp large
      (mapFvarTypeD tfvs) cvC nF c lc uc = .ok r) :
    r.ctorH.nF = nF ∧
    r.ctorH.typeH.Wf ∧ r.ctorH.typeH.toExpr = r.ctorH.cv.type ∧
    r.ctorH.cv.name = cvC.name ∧
    (env₁.find? r.ctorH.cv.name).isNone = true ∧
    r.ctorH.cv.name.isProjFnShape = false ∧
    r.ctorH.cv.type.hasFvar = false ∧
    r.ctorH.cv.type.allLevelParamsDefined r.ctorH.cv.levelParams = true ∧
    r.ctorH.cv.type.constsResolve env₁ = true ∧
    r.ctorH.cv.type.looseBVarsBounded 0 = true ∧
    SumCtorRunJ J env₁ env₁ T lps nP nIdx resSort isProp large cvC nF cvTa r.ctorH.cv r.sorts ∧
    r.cache.Ok env₁ ∧ r.lc.Sound ∧ r.uc.Sound := by
  unfold checkSumCtorCached at h
  cases hccv : checkConstantValCached fuel pre ctx₁ limit₁ cvC c lc uc with
  | error _ => simp only [hccv] at h; exact nomatch h
  | ok r0 =>
    simp only [hccv] at h
    obtain ⟨type0, hcvEq0, hty0W, hty0E, hc0, hlc0, huc0, hcvJ0⟩ :=
      checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hc hlc huc hccv
    have hwf0 := checkConstantValCached_wf_fields hfa hag hwf hrc hnop hc hlc huc hccv
    cases hnorm : normCtorValCached fuel pre ctx₁ limit₁ T nP nF cvC r0.cv r0.typeH r0.cache r0.lc r0.uc with
    | error _ => simp only [hnorm] at h; exact nomatch h
    | ok r1 =>
      simp only [hnorm] at h
      obtain ⟨hnormJ, hty1W, hty1E, hc1, hlc1, huc1⟩ :=
        normCtorValCached_sound hJ hfa hag hwf hrc hnop hty0W (by rw [hcvEq0]; exact hty0E) hc0 hlc0 huc0 hnorm
      have hwf1 : r1.cv.name = cvC.name ∧ (env₁.find? r1.cv.name).isNone = true ∧
          r1.cv.name.isProjFnShape = false ∧ r1.cv.type.hasFvar = false ∧
          r1.cv.type.allLevelParamsDefined r1.cv.levelParams = true ∧
          r1.cv.type.constsResolve env₁ = true ∧ r1.cv.type.looseBVarsBounded 0 = true := by
        obtain ⟨hnormR, _, _, _, _, _⟩ :=
          normCtorValCached_sound cfRulesPack hfa hag hwf hrc hnop hty0W
            (by rw [hcvEq0]; exact hty0E) hc0 hlc0 huc0 hnorm
        rcases hnormR with heq | ⟨ty', ⟨type', ⟨hnone, _, hpsh, _, hlb, hfv, hann, hlp, hcr, _⟩, heq⟩⟩
        · rw [heq]; exact hwf0
        · rw [heq]
          exact ⟨rfl, hnone, hpsh,
            Expr.not_hasFvar_of_fvarsBelow_zero ((annot_wscoped_cf hann (Expr.WScoped.of_not_hasFvar hfv)).fvarsBelow),
            hlp, hcr, annot_lbb0_cf hann hlb⟩
      rw [stripPisFO_eq] at h
      cases hst : r1.cv.type.stripPis (nP + nF) with
      | none => simp only [hst] at h; exact nomatch h
      | some pr =>
        obtain ⟨cbs, cbody⟩ := pr
        simp only [hst] at h
        rw [structCtorResidOkFO_eq] at h
        by_cases hres : structCtorResidOk T lps nP nF nIdx cbody = true
        case neg => simp [hres] at h
        simp only [hres, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        simp only [structCtorResidOk, Bool.and_eq_true, beq_iff_eq] at hres
        obtain ⟨⟨hfn, hlen⟩, htake⟩ := hres
        obtain ⟨es, hes, hesLen⟩ := residual_shape hfn htake hlen
        rw [openPisAtFvarsDirect_eq] at h
        cases hcq : openPisAtFvars nP r1.cv.type 0 with
        | none => simp only [hcq] at h; exact nomatch h
        | some cq =>
          simp only [hcq] at h
          cases hdom : checkStructDomsAtCached fuel ctx₁ limit₁ 0 cq.1 (mapFvarTypeD tfvs) nP r1.cache r1.lc with
          | error _ => simp only [hdom] at h; exact nomatch h
          | ok r2 =>
            simp only [hdom] at h
            obtain ⟨hdomJ, hc2, hlc2⟩ := checkStructDomsAtCached_sound hJ hfa hag hwf hrc hnop nP hc1 hlc1 hdom
            rw [mapFvarTypeD_eq] at hdomJ
            rw [openPisAtFvarsDirect_eq] at h
            cases hxq : openPisAtFvars nF cq.2 nP with
            | none => simp only [hxq] at h; exact nomatch h
            | some xq =>
              simp only [hxq] at h
              simp only [Expr.getAppArgsFast_eq, exprEqFO_eq, levelParamsToLevels_eq,
                exprListEqFO_eq, natBeq_eq_beq] at h
              by_cases g2 : ((xq.2.getAppFn == Expr.const T (lps.map .param)) &&
                  (xq.2.getAppArgs.take nP == cq.1) && (xq.2.getAppArgs.length == nP + nIdx)) = true
              case neg => simp [g2] at h
              simp only [g2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              simp only [Bool.and_eq_true, beq_iff_eq] at g2
              obtain ⟨⟨hxfn, hxtake⟩, hxlen⟩ := g2
              have hxShape : xq.2 = Expr.mkAppN (.const T (lps.map .param)) (cq.1 ++ xq.2.getAppArgs.drop nP) := by
                rw [← hxtake, List.take_append_drop, ← hxfn, Expr.mkAppN_getApp]
              have hxLenDrop : (xq.2.getAppArgs.drop nP).length = nIdx := by
                rw [List.length_drop, hxlen]; omega
              obtain ⟨hidxImp, hc2a, hlc2a⟩ := hAllExprsResolveAtCLift_sound hag (xq.2.getAppArgs.drop nP) r2.cache r2.lc hc2 hlc2
              rcases hrIdx : hAllExprsResolveAtCLift ctx₁ limit₁ (xq.2.getAppArgs.drop nP) r2.cache r2.lc with ⟨idxOk, c2a, lc2a⟩
              simp only [hrIdx] at hidxImp hc2a hlc2a h
              cases idxOk with
              | false => exact nomatch h
              | true =>
                cases hfs : checkStructFieldSortsICached fuel ctx₁ limit₁ isProp large resSort
                    nP xq.1 (xq.2.getAppArgs.drop nP) nF c2a lc2a with
                | error _ => simp only [hfs] at h; exact nomatch h
                | ok r3 =>
                  simp only [hfs] at h
                  obtain rfl := SilentM.ok.inj h
                  obtain ⟨hfsJ, hfvRes, hc3, hlc3⟩ :=
                    checkStructFieldSortsICached_sound hJ hfa hag hwf hrc hnop nF hc2a hlc2a hfs
                  have hxLen : xq.1.length = nF := openPisAtFvars_len nF cq.2 nP xq.1 xq.2 hxq
                  have hxRes : ∀ x ∈ xq.1, x.fvarTypeD.constsResolve env₁ = true := by
                    intro x hx
                    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
                    exact hfvRes i (hxLen ▸ hi) _ (List.getElem?_eq_getElem hi)
                  exact ⟨rfl, hty1W, hty1E, hwf1.1, hwf1.2.1, hwf1.2.2.1, hwf1.2.2.2.1,
                    hwf1.2.2.2.2.1, hwf1.2.2.2.2.2.1, hwf1.2.2.2.2.2.2,
                    ⟨⟨r0.cv, ⟨type0, hcvJ0, hcvEq0⟩, hnormJ⟩,
                      ⟨cbs, es, by rw [← hes]; exact hst, hesLen⟩,
                      cq.1, cq.2, tfvs, trest, xq.1, xq.2.getAppArgs.drop nP,
                      hcq, htq, Or.inl hdomJ, by rw [← hxShape]; exact hxq, hxLenDrop,
                      hxRes, hidxImp rfl, hfsJ⟩,
                    hc3, hlc3, huc1⟩

private theorem checkSumCtorsCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx₁ : FinalHEnv md} {limit₁ : Nat} {env₁ : Env md}
    (hfa : FinalHEnvAgree env₁ ctx₁) (hag : HEnvAgree ctx₁ limit₁ env₁)
    (hwf : EnvWF env₁) (hrc : RecCtorsResolved env₁) (hnop : ctx₁.natOps = true → NatOpGuardInv env₁)
    {fuel : Nat} {pre : Bool} {T : Key md} {lps : List LevelParam} {nP nIdx : Nat}
    {resSort : Level} {isProp large : Bool} {cvTa : ConstantVal md} {tfvs : List (Expr md)}
    {trest : Expr md} (htq : openPisAtFvars nP cvTa.type 0 = some (tfvs, trest)) :
    ∀ {cs : List (ConstantVal md × Nat)} {c : CheckCache md} {lc : LiftCache md}
      {uc : UnliftCache md} {r : SumCtorsRes md},
      c.Ok env₁ → lc.Sound → uc.Sound →
      checkSumCtorsCached fuel pre ctx₁ limit₁ T lps nP nIdx resSort isProp large
        (mapFvarTypeD tfvs) cs c lc uc = .ok r →
      r.ctorsH.length = cs.length ∧
      (∀ cH ∈ r.ctorsH, cH.typeH.Wf ∧ cH.typeH.toExpr = cH.cv.type ∧
        (env₁.find? cH.cv.name).isNone = true ∧ cH.cv.name.isProjFnShape = false ∧
        cH.cv.type.hasFvar = false ∧ cH.cv.type.allLevelParamsDefined cH.cv.levelParams = true ∧
        cH.cv.type.constsResolve env₁ = true ∧ cH.cv.type.looseBVarsBounded 0 = true) ∧
      SumCtorsRunJ J env₁ env₁ T lps nP nIdx resSort isProp large cvTa cs
        (mapCtorCheckedToVal r.ctorsH) r.sortss ∧
      r.cache.Ok env₁ ∧ r.lc.Sound ∧ r.uc.Sound
  | [], c, lc, uc, r, hc, hlc, huc, h => by
    obtain rfl := SilentM.ok.inj h
    exact ⟨rfl, (fun _ hm => nomatch hm), ⟨rfl, rfl, fun _ _ _ hc0 => nomatch hc0⟩, hc, hlc, huc⟩
  | c0 :: cs, c, lc, uc, r, hc, hlc, huc, h => by
    unfold checkSumCtorsCached at h
    cases hc1 : checkSumCtorCached fuel pre ctx₁ limit₁ T lps nP nIdx resSort isProp large
        (mapFvarTypeD tfvs) c0.1 c0.2 c lc uc with
    | error _ => simp only [hc1] at h; exact nomatch h
    | ok r1 =>
      simp only [hc1] at h
      obtain ⟨hnF1, htyW1, htyE1, hnm1, hnone1, hpsh1, hfv1, hlp1, hcr1, hlb1, hJ1, hc1', hlc1', huc1'⟩ :=
        checkSumCtorCached_sound hJ hfa hag hwf hrc hnop htq hc hlc huc hc1
      cases hcr : checkSumCtorsCached fuel pre ctx₁ limit₁ T lps nP nIdx resSort isProp large
          (mapFvarTypeD tfvs) cs r1.cache r1.lc r1.uc with
      | error _ => simp only [hcr] at h; exact nomatch h
      | ok r2 =>
        simp only [hcr] at h
        obtain rfl := SilentM.ok.inj h
        obtain ⟨hlenR, hallWfR, ⟨hlenA, hlenS, hallJ⟩, hc2', hlc2', huc2'⟩ :=
          checkSumCtorsCached_sound hJ hfa hag hwf hrc hnop htq hc1' hlc1' huc1' hcr
        refine ⟨by simp [hlenR], fun cH hcH => ?_,
          ⟨by simp [mapCtorCheckedToVal, hlenA], by simp [hlenS], fun j cj cA hcj hcA => ?_⟩,
          hc2', hlc2', huc2'⟩
        · rcases List.mem_cons.mp hcH with rfl | hm
          · exact ⟨htyW1, htyE1, hnone1, hpsh1, hfv1, hlp1, hcr1, hlb1⟩
          · exact hallWfR cH hm
        · cases j with
          | zero =>
            obtain rfl := Option.some.inj hcj
            obtain rfl := Option.some.inj hcA
            exact ⟨hnF1, r1.sorts, rfl, hJ1⟩
          | succ j => exact hallJ j cj cA hcj hcA

private theorem nativeOpenedFieldsOkH_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env envC : Env md} (hag : HEnvAgree ctx limit env)
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat} {fvsP xFvs : List (Expr md)}
    {xrest : Expr md} {ks : List RecFieldKind} :
    ∀ (n : Nat) (c : CheckCache md) (lc : LiftCache md),
      c.Ok envC → lc.Sound →
      let r := nativeOpenedFieldsOkH ctx limit T lps nP nIdx fvsP xFvs xrest ks n c lc
      (r.ok = true → (List.range n).all (fun i =>
        match xFvs[i]?, ks.getD i .ordinary with
        | some x, .ordinary => x.fvarTypeD.constsResolveShallow env
        | some x, .recursive =>
          x.fvarTypeD.getAppFn == Expr.const T (lps.map .param) &&
          x.fvarTypeD.getAppArgs.take nP == fvsP &&
          x.fvarTypeD.getAppArgs.length == nP + nIdx &&
          (x.fvarTypeD.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env) &&
          !(xFvs.drop (i + 1)).any (fun y => y.fvarTypeD.mentionsFvar (nP + i)) &&
          !xrest.mentionsFvar (nP + i)
        | some x, .reflexive =>
          match openPisAtFvars (x.fvarTypeD.piBinders).1.length x.fvarTypeD (nP + i) with
          | some (afvs, body) =>
            afvs.length != 0 &&
            afvs.all (fun a => a.fvarTypeD.constsResolveShallow env) &&
            body.getAppFn == Expr.const T (lps.map .param) &&
            body.getAppArgs.take nP == fvsP &&
            body.getAppArgs.length == nP + nIdx &&
            (body.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env) &&
            !(xFvs.drop (i + 1)).any (fun y => y.fvarTypeD.mentionsFvar (nP + i)) &&
            !xrest.mentionsFvar (nP + i)
          | none => false
        | _, _ => false) = true) ∧
      r.cache.Ok envC ∧ r.lc.Sound
  | 0, c, lc, hc, hlc => ⟨fun _ => rfl, hc, hlc⟩
  | i + 1, c, lc, hc, hlc => by
    unfold nativeOpenedFieldsOkH
    rcases hr0 : nativeOpenedFieldsOkH ctx limit T lps nP nIdx fvsP xFvs xrest ks i c lc with ⟨ok0, c1, lc1⟩
    obtain ⟨hprev, hc1, hlc1⟩ := nativeOpenedFieldsOkH_sound hag (T := T) (lps := lps)
      (nP := nP) (nIdx := nIdx) (fvsP := fvsP) (xFvs := xFvs) (xrest := xrest) (ks := ks) i c lc hc hlc
    simp only [hr0] at hprev hc1 hlc1 ⊢
    cases ok0 with
    | false => dsimp only; exact ⟨(fun h => nomatch h), hc1, hlc1⟩
    | true =>
      dsimp only
      cases hx : xFvs[i]? with
      | none => dsimp only; exact ⟨(fun h => nomatch h), hc1, hlc1⟩
      | some x =>
        dsimp only
        cases hk : ks.getD i .ordinary with
        | ordinary =>
          dsimp only
          obtain ⟨heW, heE, hlc2, hc2⟩ := hLiftExprIC_spec x.fvarTypeD hlc1 hc1
          rcases hl : hLiftExprIC x.fvarTypeD lc1 c1 with ⟨eH, lc2, c2⟩
          simp only [hl] at heW heE hlc2 hc2 ⊢
          obtain ⟨hok, hc3⟩ := hConstsResolveShallowAtC_sound_at hag heW hc2
          rcases hr : hConstsResolveShallowAtC ctx limit eH c2 with ⟨ok, c3⟩
          simp only [hr] at hok hc3 ⊢
          refine ⟨fun h => ?_, hc3, hlc2⟩
          rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hprev rfl, Bool.true_and]
          simp only [hx, hk]; exact heE ▸ hok h
        | recursive =>
          dsimp only
          by_cases hcond : (exprEqFO x.fvarTypeD.getAppFn (Expr.const T (levelParamsToLevels lps)) &&
              exprListEqFO (x.fvarTypeD.getAppArgsFast.take nP) fvsP &&
              Nat.beq x.fvarTypeD.getAppArgsFast.length (nP + nIdx) &&
              !anyFvarTypeDMentionsFvar (nP + i) (xFvs.drop (i + 1)) &&
              !mentionsFvarFO (nP + i) xrest) = true
          · rw [ite_eq_left hcond]
            obtain ⟨hsh, hc2, hlc2⟩ := hAllExprsResolveShallowC_sound hag (x.fvarTypeD.getAppArgsFast.drop nP) c1 lc1 hc1 hlc1
            refine ⟨fun h => ?_, hc2, hlc2⟩
            rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hprev rfl, Bool.true_and]
            simp only [hx, hk]
            simp only [Expr.getAppArgsFast_eq, exprEqFO_eq, levelParamsToLevels_eq,
              exprListEqFO_eq, natBeq_eq_beq, anyFvarTypeDMentionsFvar_eq, mentionsFvarFO_eq,
              Bool.and_eq_true] at hcond hsh h ⊢
            exact ⟨⟨⟨⟨⟨hcond.1.1.1.1, hcond.1.1.1.2⟩, hcond.1.1.2⟩, hsh h⟩, hcond.1.2⟩, hcond.2⟩
          · rw [ite_eq_right hcond]; exact ⟨(fun h => nomatch h), hc1, hlc1⟩
        | reflexive =>
          dsimp only
          cases hop : openPisAtFvarsDirect (x.fvarTypeD.piBinders).1.length x.fvarTypeD (nP + i) with
          | none => dsimp only; exact ⟨(fun h => nomatch h), hc1, hlc1⟩
          | some p =>
            dsimp only
            by_cases hcond : (!Nat.beq p.1.length 0 &&
                exprEqFO p.2.getAppFn (Expr.const T (levelParamsToLevels lps)) &&
                exprListEqFO (p.2.getAppArgsFast.take nP) fvsP &&
                Nat.beq p.2.getAppArgsFast.length (nP + nIdx) &&
                !anyFvarTypeDMentionsFvar (nP + i) (xFvs.drop (i + 1)) &&
                !mentionsFvarFO (nP + i) xrest) = true
            · rw [ite_eq_left hcond]
              obtain ⟨ha1, hc2, hlc2⟩ := hAllFvarTypeDResolveShallowC_sound hag p.1 c1 lc1 hc1 hlc1
              rcases hr1 : hAllFvarTypeDResolveShallowC ctx limit p.1 c1 lc1 with ⟨ok1, c2, lc2⟩
              simp only [hr1] at ha1 hc2 hlc2 ⊢
              cases ok1 with
              | false => dsimp only; exact ⟨(fun h => nomatch h), hc2, hlc2⟩
              | true =>
                dsimp only
                obtain ⟨ha2, hc3, hlc3⟩ := hAllExprsResolveShallowC_sound hag (p.2.getAppArgsFast.drop nP) c2 lc2 hc2 hlc2
                refine ⟨fun h => ?_, hc3, hlc3⟩
                rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hprev rfl, Bool.true_and]
                rw [openPisAtFvarsDirect_eq] at hop
                simp only [hx, hk, hop]
                simp only [Expr.getAppArgsFast_eq, exprEqFO_eq, levelParamsToLevels_eq,
                  exprListEqFO_eq, natBeq_eq_beq, anyFvarTypeDMentionsFvar_eq, mentionsFvarFO_eq,
                  Bool.and_eq_true] at hcond ha2 h ⊢
                exact ⟨⟨⟨⟨⟨⟨⟨hcond.1.1.1.1.1, ha1 rfl⟩, hcond.1.1.1.1.2⟩, hcond.1.1.1.2⟩,
                  hcond.1.1.2⟩, ha2 h⟩, hcond.1.2⟩, hcond.2⟩
            · rw [ite_eq_right hcond]; exact ⟨(fun h => nomatch h), hc1, hlc1⟩
        | negative | unsupported => dsimp only; exact ⟨(fun h => nomatch h), hc1, hlc1⟩

private theorem nativeOpenedOkH_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env envC : Env md} (hag : HEnvAgree ctx limit env)
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat} {cty : Expr md} {nF : Nat}
    {ks : List RecFieldKind} (c : CheckCache md) (lc : LiftCache md)
    (hc : c.Ok envC) (hlc : lc.Sound) :
    let r := nativeOpenedOkH ctx limit T lps nP nIdx cty nF ks c lc
    (r.ok = true → nativeOpenedOk env T lps nP nIdx cty nF ks = true) ∧
    r.cache.Ok envC ∧ r.lc.Sound := by
  unfold nativeOpenedOkH
  cases hp : openPisAtFvarsDirect nP cty 0 with
  | none => dsimp only; exact ⟨(fun h => nomatch h), hc, hlc⟩
  | some p =>
    dsimp only
    cases hq : openPisAtFvarsDirect nF p.2 nP with
    | none => dsimp only; exact ⟨(fun h => nomatch h), hc, hlc⟩
    | some q =>
      dsimp only
      obtain ⟨hsh, hc1, hlc1⟩ := hAllExprsResolveShallowC_sound hag (q.2.getAppArgsFast.drop nP) c lc hc hlc
      rcases hr1 : hAllExprsResolveShallowC ctx limit (q.2.getAppArgsFast.drop nP) c lc with ⟨ok1, c1, lc1⟩
      simp only [hr1] at hsh hc1 hlc1 ⊢
      cases ok1 with
      | false => dsimp only; exact ⟨(fun h => nomatch h), hc1, hlc1⟩
      | true =>
        dsimp only
        obtain ⟨hf, hc2, hlc2⟩ := nativeOpenedFieldsOkH_sound hag (T := T) (lps := lps)
          (nP := nP) (nIdx := nIdx) (fvsP := p.1) (xFvs := q.1) (xrest := q.2) (ks := ks) nF c1 lc1 hc1 hlc1
        refine ⟨fun h => ?_, hc2, hlc2⟩
        unfold nativeOpenedOk
        rw [openPisAtFvarsDirect_eq] at hp hq
        rw [Expr.getAppArgsFast_eq] at hsh
        simp only [hp, hq, hsh rfl, Bool.true_and]
        exact hf h

private theorem nativeFieldsOkAtH_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env envC : Env md} (hag : HEnvAgree ctx limit env)
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat}
    {ctorsA : List (ConstantVal md × Nat)} {kinds : List (List RecFieldKind)} :
    ∀ (n : Nat) (c : CheckCache md) (lc : LiftCache md),
      c.Ok envC → lc.Sound →
      let r := nativeFieldsOkAtH ctx limit T lps nP nIdx ctorsA kinds n c lc
      (r.ok = true → (List.range n).all (fun j =>
        match ctorsA[j]?, kinds[j]? with
        | some cA, some ks =>
          ks.length == cA.2 && nativeOpenedOk env T lps nP nIdx cA.1.type cA.2 ks
        | _, _ => false) = true) ∧
      r.cache.Ok envC ∧ r.lc.Sound
  | 0, c, lc, hc, hlc => ⟨fun _ => rfl, hc, hlc⟩
  | j + 1, c, lc, hc, hlc => by
    unfold nativeFieldsOkAtH
    rcases hr0 : nativeFieldsOkAtH ctx limit T lps nP nIdx ctorsA kinds j c lc with ⟨ok0, c1, lc1⟩
    obtain ⟨hprev, hc1, hlc1⟩ := nativeFieldsOkAtH_sound hag (T := T) (lps := lps)
      (nP := nP) (nIdx := nIdx) (ctorsA := ctorsA) (kinds := kinds) j c lc hc hlc
    simp only [hr0] at hprev hc1 hlc1 ⊢
    cases ok0 with
    | false => dsimp only; exact ⟨(fun h => nomatch h), hc1, hlc1⟩
    | true =>
      dsimp only
      cases hcA : ctorsA[j]? with
      | none => dsimp only; exact ⟨(fun h => nomatch h), hc1, hlc1⟩
      | some cA =>
        dsimp only
        cases hks : kinds[j]? with
        | none => dsimp only; exact ⟨(fun h => nomatch h), hc1, hlc1⟩
        | some ks =>
          dsimp only
          by_cases hlen : (!Nat.beq ks.length cA.2) = true
          · rw [ite_eq_left hlen]; exact ⟨(fun h => nomatch h), hc1, hlc1⟩
          · rw [ite_eq_right hlen]
            have hleq : ks.length = cA.2 := by
              cases hb : Nat.beq ks.length cA.2 with
              | true => exact Nat.eq_of_beq_eq_true hb
              | false => exact absurd (by simp [hb]) hlen
            obtain ⟨hop, hc2, hlc2⟩ := nativeOpenedOkH_sound hag (T := T) (lps := lps) (nP := nP)
              (nIdx := nIdx) (cty := cA.1.type) (nF := cA.2) (ks := ks) c1 lc1 hc1 hlc1
            refine ⟨fun h => ?_, hc2, hlc2⟩
            rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
              hprev rfl, Bool.true_and, hcA, hks]
            simp only [hleq, beq_self_eq_true, hop h, Bool.and_self]

private theorem nativeFieldsOkH_sound {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env envC : Env md} (hag : HEnvAgree ctx limit env)
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat}
    {ctorsA : List (ConstantVal md × Nat)} {kinds : List (List RecFieldKind)}
    (c : CheckCache md) (lc : LiftCache md) (hc : c.Ok envC) (hlc : lc.Sound) :
    let r := nativeFieldsOkH ctx limit T lps nP nIdx ctorsA kinds c lc
    (r.ok = true → nativeFieldsOk env T lps nP nIdx ctorsA kinds = true) ∧
    r.cache.Ok envC ∧ r.lc.Sound := by
  unfold nativeFieldsOkH
  by_cases hlen : (!Nat.beq ctorsA.length kinds.length) = true
  · rw [ite_eq_left hlen]; exact ⟨(fun h => nomatch h), hc, hlc⟩
  · rw [ite_eq_right hlen]
    have hleq : ctorsA.length = kinds.length := by
      cases hb : Nat.beq ctorsA.length kinds.length with
      | true => exact Nat.eq_of_beq_eq_true hb
      | false => exact absurd (by simp [hb]) hlen
    obtain ⟨hat, hc1, hlc1⟩ := nativeFieldsOkAtH_sound hag (T := T) (lps := lps)
      (nP := nP) (nIdx := nIdx) (ctorsA := ctorsA) (kinds := kinds) ctorsA.length c lc hc hlc
    refine ⟨fun h => ?_, hc1, hlc1⟩
    unfold nativeFieldsOk
    rw [beq_iff_eq.mpr hleq, Bool.true_and]; exact hat h

private theorem installSumCtorsH_core {md : Mode} (nP : Nat) (env₀ : Env md) :
    ∀ {ctorsH : List (CtorCheckedH md)} {ctx : FinalHEnv md} {limit : Nat}
      {env : Env md} {indTrie : FinalTrie md} {r : InstallCtorsRes md},
      FinalHEnvInv ctx →
      (∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit) →
      ctx.table.len.toNat ≤ limit →
      limit + ctorsH.length < 1073741823 →
      HEnvAgree ctx limit env →
      indTrie = mkTrieOfEnv env →
      FinalHCapsMatch ctx env₀ →
      (∀ {k ci}, env₀.find? k = some ci → env.find? k = some ci) →
      EnvWF env → RecCtorsResolved env → (ctx.natOps = true → NatOpGuardInv env) →
      (∀ cH ∈ ctorsH, cH.typeH.Wf ∧ cH.typeH.toExpr = cH.cv.type ∧
        cH.cv.name.isProjFnShape = false ∧
        cH.cv.type.hasFvar = false ∧ cH.cv.type.allLevelParamsDefined cH.cv.levelParams = true ∧
        cH.cv.type.constsResolve env = true ∧ cH.cv.type.looseBVarsBounded 0 = true) →
      installSumCtorsH nP ctorsH ctx limit env indTrie = .ok r →
      FinalHEnvInv r.ctx ∧ r.ctx.natOps = ctx.natOps ∧
      r.limit = limit + ctorsH.length ∧
      (∀ k p, r.ctx.findSlot? k = some p → p.1.toNat ≤ r.limit) ∧
      r.ctx.table.len.toNat ≤ r.limit ∧
      HEnvAgree r.ctx r.limit r.env ∧
      r.env = consSumCtors nP (mapCtorCheckedToVal ctorsH) env ∧
      r.indTrie = mkTrieOfEnv r.env ∧
      FinalHCapsMatch r.ctx r.env ∧
      EnvExt env r.env ∧ EnvWF r.env ∧ RecCtorsResolved r.env ∧
      (r.ctx.natOps = true → NatOpGuardInv r.env) ∧
      (∀ k cv mI rP rs, r.env.find? k = some (.recInfo cv mI rP rs) → env.find? k = some (.recInfo cv mI rP rs)) ∧
      (∀ cA ∈ mapCtorCheckedToVal ctorsH, (r.env.find? cA.1.name).isSome = true)
  | [], ctx, limit, env, indTrie, r, hinv, hbd, hlen, _, hag, htr, hcaps₀, hfind₀, hwf, hrc, hnop, _, h => by
    obtain rfl := SilentM.ok.inj h
    exact ⟨FinalHEnv.refreshCaps_inv hinv limit, FinalHEnv.refreshCaps_natOps ctx limit, rfl,
      fun k p hp => hbd k p (by rw [← FinalHEnv.refreshCaps_findSlot? ctx limit]; exact hp),
      by rw [FinalHEnv.refreshCaps_table]; exact hlen,
      hag.refreshCaps limit, rfl, htr,
      FinalHCapsMatch.refresh_of_ext hfind₀ hag hcaps₀,
      EnvExt.refl env, hwf, hrc, by rw [FinalHEnv.refreshCaps_natOps]; exact hnop,
      fun _ _ _ _ _ hf => hf, fun _ hm => nomatch hm⟩
  | cH :: cs, ctx, limit, env, indTrie, r, hinv, hbd, hlen, hlim, hag, htr, hcaps₀, hfind₀, hwf, hrc, hnop, hall, h => by
    unfold installSumCtorsH at h
    rw [indexedFind?_isSome_eq hag] at h
    by_cases hdup : (env.find? cH.cv.name).isSome = true
    · rw [ite_eq_left hdup] at h; exact nomatch h
    rw [ite_eq_right hdup] at h
    have hnone : env.find? cH.cv.name = none := by
      cases hf : env.find? cH.cv.name with
      | none => rfl
      | some _ => rw [hf] at hdup; exact absurd rfl hdup
    have hnoneB : (env.find? cH.cv.name).isNone = true := by rw [hnone]; rfl
    obtain ⟨htyW, htyE, hpsh, hfv, hlp, hcr, hlb⟩ := hall cH List.mem_cons_self
    have hciW : (HConstInfo.ctorInfo ⟨cH.cv.name, cH.cv.levelParams, cH.typeH⟩ nP cH.nF).Wf := htyW
    have hciTo : (HConstInfo.ctorInfo ⟨cH.cv.name, cH.cv.levelParams, cH.typeH⟩ nP cH.nF).toConstInfo =
        .ctorInfo cH.cv nP cH.nF := by
      simp only [HConstInfo.toConstInfo, HConstantVal.toConstantVal, htyE]
    have hlimU : limit + 1 < 2 ^ 32 := by omega
    obtain ⟨hinv1, hbd1, hlen1, hag1⟩ :=
      HEnvAgree.step_insertSlot hinv hag hbd (by omega) hlimU hciW hciTo
    obtain ⟨_, hno1, hN1, hS1, hP1, _, _, _⟩ :=
      FinalHEnv.insertSlot_spec hinv (by omega) (by omega) hlimU
        (fun k p hp => by have := hbd k p hp; omega) hciW
    have hcaps1 : FinalHCapsMatch (ctx.insertSlot (UInt32.ofNat (limit + 1))
        (.ctorInfo ⟨cH.cv.name, cH.cv.levelParams, cH.typeH⟩ nP cH.nF)) env₀ :=
      ⟨hN1.trans hcaps₀.1, hS1.trans hcaps₀.2.1, hP1.trans hcaps₀.2.2⟩
    have hext1 : EnvExt env ⟨.ctorInfo cH.cv nP cH.nF :: env.consts⟩ :=
      EnvExt.cons hnone (fun _ => ne_projTableName_of_shape hpsh _)
    have hfind1 : ∀ {k ci}, env₀.find? k = some ci →
        (⟨.ctorInfo cH.cv nP cH.nF :: env.consts⟩ : Env md).find? k = some ci :=
      fun hf => hext1.find (hfind₀ hf)
    have hwf1 : EnvWF ⟨.ctorInfo cH.cv nP cH.nF :: env.consts⟩ :=
      envWF_cons_ctorInfo hwf hfv hlp hcr hlb
    have hrc1 : RecCtorsResolved ⟨.ctorInfo cH.cv nP cH.nF :: env.consts⟩ :=
      hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
    have hnop1 : (ctx.insertSlot (UInt32.ofNat (limit + 1))
        (.ctorInfo ⟨cH.cv.name, cH.cv.levelParams, cH.typeH⟩ nP cH.nF)).natOps = true →
        NatOpGuardInv ⟨.ctorInfo cH.cv nP cH.nF :: env.consts⟩ :=
      fun hn => NatOpGuardInv.cons_nonDefn (hnop (hno1 ▸ hn)) hext1 (fun _ _ _ h0 => nomatch h0)
    have hall1 : ∀ cH' ∈ cs, cH'.typeH.Wf ∧ cH'.typeH.toExpr = cH'.cv.type ∧
        cH'.cv.name.isProjFnShape = false ∧ cH'.cv.type.hasFvar = false ∧
        cH'.cv.type.allLevelParamsDefined cH'.cv.levelParams = true ∧
        cH'.cv.type.constsResolve ⟨.ctorInfo cH.cv nP cH.nF :: env.consts⟩ = true ∧
        cH'.cv.type.looseBVarsBounded 0 = true := by
      intro cH' hcH'
      obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := hall cH' (List.mem_cons_of_mem cH hcH')
      exact ⟨w1, w2, w3, w4, w5, Expr.constsResolve_mono w6, w7⟩
    obtain ⟨hinv', hno', hlim', hbd', hlen', hag', henv', htr', hcaps', hext2, hwf', hrc', hnop', hrec', hmem'⟩ :=
      installSumCtorsH_core nP env₀ hinv1 hbd1 (by omega) (by simp only [List.length_cons] at hlim; omega)
        hag1 (by rw [htr]; rfl) hcaps1 hfind1 hwf1 hrc1 hnop1 hall1 h
    refine ⟨hinv', hno'.trans hno1, by simp only [List.length_cons]; omega, hbd', hlen', hag',
      henv', htr', hcaps', hext1.trans hext2, hwf', hrc', hnop', ?_, ?_⟩
    · intro k cv mI rP rs hf
      have hf1 := hrec' k cv mI rP rs hf
      rw [Env.find?_cons] at hf1
      split at hf1
      · exact nomatch hf1
      · exact hf1
    · intro cA hcA
      simp only [mapCtorCheckedToVal, List.mem_cons] at hcA
      rcases hcA with rfl | hm
      · have hf1 : (⟨.ctorInfo cH.cv nP cH.nF :: env.consts⟩ : Env md).find? cH.cv.name =
            some (.ctorInfo cH.cv nP cH.nF) := Env.find?_cons_self _ _
        rw [hext2.find hf1]; rfl
      · exact hmem' cA hm

private theorem checkNativeRulesCached_sound {md : Mode} {ctx₂ : FinalHEnv md} {limit₂ : Nat}
    {env₂ : Env md} (hag : HEnvAgree ctx₂ limit₂ env₂)
    {rlps : List LevelParam} {T : Key md} {lps : List LevelParam} {elim : LevelParam}
    {large : Bool} {nP nIdx : Nat} {tty : Expr md}
    {ctors : List (Key md × Nat × Expr md × List Nat)} {recC : Key md}
    {recCi : ConstantInfo md} (hrecNm : recCi.name = recC) :
    ∀ (k j : Nat) {c : CheckCache md} {lc : LiftCache md} {r : NativeRulesRes md},
      c.Ok env₂ → lc.Sound →
      checkNativeRulesCached ctx₂ limit₂ rlps T lps elim large nP nIdx tty ctors
        recC (levelParamsToLevels rlps) k j c lc = .ok r →
      checkNativeRules (m := CheckM md) ⟨recCi :: env₂.consts⟩ rlps T lps elim large nP nIdx tty
        ctors recC (rlps.map .param) k j = .ok r.rhss ∧
      r.cache.Ok env₂ ∧ r.lc.Sound
  | 0, _, c, lc, r, hc, hlc, h => by
    obtain rfl := SilentM.ok.inj h
    exact ⟨rfl, hc, hlc⟩
  | k + 1, j, c, lc, r, hc, hlc, h => by
    unfold checkNativeRulesCached at h
    rw [structRecRhsRDirect_eq, levelParamsToLevels_eq] at h
    cases hrhs : structRecRhsR T lps elim large nP nIdx tty ctors recC (rlps.map .param) j with
    | none => simp only [hrhs] at h; exact nomatch h
    | some rhs =>
      simp only [hrhs] at h
      obtain ⟨hrW, hrE, hlc1, hc1⟩ := hLiftExprIC_spec rhs hlc hc
      rcases hl : hLiftExprIC rhs lc c with ⟨rhsH, lc1, c1⟩
      simp only [hl] at hrW hrE hlc1 hc1 h
      rw [hAllLevelParamsDefined_eq rlps hrW, hrW.looseBVarsBounded_eq 0, hrW.hasFvar_eq, hrE] at h
      by_cases hsc : (rhs.allLevelParamsDefined rlps && rhs.looseBVarsBounded 0 && !rhs.hasFvar) = true
      case neg => simp [hsc] at h
      simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hcrImp, hc2⟩ := hConstsResolveAtAllowC_sound hag (ci := recCi) hrW hc1
      rw [hrecNm] at hcrImp hc2
      rcases hcr : hConstsResolveAtAllowC ctx₂ limit₂ recC rhsH c1 with ⟨okRes, c2⟩
      simp only [hcr] at hcrImp hc2 h
      cases okRes with
      | false => exact nomatch h
      | true =>
        have hcrE : rhs.constsResolve ⟨recCi :: env₂.consts⟩ = true := hrE ▸ hcrImp rfl
        rw [← levelParamsToLevels_eq] at h
        cases hrest : checkNativeRulesCached ctx₂ limit₂ rlps T lps elim large nP nIdx tty ctors
            recC (levelParamsToLevels rlps) k (j + 1) c2 lc1 with
        | error _ => simp only [hrest] at h; exact nomatch h
        | ok rr =>
          simp only [hrest] at h
          obtain rfl := SilentM.ok.inj h
          obtain ⟨hrestM, hc3, hlc3⟩ := checkNativeRulesCached_sound hag hrecNm k (j + 1) hc2 hlc1 hrest
          refine ⟨?_, hc3, hlc3⟩
          unfold checkNativeRules
          simp only [hrhs, unwrapOr, pure, Except.pure, bind, Except.bind]
          simp only [Bool.and_eq_true] at hsc
          have hcond : (rhs.allLevelParamsDefined rlps && rhs.constsResolve ⟨recCi :: env₂.consts⟩ &&
              rhs.looseBVarsBounded 0 && !rhs.hasFvar) = true := by
            simp only [hsc.1.1, hcrE, hsc.1.2, hsc.2, Bool.and_self]
          simp only [hcond, ↓reduceIte, hrestM]

private theorem checkNativeRecCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx₂ : FinalHEnv md} {limit₂ : Nat} {env₂ : Env md}
    (hfa : FinalHEnvAgree env₂ ctx₂) (hag : HEnvAgree ctx₂ limit₂ env₂)
    (hwf : EnvWF env₂) (hrc : RecCtorsResolved env₂) (hnop : ctx₂.natOps = true → NatOpGuardInv env₂)
    {fuel : Nat} {pre : Bool} {p : NativeParts md} {cvTa : ConstantVal md}
    {ctorsA : List (ConstantVal md × Nat)}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {r : NativeRecRes md}
    (hc : c.Ok env₂) (hlc : lc.Sound) (huc : uc.Sound)
    (h : checkNativeRecCached fuel pre ctx₂ limit₂ p cvTa ctorsA c lc uc = .ok r) :
    NativeRecRunJ J env₂ p cvTa ctorsA r.cvRa r.rhss ∧
    r.recTyH.Wf ∧ r.recTyH.toExpr = r.cvRa.type ∧
    (env₂.find? r.cvRa.name).isNone = true ∧
    r.cvRa.name.isProjFnShape = false ∧
    r.cache.Ok env₂ ∧ r.lc.Sound ∧ r.uc.Sound := by
  unfold checkNativeRecCached at h
  rw [nativeRecLpsOkFO_eq] at h
  by_cases hlp : (nativeRecLpsOk p.toInductiveShape && p.recPinned) = true
  case neg => simp [hlp] at h
  simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨hlp1, hpin1⟩ := (Bool.and_eq_true _ _).mp hlp
  cases hccv : checkConstantValCached fuel pre ctx₂ limit₂ p.cvR c lc uc with
  | error _ => simp only [hccv] at h; exact nomatch h
  | ok r0 =>
    simp only [hccv] at h
    obtain ⟨type0, hcvEq0, hty0W, hty0E, hc0, hlc0, huc0, hcvJ0⟩ :=
      checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hc hlc huc hccv
    have hnoneR : (env₂.find? p.cvR.name).isNone = true := hcvJ0.1
    have hpshR : p.cvR.name.isProjFnShape = false := hcvJ0.2.2.1
    have hty0Res : r0.typeH.toExpr.constsResolve env₂ = true := hty0E ▸ hcvJ0.2.2.2.2.2.2.2.2.1
    rw [nativeCtors4FO_eq, structRecTyRDirect_eq] at h
    cases hrt : structRecTyR p.cvT.name p.cvT.levelParams p.elim p.large p.nP p.nIdx cvTa.type
        (nativeCtors4 ctorsA p.kinds) with
    | none => simp only [hrt] at h; exact nomatch h
    | some recTy =>
      simp only [hrt] at h
      obtain ⟨hrW, hrE, hlc1, hc1⟩ := hLiftExprIC_spec recTy hlc0 hc0
      rcases hl : hLiftExprIC recTy r0.lc r0.cache with ⟨recTyH, lc1, c1⟩
      simp only [hl] at hrW hrE hlc1 hc1 h
      rw [hAllLevelParamsDefined_eq p.cvR.levelParams hrW, hrW.looseBVarsBounded_eq 0,
        hrW.hasFvar_eq, hrE] at h
      by_cases hsc : (recTy.allLevelParamsDefined p.cvR.levelParams &&
          recTy.looseBVarsBounded 0 && !recTy.hasFvar) = true
      case neg => simp [hsc] at h
      simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hsc
      obtain ⟨⟨hlpR, hlbR⟩, hfvR⟩ := hsc
      obtain ⟨hcrImp, hc1a⟩ := hConstsResolveAtC_sound hag hrW hc1
      rcases hcr : hConstsResolveAtC ctx₂ limit₂ recTyH c1 with ⟨okRes, c1a⟩
      simp only [hcr] at hcrImp hc1a h
      cases okRes with
      | false => exact nomatch h
      | true =>
        have hcrR : recTy.constsResolve env₂ = true := hrE ▸ hcrImp rfl
        have hdeStep : ∃ c2, c2.Ok env₂ ∧ J.defeq env₂ 0 r0.cv.type recTy ∧
            (match checkNativeRulesCached ctx₂ limit₂ p.cvR.levelParams p.cvT.name p.cvT.levelParams
                p.elim p.large p.nP p.nIdx cvTa.type (nativeCtors4 ctorsA p.kinds)
                p.cvR.name (levelParamsToLevels p.cvR.levelParams) (nativeCtors4 ctorsA p.kinds).length
                0 c2 lc1 with
             | .error _ => .error ()
             | .ok rr => .ok ⟨⟨p.cvR.name, p.cvR.levelParams, recTy⟩, recTyH, rr.rhss, rr.cache, rr.lc, r0.uc⟩ :
                SilentM md (NativeRecRes md)) = .ok r := by
          by_cases heq : hexprEqFO r0.typeH recTyH = true
          · rw [ite_eq_left heq] at h; dsimp only at h
            have hEqE : r0.cv.type = recTy := by
              rw [hcvEq0]; show type0 = recTy
              rw [← hty0E, ← hrE]; exact hexprEqFO_toExpr heq
            exact ⟨c1a, hc1a, hEqE ▸ hJ.defeq env₂ 0 recTy recTy Rules.DefEq.refl, h⟩
          · rw [ite_eq_right heq] at h
            cases hde : isDefEqCached fuel ctx₂ 0 r0.typeH recTyH c1a with
            | err => simp only [hde] at h; exact nomatch h
            | ok b c2 =>
              simp only [hde] at h
              cases b with
              | false => exact nomatch h
              | true =>
                obtain ⟨hc2, hDef⟩ := isDefEqCached_sound hfa hwf hrc hnop hty0W hrW hty0Res (hcrImp rfl) hc1a hde
                exact ⟨c2, hc2, hJ.defeq env₂ 0 r0.cv.type recTy (by rw [hcvEq0]; exact hty0E ▸ hrE ▸ hDef rfl), h⟩
        obtain ⟨c2, hc2, hDefJ, hrestM⟩ := hdeStep
        cases hrules : checkNativeRulesCached ctx₂ limit₂ p.cvR.levelParams p.cvT.name p.cvT.levelParams
            p.elim p.large p.nP p.nIdx cvTa.type (nativeCtors4 ctorsA p.kinds)
            p.cvR.name (levelParamsToLevels p.cvR.levelParams) (nativeCtors4 ctorsA p.kinds).length
            0 c2 lc1 with
        | error _ => simp only [hrules] at hrestM; exact nomatch hrestM
        | ok rr =>
          simp only [hrules] at hrestM
          obtain rfl := SilentM.ok.inj hrestM
          let recCi0 : ConstantInfo md := .recInfo ⟨p.cvR.name, p.cvR.levelParams, recTy⟩ p.majorIdx p.rulePrefix []
          obtain ⟨hRulesM, hc3, hlc3⟩ := checkNativeRulesCached_sound hag (recCi := recCi0) rfl
            (nativeCtors4 ctorsA p.kinds).length 0 hc2 hlc1 hrules
          exact ⟨⟨hlp1, hpin1, r0.cv, recTy, ⟨type0, hcvJ0, hcvEq0⟩, hrt, hlpR, hcrR, hlbR, hfvR,
            hDefJ, hRulesM, rfl⟩, hrW, hrE, hnoneR, hpshR, hc3, hlc3, huc0⟩

private theorem liftCheckProjBodiesGo_spec {md : Mode} {ctx : FinalHEnv md} {limit : Nat}
    {env envC : Env md} (hag : HEnvAgree ctx limit env)
    (lps : List LevelParam) (nP : Nat) (src : Array (Expr md)) :
    ∀ (rem i : Nat) (acc : Array (HExpr md)) (c : CheckCache md) (lc : LiftCache md),
      i + rem = src.size → acc.size = i →
      (∀ j, (acc.getD j HExpr.dummy).Wf) →
      (∀ j < i, (acc.getD j HExpr.dummy).toExpr = src.getD j (.bvar 0)) →
      (∀ j < i, let b := src.getD j (.bvar 0)
        (!b.hasFvar && b.allLevelParamsDefined lps && b.constsResolve env && b.looseBVarsBounded (nP + 1)) = true) →
      c.Ok envC → lc.Sound →
      let r := liftCheckProjBodiesGo ctx limit lps nP src rem i acc c lc
      (r.ok = true →
        r.bodies.size = src.size ∧
        (∀ j, (r.bodies.getD j HExpr.dummy).Wf) ∧
        r.bodies.map HExpr.toExpr = src ∧
        src.toList.all (fun b => !b.hasFvar && b.allLevelParamsDefined lps &&
          b.constsResolve env && b.looseBVarsBounded (nP + 1)) = true) ∧
      r.cache.Ok envC ∧ r.lc.Sound
  | 0, i, acc, c, lc, hsum, hsz, hwf, heq, hok, hc, hlc => by
    have hi : i = src.size := by omega
    subst hi
    unfold liftCheckProjBodiesGo
    refine ⟨fun _ => ⟨hsz, hwf, ?_, ?_⟩, hc, hlc⟩
    · apply Array.ext; · simp [hsz]
      intro j hj1 hj2
      have h0 := heq j hj2
      rw [array_getD_eq_getElem acc (hsz ▸ hj2), array_getD_eq_getElem src hj2] at h0
      rw [Array.getElem_map]; exact h0
    · rw [List.all_eq_true]
      intro b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      have hj' : j < src.size := by simpa using hj
      have h0 := hok j hj'
      rwa [array_getD_eq_getElem src hj'] at h0
  | rem + 1, i, acc, c, lc, hsum, hsz, hwf, heq, hok, hc, hlc => by
    unfold liftCheckProjBodiesGo
    have hilt : i < src.size := by omega
    obtain ⟨hbW, hbE, hlc1, hc1⟩ := hLiftExprIC_spec (src.getD i (.bvar 0)) hlc hc
    rcases hl : hLiftExprIC (src.getD i (.bvar 0)) lc c with ⟨bH, lc1, c1⟩
    simp only [hl] at hbW hbE hlc1 hc1 ⊢
    by_cases hsc : (!HExpr.hasFvar bH && hAllLevelParamsDefined lps bH && HExpr.looseBVarsBounded (nP + 1) bH) = true
    case neg =>
      simp only [hsc, Bool.not_false, ↓reduceIte]
      exact ⟨(fun h => nomatch h), hc1, hlc1⟩
    simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hcrImp, hc2⟩ := hConstsResolveAtC_sound_at hag hbW hc1
    rcases hcr : hConstsResolveAtC ctx limit bH c1 with ⟨okRes, c2⟩
    simp only [hcr] at hcrImp hc2 ⊢
    cases okRes with
    | false => exact ⟨(fun h => nomatch h), hc2, hlc1⟩
    | true =>
      have hbOk : (!(src.getD i (.bvar 0)).hasFvar && (src.getD i (.bvar 0)).allLevelParamsDefined lps &&
          (src.getD i (.bvar 0)).constsResolve env && (src.getD i (.bvar 0)).looseBVarsBounded (nP + 1)) = true := by
        rw [hbW.hasFvar_eq, hAllLevelParamsDefined_eq lps hbW, hbW.looseBVarsBounded_eq (nP + 1), hbE] at hsc
        simp only [Bool.and_eq_true] at hsc
        simp only [hsc.1.1, hsc.1.2, hbE ▸ hcrImp rfl, hsc.2, Bool.and_self]
      apply liftCheckProjBodiesGo_spec hag lps nP src rem (i + 1) (acc.push bH) c2 lc1
        (by omega) (by simp [hsz])
      · intro j
        by_cases hlt : j < acc.size
        · have hlt1 : j < (acc.push bH).size := by rw [Array.size_push]; omega
          rw [array_getD_eq_getElem _ hlt1, Array.getElem_push_lt hlt, ← array_getD_eq_getElem acc hlt HExpr.dummy]
          exact hwf j
        · by_cases he : j = acc.size
          · subst he
            have hlt1 : acc.size < (acc.push bH).size := by rw [Array.size_push]; exact Nat.lt_succ_self _
            rw [array_getD_eq_getElem _ hlt1, Array.getElem_push_eq]; exact hbW
          · rw [array_getD_of_ge _ (by rw [Array.size_push]; omega)]; exact .bvar 0
      · intro j hj
        by_cases hlt : j < i
        · have hlt' : j < acc.size := by omega
          have hlt1 : j < (acc.push bH).size := by rw [Array.size_push]; omega
          rw [array_getD_eq_getElem _ hlt1, Array.getElem_push_lt hlt', ← array_getD_eq_getElem acc hlt' HExpr.dummy]
          exact heq j hlt
        · have hje : j = i := by omega
          subst hje; subst hsz
          have hlt1 : acc.size < (acc.push bH).size := by rw [Array.size_push]; exact Nat.lt_succ_self _
          rw [array_getD_eq_getElem _ hlt1, Array.getElem_push_eq]; exact hbE
      · intro j hj
        by_cases hlt : j < i
        · exact hok j hlt
        · have hje : j = i := by omega
          subst hje; exact hbOk
      · exact hc2
      · exact hlc1

private theorem allProjFnFree_zero {md : Mode} {env : Env md} {T : Key md} {nF : Nat}
    (hpos : 0 < nF) (h : (List.range nF).all (fun j => (env.find? (projFnName T j)).isNone) = true) :
    env.find? (projFnName T 0) = none :=
  Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h 0 (List.mem_range.mpr hpos))

private theorem checkStructProjTableCached_sound {md : Mode}
    {T C : Key md} {lps : List LevelParam} {nP nF : Nat} {resSort : Level}
    {guards : List Level} {off : Nat} {cvCa : ConstantVal md}
    {ctx₃ : FinalHEnv md} {limit₃ : Nat} {env₂ env₃ : Env md} {indTrie₃ : FinalTrie md}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {st' : CachedCheckState md}
    (hinv₃ : FinalHEnvInv ctx₃)
    (hbd₃ : ∀ k p, ctx₃.findSlot? k = some p → p.1.toNat ≤ limit₃)
    (hlen₃ : ctx₃.table.len.toNat ≤ limit₃)
    (hlim₃ : limit₃ + 1 < 1073741823)
    (hag₃ : HEnvAgree ctx₃ limit₃ env₃)
    (htr₃ : indTrie₃ = mkTrieOfEnv env₃)
    (hcaps₃ : FinalHCapsMatch ctx₃ env₃)
    (hrc₃ : RecCtorsResolved env₃)
    (hext₂₃ : EnvExt env₂ env₃)
    (hnoRec₂ : ∀ {recName : Key md} {cv : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)}
        {rl : RecRule md} {cvj : ConstantVal md} {cnP cnF : Nat} {tus : List Level},
        env₂.find? recName = some (.recInfo cv mI rP rules) → rl ∈ rules →
        env₂.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
        (cvj.type.piResult).getAppFn = .const T tus → False)
    (hetaNF : ∀ {cv : ConstantVal md} {caps : IndCaps md},
        env₂.find? T = some (.indInfo cv caps) → caps.eta = true → caps.etaFields = nF)
    (hc : c.Ok env₂) (hlc : lc.Sound) (huc : uc.Sound)
    (h : checkStructProjTableCached T C lps nP nF resSort guards off cvCa
      ctx₃ limit₃ env₃ indTrie₃ c lc uc = .ok st') :
    FinalHEnvInv st'.ctx ∧ st'.ctx.natOps = ctx₃.natOps ∧
    limit₃ ≤ st'.limit ∧
    (∀ k p, st'.ctx.findSlot? k = some p → p.1.toNat ≤ st'.limit) ∧
    st'.ctx.table.len.toNat ≤ st'.limit ∧
    HEnvAgree st'.ctx st'.limit st'.env ∧
    st'.indTrie = mkTrieOfEnv st'.env ∧
    FinalHCapsMatch st'.ctx st'.env ∧
    RecCtorsResolved st'.env ∧
    st'.cache.Ok st'.env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
    checkStructProjTable (m := CheckM md) T C lps nP nF resSort guards off cvCa env₃ = .ok st'.env := by
  unfold checkStructProjTableCached at h
  rw [structProjBodiesDirect_eq] at h
  cases hbd : structProjBodies T nP nF cvCa.type with
  | none => simp only [hbd] at h; exact nomatch h
  | some bodies =>
    simp only [hbd] at h
    by_cases hsz : (!Nat.beq bodies.size nF) = true
    · rw [ite_eq_left hsz] at h; exact nomatch h
    rw [ite_eq_right hsz] at h
    have hszEq : bodies.size = nF := by
      cases hb : Nat.beq bodies.size nF with
      | true => exact Nat.eq_of_beq_eq_true hb
      | false => exact absurd (by simp [hb]) hsz
    rw [allProjFnFreeH_eq hag₃] at h
    by_cases hpf : (!(List.range nF).all (fun j => (env₃.find? (projFnName T j)).isNone)) = true
    · rw [ite_eq_left hpf] at h; exact nomatch h
    rw [ite_eq_right hpf] at h
    have hpfT : (List.range nF).all (fun j => (env₃.find? (projFnName T j)).isNone) = true := by
      cases hb : (List.range nF).all (fun j => (env₃.find? (projFnName T j)).isNone) with
      | true => rfl
      | false => exact absurd (by simp [hb]) hpf
    rw [FinalHEnv.hasAt_eq, indexedFind?_isSome_eq hag₃] at h
    by_cases hpt : (env₃.find? (projTableName T)).isSome = true
    · rw [ite_eq_left hpt] at h; exact nomatch h
    rw [ite_eq_right hpt] at h
    have hptNone : env₃.find? (projTableName T) = none := by
      cases hf : env₃.find? (projTableName T) with
      | none => rfl
      | some _ => rw [hf] at hpt; exact absurd rfl hpt
    have hinitSz : (((Array.emptyWithCapacity nF).push (HExpr.dummy (md := md))).pop).size = 0 := by simp
    obtain ⟨hrOk, hc1, hlc1⟩ := liftCheckProjBodiesGo_spec hag₃ lps nP bodies nF 0
      (((Array.emptyWithCapacity nF).push (HExpr.dummy (md := md))).pop) c lc
      (by omega) hinitSz
      (fun j => by rw [array_getD_of_ge _ (by omega) HExpr.dummy]; exact .bvar 0)
      (fun j hj => by omega) (fun j hj => by omega) hc hlc
    rcases hr : liftCheckProjBodiesGo ctx₃ limit₃ lps nP bodies nF 0
        (((Array.emptyWithCapacity nF).push (HExpr.dummy (md := md))).pop) c lc with ⟨okB, hbodies, c1, lc1⟩
    simp only [hr] at hrOk hc1 hlc1 h
    cases okB with
    | false => exact nomatch h
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := SilentM.ok.inj h
      obtain ⟨hbsSz, hbsWf, hbsMap, hbsAll⟩ := hrOk rfl
      let tbl : ProjTable md := ⟨T, lps, nP, C, nF, resSort, bodies, guards, off⟩
      let htbl : HProjTable md := ⟨T, lps, nP, C, nF, resSort, hbodies, guards, off⟩
      have hciW : (HConstInfo.projInfo htbl).Wf := hbsWf
      have hciTo : (HConstInfo.projInfo htbl).toConstInfo = .projInfo tbl := by
        simp only [HConstInfo.toConstInfo, ConstantInfo.projInfo.injEq]
        have hbdE := hProjTable_toProjTable_bodies_eq htbl
        simp only [HProjTable.toProjTable, htbl, tbl] at hbdE ⊢
        simp only [ProjTable.mk.injEq, true_and, and_true]
        exact hbdE.trans hbsMap
      obtain ⟨hinv4, hno4, hbd4, hlen4, hag4, hcaps4⟩ :=
        FinalHCapsMatch.refresh_of_insertSlot hinv₃ hag₃ hbd₃ (by omega) (by omega)
          (ci := .projInfo tbl)
          (by show (env₃.find? (projTableName T)).isNone = true; rw [hptNone]; rfl)
          hciW hciTo hcaps₃
      have hrc4 : RecCtorsResolved ⟨.projInfo tbl :: env₃.consts⟩ :=
        hrc₃.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
      have hextAdd : EnvExtAddProj T env₂ ⟨.projInfo tbl :: env₃.consts⟩ := {
        find := fun {k ci} hf => by
          have hf3 := hext₂₃.find hf
          have hne : (ConstantInfo.projInfo tbl).name ≠ k := fun heq => by
            change projTableName T = k at heq
            rw [← heq, hptNone] at hf3; exact nomatch hf3
          rw [env_find?_cons_ne (Ne.symm hne)]; exact hf3
        tables_ne := fun {T' cv' caps'} hne hT' => by
          have hneP : projTableName T' ≠ (ConstantInfo.projInfo tbl).name := fun heq =>
            hne (projTableName_inj heq)
          rw [env_find?_cons_ne hneP, hext₂₃.tables hT']
        noTable := by
          cases hf2 : env₂.find? (projTableName T) with
          | none => rfl
          | some ci => have := hext₂₃.find hf2; rw [hptNone] at this; exact nomatch this
        noEtaSlots := fun hT2 heta hpos => by
          have hnfEq := hetaNF hT2 heta
          have hpf0 : env₃.find? (projFnName T 0) = none := allProjFnFree_zero (hnfEq ▸ hpos) hpfT
          cases hf2 : env₂.find? (projFnName T 0) with
          | none => rfl
          | some ci => have := hext₂₃.find hf2; rw [hpf0] at this; exact nomatch this
        noRecTo := fun hrec hrl hctor hres => hnoRec₂ hrec hrl hctor hres
      }
      have hlen4' : ((ctx₃.insertSlot (UInt32.ofNat (limit₃ + 1)) (.projInfo htbl)).refreshCaps (limit₃ + 1)).table.len.toNat ≤ limit₃ + 1 := by
        omega
      refine ⟨hinv4, hno4, Nat.le_succ limit₃, hbd4, hlen4', hag4, by rw [htr₃]; rfl,
        hcaps4, hrc4, hc1.weaken_addProjTable hextAdd, hlc1, huc, ?_⟩
      have hbsAllA : bodies.all (fun b => !b.hasFvar && b.allLevelParamsDefined lps &&
          b.constsResolve env₃ && b.looseBVarsBounded (nP + 1)) = true := by
        rw [Array.all_eq_true]
        intro i hi
        exact List.all_eq_true.mp hbsAll bodies[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
      unfold checkStructProjTable
      simp only [hbd, unwrapOr, pure, Except.pure, bind, Except.bind, hbsAllA]
      rw [if_pos ⟨hszEq, trivial⟩]
      simp only [hpfT, hptNone, Option.isNone_none, ↓reduceIte]

private theorem checkNativeTableCached_sound {md : Mode}
    {p : NativeParts md} {ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)}
    {ctx₃ : FinalHEnv md} {limit₃ : Nat} {env₂ env₃ : Env md} {indTrie₃ : FinalTrie md}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {st' : CachedCheckState md}
    (hinv₃ : FinalHEnvInv ctx₃)
    (hbd₃ : ∀ k p, ctx₃.findSlot? k = some p → p.1.toNat ≤ limit₃)
    (hlen₃ : ctx₃.table.len.toNat ≤ limit₃)
    (hlim₃ : limit₃ + 1 < 1073741823)
    (hag₃ : HEnvAgree ctx₃ limit₃ env₃)
    (htr₃ : indTrie₃ = mkTrieOfEnv env₃)
    (hcaps₃ : FinalHCapsMatch ctx₃ env₃)
    (hrc₃ : RecCtorsResolved env₃)
    (hext₂₃ : EnvExt env₂ env₃)
    (hnoRec₂ : ∀ {recName : Key md} {cv : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)}
        {rl : RecRule md} {cvj : ConstantVal md} {cnP cnF : Nat} {tus : List Level},
        env₂.find? recName = some (.recInfo cv mI rP rules) → rl ∈ rules →
        env₂.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
        (cvj.type.piResult).getAppFn = .const p.cvT.name tus → False)
    (hetaNF : ∀ {cA : ConstantVal md × Nat}, ctorsA = [cA] → p.nIdx = 0 →
        ∀ {cv : ConstantVal md} {caps : IndCaps md},
        env₂.find? p.cvT.name = some (.indInfo cv caps) → caps.eta = true → caps.etaFields = cA.2)
    (hc : c.Ok env₂) (hlc : lc.Sound) (huc : uc.Sound)
    (h : checkNativeTableCached p ctorsA sortss ctx₃ limit₃ env₃ indTrie₃ c lc uc = .ok st') :
    FinalHEnvInv st'.ctx ∧ st'.ctx.natOps = ctx₃.natOps ∧
    limit₃ ≤ st'.limit ∧
    (∀ k p, st'.ctx.findSlot? k = some p → p.1.toNat ≤ st'.limit) ∧
    st'.ctx.table.len.toNat ≤ st'.limit ∧
    HEnvAgree st'.ctx st'.limit st'.env ∧
    st'.indTrie = mkTrieOfEnv st'.env ∧
    FinalHCapsMatch st'.ctx st'.env ∧
    RecCtorsResolved st'.env ∧
    st'.cache.Ok st'.env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
    checkNativeTable (m := CheckM md) p ctorsA sortss env₃ = .ok st'.env := by
  unfold checkNativeTableCached at h
  unfold checkNativeTable
  cases ctorsA with
  | nil =>
    obtain rfl := SilentM.ok.inj h
    exact ⟨hinv₃, rfl, Nat.le_refl _, hbd₃, hlen₃, hag₃, htr₃, hcaps₃, hrc₃, hc.weaken hext₂₃, hlc, huc, rfl⟩
  | cons cA restC =>
    cases restC with
    | cons _ _ =>
      obtain rfl := SilentM.ok.inj h
      exact ⟨hinv₃, rfl, Nat.le_refl _, hbd₃, hlen₃, hag₃, htr₃, hcaps₃, hrc₃, hc.weaken hext₂₃, hlc, huc, rfl⟩
    | nil =>
      cases sortss with
      | nil =>
        obtain rfl := SilentM.ok.inj h
        exact ⟨hinv₃, rfl, Nat.le_refl _, hbd₃, hlen₃, hag₃, htr₃, hcaps₃, hrc₃, hc.weaken hext₂₃, hlc, huc, rfl⟩
      | cons sorts restS =>
        cases restS with
        | cons _ _ =>
          obtain rfl := SilentM.ok.inj h
          exact ⟨hinv₃, rfl, Nat.le_refl _, hbd₃, hlen₃, hag₃, htr₃, hcaps₃, hrc₃, hc.weaken hext₂₃, hlc, huc, rfl⟩
        | nil =>
          dsimp only at h
          by_cases hidx : Nat.beq p.nIdx 0 = true
          · rw [ite_eq_left hidx] at h
            have hidx0 : p.nIdx = 0 := Nat.eq_of_beq_eq_true hidx
            rw [structProjGuardsDirect_eq] at h
            simp only [hidx0, beq_self_eq_true, ↓reduceIte]
            exact checkStructProjTableCached_sound hinv₃ hbd₃ hlen₃ hlim₃ hag₃ htr₃ hcaps₃ hrc₃
              hext₂₃ hnoRec₂ (hetaNF rfl hidx0) hc hlc huc h
          · rw [ite_eq_right hidx] at h
            have hne : p.nIdx ≠ 0 := fun h0 => hidx (by rw [h0]; rfl)
            simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
            obtain rfl := SilentM.ok.inj h
            exact ⟨hinv₃, rfl, Nat.le_refl _, hbd₃, hlen₃, hag₃, htr₃, hcaps₃, hrc₃, hc.weaken hext₂₃, hlc, huc, rfl⟩

private theorem checkNativeTailCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {fuel : Nat} {pre : Bool} {limit₀ : Nat} {env : Env md}
    {ctx₁ : FinalHEnv md} {limit₁ : Nat} {env₁ : Env md} {indTrie₁ : FinalTrie md}
    {cvTa : ConstantVal md} {p₀ p : NativeParts md} {p₁ : InductiveShape md} {isRec : Bool}
    {ctorsH : List (CtorCheckedH md)} {sortss : List (List Level)}
    {kinds : List (List RecFieldKind)}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {st' : CachedCheckState md}
    (hnd : (p₀.ctors.map (·.1.name)).Nodup)
    (hIndJ : SumIndRunJ J env p₀.toInductiveShape (fun p₁ => nativeCapsAt p₁ isRec) env₁ cvTa p₁)
    (hpEq : p = (p₀.complete p₁).withKinds kinds)
    (hCtorsJ : SumCtorsRunJ J env₁ env₁ p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp
      p.large cvTa p.ctors (mapCtorCheckedToVal ctorsH) sortss)
    (hK : classifyFixKinds (m := CheckM md) p.cvT.name p.cvT.levelParams p.nP p.nIdx
      (mapCtorCheckedToVal ctorsH) = .ok kinds)
    (hcapsEq : nativeCaps p = nativeCapsAt p₁ isRec)
    (henv₁ : env₁ = ⟨.indInfo cvTa (nativeCapsAt p₁ isRec) :: env.consts⟩)
    (hcvTName : cvTa.name = p₀.cvT.name)
    (hTnone : env.find? p₀.cvT.name = none)
    (hinv₁ : FinalHEnvInv ctx₁)
    (hbd₁ : ∀ k p, ctx₁.findSlot? k = some p → p.1.toNat ≤ limit₁)
    (hlen₁ : ctx₁.table.len.toNat ≤ limit₁)
    (hlim₁ : limit₁ + ctorsH.length + 2 < 1073741823)
    (hag₀ : HEnvAgree ctx₁ limit₀ env)
    (hag₁ : HEnvAgree ctx₁ limit₁ env₁)
    (htr₁ : indTrie₁ = mkTrieOfEnv env₁)
    (hcaps₁ : FinalHCapsMatch ctx₁ env₁)
    (hwf₀ : EnvWF env) (hrc₀ : RecCtorsResolved env)
    (hwf₁ : EnvWF env₁) (hrc₁ : RecCtorsResolved env₁)
    (hnop₁ : ctx₁.natOps = true → NatOpGuardInv env₁)
    (hallC : ∀ cH ∈ ctorsH, cH.typeH.Wf ∧ cH.typeH.toExpr = cH.cv.type ∧
      cH.cv.name.isProjFnShape = false ∧
      cH.cv.type.hasFvar = false ∧ cH.cv.type.allLevelParamsDefined cH.cv.levelParams = true ∧
      cH.cv.type.constsResolve env₁ = true ∧ cH.cv.type.looseBVarsBounded 0 = true)
    (hc : c.Ok env₁) (hlc : lc.Sound) (huc : uc.Sound)
    (h : checkNativeTailCached fuel pre limit₀ ctx₁ limit₁ env₁ indTrie₁ cvTa p ctorsH
      (mapCtorCheckedToVal ctorsH) sortss c lc uc = .ok st') :
    FinalHEnvInv st'.ctx ∧ st'.ctx.natOps = ctx₁.natOps ∧
    limit₁ ≤ st'.limit ∧
    (∀ k p, st'.ctx.findSlot? k = some p → p.1.toNat ≤ st'.limit) ∧
    st'.ctx.table.len.toNat ≤ st'.limit ∧
    HEnvAgree st'.ctx st'.limit st'.env ∧
    st'.indTrie = mkTrieOfEnv st'.env ∧
    FinalHCapsMatch st'.ctx st'.env ∧
    RecCtorsResolved st'.env ∧
    st'.cache.Ok st'.env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
    DeclNativeRunJ J env p₀ st'.env := by
  have hfa₁ : FinalHEnvAgree env₁ ctx₁ := FinalHEnvAgree.of_caps hag₁ (HNoLateAux.of_bound hbd₁) hcaps₁
  unfold checkNativeTailCached at h
  by_cases hg : (p.large && !p.resSort.isNeverZero && decide (2 ≤ p.ctors.length)) = true
  · rw [ite_eq_left hg] at h; exact nomatch h
  rw [ite_eq_right hg] at h
  have helim : p.large = true →
      (∀ φ : LevelParam → Nat, Level.eval φ p.resSort ≠ 0) ∨ p.ctors.length < 2 := by
    intro hl
    cases hz : p.resSort.isNeverZero with
    | true => exact Or.inl fun φ => Level.isNeverZero_sound φ _ hz
    | false => exact Or.inr (Nat.lt_of_not_ge fun hge => hg (by rw [hl, hz, decide_eq_true hge]; rfl))
  rw [openPisAtFvarsDirect_eq] at h
  cases htq : openPisAtFvars (p.nP + p.nIdx) cvTa.type 0 with
  | none => simp only [htq] at h; exact nomatch h
  | some tq =>
    simp only [htq] at h
    cases hidx : checkStructFieldSortsICached fuel ctx₁ limit₁ true false p.resSort p.nP
        (tq.1.drop p.nP) [] p.nIdx c lc with
    | error _ => simp only [hidx] at h; exact nomatch h
    | ok rIdx =>
      simp only [hidx] at h
      obtain ⟨hIdxJ, _, hc1, hlc1⟩ :=
        checkStructFieldSortsICached_sound hJ hfa₁ hag₁ hwf₁ hrc₁ hnop₁ p.nIdx hc hlc hidx
      obtain ⟨hNFImp, hc2, hlc2⟩ := nativeFieldsOkH_sound hag₀ (T := p.cvT.name)
        (lps := p.cvT.levelParams) (nP := p.nP) (nIdx := p.nIdx)
        (ctorsA := mapCtorCheckedToVal ctorsH) (kinds := p.kinds) rIdx.cache rIdx.lc hc1 hlc1
      rcases hrNF : nativeFieldsOkH ctx₁ limit₀ p.cvT.name p.cvT.levelParams p.nP p.nIdx
          (mapCtorCheckedToVal ctorsH) p.kinds rIdx.cache rIdx.lc with ⟨okNF, c2, lc2⟩
      simp only [hrNF] at hNFImp hc2 hlc2 h
      cases okNF with
      | false => exact nomatch h
      | true =>
        have hNFOk : nativeFieldsOk env p.cvT.name p.cvT.levelParams p.nP p.nIdx
            (mapCtorCheckedToVal ctorsH) p.kinds = true := hNFImp rfl
        rw [nativeRulesOkDirect_eq, levelParamsToLevels_eq] at h
        by_cases hrok : nativeRulesOk p.cvR.name (p.cvR.levelParams.map .param) .never p.nP
            p.ctors.length (mapCtorCheckedToVal ctorsH) p.kinds p.rhss p.cvR.type = true
        case neg => simp [hrok] at h
        simp only [hrok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hinst : installSumCtorsH p.nP ctorsH ctx₁ limit₁ env₁ indTrie₁ with
        | error _ => simp only [hinst] at h; exact nomatch h
        | ok inst =>
          simp only [hinst] at h
          obtain ⟨hinv₂, hno₂, hlim₂, hbd₂, hlen₂, hag₂, henv₂, htr₂, hcaps₂, hext₁₂,
              hwf₂, hrc₂, hnop₂, hrec₂, hmem₂⟩ :=
            installSumCtorsH_core p.nP env₁ hinv₁ hbd₁ hlen₁ (by omega) hag₁ htr₁ hcaps₁
              id hwf₁ hrc₁ hnop₁ hallC hinst
          have hfa₂ : FinalHEnvAgree inst.env inst.ctx :=
            FinalHEnvAgree.of_caps hag₂ (HNoLateAux.of_bound hbd₂) hcaps₂
          have hc2' : c2.Ok inst.env := hc2.weaken hext₁₂
          cases hRec : checkNativeRecCached fuel pre inst.ctx inst.limit p cvTa
              (mapCtorCheckedToVal ctorsH) c2 lc2 uc with
          | error _ => simp only [hRec] at h; exact nomatch h
          | ok rRec =>
            simp only [hRec] at h
            obtain ⟨hRecJ, hrecTyW, hrecTyE, hrecNone, hrecPsh, hc3, hlc3, huc3⟩ :=
              checkNativeRecCached_sound hJ hfa₂ hag₂ hwf₂ hrc₂ hnop₂ hc2' hlc2 huc hRec
            rw [allRecRulePlain_eq] at h
            by_cases hpl : (mapCtorCheckedToVal ctorsH).all
                (fun c => Expr.recRulePlain rRec.cvRa.type p.majorIdx p.rulePrefix p.nP c.1.levelParams) = true
            case neg => simp [hpl] at h
            simp only [hpl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            let rules := sumRulesH inst.ctx inst.limit rRec.cvRa.name p.nP p.majorIdx p.rulePrefix
              rRec.cvRa.type (mapCtorCheckedToVal ctorsH) rRec.rhss
            have hrulesEq : rules = sumRules inst.env.find? rRec.cvRa.name p.nP p.majorIdx p.rulePrefix
                rRec.cvRa.type (mapCtorCheckedToVal ctorsH) rRec.rhss :=
              sumRulesH_eq hag₂ rRec.cvRa.name p.nP p.majorIdx p.rulePrefix rRec.cvRa.type _ _
            obtain ⟨hrlW, hrlTo, hlc4⟩ := hLiftRecRulesMemo_spec rules rRec.lc hlc3
            rcases hlr : hLiftRecRulesMemo rules rRec.lc with ⟨hrules, lc4⟩
            dsimp only [rules] at hrlW hrlTo hlc4 hlr
            simp only [hlr] at hrlW hrlTo hlc4 h
            let recCi : ConstantInfo md := .recInfo rRec.cvRa p.majorIdx p.rulePrefix rules
            let recHci : HConstInfo md := .recInfo ⟨rRec.cvRa.name, rRec.cvRa.levelParams, rRec.recTyH⟩
              p.majorIdx p.rulePrefix hrules
            have hrecHciW : recHci.Wf := ⟨hrecTyW, hrlW⟩
            have hrecHciTo : recHci.toConstInfo = recCi := by
              simp only [HConstInfo.toConstInfo, HConstantVal.toConstantVal, hrecTyE, hrlTo, recCi, recHci]; rfl
            obtain ⟨hinv₃, hno₃, hbd₃, hlen₃, hag₃, hcaps₃⟩ :=
              FinalHCapsMatch.refresh_of_insertSlot hinv₂ hag₂ hbd₂ (by omega) (by omega)
                (ci := recCi) hrecNone hrecHciW hrecHciTo hcaps₂
            have hrecNoneEq : inst.env.find? rRec.cvRa.name = none := by
              cases hf : inst.env.find? rRec.cvRa.name with
              | none => rfl
              | some _ => rw [hf] at hrecNone; exact nomatch hrecNone
            have hext₂₃ : EnvExt inst.env ⟨recCi :: inst.env.consts⟩ :=
              EnvExt.cons hrecNoneEq (fun _ => ne_projTableName_of_shape hrecPsh _)
            have hrc₃ : RecCtorsResolved ⟨recCi :: inst.env.consts⟩ := by
              intro c' hc' cv' mI' rP' rs' hEq rl hrl
              rcases List.mem_cons.mp hc' with rfl | hold
              · obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj hEq
                have hmemCtor : ∀ cs rhss rl', rl' ∈ sumRules inst.env.find? rRec.cvRa.name
                    p.nP p.majorIdx p.rulePrefix rRec.cvRa.type cs rhss →
                    ∃ cA ∈ cs, rl'.ctor = cA.1.name := by
                  intro cs
                  induction cs with
                  | nil => intro _ _ hm; exact nomatch hm
                  | cons c0 cs ih =>
                    intro rhss rl' hm
                    cases rhss with
                    | nil => exact nomatch hm
                    | cons rh rs =>
                      simp only [sumRules, List.mem_cons] at hm
                      rcases hm with rfl | hrest
                      · exact ⟨c0, List.mem_cons_self, rfl⟩
                      · obtain ⟨cA, hcA, hnm⟩ := ih rs rl' hrest
                        exact ⟨cA, List.mem_cons_of_mem c0 hcA, hnm⟩
                rw [hrulesEq] at hrl
                obtain ⟨cA, hcA, hnm⟩ := hmemCtor _ _ rl hrl
                have his := hmem₂ cA hcA
                rw [hnm]
                cases hf2 : inst.env.find? cA.1.name with
                | none => rw [hf2] at his; exact nomatch his
                | some ci => rw [hext₂₃.find hf2]; rfl
              · have his := hrc₂ c' hold cv' mI' rP' rs' hEq rl hrl
                cases hf2 : inst.env.find? rl.ctor with
                | none => rw [hf2] at his; exact nomatch his
                | some ci => rw [hext₂₃.find hf2]; rfl
            have hpTname : p.cvT.name = p₀.cvT.name := by
              obtain ⟨_, _, _, _, _, _, _, _, hp₁Eq, _⟩ := hIndJ
              rw [hpEq, hp₁Eq]; rfl
            have hnoRec₂ : ∀ {recName : Key md} {cv : ConstantVal md} {mI rP : Nat}
                {rs : List (RecRule md)} {rl : RecRule md} {cvj : ConstantVal md}
                {cnP cnF : Nat} {tus : List Level},
                inst.env.find? recName = some (.recInfo cv mI rP rs) → rl ∈ rs →
                inst.env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
                (cvj.type.piResult).getAppFn = .const p.cvT.name tus → False := by
              intro recName cv mI rP rs rl cvj cnP cnF tus hfRec hrl hfCtor hres
              have hf1 := hrec₂ recName cv mI rP rs hfRec
              rw [henv₁, Env.find?_cons] at hf1
              split at hf1
              · exact nomatch hf1
              · have hmem0 : ConstantInfo.recInfo cv mI rP rs ∈ env.consts := List.mem_of_find?_eq_some hf1
                have hctor0 := hrc₀ _ hmem0 cv mI rP rs rfl rl hrl
                cases hfc0 : env.find? rl.ctor with
                | none => rw [hfc0] at hctor0; exact nomatch hctor0
                | some ci0 =>
                  have hext01 : EnvExt env env₁ := by
                    rw [henv₁]
                    refine EnvExt.cons (by show env.find? cvTa.name = none; rw [hcvTName]; exact hTnone) (fun _ => ?_)
                    obtain ⟨_, _, _, _, ⟨_, hcv0, _⟩, _, _, _, _, _⟩ := hIndJ
                    have hsh0 : p₀.cvT.name.isProjFnShape = false := hcv0.2.2.1
                    show cvTa.name ≠ _; rw [hcvTName]; exact ne_projTableName_of_shape hsh0 _
                  have hciEq := (hext01.trans hext₁₂).find hfc0
                  rw [hfCtor] at hciEq; obtain rfl := Option.some.inj hciEq
                  have htyRes := (hwf₀ _ (List.mem_of_find?_eq_some hfc0)).2.2.1
                  have hresT := constsResolve_getAppFn (constsResolve_piResult _ htyRes)
                  dsimp only [ConstantInfo.toConstantVal] at hresT
                  rw [hres] at hresT
                  simp only [Expr.constsResolve, hpTname, hTnone, Option.isSome_none] at hresT
                  exact nomatch hresT
            have hetaNF : ∀ {cA : ConstantVal md × Nat}, mapCtorCheckedToVal ctorsH = [cA] → p.nIdx = 0 →
                ∀ {cv : ConstantVal md} {caps : IndCaps md},
                inst.env.find? p.cvT.name = some (.indInfo cv caps) → caps.eta = true → caps.etaFields = cA.2 := by
              intro cA hsingle hidx0 cv caps hfind heta
              have hfind1 : env₁.find? p.cvT.name = some (.indInfo cvTa (nativeCapsAt p₁ isRec)) := by
                rw [henv₁, hpTname, ← hcvTName]; exact Env.find?_cons_self _ _
              have hEq := hext₁₂.find hfind1
              rw [hfind] at hEq
              obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hEq)
              rw [← hcapsEq] at heta ⊢
              unfold nativeCaps nativeCapsAt at heta ⊢
              have hctLen : p.ctors.length = 1 := by
                have := hCtorsJ.1; rw [hsingle] at this; exact this.symm
              cases hcs : p.ctors with
              | nil => rw [hcs] at hctLen; exact nomatch hctLen
              | cons c0 rest =>
                cases rest with
                | cons _ _ => rw [hcs] at hctLen; exact nomatch hctLen
                | nil =>
                  have hcA0 := hCtorsJ.2.2 0 c0 cA (by rw [hcs]; rfl) (by rw [hsingle]; rfl)
                  exact hcA0.1.symm
            obtain ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc', hc', hlc', huc', hTbl⟩ :=
              checkNativeTableCached_sound hinv₃ hbd₃ (by omega) (by omega) hag₃
                (by show inst.indTrie.overlay recCi = _; rw [htr₂]; rfl)
                hcaps₃ hrc₃ hext₂₃ hnoRec₂ hetaNF hc3 hlc4 huc3 h
            have hFR : FormerReadJ env₁ p cvTa (mapCtorCheckedToVal ctorsH) := by
              refine Or.inl ⟨nativeCapsAt p₁ isRec, ?_⟩
              rw [henv₁, hpTname, ← hcvTName]; exact Env.find?_cons_self _ _
            refine ⟨hinv', hno'.trans (hno₃.trans hno₂), by omega, hbd', hlen', hag', htr', hcaps', hrc',
              hc', hlc', huc', ?_⟩
            refine ⟨hnd, isRec, env₁, cvTa, p₁, p, mapCtorCheckedToVal ctorsH, sortss, kinds,
              rRec.cvRa, rRec.rhss, tq.1, tq.2, rIdx.sorts,
              hIndJ, hpEq, hCtorsJ, hK, hcapsEq, helim, htq, hIdxJ, hNFOk,
              ⟨rRec.cvRa, rRec.rhss, henv₂ ▸ hRecJ, Or.inl ⟨rfl, rfl⟩⟩, ?_, hFR⟩
            rw [← henv₂]; exact (hrulesEq ▸ hTbl)

theorem checkNativeCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {fuel : Nat} {pre : Bool} {st st' : CachedCheckState md} {p₀ : NativeParts md}
    (hinv : FinalHEnvInv st.ctx)
    (hbd : ∀ k p, st.ctx.findSlot? k = some p → p.1.toNat ≤ st.limit)
    (hlen : st.ctx.table.len.toNat ≤ st.limit)
    (hag : HEnvAgree st.ctx st.limit st.env)
    (htrie : st.indTrie = mkTrieOfEnv st.env) (hcaps : FinalHCapsMatch st.ctx st.env)
    (hwf : EnvWF st.env) (hrc : RecCtorsResolved st.env)
    (hnop : st.ctx.natOps = true → NatOpGuardInv st.env)
    (hc : st.cache.Ok st.env) (hlc : st.lc.Sound) (huc : st.uc.Sound)
    (h : checkNativeCached fuel pre st p₀ = .ok st') :
    FinalHEnvInv st'.ctx ∧ st'.ctx.natOps = st.ctx.natOps ∧
    st.limit ≤ st'.limit ∧
    (∀ k p, st'.ctx.findSlot? k = some p → p.1.toNat ≤ st'.limit) ∧
    st'.ctx.table.len.toNat ≤ st'.limit ∧
    HEnvAgree st'.ctx st'.limit st'.env ∧
    st'.indTrie = mkTrieOfEnv st'.env ∧ FinalHCapsMatch st'.ctx st'.env ∧
    RecCtorsResolved st'.env ∧ st'.cache.Ok st'.env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
    DeclNativeRunJ J st.env p₀ st'.env := by
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc⟩
  dsimp only at hinv hbd hlen hag htrie hcaps hwf hrc hnop hc hlc huc ⊢
  have hfa : FinalHEnvAgree env ctx := FinalHEnvAgree.of_caps hag (HNoLateAux.of_bound hbd) hcaps
  unfold checkNativeCached at h; dsimp only at h
  rw [keysNodupFO_eq, mapCtorNames_eq] at h
  by_cases hndB : (p₀.ctors.map (·.1.name)).Nodup
  case neg =>
    have hndF : decide (p₀.ctors.map (·.1.name)).Nodup = false := decide_eq_false hndB
    simp only [hndF, Bool.not_false, ↓reduceIte] at h; exact nomatch h
  have hndT : decide (p₀.ctors.map (·.1.name)).Nodup = true := decide_eq_true hndB
  simp only [hndT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hlim : Nat.ble 1073741823 (limit + p₀.ctors.length + 3) = true
  · rw [ite_eq_left hlim] at h; exact nomatch h
  rw [ite_eq_right hlim] at h
  have hlimLt : limit + p₀.ctors.length + 3 < 1073741823 := by
    cases hb : Nat.ble 1073741823 (limit + p₀.ctors.length + 3) with
    | true => exact absurd hb hlim
    | false =>
      have : ¬ (1073741823 ≤ limit + p₀.ctors.length + 3) :=
        fun h1 => by rw [Nat.ble_eq_true_of_le h1] at hb; exact nomatch hb
      omega
  cases hInd : checkSumIndPreCached fuel pre ctx limit p₀.toInductiveShape cache lc uc with
  | error _ => simp only [hInd] at h; exact nomatch h
  | ok rInd =>
    simp only [hInd] at h
    obtain ⟨cvTa₀, s, bs, hcv0, horInd, hstrip, hp₁Eq, htyW, htyE, hc1, hlc1, huc1⟩ :=
      checkSumIndPreCached_sound hJ hfa hag hwf hrc hnop hc hlc huc hInd
    obtain ⟨hcvName, hTnoneB, hTpsh, hTfv, hTlp, hTcr, hTlb⟩ :=
      checkSumIndPreCached_wf_fields hfa hag hwf hrc hnop hc hlc huc hInd
    have hTnone : env.find? p₀.cvT.name = none := by
      rw [hcvName] at hTnoneB
      cases hf : env.find? p₀.cvT.name with
      | none => rfl
      | some _ => rw [hf] at hTnoneB; exact nomatch hTnoneB
    have hindCapsWF : ∀ isR, IndCapsWF (.indInfo rInd.cvTa (nativeCapsAt rInd.p₁ isR)) := by
      intro isR
      apply IndCapsWF.of_caps
      · intro hu
        have hle : (nativeCapsAt rInd.p₁ isR).unitParams ≤ p₀.toInductiveShape.nP + p₀.toInductiveShape.nIdx := by
          unfold nativeCapsAt at hu ⊢
          cases hcs : rInd.p₁.ctors with
          | nil => rw [hcs] at hu; exact nomatch hu
          | cons c rest =>
            cases rest with
            | cons _ _ => rw [hcs] at hu; exact nomatch hu
            | nil =>
              simp only [hcs] at hu ⊢
              have hpEq : rInd.p₁.nP = p₀.toInductiveShape.nP := by rw [hp₁Eq]; rfl
              omega
        exact stripPis_isSome_of_le hle (by rw [hstrip]; rfl)
      · intro he
        have hle : (nativeCapsAt rInd.p₁ isR).etaParams ≤ p₀.toInductiveShape.nP + p₀.toInductiveShape.nIdx := by
          unfold nativeCapsAt at he ⊢
          cases hcs : rInd.p₁.ctors with
          | nil => rw [hcs] at he; exact nomatch he
          | cons c rest =>
            cases rest with
            | cons _ _ => rw [hcs] at he; exact nomatch he
            | nil =>
              simp only [hcs] at he ⊢
              have hpEq : rInd.p₁.nP = p₀.toInductiveShape.nP := by rw [hp₁Eq]; rfl
              omega
        exact stripPis_isSome_of_le hle (by rw [hstrip]; rfl)
    let isRec0 := nativeRawRecFO p₀
    let caps0 := nativeCapsAtFO rInd.p₁ isRec0
    have hcaps0Eq : caps0 = nativeCapsAt rInd.p₁ isRec0 := nativeCapsAtFO_eq rInd.p₁ isRec0
    let indCi0 : ConstantInfo md := .indInfo rInd.cvTa caps0
    let indHci0 : HConstInfo md := .indInfo ⟨rInd.cvTa.name, rInd.cvTa.levelParams, rInd.tyH⟩ caps0
    let limit₁ := limit + 1
    let ctx₁ := (ctx.insertSlot (UInt32.ofNat limit₁) indHci0).refreshCaps limit₁
    have hci0W : indHci0.Wf := htyW
    have hci0To : indHci0.toConstInfo = indCi0 := by
      simp only [HConstInfo.toConstInfo, HConstantVal.toConstantVal, htyE, indCi0, indHci0]
    obtain ⟨hinv₁, hno₁, hbd₁, hlen₁, hag₁, hcaps₁⟩ :=
      FinalHCapsMatch.refresh_of_insertSlot hinv hag hbd (by omega) (by omega)
        (ci := indCi0) hTnoneB hci0W hci0To hcaps
    have hag₁₀ : HEnvAgree ctx₁ limit env := by
      refine ⟨fun k => ?_, fun k hci hf => by
        rw [FinalHEnv.find?_eq] at hf
        cases hfs : ctx₁.findSlot? k with
        | none => rw [hfs] at hf; exact nomatch hf
        | some p => rw [hfs] at hf; obtain rfl := Option.some.inj hf; exact hinv₁.wf k p hfs⟩
      unfold FinalHEnv.indexedFind?
      rw [FinalHEnv.refreshCaps_findSlot?]
      obtain ⟨_, _, _, _, _, _, hself, hother⟩ :=
        FinalHEnv.insertSlot_spec (slot := limit + 1) hinv (by omega) (by omega) (by omega)
          (fun k' p' hp' => by have := hbd k' p' hp'; omega) hci0W
      by_cases hk : k = rInd.cvTa.name
      · subst hk
        have hnm : indHci0.name = rInd.cvTa.name := rfl
        rw [← hnm, hself]; dsimp only
        have hsn : (UInt32.ofNat limit₁).toNat = limit + 1 := u32_toNat_ofNat_of_lt (by change limit + 1 < 2 ^ 32; omega)
        rw [ite_eq_right (fun hb => by rw [hsn] at hb; have := Nat.le_of_ble_eq_true hb; omega)]
        change Option.map HConstInfo.toConstInfo none = env.find? rInd.cvTa.name
        rw [hcvName, hTnone]; rfl
      · rw [hother k hk]; exact hag.1 k
    have hext01 : EnvExt env ⟨indCi0 :: env.consts⟩ :=
      EnvExt.cons (by show env.find? rInd.cvTa.name = none; rw [hcvName]; exact hTnone)
        (fun _ => ne_projTableName_of_shape hTpsh _)
    have hwf₁ : EnvWF ⟨indCi0 :: env.consts⟩ :=
      envWF_cons_indInfo hwf hTfv hTlp hTcr hTlb (hcaps0Eq ▸ hindCapsWF isRec0)
    have hrc₁ : RecCtorsResolved ⟨indCi0 :: env.consts⟩ :=
      hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
    have hnop₁ : ctx₁.natOps = true → NatOpGuardInv ⟨indCi0 :: env.consts⟩ :=
      fun hn => NatOpGuardInv.cons_nonDefn (hnop (hno₁ ▸ hn)) hext01 (fun _ _ _ h0 => nomatch h0)
    have hfa₁ : FinalHEnvAgree ⟨indCi0 :: env.consts⟩ ctx₁ :=
      FinalHEnvAgree.of_caps hag₁ (HNoLateAux.of_bound hbd₁) hcaps₁
    rw [openPisAtFvarsDirect_eq] at h
    cases htq : openPisAtFvars (p₀.complete rInd.p₁).nP rInd.cvTa.type 0 with
    | none => simp only [htq] at h; exact nomatch h
    | some tq =>
      simp only [htq] at h
      cases hCt : checkSumCtorsCached fuel pre ctx₁ limit₁ (p₀.complete rInd.p₁).cvT.name
          (p₀.complete rInd.p₁).cvT.levelParams (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx
          (p₀.complete rInd.p₁).resSort (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large
          (mapFvarTypeD tq.1) (p₀.complete rInd.p₁).ctors rInd.cache rInd.lc rInd.uc with
      | error _ =>
        change (match checkSumCtorsCached fuel pre ctx₁ limit₁ (p₀.complete rInd.p₁).cvT.name
            (p₀.complete rInd.p₁).cvT.levelParams (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx
            (p₀.complete rInd.p₁).resSort (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large
            (mapFvarTypeD tq.1) (p₀.complete rInd.p₁).ctors rInd.cache rInd.lc rInd.uc with
          | SilentM.error _ => SilentM.error () | SilentM.ok _ => _) = SilentM.ok st' at h
        rw [hCt] at h; exact nomatch h
      | ok rCt =>
        change (match checkSumCtorsCached fuel pre ctx₁ limit₁ (p₀.complete rInd.p₁).cvT.name
            (p₀.complete rInd.p₁).cvT.levelParams (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx
            (p₀.complete rInd.p₁).resSort (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large
            (mapFvarTypeD tq.1) (p₀.complete rInd.p₁).ctors rInd.cache rInd.lc rInd.uc with
          | SilentM.error _ => SilentM.error () | SilentM.ok _ => _) = SilentM.ok st' at h
        rw [hCt] at h; dsimp only at h
        obtain ⟨hctLen, hallWfC, hCtorsJ, hc2, hlc2, huc2⟩ :=
          checkSumCtorsCached_sound hJ hfa₁ hag₁ hwf₁ hrc₁ hnop₁ htq (hc1.weaken hext01) hlc1 huc1 hCt
        rw [classifyFixKindsDirect_eq] at h
        cases hK : classifyFixKinds (m := SilentM md) (p₀.complete rInd.p₁).cvT.name
            (p₀.complete rInd.p₁).cvT.levelParams (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx
            (mapCtorCheckedToVal rCt.ctorsH) with
        | error _ => simp only [hK] at h; exact nomatch h
        | ok kinds =>
          simp only [hK] at h
          rw [← toSilent_classifyFixKinds] at hK
          have hK' := toSilent_eq_ok hK
          simp only [indCapsEqFO_eq, nativeCapsFO_eq] at h
          by_cases hset : (nativeCaps ((p₀.complete rInd.p₁).withKinds kinds) == caps0) = true
          · rw [ite_eq_left hset] at h
            have hcapsEq : nativeCaps ((p₀.complete rInd.p₁).withKinds kinds) = nativeCapsAt rInd.p₁ isRec0 :=
              (beq_iff_eq.mp hset).trans hcaps0Eq
            have hIndJ0 : SumIndRunJ J env p₀.toInductiveShape (fun p₁ => nativeCapsAt p₁ isRec0)
                ⟨indCi0 :: env.consts⟩ rInd.cvTa rInd.p₁ :=
              ⟨cvTa₀, s, bs, rInd.cvTa, hcv0, horInd, hstrip, Or.inl rfl, hp₁Eq,
                by dsimp only [indCi0]; rw [hcaps0Eq]⟩
            have hp0len : (p₀.complete rInd.p₁).ctors.length = p₀.ctors.length := by
              simp [NativeParts.complete, hp₁Eq, InductiveShape.withSort]
            obtain ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc', hc', hlc', huc', hNatJ⟩ :=
              checkNativeTailCached_sound hJ hndB hIndJ0
                (p := (p₀.complete rInd.p₁).withKinds kinds) (kinds := kinds) (indTrie₁ := indTrie.overlay indCi0)
                rfl hCtorsJ hK' hcapsEq
                (by dsimp only [indCi0]; rw [hcaps0Eq]) hcvName hTnone hinv₁ hbd₁ (by omega) (by omega) hag₁₀ hag₁
                (by rw [htrie]; rfl) hcaps₁ hwf hrc hwf₁ hrc₁ hnop₁
                (fun cH hcH => let ⟨w1, w2, _, w4, w5, w6, w7, w8⟩ := hallWfC cH hcH; ⟨w1, w2, w4, w5, w6, w7, w8⟩)
                hc2 hlc2 huc2 h
            exact ⟨hinv', hno'.trans hno₁, by omega, hbd', hlen', hag', htr', hcaps', hrc', hc', hlc', huc', hNatJ⟩
          · rw [ite_eq_right hset] at h
            let isRec1 := nativeIsRecFO kinds
            let caps1 := nativeCapsAtFO rInd.p₁ isRec1
            have hcaps1Eq : caps1 = nativeCapsAt rInd.p₁ isRec1 := nativeCapsAtFO_eq rInd.p₁ isRec1
            let indCi1 : ConstantInfo md := .indInfo rInd.cvTa caps1
            let indHci1 : HConstInfo md := .indInfo ⟨rInd.cvTa.name, rInd.cvTa.levelParams, rInd.tyH⟩ caps1
            let ctx₁' := (ctx₁.insertSlot (UInt32.ofNat limit₁) indHci1).refreshCaps limit₁
            have hci1W : indHci1.Wf := htyW
            have hci1To : indHci1.toConstInfo = indCi1 := by
              simp only [HConstInfo.toConstInfo, HConstantVal.toConstantVal, htyE, indCi1, indHci1]
            have hexSlot : ∃ v₀, ctx₁.findSlot? indHci1.name = some (UInt32.ofNat limit₁, v₀) := by
              obtain ⟨_, _, _, _, _, _, hself, _⟩ :=
                FinalHEnv.insertSlot_spec (slot := limit + 1) hinv (by omega) (by omega) (by omega)
                  (fun k' p' hp' => by have := hbd k' p' hp'; omega) hci0W
              exact ⟨indHci0, by
                show ((ctx.insertSlot (UInt32.ofNat limit₁) indHci0).refreshCaps limit₁).findSlot? rInd.cvTa.name = _
                rw [FinalHEnv.refreshCaps_findSlot?]; exact hself⟩
            obtain ⟨hinv₁'0, hno₁'0, hN1', hS1', hP1', hlen₁'0, hself₁', hother₁'⟩ :=
              FinalHEnv.insertSlot_overwrite_spec (slot := limit + 1) hinv₁ (by omega) (by omega)
                (by omega) hexSlot hci1W
            have hinv₁' : FinalHEnvInv ctx₁' := FinalHEnv.refreshCaps_inv hinv₁'0 limit₁
            have hno₁' : ctx₁'.natOps = ctx.natOps := (FinalHEnv.refreshCaps_natOps _ _).trans (hno₁'0.trans hno₁)
            have hbd₁' : ∀ k p, ctx₁'.findSlot? k = some p → p.1.toNat ≤ limit₁ := by
              intro k p hp; rw [FinalHEnv.refreshCaps_findSlot?] at hp
              by_cases hk : k = rInd.cvTa.name
              · subst hk; rw [show indHci1.name = rInd.cvTa.name from rfl] at hself₁'
                rw [hself₁'] at hp; obtain rfl := Option.some.inj hp
                rw [u32_toNat_ofNat_of_lt (by omega)]; exact Nat.le_refl _
              · rw [hother₁' k hk] at hp; exact hbd₁ k p hp
            have hlen₁' : ctx₁'.table.len.toNat ≤ limit₁ := by
              rw [FinalHEnv.refreshCaps_table, hlen₁'0]; change _ ≤ limit + 1; omega
            have hag₁' : HEnvAgree ctx₁' limit₁ ⟨indCi1 :: env.consts⟩ := by
              refine ⟨fun k => ?_, fun k hci hf => by
                rw [FinalHEnv.find?_eq] at hf
                cases hfs : ctx₁'.findSlot? k with
                | none => rw [hfs] at hf; exact nomatch hf
                | some p => rw [hfs] at hf; obtain rfl := Option.some.inj hf; exact hinv₁'.wf k p hfs⟩
              unfold FinalHEnv.indexedFind?; rw [FinalHEnv.refreshCaps_findSlot?]
              by_cases hk : k = rInd.cvTa.name
              · subst hk
                rw [show indHci1.name = rInd.cvTa.name from rfl] at hself₁'
                rw [hself₁']; dsimp only
                rw [ite_eq_left (by rw [u32_toNat_ofNat_of_lt (by omega)]; exact Nat.ble_eq_true_of_le (Nat.le_refl _))]
                simp only [Option.map_some, hci1To, Env.find?, List.find?_cons, indCi1, ConstantInfo.name,
                  ConstantInfo.toConstantVal, beq_self_eq_true]
              · rw [hother₁' k hk]
                have h1 := hag₁.1 k; unfold FinalHEnv.indexedFind? at h1
                dsimp only [indCi1, indCi0] at h1 ⊢
                rw [env_find?_cons_ne hk] at h1 ⊢; exact h1
            have hag₁'0 : HEnvAgree ctx₁' limit env := by
              refine ⟨fun k => ?_, hag₁'.2⟩
              unfold FinalHEnv.indexedFind?; rw [FinalHEnv.refreshCaps_findSlot?]
              by_cases hk : k = rInd.cvTa.name
              · subst hk
                rw [show indHci1.name = rInd.cvTa.name from rfl] at hself₁'
                rw [hself₁']; dsimp only
                have hsn : (UInt32.ofNat limit₁).toNat = limit + 1 := u32_toNat_ofNat_of_lt (by change limit + 1 < 2 ^ 32; omega)
                rw [ite_eq_right (fun hb => by rw [hsn] at hb; have := Nat.le_of_ble_eq_true hb; omega)]
                change Option.map HConstInfo.toConstInfo none = env.find? rInd.cvTa.name
                rw [hcvName, hTnone]; rfl
              · rw [hother₁' k hk]; exact hag₁₀.1 k
            have hext01' : EnvExt env ⟨indCi1 :: env.consts⟩ :=
              EnvExt.cons (by show env.find? rInd.cvTa.name = none; rw [hcvName]; exact hTnone)
                (fun _ => ne_projTableName_of_shape hTpsh _)
            have hcaps₁' : FinalHCapsMatch ctx₁' ⟨indCi1 :: env.consts⟩ := by
              have hsameOpt : ∀ (p : Option (ConstantInfo md) → Bool) (k : Key md),
                  (∀ cv c0 c1, p (some (.indInfo cv c0)) = p (some (.indInfo cv c1))) →
                  p ((⟨indCi0 :: env.consts⟩ : Env md).find? k) =
                  p ((⟨indCi1 :: env.consts⟩ : Env md).find? k) := by
                intro p k hp
                rw [Env.find?_cons, Env.find?_cons]
                show p (if rInd.cvTa.name = k then some (.indInfo rInd.cvTa caps0) else env.find? k) =
                     p (if rInd.cvTa.name = k then some (.indInfo rInd.cvTa caps1) else env.find? k)
                split
                · exact hp rInd.cvTa caps0 caps1
                · rfl
              have hnatEq : natLitSupported ⟨indCi0 :: env.consts⟩ = natLitSupported ⟨indCi1 :: env.consts⟩ := by
                unfold natLitSupported
                rw [hsameOpt natIndOk _ (fun _ _ _ => rfl),
                    hsameOpt natZeroOk _ (fun _ _ _ => rfl),
                    hsameOpt natSuccOk _ (fun _ _ _ => rfl)]
              have hstrEq : strLitSupported ⟨indCi0 :: env.consts⟩ = strLitSupported ⟨indCi1 :: env.consts⟩ := by
                unfold strLitSupported
                rw [hnatEq,
                    hsameOpt stringTyOk _ (fun _ _ _ => rfl),
                    hsameOpt stringOfListTyOk _ (fun _ _ _ => rfl),
                    hsameOpt listTyOk _ (fun _ _ _ => rfl),
                    hsameOpt listNilTyOk _ (fun _ _ _ => rfl),
                    hsameOpt listConsTyOk _ (fun _ _ _ => rfl),
                    hsameOpt charTyOk _ (fun _ _ _ => rfl),
                    hsameOpt charOfNatTyOk _ (fun _ _ _ => rfl)]
              have hpuEq : punitReady ⟨indCi0 :: env.consts⟩ = punitReady ⟨indCi1 :: env.consts⟩ := by
                have hf0 : (⟨indCi0 :: env.consts⟩ : Env md).find? rInd.cvTa.name = some indCi0 :=
                  Env.find?_cons_self indCi0 env
                have hf1 : (⟨indCi1 :: env.consts⟩ : Env md).find? rInd.cvTa.name = some indCi1 :=
                  Env.find?_cons_self indCi1 env
                unfold punitReady; congr 1
                · by_cases hk : punitName = rInd.cvTa.name
                  · rw [hk, hf0, hf1]
                  · rw [env_find?_cons_ne (c := indCi0) hk, env_find?_cons_ne (c := indCi1) hk]
                · by_cases hk : punitRecName = rInd.cvTa.name
                  · rw [hk, hf0, hf1]
                  · rw [env_find?_cons_ne (c := indCi0) hk, env_find?_cons_ne (c := indCi1) hk]
              have hcapsPre : FinalHCapsMatch (ctx₁.insertSlot (UInt32.ofNat limit₁) indHci1) ⟨indCi1 :: env.consts⟩ :=
                ⟨hN1'.trans (hcaps₁.1.trans hnatEq), hS1'.trans (hcaps₁.2.1.trans hstrEq),
                 hP1'.trans (hcaps₁.2.2.trans hpuEq)⟩
              have hagPre : HEnvAgree (ctx₁.insertSlot (UInt32.ofNat limit₁) indHci1) limit₁ ⟨indCi1 :: env.consts⟩ := by
                refine ⟨fun k => ?_, fun k hci hf => by
                  rw [FinalHEnv.find?_eq] at hf
                  cases hfs : (ctx₁.insertSlot (UInt32.ofNat limit₁) indHci1).findSlot? k with
                  | none => rw [hfs] at hf; exact nomatch hf
                  | some p => rw [hfs] at hf; obtain rfl := Option.some.inj hf; exact hinv₁'0.wf k p hfs⟩
                have h1 := hag₁'.1 k
                unfold FinalHEnv.indexedFind? at h1 ⊢
                rw [FinalHEnv.refreshCaps_findSlot?] at h1; exact h1
              exact FinalHCapsMatch.refresh_of_ext id hagPre hcapsPre
            have hwf₁' : EnvWF ⟨indCi1 :: env.consts⟩ :=
              envWF_cons_indInfo hwf hTfv hTlp hTcr hTlb (hcaps1Eq ▸ hindCapsWF isRec1)
            have hrc₁' : RecCtorsResolved ⟨indCi1 :: env.consts⟩ :=
              hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
            have hnop₁' : ctx₁'.natOps = true → NatOpGuardInv ⟨indCi1 :: env.consts⟩ :=
              fun hn => NatOpGuardInv.cons_nonDefn (hnop (hno₁' ▸ hn)) hext01' (fun _ _ _ h0 => nomatch h0)
            have hfa₁' : FinalHEnvAgree ⟨indCi1 :: env.consts⟩ ctx₁' :=
              FinalHEnvAgree.of_caps hag₁' (HNoLateAux.of_bound hbd₁') hcaps₁'
            cases hCt' : checkSumCtorsCached fuel pre ctx₁' limit₁ (p₀.complete rInd.p₁).cvT.name
                (p₀.complete rInd.p₁).cvT.levelParams (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx
                (p₀.complete rInd.p₁).resSort (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large
                (mapFvarTypeD tq.1) (p₀.complete rInd.p₁).ctors (CheckCache.empty 512 1024 1024 256) rCt.lc rCt.uc with
            | error _ =>
              change (match checkSumCtorsCached fuel pre ctx₁' limit₁ (p₀.complete rInd.p₁).cvT.name
                  (p₀.complete rInd.p₁).cvT.levelParams (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx
                  (p₀.complete rInd.p₁).resSort (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large
                  (mapFvarTypeD tq.1) (p₀.complete rInd.p₁).ctors (CheckCache.empty 512 1024 1024 256) rCt.lc rCt.uc with
                | SilentM.error _ => SilentM.error () | SilentM.ok _ => _) = SilentM.ok st' at h
              rw [hCt'] at h; exact nomatch h
            | ok rCt' =>
              change (match checkSumCtorsCached fuel pre ctx₁' limit₁ (p₀.complete rInd.p₁).cvT.name
                  (p₀.complete rInd.p₁).cvT.levelParams (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx
                  (p₀.complete rInd.p₁).resSort (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large
                  (mapFvarTypeD tq.1) (p₀.complete rInd.p₁).ctors (CheckCache.empty 512 1024 1024 256) rCt.lc rCt.uc with
                | SilentM.error _ => SilentM.error () | SilentM.ok _ => _) = SilentM.ok st' at h
              rw [hCt'] at h; dsimp only at h
              obtain ⟨hctLen', hallWfC', hCtorsJ', hc2', hlc2', huc2'⟩ :=
                checkSumCtorsCached_sound hJ hfa₁' hag₁' hwf₁' hrc₁' hnop₁' htq
                  (CheckCache.Ok.empty _) hlc2 huc2 hCt'
              rw [classifyFixKindsDirect_eq] at h
              cases hK2 : classifyFixKinds (m := SilentM md) (p₀.complete rInd.p₁).cvT.name
                  (p₀.complete rInd.p₁).cvT.levelParams (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx
                  (mapCtorCheckedToVal rCt'.ctorsH) with
              | error _ => simp only [hK2] at h; exact nomatch h
              | ok kinds' =>
                simp only [hK2] at h
                rw [← toSilent_classifyFixKinds] at hK2
                have hK2' := toSilent_eq_ok hK2
                by_cases hset2 : (nativeCaps ((p₀.complete rInd.p₁).withKinds kinds') == caps1) = true
                case neg => rw [ite_eq_right hset2] at h; exact nomatch h
                rw [ite_eq_left hset2] at h
                have hcapsEq1 : nativeCaps ((p₀.complete rInd.p₁).withKinds kinds') = nativeCapsAt rInd.p₁ isRec1 :=
                  (beq_iff_eq.mp hset2).trans hcaps1Eq
                have hIndJ1 : SumIndRunJ J env p₀.toInductiveShape (fun p₁ => nativeCapsAt p₁ isRec1)
                    ⟨indCi1 :: env.consts⟩ rInd.cvTa rInd.p₁ :=
                  ⟨cvTa₀, s, bs, rInd.cvTa, hcv0, horInd, hstrip, Or.inl rfl, hp₁Eq,
                    by dsimp only [indCi1]; rw [hcaps1Eq]⟩
                have hp0len : (p₀.complete rInd.p₁).ctors.length = p₀.ctors.length := by
                  simp [NativeParts.complete, hp₁Eq, InductiveShape.withSort]
                obtain ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc', hc', hlc', huc', hNatJ⟩ :=
                  checkNativeTailCached_sound hJ hndB hIndJ1
                    (p := (p₀.complete rInd.p₁).withKinds kinds') (kinds := kinds') (indTrie₁ := indTrie.overlay indCi1)
                    rfl hCtorsJ' hK2' hcapsEq1
                    (by dsimp only [indCi1]; rw [hcaps1Eq]) hcvName hTnone hinv₁' hbd₁' hlen₁' (by omega) hag₁'0 hag₁'
                    (by rw [htrie]; rfl) hcaps₁' hwf hrc hwf₁' hrc₁' hnop₁'
                    (fun cH hcH => let ⟨w1, w2, _, w4, w5, w6, w7, w8⟩ := hallWfC' cH hcH; ⟨w1, w2, w4, w5, w6, w7, w8⟩)
                    hc2' hlc2' huc2' h
                exact ⟨hinv', hno'.trans hno₁', by omega, hbd', hlen', hag', htr', hcaps', hrc', hc', hlc', huc', hNatJ⟩

/-! ### 5.3 Cached modeled inductive soundness (`checkModeledCached_sound`) -/

private theorem hFindCVAt_spec {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) {k : Key md} {cvH : HConstantVal md}
    (h : hFindCVAt ctx limit k = some cvH) :
    cvH.type.Wf ∧ env.findCV? k = some cvH.toConstantVal := by
  unfold hFindCVAt at h
  cases hf : ctx.indexedFind? limit k with
  | none => rw [hf] at h; exact nomatch h
  | some hci =>
    rw [hf] at h; obtain rfl := Option.some.inj h
    have hwf := hag.indexedFind?_wf hf
    have he := hag.1 k; rw [hf] at he
    have htyW : hci.toConstantVal.type.Wf := by
      cases hci with
      | axiomInfo _ | indInfo _ _ | ctorInfo _ _ _ => exact hwf
      | defnInfo _ _ _ | thmInfo _ _ | recInfo _ _ _ _ => exact hwf.1
      | projInfo _ => exact .sort (.succ .zero)
    refine ⟨htyW, ?_⟩
    unfold Env.findCV?; rw [← he]; simp only [Option.map_some]
    cases hci <;> rfl

private theorem checkDefEqListCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel depth : Nat} :
    ∀ {as bs : List (Expr md)} {c : CheckCache md} {lc : LiftCache md} {r : CacheLcRes md},
      c.Ok env → lc.Sound →
      checkDefEqListCached fuel ctx limit depth as bs c lc = .ok r →
      DefEqListJ J env depth as bs ∧ r.cache.Ok env ∧ r.lc.Sound
  | [], [], c, lc, r, hc, hlc, h => by
    obtain rfl := SilentM.ok.inj h; exact ⟨trivial, hc, hlc⟩
  | [], _ :: _, _, _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, _, h => nomatch h
  | a :: as, b :: bs, c, lc, r, hc, hlc, h => by
    unfold checkDefEqListCached at h
    rw [exprEqFO_eq] at h
    by_cases heq : (a == b) = true
    · rw [ite_eq_left heq] at h
      have hab : a = b := beq_iff_eq.mp heq
      obtain ⟨hrest, hc', hlc'⟩ := checkDefEqListCached_sound hJ hfa hag hwf hrc hnop hc hlc h
      exact ⟨⟨hab ▸ hJ.defeq env depth a a Rules.DefEq.refl, hrest⟩, hc', hlc'⟩
    · rw [ite_eq_right heq] at h
      obtain ⟨haW, haE, hlc1, hc1⟩ := hLiftExprIC_spec a hlc hc
      rcases hl1 : hLiftExprIC a lc c with ⟨aH, lc1, c1⟩
      simp only [hl1] at haW haE hlc1 hc1 h
      obtain ⟨hbW, hbE, hlc2, hc2⟩ := hLiftExprIC_spec b hlc1 hc1
      rcases hl2 : hLiftExprIC b lc1 c1 with ⟨bH, lc2, c2⟩
      simp only [hl2] at hbW hbE hlc2 hc2 h
      obtain ⟨hcrA, hc2a⟩ := hConstsResolveAtC_sound hag haW hc2
      rcases hrA : hConstsResolveAtC ctx limit aH c2 with ⟨okA, c2a⟩
      simp only [hrA] at hcrA hc2a h
      cases okA with
      | false => exact nomatch h
      | true =>
        obtain ⟨hcrB, hc2b⟩ := hConstsResolveAtC_sound hag hbW hc2a
        rcases hrB : hConstsResolveAtC ctx limit bH c2a with ⟨okB, c2b⟩
        simp only [hrB] at hcrB hc2b h
        cases okB with
        | false => exact nomatch h
        | true =>
          cases hde : isDefEqCached fuel ctx depth aH bH c2b with
          | err => simp only [hde] at h; exact nomatch h
          | ok okD c3 =>
            simp only [hde] at h
            cases okD with
            | false => exact nomatch h
            | true =>
              obtain ⟨hc3, hDef⟩ := isDefEqCached_sound hfa hwf hrc hnop haW hbW (hcrA rfl) (hcrB rfl) hc2b hde
              obtain ⟨hrest, hc', hlc'⟩ := checkDefEqListCached_sound hJ hfa hag hwf hrc hnop hc3 hlc2 h
              exact ⟨⟨hJ.defeq env depth a b (haE ▸ hbE ▸ hDef rfl), hrest⟩, hc', hlc'⟩

private theorem checkTypedListCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel depth : Nat} :
    ∀ {as ts : List (Expr md)} {c : CheckCache md} {lc : LiftCache md} {r : CacheLcRes md},
      c.Ok env → lc.Sound →
      checkTypedListCached fuel ctx limit depth as ts c lc = .ok r →
      TypedListJ J env depth as ts ∧ r.cache.Ok env ∧ r.lc.Sound
  | [], [], c, lc, r, hc, hlc, h => by
    obtain rfl := SilentM.ok.inj h; exact ⟨trivial, hc, hlc⟩
  | [], _ :: _, _, _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, _, h => nomatch h
  | a :: as, t :: ts, c, lc, r, hc, hlc, h => by
    unfold checkTypedListCached at h
    obtain ⟨haW, haE, hlc1, hc1⟩ := hLiftExprIC_spec a hlc hc
    rcases hl1 : hLiftExprIC a lc c with ⟨aH, lc1, c1⟩
    simp only [hl1] at haW haE hlc1 hc1 h
    obtain ⟨htW, htE, hlc2, hc2⟩ := hLiftExprIC_spec t hlc1 hc1
    rcases hl2 : hLiftExprIC t lc1 c1 with ⟨tH, lc2, c2⟩
    simp only [hl2] at htW htE hlc2 hc2 h
    obtain ⟨hcrA, hc2a⟩ := hConstsResolveAtC_sound hag haW hc2
    rcases hrA : hConstsResolveAtC ctx limit aH c2 with ⟨okA, c2a⟩
    simp only [hrA] at hcrA hc2a h
    cases okA with
    | false => exact nomatch h
    | true =>
      obtain ⟨hcrT, hc2b⟩ := hConstsResolveAtC_sound hag htW hc2a
      rcases hrT : hConstsResolveAtC ctx limit tH c2a with ⟨okT, c2b⟩
      simp only [hrT] at hcrT hc2b h
      cases okT with
      | false => exact nomatch h
      | true =>
        cases hinf : inferCached fuel ctx depth aH c2b with
        | err => simp only [hinf] at h; exact nomatch h
        | ok tyH c3 =>
          simp only [hinf] at h
          obtain ⟨htyW, htyRes, hInfR, hc3⟩ := inferCached_sound hfa hwf hrc hnop haW (hcrA rfl) hc2b hinf
          cases hde : isDefEqCached fuel ctx depth tyH tH c3 with
          | err => simp only [hde] at h; exact nomatch h
          | ok okD c4 =>
            simp only [hde] at h
            cases okD with
            | false => exact nomatch h
            | true =>
              obtain ⟨hc4, hDef⟩ := isDefEqCached_sound hfa hwf hrc hnop htyW htW htyRes (hcrT rfl) hc3 hde
              obtain ⟨hrest, hc', hlc'⟩ := checkTypedListCached_sound hJ hfa hag hwf hrc hnop hc4 hlc2 h
              exact ⟨⟨⟨tyH.toExpr, hJ.infer env depth a tyH.toExpr (haE ▸ hInfR),
                hJ.defeq env depth tyH.toExpr t (htE ▸ hDef rfl)⟩, hrest⟩, hc', hlc'⟩

private theorem checkAnnotListCached_ok {md : Mode}
    {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel depth : Nat} :
    ∀ {as : List (Expr md)} {c : CheckCache md} {lc : LiftCache md} {r : CacheLcRes md},
      c.Ok env → lc.Sound →
      checkAnnotListCached fuel ctx limit depth as c lc = .ok r →
      r.cache.Ok env ∧ r.lc.Sound
  | [], c, lc, r, hc, hlc, h => by obtain rfl := SilentM.ok.inj h; exact ⟨hc, hlc⟩
  | a :: as, c, lc, r, hc, hlc, h => by
    unfold checkAnnotListCached at h
    obtain ⟨haW, _, hlc1, hc1⟩ := hLiftExprIC_spec a hlc hc
    rcases hl1 : hLiftExprIC a lc c with ⟨aH, lc1, c1⟩
    simp only [hl1] at haW hlc1 hc1 h
    obtain ⟨hcrA, hc1a⟩ := hConstsResolveAtC_sound hag haW hc1
    rcases hrA : hConstsResolveAtC ctx limit aH c1 with ⟨okA, c1a⟩
    simp only [hrA] at hcrA hc1a h
    cases okA with
    | false => exact nomatch h
    | true =>
      cases hann : annotateCached fuel ctx false depth aH c1a with
      | err => simp only [hann] at h; exact nomatch h
      | ok aA c2 =>
        simp only [hann] at h
        obtain ⟨_, _, _, hc2⟩ := annotateCached_sound hfa hwf hrc hnop haW (hcrA rfl) hc1a hann
        by_cases heq : hexprEqFO aA aH = true
        · rw [ite_eq_left heq] at h
          exact checkAnnotListCached_ok hfa hag hwf hrc hnop hc2 hlc1 h
        · rw [ite_eq_right heq] at h; exact nomatch h

private theorem checkIotaSidesTyCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctxSelf : FinalHEnv md} {limitSelf : Nat} {envSelf : Env md}
    (hfa : FinalHEnvAgree envSelf ctxSelf) (hag : HEnvAgree ctxSelf limitSelf envSelf)
    (hwf : EnvWF envSelf) (hrc : RecCtorsResolved envSelf)
    (hnop : ctxSelf.natOps = true → NatOpGuardInv envSelf)
    {fuel depth : Nat} {alphaS lhsS rhsS : Expr md}
    {c : CheckCache md} {lc : LiftCache md} {r : CacheLcRes md}
    (hc : c.Ok envSelf) (hlc : lc.Sound)
    (h : checkIotaSidesTyCached fuel ctxSelf limitSelf depth alphaS lhsS rhsS c lc = .ok r) :
    (∃ tl, J.infer envSelf depth lhsS tl ∧ J.defeq envSelf depth tl alphaS) ∧
    (∃ tr, J.infer envSelf depth rhsS tr ∧ J.defeq envSelf depth tr alphaS) ∧
    r.cache.Ok envSelf ∧ r.lc.Sound := by
  unfold checkIotaSidesTyCached at h
  obtain ⟨haW, haE, hlc1, hc1⟩ := hLiftExprIC_spec alphaS hlc hc
  rcases hl1 : hLiftExprIC alphaS lc c with ⟨alphaH, lc1, c1⟩
  simp only [hl1] at haW haE hlc1 hc1 h
  obtain ⟨hlW, hlE, hlc2, hc2⟩ := hLiftExprIC_spec lhsS hlc1 hc1
  rcases hl2 : hLiftExprIC lhsS lc1 c1 with ⟨lhsH, lc2, c2⟩
  simp only [hl2] at hlW hlE hlc2 hc2 h
  obtain ⟨hrW, hrE, hlc3, hc3⟩ := hLiftExprIC_spec rhsS hlc2 hc2
  rcases hl3 : hLiftExprIC rhsS lc2 c2 with ⟨rhsH, lc3, c3⟩
  simp only [hl3] at hrW hrE hlc3 hc3 h
  obtain ⟨hcrA, hc3a⟩ := hConstsResolveAtC_sound hag haW hc3
  rcases hrA : hConstsResolveAtC ctxSelf limitSelf alphaH c3 with ⟨okA, c3a⟩
  simp only [hrA] at hcrA hc3a h
  cases okA with
  | false => exact nomatch h
  | true =>
    obtain ⟨hcrL, hc3b⟩ := hConstsResolveAtC_sound hag hlW hc3a
    rcases hrL : hConstsResolveAtC ctxSelf limitSelf lhsH c3a with ⟨okL, c3b⟩
    simp only [hrL] at hcrL hc3b h
    cases okL with
    | false => exact nomatch h
    | true =>
      obtain ⟨hcrR, hc3c⟩ := hConstsResolveAtC_sound hag hrW hc3b
      rcases hrR : hConstsResolveAtC ctxSelf limitSelf rhsH c3b with ⟨okR, c3c⟩
      simp only [hrR] at hcrR hc3c h
      cases okR with
      | false => exact nomatch h
      | true =>
        cases hinfL : inferCached fuel ctxSelf depth lhsH c3c with
        | err => simp only [hinfL] at h; exact nomatch h
        | ok tl c4 =>
          simp only [hinfL] at h
          obtain ⟨htlW, htlRes, hInfL, hc4⟩ := inferCached_sound hfa hwf hrc hnop hlW (hcrL rfl) hc3c hinfL
          cases hdeL : isDefEqCached fuel ctxSelf depth tl alphaH c4 with
          | err => simp only [hdeL] at h; exact nomatch h
          | ok okDL c5 =>
            simp only [hdeL] at h
            cases okDL with
            | false => exact nomatch h
            | true =>
              obtain ⟨hc5, hDefL⟩ := isDefEqCached_sound hfa hwf hrc hnop htlW haW htlRes (hcrA rfl) hc4 hdeL
              cases hinfR : inferCached fuel ctxSelf depth rhsH c5 with
              | err => simp only [hinfR] at h; exact nomatch h
              | ok tr c6 =>
                simp only [hinfR] at h
                obtain ⟨htrW, htrRes, hInfR, hc6⟩ := inferCached_sound hfa hwf hrc hnop hrW (hcrR rfl) hc5 hinfR
                cases hdeR : isDefEqCached fuel ctxSelf depth tr alphaH c6 with
                | err => simp only [hdeR] at h; exact nomatch h
                | ok okDR c7 =>
                  simp only [hdeR] at h
                  cases okDR with
                  | false => exact nomatch h
                  | true =>
                    obtain ⟨hc7, hDefR⟩ := isDefEqCached_sound hfa hwf hrc hnop htrW haW htrRes (hcrA rfl) hc6 hdeR
                    obtain rfl := SilentM.ok.inj h
                    exact ⟨⟨tl.toExpr, hJ.infer envSelf depth lhsS tl.toExpr (hlE ▸ hInfL),
                        hJ.defeq envSelf depth tl.toExpr alphaS (haE ▸ hDefL rfl)⟩,
                      ⟨tr.toExpr, hJ.infer envSelf depth rhsS tr.toExpr (hrE ▸ hInfR),
                        hJ.defeq envSelf depth tr.toExpr alphaS (haE ▸ hDefR rfl)⟩,
                      hc7, hlc3⟩

private theorem allNestedPinsOkH_sound {md : Mode} {ctxSelf : FinalHEnv md} {limitSelf : Nat}
    {envSelf : Env md} (hagS : HEnvAgree ctxSelf limitSelf envSelf)
    (rP : Nat) (lps : List LevelParam) :
    ∀ (pins : List (Expr md)) (c : CheckCache md) (lc : LiftCache md),
      c.Ok envSelf → lc.Sound →
      let r := allNestedPinsOkH ctxSelf limitSelf rP lps pins c lc
      (r.ok = true → pins.all (fun pin => !pin.hasFvar && pin.looseBVarsBounded rP &&
        pin.constsResolve envSelf && pin.allLevelParamsDefined lps) = true) ∧
      r.cache.Ok envSelf ∧ r.lc.Sound
  | [], c, lc, hc, hlc => ⟨fun _ => rfl, hc, hlc⟩
  | p :: rest, c, lc, hc, hlc => by
    unfold allNestedPinsOkH
    obtain ⟨hpW, hpE, hlc1, hc1⟩ := hLiftExprIC_spec p hlc hc
    rcases hl : hLiftExprIC p lc c with ⟨pH, lc1, c1⟩
    simp only [hl] at hpW hpE hlc1 hc1 ⊢
    by_cases hsc : (!HExpr.hasFvar pH && HExpr.looseBVarsBounded rP pH && hAllLevelParamsDefined lps pH) = true
    case neg => simp only [hsc, Bool.not_false, ↓reduceIte]; exact ⟨(fun h => nomatch h), hc1, hlc1⟩
    simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hcrImp, hc2⟩ := hConstsResolveAtC_sound hagS hpW hc1
    rcases hcr : hConstsResolveAtC ctxSelf limitSelf pH c1 with ⟨okR, c2⟩
    simp only [hcr] at hcrImp hc2 ⊢
    cases okR with
    | false => exact ⟨(fun h => nomatch h), hc2, hlc1⟩
    | true =>
      obtain ⟨hrest, hc3, hlc3⟩ := allNestedPinsOkH_sound hagS rP lps rest c2 lc1 hc2 hlc1
      refine ⟨fun h => ?_, hc3, hlc3⟩
      rw [hpW.hasFvar_eq, hpW.looseBVarsBounded_eq rP, hAllLevelParamsDefined_eq lps hpW, hpE] at hsc
      simp only [Bool.and_eq_true] at hsc
      simp only [List.all_cons, hsc.1.1, hsc.1.2, hsc.2, hpE ▸ hcrImp rfl, hrest h, Bool.and_self]

private theorem nestedRuleShapeH_sound {md : Mode}
    {ctx₂ : FinalHEnv md} {limit₂ : Nat} {env₂ : Env md} (hag₂ : HEnvAgree ctx₂ limit₂ env₂)
    {ctxSelf : FinalHEnv md} {limitSelf : Nat} {envSelf : Env md} (hagS : HEnvAgree ctxSelf limitSelf envSelf)
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md) (mI rP cnP j : Nat)
    (c : CheckCache md) (lc : LiftCache md) (hc : c.Ok envSelf) (hlc : lc.Sound) :
    let ns := nestedRuleShapeH ctx₂ limit₂ ctxSelf limitSelf cvName lps tyA mI rP cnP j c lc
    (ns.ok = true → nestedRuleShape env₂ envSelf cvName lps tyA mI rP cnP j = some (ns.lvls, ns.pins)) ∧
    ns.cache.Ok envSelf ∧ ns.lc.Sound := by
  unfold nestedRuleShapeH
  by_cases hpre : (ctx₂.hasAt limit₂ (auxKey (auxKey cvName .model) (.iota j)) && decide (rP ≤ mI)) = true
  case neg => rw [ite_eq_right hpre]; exact ⟨(fun h => nomatch h), hc, hlc⟩
  rw [ite_eq_left hpre]
  obtain ⟨hiota, hle⟩ := (Bool.and_eq_true _ _).mp hpre
  rw [FinalHEnv.hasAt_eq, indexedFind?_isSome_eq hag₂] at hiota
  have hleN : rP ≤ mI := of_decide_eq_true hle
  cases hst : stripPisFO mI tyA with
  | none => dsimp only; exact ⟨(fun h => nomatch h), hc, hlc⟩
  | some p =>
    rcases p with ⟨p1, p2⟩
    dsimp only
    cases p2 with
    | forallE dom body bm =>
      dsimp only
      cases hfn : dom.getAppFn with
      | const D lvls =>
        dsimp only
        let k := mI - rP
        let pins := mapLowerBVars k 0 (dom.getAppArgsFast.take cnP)
        by_cases hcond : (Nat.beq dom.getAppArgsFast.length (cnP + k) &&
            exprListEqFO (dom.getAppArgsFast.take cnP) (mapLiftLooseBVarsDirect k 0 pins) &&
            exprListEqFO (dom.getAppArgsFast.drop cnP) (mkBVarDesc k) &&
            allLevelsParamsDefined lps lvls) = true
        case neg => rw [ite_eq_right hcond]; exact ⟨(fun h => nomatch h), hc, hlc⟩
        rw [ite_eq_left hcond]
        obtain ⟨hpOk, hc1, hlc1⟩ := allNestedPinsOkH_sound hagS rP lps pins c lc hc hlc
        rcases hrp : allNestedPinsOkH ctxSelf limitSelf rP lps pins c lc with ⟨okP, c1, lc1⟩
        simp only [hrp] at hpOk hc1 hlc1 ⊢
        cases okP with
        | false => exact ⟨(fun h => nomatch h), hc1, hlc1⟩
        | true =>
          refine ⟨fun _ => ?_, hc1, hlc1⟩
          unfold nestedRuleShape
          rw [stripPisFO_eq] at hst
          have hhiota : (env₂.findCV? (auxKey (auxKey cvName .model) (.iota j))).isSome = true := by
            unfold Env.findCV?
            cases hf : env₂.find? (auxKey (auxKey cvName .model) (.iota j)) with
            | none => rw [hf] at hiota; exact nomatch hiota
            | some _ => rfl
          simp only [Expr.getAppArgsFast_eq, natBeq_eq_beq, exprListEqFO_eq,
            mapLiftLooseBVarsDirect_eq, mkBVarDesc_eq, allLevelsParamsDefined_eq, Bool.and_eq_true] at hcond
          have hpinsEq : pins = (dom.getAppArgs.take cnP).map (Expr.lowerBVars k 0) := by
            simp only [pins, mapLowerBVars_eq, Expr.getAppArgsFast_eq]
          rw [if_pos ⟨hhiota, hleN⟩, hst]
          dsimp only
          rw [hfn]
          dsimp only
          rw [← hpinsEq]
          rw [if_pos ⟨beq_iff_eq.mp hcond.1.1.1, hcond.1.1.2, hcond.1.2, hpOk rfl, hcond.2⟩]
          simp only [↓reduceIte]; rfl
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _
      | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => dsimp only; exact ⟨(fun h => nomatch h), hc, hlc⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => dsimp only; exact ⟨(fun h => nomatch h), hc, hlc⟩

private theorem checkIotaThmCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx₂ : FinalHEnv md} {limit₂ : Nat} {env₂ : Env md} (hag₂ : HEnvAgree ctx₂ limit₂ env₂)
    {ctxSelf : FinalHEnv md} {limitSelf : Nat} {envSelf : Env md}
    (hfaS : FinalHEnvAgree envSelf ctxSelf) (hagS : HEnvAgree ctxSelf limitSelf envSelf)
    (hwfS : EnvWF envSelf) (hrcS : RecCtorsResolved envSelf)
    (hnopS : ctxSelf.natOps = true → NatOpGuardInv envSelf)
    {fuel : Nat} {blockNames : List (Key md)} {cvName : Key md} {lps : List LevelParam}
    {tyA : Expr md} {mI rP j : Nat} {r : RecRule md} {cvj : ConstantVal md}
    {cnP cnF : Nat} {rhsA : Expr md}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md}
    {res : CacheLcRes md × UnliftCache md}
    (hc : c.Ok envSelf) (hlc : lc.Sound) (huc : uc.Sound)
    (h : checkIotaThmCached fuel ctx₂ limit₂ ctxSelf limitSelf blockNames cvName lps tyA
      mI rP j r cvj cnP cnF rhsA c lc uc = .ok res) :
    IotaThmRunJ J env₂ envSelf (fun n => if blockNames.contains n then auxKey n .model else n)
      cvName lps tyA mI rP j r cvj cnP cnF rhsA ∧
    res.1.cache.Ok envSelf ∧ res.1.lc.Sound ∧ res.2.Sound := by
  unfold checkIotaThmCached at h
  cases hcv : hFindCVAt ctx₂ limit₂ (auxKey (auxKey cvName .model) (.iota j)) with
  | none => simp only [hcv] at h; exact nomatch h
  | some cvtH =>
    simp only [hcv] at h
    obtain ⟨hcvtW, hcvtFind⟩ := hFindCVAt_spec hag₂ hcv
    rw [natListEqFO_eq] at h
    by_cases hlps : (cvtH.levelParams == lps) = true
    case neg => simp [hlps] at h
    simp only [hlps, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hlpsEq : cvtH.toConstantVal.levelParams = lps := beq_iff_eq.mp hlps
    obtain ⟨hcvtE, huc1⟩ := hToExprMemo_spec uc hcvtW huc
    rcases hto : hToExprMemo cvtH.type uc with ⟨cvtTy, uc1⟩
    simp only [hto] at hcvtE huc1 h
    rw [openPisAtFvarsDirect_eq] at h
    cases hop : openPisAtFvars (rP + cnF) cvtTy 0 with
    | none => simp only [hop] at h; exact nomatch h
    | some p0 =>
      simp only [hop] at h
      simp only [Expr.getAppArgsFast_eq, isEqHeadFO_eq, natBeq_eq_beq] at h
      by_cases heqH : (isEqHead p0.2.getAppFn && (p0.2.getAppArgs.length == 3)) = true
      case neg => simp [heqH] at h
      simp only [heqH, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨heqHead, hlen3⟩ := (Bool.and_eq_true _ _).mp heqH
      have hlen3Eq : p0.2.getAppArgs.length = 3 := beq_iff_eq.mp hlen3
      simp only [exprEqFO_eq, levelParamsToLevels_eq, natBeq_eq_beq, exprListEqFO_eq,
        ctorTeleOkFO_eq] at h
      by_cases hshape : ((((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppFn ==
            Expr.const (renameKeyBlock blockNames cvName) (lps.map .param)) &&
          ((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.length == mI + 1) &&
          ((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.take rP == p0.1.take rP) &&
          ((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.getLastD (.bvar 0) ==
            Expr.mkAppN (.const (renameKeyBlock blockNames r.ctor) (cvj.levelParams.map .param))
              (p0.1.take cnP ++ p0.1.drop rP)) &&
          Expr.ctorTeleOk cvj.type (cnP + cnF))) = true
      case neg =>
        have hsf := Bool.eq_false_iff.mpr hshape
        simp only [hsf, Bool.not_false, ↓reduceIte] at h; exact nomatch h
      simp only [hshape, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hsh1 := (Bool.and_eq_true _ _).mp hshape
      have hsh2 := (Bool.and_eq_true _ _).mp hsh1.1
      have hsh3 := (Bool.and_eq_true _ _).mp hsh2.1
      have hsh4 := (Bool.and_eq_true _ _).mp hsh3.1
      have hfn : (p0.2.getAppArgs.getD 1 (.bvar 0)).getAppFn == Expr.const (renameKeyBlock blockNames cvName) (lps.map .param) := hsh4.1
      have hlar : (p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.length == mI + 1 := hsh4.2
      have hpre : (p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.take rP == p0.1.take rP := hsh3.2
      have hmaj : (p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.getLastD (.bvar 0) ==
          Expr.mkAppN (.const (renameKeyBlock blockNames r.ctor) (cvj.levelParams.map .param))
            (p0.1.take cnP ++ p0.1.drop rP) := hsh2.2
      have hct : Expr.ctorTeleOk cvj.type (cnP + cnF) = true := hsh1.2
      have hrenK : ∀ k, renameKeyBlock blockNames k =
          if blockNames.contains k then auxKey k .model else k := by
        intro k; unfold renameKeyBlock; rw [keyListContainsFO_eq]
      rw [hrenK cvName] at hfn; rw [hrenK r.ctor] at hmaj
      rw [instPisAtDirect_eq, renameConstsBlock_eq] at h
      cases hp1 : Expr.instPisAt (p0.1.take cnP ++ p0.1.drop rP)
          (cvj.type.renameConsts fun n => if blockNames.contains n then auxKey n .model else n) with
      | none => simp only [hp1] at h; exact nomatch h
      | some p1 =>
        simp only [hp1] at h
        by_cases hclen : (p1.2.getAppArgs.length == cnP + (mI - rP)) = true
        case neg => simp [hclen] at h
        simp only [hclen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hr1 : checkDefEqListCached fuel ctxSelf limitSelf (rP + cnF)
            (((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.drop rP).take (mI - rP))
            (p1.2.getAppArgs.drop cnP) c lc with
        | error _ => simp only [hr1] at h; exact nomatch h
        | ok r1 =>
          simp only [hr1] at h
          obtain ⟨hd1, hc1, hlc1⟩ := checkDefEqListCached_sound hJ hfaS hagS hwfS hrcS hnopS hc hlc hr1
          rw [mapFvarTypeD_eq] at h
          cases hr2 : checkDefEqListCached fuel ctxSelf limitSelf (rP + cnF)
              ((p0.1.drop rP).map Expr.fvarTypeD) (p1.1.drop cnP) r1.cache r1.lc with
          | error _ => simp only [hr2] at h; exact nomatch h
          | ok r2 =>
            simp only [hr2] at h
            obtain ⟨hd2, hc2, hlc2⟩ := checkDefEqListCached_sound hJ hfaS hagS hwfS hrcS hnopS hc1 hlc1 hr2
            rw [instPisAtDirect_eq, renameConstsBlock_eq] at h
            cases hp2 : Expr.instPisAt (p0.1.take rP)
                (tyA.renameConsts fun n => if blockNames.contains n then auxKey n .model else n) with
            | none => simp only [hp2] at h; exact nomatch h
            | some p2 =>
              simp only [hp2] at h
              rw [mapFvarTypeD_eq] at h
              cases hr3 : checkDefEqListCached fuel ctxSelf limitSelf (rP + cnF)
                  ((p0.1.take rP).map Expr.fvarTypeD) p2.1 r2.cache r2.lc with
              | error _ => simp only [hr3] at h; exact nomatch h
              | ok r3 =>
                simp only [hr3] at h
                obtain ⟨hd3, hc3, hlc3⟩ := checkDefEqListCached_sound hJ hfaS hagS hwfS hrcS hnopS hc2 hlc2 hr3
                rw [openPisAtFvarsDirect_eq] at h
                cases hp3 : openPisAtFvars rP tyA 0 with
                | none => simp only [hp3] at h; exact nomatch h
                | some p3 =>
                  simp only [hp3] at h
                  rw [instPisAtDirect_eq] at h
                  cases hp4 : Expr.instPisAt (p3.1.take cnP) cvj.type with
                  | none => simp only [hp4] at h; exact nomatch h
                  | some p4 =>
                    simp only [hp4] at h
                    rw [mapFvarTypeD_eq] at h
                    cases hr4 : checkDefEqListCached fuel ctxSelf limitSelf (rP + cnF)
                        ((p3.1.take cnP).map Expr.fvarTypeD) p4.1 r3.cache r3.lc with
                    | error _ => simp only [hr4] at h; exact nomatch h
                    | ok r4 =>
                      simp only [hr4] at h
                      obtain ⟨hd4, hc4, hlc4⟩ := checkDefEqListCached_sound hJ hfaS hagS hwfS hrcS hnopS hc3 hlc3 hr4
                      rw [openPisAtFvarsDirect_eq] at h
                      cases hp5 : openPisAtFvars cnF p4.2 rP with
                      | none => simp only [hp5] at h; exact nomatch h
                      | some p5 =>
                        simp only [hp5] at h
                        rw [instLamsAtDirect_eq] at h
                        cases hp6 : Expr.instLamsAt (p3.1 ++ p5.1) rhsA with
                        | none => simp only [hp6] at h; exact nomatch h
                        | some p6 =>
                          simp only [hp6] at h
                          rw [mapFvarTypeD_eq] at h
                          cases hr5 : checkDefEqListCached fuel ctxSelf limitSelf (rP + cnF)
                              ((p3.1 ++ p5.1).map Expr.fvarTypeD) p6.1 r4.cache r4.lc with
                          | error _ => simp only [hr5] at h; exact nomatch h
                          | ok r5 =>
                            simp only [hr5] at h
                            obtain ⟨hd5, hc5, hlc5⟩ := checkDefEqListCached_sound hJ hfaS hagS hwfS hrcS hnopS hc4 hlc4 hr5
                            rw [renameConstsBlock_eq] at h
                            let rhsApplied := Expr.mkAppN
                              (rhsA.renameConsts fun n => if blockNames.contains n then auxKey n .model else n) p0.1
                            obtain ⟨hRSW, hRSE, hlcA, hcA⟩ := hLiftExprIC_spec (p0.2.getAppArgs.getD 2 (.bvar 0)) hlc5 hc5
                            rcases hlA : hLiftExprIC (p0.2.getAppArgs.getD 2 (.bvar 0)) r5.lc r5.cache with ⟨rhsSH, lcA, cA⟩
                            simp only [hlA] at hRSW hRSE hlcA hcA h
                            obtain ⟨hRAW, hRAE, hlcB, hcB⟩ := hLiftExprIC_spec rhsApplied hlcA hcA
                            rcases hlB : hLiftExprIC rhsApplied lcA cA with ⟨rhsAH, lcB, cB⟩
                            have hlB' := hlB; dsimp only [rhsApplied] at hlB'
                            simp only [hlB] at hRAW hRAE hlcB hcB; simp only [hlB'] at h
                            obtain ⟨hcr1, hcB1⟩ := hConstsResolveAtC_sound hagS hRSW hcB
                            rcases hr1' : hConstsResolveAtC ctxSelf limitSelf rhsSH cB with ⟨ok1, cB1⟩
                            simp only [hr1'] at hcr1 hcB1 h
                            cases ok1 with
                            | false => exact nomatch h
                            | true =>
                              obtain ⟨hcr2, hcB2⟩ := hConstsResolveAtC_sound hagS hRAW hcB1
                              rcases hr2' : hConstsResolveAtC ctxSelf limitSelf rhsAH cB1 with ⟨ok2, cB2⟩
                              simp only [hr2'] at hcr2 hcB2 h
                              cases ok2 with
                              | false => exact nomatch h
                              | true =>
                                cases hde : isDefEqCached fuel ctxSelf (rP + cnF) rhsSH rhsAH cB2 with
                                | err => simp only [hde] at h; exact nomatch h
                                | ok okD c6 =>
                                  simp only [hde] at h
                                  cases okD with
                                  | false => exact nomatch h
                                  | true =>
                                    obtain ⟨hc6, hDefR⟩ := isDefEqCached_sound hfaS hwfS hrcS hnopS hRSW hRAW
                                      (hcr1 rfl) (hcr2 rfl) hcB2 hde
                                    cases hr7 : checkIotaSidesTyCached fuel ctxSelf limitSelf (rP + cnF)
                                        (p0.2.getAppArgs.getD 0 (.bvar 0))
                                        (p0.2.getAppArgs.getD 1 (.bvar 0))
                                        (p0.2.getAppArgs.getD 2 (.bvar 0)) c6 lcB with
                                    | error _ => simp only [hr7] at h; exact nomatch h
                                    | ok r7 =>
                                      simp only [hr7] at h
                                      obtain rfl := SilentM.ok.inj h
                                      obtain ⟨hsL, hsR, hc7, hlc7⟩ :=
                                        checkIotaSidesTyCached_sound hJ hfaS hagS hwfS hrcS hnopS hc6 hlcB hr7
                                      exact ⟨⟨cvtH.toConstantVal, p0.1, p0.2, hcvtFind, hlpsEq,
                                        by show openPisAtFvars (rP + cnF) cvtH.type.toExpr 0 = some (p0.1, p0.2)
                                           rw [← hcvtE]; exact hop,
                                        heqHead, hlen3Eq, hfn, beq_iff_eq.mp hlar, hpre, hmaj, hct,
                                        p1.1, p1.2, p2.1, p3.1, p4.1, p4.2, p5.1, p3.2, p5.2, p2.2,
                                        hp1, beq_iff_eq.mp hclen, hp2, hp3, hp4, hp5,
                                        p6.1, p6.2, hp6, hd4,
                                        hd1, hd2, hd3, hd5,
                                        hJ.defeq envSelf (rP + cnF) _ rhsApplied (hRSE ▸ hRAE ▸ hDefR rfl),
                                        hsL, hsR⟩, hc7, hlc7, huc1⟩

private theorem checkIotaThmNCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx₂ : FinalHEnv md} {limit₂ : Nat} {env₂ : Env md} (hag₂ : HEnvAgree ctx₂ limit₂ env₂)
    {ctxSelf : FinalHEnv md} {limitSelf : Nat} {envSelf : Env md}
    (hfaS : FinalHEnvAgree envSelf ctxSelf) (hagS : HEnvAgree ctxSelf limitSelf envSelf)
    (hwfS : EnvWF envSelf) (hrcS : RecCtorsResolved envSelf)
    (hnopS : ctxSelf.natOps = true → NatOpGuardInv envSelf)
    {fuel : Nat} {blockNames : List (Key md)} {cvName : Key md} {lps : List LevelParam}
    {tyA : Expr md} {mI rP j : Nat} {r : RecRule md} {cvj : ConstantVal md}
    {cnP cnF : Nat} {rhsA : Expr md}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md}
    {res : IotaFireRes md × UnliftCache md}
    (hc : c.Ok envSelf) (hlc : lc.Sound) (huc : uc.Sound)
    (h : checkIotaThmNCached fuel ctx₂ limit₂ ctxSelf limitSelf blockNames cvName lps tyA
      mI rP j r cvj cnP cnF rhsA c lc uc = .ok res) :
    ∃ lvls pins, res.1.fire = .nested lvls pins ∧
      IotaThmNRunJ J env₂ envSelf (fun n => if blockNames.contains n then auxKey n .model else n)
        cvName lps tyA mI rP j r cvj cnP cnF rhsA lvls pins ∧
      res.1.cache.Ok envSelf ∧ res.1.lc.Sound ∧ res.2.Sound := by
  unfold checkIotaThmNCached at h
  obtain ⟨hnsImp, hc0, hlc0⟩ := nestedRuleShapeH_sound hag₂ hagS cvName lps tyA mI rP cnP j c lc hc hlc
  rcases hns : nestedRuleShapeH ctx₂ limit₂ ctxSelf limitSelf cvName lps tyA mI rP cnP j c lc with
    ⟨nsOk, lvls, pins, c0, lc0⟩
  simp only [hns] at hnsImp hc0 hlc0 h
  cases nsOk with
  | false => exact nomatch h
  | true =>
    have hnsEq : nestedRuleShape env₂ envSelf cvName lps tyA mI rP cnP j = some (lvls, pins) := hnsImp rfl
    cases hcv : hFindCVAt ctx₂ limit₂ (auxKey (auxKey cvName .model) (.iota j)) with
    | none => simp only [hcv] at h; exact nomatch h
    | some cvtH =>
      simp only [hcv] at h
      obtain ⟨hcvtW, hcvtFind⟩ := hFindCVAt_spec hag₂ hcv
      rw [natListEqFO_eq] at h
      by_cases hlps : (cvtH.levelParams == lps) = true
      case neg => simp [hlps] at h
      simp only [hlps, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hlpsEq : cvtH.toConstantVal.levelParams = lps := beq_iff_eq.mp hlps
      obtain ⟨hcvtE, huc1⟩ := hToExprMemo_spec uc hcvtW huc
      rcases hto : hToExprMemo cvtH.type uc with ⟨cvtTy, uc1⟩
      simp only [hto] at hcvtE huc1 h
      rw [openPisAtFvarsDirect_eq] at h
      cases hop : openPisAtFvars (rP + cnF) cvtTy 0 with
      | none => simp only [hop] at h; exact nomatch h
      | some p0 =>
        simp only [hop] at h
        simp only [Expr.getAppArgsFast_eq, isEqHeadFO_eq, natBeq_eq_beq] at h
        by_cases heqH : (isEqHead p0.2.getAppFn && (p0.2.getAppArgs.length == 3)) = true
        case neg => simp [heqH] at h
        simp only [heqH, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨heqHead, hlen3⟩ := (Bool.and_eq_true _ _).mp heqH
        have hlen3Eq : p0.2.getAppArgs.length = 3 := beq_iff_eq.mp hlen3
        simp only [exprEqFO_eq, levelParamsToLevels_eq, natBeq_eq_beq, exprListEqFO_eq,
          ctorTeleOkFO_eq, mapInstSpineBlockDirect_eq] at h
        let pinsF := pins.map fun p => Expr.instSpine (p0.1.take rP) (rP - 1)
          (p.renameConsts fun n => if blockNames.contains n then auxKey n .model else n)
        by_cases hshape : ((((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppFn ==
              Expr.const (renameKeyBlock blockNames cvName) (lps.map .param)) &&
            ((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.length == mI + 1) &&
            ((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.take rP == p0.1.take rP) &&
            ((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.getLastD (.bvar 0) ==
              Expr.mkAppN (.const (renameKeyBlock blockNames r.ctor) lvls) (pinsF ++ p0.1.drop rP)) &&
            Expr.ctorTeleOk cvj.type (cnP + cnF))) = true
        case neg =>
          have hsf := Bool.eq_false_iff.mpr hshape
          dsimp only [pinsF] at hsf
          simp only [hsf, Bool.not_false, ↓reduceIte] at h; exact nomatch h
        have hst := hshape
        dsimp only [pinsF] at hst
        simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hsh1 := (Bool.and_eq_true _ _).mp hshape
        have hsh2 := (Bool.and_eq_true _ _).mp hsh1.1
        have hsh3 := (Bool.and_eq_true _ _).mp hsh2.1
        have hsh4 := (Bool.and_eq_true _ _).mp hsh3.1
        have hfn : (p0.2.getAppArgs.getD 1 (.bvar 0)).getAppFn == Expr.const (renameKeyBlock blockNames cvName) (lps.map .param) := hsh4.1
        have hlar : (p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.length == mI + 1 := hsh4.2
        have hpre : (p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.take rP == p0.1.take rP := hsh3.2
        have hmaj : (p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.getLastD (.bvar 0) ==
            Expr.mkAppN (.const (renameKeyBlock blockNames r.ctor) lvls) (pinsF ++ p0.1.drop rP) := hsh2.2
        have hct : Expr.ctorTeleOk cvj.type (cnP + cnF) = true := hsh1.2
        have hrenK : ∀ k, renameKeyBlock blockNames k =
            if blockNames.contains k then auxKey k .model else k := by
          intro k; unfold renameKeyBlock; rw [keyListContainsFO_eq]
        rw [hrenK cvName] at hfn; rw [hrenK r.ctor] at hmaj
        have hctEx : ∃ cbinders cbody0, cvj.type.stripPis (cnP + cnF) = some (cbinders, cbody0) ∧
            (match cbody0.getAppFn with | .const _ _ => true | _ => false) = true := by
          unfold Expr.ctorTeleOk at hct
          cases hs : cvj.type.stripPis (cnP + cnF) with
          | none => rw [hs] at hct; exact nomatch hct
          | some pr => rw [hs] at hct; exact ⟨pr.1, pr.2, rfl, hct⟩
        rw [instPisAtDirect_eq, renameConstsBlock_eq, exprInstLevelParamsFO_eq] at h
        cases hp2 : Expr.instPisAt (pinsF ++ p0.1.drop rP)
            ((cvj.type.instantiateLevelParams cvj.levelParams lvls).renameConsts
              fun n => if blockNames.contains n then auxKey n .model else n) with
        | none => have hp2' := hp2; dsimp only [pinsF] at hp2'; simp only [hp2'] at h; exact nomatch h
        | some p2 =>
          have hp2' := hp2; dsimp only [pinsF] at hp2'; simp only [hp2'] at h
          by_cases hclen : (p2.2.getAppArgs.length == cnP + (mI - rP)) = true
          case neg => simp [hclen] at h
          simp only [hclen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hr1 : checkDefEqListCached fuel ctxSelf limitSelf (rP + cnF)
              (((p0.2.getAppArgs.getD 1 (.bvar 0)).getAppArgs.drop rP).take (mI - rP))
              (p2.2.getAppArgs.drop cnP) c0 lc0 with
          | error _ => simp only [hr1] at h; exact nomatch h
          | ok r1 =>
            simp only [hr1] at h
            obtain ⟨hd1, hc1, hlc1⟩ := checkDefEqListCached_sound hJ hfaS hagS hwfS hrcS hnopS hc0 hlc0 hr1
            rw [mapFvarTypeD_eq] at h
            cases hr2 : checkDefEqListCached fuel ctxSelf limitSelf (rP + cnF)
                ((p0.1.drop rP).map Expr.fvarTypeD) (p2.1.drop cnP) r1.cache r1.lc with
            | error _ => simp only [hr2] at h; exact nomatch h
            | ok r2 =>
              simp only [hr2] at h
              obtain ⟨hd2, hc2, hlc2⟩ := checkDefEqListCached_sound hJ hfaS hagS hwfS hrcS hnopS hc1 hlc1 hr2
              rw [instPisAtDirect_eq, renameConstsBlock_eq] at h
              cases hp3 : Expr.instPisAt (p0.1.take rP)
                  (tyA.renameConsts fun n => if blockNames.contains n then auxKey n .model else n) with
              | none => simp only [hp3] at h; exact nomatch h
              | some p3 =>
                simp only [hp3] at h
                rw [mapFvarTypeD_eq] at h
                cases hr3 : checkDefEqListCached fuel ctxSelf limitSelf (rP + cnF)
                    ((p0.1.take rP).map Expr.fvarTypeD) p3.1 r2.cache r2.lc with
                | error _ => simp only [hr3] at h; exact nomatch h
                | ok r3 =>
                  simp only [hr3] at h
                  obtain ⟨hd3, hc3, hlc3⟩ := checkDefEqListCached_sound hJ hfaS hagS hwfS hrcS hnopS hc2 hlc2 hr3
                  rw [openPisAtFvarsDirect_eq] at h
                  cases hp4 : openPisAtFvars rP tyA 0 with
                  | none => simp only [hp4] at h; exact nomatch h
                  | some p4 =>
                    simp only [hp4] at h
                    rw [mapInstSpinePlainDirect_eq] at h
                    let pinsP := pins.map fun p => Expr.instSpine (p4.1.take rP) (rP - 1) p
                    cases hr3a : checkAnnotListCached fuel ctxSelf limitSelf (rP + cnF) pinsP r3.cache r3.lc with
                    | error _ => have h' := hr3a; dsimp only [pinsP] at h'; simp only [h'] at h; exact nomatch h
                    | ok r3a =>
                      have h' := hr3a; dsimp only [pinsP] at h'; simp only [h'] at h
                      obtain ⟨hc3a, hlc3a⟩ := checkAnnotListCached_ok hfaS hagS hwfS hrcS hnopS hc3 hlc3 hr3a
                      rw [instPisAtDirect_eq] at h
                      cases hp5 : Expr.instPisAt pinsP (cvj.type.instantiateLevelParams cvj.levelParams lvls) with
                      | none => have h' := hp5; dsimp only [pinsP] at h'; simp only [h'] at h; exact nomatch h
                      | some p5 =>
                        have h' := hp5; dsimp only [pinsP] at h'; simp only [h'] at h
                        cases hr4 : checkTypedListCached fuel ctxSelf limitSelf (rP + cnF) pinsP p5.1 r3a.cache r3a.lc with
                        | error _ => have h' := hr4; dsimp only [pinsP] at h'; simp only [h'] at h; exact nomatch h
                        | ok r4 =>
                          have h' := hr4; dsimp only [pinsP] at h'; simp only [h'] at h
                          obtain ⟨htyP, hc4, hlc4⟩ := checkTypedListCached_sound hJ hfaS hagS hwfS hrcS hnopS hc3a hlc3a hr4
                          rw [openPisAtFvarsDirect_eq] at h
                          cases hp6 : openPisAtFvars cnF p5.2 rP with
                          | none => simp only [hp6] at h; exact nomatch h
                          | some p6 =>
                            simp only [hp6] at h
                            by_cases hldlen : (p6.2.getAppArgs.length == cnP + (mI - rP)) = true
                            case neg => simp [hldlen] at h
                            simp only [hldlen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                            rw [instLamsAtDirect_eq] at h
                            cases hp7 : Expr.instLamsAt (p4.1 ++ p6.1) rhsA with
                            | none => simp only [hp7] at h; exact nomatch h
                            | some p7 =>
                              simp only [hp7] at h
                              rw [mapFvarTypeD_eq] at h
                              cases hr5 : checkDefEqListCached fuel ctxSelf limitSelf (rP + cnF)
                                  ((p4.1 ++ p6.1).map Expr.fvarTypeD) p7.1 r4.cache r4.lc with
                              | error _ => simp only [hr5] at h; exact nomatch h
                              | ok r5 =>
                                simp only [hr5] at h
                                obtain ⟨hd5, hc5, hlc5⟩ := checkDefEqListCached_sound hJ hfaS hagS hwfS hrcS hnopS hc4 hlc4 hr5
                                rw [renameConstsBlock_eq] at h
                                let rhsApplied := Expr.mkAppN
                                  (rhsA.renameConsts fun n => if blockNames.contains n then auxKey n .model else n) p0.1
                                obtain ⟨hRSW, hRSE, hlcA, hcA⟩ := hLiftExprIC_spec (p0.2.getAppArgs.getD 2 (.bvar 0)) hlc5 hc5
                                rcases hlA : hLiftExprIC (p0.2.getAppArgs.getD 2 (.bvar 0)) r5.lc r5.cache with ⟨rhsSH, lcA, cA⟩
                                simp only [hlA] at hRSW hRSE hlcA hcA h
                                obtain ⟨hRAW, hRAE, hlcB, hcB⟩ := hLiftExprIC_spec rhsApplied hlcA hcA
                                rcases hlB : hLiftExprIC rhsApplied lcA cA with ⟨rhsAH, lcB, cB⟩
                                have hlB' := hlB; dsimp only [rhsApplied] at hlB'
                                simp only [hlB] at hRAW hRAE hlcB hcB; simp only [hlB'] at h
                                obtain ⟨hcr1, hcB1⟩ := hConstsResolveAtC_sound hagS hRSW hcB
                                rcases hr1' : hConstsResolveAtC ctxSelf limitSelf rhsSH cB with ⟨ok1, cB1⟩
                                simp only [hr1'] at hcr1 hcB1 h
                                cases ok1 with
                                | false => exact nomatch h
                                | true =>
                                  obtain ⟨hcr2, hcB2⟩ := hConstsResolveAtC_sound hagS hRAW hcB1
                                  rcases hr2' : hConstsResolveAtC ctxSelf limitSelf rhsAH cB1 with ⟨ok2, cB2⟩
                                  simp only [hr2'] at hcr2 hcB2 h
                                  cases ok2 with
                                  | false => exact nomatch h
                                  | true =>
                                    cases hde : isDefEqCached fuel ctxSelf (rP + cnF) rhsSH rhsAH cB2 with
                                    | err => simp only [hde] at h; exact nomatch h
                                    | ok okD c6 =>
                                      simp only [hde] at h
                                      cases okD with
                                      | false => exact nomatch h
                                      | true =>
                                        obtain ⟨hc6, hDefR⟩ := isDefEqCached_sound hfaS hwfS hrcS hnopS hRSW hRAW
                                          (hcr1 rfl) (hcr2 rfl) hcB2 hde
                                        cases hr7 : checkIotaSidesTyCached fuel ctxSelf limitSelf (rP + cnF)
                                            (p0.2.getAppArgs.getD 0 (.bvar 0))
                                            (p0.2.getAppArgs.getD 1 (.bvar 0))
                                            (p0.2.getAppArgs.getD 2 (.bvar 0)) c6 lcB with
                                        | error _ => simp only [hr7] at h; exact nomatch h
                                        | ok r7 =>
                                          simp only [hr7] at h
                                          obtain rfl := SilentM.ok.inj h
                                          obtain ⟨hsL, hsR, hc7, hlc7⟩ :=
                                            checkIotaSidesTyCached_sound hJ hfaS hagS hwfS hrcS hnopS hc6 hlcB hr7
                                          exact ⟨lvls, pins, rfl,
                                            ⟨hnsEq, cvtH.toConstantVal, p0.1, p0.2, hcvtFind, hlpsEq,
                                              by show openPisAtFvars (rP + cnF) cvtH.type.toExpr 0 = some (p0.1, p0.2)
                                                 rw [← hcvtE]; exact hop,
                                              heqHead, hlen3Eq, hfn, beq_iff_eq.mp hlar, hpre,
                                              Expr.ErasedEq.of_eq (beq_iff_eq.mp hmaj), hctEx,
                                              p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, p6.1, p6.2,
                                              hp2, beq_iff_eq.mp hclen, hp3, hp4, ⟨hp5, hp6, hldlen⟩,
                                              p7.1, p7.2, hp7, htyP,
                                              hd1, hd2, hd3, hd5,
                                              hJ.defeq envSelf (rP + cnF) _ rhsApplied (hRSE ▸ hRAE ▸ hDefR rfl),
                                              hsL, hsR⟩,
                                            hc7, hlc7, huc1⟩

private theorem checkIotaRuleCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx₂ : FinalHEnv md} {limit₂ : Nat} {env₂ : Env md} (hag₂ : HEnvAgree ctx₂ limit₂ env₂)
    {ctxSelf : FinalHEnv md} {limitSelf : Nat} {envSelf : Env md}
    (hfaS : FinalHEnvAgree envSelf ctxSelf) (hagS : HEnvAgree ctxSelf limitSelf envSelf)
    (hwfS : EnvWF envSelf) (hrcS : RecCtorsResolved envSelf)
    (hnopS : ctxSelf.natOps = true → NatOpGuardInv envSelf)
    {fuel : Nat} {blockNames : List (Key md)} {cvName : Key md} {lps : List LevelParam}
    {tyA : Expr md} {mI rP j : Nat} {r : RecRule md}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {res : IotaRuleRes md}
    (hc : c.Ok envSelf) (hlc : lc.Sound) (huc : uc.Sound)
    (h : checkIotaRuleCached fuel ctx₂ limit₂ ctxSelf limitSelf blockNames cvName lps tyA
      mI rP j r c lc uc = .ok res) :
    IotaRuleRunJ J env₂ envSelf (fun n => if blockNames.contains n then auxKey n .model else n)
      cvName lps tyA mI rP j r res.rule ∧
    (env₂.find? res.rule.ctor).isSome = true ∧
    res.cache.Ok envSelf ∧ res.lc.Sound ∧ res.uc.Sound := by
  unfold checkIotaRuleCached at h
  cases hf : ctx₂.indexedFind? limit₂ r.ctor with
  | none => simp only [hf] at h; exact nomatch h
  | some hci =>
    simp only [hf] at h
    have hwfC := hag₂.indexedFind?_wf hf
    have he := hag₂.1 r.ctor; rw [hf] at he
    cases hci with
    | ctorInfo cvjH cnP cnF =>
      dsimp only at h
      have hfindC : env₂.find? r.ctor = some (.ctorInfo cvjH.toConstantVal cnP cnF) := by
        rw [← he]; rfl
      by_cases hnf : (!Nat.beq r.nfields cnF) = true
      · rw [ite_eq_left hnf] at h; exact nomatch h
      rw [ite_eq_right hnf] at h
      have hnfEq : r.nfields = cnF := by
        cases hb : Nat.beq r.nfields cnF with
        | true => exact Nat.eq_of_beq_eq_true hb
        | false => exact absurd (by simp [hb]) hnf
      obtain ⟨hrW, hrE, hlc1, hc1⟩ := hLiftExprIC_spec r.rhs hlc hc
      rcases hl : hLiftExprIC r.rhs lc c with ⟨rhsH, lc1, c1⟩
      simp only [hl] at hrW hrE hlc1 hc1 h
      rw [hrW.looseBVarsBounded_eq 0, hrW.hasFvar_eq, hrE] at h
      by_cases hsc : (r.rhs.looseBVarsBounded 0 && !r.rhs.hasFvar) = true
      case neg => simp [hsc] at h
      simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hlbR, hfvR0⟩ := (Bool.and_eq_true _ _).mp hsc
      have hfvR : r.rhs.hasFvar = false := by
        cases hb : r.rhs.hasFvar with
        | false => rfl
        | true => rw [hb] at hfvR0; exact nomatch hfvR0
      obtain ⟨hcrImp, hc1a⟩ := hConstsResolveAtC_sound hagS hrW hc1
      rcases hcr : hConstsResolveAtC ctxSelf limitSelf rhsH c1 with ⟨okR0, c1a⟩
      simp only [hcr] at hcrImp hc1a h
      cases okR0 with
      | false => exact nomatch h
      | true =>
        cases hann : annotateCached fuel ctxSelf false 0 rhsH c1a with
        | err => simp only [hann] at h; exact nomatch h
        | ok rhsAH c2 =>
          simp only [hann] at h
          obtain ⟨hrAW, hrARes, hAnnR, hc2⟩ := annotateCached_sound hfaS hwfS hrcS hnopS hrW (hcrImp rfl) hc1a hann
          rw [hAllLevelParamsDefined_eq lps hrAW] at h
          by_cases hlp : rhsAH.toExpr.allLevelParamsDefined lps = true
          case neg => simp [hlp] at h
          simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hrAE, huc1⟩ := hUnliftIfChanged_spec hrW hrE hrAW huc
          rcases hu1 : hUnliftIfChanged r.rhs rhsH rhsAH uc with ⟨rhsA, uc1⟩
          simp only [hu1] at hrAE huc1 h
          rw [stripLamsFO_eq] at h
          by_cases hsl : (rhsA.stripLams (rP + cnF)).isSome = true
          case neg => simp [hsl] at h
          simp only [hsl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hinf : inferCached fuel ctxSelf 0 rhsAH c2 with
          | err => simp only [hinf] at h; exact nomatch h
          | ok rty c3 =>
            simp only [hinf] at h
            obtain ⟨_, _, hInfR, hc3⟩ := inferCached_sound hfaS hwfS hrcS hnopS hrAW hrARes hc2 hinf
            obtain ⟨hcvjE, huc2⟩ := hToExprMemo_spec uc1 hwfC huc1
            rcases hu2 : hToExprMemo cvjH.type uc1 with ⟨cvjTy, uc2⟩
            simp only [hu2] at hcvjE huc2 h
            have hcvjEq : (ConstantVal.mk cvjH.name cvjH.levelParams cvjTy) = cvjH.toConstantVal := by
              simp only [HConstantVal.toConstantVal, hcvjE]
            rw [hcvjEq, recRulePlainFO_eq] at h
            by_cases hpl : Expr.recRulePlain tyA mI rP cnP cvjH.levelParams = true
            · rw [ite_eq_left hpl] at h
              cases hthm : checkIotaThmCached fuel ctx₂ limit₂ ctxSelf limitSelf blockNames
                  cvName lps tyA mI rP j r cvjH.toConstantVal cnP cnF rhsA c3 lc1 uc2 with
              | error _ => simp only [hthm] at h; exact nomatch h
              | ok pr =>
                obtain ⟨rThm, uc3⟩ := pr
                simp only [hthm] at h
                obtain rfl := SilentM.ok.inj h
                obtain ⟨hThmJ, hc4, hlc4, huc4⟩ :=
                  checkIotaThmCached_sound hJ hag₂ hfaS hagS hwfS hrcS hnopS hc3 hlc1 huc2 hthm
                refine ⟨⟨cvjH.toConstantVal, cnP, cnF, rhsA, hfindC, hnfEq, hlbR, hfvR,
                  hJ.annot envSelf 0 r.rhs rhsA (hrE ▸ hrAE ▸ hAnnR),
                  hrAE ▸ hlp, hrAE ▸ hrARes, hsl,
                  ⟨rty.toExpr, hJ.infer envSelf 0 rhsA rty.toExpr (hrAE ▸ hInfR)⟩,
                  .plain, recRuleBitsH_eq hag₂ cvName _, Or.inl ⟨hpl, rfl, hThmJ⟩⟩,
                  by show (env₂.find? r.ctor).isSome = true; rw [hfindC]; rfl,
                  hc4, hlc4, huc4⟩
            · rw [ite_eq_right hpl] at h
              have hplF : Expr.recRulePlain tyA mI rP cnP cvjH.toConstantVal.levelParams = false := by
                cases hb : Expr.recRulePlain tyA mI rP cnP cvjH.levelParams with
                | false => exact hb
                | true => exact absurd hb hpl
              cases hthmN : checkIotaThmNCached fuel ctx₂ limit₂ ctxSelf limitSelf blockNames
                  cvName lps tyA mI rP j r cvjH.toConstantVal cnP cnF rhsA c3 lc1 uc2 with
              | error _ => simp only [hthmN] at h; exact nomatch h
              | ok pr =>
                obtain ⟨rThm, uc3⟩ := pr
                simp only [hthmN] at h
                obtain rfl := SilentM.ok.inj h
                obtain ⟨lvls, pins, hfire, hThmNJ, hc4, hlc4, huc4⟩ :=
                  checkIotaThmNCached_sound hJ hag₂ hfaS hagS hwfS hrcS hnopS hc3 hlc1 huc2 hthmN
                refine ⟨⟨cvjH.toConstantVal, cnP, cnF, rhsA, hfindC, hnfEq, hlbR, hfvR,
                  hJ.annot envSelf 0 r.rhs rhsA (hrE ▸ hrAE ▸ hAnnR),
                  hrAE ▸ hlp, hrAE ▸ hrARes, hsl,
                  ⟨rty.toExpr, hJ.infer envSelf 0 rhsA rty.toExpr (hrAE ▸ hInfR)⟩,
                  rThm.fire, recRuleBitsH_eq hag₂ cvName _, Or.inr ⟨hplF, lvls, pins, hfire, hThmNJ⟩⟩,
                  by show (env₂.find? r.ctor).isSome = true; rw [hfindC]; rfl,
                  hc4, hlc4, huc4⟩
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
      exact nomatch h

private theorem checkIotaRulesCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx₂ : FinalHEnv md} {limit₂ : Nat} {env₂ : Env md} (hag₂ : HEnvAgree ctx₂ limit₂ env₂)
    {ctxSelf : FinalHEnv md} {limitSelf : Nat} {envSelf : Env md}
    (hfaS : FinalHEnvAgree envSelf ctxSelf) (hagS : HEnvAgree ctxSelf limitSelf envSelf)
    (hwfS : EnvWF envSelf) (hrcS : RecCtorsResolved envSelf)
    (hnopS : ctxSelf.natOps = true → NatOpGuardInv envSelf)
    {fuel : Nat} {blockNames : List (Key md)} {cvName : Key md} {lps : List LevelParam}
    {tyA : Expr md} {mI rP : Nat} :
    ∀ (j : Nat) {rules : List (RecRule md)} {c : CheckCache md} {lc : LiftCache md}
      {uc : UnliftCache md} {res : IotaRulesRes md},
      c.Ok envSelf → lc.Sound → uc.Sound →
      checkIotaRulesCached fuel ctx₂ limit₂ ctxSelf limitSelf blockNames cvName lps tyA
        mI rP j rules c lc uc = .ok res →
      IotaRulesRunJ J env₂ envSelf (fun n => if blockNames.contains n then auxKey n .model else n)
        cvName lps tyA mI rP j rules res.rules ∧
      (∀ rl ∈ res.rules, (env₂.find? rl.ctor).isSome = true) ∧
      res.cache.Ok envSelf ∧ res.lc.Sound ∧ res.uc.Sound
  | _, [], c, lc, uc, res, hc, hlc, huc, h => by
    obtain rfl := SilentM.ok.inj h
    exact ⟨rfl, (fun _ hm => nomatch hm), hc, hlc, huc⟩
  | j, r :: rest, c, lc, uc, res, hc, hlc, huc, h => by
    unfold checkIotaRulesCached at h
    cases hr1 : checkIotaRuleCached fuel ctx₂ limit₂ ctxSelf limitSelf blockNames
        cvName lps tyA mI rP j r c lc uc with
    | error _ => simp only [hr1] at h; exact nomatch h
    | ok r1 =>
      simp only [hr1] at h
      obtain ⟨hJ1, hct1, hc1, hlc1, huc1⟩ :=
        checkIotaRuleCached_sound hJ hag₂ hfaS hagS hwfS hrcS hnopS hc hlc huc hr1
      cases hr2 : checkIotaRulesCached fuel ctx₂ limit₂ ctxSelf limitSelf blockNames
          cvName lps tyA mI rP (j + 1) rest r1.cache r1.lc r1.uc with
      | error _ => simp only [hr2] at h; exact nomatch h
      | ok r2 =>
        simp only [hr2] at h
        obtain rfl := SilentM.ok.inj h
        obtain ⟨hJ2, hct2, hc2, hlc2, huc2⟩ :=
          checkIotaRulesCached_sound hJ hag₂ hfaS hagS hwfS hrcS hnopS (j + 1) hc1 hlc1 huc1 hr2
        refine ⟨⟨r1.rule, r2.rules, hJ1, hJ2, rfl⟩, fun rl hrl => ?_, hc2, hlc2, huc2⟩
        rcases List.mem_cons.mp hrl with rfl | hm
        · exact hct1
        · exact hct2 rl hm

private theorem checkMemberValCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {pre : Bool} {blockNames : List (Key md)} {cv : ConstantVal md}
    {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {r : CheckValRes md}
    (hc : c.Ok env) (hlc : lc.Sound) (huc : uc.Sound)
    (h : checkMemberValCached fuel pre blockNames ctx limit cv c lc uc = .ok r) :
    MemberValRunJ J env blockNames cv r.cv ∧
    r.typeH.Wf ∧ r.typeH.toExpr = r.cv.type ∧
    r.cv.name = cv.name ∧ (env.find? r.cv.name).isNone = true ∧ r.cv.name.isProjFnShape = false ∧
    r.cv.type.hasFvar = false ∧ r.cv.type.allLevelParamsDefined r.cv.levelParams = true ∧
    r.cv.type.constsResolve env = true ∧ r.cv.type.looseBVarsBounded 0 = true ∧
    r.cache.Ok env ∧ r.lc.Sound ∧ r.uc.Sound := by
  unfold checkMemberValCached at h
  cases hccv : checkConstantValCached fuel pre ctx limit cv c lc uc with
  | error _ => simp only [hccv] at h; exact nomatch h
  | ok r0 =>
    simp only [hccv] at h
    obtain ⟨type0, hcvEq, htyW, htyE, hc0, hlc0, huc0, hcvJ⟩ :=
      checkConstantValCached_rulesJ hJ hfa hag hwf hrc hnop hc hlc huc hccv
    obtain ⟨hnm, hnone, hpsh, hfv, hlp, hcr, hlb⟩ :=
      checkConstantValCached_wf_fields hfa hag hwf hrc hnop hc hlc huc hccv
    rw [keyIsModelSuffixFO_eq] at h
    by_cases hms : r0.cv.name.isModelSuffix = true
    · rw [ite_eq_left hms] at h; exact nomatch h
    rw [ite_eq_right hms] at h
    have hmsF : r0.cv.name.isModelSuffix = false := by
      cases hb : r0.cv.name.isModelSuffix with
      | false => rfl
      | true => exact absurd hb hms
    cases hfm : ctx.indexedFind? limit (auxKey r0.cv.name .model) with
    | none => simp only [hfm] at h; exact nomatch h
    | some hci =>
      simp only [hfm] at h
      have hwfM := hag.indexedFind?_wf hfm
      have he := hag.1 (auxKey r0.cv.name .model); rw [hfm] at he
      cases hci with
      | defnInfo cvmH mvalH hint =>
        dsimp only at h
        rw [natListEqFO_eq] at h
        by_cases hlpM : (cvmH.levelParams == r0.cv.levelParams) = true
        case neg => simp [hlpM] at h
        simp only [hlpM, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hlpMEq : cvmH.toConstantVal.levelParams = r0.cv.levelParams := beq_iff_eq.mp hlpM
        obtain ⟨hrenW, hrenE, hlc1, hc1⟩ := hLiftExprIC_spec (renameConstsBlock blockNames r0.cv.type) hlc0 hc0
        rcases hl : hLiftExprIC (renameConstsBlock blockNames r0.cv.type) r0.lc r0.cache with ⟨renH, lc1, c1⟩
        simp only [hl] at hrenW hrenE hlc1 hc1 h
        by_cases heqT : hexprEqFO renH cvmH.type = true
        case neg => rw [ite_eq_right heqT] at h; exact nomatch h
        rw [ite_eq_left heqT] at h
        obtain rfl := SilentM.ok.inj h
        have htyEq : (r0.cv.type.renameConsts fun n => if blockNames.contains n then auxKey n .model else n) =
            cvmH.toConstantVal.type := by
          rw [← renameConstsBlock_eq, ← hrenE]; exact hexprEqFO_toExpr heqT
        have hfindM : env.find? (auxKey r0.cv.name .model) =
            some (.defnInfo cvmH.toConstantVal mvalH.toExpr hint) := by rw [← he]; rfl
        exact ⟨⟨type0, hcvJ, hcvEq, hmsF, cvmH.toConstantVal, mvalH.toExpr, hint, hfindM, hlpMEq,
          beq_iff_eq.mpr htyEq⟩,
          htyW, by rw [hcvEq]; exact htyE, hnm, hnone, hpsh, hfv, hlp, hcr, hlb, hc1, hlc1, huc0⟩
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
        exact nomatch h

private theorem checkIndMembersCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {fuel : Nat} {pre : Bool} {blockNames : List (Key md)} :
    ∀ {nonrecs : List (ConstantInfo md)} {ctx : FinalHEnv md} {limit : Nat}
      {env : Env md} {indTrie : FinalTrie md}
      {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {r : ModeledMembersRes md},
      FinalHEnvInv ctx →
      (∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit) →
      ctx.table.len.toNat ≤ limit →
      limit + nonrecs.length < 1073741823 →
      HEnvAgree ctx limit env →
      indTrie = mkTrieOfEnv env →
      FinalHCapsMatch ctx env →
      EnvWF env → RecCtorsResolved env → (ctx.natOps = true → NatOpGuardInv env) →
      c.Ok env → lc.Sound → uc.Sound →
      checkIndMembersCached fuel pre blockNames {} ctx limit env indTrie nonrecs c lc uc = .ok r →
      FinalHEnvInv r.ctx ∧ r.ctx.natOps = ctx.natOps ∧
      r.limit = limit + nonrecs.length ∧
      (∀ k p, r.ctx.findSlot? k = some p → p.1.toNat ≤ r.limit) ∧
      r.ctx.table.len.toNat ≤ r.limit ∧
      HEnvAgree r.ctx r.limit r.env ∧
      r.indTrie = mkTrieOfEnv r.env ∧ FinalHCapsMatch r.ctx r.env ∧
      EnvExt env r.env ∧ EnvWF r.env ∧ RecCtorsResolved r.env ∧
      (r.ctx.natOps = true → NatOpGuardInv r.env) ∧
      r.cache.Ok r.env ∧ r.lc.Sound ∧ r.uc.Sound ∧
      IndMembersRunJ J blockNames {} env nonrecs r.env
  | [], ctx, limit, env, indTrie, c, lc, uc, r, hinv, hbd, hlen, _, hag, htr, hcaps, hwf, hrc, hnop, hc, hlc, huc, h => by
    obtain rfl := SilentM.ok.inj h
    exact ⟨FinalHEnv.refreshCaps_inv hinv limit, FinalHEnv.refreshCaps_natOps ctx limit, rfl,
      fun k p hp => hbd k p (by rw [← FinalHEnv.refreshCaps_findSlot? ctx limit]; exact hp),
      by rw [FinalHEnv.refreshCaps_table]; exact hlen,
      hag.refreshCaps limit, htr, FinalHCapsMatch.refresh_of_ext id hag hcaps,
      EnvExt.refl env, hwf, hrc, by rw [FinalHEnv.refreshCaps_natOps]; exact hnop, hc, hlc, huc, rfl⟩
  | ci :: rest, ctx, limit, env, indTrie, c, lc, uc, r, hinv, hbd, hlen, hlim, hag, htr, hcaps, hwf, hrc, hnop, hc, hlc, huc, h => by
    have hfa : FinalHEnvAgree env ctx := FinalHEnvAgree.of_caps hag (HNoLateAux.of_bound hbd) hcaps
    unfold checkIndMembersCached at h
    cases hmv : checkMemberValCached fuel pre blockNames ctx limit ci.toConstantVal c lc uc with
    | error _ => simp only [hmv] at h; exact nomatch h
    | ok r0 =>
      simp only [hmv] at h
      obtain ⟨hmvJ, htyW, htyE, hnm, hnone, hpsh, hfv, hlp, hcr, hlb, hc0, hlc0, huc0⟩ :=
        checkMemberValCached_sound hJ hfa hag hwf hrc hnop hc hlc huc hmv
      have hnoneEq : env.find? r0.cv.name = none := by
        cases hf : env.find? r0.cv.name with
        | none => rfl
        | some _ => rw [hf] at hnone; exact nomatch hnone
      cases ci with
      | indInfo cv _ =>
        have hciW : (HConstInfo.indInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ {}).Wf := htyW
        have hciTo : (HConstInfo.indInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ {}).toConstInfo =
            .indInfo r0.cv {} := by simp only [HConstInfo.toConstInfo, HConstantVal.toConstantVal, htyE]
        obtain ⟨hinv1, hno1, hbd1, hlen1, hag1, hcaps1⟩ :=
          FinalHCapsMatch.refresh_of_insertSlot hinv hag hbd (by omega) (by omega)
            (ci := .indInfo r0.cv {}) hnone hciW hciTo hcaps
        have hext1 : EnvExt env ⟨.indInfo r0.cv {} :: env.consts⟩ :=
          EnvExt.cons hnoneEq (fun _ => ne_projTableName_of_shape hpsh _)
        have hwf1 : EnvWF ⟨.indInfo r0.cv {} :: env.consts⟩ :=
          envWF_cons_indInfo hwf hfv hlp hcr hlb (IndCapsWF.of_caps (fun h0 => nomatch h0) (fun h0 => nomatch h0))
        have hrc1 : RecCtorsResolved ⟨.indInfo r0.cv {} :: env.consts⟩ :=
          hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
        have hnop1 : ((ctx.insertSlot (UInt32.ofNat (limit + 1))
            (.indInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ {})).refreshCaps (limit + 1)).natOps = true →
            NatOpGuardInv ⟨.indInfo r0.cv {} :: env.consts⟩ :=
          fun hn => NatOpGuardInv.cons_nonDefn (hnop (hno1 ▸ hn)) hext1 (fun _ _ _ h0 => nomatch h0)
        obtain ⟨hinv', hno', hlim', hbd', hlen', hag', htr', hcaps', hext2, hwf', hrc', hnop', hc', hlc', huc', hJrest⟩ :=
          checkIndMembersCached_sound hJ hinv1 hbd1 (by omega) (by simp only [List.length_cons] at hlim; omega)
            hag1 (by rw [htr]; rfl) hcaps1 hwf1 hrc1 hnop1 (hc0.weaken hext1) hlc0 huc0 h
        exact ⟨hinv', hno'.trans hno1, by simp only [List.length_cons]; omega, hbd', hlen',
          hag', htr', hcaps', hext1.trans hext2, hwf', hrc', hnop', hc', hlc', huc',
          ⟨r0.cv, hmvJ, hJrest⟩⟩
      | ctorInfo cv nP nF =>
        have hciW : (HConstInfo.ctorInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ nP nF).Wf := htyW
        have hciTo : (HConstInfo.ctorInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ nP nF).toConstInfo =
            .ctorInfo r0.cv nP nF := by simp only [HConstInfo.toConstInfo, HConstantVal.toConstantVal, htyE]
        obtain ⟨hinv1, hno1, hbd1, hlen1, hag1, hcaps1⟩ :=
          FinalHCapsMatch.refresh_of_insertSlot hinv hag hbd (by omega) (by omega)
            (ci := .ctorInfo r0.cv nP nF) hnone hciW hciTo hcaps
        have hext1 : EnvExt env ⟨.ctorInfo r0.cv nP nF :: env.consts⟩ :=
          EnvExt.cons hnoneEq (fun _ => ne_projTableName_of_shape hpsh _)
        have hwf1 : EnvWF ⟨.ctorInfo r0.cv nP nF :: env.consts⟩ :=
          envWF_cons_ctorInfo hwf hfv hlp hcr hlb
        have hrc1 : RecCtorsResolved ⟨.ctorInfo r0.cv nP nF :: env.consts⟩ :=
          hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
        have hnop1 : ((ctx.insertSlot (UInt32.ofNat (limit + 1))
            (.ctorInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ nP nF)).refreshCaps (limit + 1)).natOps = true →
            NatOpGuardInv ⟨.ctorInfo r0.cv nP nF :: env.consts⟩ :=
          fun hn => NatOpGuardInv.cons_nonDefn (hnop (hno1 ▸ hn)) hext1 (fun _ _ _ h0 => nomatch h0)
        obtain ⟨hinv', hno', hlim', hbd', hlen', hag', htr', hcaps', hext2, hwf', hrc', hnop', hc', hlc', huc', hJrest⟩ :=
          checkIndMembersCached_sound hJ hinv1 hbd1 (by omega) (by simp only [List.length_cons] at hlim; omega)
            hag1 (by rw [htr]; rfl) hcaps1 hwf1 hrc1 hnop1 (hc0.weaken hext1) hlc0 huc0 h
        exact ⟨hinv', hno'.trans hno1, by simp only [List.length_cons]; omega, hbd', hlen',
          hag', htr', hcaps', hext1.trans hext2, hwf', hrc', hnop', hc', hlc', huc',
          ⟨r0.cv, hmvJ, hJrest⟩⟩
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | recInfo _ _ _ _ | projInfo _ => exact nomatch h

private def mapProvisionedToTuple {md : Mode} :
    List (ProvisionedRecH md) → List (ConstantVal md × Nat × Nat × List (RecRule md))
  | [] => []
  | p :: rest => (p.cvA, p.mI, p.rP, p.rules) :: mapProvisionedToTuple rest

private theorem provisionRecsCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {fuel : Nat} {pre : Bool} {blockNames : List (Key md)} :
    ∀ {recs : List (ConstantInfo md)} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
      {c : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {r : ProvisionRecsRes md},
      FinalHEnvInv ctx →
      (∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit) →
      ctx.table.len.toNat ≤ limit →
      limit + recs.length < 1073741823 →
      HEnvAgree ctx limit env →
      FinalHCapsMatch ctx env →
      EnvWF env → RecCtorsResolved env → (ctx.natOps = true → NatOpGuardInv env) →
      c.Ok env → lc.Sound → uc.Sound →
      provisionRecsCached fuel pre blockNames ctx limit env recs c lc uc = .ok r →
      FinalHEnvInv r.ctxSelf ∧ r.ctxSelf.natOps = ctx.natOps ∧
      r.limitSelf = limit + recs.length ∧
      (∀ k p, r.ctxSelf.findSlot? k = some p → p.1.toNat ≤ r.limitSelf) ∧
      r.ctxSelf.table.len.toNat ≤ r.limitSelf ∧
      HEnvAgree r.ctxSelf r.limitSelf r.envSelf ∧
      HEnvAgree r.ctxSelf limit env ∧
      FinalHCapsMatch r.ctxSelf r.envSelf ∧
      EnvExt env r.envSelf ∧ EnvWF r.envSelf ∧ RecCtorsResolved r.envSelf ∧
      (r.ctxSelf.natOps = true → NatOpGuardInv r.envSelf) ∧
      r.cache.Ok r.envSelf ∧ r.lc.Sound ∧ r.uc.Sound ∧
      (∀ p ∈ r.checked, limit < p.slot ∧ p.slot ≤ r.limitSelf ∧
        r.ctxSelf.findSlot? p.cvA.name = some (UInt32.ofNat p.slot,
          .recInfo ⟨p.cvA.name, p.cvA.levelParams, p.typeH⟩ p.mI p.rP []) ∧
        p.typeH.Wf ∧ p.typeH.toExpr = p.cvA.type ∧
        (env.find? p.cvA.name).isNone = true ∧ p.cvA.name.isProjFnShape = false) ∧
      (r.checked.map (·.cvA.name)).Nodup ∧
      (∀ k p, r.ctxSelf.findSlot? k = some p → p.1.toNat ≤ limit ∨ k ∈ r.checked.map (·.cvA.name)) ∧
      (∀ k p, ctx.findSlot? k = some p → r.ctxSelf.findSlot? k = some p) ∧
      ProvisionRecsRunJ J blockNames env recs r.envSelf (mapProvisionedToTuple r.checked)
  | [], ctx, limit, env, c, lc, uc, r, hinv, hbd, hlen, _, hag, hcaps, hwf, hrc, hnop, hc, hlc, huc, h => by
    obtain rfl := SilentM.ok.inj h
    have hcaps' := FinalHCapsMatch.refresh_of_ext id hag hcaps
    exact ⟨FinalHEnv.refreshCaps_inv hinv limit, FinalHEnv.refreshCaps_natOps ctx limit, rfl,
      fun k p hp => hbd k p (by rw [← FinalHEnv.refreshCaps_findSlot? ctx limit]; exact hp),
      by rw [FinalHEnv.refreshCaps_table]; exact hlen,
      hag.refreshCaps limit, hag.refreshCaps limit, hcaps',
      EnvExt.refl env, hwf, hrc, by rw [FinalHEnv.refreshCaps_natOps]; exact hnop, hc, hlc, huc,
      (fun _ hm => nomatch hm), List.nodup_nil,
      fun k p hp => Or.inl (hbd k p (by rw [← FinalHEnv.refreshCaps_findSlot? ctx limit]; exact hp)),
      fun k p hp => by rw [FinalHEnv.refreshCaps_findSlot?]; exact hp,
      ⟨rfl, rfl⟩⟩
  | ci :: rest, ctx, limit, env, c, lc, uc, r, hinv, hbd, hlen, hlim, hag, hcaps, hwf, hrc, hnop, hc, hlc, huc, h => by
    have hfa : FinalHEnvAgree env ctx := FinalHEnvAgree.of_caps hag (HNoLateAux.of_bound hbd) hcaps
    unfold provisionRecsCached at h
    cases ci with
    | recInfo cv mI rP rules =>
      dsimp only [ConstantInfo.toConstantVal] at h
      cases hmv : checkMemberValCached fuel pre blockNames ctx limit cv c lc uc with
      | error _ => simp only [hmv] at h; exact nomatch h
      | ok r0 =>
        simp only [hmv] at h
        obtain ⟨hmvJ, htyW, htyE, hnm, hnone, hpsh, hfv, hlp, hcr, hlb, hc0, hlc0, huc0⟩ :=
          checkMemberValCached_sound hJ hfa hag hwf hrc hnop hc hlc huc hmv
        have hnoneEq : env.find? r0.cv.name = none := by
          cases hf : env.find? r0.cv.name with
          | none => rfl
          | some _ => rw [hf] at hnone; exact nomatch hnone
        have hctxNone : ctx.findSlot? r0.cv.name = none := by
          cases hfs : ctx.findSlot? r0.cv.name with
          | none => rfl
          | some p =>
            have hpLe := hbd r0.cv.name p hfs
            have h1 := hag.1 r0.cv.name
            unfold FinalHEnv.indexedFind? at h1
            rw [hfs] at h1; dsimp only at h1
            rw [ite_eq_left (Nat.ble_eq_true_of_le hpLe), hnoneEq] at h1
            exact nomatch h1
        have hciW : (HConstInfo.recInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ mI rP []).Wf :=
          ⟨htyW, fun _ hm => nomatch hm⟩
        have hciTo : (HConstInfo.recInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ mI rP []).toConstInfo =
            .recInfo r0.cv mI rP [] := by
          simp only [HConstInfo.toConstInfo, HConstantVal.toConstantVal, HRecRule.toList, htyE]
        have hlimS : limit + 1 + rest.length < 1073741823 := by simp only [List.length_cons] at hlim; omega
        obtain ⟨hinv1, hno1, hbd1, hlen1, hag1, hcaps1⟩ :=
          FinalHCapsMatch.refresh_of_insertSlot hinv hag hbd (by omega) (by omega)
            (ci := .recInfo r0.cv mI rP []) hnone hciW hciTo hcaps
        obtain ⟨_, _, _, _, _, _, hselfIns, hotherIns⟩ :=
          FinalHEnv.insertSlot_spec (slot := limit + 1) hinv (by omega) (by omega) (by omega)
            (fun k p hp => by have := hbd k p hp; omega) hciW
        have hext1 : EnvExt env ⟨.recInfo r0.cv mI rP [] :: env.consts⟩ :=
          EnvExt.cons hnoneEq (fun _ => ne_projTableName_of_shape hpsh _)
        have hwf1 : EnvWF ⟨.recInfo r0.cv mI rP [] :: env.consts⟩ :=
          envWF_cons_recInfo_empty hwf hfv hlp hcr hlb
        have hrc1 : RecCtorsResolved ⟨.recInfo r0.cv mI rP [] :: env.consts⟩ := by
          intro c' hc' cv' mI' rP' rs' hEq rl hrl
          rcases List.mem_cons.mp hc' with rfl | hold
          · obtain ⟨_, _, _, rfl⟩ := ConstantInfo.recInfo.inj hEq; exact nomatch hrl
          · have his := hrc c' hold cv' mI' rP' rs' hEq rl hrl
            cases hf0 : env.find? rl.ctor with
            | none => rw [hf0] at his; exact nomatch his
            | some _ => rw [hext1.find hf0]; rfl
        let ctx1 := (ctx.insertSlot (UInt32.ofNat (limit + 1))
            (.recInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ mI rP [])).refreshCaps (limit + 1)
        have hnop1 : ctx1.natOps = true → NatOpGuardInv ⟨.recInfo r0.cv mI rP [] :: env.consts⟩ :=
          fun hn => NatOpGuardInv.cons_nonDefn (hnop (hno1 ▸ hn)) hext1 (fun _ _ _ h0 => nomatch h0)
        cases hrest : provisionRecsCached fuel pre blockNames ctx1 (limit + 1)
            ⟨.recInfo r0.cv mI rP [] :: env.consts⟩ rest r0.cache r0.lc r0.uc with
        | error _ =>
          change (match provisionRecsCached fuel pre blockNames ctx1 (limit + 1)
              ⟨.recInfo r0.cv mI rP [] :: env.consts⟩ rest r0.cache r0.lc r0.uc with
            | SilentM.error _ => SilentM.error () | SilentM.ok _ => _) = SilentM.ok r at h
          rw [hrest] at h; exact nomatch h
        | ok rp =>
          change (match provisionRecsCached fuel pre blockNames ctx1 (limit + 1)
              ⟨.recInfo r0.cv mI rP [] :: env.consts⟩ rest r0.cache r0.lc r0.uc with
            | SilentM.error _ => SilentM.error () | SilentM.ok _ => _) = SilentM.ok r at h
          rw [hrest] at h; dsimp only at h
          obtain rfl := SilentM.ok.inj h
          obtain ⟨hinv', hno', hlim', hbd', hlen', hagS, hag1', hcapsS, hext2, hwf', hrc', hnop',
              hc', hlc', huc', hallP, hnodupP, hslotOr, hpres', hprovJ⟩ :=
            provisionRecsCached_sound hJ hinv1 hbd1 (by omega) hlimS
              hag1 hcaps1 hwf1 hrc1 hnop1 (hc0.weaken hext1) hlc0 huc0 hrest
          have hself1 : ctx1.findSlot? r0.cv.name = some (UInt32.ofNat (limit + 1),
              .recInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ mI rP []) := by
            show ((ctx.insertSlot (UInt32.ofNat (limit + 1)) _).refreshCaps (limit + 1)).findSlot? r0.cv.name = _
            rw [FinalHEnv.refreshCaps_findSlot?]; exact hselfIns
          have hselfS : rp.ctxSelf.findSlot? r0.cv.name = some (UInt32.ofNat (limit + 1),
              .recInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ mI rP []) :=
            hpres' _ _ hself1
          have huLim : (UInt32.ofNat (limit + 1)).toNat = limit + 1 :=
            u32_toNat_ofNat_of_lt (by omega)
          have hneSlot : ∀ k p, k ≠ r0.cv.name → rp.ctxSelf.findSlot? k = some p → p.1.toNat ≠ limit + 1 := by
            intro k p hne hp hEq
            have huEq : p.1 = UInt32.ofNat (limit + 1) := by
              apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
              show p.1.toNat = (UInt32.ofNat (limit + 1)).toNat; rw [huLim, hEq]
            exact hne (hinv'.unique k r0.cv.name p _ hp hselfS huEq)
          have hbleFalse : ∀ a b, b < a → Nat.ble a b = false := by
            intro a b hlt
            cases hb : Nat.ble a b with
            | false => rfl
            | true => have := Nat.le_of_ble_eq_true hb; omega
          have hag0 : HEnvAgree rp.ctxSelf limit env := by
            refine ⟨fun k => ?_, hag1'.2⟩
            by_cases hk : k = r0.cv.name
            · subst hk
              unfold FinalHEnv.indexedFind?
              rw [hselfS, hnoneEq]; dsimp only
              have hnot : Nat.ble (UInt32.ofNat (limit + 1)).toNat limit = false := by
                rw [huLim]; exact hbleFalse _ _ (by omega)
              rw [hnot]; rfl
            · have h1 := hag1'.1 k
              rw [env_find?_cons_ne hk] at h1
              rw [← h1]; congr 1
              unfold FinalHEnv.indexedFind?
              cases hfs : rp.ctxSelf.findSlot? k with
              | none => rfl
              | some p =>
                dsimp only
                have hne1 := hneSlot k p hk hfs
                by_cases hle : p.1.toNat ≤ limit
                · rw [ite_eq_left (Nat.ble_eq_true_of_le hle),
                    ite_eq_left (Nat.ble_eq_true_of_le (by omega))]
                · rw [hbleFalse _ _ (by omega), hbleFalse _ _ (by omega)]
          have hpres0 : ∀ k p, ctx.findSlot? k = some p → rp.ctxSelf.findSlot? k = some p := by
            intro k p hp
            have hne : k ≠ r0.cv.name := fun hEq => by subst hEq; rw [hctxNone] at hp; exact nomatch hp
            have h1 : ctx1.findSlot? k = some p := by
              show ((ctx.insertSlot (UInt32.ofNat (limit + 1)) _).refreshCaps (limit + 1)).findSlot? k = some p
              rw [FinalHEnv.refreshCaps_findSlot?, hotherIns k hne]; exact hp
            exact hpres' k p h1
          have hnotMem : r0.cv.name ∉ rp.checked.map (·.cvA.name) := by
            intro hm
            obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hm
            have hqn := (hallP q hq).2.2.2.2.2.1
            have hself : (⟨.recInfo r0.cv mI rP [] :: env.consts⟩ : Env md).find? r0.cv.name =
                some (.recInfo r0.cv mI rP []) := Env.find?_cons_self _ _
            rw [hqEq, hself] at hqn; exact nomatch hqn
          refine ⟨hinv', hno'.trans hno1, by simp only [List.length_cons]; omega, hbd', hlen',
            hagS, hag0, hcapsS, hext1.trans hext2, hwf', hrc', hnop', hc', hlc', huc',
            fun p hp => ?_, List.nodup_cons.mpr ⟨hnotMem, hnodupP⟩, fun k p hp => ?_, hpres0,
            ⟨r0.cv, mI, rP, rules, mapProvisionedToTuple rp.checked, rfl, hmvJ, hprovJ, rfl⟩⟩
          · rcases List.mem_cons.mp hp with rfl | htail
            · exact ⟨Nat.lt_succ_self limit, by dsimp only; omega, hselfS, htyW, htyE, hnone, hpsh⟩
            · obtain ⟨hs1, hs2, hfs, hw, he, hnn1, hsh⟩ := hallP p htail
              have hnn0 : (env.find? p.cvA.name).isNone = true := by
                cases hf0 : env.find? p.cvA.name with
                | none => rfl
                | some ci0 => rw [hext1.find hf0] at hnn1; exact nomatch hnn1
              exact ⟨by omega, hs2, hfs, hw, he, hnn0, hsh⟩
          · by_cases hk : k = r0.cv.name
            · exact Or.inr (hk ▸ List.mem_cons_self)
            · rcases hslotOr k p hp with hle | hmem
              · have hne1 := hneSlot k p hk hp
                exact Or.inl (by omega)
              · exact Or.inr (List.mem_cons_of_mem _ hmem)
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ =>
      exact nomatch h

private def CheckedRecsMatch {md : Mode} (J : Judgements md) (blockNames : List (Key md))
    (env₂ envSelf : Env md) :
    List (ProvisionedRecH md) → List (CheckedModeledRecH md) → Prop
  | [], [] => True
  | p :: ps, r :: rs =>
    r.slot = p.slot ∧ r.cvA = p.cvA ∧ r.typeH = p.typeH ∧ r.mI = p.mI ∧ r.rP = p.rP ∧
    IotaRulesRunJ J env₂ envSelf
      (fun n => if blockNames.contains n then auxKey n .model else n)
      p.cvA.name p.cvA.levelParams p.cvA.type p.mI p.rP 0 p.rules r.rules ∧
    (∀ rl ∈ r.rules, (env₂.find? rl.ctor).isSome = true) ∧
    CheckedRecsMatch J blockNames env₂ envSelf ps rs
  | _, _ => False

private theorem CheckedRecsMatch.map_name_eq {md : Mode} {J : Judgements md}
    {blockNames : List (Key md)} {env₂ envSelf : Env md} :
    ∀ {ps : List (ProvisionedRecH md)} {rs : List (CheckedModeledRecH md)},
      CheckedRecsMatch J blockNames env₂ envSelf ps rs →
      rs.map (·.cvA.name) = ps.map (·.cvA.name)
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, hcv, _, _, _, _, _, hrest⟩ => by
    simp only [List.map_cons, hcv, CheckedRecsMatch.map_name_eq hrest]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private theorem CheckedRecsMatch.mem_exists {md : Mode} {J : Judgements md}
    {blockNames : List (Key md)} {env₂ envSelf : Env md} :
    ∀ {ps : List (ProvisionedRecH md)} {rs : List (CheckedModeledRecH md)},
      CheckedRecsMatch J blockNames env₂ envSelf ps rs →
      ∀ r ∈ rs, ∃ p ∈ ps,
        r.slot = p.slot ∧ r.cvA = p.cvA ∧ r.typeH = p.typeH ∧ r.mI = p.mI ∧ r.rP = p.rP
  | [], [], _, _, hm => nomatch hm
  | p :: ps, r₀ :: rs, ⟨hs, hcv, hty, hmI, hrP, _, _, hrest⟩, r, hm => by
    rcases List.mem_cons.mp hm with rfl | htail
    · exact ⟨p, List.mem_cons_self, hs, hcv, hty, hmI, hrP⟩
    · obtain ⟨q, hq, hprops⟩ := CheckedRecsMatch.mem_exists hrest r htail
      exact ⟨q, List.mem_cons_of_mem _ hq, hprops⟩
  | [], _ :: _, h, _, _ => False.elim h
  | _ :: _, [], h, _, _ => False.elim h

private theorem checkModeledRecsLoop_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {ctx₂ : FinalHEnv md} {limit₂ : Nat} {env₂ : Env md} (hag₂ : HEnvAgree ctx₂ limit₂ env₂)
    {ctxSelf : FinalHEnv md} {limitSelf : Nat} {envSelf : Env md}
    (hfaS : FinalHEnvAgree envSelf ctxSelf) (hagS : HEnvAgree ctxSelf limitSelf envSelf)
    (hwfS : EnvWF envSelf) (hrcS : RecCtorsResolved envSelf)
    (hnopS : ctxSelf.natOps = true → NatOpGuardInv envSelf)
    {fuel : Nat} {blockNames : List (Key md)} :
    ∀ {ps : List (ProvisionedRecH md)} {c : CheckCache md} {lc : LiftCache md}
      {uc : UnliftCache md} {res : CheckedModeledRecsRes md},
      c.Ok envSelf → lc.Sound → uc.Sound →
      checkModeledRecsLoop fuel ctx₂ limit₂ ctxSelf limitSelf blockNames ps c lc uc = .ok res →
      res.lc.Sound ∧ res.uc.Sound ∧
      CheckedRecsMatch J blockNames env₂ envSelf ps res.recs
  | [], c, lc, uc, res, _, hlc, huc, h => by
    obtain rfl := SilentM.ok.inj h
    exact ⟨hlc, huc, trivial⟩
  | p :: ps, c, lc, uc, res, hc, hlc, huc, h => by
    unfold checkModeledRecsLoop at h
    cases hr1 : checkIotaRulesCached fuel ctx₂ limit₂ ctxSelf limitSelf blockNames
        p.cvA.name p.cvA.levelParams p.cvA.type p.mI p.rP 0 p.rules c lc uc with
    | error _ => simp only [hr1] at h; exact nomatch h
    | ok r1 =>
      simp only [hr1] at h
      obtain ⟨hJ1, hct1, hc1, hlc1, huc1⟩ :=
        checkIotaRulesCached_sound hJ hag₂ hfaS hagS hwfS hrcS hnopS 0 hc hlc huc hr1
      cases hr2 : checkModeledRecsLoop fuel ctx₂ limit₂ ctxSelf limitSelf blockNames
          ps r1.cache r1.lc r1.uc with
      | error _ => simp only [hr2] at h; exact nomatch h
      | ok r2 =>
        simp only [hr2] at h
        obtain rfl := SilentM.ok.inj h
        obtain ⟨hlc2, huc2, hmatch⟩ :=
          checkModeledRecsLoop_sound hJ hag₂ hfaS hagS hwfS hrcS hnopS hc1 hlc1 huc1 hr2
        exact ⟨hlc2, huc2, rfl, rfl, rfl, rfl, rfl, hJ1, hct1, hmatch⟩

private theorem finalizeModeledRecsH_spec {md : Mode} {J : Judgements md}
    {blockNames : List (Key md)} {env₂ envSelf : Env md} {limitSelf : Nat}
    (hlimLt : limitSelf < 1073741823) :
    ∀ {ps : List (ProvisionedRecH md)} {recs : List (CheckedModeledRecH md)}
      {ctx : FinalHEnv md} {env : Env md} {indTrie : FinalTrie md} {lc : LiftCache md},
      CheckedRecsMatch J blockNames env₂ envSelf ps recs →
      FinalHEnvInv ctx →
      (∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limitSelf) →
      ctx.table.len.toNat ≤ limitSelf →
      (∀ k, k ∉ recs.map (·.cvA.name) →
        (ctx.indexedFind? limitSelf k).map HConstInfo.toConstInfo = env.find? k) →
      indTrie = mkTrieOfEnv env →
      EnvExt env₂ env →
      RecCtorsResolved env →
      lc.Sound →
      (∀ r ∈ recs, 1 ≤ r.slot ∧ r.slot ≤ limitSelf ∧
        (∃ v₀, ctx.findSlot? r.cvA.name = some (UInt32.ofNat r.slot, v₀)) ∧
        r.typeH.Wf ∧ r.typeH.toExpr = r.cvA.type ∧
        env.find? r.cvA.name = none ∧ r.cvA.name.isProjFnShape = false) →
      (recs.map (·.cvA.name)).Nodup →
      let res := finalizeModeledRecsH ctx env indTrie lc recs
      FinalHEnvInv res.1 ∧
      res.1.natOps = ctx.natOps ∧
      res.1.hasNat = ctx.hasNat ∧ res.1.hasStr = ctx.hasStr ∧ res.1.hasPUnit = ctx.hasPUnit ∧
      (∀ k p, res.1.findSlot? k = some p → p.1.toNat ≤ limitSelf) ∧
      res.1.table.len.toNat = ctx.table.len.toNat ∧
      HEnvAgree res.1 limitSelf res.2.1 ∧
      res.2.2.1 = mkTrieOfEnv res.2.1 ∧
      EnvExt env res.2.1 ∧
      RecCtorsResolved res.2.1 ∧
      res.2.2.2.Sound ∧
      (∀ k, (k ∉ recs.map (·.cvA.name) → res.1.findSlot? k = ctx.findSlot? k) ∧
            (∀ r ∈ recs, k = r.cvA.name → res.2.1.find? k = some (.recInfo r.cvA r.mI r.rP r.rules))) ∧
      IndRecsFoldRunJ J blockNames env₂ envSelf env (mapProvisionedToTuple ps) res.2.1
  | [], [], ctx, env, indTrie, lc, _, hinv, hbd, _, hag0, htr, _, hrc, hlc, _, _ => by
    unfold finalizeModeledRecsH; dsimp only
    refine ⟨hinv, rfl, rfl, rfl, rfl, hbd, rfl, ⟨fun k => hag0 k (by simp), ?_⟩,
      htr, EnvExt.refl env, hrc, hlc, fun k => ⟨fun _ => rfl, fun _ hm => nomatch hm⟩, rfl⟩
    intro k hci hf
    rw [FinalHEnv.find?_eq] at hf
    cases hfs : ctx.findSlot? k with
    | none => rw [hfs] at hf; exact nomatch hf
    | some p =>
      rw [hfs] at hf; obtain rfl := Option.some.inj hf
      exact hinv.wf k p hfs
  | [], _ :: _, _, _, _, _, hmatch, _, _, _, _, _, _, _, _, _, _ => False.elim hmatch
  | _ :: _, [], _, _, _, _, hmatch, _, _, _, _, _, _, _, _, _, _ => False.elim hmatch
  | p :: ps, r :: rest, ctx, env, indTrie, lc, hmatch, hinv, hbd, hlen, hag0, htr, hext₂, hrc, hlc, hall, hnd => by
    obtain ⟨_, hcvEq, _, hmIEq, hrPEq, hIotaJ, hctors, hmatchRest⟩ := hmatch
    obtain ⟨hsPos, hsLe, hexSlot, htyW, htyE, hfresh, hpsh⟩ := hall r List.mem_cons_self
    obtain ⟨hnotIn, hndRest⟩ := List.nodup_cons.mp hnd
    unfold finalizeModeledRecsH; dsimp only
    obtain ⟨hrW, hrE, hlc1⟩ := hLiftRecRulesMemo_spec r.rules lc hlc
    rcases hlr : hLiftRecRulesMemo r.rules lc with ⟨hrules, lc1⟩
    simp only [hlr] at hrW hrE hlc1 ⊢
    let ci : ConstantInfo md := .recInfo r.cvA r.mI r.rP r.rules
    let hci : HConstInfo md := .recInfo ⟨r.cvA.name, r.cvA.levelParams, r.typeH⟩ r.mI r.rP hrules
    have hciW : hci.Wf := ⟨htyW, hrW⟩
    have hciTo : hci.toConstInfo = ci := by
      simp only [hci, ci, HConstInfo.toConstInfo, HConstantVal.toConstantVal, htyE, hrE]
    obtain ⟨hinv1, hno1, hhn1, hhs1, hhp1, hlen1, hfindSelf, hfindOther⟩ :=
      FinalHEnv.insertSlot_overwrite_spec (hci := hci) hinv (by omega) hsPos (by omega) hexSlot hciW
    have hhciNm : hci.name = r.cvA.name := rfl
    rw [hhciNm] at hfindSelf hfindOther
    let ctx1 := ctx.insertSlot (UInt32.ofNat r.slot) hci
    let env1 : Env md := ⟨ci :: env.consts⟩
    have huSlot : (UInt32.ofNat r.slot).toNat = r.slot := u32_toNat_ofNat_of_lt (by omega)
    have hbd1 : ∀ k q, ctx1.findSlot? k = some q → q.1.toNat ≤ limitSelf := by
      intro k q hq
      by_cases hk : k = r.cvA.name
      · subst hk; rw [hfindSelf] at hq; obtain rfl := Option.some.inj hq; rw [huSlot]; exact hsLe
      · rw [hfindOther k hk] at hq; exact hbd k q hq
    have hag1 : ∀ k, k ∉ rest.map (·.cvA.name) →
        (ctx1.indexedFind? limitSelf k).map HConstInfo.toConstInfo = env1.find? k := by
      intro k hkm
      by_cases hk : k = r.cvA.name
      · subst hk
        unfold FinalHEnv.indexedFind?
        rw [hfindSelf]; dsimp only
        rw [ite_eq_left (Nat.ble_eq_true_of_le (by rw [huSlot]; exact hsLe))]
        simp only [Option.map_some, hciTo]
        exact (Env.find?_cons_self ci env).symm
      · have hnot : k ∉ (r :: rest).map (·.cvA.name) := by
          intro hm; rcases List.mem_cons.mp hm with hEq | htl; exact hk hEq; exact hkm htl
        have heqIdx : ctx1.indexedFind? limitSelf k = ctx.indexedFind? limitSelf k := by
          unfold FinalHEnv.indexedFind?; rw [hfindOther k hk]
        rw [heqIdx, hag0 k hnot]
        exact (env_find?_cons_ne (c := ci) (env := env) hk).symm
    have hext1 : EnvExt env env1 :=
      EnvExt.cons hfresh (fun _ => ne_projTableName_of_shape hpsh _)
    have hrc1 : RecCtorsResolved env1 := by
      intro c' hc' cv' mI' rP' rs' hEq rl hrl
      rcases List.mem_cons.mp hc' with rfl | hold
      · obtain ⟨_, _, _, rfl⟩ := ConstantInfo.recInfo.inj hEq
        have h2 := hctors rl hrl
        cases hf2 : env₂.find? rl.ctor with
        | none => rw [hf2] at h2; exact nomatch h2
        | some ci2 => rw [(hext₂.trans hext1).find hf2]; rfl
      · have his := hrc c' hold cv' mI' rP' rs' hEq rl hrl
        cases hf0 : env.find? rl.ctor with
        | none => rw [hf0] at his; exact nomatch his
        | some ci0 => rw [hext1.find hf0]; rfl
    have hall1 : ∀ q ∈ rest, 1 ≤ q.slot ∧ q.slot ≤ limitSelf ∧
        (∃ v₀, ctx1.findSlot? q.cvA.name = some (UInt32.ofNat q.slot, v₀)) ∧
        q.typeH.Wf ∧ q.typeH.toExpr = q.cvA.type ∧
        env1.find? q.cvA.name = none ∧ q.cvA.name.isProjFnShape = false := by
      intro q hq
      obtain ⟨qs1, qs2, qex, qw, qe, qfr, qsh⟩ := hall q (List.mem_cons_of_mem _ hq)
      have hne : q.cvA.name ≠ r.cvA.name := fun hEq => by
        dsimp only at hnotIn; rw [← hEq] at hnotIn; exact hnotIn (List.mem_map_of_mem hq)
      refine ⟨qs1, qs2, ?_, qw, qe, ?_, qsh⟩
      · obtain ⟨v₀, hv₀⟩ := qex; exact ⟨v₀, by rw [hfindOther _ hne]; exact hv₀⟩
      · rw [env_find?_cons_ne (c := ci) (env := env) hne]; exact qfr
    obtain ⟨hinv', hno', hhn', hhs', hhp', hbd', hlen', hag', htr', hext', hrc', hlc', hslots', hfoldRest⟩ :=
      finalizeModeledRecsH_spec hlimLt hmatchRest hinv1 hbd1 (by omega) hag1
        (by show indTrie.overlay ci = mkTrieOfEnv env1; rw [htr]; rfl)
        (hext₂.trans hext1) hrc1 hlc1 hall1 hndRest
    refine ⟨hinv', hno'.trans hno1, hhn'.trans hhn1, hhs'.trans hhs1, hhp'.trans hhp1,
      hbd', hlen'.trans hlen1, hag', htr', hext1.trans hext', hrc', hlc', fun k => ⟨?_, ?_⟩,
      ⟨r.rules, hIotaJ, by rw [← hcvEq, ← hmIEq, ← hrPEq]; exact hfoldRest⟩⟩
    · intro hkm
      have hne : k ≠ r.cvA.name := fun hEq => hkm (hEq ▸ List.mem_cons_self)
      have hnotR : k ∉ rest.map (·.cvA.name) := fun hm => hkm (List.mem_cons_of_mem _ hm)
      exact ((hslots' k).1 hnotR).trans (hfindOther k hne)
    · intro q hq hkEq
      rcases List.mem_cons.mp hq with rfl | htail
      · subst hkEq
        exact hext'.find (Env.find?_cons_self ci env)
      · exact (hslots' k).2 q htail hkEq

theorem checkModeledCached_sound {md : Mode} {J : Judgements md} (hJ : RulesPack J)
    {fuel : Nat} {pre : Bool} {st st' : CachedCheckState md} {block : List (ConstantInfo md)}
    (hinv : FinalHEnvInv st.ctx)
    (hbd : ∀ k p, st.ctx.findSlot? k = some p → p.1.toNat ≤ st.limit)
    (hlen : st.ctx.table.len.toNat ≤ st.limit)
    (hag : HEnvAgree st.ctx st.limit st.env)
    (htrie : st.indTrie = mkTrieOfEnv st.env) (hcaps : FinalHCapsMatch st.ctx st.env)
    (hwf : EnvWF st.env) (hrc : RecCtorsResolved st.env)
    (hnop : st.ctx.natOps = true → NatOpGuardInv st.env)
    (hc : st.cache.Ok st.env) (hlc : st.lc.Sound) (huc : st.uc.Sound)
    (h : checkModeledCached fuel pre st block = .ok st') :
    FinalHEnvInv st'.ctx ∧ st'.ctx.natOps = st.ctx.natOps ∧
    st.limit ≤ st'.limit ∧
    (∀ k p, st'.ctx.findSlot? k = some p → p.1.toNat ≤ st'.limit) ∧
    st'.ctx.table.len.toNat ≤ st'.limit ∧
    HEnvAgree st'.ctx st'.limit st'.env ∧
    st'.indTrie = mkTrieOfEnv st'.env ∧ FinalHCapsMatch st'.ctx st'.env ∧
    RecCtorsResolved st'.env ∧ st'.cache.Ok st'.env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
    DeclIndRunJ J st.env block st'.env := by
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc⟩
  dsimp only at hinv hbd hlen hag htrie hcaps hwf hrc hnop hc hlc huc ⊢
  unfold checkModeledCached at h; dsimp only at h
  by_cases hlim : Nat.ble 1073741823 (limit + block.length + 1) = true
  · rw [ite_eq_left hlim] at h; exact nomatch h
  rw [ite_eq_right hlim] at h
  have hlimLt : limit + block.length + 1 < 1073741823 := by
    cases hb : Nat.ble 1073741823 (limit + block.length + 1) with
    | true => exact absurd hb hlim
    | false =>
      have : ¬ (1073741823 ≤ limit + block.length + 1) :=
        fun h1 => by rw [Nat.ble_eq_true_of_le h1] at hb; exact nomatch hb
      omega
  rw [recsFormSuffixFO_eq] at h
  by_cases hsuf : recsFormSuffix block = true
  case neg => simp [hsuf] at h
  simp only [hsuf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have hsplit := (recsFormSuffix_iff block).mp hsuf
  have hlenSplit : (filterNonRecs block).length + (filterRecs block).length = block.length := by
    rw [filterNonRecs_eq, filterRecs_eq]
    have := congrArg List.length hsplit
    rw [List.length_append] at this; exact this.symm
  cases hM : checkIndMembersCached fuel pre (mapConstNames block) {} ctx limit env indTrie
      (filterNonRecs block) cache lc uc with
  | error _ => simp only [hM] at h; exact nomatch h
  | ok rM =>
    simp only [hM] at h
    rw [mapConstNames_eq, filterNonRecs_eq] at hM
    obtain ⟨hinvM, hnoM, hlimM, hbdM, hlenM, hagM, htrM, hcapsM, hextM, hwfM, hrcM, hnopM,
        hcM, hlcM, hucM, hmemJ⟩ :=
      checkIndMembersCached_sound hJ hinv hbd hlen (by rw [← filterNonRecs_eq]; omega)
        hag htrie hcaps hwf hrc hnop hc hlc huc hM
    cases hrecs : filterRecs block with
    | nil =>
      simp only [hrecs] at h
      obtain rfl := SilentM.ok.inj h
      rw [filterRecs_eq] at hrecs
      have hIndRecsNil : ∀ (xs : List (ConstantInfo md)), xs = [] →
          IndRecsRunJ J (block.map (·.name)) rM.env xs rM.env :=
        fun _ hEq => Or.inl ⟨hEq, rfl⟩
      exact ⟨hinvM, hnoM, by dsimp only; omega, hbdM, hlenM, hagM, htrM, hcapsM, hrcM, hcM, hlcM, hucM,
        ⟨hsplit, rM.env, hmemJ, hIndRecsNil _ (by rw [← hrecs]; apply List.filter_congr; intro ci _; cases ci <;> rfl)⟩⟩
    | cons r0 rs =>
      simp only [hrecs] at h
      rw [mapConstNames_eq] at h
      rw [filterRecs_eq] at hrecs
      rw [hOptIsEqA_eq, optIsEqAFO_eq, hagM.1 eqName] at h
      by_cases heqA : (rM.env.find? eqName == some eqA) = true
      case neg => simp [heqA] at h
      simp only [heqA, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hfindEqA : rM.env.find? eqName = some eqA := beq_iff_eq.mp heqA
      cases hP : provisionRecsCached fuel pre (block.map (·.name)) rM.ctx rM.limit rM.env (r0 :: rs)
          (CheckCache.empty 256 512 512 128) rM.lc rM.uc with
      | error _ => simp only [hP] at h; exact nomatch h
      | ok rP =>
        simp only [hP] at h
        have hlenR : (r0 :: rs).length = (filterRecs block).length := by rw [filterRecs_eq, hrecs]
        have hlimM' : rM.limit = limit + (filterNonRecs block).length := by rw [filterNonRecs_eq]; exact hlimM
        obtain ⟨hinvP, hnoP, hlimP, hbdP, hlenP, hagS, hagP_M, hcapsS,
            hextP, hwfP, hrcP, hnopP, hcP, hlcP, hucP, hallP, hnodupP, hslotOr, _, hprovJ⟩ :=
          provisionRecsCached_sound hJ hinvM hbdM hlenM (by omega) hagM hcapsM hwfM hrcM hnopM
            (CheckCache.Ok.empty rM.env) hlcM hucM hP
        have hfaS : FinalHEnvAgree rP.envSelf rP.ctxSelf :=
          FinalHEnvAgree.of_caps hagS (HNoLateAux.of_bound hbdP) hcapsS
        cases hC : checkModeledRecsLoop fuel rP.ctxSelf rM.limit rP.ctxSelf rP.limitSelf
            (block.map (·.name)) rP.checked rP.cache rP.lc rP.uc with
        | error _ => simp only [hC] at h; exact nomatch h
        | ok rC =>
          simp only [hC] at h
          obtain rfl := SilentM.ok.inj h
          obtain ⟨hlcC, hucC, hmatch⟩ :=
            checkModeledRecsLoop_sound hJ hagP_M hfaS hagS hwfP hrcP hnopP hcP hlcP hucP hC
          have hmapEq := CheckedRecsMatch.map_name_eq hmatch
          have hagInit : ∀ k, k ∉ rC.recs.map (·.cvA.name) →
              (rP.ctxSelf.indexedFind? rP.limitSelf k).map HConstInfo.toConstInfo = rM.env.find? k := by
            intro k hkm
            rw [hmapEq] at hkm
            rw [← hagP_M.1 k]; congr 1
            unfold FinalHEnv.indexedFind?
            cases hfs : rP.ctxSelf.findSlot? k with
            | none => rfl
            | some p =>
              dsimp only
              rcases hslotOr k p hfs with hle | hmem
              · rw [ite_eq_left (Nat.ble_eq_true_of_le (by omega)),
                  ite_eq_left (Nat.ble_eq_true_of_le hle)]
              · exact absurd hmem hkm
          have hallInit : ∀ r ∈ rC.recs, 1 ≤ r.slot ∧ r.slot ≤ rP.limitSelf ∧
              (∃ v₀, rP.ctxSelf.findSlot? r.cvA.name = some (UInt32.ofNat r.slot, v₀)) ∧
              r.typeH.Wf ∧ r.typeH.toExpr = r.cvA.type ∧
              rM.env.find? r.cvA.name = none ∧ r.cvA.name.isProjFnShape = false := by
            intro r hr
            obtain ⟨p, hp, hsEq, hcvEq, htyEq, _, _⟩ := CheckedRecsMatch.mem_exists hmatch r hr
            obtain ⟨hs1, hs2, hfs, hw, he, hnn, hsh⟩ := hallP p hp
            rw [hsEq, hcvEq, htyEq]
            exact ⟨by omega, hs2, ⟨_, hfs⟩, hw, he, Option.isNone_iff_eq_none.mp hnn, hsh⟩
          have hfin := finalizeModeledRecsH_spec (by omega) hmatch hinvP hbdP hlenP
            hagInit htrM (EnvExt.refl rM.env) hrcM hlcC hallInit (hmapEq ▸ hnodupP)
          rcases hfr : finalizeModeledRecsH rP.ctxSelf rM.env rM.indTrie rC.lc rC.recs with
            ⟨ctxOut, envOut, indTrieOut, lcOut⟩
          simp only [hfr] at hfin ⊢
          obtain ⟨hinvO, hnoO, hhnO, hhsO, hhpO, hbdO, hlenO, hagO, htrO, hextO, hrcO, hlcO, hslotsO, hfoldJ⟩ := hfin
          have hcapsOS : FinalHCapsMatch ctxOut rP.envSelf :=
            ⟨hhnO.trans hcapsS.1, hhsO.trans hcapsS.2.1, hhpO.trans hcapsS.2.2⟩
          have hrel : ∀ k, envOut.find? k = rP.envSelf.find? k ∨
              ∃ cv mI rP' rs', rP.envSelf.find? k = some (.recInfo cv mI rP' []) ∧
                envOut.find? k = some (.recInfo cv mI rP' rs') := by
            intro k
            by_cases hm : k ∈ rC.recs.map (·.cvA.name)
            · obtain ⟨r, hr, hkEq⟩ := List.mem_map.mp hm
              obtain ⟨p, hp, hsEq, hcvEq, htyEq, hmIEq, hrPEq⟩ := CheckedRecsMatch.mem_exists hmatch r hr
              obtain ⟨hs1, hs2, hfs, _, he, _, _⟩ := hallP p hp
              have hSfind : rP.envSelf.find? k = some (.recInfo r.cvA r.mI r.rP []) := by
                rw [← hkEq, hcvEq, hmIEq, hrPEq, ← hagS.1 p.cvA.name]
                unfold FinalHEnv.indexedFind?
                rw [hfs]; dsimp only
                rw [ite_eq_left (Nat.ble_eq_true_of_le (by rw [u32_toNat_ofNat_of_lt (by omega)]; exact hs2))]
                simp only [Option.map_some, HConstInfo.toConstInfo, HConstantVal.toConstantVal, HRecRule.toList, he]
              exact Or.inr ⟨r.cvA, r.mI, r.rP, r.rules, hSfind, (hslotsO k).2 r hr hkEq.symm⟩
            · left
              rw [← hagO.1 k, ← hagS.1 k]; congr 1
              unfold FinalHEnv.indexedFind?
              rw [(hslotsO k).1 hm]
          have hpinMono : ∀ (k : Key md) (f : Option (ConstantInfo md) → Bool),
              (∀ cv mI rP' rs', f (some (.recInfo cv mI rP' [])) = true → f (some (.recInfo cv mI rP' rs')) = true) →
              f (rP.envSelf.find? k) = true → f (envOut.find? k) = true := by
            intro k f hf h1
            rcases hrel k with heq | ⟨cv, mI, rP', rs', hs, ho⟩
            · rw [heq]; exact h1
            · rw [hs] at h1; rw [ho]; exact hf cv mI rP' rs' h1
          have hnatM : natLitSupported rP.envSelf = true → natLitSupported envOut = true := by
            intro h1; unfold natLitSupported at h1 ⊢; simp only [Bool.and_eq_true] at h1 ⊢
            exact ⟨⟨hpinMono natName natIndOk (fun _ _ _ _ h => nomatch h) h1.1.1,
                    hpinMono natZeroName natZeroOk (fun _ _ _ _ h => nomatch h) h1.1.2⟩,
                    hpinMono natSuccName natSuccOk (fun _ _ _ _ h => nomatch h) h1.2⟩
          have hstrM : strLitSupported rP.envSelf = true → strLitSupported envOut = true := by
            intro h; unfold strLitSupported at h ⊢; simp only [Bool.and_eq_true] at h ⊢
            obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
            exact ⟨⟨⟨⟨⟨⟨⟨hnatM h0,
              hpinMono stringName stringTyOk (fun _ _ _ _ h => h) h1⟩,
              hpinMono stringOfListName stringOfListTyOk (fun _ _ _ _ h => h) h2⟩,
              hpinMono listName listTyOk (fun _ _ _ _ h => h) h3⟩,
              hpinMono listNilName listNilTyOk (fun _ _ _ _ h => h) h4⟩,
              hpinMono listConsName listConsTyOk (fun _ _ _ _ h => h) h5⟩,
              hpinMono charName charTyOk (fun _ _ _ _ h => h) h6⟩,
              hpinMono charOfNatName charOfNatTyOk (fun _ _ _ _ h => h) h7⟩
          have hpuM : punitReady rP.envSelf = true → punitReady envOut = true := by
            intro h1; unfold punitReady at h1 ⊢; simp only [Bool.and_eq_true] at h1 ⊢
            exact ⟨hpinMono punitName (fun | some (.indInfo _ _) => true | _ => false)
                     (fun _ _ _ _ h => nomatch h) h1.1,
                   hpinMono punitRecName (fun | some (.recInfo _ mI rP [r]) => mI == rP && r.nfields == 0 | _ => false)
                     (fun _ _ _ _ h => nomatch h) h1.2⟩
          have hIndRecsCons : ∀ (xs : List (ConstantInfo md)), xs = r0 :: rs →
              IndRecsRunJ J (block.map (·.name)) rM.env xs envOut :=
            fun _ hEq => by
              subst hEq
              exact Or.inr ⟨List.cons_ne_nil _ _, hfindEqA, rP.envSelf,
                mapProvisionedToTuple rP.checked, hprovJ, hfoldJ⟩
          refine ⟨FinalHEnv.refreshCaps_inv hinvO rP.limitSelf,
            (FinalHEnv.refreshCaps_natOps ctxOut rP.limitSelf).trans (hnoO.trans (hnoP.trans hnoM)),
            by omega,
            fun k p hp => hbdO k p (by rw [← FinalHEnv.refreshCaps_findSlot? ctxOut rP.limitSelf]; exact hp),
            by rw [FinalHEnv.refreshCaps_table, hlenO]; exact hlenP,
            hagO.refreshCaps rP.limitSelf, htrO,
            FinalHCapsMatch.refresh_of_mono hnatM hstrM hpuM hagO hcapsOS,
            hrcO, hcM.weaken hextO, hlcO, hucC,
            ⟨hsplit, rM.env, hmemJ,
              hIndRecsCons _ (by rw [← hrecs]; apply List.filter_congr; intro ci _; cases ci <;> rfl)⟩⟩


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

/-- **Per-declaration step soundness for Mode-2 sequential `checkDeclCachedFinalSeq`**
(no upfront `planned` list required; inserts newly checked constants directly into `st.ctx`). -/
theorem checkDeclCachedFinalSeq_step {md : Mode} {J : Judgements md} (hJ : RulesPack J)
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
    (h : checkDeclCachedFinalSeq fuel pre ev st d = .ok st') :
    FinalHEnvInv st'.ctx ∧ st'.ctx.natOps = st.ctx.natOps ∧
    st.limit ≤ st'.limit ∧
    (∀ k p, st'.ctx.findSlot? k = some p → p.1.toNat ≤ st'.limit) ∧
    st'.ctx.table.len.toNat ≤ st'.limit ∧
    HEnvAgree st'.ctx st'.limit st'.env ∧
    st'.indTrie = mkTrieOfEnv st'.env ∧ FinalHCapsMatch st'.ctx st'.env ∧
    RecCtorsResolved st'.env ∧ st'.cache.Ok st'.env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
    (st'.env = st.env ∨
     DeclRunJ J
       (fun b nP e₂ =>
         (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ J st.env p₀ e₂) ∨
         DeclIndRunJ J st.env b e₂)
       st.env d st'.env) := by
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc⟩
  dsimp only at hinv hbd hlen hag htrie hcaps hwf hrc hnop hc hlc huc ⊢
  have hnla : HNoLateAux ctx limit := HNoLateAux.of_bound hbd
  have hfa : FinalHEnvAgree env ctx := FinalHEnvAgree.of_caps hag hnla hcaps
  have hSC : StoreClosed env := StoreClosed.of_envWF hwf
  have hcB : cache.bumpIntern.Ok env := hc.bumpIntern
  unfold checkDeclCachedFinalSeq at h; dsimp only at h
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
      obtain ⟨hcrImp, hc1a⟩ := hConstsResolveAtC_sound hag hvalW hc1i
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
                            indTrie.overlay (.defnInfo rcv.cv jv hint), c6, lc2, uc2⟩
                        | .error _ => .error ()
                      else .ok ⟨(ctx.insertSlot (UInt32.ofNat (limit + 1))
                            (.defnInfo ⟨cv.name, rcv.cv.levelParams, rcv.typeH⟩ jvH hint)).refreshCaps (limit + 1),
                          limit + 1, ⟨.defnInfo rcv.cv jv hint :: env.consts⟩,
                          indTrie.overlay (.defnInfo rcv.cv jv hint), c5, lc2, uc2⟩) :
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
          obtain ⟨hcrImp, hc3a⟩ := hConstsResolveAtC_sound hag hvalW hc3i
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
      obtain ⟨hcrImp, hc1a⟩ := hConstsResolveAtC_sound hag hvalW hc1i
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
      seqInstallBasis_sound (st := ⟨ctx, limit, env, indTrie, cache.bumpIntern, lc, uc⟩)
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
        seqInstallBasis_sound (st := ⟨ctx, limit, env, indTrie, cache0, lc0, uc⟩)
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
      rw [nativeParts?FO_eq] at h
      cases hnat : nativeParts? nP block with
      | some p =>
        simp only [hnat] at h
        by_cases hmod : (ctx.indexedFind? limit (auxKey p.cvT.name .model)).isSome = true
        · rw [ite_eq_left hmod] at h
          obtain ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc', hc', hlc', huc', hind⟩ :=
            checkModeledCached_sound hJ (st := ⟨ctx, limit, env, indTrie, cache0, lc0, uc⟩)
              hinv hbd hlen hag htrie hcaps hwf hrc hnop hc0 hlc0 huc h
          refine ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc', hc', hlc', huc', Or.inr ?_⟩
          show (match basisPinHit block with
            | some kind => DeclBasisRun env kind st'.env
            | none =>
              (∃ p₀, nativeParts? nP block = some p₀ ∧ DeclNativeRunJ J env p₀ st'.env) ∨
              DeclIndRunJ J env block st'.env)
          rw [hpin]; exact Or.inr hind
        · rw [ite_eq_right hmod] at h
          obtain ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc', hc', hlc', huc', hnatJ⟩ :=
            checkNativeCached_sound hJ (st := ⟨ctx, limit, env, indTrie, cache0, lc0, uc⟩)
              hinv hbd hlen hag htrie hcaps hwf hrc hnop hc0 hlc0 huc h
          refine ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc', hc', hlc', huc', Or.inr ?_⟩
          show (match basisPinHit block with
            | some kind => DeclBasisRun env kind st'.env
            | none =>
              (∃ p₀, nativeParts? nP block = some p₀ ∧ DeclNativeRunJ J env p₀ st'.env) ∨
              DeclIndRunJ J env block st'.env)
          rw [hpin]; exact Or.inl ⟨p, hnat, hnatJ⟩
      | none =>
        simp only [hnat] at h
        obtain ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc', hc', hlc', huc', hind⟩ :=
          checkModeledCached_sound hJ (st := ⟨ctx, limit, env, indTrie, cache0, lc0, uc⟩)
            hinv hbd hlen hag htrie hcaps hwf hrc hnop hc0 hlc0 huc h
        refine ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc', hc', hlc', huc', Or.inr ?_⟩
        show (match basisPinHit block with
          | some kind => DeclBasisRun env kind st'.env
          | none =>
            (∃ p₀, nativeParts? nP block = some p₀ ∧ DeclNativeRunJ J env p₀ st'.env) ∨
            DeclIndRunJ J env block st'.env)
        rw [hpin]; exact Or.inr hind
  | quotDecl k cv =>
    dsimp only at h
    by_cases hqp : quotPinHit k cv = true
    case neg => rw [ite_eq_right hqp] at h; exact nomatch h
    rw [ite_eq_left hqp] at h
    cases k with
    | type =>
      obtain ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc', hcE, hlc', hucE, hbr⟩ :=
        seqInstallBasis_sound (st := ⟨ctx, limit, env, indTrie, cache.bumpIntern, lc, uc⟩)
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
  obtain ⟨htyImp, hc0⟩ := hConstsResolveAtC_sound hag htyW hcB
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
        obtain ⟨hvalImp, hc3a⟩ := hConstsResolveAtC_sound hag hvalW hc3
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

end Ix.Kernel
