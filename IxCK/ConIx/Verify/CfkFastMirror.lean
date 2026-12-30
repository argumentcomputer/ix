module

public import IxCK.ConIx.Verify.CfkFastEnv
public import IxCK.Kernel.Verify.EqFast
public import IxCK.Kernel.Verify.NativeTypes
import all IxCK.ConIx.Verify.EnvBuildExt
import all IxCK.ConIx.Verify.EnvBuildExpr
import all IxCK.ConIx.Verify.IxeV6Helpers

public section

/-!
# `CFK1` Fast-Path Lazy Constant Mirroring Soundness (`IxCK.ConIx.Verify.CfkFastMirror`)

Proves end-to-end soundness and monotone invariant preservation for:
1. `CfkKeyMap` (soundness AND linear-probing completeness → `GlobalKeyInj ce`).
2. `HExprScratchMemo` (`empty`, `getRaw`, `insert`, `clearStamps`) and `cfkPackLpsTag_inj`.
3. `ProjTableSoA.pushTable`, `cfkRecLpsSuffixOk`, `cfkRecRulesUniqueCtors`,
   `cfkEffDeclLimForTy`, `exprDenotes_ofEnv_to_arena`, and `FastEnvSim` transport lemmas.
4. Four-way mutual induction on `fuel` for `cfkMirrorConst`, `cfkInternProjBodies`,
   `cfkInternRecRules`, and `cfkInternEnvExpr` preserving `CfkMirrorInv` + `ConIxEnvExt`
   + `cidNatSucc` visibility invariance!
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Env Expr HExpr Key Role Level LevelParam Literal BinderMeta ConstantInfo ConstantVal
  RecRule ProjEntry ProjTable HConstInfo HConstantVal HRecRule HProjTable FinalHEnv PropWhen
  EnvExt StoreClosed hHashKey hNonZeroHash32 keyEqArr hexprEqFO natListNodupFO projTableName
  piResidual reservedBasisNames keyListContainsFO optKeyEqFO keyListContainsFO_eq optKeyEqFO_eq)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Section 1: Small Bit/Role/Array Helpers & `CfkKeyMap` Soundness + Completeness -/

theorem roleToCid?_iff_cidToRole? (r : Role) (cid : ConstId) :
    roleToCid? r = some cid ↔ cidToRole? cid = some r := by
  constructor
  · intro h
    cases r <;> (dsimp only [roleToCid?, Role.toIdx] at h; cases h; try decide)
  · intro h
    unfold cidToRole? at h
    cases hlt : Nat.blt cid.toNat 50 with
    | false => simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | true =>
      simp only [hlt, ↓reduceIte, Option.some.injEq] at h
      have hn : cid.toNat < 50 := (nat_blt_eq_true _ _).mp hlt
      have hcid : cid = UInt32.ofNat cid.toNat := (UInt32.ofNat_toNat).symm
      rw [hcid, ← h]
      revert hn; generalize cid.toNat = n; intro hn
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
      | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
      | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
      | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ | 35, _ | 36, _ | 37, _ | 38, _ | 39, _
      | 40, _ | 41, _ | 42, _ | 43, _ | 44, _ | 45, _ | 46, _ | 47, _ | 48, _ | 49, _ => decide
      | _ + 50, hn => omega

theorem cidToRole?_lt_50 {cid : ConstId} {r : Role} (h : cidToRole? cid = some r) :
    cid.toNat < 50 := by
  unfold cidToRole? at h
  cases hlt : Nat.blt cid.toNat 50 with
  | false => simp [hlt] at h
  | true => exact (nat_blt_eq_true _ _).mp hlt

theorem cidToRole?_none_of_ge_64 {cid : ConstId} (h : cidFirstUser.toNat ≤ cid.toNat) :
    cidToRole? cid = none := by
  cases hr : cidToRole? cid with
  | none => rfl
  | some r =>
    have hlt := cidToRole?_lt_50 hr
    have h64 : cidFirstUser.toNat = 64 := by decide
    omega

theorem isReservedCfkEmptyKey_of_empty {k : Key .anon} (h : isConIxEmptyKey k) :
    isReservedCfkEmptyKey k = true := by
  cases k with
  | role _ | id _ => exact False.elim h
  | aux outer inner =>
    cases outer with
    | role _ | id _ => exact False.elim h
    | aux a0 tag0 =>
      cases a0 with
      | role _ | aux _ _ => exact False.elim h
      | id _ =>
        cases tag0 with
        | projTable =>
          cases inner with
          | projFn _ => rfl
          | _ => exact False.elim h
        | _ => exact False.elim h

theorem not_isConIxEmptyKey_of_not_reserved {k : Key .anon} (h : isReservedCfkEmptyKey k = false) :
    ¬ isConIxEmptyKey k := fun he => by
  rw [isReservedCfkEmptyKey_of_empty he] at h; exact Bool.noConfusion h

theorem mkFillKeysLoop_size : ∀ (n : Nat) (acc : Array (Key .anon)),
    (mkFillKeysLoop n acc).size = acc.size + n
  | 0, acc => by simp [mkFillKeysLoop]
  | 1, acc => by simp [mkFillKeysLoop]
  | n + 2, acc => by
    unfold mkFillKeysLoop
    rw [mkFillKeysLoop_size n]
    simp; omega

theorem mkFillHExprLoop_size : ∀ (n : Nat) (acc : Array (HExpr .anon)),
    (mkFillHExprLoop n acc).size = acc.size + n
  | 0, acc => by simp [mkFillHExprLoop]
  | 1, acc => by simp [mkFillHExprLoop]
  | n + 2, acc => by
    unfold mkFillHExprLoop
    rw [mkFillHExprLoop_size n]
    simp; omega

theorem hNonZeroHash32_ne_zero (h : UInt64) : ((hNonZeroHash32 h) ||| (0 : UInt32)) ≠ (0 : UInt32) := by
  rw [u32_or_zero]; unfold hNonZeroHash32; dsimp only
  split
  · decide
  · rename_i hne; intro hz; rw [hz] at hne; exact hne rfl

private theorem u32_and_mask_lt_cfk {x cap : UInt32} (hcap : ∃ k, cap.toNat = 2 ^ k) (hpos : 0 < cap.toNat) :
    (x &&& (cap - 1)).toNat < cap.toNat := by
  obtain ⟨k, hk⟩ := hcap
  have h1le : (1 : UInt32).toNat ≤ cap.toNat := by rw [show (1 : UInt32).toNat = 1 from rfl]; omega
  have hsub : (cap - 1).toNat = 2 ^ k - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ h1le, hk]; rfl
  rw [UInt32.toNat_and, hsub, Nat.and_two_pow_sub_one_eq_mod, hk]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

private theorem u32_and_mask_eq_mod_cfk {x cap : UInt32} (hcap : ∃ k, cap.toNat = 2 ^ k) (hpos : 0 < cap.toNat) :
    (x &&& (cap - 1)).toNat = x.toNat % cap.toNat := by
  obtain ⟨k, hk⟩ := hcap
  have h1le : (1 : UInt32).toNat ≤ cap.toNat := by rw [show (1 : UInt32).toNat = 1 from rfl]; omega
  have hsub : (cap - 1).toNat = 2 ^ k - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ h1le, hk]; rfl
  rw [UInt32.toNat_and, hsub, Nat.and_two_pow_sub_one_eq_mod, hk]

private theorem u32_next_slot_toNat_cfk {idx cap : UInt32} (hcap : ∃ k, cap.toNat = 2 ^ k)
    (hpos : 0 < cap.toNat) (hlt : idx.toNat < cap.toNat) (hcapLt : cap.toNat < 2 ^ 31) :
    ((idx + (1 : UInt32)) &&& (cap - 1)).toNat = (idx.toNat + 1) % cap.toNat := by
  rw [u32_and_mask_eq_mod_cfk hcap hpos]
  have h32 : UInt32.size = 4294967296 := rfl
  have h1 : (idx + (1 : UInt32)).toNat = idx.toNat + 1 := by
    rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [h1]

private theorem arr_getD_set_eq {α : Type} (a : Array α) {i : Nat} {v d : α}
    (hi : i < a.size) : (a.setIfInBounds i v).getD i d = v := by
  simp [Array.getD, hi]

private theorem arr_getD_set_ne {α : Type} (a : Array α) {i j : Nat} {v d : α}
    (hne : j ≠ i) : (a.setIfInBounds i v).getD j d = a.getD j d := by
  by_cases hj : j < a.size <;> simp [Array.getD, hj, Ne.symm hne]

/-- Count of occupied (`hashes[i] ≠ 0`) slots in `hashes[0..n)`. -/
def countNZ (hashes : Array UInt32) : Nat → Nat
  | 0 => 0
  | n + 1 => countNZ hashes n + if ((hashes.getD n 0) ||| 0) != (0 : UInt32) then 1 else 0

theorem countNZ_le (hashes : Array UInt32) : ∀ n, countNZ hashes n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    unfold countNZ; have ih := countNZ_le hashes n
    split <;> omega

theorem exists_zero_of_countNZ_lt (hashes : Array UInt32) :
    ∀ n, countNZ hashes n < n → ∃ i, i < n ∧ ((hashes.getD i 0) ||| 0) = (0 : UInt32)
  | 0, h => by omega
  | n + 1, h => by
    unfold countNZ at h
    cases hb : (((hashes.getD n 0) ||| 0) != (0 : UInt32)) with
    | false =>
      have hz : ((hashes.getD n 0) ||| 0) = (0 : UInt32) := by
        cases hc : (((hashes.getD n 0) ||| 0) == (0 : UInt32)) with
        | true => exact (beqU32_eq_true _ _).mp hc
        | false =>
          exfalso; unfold bne at hb; rw [hc] at hb; exact Bool.noConfusion hb
      exact ⟨n, Nat.lt_succ_self n, hz⟩
    | true =>
      simp only [hb, ↓reduceIte] at h
      obtain ⟨i, hi, hz⟩ := exists_zero_of_countNZ_lt hashes n (by omega)
      exact ⟨i, Nat.lt_succ_of_lt hi, hz⟩

theorem countNZ_mkFill32_zero (c : Nat) : ∀ n, n ≤ c → countNZ (mkFill32 c 0) n = 0
  | 0, _ => rfl
  | n + 1, hle => by
    unfold countNZ
    have hlt : n < (mkFill32 c 0).size := by rw [mkFill32_size]; omega
    have hg : ((mkFill32 c 0).getD n 0) ||| 0 = (0 : UInt32) := by
      rw [array_getD_eq_getElem! _ n _ hlt, mkFill32_getElem! 0 (by omega)]; rfl
    rw [hg, countNZ_mkFill32_zero c n (by omega)]; rfl

theorem countNZ_setIfInBounds_zero_to_nz (hashes : Array UInt32) {i : Nat} {v : UInt32}
    (hi : i < hashes.size) (hz : ((hashes.getD i 0) ||| 0) = (0 : UInt32)) (hnz : v ≠ (0 : UInt32)) :
    ∀ n, countNZ (hashes.setIfInBounds i v) n = countNZ hashes n + if i < n then 1 else 0
  | 0 => rfl
  | n + 1 => by
    unfold countNZ
    rw [countNZ_setIfInBounds_zero_to_nz hashes hi hz hnz n]
    by_cases heq : i = n
    · subst heq
      have hget : ((hashes.setIfInBounds i v).getD i 0) ||| 0 = v := by
        rw [u32_or_zero, arr_getD_set_eq hashes hi]
      have hneB : (v != (0 : UInt32)) = true := by
        unfold bne; cases hb : (v == (0 : UInt32)) with
        | false => rfl | true => exact absurd ((beqU32_eq_true _ _).mp hb) hnz
      rw [hget, hneB, hz]
      simp only [show ((0 : UInt32) != (0 : UInt32)) = false by decide, Bool.false_eq_true,
        ↓reduceIte, Nat.lt_irrefl, Nat.lt_succ_self]
    · have hget : (hashes.setIfInBounds i v).getD n 0 = hashes.getD n 0 :=
        arr_getD_set_ne hashes (fun h => heq h.symm)
      rw [hget]
      have hiff : (i < n + 1) ↔ (i < n) := by omega
      by_cases hlt : i < n
      · simp only [hlt, hiff.mpr hlt, ↓reduceIte]; split <;> omega
      · have h2 : ¬ i < n + 1 := fun h => hlt (hiff.mp h)
        simp only [hlt, h2, ↓reduceIte]; split <;> omega

theorem countNZ_mono (hashes : Array UInt32) {a b : Nat} (hle : a ≤ b) :
    countNZ hashes a ≤ countNZ hashes b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]; exact Nat.le_refl _
  | succ m ih =>
    by_cases heq : a = m + 1
    · rw [heq]; exact Nat.le_refl _
    · have hih := ih (by omega)
      change countNZ hashes a ≤ countNZ hashes m + if ((hashes.getD m 0) ||| 0) != (0 : UInt32) then 1 else 0
      split <;> omega

/-- Cyclic distance from `home` to `slot` mod `cap` (`0 ≤ dist < cap`). -/
def cyclicDist (cap home slot : Nat) : Nat :=
  (slot + cap - home % cap) % cap

private theorem cyclicDist_lt {cap home slot : Nat} (hpos : 0 < cap) :
    cyclicDist cap home slot < cap := Nat.mod_lt _ hpos

private theorem cyclicDist_add_eq {cap home slot : Nat} (hpos : 0 < cap) (hs : slot < cap) :
    (home % cap + cyclicDist cap home slot) % cap = slot := by
  unfold cyclicDist
  have hm := Nat.mod_lt home hpos
  by_cases hle : home % cap ≤ slot
  · have h1 : (slot + cap - home % cap) % cap = slot - home % cap := by
      have : slot + cap - home % cap = (slot - home % cap) + cap := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show home % cap + (slot - home % cap) = slot by omega, Nat.mod_eq_of_lt hs]
  · have h1 : (slot + cap - home % cap) % cap = slot + cap - home % cap :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1, show home % cap + (slot + cap - home % cap) = slot + cap by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hs]

private theorem cyclicDist_succ_step {cap idx slot : Nat} (hpos : 0 < cap)
    (hi : idx < cap) (hs : slot < cap) (hne : idx ≠ slot) :
    cyclicDist cap idx slot = cyclicDist cap ((idx + 1) % cap) slot + 1 := by
  unfold cyclicDist
  have h1 : idx % cap = idx := Nat.mod_eq_of_lt hi
  have h2 : ((idx + 1) % cap) % cap = (idx + 1) % cap := Nat.mod_mod _ _
  rw [h1, h2]
  by_cases hlast : idx + 1 = cap
  · rw [hlast, Nat.mod_self]
    have hlt : slot + cap - idx = slot + 1 := by omega
    rw [hlt, Nat.mod_eq_of_lt (by omega)]
    rw [show slot + cap - 0 = slot + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  · have hlt1 : idx + 1 < cap := by omega
    rw [Nat.mod_eq_of_lt hlt1]
    by_cases hle : idx < slot
    · have ha : (slot + cap - idx) % cap = slot - idx := by
        rw [show slot + cap - idx = (slot - idx) + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hb : (slot + cap - (idx + 1)) % cap = slot - (idx + 1) := by
        rw [show slot + cap - (idx + 1) = (slot - (idx + 1)) + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ha, hb]; omega
    · have ha : (slot + cap - idx) % cap = slot + cap - idx := Nat.mod_eq_of_lt (by omega)
      have hb : (slot + cap - (idx + 1)) % cap = slot + cap - (idx + 1) := Nat.mod_eq_of_lt (by omega)
      rw [ha, hb]; omega

private theorem roundUpPow2Loop_spec_cfk : ∀ (fuel cur target : Nat),
    (∃ k, cur = 2 ^ k) → cur ≤ 1048576 → target ≤ 1048576 →
    cur ≤ roundUpPow2Loop fuel cur target ∧ roundUpPow2Loop fuel cur target ≤ 1048576 ∧
    (∃ k, roundUpPow2Loop fuel cur target = 2 ^ k)
  | 0, cur, _, hpow, hle, _ => ⟨Nat.le_refl _, hle, hpow⟩
  | fuel + 1, cur, target, ⟨k, hk⟩, hle, ht => by
    unfold roundUpPow2Loop
    cases hb : Nat.ble target cur with
    | true => simp only [↓reduceIte]; exact ⟨Nat.le_refl _, hle, ⟨k, hk⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlt : cur < target := by
        apply Classical.byContradiction; intro hge
        exact Bool.noConfusion (hb.symm.trans (Nat.ble_eq_true_of_le (by omega)))
      have h20 : (2 : Nat) ^ 20 = 1048576 := by decide
      have hkLt : k < 20 := by
        apply Classical.byContradiction; intro hge
        have h1 : 2 ^ 20 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        rw [h20, ← hk] at h1; omega
      have h2le : cur * 2 ≤ 1048576 := by
        rw [hk, ← Nat.pow_succ, ← h20]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have ⟨h1, h2, h3⟩ := roundUpPow2Loop_spec_cfk fuel (cur * 2) target ⟨k + 1, by rw [hk, Nat.pow_succ]⟩ h2le ht
      exact ⟨by omega, h2, h3⟩

private theorem roundUpPow2_bounds_cfk (capHint : Nat) :
    64 ≤ roundUpPow2 capHint 64 1048576 ∧ roundUpPow2 capHint 64 1048576 ≤ 1048576 ∧
    (∃ k, roundUpPow2 capHint 64 1048576 = 2 ^ k) := by
  unfold roundUpPow2; dsimp only
  have hlo : (if Nat.blt 64 8 then 8 else 64) = 64 := rfl
  rw [hlo]
  have ht : (if Nat.blt 1048576 capHint then 1048576 else capHint) ≤ 1048576 := by
    cases hb : Nat.blt 1048576 capHint with
    | true => simp only [↓reduceIte]; exact Nat.le_refl _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Classical.byContradiction; intro hgt
      have hblt : Nat.blt 1048576 capHint = true := (nat_blt_eq_true _ _).mpr (by omega)
      rw [hblt] at hb; exact Bool.noConfusion hb
  exact roundUpPow2Loop_spec_cfk 32 64 _ ⟨6, by decide⟩ (by decide) ht

private theorem cyclicDist_next_le {cap home idx : Nat} (hpos : 0 < cap)
    (hh : home < cap) (hi : idx < cap) :
    cyclicDist cap home ((idx + 1) % cap) ≤ cyclicDist cap home idx + 1 := by
  unfold cyclicDist
  rw [Nat.mod_eq_of_lt hh]
  by_cases hlast : idx + 1 = cap
  · rw [hlast, Nat.mod_self]
    by_cases hh0 : home = 0
    · rw [hh0, Nat.zero_add, Nat.sub_zero, Nat.mod_self]; omega
    · rw [show 0 + cap - home = cap - home by omega, Nat.mod_eq_of_lt (by omega)]
      rw [show idx + cap - home = (cap - home - 1) + cap by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show (idx + 1) % cap = idx + 1 from Nat.mod_eq_of_lt (by omega)]
    by_cases hle : home ≤ idx
    · rw [show idx + 1 + cap - home = (idx - home + 1) + cap by omega, Nat.add_mod_right,
          show idx + cap - home = (idx - home) + cap by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show idx - home < cap by omega)]
      exact Nat.mod_le _ _
    · rw [show idx + 1 + cap - home = (idx + cap - home) + 1 by omega,
          Nat.mod_eq_of_lt (show idx + cap - home < cap by omega)]
      exact Nat.mod_le _ _

/-- Well-formedness invariant for `CfkKeyMap` (guarantees BOTH lookup soundness AND completeness!). -/
structure CfkKeyMapWF (m : CfkKeyMap) : Prop where
  rolesSz  : m.roles.size = 128
  capPow2  : ∃ k : Nat, m.cap.toNat = 2 ^ k
  capGe64  : 64 ≤ m.cap.toNat
  capLt30  : m.cap.toNat < 2 ^ 30
  maskEq   : m.mask = m.cap - (1 : UInt32)
  hashesSz : m.hashes.size = m.cap.toNat
  keysSz   : m.keys.size = m.cap.toNat
  cidsSz   : m.cids.size = m.cap.toNat
  lenEq    : m.len.toNat = countNZ m.hashes m.cap.toNat
  lenLt    : m.len.toNat < m.cap.toNat
  slotOk   : ∀ i : Nat, i < m.cap.toNat → ((m.hashes.getD i 0) ||| 0) ≠ (0 : UInt32) →
    let k := m.keys.getD i cfkDummyKey
    ((m.hashes.getD i 0) ||| 0) = ((hNonZeroHash32 (hHashKey k)) ||| 0) ∧
    ((m.cids.getD i notFound32) ||| 0) ≠ notFound32 ∧
    (∀ r : Role, k ≠ .role r)
  nodup    : ∀ i j : Nat, i < m.cap.toNat → j < m.cap.toNat →
    ((m.hashes.getD i 0) ||| 0) ≠ (0 : UInt32) → ((m.hashes.getD j 0) ||| 0) ≠ (0 : UInt32) →
    m.keys.getD i cfkDummyKey = m.keys.getD j cfkDummyKey → i = j
  contig   : ∀ i : Nat, i < m.cap.toNat → ((m.hashes.getD i 0) ||| 0) ≠ (0 : UInt32) →
    let h := ((m.hashes.getD i 0) ||| 0)
    ∀ step : Nat, step < cyclicDist m.cap.toNat (h &&& m.mask).toNat i →
      ((m.hashes.getD (((h &&& m.mask).toNat + step) % m.cap.toNat) 0) ||| 0) ≠ (0 : UInt32)

theorem cfkKeyMap_empty_wf (capHint : Nat) : CfkKeyMapWF (CfkKeyMap.empty capHint) := by
  unfold CfkKeyMap.empty; dsimp only
  obtain ⟨hge, hle, hpow⟩ := roundUpPow2_bounds_cfk capHint
  let c := roundUpPow2 capHint 64 1048576
  have hc32 : (UInt32.ofNat c).toNat = c := u32_ofNat_toNat (by omega)
  refine ⟨mkFill32_size 128 notFound32,
          by change ∃ k, (UInt32.ofNat c).toNat = 2 ^ k; rw [hc32]; exact hpow,
          by change 64 ≤ (UInt32.ofNat c).toNat; rw [hc32]; omega,
          by change (UInt32.ofNat c).toNat < 2 ^ 30; rw [hc32]; omega,
          rfl,
          by change (mkFill32 c 0).size = (UInt32.ofNat c).toNat; rw [hc32]; exact mkFill32_size c 0,
          by change (mkFillKeysLoop c (Array.emptyWithCapacity c)).size = (UInt32.ofNat c).toNat
             rw [hc32, mkFillKeysLoop_size]; simp,
          by change (mkFill32 c notFound32).size = (UInt32.ofNat c).toNat; rw [hc32]; exact mkFill32_size c notFound32,
          by change (0 : UInt32).toNat = countNZ (mkFill32 c 0) (UInt32.ofNat c).toNat
             rw [hc32, countNZ_mkFill32_zero c c (Nat.le_refl _)]; rfl,
          by change (0 : UInt32).toNat < (UInt32.ofNat c).toNat; rw [hc32]; change 0 < c; omega,
          fun i hi hnz => ?_, fun i _ hi _ hnz => ?_, fun i hi hnz => ?_⟩
  all_goals
    change i < (UInt32.ofNat c).toNat at hi
    change ((mkFill32 c 0).getD i 0) ||| 0 ≠ (0 : UInt32) at hnz
    rw [hc32] at hi
    have hg : ((mkFill32 c 0).getD i 0) ||| 0 = (0 : UInt32) := by
      rw [array_getD_eq_getElem! _ i _ (by rw [mkFill32_size]; exact hi), mkFill32_getElem! 0 hi]; rfl
    exact absurd hg hnz

theorem cfkKeyMap_getRaw_sound_nonRole {m : CfkKeyMap} (hwf : CfkKeyMapWF m) {k : Key .anon}
    (hnr : ∀ r : Role, k ≠ .role r) (hne : m.getRaw k ≠ notFound32) :
    ∃ i : Nat, i < m.cap.toNat ∧ ((m.hashes.getD i 0) ||| 0) ≠ (0 : UInt32) ∧
      m.keys.getD i cfkDummyKey = k ∧ m.getRaw k = ((m.cids.getD i notFound32) ||| 0) := by
  have hpos : 0 < m.cap.toNat := by have := hwf.capGe64; omega
  have hcapNe0 : (m.cap == (0 : UInt32)) = false := by
    cases hb : (m.cap == (0 : UInt32)) with
    | false => rfl | true => have := (beqU32_eq_true _ _).mp hb; rw [this] at hpos; simp at hpos
  have hmask : ∀ x : UInt32, (x &&& m.mask).toNat < m.hashes.size := fun x => by
    rw [hwf.hashesSz, hwf.maskEq]; exact u32_and_mask_lt_cfk hwf.capPow2 hpos
  have hloop : ∀ (h : UInt32) (fuel : Nat) (idx : UInt32), idx.toNat < m.hashes.size →
      CfkKeyMap.probeGetLoop m.hashes m.cids m.keys m.mask h k fuel idx ≠ notFound32 →
      ∃ i : Nat, i < m.hashes.size ∧ ((m.hashes.getD i 0) ||| 0) ≠ (0 : UInt32) ∧
        m.keys.getD i cfkDummyKey = k ∧
        CfkKeyMap.probeGetLoop m.hashes m.cids m.keys m.mask h k fuel idx = ((m.cids.getD i notFound32) ||| 0) := by
    intro h fuel; induction fuel with
    | zero => intro _ _ hne'; exact absurd rfl hne'
    | succ f ih =>
      intro idx hidx hne'
      unfold CfkKeyMap.probeGetLoop at hne' ⊢; dsimp only at hne' ⊢
      cases hz : (((m.hashes.getD idx.toNat 0) ||| 0) == (0 : UInt32)) with
      | true => simp only [hz, ↓reduceIte] at hne'; exact absurd rfl hne'
      | false =>
        simp only [hz, Bool.false_eq_true, ↓reduceIte] at hne' ⊢
        have hnz : ((m.hashes.getD idx.toNat 0) ||| 0) ≠ (0 : UInt32) := fun heq => by
          rw [heq] at hz; exact absurd hz (by decide)
        cases hm : ((((m.hashes.getD idx.toNat 0) ||| 0) == h) && keyEqArr (m.keys.getD idx.toNat cfkDummyKey) k) with
        | true =>
          simp only [↓reduceIte]
          exact ⟨idx.toNat, hidx, hnz, Ix.Kernel.keyEqArr_sound (Bool.and_eq_true_iff.mp hm).2, rfl⟩
        | false =>
          simp only [hm, Bool.false_eq_true, ↓reduceIte] at hne' ⊢
          exact ih ((idx + 1) &&& m.mask) (hmask _) hne'
  cases k with
  | role r => exact absurd rfl (hnr r)
  | id _ | aux _ _ =>
    unfold CfkKeyMap.getRaw at hne ⊢
    simp only [hcapNe0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    obtain ⟨i, hi, hnz, hk, hr⟩ := hloop _ m.cap.toNat _ (hmask _) hne
    exact ⟨i, hwf.hashesSz ▸ hi, hnz, hk, hr⟩

theorem cfkKeyMap_empty_getRaw (capHint : Nat) (k : Key .anon) :
    (CfkKeyMap.empty capHint).getRaw k = notFound32 := by
  have hwf := cfkKeyMap_empty_wf capHint
  cases k with
  | role r =>
    unfold CfkKeyMap.getRaw CfkKeyMap.empty; dsimp only
    have hlt : r.toIdx < 128 := r.toIdx_lt
    rw [u32_or_zero, array_getD_eq_getElem! _ _ _ (by rw [mkFill32_size]; exact hlt),
        mkFill32_getElem! notFound32 hlt]
  | id _ | aux _ _ =>
    apply Classical.byContradiction; intro hne
    obtain ⟨i, hi, hnz, _, _⟩ := cfkKeyMap_getRaw_sound_nonRole hwf (by intro r h; cases h) hne
    unfold CfkKeyMap.empty at hi hnz; dsimp only at hi hnz
    obtain ⟨hge, hle, _⟩ := roundUpPow2_bounds_cfk capHint
    let c := roundUpPow2 capHint 64 1048576
    change i < (UInt32.ofNat c).toNat at hi
    change ((mkFill32 c 0).getD i 0) ||| 0 ≠ (0 : UInt32) at hnz
    rw [u32_ofNat_toNat (by omega)] at hi
    have hg : ((mkFill32 c 0).getD i 0) ||| 0 = (0 : UInt32) := by
      rw [array_getD_eq_getElem! _ i _ (by rw [mkFill32_size]; exact hi), mkFill32_getElem! 0 hi]; rfl
    exact hnz hg

theorem cfkKeyMap_probeGetLoop_complete {m : CfkKeyMap} (hwf : CfkKeyMapWF m) {slot : Nat}
    (hslot : slot < m.cap.toNat) (hnz : ((m.hashes.getD slot 0) ||| 0) ≠ (0 : UInt32)) :
    let k := m.keys.getD slot cfkDummyKey
    let h := ((m.hashes.getD slot 0) ||| 0)
    ∀ (fuel : Nat) (idx : UInt32),
      idx.toNat < m.cap.toNat →
      cyclicDist m.cap.toNat idx.toNat slot < fuel →
      (∀ s : Nat, s < cyclicDist m.cap.toNat idx.toNat slot →
        ((m.hashes.getD ((idx.toNat + s) % m.cap.toNat) 0) ||| 0) ≠ (0 : UInt32)) →
      CfkKeyMap.probeGetLoop m.hashes m.cids m.keys m.mask h k fuel idx = ((m.cids.getD slot notFound32) ||| 0)
  | 0, _, _, hlt, _ => by omega
  | fuel + 1, idx, hidx, hlt, hchain => by
    have hpos : 0 < m.cap.toNat := by have := hwf.capGe64; omega
    unfold CfkKeyMap.probeGetLoop; dsimp only
    by_cases heq : idx.toNat = slot
    · rw [heq]
      have hzF : (((m.hashes.getD slot 0) ||| 0) == (0 : UInt32)) = false := by
        cases hb : (((m.hashes.getD slot 0) ||| 0) == (0 : UInt32)) with
        | false => rfl | true => exact absurd ((beqU32_eq_true _ _).mp hb) hnz
      have hmatch : ((((m.hashes.getD slot 0) ||| 0) == ((m.hashes.getD slot 0) ||| 0)) &&
          keyEqArr (m.keys.getD slot cfkDummyKey) (m.keys.getD slot cfkDummyKey)) = true := by
        have hself : (((m.hashes.getD slot 0) ||| 0) == ((m.hashes.getD slot 0) ||| 0)) = true :=
          (beqU32_eq_true _ _).mpr rfl
        rw [hself, Ix.Kernel.keyEqArr_refl]; rfl
      simp only [hzF, Bool.false_eq_true, ↓reduceIte, hmatch]
    · have hcdPos : 0 < cyclicDist m.cap.toNat idx.toNat slot := by
        have hstep := cyclicDist_succ_step hpos hidx hslot heq; omega
      have hidxNZ : ((m.hashes.getD idx.toNat 0) ||| 0) ≠ (0 : UInt32) := by
        have h0 := hchain 0 hcdPos
        rw [Nat.add_zero, Nat.mod_eq_of_lt hidx] at h0; exact h0
      have hzF : (((m.hashes.getD idx.toNat 0) ||| 0) == (0 : UInt32)) = false := by
        cases hb : (((m.hashes.getD idx.toNat 0) ||| 0) == (0 : UInt32)) with
        | false => rfl | true => exact absurd ((beqU32_eq_true _ _).mp hb) hidxNZ
      have hkNe : m.keys.getD idx.toNat cfkDummyKey ≠ m.keys.getD slot cfkDummyKey := fun hk =>
        heq (hwf.nodup idx.toNat slot hidx hslot hidxNZ hnz hk)
      have hkeF : keyEqArr (m.keys.getD idx.toNat cfkDummyKey) (m.keys.getD slot cfkDummyKey) = false := by
        cases hb : keyEqArr (m.keys.getD idx.toNat cfkDummyKey) (m.keys.getD slot cfkDummyKey) with
        | false => rfl | true => exact absurd (Ix.Kernel.keyEqArr_sound hb) hkNe
      simp only [hzF, Bool.false_eq_true, ↓reduceIte, hkeF, Bool.and_false]
      have hstep := cyclicDist_succ_step hpos hidx hslot heq
      have hnextNat : ((idx + 1) &&& m.mask).toNat = (idx.toNat + 1) % m.cap.toNat := by
        rw [hwf.maskEq]; exact u32_next_slot_toNat_cfk hwf.capPow2 hpos hidx (by have := hwf.capLt30; omega)
      have hnextLt : ((idx + 1) &&& m.mask).toNat < m.cap.toNat := by
        rw [hnextNat]; exact Nat.mod_lt _ hpos
      refine cfkKeyMap_probeGetLoop_complete hwf hslot hnz fuel ((idx + 1) &&& m.mask) hnextLt (by rw [hnextNat]; omega) ?_
      intro s hs
      rw [hnextNat] at hs ⊢
      have hmod : ((idx.toNat + 1) % m.cap.toNat + s) % m.cap.toNat = (idx.toNat + (s + 1)) % m.cap.toNat := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, show 1 + s = s + 1 by omega]
      rw [hmod]
      exact hchain (s + 1) (by omega)

theorem cfkKeyMap_getRaw_slot_complete {m : CfkKeyMap} (hwf : CfkKeyMapWF m) {slot : Nat}
    (hslot : slot < m.cap.toNat) (hnz : ((m.hashes.getD slot 0) ||| 0) ≠ (0 : UInt32)) :
    m.getRaw (m.keys.getD slot cfkDummyKey) = ((m.cids.getD slot notFound32) ||| 0) := by
  have hpos : 0 < m.cap.toNat := by have := hwf.capGe64; omega
  have hcapNe0 : (m.cap == (0 : UInt32)) = false := by
    cases hb : (m.cap == (0 : UInt32)) with
    | false => rfl | true => have := (beqU32_eq_true _ _).mp hb; rw [this] at hpos; simp at hpos
  obtain ⟨hhEq, _, hnr⟩ := hwf.slotOk slot hslot hnz
  cases hk : m.keys.getD slot cfkDummyKey with
  | role r => exact absurd hk (hnr r)
  | id _ | aux _ _ =>
    unfold CfkKeyMap.getRaw; simp only [hcapNe0, Bool.false_eq_true, ↓reduceIte]
    have hhEq' : ((hNonZeroHash32 (hHashKey (m.keys.getD slot cfkDummyKey))) ||| 0) =
        ((m.hashes.getD slot 0) ||| 0) := hhEq.symm
    rw [← hk, hhEq']
    have hstartLt : (((m.hashes.getD slot 0) ||| 0) &&& m.mask).toNat < m.cap.toNat := by
      rw [hwf.maskEq]; exact u32_and_mask_lt_cfk hwf.capPow2 hpos
    exact cfkKeyMap_probeGetLoop_complete hwf hslot hnz m.cap.toNat _ hstartLt
      (cyclicDist_lt hpos) (hwf.contig slot hslot hnz)

theorem cfkKeyMap_probeInsertLoop_spec {m : CfkKeyMap} (hwf : CfkKeyMapWF m) {k : Key .anon} {cid : ConstId}
    (hnr : ∀ r : Role, k ≠ .role r) (hcid : cid ≠ notFound32) (hcid0 : cid ||| 0 = cid)
    (hroom : m.len.toNat + 1 < m.cap.toNat) :
    let h := ((hNonZeroHash32 (hHashKey k)) ||| 0)
    ∀ (fuel : Nat) (idx : UInt32),
      idx.toNat < m.cap.toNat →
      (∀ s : Nat, s < cyclicDist m.cap.toNat (h &&& m.mask).toNat idx.toNat →
        let j := ((h &&& m.mask).toNat + s) % m.cap.toNat
        ((m.hashes.getD j 0) ||| 0) ≠ (0 : UInt32) ∧ m.keys.getD j cfkDummyKey ≠ k) →
      (∃ i : Nat, i < m.cap.toNat ∧ cyclicDist m.cap.toNat idx.toNat i < fuel ∧
        (((m.hashes.getD i 0) ||| 0) = (0 : UInt32) ∨ m.keys.getD i cfkDummyKey = k)) →
      let m' := CfkKeyMap.probeInsertLoop m.mask m.cap h cid k m.roles m.hashes m.cids m.keys fuel idx m.len
      CfkKeyMapWF m' ∧ m'.roles = m.roles ∧ m'.cap = m.cap ∧
      m'.len.toNat ≤ m.len.toNat + 1 ∧
      (m.getRaw k ≠ notFound32 → m'.len = m.len) ∧
      (m.getRaw k = notFound32 → m'.len.toNat = m.len.toNat + 1) ∧
      m'.getRaw k = cid ∧
      (∀ k' : Key .anon, k' ≠ k → m'.getRaw k' = m.getRaw k')
  | 0, _, _, _, ⟨_, _, hlt, _⟩ => by omega
  | fuel + 1, idx, hidx, hprev, hex => by
    have hpos : 0 < m.cap.toNat := by have := hwf.capGe64; omega
    have hcapLt31 : m.cap.toNat < 2 ^ 31 := by have := hwf.capLt30; omega
    have h32 : UInt32.size = 4294967296 := rfl
    let h := ((hNonZeroHash32 (hHashKey k)) ||| 0)
    have hne0 : h ≠ (0 : UInt32) := hNonZeroHash32_ne_zero _
    have hhomeLt : (h &&& m.mask).toNat < m.cap.toNat := by
      rw [hwf.maskEq]; exact u32_and_mask_lt_cfk hwf.capPow2 hpos
    unfold CfkKeyMap.probeInsertLoop; dsimp only
    cases hz : (((m.hashes.getD idx.toNat 0) ||| 0) == (0 : UInt32)) with
    | true =>
      simp only [↓reduceIte]
      have hidxZ : ((m.hashes.getD idx.toNat 0) ||| 0) = (0 : UInt32) := (beqU32_eq_true _ _).mp hz
      have hkAbsent : ∀ j : Nat, j < m.cap.toNat → ((m.hashes.getD j 0) ||| 0) ≠ (0 : UInt32) →
          m.keys.getD j cfkDummyKey ≠ k := by
        intro j hj hnzJ hkj
        have hhJ : ((m.hashes.getD j 0) ||| 0) = h := by rw [(hwf.slotOk j hj hnzJ).1, hkj]
        have hcontJ := hwf.contig j hj hnzJ
        rw [hhJ] at hcontJ
        have hcdJlt : ¬ (cyclicDist m.cap.toNat (h &&& m.mask).toNat j <
            cyclicDist m.cap.toNat (h &&& m.mask).toNat idx.toNat) := by
          intro hltD
          have hStep := hprev (cyclicDist m.cap.toNat (h &&& m.mask).toNat j) hltD
          have hmodJ := cyclicDist_add_eq (home := (h &&& m.mask).toNat) hpos hj
          rw [Nat.mod_eq_of_lt hhomeLt] at hmodJ
          rw [hmodJ] at hStep; exact hStep.2 hkj
        have hcdEq : cyclicDist m.cap.toNat (h &&& m.mask).toNat j ≠
            cyclicDist m.cap.toNat (h &&& m.mask).toNat idx.toNat := by
          intro heqD
          have h1 := cyclicDist_add_eq (home := (h &&& m.mask).toNat) hpos hj
          have h2 := cyclicDist_add_eq (home := (h &&& m.mask).toNat) hpos hidx
          rw [heqD] at h1; rw [h1.symm.trans h2] at hnzJ; exact hnzJ hidxZ
        have hidxNZ := hcontJ (cyclicDist m.cap.toNat (h &&& m.mask).toNat idx.toNat) (by omega)
        have hmodIdx := cyclicDist_add_eq (home := (h &&& m.mask).toNat) hpos hidx
        rw [Nat.mod_eq_of_lt hhomeLt] at hmodIdx
        rw [hmodIdx] at hidxNZ; exact hidxNZ hidxZ
      have hgetOldK : m.getRaw k = notFound32 := by
        apply Classical.byContradiction; intro hne
        obtain ⟨j, hj, hnzJ, hkj, _⟩ := cfkKeyMap_getRaw_sound_nonRole hwf hnr hne
        exact hkAbsent j hj hnzJ hkj
      let m' : CfkKeyMap :=
        ⟨m.roles, m.hashes.setIfInBounds idx.toNat h, m.keys.setIfInBounds idx.toNat k,
         m.cids.setIfInBounds idx.toNat cid, m.len + 1, m.cap, m.mask⟩
      have hlen' : (m.len + (1 : UInt32)).toNat = m.len.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hwf' : CfkKeyMapWF m' := by
        refine ⟨hwf.rolesSz, hwf.capPow2, hwf.capGe64, hwf.capLt30, hwf.maskEq,
                by simp [m', hwf.hashesSz], by simp [m', hwf.keysSz], by simp [m', hwf.cidsSz],
                by dsimp only [m']; rw [hlen', countNZ_setIfInBounds_zero_to_nz m.hashes (hwf.hashesSz ▸ hidx) hidxZ hne0,
                     hwf.lenEq]; simp only [hidx, ↓reduceIte],
                by dsimp only [m']; rw [hlen']; exact hroom,
                fun i hi hnzI => ?_, fun i j hi hj hnzI hnzJ hkEq => ?_, fun i hi hnzI step hstep => ?_⟩
        · dsimp only [m'] at hnzI ⊢
          by_cases hei : i = idx.toNat
          · subst hei
            rw [arr_getD_set_eq m.hashes (hwf.hashesSz ▸ hidx),
                arr_getD_set_eq m.keys (hwf.keysSz ▸ hidx),
                arr_getD_set_eq m.cids (hwf.cidsSz ▸ hidx), u32_or_zero, hcid0]
            exact ⟨rfl, hcid, hnr⟩
          · rw [arr_getD_set_ne m.hashes hei] at hnzI ⊢
            rw [arr_getD_set_ne m.keys hei, arr_getD_set_ne m.cids hei]
            exact hwf.slotOk i hi hnzI
        · dsimp only [m'] at hnzI hnzJ hkEq
          by_cases hei : i = idx.toNat <;> by_cases hej : j = idx.toNat
          · exact hei.trans hej.symm
          · subst hei
            rw [arr_getD_set_eq m.keys (hwf.keysSz ▸ hidx),
                arr_getD_set_ne m.keys hej] at hkEq
            rw [arr_getD_set_ne m.hashes hej] at hnzJ
            exact absurd hkEq.symm (hkAbsent j hj hnzJ)
          · subst hej
            rw [arr_getD_set_ne m.keys hei,
                arr_getD_set_eq m.keys (hwf.keysSz ▸ hidx)] at hkEq
            rw [arr_getD_set_ne m.hashes hei] at hnzI
            exact absurd hkEq (hkAbsent i hi hnzI)
          · rw [arr_getD_set_ne m.hashes hei] at hnzI
            rw [arr_getD_set_ne m.hashes hej] at hnzJ
            rw [arr_getD_set_ne m.keys hei, arr_getD_set_ne m.keys hej] at hkEq
            exact hwf.nodup i j hi hj hnzI hnzJ hkEq
        · dsimp only [m'] at hnzI hstep ⊢
          by_cases hei : i = idx.toNat
          · subst hei
            rw [arr_getD_set_eq m.hashes (hwf.hashesSz ▸ hidx)] at hstep ⊢
            simp only [u32_or_zero] at hstep ⊢
            have h1 := (hprev step hstep).1
            by_cases hjm : ((h &&& m.mask).toNat + step) % m.cap.toNat = idx.toNat
            · rw [hjm, arr_getD_set_eq m.hashes (hwf.hashesSz ▸ hidx)]; exact hne0
            · rw [arr_getD_set_ne m.hashes hjm]; rw [u32_or_zero] at h1; exact h1
          · rw [arr_getD_set_ne m.hashes hei] at hnzI hstep ⊢
            have h1 := hwf.contig i hi hnzI step hstep
            by_cases hjm : ((((m.hashes.getD i 0) ||| 0) &&& m.mask).toNat + step) % m.cap.toNat = idx.toNat
            · rw [hjm, arr_getD_set_eq m.hashes (hwf.hashesSz ▸ hidx), u32_or_zero]; exact hne0
            · rw [arr_getD_set_ne m.hashes hjm]; exact h1
      have hgetK' : m'.getRaw k = cid := by
        have hcomp := cfkKeyMap_getRaw_slot_complete hwf' hidx (by
          dsimp only [m']; rw [arr_getD_set_eq m.hashes (hwf.hashesSz ▸ hidx), u32_or_zero]; exact hne0)
        dsimp only [m'] at hcomp
        rw [arr_getD_set_eq m.keys (hwf.keysSz ▸ hidx),
            arr_getD_set_eq m.cids (hwf.cidsSz ▸ hidx), hcid0] at hcomp
        exact hcomp
      refine ⟨hwf', trivial, trivial, by omega, fun hne => absurd hgetOldK hne,
              fun _ => hlen', hgetK', fun k' hneK => ?_⟩
      by_cases hrole : ∃ r : Role, k' = .role r
      · obtain ⟨r, rfl⟩ := hrole; rfl
      · have hnr' : ∀ r : Role, k' ≠ .role r := fun r h => hrole ⟨r, h⟩
        by_cases hneOld : m.getRaw k' = notFound32
        · rw [hneOld]
          apply Classical.byContradiction; intro hneNew
          obtain ⟨j, hj, hnzJ, hkj, _⟩ := cfkKeyMap_getRaw_sound_nonRole hwf' hnr' hneNew
          dsimp only [m'] at hnzJ hkj
          by_cases hji : j = idx.toNat
          · subst hji; rw [arr_getD_set_eq m.keys (hwf.keysSz ▸ hidx)] at hkj
            exact hneK hkj.symm
          · rw [arr_getD_set_ne m.hashes hji] at hnzJ
            rw [arr_getD_set_ne m.keys hji] at hkj
            have hcomp := cfkKeyMap_getRaw_slot_complete hwf hj hnzJ
            rw [hkj, hneOld] at hcomp
            exact (hwf.slotOk j hj hnzJ).2.1 hcomp.symm
        · obtain ⟨j, hj, hnzJ, hkj, hresJ⟩ := cfkKeyMap_getRaw_sound_nonRole hwf hnr' hneOld
          have hji : j ≠ idx.toNat := fun he => by subst he; exact hnzJ hidxZ
          have hcomp := cfkKeyMap_getRaw_slot_complete hwf' hj (by
            dsimp only [m']; rw [arr_getD_set_ne m.hashes hji]; exact hnzJ)
          dsimp only [m'] at hcomp
          rw [arr_getD_set_ne m.keys hji, arr_getD_set_ne m.cids hji, hkj] at hcomp
          exact hcomp.trans hresJ.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hidxNZ : ((m.hashes.getD idx.toNat 0) ||| 0) ≠ (0 : UInt32) := fun heq => by
        rw [heq] at hz; exact absurd hz (by decide)
      cases hm : ((((m.hashes.getD idx.toNat 0) ||| 0) == h) && keyEqArr (m.keys.getD idx.toNat cfkDummyKey) k) with
      | true =>
        simp only [↓reduceIte]
        have hkIdx : m.keys.getD idx.toNat cfkDummyKey = k := Ix.Kernel.keyEqArr_sound (Bool.and_eq_true_iff.mp hm).2
        let m' : CfkKeyMap := ⟨m.roles, m.hashes, m.keys, m.cids.setIfInBounds idx.toNat cid, m.len, m.cap, m.mask⟩
        have hwf' : CfkKeyMapWF m' := by
          refine ⟨hwf.rolesSz, hwf.capPow2, hwf.capGe64, hwf.capLt30, hwf.maskEq,
                  hwf.hashesSz, hwf.keysSz, by simp [m', hwf.cidsSz], hwf.lenEq, hwf.lenLt,
                  fun i hi hnzI => ?_, hwf.nodup, hwf.contig⟩
          dsimp only [m']
          by_cases hei : i = idx.toNat
          · subst hei
            rw [arr_getD_set_eq m.cids (hwf.cidsSz ▸ hidx), hcid0]
            exact ⟨(hwf.slotOk idx.toNat hi hnzI).1, hcid, (hwf.slotOk idx.toNat hi hnzI).2.2⟩
          · rw [arr_getD_set_ne m.cids hei]; exact hwf.slotOk i hi hnzI
        have hgetK' : m'.getRaw k = cid := by
          have hcomp := cfkKeyMap_getRaw_slot_complete hwf' hidx hidxNZ
          dsimp only [m'] at hcomp
          rw [hkIdx, arr_getD_set_eq m.cids (hwf.cidsSz ▸ hidx), hcid0] at hcomp
          exact hcomp
        have hgetOldK : m.getRaw k ≠ notFound32 := by
          have hcomp := cfkKeyMap_getRaw_slot_complete hwf hidx hidxNZ
          rw [hkIdx] at hcomp; rw [hcomp]; exact (hwf.slotOk idx.toNat hidx hidxNZ).2.1
        refine ⟨hwf', trivial, trivial, Nat.le_succ _, fun _ => trivial, fun hnf => absurd hnf hgetOldK, hgetK', fun k' hneK => ?_⟩
        by_cases hrole : ∃ r : Role, k' = .role r
        · obtain ⟨r, rfl⟩ := hrole; rfl
        · have hnr' : ∀ r : Role, k' ≠ .role r := fun r h => hrole ⟨r, h⟩
          by_cases hneOld : m.getRaw k' = notFound32
          · rw [hneOld]
            apply Classical.byContradiction; intro hneNew
            obtain ⟨j, hj, hnzJ, hkj, _⟩ := cfkKeyMap_getRaw_sound_nonRole hwf' hnr' hneNew
            have hcomp := cfkKeyMap_getRaw_slot_complete hwf hj hnzJ
            rw [hkj, hneOld] at hcomp
            exact (hwf.slotOk j hj hnzJ).2.1 hcomp.symm
          · obtain ⟨j, hj, hnzJ, hkj, hresJ⟩ := cfkKeyMap_getRaw_sound_nonRole hwf hnr' hneOld
            have hji : j ≠ idx.toNat := fun he => by subst he; rw [hkIdx] at hkj; exact hneK hkj.symm
            have hcomp := cfkKeyMap_getRaw_slot_complete hwf' hj hnzJ
            dsimp only [m'] at hcomp
            rw [arr_getD_set_ne m.cids hji, hkj] at hcomp
            exact hcomp.trans hresJ.symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hkNeIdx : m.keys.getD idx.toNat cfkDummyKey ≠ k := by
          intro hkeq
          have hhEq : ((m.hashes.getD idx.toNat 0) ||| 0) = h := by rw [(hwf.slotOk idx.toNat hidx hidxNZ).1, hkeq]
          have hself : (h == h) = true := (beqU32_eq_true h h).mpr rfl
          have ht : ((((m.hashes.getD idx.toNat 0) ||| 0) == h) && keyEqArr (m.keys.getD idx.toNat cfkDummyKey) k) = true := by
            rw [hhEq, hkeq, hself, Ix.Kernel.keyEqArr_refl]; rfl
          rw [ht] at hm; exact Bool.noConfusion hm
        have hnextNat : ((idx + 1) &&& m.mask).toNat = (idx.toNat + 1) % m.cap.toNat := by
          rw [hwf.maskEq]; exact u32_next_slot_toNat_cfk hwf.capPow2 hpos hidx hcapLt31
        have hnextLt : ((idx + 1) &&& m.mask).toNat < m.cap.toNat := by
          rw [hnextNat]; exact Nat.mod_lt _ hpos
        obtain ⟨iw, hiw, hcdW, horW⟩ := hex
        have hiwNe : idx.toNat ≠ iw := by
          intro he; subst he; rcases horW with h1 | h2
          · exact hidxNZ h1
          · exact hkNeIdx h2
        have hstepW := cyclicDist_succ_step hpos hidx hiw hiwNe
        have hcdNext : cyclicDist m.cap.toNat (h &&& m.mask).toNat ((idx + 1) &&& m.mask).toNat ≤
            cyclicDist m.cap.toNat (h &&& m.mask).toNat idx.toNat + 1 := by
          rw [hnextNat]; exact cyclicDist_next_le hpos hhomeLt hidx
        refine cfkKeyMap_probeInsertLoop_spec hwf hnr hcid hcid0 hroom fuel ((idx + 1) &&& m.mask) hnextLt ?_
          ⟨iw, hiw, by rw [hnextNat]; omega, horW⟩
        intro s hs
        dsimp only [h] at hcdNext
        by_cases hltP : s < cyclicDist m.cap.toNat ((hNonZeroHash32 (hHashKey k) ||| 0) &&& m.mask).toNat idx.toNat
        · exact hprev s hltP
        · have hsEq : s = cyclicDist m.cap.toNat ((hNonZeroHash32 (hHashKey k) ||| 0) &&& m.mask).toNat idx.toNat := by omega
          subst hsEq
          have hmodIdx := cyclicDist_add_eq (home := (h &&& m.mask).toNat) hpos hidx
          rw [Nat.mod_eq_of_lt hhomeLt] at hmodIdx
          dsimp only [h] at hmodIdx
          rw [hmodIdx]; exact ⟨hidxNZ, hkNeIdx⟩

theorem cfkKeyMap_rehashLoop_spec {old : CfkKeyMap} (hold : CfkKeyMapWF old)
    {newCap newMask : UInt32} (hcap2 : newCap.toNat = old.cap.toNat * 2) :
    ∀ (fuel i : Nat) (dst : CfkKeyMap),
      i + fuel = old.cap.toNat →
      CfkKeyMapWF dst → dst.roles = old.roles → dst.cap = newCap → dst.mask = newMask →
      dst.len.toNat = countNZ old.hashes i →
      (∀ k : Key .anon, (∀ r, k ≠ .role r) →
        (∃ j, j < i ∧ ((old.hashes.getD j 0) ||| 0) ≠ (0 : UInt32) ∧ old.keys.getD j cfkDummyKey = k ∧
          dst.getRaw k = ((old.cids.getD j notFound32) ||| 0)) ∨
        (dst.getRaw k = notFound32 ∧ ∀ j, j < i → ((old.hashes.getD j 0) ||| 0) ≠ (0 : UInt32) →
          old.keys.getD j cfkDummyKey ≠ k)) →
      let res := CfkKeyMap.rehashLoop old.cap newCap newMask old.hashes old.cids old.keys fuel i dst
      CfkKeyMapWF res ∧ res.roles = old.roles ∧ res.cap = newCap ∧ res.len = old.len ∧
      (∀ k : Key .anon, res.getRaw k = old.getRaw k)
  | 0, i, dst, hsum, hdst, hroles, hcap, _, hlen, hmap => by
    have hiEq : i = old.cap.toNat := by omega
    subst hiEq
    unfold CfkKeyMap.rehashLoop
    refine ⟨hdst, hroles, hcap, u32_eq_of_toNat_eq_fs (hlen.trans hold.lenEq.symm), fun k => ?_⟩
    cases k with
    | role r => unfold CfkKeyMap.getRaw; rw [hroles]
    | id kid =>
      rcases hmap (.id kid) (by intro r h; cases h) with ⟨j, hj, hnzJ, hkj, hdstEq⟩ | ⟨hdstNF, hnone⟩
      · have hcomp := cfkKeyMap_getRaw_slot_complete hold hj hnzJ
        rw [hkj] at hcomp; exact hdstEq.trans hcomp.symm
      · rw [hdstNF]
        symm; apply Classical.byContradiction; intro hne
        obtain ⟨j, hj, hnzJ, hkj, _⟩ := cfkKeyMap_getRaw_sound_nonRole hold (by intro r h; cases h) hne
        exact hnone j hj hnzJ hkj
    | aux b d =>
      rcases hmap (.aux b d) (by intro r h; cases h) with ⟨j, hj, hnzJ, hkj, hdstEq⟩ | ⟨hdstNF, hnone⟩
      · have hcomp := cfkKeyMap_getRaw_slot_complete hold hj hnzJ
        rw [hkj] at hcomp; exact hdstEq.trans hcomp.symm
      · rw [hdstNF]
        symm; apply Classical.byContradiction; intro hne
        obtain ⟨j, hj, hnzJ, hkj, _⟩ := cfkKeyMap_getRaw_sound_nonRole hold (by intro r h; cases h) hne
        exact hnone j hj hnzJ hkj
  | fuel + 1, i, dst, hsum, hdst, hroles, hcap, hmask, hlen, hmap => by
    have hilt : i < old.cap.toNat := by omega
    have hbleF : Nat.ble old.cap.toNat i = false := by
      cases hb : Nat.ble old.cap.toNat i with
      | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
    unfold CfkKeyMap.rehashLoop; simp only [hbleF, Bool.false_eq_true, ↓reduceIte]
    cases hz : (((old.hashes.getD i 0) ||| 0) == (0 : UInt32)) with
    | true =>
      simp only [↓reduceIte]
      have hiZ : ((old.hashes.getD i 0) ||| 0) = (0 : UInt32) := (beqU32_eq_true _ _).mp hz
      have hcnt : countNZ old.hashes (i + 1) = countNZ old.hashes i := by
        show countNZ old.hashes i + (if ((old.hashes.getD i 0) ||| 0) != (0 : UInt32) then 1 else 0) = countNZ old.hashes i
        rw [hiZ, show ((0 : UInt32) != (0 : UInt32)) = false by decide]; rfl
      refine cfkKeyMap_rehashLoop_spec hold hcap2 fuel (i + 1) dst (by omega) hdst hroles hcap hmask (hcnt ▸ hlen) ?_
      intro k hnr
      rcases hmap k hnr with ⟨j, hj, hnzJ, hkj, hdstEq⟩ | ⟨hdstNF, hnone⟩
      · exact Or.inl ⟨j, by omega, hnzJ, hkj, hdstEq⟩
      · refine Or.inr ⟨hdstNF, fun j hj hnzJ => ?_⟩
        by_cases hji : j = i
        · subst hji; exact absurd hiZ hnzJ
        · exact hnone j (by omega) hnzJ
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hiNZ : ((old.hashes.getD i 0) ||| 0) ≠ (0 : UInt32) := fun heq => by
        rw [heq] at hz; exact absurd hz (by decide)
      obtain ⟨hhEq, hcidNe, hnrI⟩ := hold.slotOk i hilt hiNZ
      let ki := old.keys.getD i cfkDummyKey
      let ci := ((old.cids.getD i notFound32) ||| 0)
      have hroom : dst.len.toNat + 1 < dst.cap.toNat := by
        have h1 : countNZ old.hashes i ≤ old.len.toNat := by rw [hold.lenEq]; exact countNZ_mono old.hashes (by omega)
        have h2 := hold.lenLt; rw [hlen, hcap, hcap2]; omega
      have hdstPos : 0 < dst.cap.toNat := by have := hdst.capGe64; omega
      have hstartLt : (((hNonZeroHash32 (hHashKey ki)) ||| 0) &&& dst.mask).toNat < dst.cap.toNat := by
        rw [hdst.maskEq]; exact u32_and_mask_lt_cfk hdst.capPow2 hdstPos
      obtain ⟨iz, hiz, hizZ⟩ := exists_zero_of_countNZ_lt dst.hashes dst.cap.toNat (hdst.lenEq ▸ hdst.lenLt)
      have hins := cfkKeyMap_probeInsertLoop_spec hdst hnrI hcidNe (u32_or_zero _) hroom
        dst.cap.toNat (((hNonZeroHash32 (hHashKey (old.keys.getD i cfkDummyKey))) ||| 0) &&& dst.mask) hstartLt
        (fun s hs => by
          dsimp only [ki] at hstartLt
          have hcd0 : cyclicDist dst.cap.toNat (((hNonZeroHash32 (hHashKey (old.keys.getD i cfkDummyKey))) ||| 0) &&& dst.mask).toNat
              (((hNonZeroHash32 (hHashKey (old.keys.getD i cfkDummyKey))) ||| 0) &&& dst.mask).toNat = 0 := by
            unfold cyclicDist; rw [Nat.mod_eq_of_lt hstartLt,
              show _ + dst.cap.toNat - _ = dst.cap.toNat by omega, Nat.mod_self]
          omega)
        ⟨iz, hiz, cyclicDist_lt hdstPos, Or.inl hizZ⟩
      rw [← hhEq] at hins
      have hkiAbsent : dst.getRaw ki = notFound32 := by
        rcases hmap ki hnrI with ⟨j, hj, hnzJ, hkj, _⟩ | ⟨hNF, _⟩
        · have := hold.nodup j i (by omega) hilt hnzJ hiNZ hkj; omega
        · exact hNF
      let dst1 := CfkKeyMap.probeInsertLoop dst.mask dst.cap ((old.hashes.getD i 0) ||| 0) ci ki
        dst.roles dst.hashes dst.cids dst.keys dst.cap.toNat (((old.hashes.getD i 0) ||| 0) &&& dst.mask) dst.len
      have hdst1Len : dst1.len.toNat = countNZ old.hashes (i + 1) := by
        have hnzB : (((old.hashes.getD i 0) ||| 0) != (0 : UInt32)) = true := by
          unfold bne; cases hb : (((old.hashes.getD i 0) ||| 0) == (0 : UInt32)) with
          | false => rfl | true => exact absurd ((beqU32_eq_true _ _).mp hb) hiNZ
        have hcnt : countNZ old.hashes (i + 1) = countNZ old.hashes i + 1 := by
          show countNZ old.hashes i + (if ((old.hashes.getD i 0) ||| 0) != (0 : UInt32) then 1 else 0) = countNZ old.hashes i + 1
          rw [hnzB]; rfl
        rw [hcnt, ← hlen]
        exact hins.2.2.2.2.2.1 hkiAbsent
      obtain ⟨hdst1WF, hdst1Roles, hdst1Cap, _, _, _, hdst1K, hdst1Oth⟩ := hins
      refine cfkKeyMap_rehashLoop_spec hold hcap2 fuel (i + 1) dst1 (by omega) hdst1WF
        (hdst1Roles.trans hroles) (hdst1Cap.trans hcap)
        (by rw [hdst1WF.maskEq, hdst1Cap, hcap, ← hmask, hdst.maskEq, hcap])
        hdst1Len ?_
      intro k hnr
      by_cases heq : k = ki
      · subst heq
        exact Or.inl ⟨i, Nat.lt_succ_self i, hiNZ, rfl, hdst1K⟩
      · rw [hdst1Oth k heq]
        rcases hmap k hnr with ⟨j, hj, hnzJ, hkj, hdstEq⟩ | ⟨hdstNF, hnone⟩
        · exact Or.inl ⟨j, by omega, hnzJ, hkj, hdstEq⟩
        · refine Or.inr ⟨hdstNF, fun j hj hnzJ => ?_⟩
          by_cases hji : j = i
          · subst hji; exact fun he => heq he.symm
          · exact hnone j (by omega) hnzJ

theorem cfkKeyMap_rehash_spec {m : CfkKeyMap} (hwf : CfkKeyMapWF m) (hcap29 : m.cap.toNat < 2 ^ 29) :
    let m' := m.rehash
    CfkKeyMapWF m' ∧ m'.roles = m.roles ∧ m'.cap.toNat = m.cap.toNat * 2 ∧ m'.len = m.len ∧
    (∀ k : Key .anon, m'.getRaw k = m.getRaw k) := by
  unfold CfkKeyMap.rehash; dsimp only
  have h32 : UInt32.size = 4294967296 := rfl
  have hcap2 : (m.cap * (2 : UInt32)).toNat = m.cap.toNat * 2 := by
    rw [UInt32.toNat_mul, show (2 : UInt32).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨k, hk⟩ := hwf.capPow2
  let newCap : UInt32 := m.cap * (2 : UInt32)
  let newMask : UInt32 := newCap - (1 : UInt32)
  let dst0 : CfkKeyMap :=
    { roles := m.roles, hashes := mkFill32 newCap.toNat 0,
      keys := mkFillKeysLoop newCap.toNat (Array.emptyWithCapacity newCap.toNat),
      cids := mkFill32 newCap.toNat notFound32, len := 0, cap := newCap, mask := newMask }
  have hdst0WF : CfkKeyMapWF dst0 := by
    have hge64 := hwf.capGe64
    refine ⟨hwf.rolesSz, ⟨k + 1, by dsimp only [dst0, newCap]; rw [hcap2, hk, Nat.pow_succ]⟩,
            by dsimp only [dst0, newCap]; omega, by dsimp only [dst0, newCap]; omega,
            rfl, mkFill32_size _ 0, by dsimp only [dst0]; rw [mkFillKeysLoop_size]; simp, mkFill32_size _ notFound32,
            by dsimp only [dst0]; rw [countNZ_mkFill32_zero _ _ (Nat.le_refl _)]; rfl,
            by dsimp only [dst0, newCap]; change 0 < (m.cap * 2).toNat; omega,
            fun i hi hnz => ?_, fun i _ hi _ hnz => ?_, fun i hi hnz => ?_⟩
    all_goals
      dsimp only [dst0] at hi hnz
      have hg : ((mkFill32 newCap.toNat 0).getD i 0) ||| 0 = (0 : UInt32) := by
        rw [array_getD_eq_getElem! _ i _ (by rw [mkFill32_size]; exact hi), mkFill32_getElem! 0 hi]; rfl
      exact absurd hg hnz
  have hdst0NF : ∀ k : Key .anon, (∀ r, k ≠ .role r) → dst0.getRaw k = notFound32 := by
    intro k' hnr
    apply Classical.byContradiction; intro hne
    obtain ⟨i, hi, hnz, _, _⟩ := cfkKeyMap_getRaw_sound_nonRole hdst0WF hnr hne
    dsimp only [dst0] at hi hnz
    have hg : ((mkFill32 newCap.toNat 0).getD i 0) ||| 0 = (0 : UInt32) := by
      rw [array_getD_eq_getElem! _ i _ (by rw [mkFill32_size]; exact hi), mkFill32_getElem! 0 hi]; rfl
    exact hnz hg
  have hloop := cfkKeyMap_rehashLoop_spec hwf hcap2 m.cap.toNat 0 dst0 (Nat.zero_add _)
    hdst0WF rfl rfl rfl rfl (fun k' hnr => Or.inr ⟨hdst0NF k' hnr, fun _ hj => by omega⟩)
  exact ⟨hloop.1, hloop.2.1, by rw [hloop.2.2.1]; exact hcap2, hloop.2.2.2.1, hloop.2.2.2.2⟩

private theorem cfkKeyMap_insert_nonRole_step {m m1 : CfkKeyMap} {k : Key .anon} {cid : ConstId}
    (hm1WF : CfkKeyMapWF m1) (hm1Len : m1.len = m.len) (hm1Room : m1.len.toNat + 1 < m1.cap.toNat)
    (hm1Get : ∀ k' : Key .anon, m1.getRaw k' = m.getRaw k')
    (hnr : ∀ r : Role, k ≠ .role r) (hcid : cid ≠ notFound32) (hcid0 : (cid ||| 0) = cid) :
    let res := CfkKeyMap.probeInsertLoop m1.mask m1.cap ((hNonZeroHash32 (hHashKey k)) ||| 0) cid k
      m1.roles m1.hashes m1.cids m1.keys m1.cap.toNat (((hNonZeroHash32 (hHashKey k)) ||| 0) &&& m1.mask) m1.len
    CfkKeyMapWF res ∧ res.len.toNat ≤ m.len.toNat + 1 ∧
    (m.getRaw k ≠ notFound32 → res.len = m.len) ∧
    (∀ r : Role, k = .role r → res.len = m.len) ∧
    res.getRaw k = cid ∧
    (∀ k' : Key .anon, k' ≠ k → res.getRaw k' = m.getRaw k') := by
  have hpos1 : 0 < m1.cap.toNat := by have := hm1WF.capGe64; omega
  have hstartLt : (((hNonZeroHash32 (hHashKey k)) ||| 0) &&& m1.mask).toNat < m1.cap.toNat := by
    rw [hm1WF.maskEq]; exact u32_and_mask_lt_cfk hm1WF.capPow2 hpos1
  obtain ⟨iz, hiz, hizZ⟩ := exists_zero_of_countNZ_lt m1.hashes m1.cap.toNat (hm1WF.lenEq ▸ hm1WF.lenLt)
  have hins := cfkKeyMap_probeInsertLoop_spec hm1WF hnr hcid hcid0 hm1Room m1.cap.toNat
    (((hNonZeroHash32 (hHashKey k)) ||| 0) &&& m1.mask) hstartLt
    (fun s hs => by
      have h0 : cyclicDist m1.cap.toNat (((hNonZeroHash32 (hHashKey k)) ||| 0) &&& m1.mask).toNat
          (((hNonZeroHash32 (hHashKey k)) ||| 0) &&& m1.mask).toNat = 0 := by
        unfold cyclicDist; rw [Nat.mod_eq_of_lt hstartLt,
          show _ + m1.cap.toNat - _ = m1.cap.toNat by omega, Nat.mod_self]
      omega)
    ⟨iz, hiz, cyclicDist_lt hpos1, Or.inl hizZ⟩
  refine ⟨hins.1, by rw [← hm1Len]; exact hins.2.2.2.1,
          fun hne => (hins.2.2.2.2.1 (by rw [hm1Get]; exact hne)).trans hm1Len,
          fun r hr => absurd hr (hnr r), hins.2.2.2.2.2.2.1,
          fun k' hne => (hins.2.2.2.2.2.2.2 k' hne).trans (hm1Get k')⟩

theorem cfkKeyMap_insert_spec {m : CfkKeyMap} (hwf : CfkKeyMapWF m) (k : Key .anon) (cid : ConstId)
    (hcid : cid ≠ notFound32) (hlenBd : m.len.toNat ≤ 0x10000000) :
    let m' := m.insert k cid
    CfkKeyMapWF m' ∧ m'.len.toNat ≤ m.len.toNat + 1 ∧
    (m.getRaw k ≠ notFound32 → m'.len = m.len) ∧
    (∀ r : Role, k = .role r → m'.len = m.len) ∧
    m'.getRaw k = cid ∧
    (∀ k' : Key .anon, k' ≠ k → m'.getRaw k' = m.getRaw k') := by
  unfold CfkKeyMap.insert; dsimp only
  have hcid0 : (cid ||| (0 : UInt32)) = cid := u32_or_zero cid
  rw [hcid0]
  cases k with
  | role r =>
    let m' : CfkKeyMap := ⟨m.roles.setIfInBounds r.toIdx cid, m.hashes, m.keys, m.cids, m.len, m.cap, m.mask⟩
    change CfkKeyMapWF m' ∧ m'.len.toNat ≤ m.len.toNat + 1 ∧
      (m.getRaw (.role r) ≠ notFound32 → m'.len = m.len) ∧
      (∀ r' : Role, Key.role r = .role r' → m'.len = m.len) ∧
      m'.getRaw (.role r) = cid ∧ (∀ k' : Key .anon, k' ≠ .role r → m'.getRaw k' = m.getRaw k')
    have hrLt : r.toIdx < m.roles.size := by rw [hwf.rolesSz]; exact r.toIdx_lt
    have hwf' : CfkKeyMapWF m' :=
      ⟨by simp [m', hwf.rolesSz], hwf.capPow2, hwf.capGe64, hwf.capLt30, hwf.maskEq,
       hwf.hashesSz, hwf.keysSz, hwf.cidsSz, hwf.lenEq, hwf.lenLt, hwf.slotOk, hwf.nodup, hwf.contig⟩
    refine ⟨hwf', Nat.le_succ _, fun _ => rfl, fun _ _ => rfl, ?_, fun k' hne => ?_⟩
    · unfold CfkKeyMap.getRaw; dsimp only [m']
      rw [arr_getD_set_eq m.roles hrLt, hcid0]
    · cases k' with
      | role r' =>
        unfold CfkKeyMap.getRaw; dsimp only [m']
        have hidxNe : r'.toIdx ≠ r.toIdx := fun he => hne (congrArg Key.role (Role.toIdx_inj he))
        rw [arr_getD_set_ne m.roles hidxNe]
      | id _ | aux _ _ => rfl
  | id kid =>
    cases hreh : Nat.ble (m.cap.toNat * 5) ((m.len.toNat + 1) * 8) with
    | true =>
      simp only [↓reduceIte]
      have hle := Nat.le_of_ble_eq_true hreh
      have hr := cfkKeyMap_rehash_spec hwf (by omega)
      have hroom : m.rehash.len.toNat + 1 < m.rehash.cap.toNat := by
        have := hwf.lenLt; have := hwf.capGe64; rw [hr.2.2.2.1, hr.2.2.1]; omega
      exact cfkKeyMap_insert_nonRole_step hr.1 hr.2.2.2.1 hroom hr.2.2.2.2 (fun _ h => nomatch h) hcid hcid0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hgt : (m.len.toNat + 1) * 8 < m.cap.toNat * 5 := by
        apply Classical.byContradiction; intro hge
        exact Bool.noConfusion (hreh.symm.trans (Nat.ble_eq_true_of_le (by omega)))
      exact cfkKeyMap_insert_nonRole_step hwf rfl (by omega) (fun _ => rfl) (fun _ h => nomatch h) hcid hcid0
  | aux b d =>
    cases hreh : Nat.ble (m.cap.toNat * 5) ((m.len.toNat + 1) * 8) with
    | true =>
      simp only [↓reduceIte]
      have hle := Nat.le_of_ble_eq_true hreh
      have hr := cfkKeyMap_rehash_spec hwf (by omega)
      have hroom : m.rehash.len.toNat + 1 < m.rehash.cap.toNat := by
        have := hwf.lenLt; have := hwf.capGe64; rw [hr.2.2.2.1, hr.2.2.1]; omega
      exact cfkKeyMap_insert_nonRole_step hr.1 hr.2.2.2.1 hroom hr.2.2.2.2 (fun _ h => nomatch h) hcid hcid0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hgt : (m.len.toNat + 1) * 8 < m.cap.toNat * 5 := by
        apply Classical.byContradiction; intro hge
        exact Bool.noConfusion (hreh.symm.trans (Nat.ble_eq_true_of_le (by omega)))
      exact cfkKeyMap_insert_nonRole_step hwf rfl (by omega) (fun _ => rfl) (fun _ h => nomatch h) hcid hcid0

/-! ## Section 2: `HExprScratchMemo` Invariant & `cfkPackLpsTag_inj` -/

private theorem u64_eq_of_toNat_eq_cfk {x y : UInt64} (h : x.toNat = y.toNat) : x = y :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem key64Lo_hi_inj {x y : UInt64}
    (hlo : key64Lo x = key64Lo y) (hhi : key64Hi x = key64Hi y) : x = y := by
  apply u64_eq_of_toNat_eq_cfk
  have h1 : x.toNat % 4294967296 = y.toNat % 4294967296 := congrArg UInt32.toNat hlo
  have h2 : x.toNat / 4294967296 = y.toNat / 4294967296 := by
    have hh := congrArg UInt32.toNat hhi
    unfold key64Hi at hh
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, show (32 : UInt64).toNat = 32 from rfl,
      show 32 % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow] at hh
    have hx := x.toFin.isLt; have hy := y.toFin.isLt
    change x.toNat < 2 ^ 64 at hx; change y.toNat < 2 ^ 64 at hy
    rw [show (2 : Nat) ^ 32 = 4294967296 by decide] at hh
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hh
    exact hh
  omega

/-- Semantic invariant for `HExprScratchMemo` at epoch `ep`. -/
def HExprScratchMemoInv (m : HExprScratchMemo)
    (P : HExpr .anon → UInt64 → ExprId → Prop) (ep : UInt32) : Prop :=
  m.hashesLo.size = m.stamps.size ∧
  m.hashesHi.size = m.stamps.size ∧
  m.tagsLo.size = m.stamps.size ∧
  m.tagsHi.size = m.stamps.size ∧
  m.keys.size = m.stamps.size ∧
  m.vals.size = m.stamps.size ∧
  ∀ i : Nat, i < m.stamps.size →
    ((m.stamps.getD i 0) ||| 0) = ep → ep ≠ (0 : UInt32) →
    let k := m.keys.getD i HExpr.dummy
    let v := ((m.vals.getD i notFound32) ||| 0)
    ∃ tag : UInt64,
      key64Lo tag = ((m.tagsLo.getD i 0) ||| 0) ∧
      key64Hi tag = ((m.tagsHi.getD i 0) ||| 0) ∧
      v ≠ notFound32 ∧ P k tag v

theorem hExprScratchMemoInv_mono {m : HExprScratchMemo} {P Q : HExpr .anon → UInt64 → ExprId → Prop}
    {ep : UInt32} (h : HExprScratchMemoInv m P ep) (hPQ : ∀ k t v, P k t v → Q k t v) :
    HExprScratchMemoInv m Q ep :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
   fun i hi hst hep =>
     let ⟨tag, hlo, hhi, hv, hp⟩ := h.2.2.2.2.2.2 i hi hst hep
     ⟨tag, hlo, hhi, hv, hPQ _ _ _ hp⟩⟩

theorem hExprScratchMemo_empty_inv (cap maxProbe : Nat)
    (P : HExpr .anon → UInt64 → ExprId → Prop) (ep : UInt32) :
    HExprScratchMemoInv (HExprScratchMemo.empty cap maxProbe) P ep := by
  unfold HExprScratchMemo.empty; dsimp only
  let c := roundUpPow2 cap 64 65536
  refine ⟨rfl, rfl, rfl, rfl,
          by rw [mkFillHExprLoop_size, mkFill32_size]; simp,
          by rw [mkFill32_size, mkFill32_size], fun i hi hst hep => ?_⟩
  change i < (mkFill32 c 0).size at hi
  change ((mkFill32 c 0).getD i 0) ||| 0 = ep at hst
  rw [mkFill32_size] at hi
  have hg : ((mkFill32 c 0).getD i 0) ||| 0 = (0 : UInt32) := by
    rw [array_getD_eq_getElem! _ i _ (by rw [mkFill32_size]; exact hi), mkFill32_getElem! 0 hi]; rfl
  rw [hg] at hst; exact absurd hst.symm hep

theorem hExprScratchMemo_clearStamps_inv {m : HExprScratchMemo}
    {P : HExpr .anon → UInt64 → ExprId → Prop} {ep₁ ep₂ : UInt32}
    (h : HExprScratchMemoInv m P ep₁) (Q : HExpr .anon → UInt64 → ExprId → Prop) :
    HExprScratchMemoInv m.clearStamps Q ep₂ := by
  rcases m with ⟨hlo, hhi, tlo, thi, ks, vs, st, msk, mp⟩
  unfold HExprScratchMemo.clearStamps; dsimp only
  have hsz : (clearArray32 st).size = st.size := clearArray32_size st
  refine ⟨h.1.trans hsz.symm, h.2.1.trans hsz.symm, h.2.2.1.trans hsz.symm,
          h.2.2.2.1.trans hsz.symm, h.2.2.2.2.1.trans hsz.symm, h.2.2.2.2.2.1.trans hsz.symm,
          fun i hi hst hep => ?_⟩
  have hz : ((clearArray32 st).getD i 0) ||| 0 = (0 : UInt32) := by
    rw [u32_or_zero, array_getD_eq_getElem! _ i _ hi, clearArray32_getElem! st (hsz ▸ hi)]
  rw [hz] at hst; exact absurd hst.symm hep

theorem hExprScratchMemo_getRaw_sound {m : HExprScratchMemo}
    {P : HExpr .anon → UInt64 → ExprId → Prop} {ep : UInt32}
    (hinv : HExprScratchMemoInv m P ep) (e : HExpr .anon) (tag : UInt64) (trustHash : Bool)
    (hne : m.getRaw e tag ep trustHash ≠ notFound32) :
    ∃ k : HExpr .anon,
      (trustHash = false → k.toExpr = e.toExpr) ∧
      P k ((tag &&& keyMask63) ||| (0 : UInt64)) (m.getRaw e tag ep trustHash) := by
  unfold HExprScratchMemo.getRaw at hne ⊢; dsimp only at hne ⊢
  cases h0 : (ep == (0 : UInt32) || Nat.beq m.hashesLo.size 0) with
  | true => simp only [h0, ↓reduceIte] at hne; exact absurd rfl hne
  | false =>
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    obtain ⟨hepF, _⟩ := Bool.or_eq_false_iff.mp h0
    have hep : ep ≠ (0 : UInt32) := fun he => by rw [he] at hepF; exact absurd hepF (by decide)
    let tag' : UInt64 := (tag &&& keyMask63) ||| (0 : UInt64)
    have hloop : ∀ (fuel : Nat) (idx : UInt32),
        HExprScratchMemo.probeGetLoop m.hashesLo m.hashesHi m.tagsLo m.tagsHi
          m.keys m.vals m.stamps m.mask ep (key64Lo ((e.hash &&& keyMask63) ||| 0))
          (key64Hi ((e.hash &&& keyMask63) ||| 0)) (key64Lo tag') (key64Hi tag') e trustHash fuel idx ≠ notFound32 →
        ∃ k : HExpr .anon, (trustHash = false → k.toExpr = e.toExpr) ∧
          P k tag' (HExprScratchMemo.probeGetLoop m.hashesLo m.hashesHi m.tagsLo m.tagsHi
            m.keys m.vals m.stamps m.mask ep (key64Lo ((e.hash &&& keyMask63) ||| 0))
            (key64Hi ((e.hash &&& keyMask63) ||| 0)) (key64Lo tag') (key64Hi tag') e trustHash fuel idx) := by
      intro fuel; induction fuel with
      | zero => intro _ h; exact absurd rfl h
      | succ f ih =>
        intro idx h
        unfold HExprScratchMemo.probeGetLoop at h ⊢; dsimp only at h ⊢
        cases hst : (((m.stamps.getD idx.toNat 0) ||| 0) != ep) with
        | true => simp only [hst, ↓reduceIte] at h; exact absurd rfl h
        | false =>
          simp only [hst, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hstEq : ((m.stamps.getD idx.toNat 0) ||| 0) = ep := by
            unfold bne at hst
            cases hb : (((m.stamps.getD idx.toNat 0) ||| 0) == ep) with
            | true => exact (beqU32_eq_true _ _).mp hb
            | false => rw [hb] at hst; exact Bool.noConfusion hst
          have hidxLt : idx.toNat < m.stamps.size := by
            apply Classical.byContradiction; intro hge
            have hget : m.stamps.getD idx.toNat 0 = 0 := by simp [Array.getD, hge]
            rw [hget, u32_or_zero] at hstEq; exact hep hstEq.symm
          cases hm : ((((m.hashesLo.getD idx.toNat 0) ||| 0) == key64Lo ((e.hash &&& keyMask63) ||| 0)) &&
              (((m.hashesHi.getD idx.toNat 0) ||| 0) == key64Hi ((e.hash &&& keyMask63) ||| 0)) &&
              (((m.tagsLo.getD idx.toNat 0) ||| 0) == key64Lo tag') &&
              (((m.tagsHi.getD idx.toNat 0) ||| 0) == key64Hi tag') &&
              hexprEqFO (m.keys.getD idx.toNat HExpr.dummy) e) with
          | true =>
            simp only [↓reduceIte]
            simp only [Bool.and_eq_true] at hm
            have htLo : ((m.tagsLo.getD idx.toNat 0) ||| 0) = key64Lo tag' :=
              (beqU32_eq_true _ _).mp hm.1.1.2
            have htHi : ((m.tagsHi.getD idx.toNat 0) ||| 0) = key64Hi tag' :=
              (beqU32_eq_true _ _).mp hm.1.2
            obtain ⟨tagStored, hstLo, hstHi, _, hp⟩ := hinv.2.2.2.2.2.2 idx.toNat hidxLt hstEq hep
            have htagEq : tagStored = tag' := key64Lo_hi_inj (hstLo.trans htLo) (hstHi.trans htHi)
            rw [htagEq] at hp
            exact ⟨m.keys.getD idx.toNat HExpr.dummy, fun _ => Ix.Kernel.hexprEqFO_toExpr hm.2, hp⟩
          | false =>
            rw [hm] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact ih ((idx + 1) &&& m.mask) h
    exact hloop m.maxProbe.toNat _ hne

theorem hExprScratchMemo_insert_inv {m : HExprScratchMemo}
    {P : HExpr .anon → UInt64 → ExprId → Prop} {ep : UInt32}
    (hinv : HExprScratchMemoInv m P ep) (e : HExpr .anon) (tag : UInt64) (val : ExprId) (trustHash : Bool)
    (hval : val ≠ notFound32) (hp : P e ((tag &&& keyMask63) ||| (0 : UInt64)) val) :
    HExprScratchMemoInv (m.insert e tag val ep trustHash) P ep := by
  unfold HExprScratchMemo.insert; dsimp only
  cases h0 : (ep == (0 : UInt32) || Nat.beq m.hashesLo.size 0) with
  | true => simp only [↓reduceIte]; exact hinv
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases m with ⟨hlo, hhi, tlo, thi, ks, vs, st, msk, mp⟩
    dsimp only at hinv ⊢
    let tag' : UInt64 := (tag &&& keyMask63) ||| (0 : UInt64)
    let s := (HExprScratchMemo.probeSlotLoop hlo hhi tlo thi ks st msk (ep ||| 0)
      (hash64 (((e.hash &&& keyMask63) ||| 0) ^^^ (tag' * 0x2545f4914f6cdd1d)) &&& msk)
      (key64Lo ((e.hash &&& keyMask63) ||| 0)) (key64Hi ((e.hash &&& keyMask63) ||| 0))
      (key64Lo tag') (key64Hi tag') e trustHash mp.toNat
      (hash64 (((e.hash &&& keyMask63) ||| 0) ^^^ (tag' * 0x2545f4914f6cdd1d)) &&& msk)).toNat
    refine ⟨by simp [hinv.1], by simp [hinv.2.1], by simp [hinv.2.2.1],
            by simp [hinv.2.2.2.1], by simp [hinv.2.2.2.2.1], by simp [hinv.2.2.2.2.2.1],
            fun i hi hst hep => ?_⟩
    rw [Array.size_setIfInBounds] at hi
    by_cases his : i = s
    · subst his
      rw [arr_getD_set_eq ks (hinv.2.2.2.2.1 ▸ hi),
          arr_getD_set_eq tlo (hinv.2.2.1 ▸ hi),
          arr_getD_set_eq thi (hinv.2.2.2.1 ▸ hi),
          arr_getD_set_eq vs (hinv.2.2.2.2.2.1 ▸ hi)]
      simp only [u32_or_zero]
      exact ⟨tag', rfl, rfl, hval, hp⟩
    · rw [arr_getD_set_ne st his] at hst
      rw [arr_getD_set_ne ks his, arr_getD_set_ne tlo his,
          arr_getD_set_ne thi his, arr_getD_set_ne vs his]
      exact hinv.2.2.2.2.2.2 i hi hst hep

private theorem nat_or_shiftLeft_eq_add {a b s : Nat} (ha : a < 2 ^ s) :
    a ||| (b <<< s) = a + b * 2 ^ s := by
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.add_comm a (b * 2 ^ s), Nat.mul_comm b (2 ^ s),
      Nat.testBit_two_pow_mul_add b ha, Nat.testBit_two_pow_mul]
  by_cases hi : i < s
  · have hns : ¬ s ≤ i := by omega
    simp [hi, hns]
  · have hge : s ≤ i := by omega
    have hza : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge))
    simp [hi, hge, hza]

private theorem u64_ofNat_toNat_cfk {n : Nat} (hn : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  change n % 2 ^ 64 = n; exact Nat.mod_eq_of_lt hn

private theorem u64_or_shift_toNat {x : UInt64} {v s : Nat} (hs : s < 64)
    (hx : x.toNat < 2 ^ s) (hv : v < 2 ^ (64 - s)) :
    (x ||| (UInt64.ofNat v <<< UInt64.ofNat s)).toNat = x.toNat + v * 2 ^ s := by
  have hv64 : v < 2 ^ 64 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))
  have hs64 : s < 2 ^ 64 := by omega
  have hsh : (UInt64.ofNat v <<< UInt64.ofNat s).toNat = v * 2 ^ s := by
    rw [UInt64.toNat_shiftLeft, u64_ofNat_toNat_cfk hv64, u64_ofNat_toNat_cfk hs64,
        Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq]
    have hmul : v * 2 ^ s < 2 ^ 64 := by
      have := Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos s)
      rwa [← Nat.pow_add, show 64 - s + s = 64 by omega] at this
    exact Nat.mod_eq_of_lt hmul
  calc (x ||| (UInt64.ofNat v <<< UInt64.ofNat s)).toNat
      = x.toNat ||| (UInt64.ofNat v <<< UInt64.ofNat s).toNat := UInt64.toNat_or _ _
    _ = x.toNat ||| (v * 2 ^ s) := by rw [hsh]
    _ = x.toNat ||| (v <<< s) := by rw [Nat.shiftLeft_eq]
    _ = x.toNat + v * 2 ^ s := nat_or_shiftLeft_eq_add hx

private theorem nat_or_zero_cfk (n : Nat) : n ||| 0 = n := by
  apply Nat.eq_of_testBit_eq; intro i; simp

private theorem u64_and_mask63_eq {t : UInt64} (hlt : t.toNat < 2 ^ 63) :
    ((t &&& keyMask63) ||| (0 : UInt64)) = t := by
  apply u64_eq_of_toNat_eq_cfk
  rw [UInt64.toNat_or, UInt64.toNat_and, show (0 : UInt64).toNat = 0 from rfl, nat_or_zero_cfk,
      show keyMask63.toNat = 2 ^ 63 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

private theorem u64_extract_bits {t : UInt64} {s w : Nat} (hs : s < 64) (hw : w < 64) :
    ((t >>> UInt64.ofNat s) &&& UInt64.ofNat (2 ^ w - 1)).toNat = (t.toNat / 2 ^ s) % 2 ^ w := by
  have hs64 : s < 2 ^ 64 := by omega
  have hm64 : 2 ^ w - 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by omega) hw)
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, u64_ofNat_toNat_cfk hs64,
      u64_ofNat_toNat_cfk hm64, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod]

/-- Decode a valid `cfkPackLpsTag` back into `List Nat`. -/
@[expose] def cfkUnpackLpsTag (t : UInt64) : List Nat :=
  let len := (t &&& (0x0F : UInt64)).toNat
  let a := ((t >>> (4 : UInt64)) &&& (0xFFF : UInt64)).toNat
  let b := ((t >>> (16 : UInt64)) &&& (0xFFF : UInt64)).toNat
  let c := ((t >>> (28 : UInt64)) &&& (0xFFF : UInt64)).toNat
  let d := ((t >>> (40 : UInt64)) &&& (0xFFF : UInt64)).toNat
  match len with
  | 1 => []
  | 2 => [a]
  | 3 => [a, b]
  | 4 => [a, b, c]
  | 5 => [a, b, c, d]
  | _ => []

theorem cfkPackLpsTag_spec : ∀ lps : List Nat,
    cfkPackLpsTag lps ≠ (0xFFFFFFFFFFFFFFFF : UInt64) →
    ((cfkPackLpsTag lps &&& keyMask63) ||| (0 : UInt64)) = cfkPackLpsTag lps ∧
    cfkUnpackLpsTag (cfkPackLpsTag lps) = lps := by
  intro lps
  rcases lps with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
  · intro _; unfold cfkPackLpsTag cfkUnpackLpsTag; decide
  · unfold cfkPackLpsTag; dsimp only
    cases ha : Nat.blt a 4096 with
    | false => intro h; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact absurd rfl h
    | true =>
      intro _; simp only [↓reduceIte]
      have haLt : a < 4096 := (nat_blt_eq_true _ _).mp ha
      let t : UInt64 := (2 : UInt64) ||| (UInt64.ofNat a <<< (4 : UInt64))
      have ht : t.toNat = 2 + a * 16 :=
        u64_or_shift_toNat (x := (2 : UInt64)) (v := a) (s := 4) (by omega) (by decide) (by omega)
      refine ⟨u64_and_mask63_eq (t := t) (by omega), ?_⟩
      unfold cfkUnpackLpsTag
      have hlen : (t &&& (0x0F : UInt64)).toNat = 2 := by
        rw [UInt64.toNat_and, show (0x0F : UInt64).toNat = 2 ^ 4 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod, ht]; omega
      have haOut : ((t >>> (4 : UInt64)) &&& (0xFFF : UInt64)).toNat = a := by
        have := u64_extract_bits (t := t) (s := 4) (w := 12) (by omega) (by omega)
        rw [ht] at this; change ((t >>> (4 : UInt64)) &&& (0xFFF : UInt64)).toNat = _ at this; omega
      simp only [t, hlen, haOut]
  · unfold cfkPackLpsTag; dsimp only
    cases hab : (Nat.blt a 4096 && Nat.blt b 4096) with
    | false => intro h; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact absurd rfl h
    | true =>
      intro _; simp only [↓reduceIte]
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      have haLt : a < 4096 := (nat_blt_eq_true _ _).mp ha
      have hbLt : b < 4096 := (nat_blt_eq_true _ _).mp hb
      let t1 : UInt64 := (3 : UInt64) ||| (UInt64.ofNat a <<< (4 : UInt64))
      have ht1 : t1.toNat = 3 + a * 16 :=
        u64_or_shift_toNat (x := (3 : UInt64)) (v := a) (s := 4) (by omega) (by decide) (by omega)
      let t : UInt64 := t1 ||| (UInt64.ofNat b <<< (16 : UInt64))
      have ht : t.toNat = 3 + a * 16 + b * 65536 := by
        have h1 := u64_or_shift_toNat (x := t1) (v := b) (s := 16) (by omega) (by omega) (by omega)
        change t.toNat = t1.toNat + b * 65536 at h1; omega
      refine ⟨u64_and_mask63_eq (t := t) (by omega), ?_⟩
      unfold cfkUnpackLpsTag
      have hlen : (t &&& (0x0F : UInt64)).toNat = 3 := by
        rw [UInt64.toNat_and, show (0x0F : UInt64).toNat = 2 ^ 4 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod, ht]; omega
      have haOut : ((t >>> (4 : UInt64)) &&& (0xFFF : UInt64)).toNat = a := by
        have := u64_extract_bits (t := t) (s := 4) (w := 12) (by omega) (by omega)
        rw [ht] at this; change ((t >>> (4 : UInt64)) &&& (0xFFF : UInt64)).toNat = _ at this; omega
      have hbOut : ((t >>> (16 : UInt64)) &&& (0xFFF : UInt64)).toNat = b := by
        have := u64_extract_bits (t := t) (s := 16) (w := 12) (by omega) (by omega)
        rw [ht] at this; change ((t >>> (16 : UInt64)) &&& (0xFFF : UInt64)).toNat = _ at this; omega
      simp only [t, t1, hlen, haOut, hbOut]
  · unfold cfkPackLpsTag; dsimp only
    cases habc : (Nat.blt a 4096 && Nat.blt b 4096 && Nat.blt c 4096) with
    | false => intro h; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact absurd rfl h
    | true =>
      intro _; simp only [↓reduceIte]
      have ⟨h12, hc⟩ := Bool.and_eq_true_iff.mp habc
      have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h12
      have haLt : a < 4096 := (nat_blt_eq_true _ _).mp ha
      have hbLt : b < 4096 := (nat_blt_eq_true _ _).mp hb
      have hcLt : c < 4096 := (nat_blt_eq_true _ _).mp hc
      let t1 : UInt64 := (4 : UInt64) ||| (UInt64.ofNat a <<< (4 : UInt64))
      have ht1 : t1.toNat = 4 + a * 16 :=
        u64_or_shift_toNat (x := (4 : UInt64)) (v := a) (s := 4) (by omega) (by decide) (by omega)
      let t2 : UInt64 := t1 ||| (UInt64.ofNat b <<< (16 : UInt64))
      have ht2 : t2.toNat = 4 + a * 16 + b * 65536 := by
        have h1 := u64_or_shift_toNat (x := t1) (v := b) (s := 16) (by omega) (by omega) (by omega)
        change t2.toNat = t1.toNat + b * 65536 at h1; omega
      let t : UInt64 := t2 ||| (UInt64.ofNat c <<< (28 : UInt64))
      have ht : t.toNat = 4 + a * 16 + b * 65536 + c * 268435456 := by
        have h1 := u64_or_shift_toNat (x := t2) (v := c) (s := 28) (by omega) (by omega) (by omega)
        change t.toNat = t2.toNat + c * 268435456 at h1; omega
      refine ⟨u64_and_mask63_eq (t := t) (by omega), ?_⟩
      unfold cfkUnpackLpsTag
      have hlen : (t &&& (0x0F : UInt64)).toNat = 4 := by
        rw [UInt64.toNat_and, show (0x0F : UInt64).toNat = 2 ^ 4 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod, ht]; omega
      have haOut : ((t >>> (4 : UInt64)) &&& (0xFFF : UInt64)).toNat = a := by
        have := u64_extract_bits (t := t) (s := 4) (w := 12) (by omega) (by omega)
        rw [ht] at this; change ((t >>> (4 : UInt64)) &&& (0xFFF : UInt64)).toNat = _ at this; omega
      have hbOut : ((t >>> (16 : UInt64)) &&& (0xFFF : UInt64)).toNat = b := by
        have := u64_extract_bits (t := t) (s := 16) (w := 12) (by omega) (by omega)
        rw [ht] at this; change ((t >>> (16 : UInt64)) &&& (0xFFF : UInt64)).toNat = _ at this; omega
      have hcOut : ((t >>> (28 : UInt64)) &&& (0xFFF : UInt64)).toNat = c := by
        have := u64_extract_bits (t := t) (s := 28) (w := 12) (by omega) (by omega)
        rw [ht] at this; change ((t >>> (28 : UInt64)) &&& (0xFFF : UInt64)).toNat = _ at this; omega
      simp only [t, t2, t1, hlen, haOut, hbOut, hcOut]
  · unfold cfkPackLpsTag; dsimp only
    cases habcd : (Nat.blt a 4096 && Nat.blt b 4096 && Nat.blt c 4096 && Nat.blt d 4096) with
    | false => intro h; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact absurd rfl h
    | true =>
      intro _; simp only [↓reduceIte]
      have ⟨h123, hd⟩ := Bool.and_eq_true_iff.mp habcd
      have ⟨h12, hc⟩ := Bool.and_eq_true_iff.mp h123
      have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h12
      have haLt : a < 4096 := (nat_blt_eq_true _ _).mp ha
      have hbLt : b < 4096 := (nat_blt_eq_true _ _).mp hb
      have hcLt : c < 4096 := (nat_blt_eq_true _ _).mp hc
      have hdLt : d < 4096 := (nat_blt_eq_true _ _).mp hd
      let t1 : UInt64 := (5 : UInt64) ||| (UInt64.ofNat a <<< (4 : UInt64))
      have ht1 : t1.toNat = 5 + a * 16 :=
        u64_or_shift_toNat (x := (5 : UInt64)) (v := a) (s := 4) (by omega) (by decide) (by omega)
      let t2 : UInt64 := t1 ||| (UInt64.ofNat b <<< (16 : UInt64))
      have ht2 : t2.toNat = 5 + a * 16 + b * 65536 := by
        have h1 := u64_or_shift_toNat (x := t1) (v := b) (s := 16) (by omega) (by omega) (by omega)
        change t2.toNat = t1.toNat + b * 65536 at h1; omega
      let t3 : UInt64 := t2 ||| (UInt64.ofNat c <<< (28 : UInt64))
      have ht3 : t3.toNat = 5 + a * 16 + b * 65536 + c * 268435456 := by
        have h1 := u64_or_shift_toNat (x := t2) (v := c) (s := 28) (by omega) (by omega) (by omega)
        change t3.toNat = t2.toNat + c * 268435456 at h1; omega
      let t : UInt64 := t3 ||| (UInt64.ofNat d <<< (40 : UInt64))
      have ht : t.toNat = 5 + a * 16 + b * 65536 + c * 268435456 + d * 1099511627776 := by
        have h1 := u64_or_shift_toNat (x := t3) (v := d) (s := 40) (by omega) (by omega) (by omega)
        change t.toNat = t3.toNat + d * 1099511627776 at h1; omega
      refine ⟨u64_and_mask63_eq (t := t) (by omega), ?_⟩
      unfold cfkUnpackLpsTag
      have hlen : (t &&& (0x0F : UInt64)).toNat = 5 := by
        rw [UInt64.toNat_and, show (0x0F : UInt64).toNat = 2 ^ 4 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod, ht]; omega
      have haOut : ((t >>> (4 : UInt64)) &&& (0xFFF : UInt64)).toNat = a := by
        have := u64_extract_bits (t := t) (s := 4) (w := 12) (by omega) (by omega)
        rw [ht] at this; change ((t >>> (4 : UInt64)) &&& (0xFFF : UInt64)).toNat = _ at this; omega
      have hbOut : ((t >>> (16 : UInt64)) &&& (0xFFF : UInt64)).toNat = b := by
        have := u64_extract_bits (t := t) (s := 16) (w := 12) (by omega) (by omega)
        rw [ht] at this; change ((t >>> (16 : UInt64)) &&& (0xFFF : UInt64)).toNat = _ at this; omega
      have hcOut : ((t >>> (28 : UInt64)) &&& (0xFFF : UInt64)).toNat = c := by
        have := u64_extract_bits (t := t) (s := 28) (w := 12) (by omega) (by omega)
        rw [ht] at this; change ((t >>> (28 : UInt64)) &&& (0xFFF : UInt64)).toNat = _ at this; omega
      have hdOut : ((t >>> (40 : UInt64)) &&& (0xFFF : UInt64)).toNat = d := by
        have := u64_extract_bits (t := t) (s := 40) (w := 12) (by omega) (by omega)
        rw [ht] at this; change ((t >>> (40 : UInt64)) &&& (0xFFF : UInt64)).toNat = _ at this; omega
      simp only [t, t3, t2, t1, hlen, haOut, hbOut, hcOut, hdOut]
  · intro h; exact absurd rfl h

theorem cfkPackLpsTag_inj {lps₁ lps₂ : List Nat}
    (hne : cfkPackLpsTag lps₁ ≠ (0xFFFFFFFFFFFFFFFF : UInt64))
    (heq : cfkPackLpsTag lps₁ = cfkPackLpsTag lps₂) : lps₁ = lps₂ := by
  have h1 := (cfkPackLpsTag_spec lps₁ hne).2
  have h2 := (cfkPackLpsTag_spec lps₂ (heq ▸ hne)).2
  rw [← h1, ← h2, heq]

/-! ## Section 3: `ProjTableSoA.pushTable`, Recursor Helpers, & `cfkEffDeclLimForTy` -/

theorem ProjTableSoA.pushTable_spec (p : ProjTableSoA)
    (structCid ctorCid numLvls numParams structSort : UInt32)
    (fieldBodies : Array ExprId) (fieldGuards : Array LevelId)
    (hszLt : p.structCid.size < 2 ^ 32)
    (hbdLt : p.bodies.size < 2 ^ 32) (hgdLt : p.guards.size < 2 ^ 32)
    (hwf : p.structCid.size = p.ctorCid.size ∧ p.structCid.size = p.numLvls.size ∧
           p.structCid.size = p.numParams.size ∧ p.structCid.size = p.numFields.size ∧
           p.structCid.size = p.structSort.size ∧ p.structCid.size = p.bodyStart.size ∧
           p.structCid.size = p.guardStart.size) :
    let (p', idx) := p.pushTable structCid ctorCid numLvls numParams structSort fieldBodies fieldGuards
    idx.toNat = p.structCid.size ∧
    p'.structCid.size = p.structCid.size + 1 ∧
    (p'.structCid.size = p'.ctorCid.size ∧ p'.structCid.size = p'.numLvls.size ∧
     p'.structCid.size = p'.numParams.size ∧ p'.structCid.size = p'.numFields.size ∧
     p'.structCid.size = p'.structSort.size ∧ p'.structCid.size = p'.bodyStart.size ∧
     p'.structCid.size = p'.guardStart.size) ∧
    p.bodies.size ≤ p'.bodies.size ∧ p.guards.size ≤ p'.guards.size ∧
    (∀ i, i < p.structCid.size →
      p'.structCid.getD i 0 = p.structCid.getD i 0 ∧ p'.ctorCid.getD i 0 = p.ctorCid.getD i 0 ∧
      p'.numLvls.getD i 0 = p.numLvls.getD i 0 ∧ p'.numParams.getD i 0 = p.numParams.getD i 0 ∧
      p'.numFields.getD i 0 = p.numFields.getD i 0 ∧ p'.structSort.getD i 0 = p.structSort.getD i 0 ∧
      p'.bodyStart.getD i 0 = p.bodyStart.getD i 0 ∧ p'.guardStart.getD i 0 = p.guardStart.getD i 0) ∧
    (∀ i, i < p.bodies.size → p'.bodies.getD i 0 = p.bodies.getD i 0) ∧
    (∀ i, i < p.guards.size → p'.guards.getD i 0 = p.guards.getD i 0) ∧
    p'.structCid.getD idx.toNat 0 = structCid ∧ p'.ctorCid.getD idx.toNat 0 = ctorCid ∧
    p'.numLvls.getD idx.toNat 0 = numLvls ∧ p'.numParams.getD idx.toNat 0 = numParams ∧
    p'.numFields.getD idx.toNat 0 = UInt32.ofNat fieldBodies.size ∧
    p'.structSort.getD idx.toNat 0 = structSort ∧
    (p'.bodyStart.getD idx.toNat 0).toNat = p.bodies.size ∧
    (p'.guardStart.getD idx.toNat 0).toNat = p.guards.size ∧
    (∀ k, k < fieldBodies.size → p'.bodies.getD (p.bodies.size + k) nullHandle = fieldBodies.getD k 0) ∧
    (∀ k, k < fieldGuards.size → p'.guards.getD (p.guards.size + k) 0 = fieldGuards.getD k 0) := by
  rcases p with ⟨sc, cc, nl, np, nf, ss, bs, gs, bd, gd⟩
  unfold ProjTableSoA.pushTable; dsimp only at hszLt hbdLt hgdLt hwf ⊢
  have hidx : (UInt32.ofNat sc.size).toNat = sc.size := u32_ofNat_toNat hszLt
  have hbdS := appendU32Loop_spec fieldBodies fieldBodies.size 0 bd (by omega)
  have hgdS := appendU32Loop_spec fieldGuards fieldGuards.size 0 gd (by omega)
  dsimp only at hbdS hgdS
  have hpushLt : ∀ (arr : Array UInt32) (v : UInt32) (i : Nat), i < arr.size →
      (arr.push v).getD i 0 = arr.getD i 0 := fun arr v i hi => by
    rw [array_getD_eq_getElem! _ i _ (by simp; omega), getElem!_pos _ i (by simp; omega),
        Array.getElem_push_lt hi, ← getElem!_pos arr i hi, ← array_getD_eq_getElem! arr i _ hi]
  have hpushEq : ∀ (arr : Array UInt32) (v : UInt32), (arr.push v).getD arr.size 0 = v := fun arr v => by
    rw [array_getD_eq_getElem! _ arr.size _ (by simp), getElem!_pos _ arr.size (by simp), Array.getElem_push_eq]
  refine ⟨hidx, Array.size_push ..,
          ⟨by simp [hwf.1], by simp [hwf.2.1], by simp [hwf.2.2.1], by simp [hwf.2.2.2.1],
           by simp [hwf.2.2.2.2.1], by simp [hwf.2.2.2.2.2.1], by simp [hwf.2.2.2.2.2.2]⟩,
          by rw [hbdS.1]; omega, by rw [hgdS.1]; omega,
          fun i hi => ⟨hpushLt sc _ i hi, hpushLt cc _ i (hwf.1 ▸ hi), hpushLt nl _ i (hwf.2.1 ▸ hi),
            hpushLt np _ i (hwf.2.2.1 ▸ hi), hpushLt nf _ i (hwf.2.2.2.1 ▸ hi),
            hpushLt ss _ i (hwf.2.2.2.2.1 ▸ hi), hpushLt bs _ i (hwf.2.2.2.2.2.1 ▸ hi),
            hpushLt gs _ i (hwf.2.2.2.2.2.2 ▸ hi)⟩,
          fun i hi => hbdS.2.1 i hi,
          fun i hi => hgdS.2.1 i hi,
          by rw [hidx, hpushEq, u32_or_zero],
          by rw [hidx, hwf.1, hpushEq, u32_or_zero],
          by rw [hidx, hwf.2.1, hpushEq, u32_or_zero],
          by rw [hidx, hwf.2.2.1, hpushEq, u32_or_zero],
          by rw [hidx, hwf.2.2.2.1, hpushEq],
          by rw [hidx, hwf.2.2.2.2.1, hpushEq, u32_or_zero],
          by rw [hidx, hwf.2.2.2.2.2.1, hpushEq, u32_ofNat_toNat hbdLt],
          by rw [hidx, hwf.2.2.2.2.2.2, hpushEq, u32_ofNat_toNat hgdLt],
          fun k hk => by
            change (ProjTableSoA.appendU32Loop fieldBodies fieldBodies.size 0 bd).getD (bd.size + k) 0 = _
            simpa [Nat.zero_add] using hbdS.2.2 k hk,
          fun k hk => by simpa [Nat.zero_add] using hgdS.2.2 k hk⟩

theorem cfkNatListEq_sound : ∀ {xs ys : List Nat}, cfkNatListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    unfold cfkNatListEq at h
    obtain ⟨hxy, hrest⟩ := Bool.and_eq_true_iff.mp h
    rw [Nat.eq_of_beq_eq_true hxy, cfkNatListEq_sound hrest]
  | [], _ :: _, h | _ :: _, [], h => Bool.noConfusion h

theorem cfkRecLpsSuffixOk_spec {recLps ctorLps : List LevelParam}
    (hnd : LevelParam.nodup recLps = true) (hok : cfkRecLpsSuffixOk recLps ctorLps = true)
    (hle : ctorLps.length ≤ recLps.length) (hdiff : recLps.length - ctorLps.length ≤ 1)
    {us : List Level} (hus : us.length = recLps.length)
    {j : Nat} (hj : j < ctorLps.length) :
    Level.subst recLps us (.param (ctorLps[j]'hj)) = us[recLps.length - ctorLps.length + j]! := by
  unfold cfkRecLpsSuffixOk at hok
  cases h0 : cfkNatListEq recLps ctorLps with
  | true =>
    have heq := cfkNatListEq_sound h0; subst heq
    rw [Nat.sub_self, Nat.zero_add, level_subst_param_of_nodup recLps us j hnd hus hj,
        getElem!_pos us j (by omega)]
  | false =>
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    cases recLps with
    | nil => exact Bool.noConfusion hok
    | cons r0 rest =>
      have heq := cfkNatListEq_sound hok
      cases heq
      have hsub : (r0 :: ctorLps).length - ctorLps.length = 1 := by simp
      rw [hsub]
      have hget : ctorLps[j]'hj = (r0 :: ctorLps)[j + 1]'(by simp; omega) := rfl
      rw [hget, level_subst_param_of_nodup (r0 :: ctorLps) us (j + 1) hnd hus (by simp; omega),
          show 1 + j = j + 1 by omega, getElem!_pos us (j + 1) (by simp at hus; omega)]

theorem cfkRuleKeyMem_false_spec : ∀ {k : Key .anon} {rs : List (HRecRule .anon)},
    cfkRuleKeyMem k rs = false → ∀ r ∈ rs, r.ctor ≠ k
  | _, [], _, _, hm => nomatch hm
  | k, r :: rs, h, r', hm => by
    unfold cfkRuleKeyMem at h
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
    rcases List.mem_cons.mp hm with rfl | hm'
    · intro heq; rw [heq, Ix.Kernel.keyEqArr_refl] at h1; exact Bool.noConfusion h1
    · exact cfkRuleKeyMem_false_spec h2 r' hm'

theorem cfkRecRulesUniqueCtors_find? : ∀ {rs : List (HRecRule .anon)},
    cfkRecRulesUniqueCtors rs = true →
    ∀ rl ∈ rs, (rs.map HRecRule.toRecRule).find? (fun r' => r'.ctor == rl.ctor) = some rl.toRecRule
  | [], _, _, hm => nomatch hm
  | r :: rs, h, rl, hm => by
    unfold cfkRecRulesUniqueCtors at h
    obtain ⟨hnotmem, hrest⟩ := Bool.and_eq_true_iff.mp h
    have hmemF : cfkRuleKeyMem r.ctor rs = false := by
      cases hb : cfkRuleKeyMem r.ctor rs with
      | false => rfl | true => rw [hb] at hnotmem; exact Bool.noConfusion hnotmem
    simp only [List.map_cons, List.find?_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · have ht : (rl.toRecRule.ctor == rl.ctor) = true := by
        unfold HRecRule.toRecRule; exact beq_self_eq_true rl.ctor
      rw [ht]
    · have hne : rl.ctor ≠ r.ctor := cfkRuleKeyMem_false_spec hmemF rl hm'
      have hf : (r.toRecRule.ctor == rl.ctor) = false := by
        unfold HRecRule.toRecRule
        cases hb : (r.ctor == rl.ctor) with
        | false => rfl | true => exact absurd (beq_iff_eq.mp hb).symm hne
      rw [hf]
      exact cfkRecRulesUniqueCtors_find? hrest rl hm'

theorem u32Max_ge (x y : UInt32) : x.toNat ≤ (u32Max x y).toNat ∧ y.toNat ≤ (u32Max x y).toNat := by
  unfold u32Max; cases hb : u32Le x y with
  | true => simp only [↓reduceIte]; have := (u32Le_eq_true _ _).mp hb; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have : ¬ x.toNat ≤ y.toNat := fun hle => by
      rw [(u32Le_eq_true _ _).mpr hle] at hb; exact Bool.noConfusion hb
    omega

private theorem cfkEnvExprMaxDeclLim_ge (env : ConIxEnv) :
    ∀ (fuel : Nat) (e : ExprId) (acc : UInt32), acc.toNat ≤ (cfkEnvExprMaxDeclLim env fuel e acc).toNat
  | 0, _, _ => Nat.le_refl _
  | fuel + 1, e, acc => by
    unfold cfkEnvExprMaxDeclLim; dsimp only
    split
    · exact Nat.le_refl _
    · split
      · split
        · exact (u32Max_ge _ _).1
        · exact Nat.le_refl _
      · split
        · exact Nat.le_trans (cfkEnvExprMaxDeclLim_ge env fuel _ acc) (cfkEnvExprMaxDeclLim_ge env fuel _ _)
        · split
          · have h0 : acc.toNat ≤ (if (Nat.blt (env.exprs.arg0At e).toNat env.consts.size &&
                (cmetaKind (env.consts.meta0At (env.exprs.arg0At e)) != ckindEmpty)) = true then
                u32Max acc (env.consts.declLimitAt (env.exprs.arg0At e)) else acc).toNat := by
              split; exact (u32Max_ge _ _).1; exact Nat.le_refl _
            exact Nat.le_trans h0 (cfkEnvExprMaxDeclLim_ge env fuel _ _)
          · split
            · exact Nat.le_trans (cfkEnvExprMaxDeclLim_ge env fuel _ acc)
                (Nat.le_trans (cfkEnvExprMaxDeclLim_ge env fuel _ _) (cfkEnvExprMaxDeclLim_ge env fuel _ _))
            · exact Nat.le_refl _

private theorem cfkRecRulesMaxDeclLim_ge (env : ConIxEnv) (buf : RecRuleSoA) :
    ∀ (rem i : Nat) (acc : UInt32), acc.toNat ≤ (cfkRecRulesMaxDeclLim env buf rem i acc).toNat
  | 0, _, _ => Nat.le_refl _
  | rem + 1, i, acc => by
    unfold cfkRecRulesMaxDeclLim; dsimp only
    split
    · exact Nat.le_refl _
    · have h1 : acc.toNat ≤ (if (Nat.blt ((buf.ctorCid.getD i 0) ||| 0).toNat env.consts.size &&
          (cmetaKind (env.consts.meta0At ((buf.ctorCid.getD i 0) ||| 0)) != ckindEmpty)) = true then
          u32Max acc (env.consts.declLimitAt ((buf.ctorCid.getD i 0) ||| 0)) else acc).toNat := by
        split; exact (u32Max_ge _ _).1; exact Nat.le_refl _
      exact Nat.le_trans h1 (Nat.le_trans (cfkEnvExprMaxDeclLim_ge env 64 _ _)
        (cfkRecRulesMaxDeclLim_ge env buf rem (i + 1) _))

theorem cfkEffDeclLimForTy_spec {ce : ConIxEnv} {typeId declLim : UInt32} {Ty : Expr .anon}
    (hem0 : ConIxEnvEmptyMetaZero ce) (hinj : GlobalKeyInj ce)
    (hty : ExprDenotes (ConIxArena.ofEnv ce 64 64) typeId Ty) :
    let eff := cfkEffDeclLimForTy ce typeId declLim
    declLim.toNat ≤ eff.toNat ∧
    (isTypeSortPropEnv ce typeId = true →
      (∃ d b m, Ty = .forallE d b m ∧ m.pw = .ifAllZero []) ∨
      (∃ (hcid : ConstId) (us : List Level),
        Ty.getAppFn = .const (ce.keyOfCid hcid) us ∧
        hcid.toNat < ce.consts.size ∧
        cmetaKind (ce.consts.meta0At hcid) ≠ ckindEmpty ∧
        (ce.consts.declLimitAt hcid).toNat ≤ eff.toNat ∧
        (cmetaPropFlags (ce.consts.meta0At hcid) &&& pflagTypeAlwaysZero) ≠ (0 : UInt32) ∧
        cmetaTypeArity (ce.consts.meta0At hcid) ≠ (0xFFFF : UInt32) ∧
        Ty.numArgs = (cmetaTypeArity (ce.consts.meta0At hcid)).toNat ∧
        us.length = (cmetaNumLvls (ce.consts.meta0At hcid)).toNat)) := by
  unfold cfkEffDeclLimForTy
  rcases huwEq : unwindEnvAppLoop ce.exprs 256 typeId 0 with ⟨head, nArgs⟩
  dsimp only
  have hgeDecl : declLim.toNat ≤ (if isConstTag (infoTag (ce.exprs.infoAt head)) = true then
      if (Nat.blt (ce.exprs.arg0At head).toNat ce.consts.size &&
          (cmetaKind (ce.consts.meta0At (ce.exprs.arg0At head)) != ckindEmpty)) = true then
        u32Max declLim (ce.consts.declLimitAt (ce.exprs.arg0At head)) else declLim else declLim).toNat := by
    split
    · split; exact (u32Max_ge _ _).1; exact Nat.le_refl _
    · exact Nat.le_refl _
  refine ⟨hgeDecl, fun hts => ?_⟩
  rcases isTypeSortPropEnv_spec hty hts with hfa | ⟨hcid, us, hfn, hltC, hpfNe, harNe, hna, hus⟩
  · exact Or.inl hfa
  · right
    have hnotEmpty : cmetaKind (ce.consts.meta0At hcid) ≠ ckindEmpty := fun he => by
      have hz := hem0 hcid he; rw [hz] at hpfNe; exact absurd rfl hpfNe
    -- In `isTypeSortPropEnv`, since `Ty.getAppFn = .const _ _`, `Ty` is NOT `.forallE`, so `isTypeSortPropEnv`
    -- took the `unwindEnvAppLoop` branch and confirmed `isConstTag (infoTag (ce.exprs.infoAt head)) = true`!
    have hNotFe : (infoTag (ce.exprs.infoAt typeId) == etagForallE) = false := by
      cases hb : (infoTag (ce.exprs.infoAt typeId) == etagForallE) with
      | false => rfl
      | true =>
        exfalso
        have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 typeId).mp hty.real
        have htg : (ConIxArena.ofEnv ce 64 64).exprTag typeId = etagForallE := by
          unfold ConIxArena.exprTag ConIxArena.exprInfo
          simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
          exact (beqU32_eq_true _ _).mp hb
        cases hty with
        | forallE _ _ _ _ _ _ => simp [Expr.getAppFn] at hfn
        | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
        | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _
        | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
          rw [htg] at ht; exact absurd ht (by decide)
    have hts2 := hts; unfold isTypeSortPropEnv at hts2; dsimp only at hts2
    rw [hNotFe, huwEq] at hts2; dsimp only at hts2
    cases hct : isConstTag (infoTag (ce.exprs.infoAt head)) with
    | false =>
      simp only [hct, Bool.false_eq_true, ↓reduceIte] at hts2
      cases (infoTag (ce.exprs.infoAt typeId) == etagSort) <;> simp at hts2
    | true =>
      have huw := unwindEnvAppLoop_spec 256 typeId 0 hty
      rw [huwEq] at huw; dsimp only at huw
      obtain ⟨H, hH, _, hfin⟩ := huw
      have hNotApp : infoTag (ce.exprs.infoAt head) ≠ etagApp := fun ha => by
        rw [ha] at hct; exact absurd hct (by decide)
      obtain ⟨hFnEq, _⟩ := hfin hNotApp
      have ⟨hnsH, _, _⟩ := (ofEnv_realExpr_iff 64 64 head).mp hH.real
      have hA0H : (ConIxArena.ofEnv ce 64 64).exprArg0 head = ce.exprs.arg0At head := by
        unfold ConIxArena.exprArg0; simp only [hnsH, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
      have hTagH : (ConIxArena.ofEnv ce 64 64).exprTag head = infoTag (ce.exprs.infoAt head) := by
        unfold ConIxArena.exprTag ConIxArena.exprInfo
        simp only [hnsH, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
      have hcidEq : ce.exprs.arg0At head = hcid := by
        cases hH with
        | const0 _ _ ha0 | const1 _ _ ha0 _ _ | const _ _ ha0 _ _ _ _ =>
          rw [hA0H] at ha0; subst ha0
          rw [hfn, env_ofEnv] at hFnEq
          exact hinj (Expr.const.inj hFnEq).1
        | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
        | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
        | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
          rw [hTagH] at ht; rw [ht] at hct; exact absurd hct (by decide)
      have hltB : Nat.blt (ce.exprs.arg0At head).toNat ce.consts.size = true := by
        rw [hcidEq]; exact Nat.ble_eq_true_of_le hltC
      have hneB : (cmetaKind (ce.consts.meta0At (ce.exprs.arg0At head)) != ckindEmpty) = true := by
        rw [hcidEq]; unfold bne; cases hb : (cmetaKind (ce.consts.meta0At hcid) == ckindEmpty) with
        | false => rfl | true => exact absurd ((beqU32_eq_true _ _).mp hb) hnotEmpty
      simp only [hltB, hneB, Bool.and_self, ↓reduceIte]
      exact ⟨hcid, us, hfn, hltC, hnotEmpty, hcidEq ▸ (u32Max_ge declLim (ce.consts.declLimitAt (ce.exprs.arg0At head))).2,
             hpfNe, harNe, hna, hus⟩

/-- Transport `LvlDenotes` from `ConIxArena.ofEnv ce 64 64` to ANY `a` with `a.env = ce`. -/
theorem lvlDenotes_ofEnv_to_arena {ce : ConIxEnv} {a : ConIxArena} (ha : a.env = ce)
    {u : LevelId} {L : Level} (hd : LvlDenotes (ConIxArena.ofEnv ce 64 64) u L) :
    LvlDenotes a u L := by
  induction hd with
  | @zero u hl ht =>
    have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hl
    exact .zero (by unfold LiveLvlHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact hlt)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
  | @succ u x Lx hl ht ha0 _ ih =>
    have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hl
    exact .succ (by unfold LiveLvlHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact hlt)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.lvlArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0) ih
  | @max u x y Lx Ly hl ht ha0 ha1 _ _ ihx ihy =>
    have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hl
    exact .max (by unfold LiveLvlHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact hlt)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.lvlArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.lvlArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha1 ⊢; exact ha1) ihx ihy
  | @imax u x y Lx Ly hl ht ha0 ha1 _ _ ihx ihy =>
    have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hl
    exact .imax (by unfold LiveLvlHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact hlt)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.lvlArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.lvlArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha1 ⊢; exact ha1) ihx ihy
  | @param u p hl ht ha0 =>
    have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hl
    exact .param (by unfold LiveLvlHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact hlt)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.lvlArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)

private theorem ofEnv_scr_counts_m (ce : ConIxEnv) :
    (ConIxArena.ofEnv ce 64 64).scratchExprs.extraCount.toNat = 0 ∧
    (ConIxArena.ofEnv ce 64 64).scratchExprs.lvlSliceCount.toNat = 0 ∧
    (ConIxArena.ofEnv ce 64 64).scratchExprs.natCount.toNat = 0 ∧
    (ConIxArena.ofEnv ce 64 64).scratchExprs.strOffCount.toNat = 0 := by
  unfold ConIxArena.ofEnv ScratchExprSoA.empty; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Transport `ExprDenotes` from `ConIxArena.ofEnv ce 64 64` to ANY `a` with `a.env = ce`. -/
theorem exprDenotes_ofEnv_to_arena {ce : ConIxEnv} {a : ConIxArena} (ha : a.env = ce)
    {e : ExprId} {E : Expr .anon} (hd : ExprDenotes (ConIxArena.ofEnv ce 64 64) e E) :
    ExprDenotes a e E := by
  induction hd with
  | @bvar e idx hr ht ha0 =>
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    exact .bvar (by unfold RealExprHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact ⟨h1, h2⟩)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
  | @fvar e fid ty Ty hr ht ha0 ha1 _ ih =>
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    exact .fvar (by unfold RealExprHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact ⟨h1, h2⟩)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha1 ⊢; exact ha1) ih
  | @sort e u L hr ht ha0 hu =>
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    exact .sort (by unfold RealExprHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact ⟨h1, h2⟩)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
      (lvlDenotes_ofEnv_to_arena ha hu)
  | @const0 e cid hr ht ha0 =>
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    rw [show (ConIxArena.ofEnv ce 64 64).env.keyOfCid cid = a.env.keyOfCid cid by rw [env_ofEnv, ha]]
    exact .const0 (by unfold RealExprHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact ⟨h1, h2⟩)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
  | @const1 e cid u L hr ht ha0 ha1 hu =>
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    rw [show (ConIxArena.ofEnv ce 64 64).env.keyOfCid cid = a.env.keyOfCid cid by rw [env_ofEnv, ha]]
    exact .const1 (by unfold RealExprHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact ⟨h1, h2⟩)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha1 ⊢; exact ha1)
      (lvlDenotes_ofEnv_to_arena ha hu)
  | @const e cid p us hr ht ha0 ha1 hsl hlen hus =>
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    have hc := (ofEnv_scr_counts_m ce).2.1
    rw [show (ConIxArena.ofEnv ce 64 64).env.keyOfCid cid = a.env.keyOfCid cid by rw [env_ofEnv, ha]]
    refine .const (by unfold RealExprHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact ⟨h1, h2⟩)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha1 ⊢; exact ha1)
      (by unfold LiveLvlSlice at hsl ⊢; dsimp only at hsl ⊢
          cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
          | true => simp only [hb, ↓reduceIte, hc] at hsl ⊢; omega
          | false => simp only [hb, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at hsl ⊢; exact hsl)
      hlen (fun i hi => ?_)
    cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
    | true => unfold LiveLvlSlice at hsl; dsimp only at hsl; simp only [hb, ↓reduceIte, hc] at hsl; omega
    | false =>
      have hEl : a.lvlSliceElemAt p i = (ConIxArena.ofEnv ce 64 64).lvlSliceElemAt p i := by
        unfold ConIxArena.lvlSliceElemAt; simp only [hb, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv]
      rw [hEl]; exact lvlDenotes_ofEnv_to_arena ha (hus i hi)
  | @app e f x F X hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    exact .app (by unfold RealExprHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact ⟨h1, h2⟩)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha1 ⊢; exact ha1) ih1 ih2
  | @lam e d b D B hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    rw [show (ConIxArena.ofEnv ce 64 64).exprPwCode e = a.exprPwCode e by
      unfold ConIxArena.exprPwCode ConIxArena.exprInfo; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv]]
    exact .lam (by unfold RealExprHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact ⟨h1, h2⟩)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha1 ⊢; exact ha1) ih1 ih2
  | @forallE e d b D B hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    rw [show (ConIxArena.ofEnv ce 64 64).exprPwCode e = a.exprPwCode e by
      unfold ConIxArena.exprPwCode ConIxArena.exprInfo; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv]]
    exact .forallE (by unfold RealExprHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact ⟨h1, h2⟩)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha1 ⊢; exact ha1) ih1 ih2
  | @letE e ty ex v b Ty V B hr ht ha0 ha1 hex hx0 hx1 _ _ _ iht ihv ihb =>
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    have hc := (ofEnv_scr_counts_m ce).1
    have hxs : isScratchHandle ex = false := by
      unfold LiveExtraHandle at hex; cases hs : isScratchHandle ex with
      | true => simp only [hs, ↓reduceIte, hc] at hex; omega | false => rfl
    exact .letE (by unfold RealExprHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact ⟨h1, h2⟩)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha1 ⊢; exact ha1)
      (by unfold LiveExtraHandle at hex ⊢; simp only [hxs, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at hex ⊢; exact hex)
      (by unfold ConIxArena.extra0At at hx0 ⊢; simp only [hxs, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at hx0 ⊢; exact hx0)
      (by unfold ConIxArena.extra1At at hx1 ⊢; simp only [hxs, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at hx1 ⊢; exact hx1)
      iht ihv ihb
  | @natImm e lo hiN hr ht ha0 ha1 =>
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    exact .natImm (by unfold RealExprHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact ⟨h1, h2⟩)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha1 ⊢; exact ha1)
  | @natBig e nh hr ht ha0 hnat =>
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    have hc := (ofEnv_scr_counts_m ce).2.2.1
    have hnsN : isScratchHandle nh = false := by
      unfold LiveNatHandle at hnat; cases hs : isScratchHandle nh with
      | true => simp only [hs, ↓reduceIte, hc] at hnat; omega | false => rfl
    rw [show (ConIxArena.ofEnv ce 64 64).natPoolAt nh = a.natPoolAt nh by
      unfold ConIxArena.natPoolAt; simp only [hnsN, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv]]
    exact .natBig (by unfold RealExprHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact ⟨h1, h2⟩)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
      (by unfold LiveNatHandle at hnat ⊢; simp only [hnsN, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at hnat ⊢; exact hnat)
  | @strLit e sh len hr ht ha0 ha1 hstr =>
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    have hc := (ofEnv_scr_counts_m ce).2.2.2
    have hnsS : isScratchHandle sh = false := by
      unfold LiveStrHandle at hstr; cases hs : isScratchHandle sh with
      | true => simp only [hs, ↓reduceIte, hc] at hstr; omega | false => rfl
    have hSS : (ConIxArena.ofEnv ce 64 64).strLitToString e = a.strLitToString e := by
      unfold ConIxArena.strLitToString; dsimp only
      have ha0' : a.exprArg0 e = sh := by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0
      have ha1' : a.exprArg1 e = len := by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha1 ⊢; exact ha1
      rw [ha0, ha1, ha0', ha1', hnsS]
      have hOff : a.strOffAt sh = (ConIxArena.ofEnv ce 64 64).strOffAt sh := by
        unfold ConIxArena.strOffAt; simp only [hnsS, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv]
      rw [hOff]
      have hloop : ∀ r k acc,
          ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce 64 64) false ((ConIxArena.ofEnv ce 64 64).strOffAt sh).toNat len.toNat r k acc =
          ConIxArena.strLitBytesLoop a false ((ConIxArena.ofEnv ce 64 64).strOffAt sh).toNat len.toNat r k acc := by
        intro r; induction r with
        | zero => intro _ _; rfl
        | succ r ih =>
          intro k acc; unfold ConIxArena.strLitBytesLoop; split; rfl
          have hB : (ConIxArena.ofEnv ce 64 64).strByteAt false (((ConIxArena.ofEnv ce 64 64).strOffAt sh).toNat + k) =
              a.strByteAt false (((ConIxArena.ofEnv ce 64 64).strOffAt sh).toNat + k) := by
            unfold ConIxArena.strByteAt; simp only [Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv]
          rw [hB]; exact ih (k + 1) _
      rw [hloop]
    rw [hSS]
    exact .strLit (by unfold RealExprHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact ⟨h1, h2⟩)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha1 ⊢; exact ha1)
      (by unfold LiveStrHandle at hstr ⊢
          have hOff : a.strOffAt sh = (ConIxArena.ofEnv ce 64 64).strOffAt sh := by
            unfold ConIxArena.strOffAt; simp only [hnsS, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv]
          simp only [hnsS, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv, hOff] at hstr ⊢; exact hstr)
  | @proj e scid ex fidx sub Sub hr ht ha0 ha1 hex hx0 hx1 _ ih =>
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    have hc := (ofEnv_scr_counts_m ce).1
    have hxs : isScratchHandle ex = false := by
      unfold LiveExtraHandle at hex; cases hs : isScratchHandle ex with
      | true => simp only [hs, ↓reduceIte, hc] at hex; omega | false => rfl
    rw [show (ConIxArena.ofEnv ce 64 64).env.keyOfCid scid = a.env.keyOfCid scid by rw [env_ofEnv, ha]]
    exact .proj (by unfold RealExprHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha]; exact ⟨h1, h2⟩)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at ha1 ⊢; exact ha1)
      (by unfold LiveExtraHandle at hex ⊢; simp only [hxs, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at hex ⊢; exact hex)
      (by unfold ConIxArena.extra0At at hx0 ⊢; simp only [hxs, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at hx0 ⊢; exact hx0)
      (by unfold ConIxArena.extra1At at hx1 ⊢; simp only [hxs, Bool.false_eq_true, ↓reduceIte, ha, env_ofEnv] at hx1 ⊢; exact hx1) ih

/-! ## Section 4: `CfkCtxSpec`, `CfkMirrorInv`, `CfkStepRel`, & `FastEnvSim` Transport -/

private theorem u32_or_shift_toNat_m {a b : UInt32} {s : Nat} (hs : s < 32)
    (ha : a.toNat < 2 ^ s) (hb : b.toNat < 2 ^ (32 - s)) :
    ((b <<< UInt32.ofNat s) ||| a).toNat = a.toNat + b.toNat * 2 ^ s := by
  have hs32 : s < 2 ^ 32 := by omega
  have hsh : (b <<< UInt32.ofNat s).toNat = b.toNat * 2 ^ s := by
    rw [UInt32.toNat_shiftLeft, u32_ofNat_toNat hs32, Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq]
    have hmul : b.toNat * 2 ^ s < 2 ^ 32 := by
      have := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos s)
      rwa [← Nat.pow_add, show 32 - s + s = 32 by omega] at this
    exact Nat.mod_eq_of_lt hmul
  calc ((b <<< UInt32.ofNat s) ||| a).toNat
      = (b <<< UInt32.ofNat s).toNat ||| a.toNat := UInt32.toNat_or _ _
    _ = a.toNat ||| (b <<< UInt32.ofNat s).toNat := Nat.or_comm _ _
    _ = a.toNat ||| (b.toNat * 2 ^ s) := by rw [hsh]
    _ = a.toNat ||| (b.toNat <<< s) := by rw [Nat.shiftLeft_eq]
    _ = a.toNat + b.toNat * 2 ^ s := nat_or_shiftLeft_eq_add ha

theorem packHiLo16_decode {hi lo : UInt32} (hhi : hi.toNat < 65536) (hlo : lo.toNat < 65536) :
    (hi16 (packHiLo16 hi lo)).toNat = hi.toNat ∧ (lo16 (packHiLo16 hi lo)).toNat = lo.toNat := by
  have hhiM : (hi &&& (0xFFFF : UInt32)).toNat = hi.toNat := by
    rw [UInt32.toNat_and, show (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hhi]
  have hloM : (lo &&& (0xFFFF : UInt32)).toNat = lo.toNat := by
    rw [UInt32.toNat_and, show (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlo]
  have hp : (packHiLo16 hi lo).toNat = lo.toNat + hi.toNat * 65536 := by
    unfold packHiLo16
    have := u32_or_shift_toNat_m (a := lo &&& 0xFFFF) (b := hi &&& 0xFFFF) (s := 16)
      (by omega) (by rw [hloM]; omega) (by rw [hhiM]; omega)
    rw [hloM, hhiM] at this; exact this
  constructor
  · unfold hi16
    rw [UInt32.toNat_shiftRight, show (16 : UInt32).toNat = 16 from rfl,
        show 16 % 32 = 16 from rfl, Nat.shiftRight_eq_div_pow, hp]; omega
  · unfold lo16
    rw [UInt32.toNat_and, show (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, hp]; omega

theorem packRecRulesSlice_decode {start count : UInt32}
    (hs : start.toNat < 16777216) (hc : count.toNat < 256) :
    recRulesStart (packRecRulesSlice start count) = start.toNat ∧
    recRulesCount (packRecRulesSlice start count) = count.toNat ∧
    (packRecRulesSlice start count).toNat = start.toNat + count.toNat * 16777216 := by
  have hsM : (start &&& (0x00FFFFFF : UInt32)).toNat = start.toNat := by
    rw [UInt32.toNat_and, show (0x00FFFFFF : UInt32).toNat = 2 ^ 24 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hs]
  have hcM : (count &&& (0xFF : UInt32)).toNat = count.toNat := by
    rw [UInt32.toNat_and, show (0xFF : UInt32).toNat = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hc]
  have hp : (packRecRulesSlice start count).toNat = start.toNat + count.toNat * 16777216 := by
    unfold packRecRulesSlice
    have := u32_or_shift_toNat_m (a := start &&& 0x00FFFFFF) (b := count &&& 0xFF) (s := 24)
      (by omega) (by rw [hsM]; omega) (by rw [hcM]; omega)
    rw [hsM, hcM] at this; exact this
  refine ⟨?_, ?_, hp⟩
  · unfold recRulesStart
    rw [UInt32.toNat_and, show (0x00FFFFFF : UInt32).toNat = 2 ^ 24 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, hp]; omega
  · unfold recRulesCount
    rw [UInt32.toNat_shiftRight, show (24 : UInt32).toNat = 24 from rfl,
        show 24 % 32 = 24 from rfl, Nat.shiftRight_eq_div_pow, hp]; omega

theorem rflag_decode (fire : Ix.Kernel.HRecRuleFire .anon) (k eta pb : Bool) :
    let fl : UInt32 :=
      (match fire with | .inert => rflagInert | .plain => rflagPlain | .nested _ _ => rflagInert) |||
      (if k then rflagIsK else 0) ||| (if eta then rflagIsEta else 0) ||| (if pb then rflagParamsBlind else 0)
    ((fl &&& rflagInert) = (0 : UInt32) → (fl &&& rflagPlain) ≠ (0 : UInt32) → fire.toRecRuleFire = .plain) ∧
    ((fl &&& rflagParamsBlind) ≠ (0 : UInt32) → pb = true) := by
  cases fire <;> cases k <;> cases eta <;> cases pb <;>
    (dsimp only; exact ⟨fun h1 h2 => by first | rfl | (exfalso; revert h1 h2; decide),
           fun h => by first | rfl | (exfalso; revert h; decide)⟩)

theorem hRecRule_toList_eq_map : ∀ rs : List (HRecRule .anon),
    Ix.Kernel.HRecRule.toList rs = rs.map HRecRule.toRecRule
  | [] => rfl
  | r :: rs => by unfold Ix.Kernel.HRecRule.toList; rw [hRecRule_toList_eq_map rs]; rfl

theorem toProjTableLoop_spec (src : Array (HExpr .anon)) : ∀ (rem i : Nat) (acc : Array (Expr .anon)),
    i + rem = src.size →
    let out := Ix.Kernel.HProjTable.toProjTableLoop src rem i acc
    out.size = acc.size + rem ∧
    (∀ k, k < acc.size → out.getD k default = acc.getD k default) ∧
    (∀ k, k < rem → out.getD (acc.size + k) default = (src.getD (i + k) HExpr.dummy).toExpr)
  | 0, _, acc, _ => by
    unfold Ix.Kernel.HProjTable.toProjTableLoop; exact ⟨rfl, fun _ _ => rfl, fun _ hk => by omega⟩
  | rem + 1, i, acc, h => by
    unfold Ix.Kernel.HProjTable.toProjTableLoop
    have hnb : Nat.ble src.size i = false := by
      cases hb : Nat.ble src.size i with
      | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
    simp only [hnb, Bool.false_eq_true, ↓reduceIte]
    have hih := toProjTableLoop_spec src rem (i + 1) (acc.push (src.getD i HExpr.dummy).toExpr) (by omega)
    dsimp only at hih
    refine ⟨by rw [hih.1, Array.size_push]; omega, fun k hk => ?_, fun k hk => ?_⟩
    · rw [hih.2.1 k (by simp; omega)]
      rw [array_getD_eq_getElem! _ k _ (by simp; omega), getElem!_pos _ k (by simp; omega),
          Array.getElem_push_lt hk, ← getElem!_pos acc k hk, ← array_getD_eq_getElem! acc k _ hk]
    · cases k with
      | zero =>
        simp only [Nat.add_zero]
        rw [hih.2.1 acc.size (by simp)]
        simp [Array.getD]
      | succ k' =>
        have h1 : acc.size + (k' + 1) = (acc.push (src.getD i HExpr.dummy).toExpr).size + k' := by simp; omega
        have h2 : i + (k' + 1) = (i + 1) + k' := by omega
        rw [h1, h2]; exact hih.2.2 k' (by omega)

theorem hProjTable_toProjTable_bodies_getD (tbl : HProjTable .anon) {i : Nat} (hi : i < tbl.bodies.size) :
    tbl.toProjTable.bodies.getD i default = (tbl.bodies.getD i HExpr.dummy).toExpr := by
  unfold Ix.Kernel.HProjTable.toProjTable; dsimp only
  let init : Array (Expr .anon) := ((Array.emptyWithCapacity tbl.bodies.size).push (Expr.bvar 0)).pop
  have hinit0 : init.size = 0 := by simp [init]
  have hs := toProjTableLoop_spec tbl.bodies tbl.bodies.size 0 init (Nat.zero_add _)
  dsimp only at hs
  have h1 := hs.2.2 i hi
  rw [hinit0, Nat.zero_add] at h1
  exact h1

theorem cfkRenExpr_noEmptyKeys (lps : List LevelParam) :
    ∀ e : Expr .anon, ExprNoEmptyKeys e → ExprNoEmptyKeys (cfkRenExpr lps e)
  | .bvar _, _ | .sort _, _ | .lit _, _ => trivial
  | .fvar _ t, h => cfkRenExpr_noEmptyKeys lps t h
  | .const _ _, h => h
  | .app f a, ⟨hf, ha⟩ => ⟨cfkRenExpr_noEmptyKeys lps f hf, cfkRenExpr_noEmptyKeys lps a ha⟩
  | .lam t b _, ⟨ht, hb⟩ | .forallE t b _, ⟨ht, hb⟩ => ⟨cfkRenExpr_noEmptyKeys lps t ht, cfkRenExpr_noEmptyKeys lps b hb⟩
  | .letE t v b _, ⟨ht, hv, hb⟩ => ⟨cfkRenExpr_noEmptyKeys lps t ht, cfkRenExpr_noEmptyKeys lps v hv, cfkRenExpr_noEmptyKeys lps b hb⟩
  | .proj _ _ s, ⟨hk, hs⟩ => ⟨hk, cfkRenExpr_noEmptyKeys lps s hs⟩

private theorem storeNoEmpty_find?_ty {env : Env .anon} (hne : StoreNoEmptyKeys env)
    {k : Key .anon} {ci : ConstantInfo .anon} (hf : env.find? k = some ci) :
    ExprNoEmptyKeys ci.toConstantVal.type := by
  have hci := hne ci (List.mem_of_find?_eq_some hf)
  cases ci with
  | axiomInfo _ | indInfo _ _ | ctorInfo _ _ _ => exact hci.2
  | thmInfo _ _ | defnInfo _ _ _ | recInfo _ _ _ _ => exact hci.2.1
  | projInfo _ => exact trivial

private theorem storeNoEmpty_find?_defn {env : Env .anon} (hne : StoreNoEmptyKeys env)
    {k : Key .anon} {cv : ConstantVal .anon} {val : Expr .anon} {hint : Ix.Kernel.ReducibilityHint}
    (hf : env.find? k = some (.defnInfo cv val hint)) : ExprNoEmptyKeys val :=
  (hne _ (List.mem_of_find?_eq_some hf)).2.2

private theorem storeNoEmpty_find?_rec {env : Env .anon} (hne : StoreNoEmptyKeys env)
    {k : Key .anon} {cv : ConstantVal .anon} {mI rP : Nat} {rules : List (RecRule .anon)}
    (hf : env.find? k = some (.recInfo cv mI rP rules)) {rl : RecRule .anon} (hm : rl ∈ rules) :
    ExprNoEmptyKeys rl.rhs :=
  ((hne _ (List.mem_of_find?_eq_some hf)).2.2 rl hm).2.1

private theorem storeNoEmpty_findProj? {env : Env .anon} (hne : StoreNoEmptyKeys env)
    {T : Key .anon} {i : Nat} {entry : ProjEntry .anon} (hfp : env.findProj? T i = some entry) :
    ¬ isConIxEmptyKey entry.ctor ∧ ExprNoEmptyKeys entry.body := by
  unfold Ix.Kernel.Env.findProj? at hfp
  cases hfind : env.find? (projTableName T) with
  | none => rw [hfind] at hfp; exact nomatch hfp
  | some ci =>
    rw [hfind] at hfp
    cases ci with
    | projInfo tbl =>
      dsimp only at hfp
      split at hfp
      · cases hfp
        have htbl := hne _ (List.mem_of_find?_eq_some hfind)
        refine ⟨htbl.2.1, ?_⟩
        unfold Ix.Kernel.ProjTable.entry; dsimp only
        by_cases hlt : i < tbl.bodies.size
        · rw [array_getD_eq_getElem! _ i _ hlt, getElem!_pos _ i hlt]
          exact htbl.2.2 _ (Array.getElem_mem hlt)
        · simp only [Array.getD, hlt, ↓reduceDIte]; exact trivial
      · exact nomatch hfp
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
      exact nomatch hfp

private theorem cidToRole?_inj_m {c₁ c₂ : ConstId} {r : Role}
    (h1 : cidToRole? c₁ = some r) (h2 : cidToRole? c₂ = some r) : c₁ = c₂ := by
  have hr1 := (roleToCid?_iff_cidToRole? r c₁).mpr h1
  have hr2 := (roleToCid?_iff_cidToRole? r c₂).mpr h2
  rw [hr1] at hr2; exact Option.some.inj hr2

theorem exprNoEmptyKeys_instantiateLevelParams (ps : List LevelParam) (us : List Level) :
    ∀ e : Expr .anon, ExprNoEmptyKeys (e.instantiateLevelParams ps us) ↔ ExprNoEmptyKeys e
  | .bvar _ | .sort _ | .lit _ => Iff.rfl
  | .fvar _ t => exprNoEmptyKeys_instantiateLevelParams ps us t
  | .const _ _ => Iff.rfl
  | .app f a => by
    simp only [Expr.instantiateLevelParams, ExprNoEmptyKeys]
    exact and_congr (exprNoEmptyKeys_instantiateLevelParams ps us f) (exprNoEmptyKeys_instantiateLevelParams ps us a)
  | .lam t b _ | .forallE t b _ => by
    simp only [Expr.instantiateLevelParams, ExprNoEmptyKeys]
    exact and_congr (exprNoEmptyKeys_instantiateLevelParams ps us t) (exprNoEmptyKeys_instantiateLevelParams ps us b)
  | .letE t v b _ => by
    simp only [Expr.instantiateLevelParams, ExprNoEmptyKeys]
    exact and_congr (exprNoEmptyKeys_instantiateLevelParams ps us t)
      (and_congr (exprNoEmptyKeys_instantiateLevelParams ps us v) (exprNoEmptyKeys_instantiateLevelParams ps us b))
  | .proj _ _ s => by
    simp only [Expr.instantiateLevelParams, ExprNoEmptyKeys]
    exact and_congr Iff.rfl (exprNoEmptyKeys_instantiateLevelParams ps us s)

theorem exprNoEmptyKeys_of_inst_eq {E₁ E₂ : Expr .anon} {ps : List LevelParam}
    (hInst : ∀ us : List Level, us.length = ps.length →
      E₁.instantiateLevelParams (List.range us.length) us = E₂.instantiateLevelParams ps us)
    (h2 : ExprNoEmptyKeys E₂) : ExprNoEmptyKeys E₁ := by
  have h0 := hInst (List.replicate ps.length .zero) List.length_replicate
  have hE2 := (exprNoEmptyKeys_instantiateLevelParams ps (List.replicate ps.length .zero) E₂).mpr h2
  rw [← h0] at hE2
  exact (exprNoEmptyKeys_instantiateLevelParams _ _ E₁).mp hE2

/-- Well-formedness of `ProjTableSoA` (`1 ≤ structCid.size ≤ 2^24` prevents `aux1` collision with `ckindRec`!). -/
@[expose] def ProjTblSoAWF (p : ProjTableSoA) : Prop :=
  1 ≤ p.structCid.size ∧ p.structCid.size ≤ 16777216 ∧
  p.structCid.size = p.ctorCid.size ∧ p.structCid.size = p.numLvls.size ∧
  p.structCid.size = p.numParams.size ∧ p.structCid.size = p.numFields.size ∧
  p.structCid.size = p.structSort.size ∧ p.structCid.size = p.bodyStart.size ∧
  p.structCid.size = p.guardStart.size ∧
  ∀ ti : Nat, 1 ≤ ti → ti < p.structCid.size →
    ((p.bodyStart.getD ti 0) ||| 0).toNat + ((p.numFields.getD ti 0) ||| 0).toNat ≤ p.bodies.size ∧
    ((p.guardStart.getD ti 0) ||| 0).toNat + ((p.numFields.getD ti 0) ||| 0).toNat ≤ p.guards.size

/-- Well-formedness of `RecRuleSoA` (all 5 columns equal length). -/
@[expose] def RecRuleSoAWF (r : RecRuleSoA) : Prop :=
  r.ctorCid.size = r.ctorParams.size ∧ r.ctorCid.size = r.nfields.size ∧
  r.ctorCid.size = r.rhs.size ∧ r.ctorCid.size = r.flags.size

theorem cfkAppendRecRules_spec {dst src : RecRuleSoA} (hdst : RecRuleSoAWF dst) (hsrc : RecRuleSoAWF src) :
    let out := cfkAppendRecRules dst src
    out.size = dst.size + src.size ∧ RecRuleSoAWF out ∧
    (∀ i, i < dst.size →
      out.ctorCid.getD i 0 = dst.ctorCid.getD i 0 ∧
      out.ctorParams.getD i 0 = dst.ctorParams.getD i 0 ∧
      out.nfields.getD i 0 = dst.nfields.getD i 0 ∧
      out.rhs.getD i nullHandle = dst.rhs.getD i nullHandle ∧
      out.flags.getD i 0 = dst.flags.getD i 0) ∧
    (∀ k, k < src.size →
      out.ctorCid.getD (dst.size + k) 0 = src.ctorCid.getD k 0 ∧
      out.ctorParams.getD (dst.size + k) 0 = src.ctorParams.getD k 0 ∧
      out.nfields.getD (dst.size + k) 0 = src.nfields.getD k 0 ∧
      out.rhs.getD (dst.size + k) nullHandle = src.rhs.getD k nullHandle ∧
      out.flags.getD (dst.size + k) 0 = src.flags.getD k 0) := by
  rcases dst with ⟨dcc, dcp, dnf, drh, dfl⟩
  rcases src with ⟨scc, scp, snf, srh, sfl⟩
  unfold RecRuleSoAWF at hdst hsrc; dsimp only at hdst hsrc
  unfold cfkAppendRecRules RecRuleSoA.size RecRuleSoAWF; dsimp only
  have hcc := appendU32Loop_spec scc scc.size 0 dcc (Nat.zero_add _)
  have hcp := appendU32Loop_spec scp scp.size 0 dcp (Nat.zero_add _)
  have hnf := appendU32Loop_spec snf snf.size 0 dnf (Nat.zero_add _)
  have hrh := appendU32Loop_spec srh srh.size 0 drh (Nat.zero_add _)
  have hfl := appendU32Loop_spec sfl sfl.size 0 dfl (Nat.zero_add _)
  dsimp only at hcc hcp hnf hrh hfl
  refine ⟨hcc.1,
    ⟨by omega, by omega, by omega, by omega⟩,
    fun i hi => ⟨hcc.2.1 i hi, hcp.2.1 i (by omega), hnf.2.1 i (by omega),
      hrh.2.1 i (by omega), hfl.2.1 i (by omega)⟩,
    fun k hk => ⟨by simpa [Nat.zero_add] using hcc.2.2 k hk,
      by rw [hdst.1]; simpa [Nat.zero_add] using hcp.2.2 k (by omega),
      by rw [hdst.2.1]; simpa [Nat.zero_add] using hnf.2.2 k (by omega),
      by rw [hdst.2.2.1, show nullHandle = (0 : UInt32) from rfl]; simpa [Nat.zero_add] using hrh.2.2 k (by omega),
      by rw [hdst.2.2.2]; simpa [Nat.zero_add] using hfl.2.2 k (by omega)⟩⟩

/-- Specification of the Phase-A `FinalHEnv .anon` against the logical prefix timeline `envAt`. -/
structure CfkCtxSpec (ctx : FinalHEnv .anon) (envAt : UInt32 → Env .anon) : Prop where
  envMono        : ∀ {l₁ l₂ : UInt32}, l₁.toNat ≤ l₂.toNat → EnvExt (envAt l₁) (envAt l₂)
  storeNoLetE    : ∀ lim : UInt32, StoreNoLetE (envAt lim)
  storeClosed    : ∀ lim : UInt32, StoreClosed (envAt lim)
  storeNoEmpty   : ∀ lim : UInt32, StoreNoEmptyKeys (envAt lim)
  findSlot_find  : ∀ {k : Key .anon} {slot : UInt32} {hci : HConstInfo .anon},
    ctx.findSlot? k = some (slot, hci) → slot ≠ (0 : UInt32) →
    ∀ {lim : UInt32}, slot.toNat ≤ lim.toNat → (envAt lim).find? k = some hci.toConstInfo
  findSlot_name  : ∀ {k : Key .anon} {slot : UInt32} {hci : HConstInfo .anon},
    ctx.findSlot? k = some (slot, hci) → slot ≠ (0 : UInt32) → hci.name = k
  findSlot_agree : ∀ {k : Key .anon} {slot : UInt32} {hci : HConstInfo .anon} {lim : UInt32} {ci : ConstantInfo .anon},
    ctx.findSlot? k = some (slot, hci) → (envAt lim).find? k = some ci → ci = hci.toConstInfo

theorem finalHEnv_hasAt_role_false {ctx : FinalHEnv .anon} {ceilLim : Nat} {r : Role}
    (hf : ctx.hasAt ceilLim (.role r) = false) {slot : UInt32} {hci : HConstInfo .anon}
    (hs : ctx.findSlot? (.role r) = some (slot, hci)) : Nat.ble slot.toNat ceilLim = false := by
  unfold Ix.Kernel.FinalHEnv.hasAt at hf
  unfold Ix.Kernel.FinalHEnv.findSlot? at hs
  dsimp only at hf hs; rw [hs] at hf; exact hf

/-- Semantic invariant for worker-local `envMemo` entries. -/
@[expose] def EnvMemoPred (ce : ConIxEnv) (e : HExpr .anon) (tag : UInt64) (id : ExprId) : Prop :=
  let lps := cfkUnpackLpsTag tag
  e.toExpr.allLevelParamsDefined lps = true ∧
  NoLetE e.toExpr ∧
  ExprNoEmptyKeys e.toExpr ∧
  ExprDenotes (ConIxArena.ofEnv ce 64 64) id (cfkRenExpr lps e.toExpr)

theorem envMemoPred_of_ext {ce₁ ce₂ : ConIxEnv} (hext : ConIxEnvExt ce₁ ce₂)
    (hclean : ConIxEnvKeysClean ce₁) {e : HExpr .anon} {tag : UInt64} {id : ExprId}
    (hp : EnvMemoPred ce₁ e tag id) : EnvMemoPred ce₂ e tag id :=
  ⟨hp.1, hp.2.1, hp.2.2.1,
   exprDenotes_of_envExt_noEmptyKeys (a₁ := ConIxArena.ofEnv ce₁ 64 64) (a₂ := ConIxArena.ofEnv ce₂ 64 64)
     (by simpa [env_ofEnv] using hext) (by simpa [env_ofEnv] using hclean) rfl rfl
     hp.2.2.2 (cfkRenExpr_noEmptyKeys _ _ hp.2.2.1)⟩

/-- Static `ctx` guarantee for every installed `ProjTableSoA` entry (`ti ∈ [1, size)`):
its `ctorCid` resolves to a `.ctorInfo` in `ctx` with matching `numLvls`. -/
@[expose] def ProjCtorSpec (ctx : FinalHEnv .anon) (ce : ConIxEnv) : Prop :=
  ∀ ti : Nat, 1 ≤ ti → ti < ce.projTbls.structCid.size →
    let cc := (ce.projTbls.ctorCid.getD ti 0) ||| 0
    let nl := (ce.projTbls.numLvls.getD ti 0) ||| 0
    ∃ (slotC : UInt32) (cvC : Ix.Kernel.HConstantVal .anon) (nP nF : Nat)
      (indO : Option (Key .anon)) (slO : Bool),
      ctx.findSlot? (ce.keyOfCid cc) = some (slotC, .ctorInfo cvC nP nF indO slO) ∧
      ¬ isConIxEmptyKey (ce.keyOfCid cc) ∧
      cvC.levelParams.length = nl.toNat

/-- Static `ctx` + `envAt` guarantee for every installed plain `RecRuleSoA` entry
(independent of whether `ctorCid` is yet installed, cleanly supporting mutual recursion!). -/
@[expose] def RecRuleEntrySpec (ctx : FinalHEnv .anon) (envAt : UInt32 → Env .anon) (ce : ConIxEnv) : Prop :=
  ∀ {recCid : ConstId} {ri : Nat},
    cmetaKind (ce.consts.meta0At recCid) = ckindRec →
    let aux0 := ce.consts.aux0At recCid
    let rulesSlice := ce.consts.aux1At recCid
    recRulesStart rulesSlice ≤ ri → ri < recRulesStart rulesSlice + recRulesCount rulesSlice →
    let ctorCid := (ce.recRules.ctorCid.getD ri 0) ||| 0
    let rFlags := (ce.recRules.flags.getD ri 0) ||| 0
    let ctorParams := (ce.recRules.ctorParams.getD ri 0) ||| 0
    let nfields := (ce.recRules.nfields.getD ri 0) ||| 0
    let rhsRaw := (ce.recRules.rhs.getD ri nullHandle) ||| 0
    (rFlags &&& rflagInert) = (0 : UInt32) → (rFlags &&& rflagPlain) ≠ (0 : UInt32) →
    ∃ (cv : ConstantVal .anon) (rules : List (RecRule .anon)) (rl : RecRule .anon)
      (slotC : UInt32) (cvC : Ix.Kernel.HConstantVal .anon) (cnP cnF : Nat)
      (indO : Option (Key .anon)) (slO : Bool) (RecTyRaw RhsRaw : Expr .anon),
      (∀ lim : UInt32, ce.consts.isVisibleAt recCid lim = true →
        (envAt lim).find? (ce.keyOfCid recCid) = some (.recInfo cv (hi16 aux0).toNat (lo16 aux0).toNat rules)) ∧
      cv.levelParams.length = (cmetaNumLvls (ce.consts.meta0At recCid)).toNat ∧
      ctx.findSlot? (ce.keyOfCid ctorCid) = some (slotC, .ctorInfo cvC cnP cnF indO slO) ∧
      ¬ isConIxEmptyKey (ce.keyOfCid ctorCid) ∧
      rules.find? (fun r' => r'.ctor == ce.keyOfCid ctorCid) = some rl ∧
      rl.ctorParams = ctorParams.toNat ∧ rl.nfields = nfields.toNat ∧
      ctorParams.toNat ≤ (lo16 aux0).toNat ∧ (lo16 aux0).toNat ≤ (hi16 aux0).toNat ∧
      ctorParams.toNat + nfields.toNat < 2 ^ 32 ∧ rl.fire = .plain ∧
      ((rFlags &&& rflagParamsBlind) ≠ (0 : UInt32) → rl.paramsBlind = true) ∧
      (cvC.levelParams.length ≤ cv.levelParams.length →
        cv.levelParams.length - cvC.levelParams.length ≤ 1 →
        ∀ (us : List Level), us.length = cv.levelParams.length →
        ∀ (j : Nat) (hj : j < cvC.levelParams.length),
          Level.subst cv.levelParams us (.param cvC.levelParams[j]) =
            us[cv.levelParams.length - cvC.levelParams.length + j]!) ∧
      NoLetE RecTyRaw ∧ ExprNoEmptyKeys RecTyRaw ∧
      ExprDenotes (ConIxArena.ofEnv ce 64 64) (ce.consts.typeIdAt recCid) RecTyRaw ∧
      (∀ us : List Level, us.length = cv.levelParams.length →
        RecTyRaw.instantiateLevelParams (List.range us.length) us =
          cv.type.instantiateLevelParams cv.levelParams us) ∧
      NoLetE RhsRaw ∧ ExprNoEmptyKeys RhsRaw ∧
      ExprDenotes (ConIxArena.ofEnv ce 64 64) rhsRaw RhsRaw ∧
      (∀ us : List Level, us.length = cv.levelParams.length →
        RhsRaw.instantiateLevelParams (List.range us.length) us =
          rl.rhs.instantiateLevelParams cv.levelParams us)

/-- Static `ctx` guarantee for every installed `indCapEta` structure entry
(independent of whether `ctorCid` is yet installed, cleanly supporting mutual recursion!). -/
@[expose] def IndEtaEntrySpec (ctx : FinalHEnv .anon) (ce : ConIxEnv) : Prop :=
  ∀ {sc : ConstId},
    cmetaKind (ce.consts.meta0At sc) = ckindInd →
    (ce.consts.aux0At sc &&& indCapEta) ≠ (0 : UInt32) →
    let ti := (ce.consts.aux1At sc).toNat
    1 ≤ ti ∧ ti < ce.projTbls.structCid.size ∧
    let cc := (ce.projTbls.ctorCid.getD ti 0) ||| 0
    let np := (ce.projTbls.numParams.getD ti 0) ||| 0
    let nf := (ce.projTbls.numFields.getD ti 0) ||| 0
    ∃ (slotI : UInt32) (cvT : Ix.Kernel.HConstantVal .anon) (caps : Ix.Kernel.IndCaps .anon)
      (slotC : UInt32) (cvC : Ix.Kernel.HConstantVal .anon) (indO : Option (Key .anon)) (slO : Bool),
      ctx.findSlot? (ce.keyOfCid sc) = some (slotI, .indInfo cvT caps) ∧
      caps.eta = true ∧
      caps.etaCtor = some (ce.keyOfCid cc) ∧
      caps.etaParams = np.toNat ∧
      caps.etaFields = nf.toNat ∧
      Ix.Kernel.reservedBasisNames.contains (ce.keyOfCid sc) = false ∧
      Ix.Kernel.reservedBasisNames.contains (ce.keyOfCid cc) = false ∧
      ctx.findSlot? (ce.keyOfCid cc) = some (slotC, .ctorInfo cvC np.toNat nf.toNat indO slO) ∧
      cvC.levelParams = cvT.levelParams

/-- Main worker-level invariant for lazy `FinalHEnv .anon → ConIxEnv` mirroring. -/
structure CfkMirrorInv (ctx : FinalHEnv .anon) (envAt : UInt32 → Env .anon)
    (ce : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo) : Prop where
  envInv      : EnvSoAInv ce
  keysClean   : ConIxEnvKeysClean ce
  emptyMeta0  : ConIxEnvEmptyMetaZero ce
  globalInj   : GlobalKeyInj ce
  fastSim     : FastEnvSim ce envAt
  projWF      : ProjTblSoAWF ce.projTbls
  recWF       : RecRuleSoAWF ce.recRules
  projCtorSp  : ProjCtorSpec ctx ce
  recRuleSp   : RecRuleEntrySpec ctx envAt ce
  indEtaSp    : IndEtaEntrySpec ctx ce
  aux1ProjBd  : ∀ c : ConstId, cmetaKind (ce.consts.meta0At c) ≠ ckindEmpty →
    let a1 := ce.consts.aux1At c
    a1 = (0 : UInt32) ∨ a1.toNat < ce.projTbls.structCid.size ∨ 16777216 ≤ a1.toNat
  aux1RecBd   : ∀ c : ConstId, cmetaKind (ce.consts.meta0At c) = ckindRec →
    recRulesStart (ce.consts.aux1At c) + recRulesCount (ce.consts.aux1At c) ≤ ce.recRules.size
  nucGe64     : cidFirstUser.toNat ≤ nuc.toNat
  nucLeMax    : nuc.toNat ≤ 0x10000000
  kmWF        : CfkKeyMapWF km
  kmLenLeNuc  : km.len.toNat ≤ nuc.toNat
  kmNoEmpty   : ∀ k : Key .anon, isConIxEmptyKey k → km.getRaw k = notFound32
  kmSound     : ∀ k : Key .anon, let r := km.getRaw k
    r ≠ notFound32 → r ≠ cfkFailedCid32 →
    ce.keyOfCid r = k ∧ ¬ isConIxEmptyKey k ∧ (cidToRole? r = none → r.toNat < nuc.toNat)
  slotBound   : ∀ c : ConstId, ¬ isConIxEmptyKey (ce.keyOfCid c) → cidToRole? c = none →
    km.getRaw (ce.keyOfCid c) ≠ notFound32
  instBound   : ∀ c : ConstId, cmetaKind (ce.consts.meta0At c) ≠ ckindEmpty →
    km.getRaw (ce.keyOfCid c) = c ∧ ce.consts.typeIdAt c ≠ nullHandle
  unalloc     : ∀ c : ConstId, nuc.toNat ≤ c.toNat →
    cmetaKind (ce.consts.meta0At c) = ckindEmpty ∧ isConIxEmptyKey (ce.keyOfCid c)
  enmInv      : HExprScratchMemoInv enm (EnvMemoPred ce) (1 : UInt32)

/-- Condition under which `cidNatSucc` can NEVER transition `empty → installed` in any
subsequent `cfkMirrorConst` call at `≤ ceilLim` (monotonically preserved by `CfkStepRel`). -/
@[expose] def CfkNatSuccClosed (ctx : FinalHEnv .anon) (ceilLim : Nat)
    (ce : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) : Prop :=
  cmetaKind (ce.consts.meta0At cidNatSucc) ≠ ckindEmpty ∨
  km.getRaw (.role .natSucc) ≠ notFound32 ∨
  ctx.hasAt ceilLim (.role .natSucc) = false ∨
  (∃ hci, ctx.findSlot? (.role .natSucc) = some ((0 : UInt32), hci)) ∨
  268435456 ≤ nuc.toNat

/-- Monotonicity & in-progress-slot preservation relation for mirroring steps. -/
structure CfkStepRel (ctx : FinalHEnv .anon) (ceilLim : Nat)
    (ce : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId)
    (ce' : ConIxEnv) (km' : CfkKeyMap) (nuc' : ConstId) : Prop where
  envExt       : ConIxEnvExt ce ce'
  nucLe        : nuc.toNat ≤ nuc'.toNat
  kmMono       : ∀ k : Key .anon, km.getRaw k ≠ notFound32 → km'.getRaw k = km.getRaw k
  inProg       : ∀ c : ConstId, cmetaKind (ce.consts.meta0At c) = ckindEmpty →
    km.getRaw (ce.keyOfCid c) ≠ notFound32 → cmetaKind (ce'.consts.meta0At c) = ckindEmpty
  natSuccNoNew :
    CfkNatSuccClosed ctx ceilLim ce km nuc →
    ∀ lim : UInt32, ce'.consts.isVisibleAt cidNatSucc lim = ce.consts.isVisibleAt cidNatSucc lim

theorem CfkStepRel.mono_ceilLim {ctx : FinalHEnv .anon} {lim₁ lim₂ : Nat}
    {ce₁ ce₂ : ConIxEnv} {km₁ km₂ : CfkKeyMap} {nuc₁ nuc₂ : ConstId}
    (hle : lim₁ ≤ lim₂) (h : CfkStepRel ctx lim₁ ce₁ km₁ nuc₁ ce₂ km₂ nuc₂) :
    CfkStepRel ctx lim₂ ce₁ km₁ nuc₁ ce₂ km₂ nuc₂ :=
  { h with
    natSuccNoNew := fun hns lim => h.natSuccNoNew (by
      rcases hns with h1 | h2 | h3 | h4 | h5
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right; left
        unfold Ix.Kernel.FinalHEnv.hasAt at h3 ⊢; dsimp only at h3 ⊢
        cases hfs : ctx.roles.getD Ix.Kernel.Role.natSucc.toIdx none with
        | none => rfl
        | some p =>
          rw [hfs] at h3; dsimp only at h3 ⊢
          cases hb : Nat.ble p.1.toNat lim₁ with
          | false => rfl
          | true =>
            have hle1 := Nat.le_of_ble_eq_true hb
            rw [Nat.ble_eq_true_of_le (Nat.le_trans hle1 hle)] at h3; exact Bool.noConfusion h3
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))) lim }

theorem CfkStepRel.preserves_natSuccClosed {ctx : FinalHEnv .anon} {ceilLim : Nat}
    {ce₁ ce₂ : ConIxEnv} {km₁ km₂ : CfkKeyMap} {nuc₁ nuc₂ : ConstId}
    (h12 : CfkStepRel ctx ceilLim ce₁ km₁ nuc₁ ce₂ km₂ nuc₂)
    (hns : CfkNatSuccClosed ctx ceilLim ce₁ km₁ nuc₁) :
    CfkNatSuccClosed ctx ceilLim ce₂ km₂ nuc₂ := by
  rcases hns with h1 | h2 | h3 | h4 | h5
  · left
    have hlt : cidNatSucc.toNat < ce₁.consts.size := by
      apply Classical.byContradiction; intro hge
      have : ce₁.consts.meta0At cidNatSucc = 0 := by unfold ConstSoA.meta0At; simp [Array.getD, ConstSoA.size] at hge ⊢; omega
      rw [this] at h1; exact h1 rfl
    rw [(h12.envExt.constsAgree cidNatSucc hlt h1).1]; exact h1
  · right; left; rw [h12.kmMono (.role .natSucc) h2]; exact h2
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.le_trans h5 h12.nucLe))))

theorem CfkStepRel.refl (ctx : FinalHEnv .anon) (ceilLim : Nat) (ce : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) :
    CfkStepRel ctx ceilLim ce km nuc ce km nuc :=
  ⟨ConIxEnvExt.refl ce, Nat.le_refl _, fun _ _ => rfl, fun _ h _ => h, fun _ _ => rfl⟩

theorem CfkStepRel.trans {ctx : FinalHEnv .anon} {ceilLim : Nat}
    {ce₁ ce₂ ce₃ : ConIxEnv} {km₁ km₂ km₃ : CfkKeyMap} {nuc₁ nuc₂ nuc₃ : ConstId}
    (hnoE₁ : ∀ k, isConIxEmptyKey k → km₁.getRaw k = notFound32)
    (h12 : CfkStepRel ctx ceilLim ce₁ km₁ nuc₁ ce₂ km₂ nuc₂)
    (h23 : CfkStepRel ctx ceilLim ce₂ km₂ nuc₂ ce₃ km₃ nuc₃) :
    CfkStepRel ctx ceilLim ce₁ km₁ nuc₁ ce₃ km₃ nuc₃ := by
  refine ⟨h12.envExt.trans h23.envExt, Nat.le_trans h12.nucLe h23.nucLe,
          fun k hne => (h23.kmMono k (by rw [h12.kmMono k hne]; exact hne)).trans (h12.kmMono k hne),
          fun c he hne => ?_, fun hns lim => ?_⟩
  · have hneKey : ¬ isConIxEmptyKey (ce₁.keyOfCid c) := fun hem => hne (hnoE₁ _ hem)
    have hk2 : ce₂.keyOfCid c = ce₁.keyOfCid c := h12.envExt.keysAgree c hneKey
    exact h23.inProg c (h12.inProg c he hne) (by rw [hk2, h12.kmMono _ hne]; exact hne)
  · exact (h23.natSuccNoNew (h12.preserves_natSuccClosed hns) lim).trans (h12.natSuccNoNew hns lim)

/-! ### `EnvSoAInv` / `ExprDenotes` Transport for Level-Extension + Non-Expr Mutations -/

theorem lvlDenotes_of_extLvls {ce₁ ce₂ : ConIxEnv}
    (hlvLe : ce₁.levels.info.size ≤ ce₂.levels.info.size)
    (hlvAg : ∀ i, i < ce₁.levels.info.size →
      ce₂.levels.infoAt i = ce₁.levels.infoAt i ∧
      ce₂.levels.arg0At i = ce₁.levels.arg0At i ∧
      ce₂.levels.arg1At i = ce₁.levels.arg1At i)
    {u : LevelId} {L : Level} (hd : LvlDenotes (ConIxArena.ofEnv ce₁ 64 64) u L) :
    LvlDenotes (ConIxArena.ofEnv ce₂ 64 64) u L := by
  induction hd with
  | @zero u hl ht =>
    have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hl
    have hag := hlvAg u.toNat hlt
    exact .zero ((ofEnv_liveLvl_iff 64 64 u).mpr ⟨hns, by omega⟩)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢
          simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at ht ⊢; rw [hag.1]; exact ht)
  | @succ u x Lx hl ht ha0 _ ih =>
    have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hl
    have hag := hlvAg u.toNat hlt
    exact .succ ((ofEnv_liveLvl_iff 64 64 u).mpr ⟨hns, by omega⟩)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢
          simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at ht ⊢; rw [hag.1]; exact ht)
      (by unfold ConIxArena.lvlArg0 at ha0 ⊢
          simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at ha0 ⊢; rw [hag.2.1]; exact ha0) ih
  | @max u x y Lx Ly hl ht ha0 ha1 _ _ ihx ihy =>
    have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hl
    have hag := hlvAg u.toNat hlt
    exact .max ((ofEnv_liveLvl_iff 64 64 u).mpr ⟨hns, by omega⟩)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢
          simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at ht ⊢; rw [hag.1]; exact ht)
      (by unfold ConIxArena.lvlArg0 at ha0 ⊢
          simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at ha0 ⊢; rw [hag.2.1]; exact ha0)
      (by unfold ConIxArena.lvlArg1 at ha1 ⊢
          simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at ha1 ⊢; rw [hag.2.2]; exact ha1) ihx ihy
  | @imax u x y Lx Ly hl ht ha0 ha1 _ _ ihx ihy =>
    have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hl
    have hag := hlvAg u.toNat hlt
    exact .imax ((ofEnv_liveLvl_iff 64 64 u).mpr ⟨hns, by omega⟩)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢
          simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at ht ⊢; rw [hag.1]; exact ht)
      (by unfold ConIxArena.lvlArg0 at ha0 ⊢
          simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at ha0 ⊢; rw [hag.2.1]; exact ha0)
      (by unfold ConIxArena.lvlArg1 at ha1 ⊢
          simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at ha1 ⊢; rw [hag.2.2]; exact ha1) ihx ihy
  | @param u p hl ht ha0 =>
    have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hl
    have hag := hlvAg u.toNat hlt
    exact .param ((ofEnv_liveLvl_iff 64 64 u).mpr ⟨hns, by omega⟩)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢
          simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at ht ⊢; rw [hag.1]; exact ht)
      (by unfold ConIxArena.lvlArg0 at ha0 ⊢
          simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at ha0 ⊢; rw [hag.2.1]; exact ha0)

theorem exprDenotes_of_extLvls_sameExprsKeys {ce₁ ce₂ : ConIxEnv}
    (hlvLe : ce₁.levels.info.size ≤ ce₂.levels.info.size)
    (hlvAg : ∀ i, i < ce₁.levels.info.size →
      ce₂.levels.infoAt i = ce₁.levels.infoAt i ∧
      ce₂.levels.arg0At i = ce₁.levels.arg0At i ∧
      ce₂.levels.arg1At i = ce₁.levels.arg1At i)
    (hex : ce₂.exprs = ce₁.exprs) (hkeyEq : ∀ c : ConstId, ce₂.keyOfCid c = ce₁.keyOfCid c)
    {e : ExprId} {E : Expr .anon} (hd : ExprDenotes (ConIxArena.ofEnv ce₁ 64 64) e E) :
    ExprDenotes (ConIxArena.ofEnv ce₂ 64 64) e E := by
  have hreal : ∀ x, RealExprHandle (ConIxArena.ofEnv ce₁ 64 64) x → RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) x :=
    fun x h => by
      have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 x).mp h
      exact (ofEnv_realExpr_iff 64 64 x).mpr ⟨hns, h1, hex ▸ h2⟩
  induction hd with
  | @bvar e idx hr ht ha0 =>
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    exact .bvar (hreal e hr)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha0 ⊢; exact ha0)
  | @fvar e fid ty Ty hr ht ha0 ha1 _ ih =>
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    exact .fvar (hreal e hr)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha1 ⊢; exact ha1) ih
  | @sort e u L hr ht ha0 hu =>
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    exact .sort (hreal e hr)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha0 ⊢; exact ha0)
      (lvlDenotes_of_extLvls hlvLe hlvAg hu)
  | @const0 e cid hr ht ha0 =>
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    rw [show (ConIxArena.ofEnv ce₁ 64 64).env.keyOfCid cid = (ConIxArena.ofEnv ce₂ 64 64).env.keyOfCid cid by
      rw [env_ofEnv, env_ofEnv, hkeyEq]]
    exact .const0 (hreal e hr)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha0 ⊢; exact ha0)
  | @const1 e cid u L hr ht ha0 ha1 hu =>
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    rw [show (ConIxArena.ofEnv ce₁ 64 64).env.keyOfCid cid = (ConIxArena.ofEnv ce₂ 64 64).env.keyOfCid cid by
      rw [env_ofEnv, env_ofEnv, hkeyEq]]
    exact .const1 (hreal e hr)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha1 ⊢; exact ha1)
      (lvlDenotes_of_extLvls hlvLe hlvAg hu)
  | @const e cid p us hr ht ha0 ha1 hsl hlen hus =>
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    rw [show (ConIxArena.ofEnv ce₁ 64 64).env.keyOfCid cid = (ConIxArena.ofEnv ce₂ 64 64).env.keyOfCid cid by
      rw [env_ofEnv, env_ofEnv, hkeyEq]]
    refine .const (hreal e hr)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha1 ⊢; exact ha1)
      (by unfold LiveLvlSlice at hsl ⊢; dsimp only at hsl ⊢
          cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
          | true =>
            simp only [hb, ↓reduceIte] at hsl ⊢
            exact hsl
          | false => simp only [hb, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at hsl ⊢; exact hsl)
      hlen (fun i hi => ?_)
    have hEl : (ConIxArena.ofEnv ce₂ 64 64).lvlSliceElemAt p i = (ConIxArena.ofEnv ce₁ 64 64).lvlSliceElemAt p i := by
      unfold ConIxArena.lvlSliceElemAt
      cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
      | true => simp only [hb, ↓reduceIte]; rfl
      | false => simp only [hb, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex]
    rw [hEl]; exact lvlDenotes_of_extLvls hlvLe hlvAg (hus i hi)
  | @app e f x F X hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    exact .app (hreal e hr)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha1 ⊢; exact ha1) ih1 ih2
  | @lam e d b D B hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    rw [show (ConIxArena.ofEnv ce₁ 64 64).exprPwCode e = (ConIxArena.ofEnv ce₂ 64 64).exprPwCode e by
      unfold ConIxArena.exprPwCode ConIxArena.exprInfo; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex]]
    exact .lam (hreal e hr)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha1 ⊢; exact ha1) ih1 ih2
  | @forallE e d b D B hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    rw [show (ConIxArena.ofEnv ce₁ 64 64).exprPwCode e = (ConIxArena.ofEnv ce₂ 64 64).exprPwCode e by
      unfold ConIxArena.exprPwCode ConIxArena.exprInfo; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex]]
    exact .forallE (hreal e hr)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha1 ⊢; exact ha1) ih1 ih2
  | @letE e ty ex v b Ty V B hr ht ha0 ha1 hexL hx0 hx1 _ _ _ iht ihv ihb =>
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    have hc1 := (ofEnv_scr_counts_m ce₁).1
    have hxs : isScratchHandle ex = false := by
      unfold LiveExtraHandle at hexL; cases hs : isScratchHandle ex with
      | true => simp only [hs, ↓reduceIte, hc1] at hexL; omega | false => rfl
    exact .letE (hreal e hr)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha1 ⊢; exact ha1)
      (by unfold LiveExtraHandle at hexL ⊢; simp only [hxs, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at hexL ⊢; exact hexL)
      (by unfold ConIxArena.extra0At at hx0 ⊢; simp only [hxs, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at hx0 ⊢; exact hx0)
      (by unfold ConIxArena.extra1At at hx1 ⊢; simp only [hxs, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at hx1 ⊢; exact hx1)
      iht ihv ihb
  | @natImm e lo hiN hr ht ha0 ha1 =>
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    exact .natImm (hreal e hr)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha1 ⊢; exact ha1)
  | @natBig e nh hr ht ha0 hnat =>
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    have hc1 := (ofEnv_scr_counts_m ce₁).2.2.1
    have hnsN : isScratchHandle nh = false := by
      unfold LiveNatHandle at hnat; cases hs : isScratchHandle nh with
      | true => simp only [hs, ↓reduceIte, hc1] at hnat; omega | false => rfl
    rw [show (ConIxArena.ofEnv ce₁ 64 64).natPoolAt nh = (ConIxArena.ofEnv ce₂ 64 64).natPoolAt nh by
      unfold ConIxArena.natPoolAt; simp only [hnsN, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex]]
    exact .natBig (hreal e hr)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha0 ⊢; exact ha0)
      (by unfold LiveNatHandle at hnat ⊢; simp only [hnsN, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at hnat ⊢; exact hnat)
  | @strLit e sh len hr ht ha0 ha1 hstr =>
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    have hc1 := (ofEnv_scr_counts_m ce₁).2.2.2
    have hnsS : isScratchHandle sh = false := by
      unfold LiveStrHandle at hstr; cases hs : isScratchHandle sh with
      | true => simp only [hs, ↓reduceIte, hc1] at hstr; omega | false => rfl
    have hSS : (ConIxArena.ofEnv ce₁ 64 64).strLitToString e = (ConIxArena.ofEnv ce₂ 64 64).strLitToString e := by
      unfold ConIxArena.strLitToString; dsimp only
      have ha0' : (ConIxArena.ofEnv ce₂ 64 64).exprArg0 e = sh := by
        unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha0 ⊢; exact ha0
      have ha1' : (ConIxArena.ofEnv ce₂ 64 64).exprArg1 e = len := by
        unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha1 ⊢; exact ha1
      rw [ha0, ha1, ha0', ha1', hnsS]
      have hOff : (ConIxArena.ofEnv ce₂ 64 64).strOffAt sh = (ConIxArena.ofEnv ce₁ 64 64).strOffAt sh := by
        unfold ConIxArena.strOffAt; simp only [hnsS, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex]
      rw [hOff]
      have hloop : ∀ r k acc,
          ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce₁ 64 64) false ((ConIxArena.ofEnv ce₁ 64 64).strOffAt sh).toNat len.toNat r k acc =
          ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce₂ 64 64) false ((ConIxArena.ofEnv ce₁ 64 64).strOffAt sh).toNat len.toNat r k acc := by
        intro r; induction r with
        | zero => intro _ _; rfl
        | succ r ih =>
          intro k acc; unfold ConIxArena.strLitBytesLoop; split; rfl
          have hB : (ConIxArena.ofEnv ce₁ 64 64).strByteAt false (((ConIxArena.ofEnv ce₁ 64 64).strOffAt sh).toNat + k) =
              (ConIxArena.ofEnv ce₂ 64 64).strByteAt false (((ConIxArena.ofEnv ce₁ 64 64).strOffAt sh).toNat + k) := by
            unfold ConIxArena.strByteAt; simp only [Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex]
          rw [hB]; exact ih (k + 1) _
      rw [hloop]
    rw [hSS]
    exact .strLit (hreal e hr)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha1 ⊢; exact ha1)
      (by unfold LiveStrHandle at hstr ⊢
          have hOff : (ConIxArena.ofEnv ce₂ 64 64).strOffAt sh = (ConIxArena.ofEnv ce₁ 64 64).strOffAt sh := by
            unfold ConIxArena.strOffAt; simp only [hnsS, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex]
          simp only [hnsS, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex, hOff] at hstr ⊢; exact hstr)
  | @proj e scid ex fidx sub Sub hr ht ha0 ha1 hexL hx0 hx1 _ ih =>
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    have hc1 := (ofEnv_scr_counts_m ce₁).1
    have hxs : isScratchHandle ex = false := by
      unfold LiveExtraHandle at hexL; cases hs : isScratchHandle ex with
      | true => simp only [hs, ↓reduceIte, hc1] at hexL; omega | false => rfl
    rw [show (ConIxArena.ofEnv ce₁ 64 64).env.keyOfCid scid = (ConIxArena.ofEnv ce₂ 64 64).env.keyOfCid scid by
      rw [env_ofEnv, env_ofEnv, hkeyEq]]
    exact .proj (hreal e hr)
      (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ht ⊢; exact ht)
      (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha0 ⊢; exact ha0)
      (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at ha1 ⊢; exact ha1)
      (by unfold LiveExtraHandle at hexL ⊢; simp only [hxs, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at hexL ⊢; exact hexL)
      (by unfold ConIxArena.extra0At at hx0 ⊢; simp only [hxs, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at hx0 ⊢; exact hx0)
      (by unfold ConIxArena.extra1At at hx1 ⊢; simp only [hxs, Bool.false_eq_true, ↓reduceIte, env_ofEnv, hex] at hx1 ⊢; exact hx1) ih

theorem envSoAInv_of_same_lvls_exprs_keys {ce₁ ce₂ : ConIxEnv}
    (hce₁ : EnvSoAInv ce₁) (hlv : ce₂.levels = ce₁.levels) (hex : ce₂.exprs = ce₁.exprs)
    (hks : ce₂.constKeys = ce₁.constKeys) (hm0 : ce₂.consts.meta0 = ce₁.consts.meta0)
    (hcswf : ce₂.consts.wellFormed) :
    EnvSoAInv ce₂ := by
  have hwf2 : ce₂.wellFormed :=
    ⟨hlv ▸ hce₁.wf.1, hlv ▸ hce₁.wf.2.1, hlv ▸ hce₁.wf.2.2.1, hlv ▸ hce₁.wf.2.2.2.1,
     hex ▸ hce₁.wf.2.2.2.2.1, hex ▸ hce₁.wf.2.2.2.2.2.1, hex ▸ hce₁.wf.2.2.2.2.2.2.1, hcswf⟩
  have hscrL : (ConIxArena.ofEnv ce₂ 64 64).scratchLvls = (ConIxArena.ofEnv ce₁ 64 64).scratchLvls := rfl
  have hscrE : (ConIxArena.ofEnv ce₂ 64 64).scratchExprs = (ConIxArena.ofEnv ce₁ 64 64).scratchExprs := rfl
  have hliveL : ∀ u, LiveLvlHandle (ConIxArena.ofEnv ce₂ 64 64) u ↔ LiveLvlHandle (ConIxArena.ofEnv ce₁ 64 64) u := by
    intro u; unfold LiveLvlHandle; simp only [env_ofEnv, hscrL, hlv]
  have hrealE : ∀ e, RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) e ↔ RealExprHandle (ConIxArena.ofEnv ce₁ 64 64) e := by
    intro e; unfold RealExprHandle; simp only [env_ofEnv, hscrE, hex]
  have hlInvEq : ∀ u, (ConIxArena.ofEnv ce₂ 64 64).lvlInfo u = (ConIxArena.ofEnv ce₁ 64 64).lvlInfo u ∧
      (ConIxArena.ofEnv ce₂ 64 64).lvlArg0 u = (ConIxArena.ofEnv ce₁ 64 64).lvlArg0 u ∧
      (ConIxArena.ofEnv ce₂ 64 64).lvlArg1 u = (ConIxArena.ofEnv ce₁ 64 64).lvlArg1 u := by
    intro u; unfold ConIxArena.lvlInfo ConIxArena.lvlArg0 ConIxArena.lvlArg1
    simp only [env_ofEnv, hscrL, hlv, and_self]
  have heInfoEq : ∀ e, (ConIxArena.ofEnv ce₂ 64 64).exprInfo e = (ConIxArena.ofEnv ce₁ 64 64).exprInfo e ∧
      (ConIxArena.ofEnv ce₂ 64 64).exprArg0 e = (ConIxArena.ofEnv ce₁ 64 64).exprArg0 e ∧
      (ConIxArena.ofEnv ce₂ 64 64).exprArg1 e = (ConIxArena.ofEnv ce₁ 64 64).exprArg1 e ∧
      (ConIxArena.ofEnv ce₂ 64 64).exprMaskLo e = (ConIxArena.ofEnv ce₁ 64 64).exprMaskLo e ∧
      (ConIxArena.ofEnv ce₂ 64 64).exprMaskHi e = (ConIxArena.ofEnv ce₁ 64 64).exprMaskHi e := by
    intro e; unfold ConIxArena.exprInfo ConIxArena.exprArg0 ConIxArena.exprArg1 ConIxArena.exprMaskLo ConIxArena.exprMaskHi
    simp only [env_ofEnv, hscrE, hex, and_self]
  have hpfEq : ∀ E : Expr .anon, ProofFastSpec ce₁ E → ProofFastSpec ce₂ E := by
    intro E hp
    rcases hp with hsort | ⟨cid, us, hfn, hlt, hpf, hus⟩ | ⟨fid, dom, hfn, hts⟩
    · exact Or.inl hsort
    · right; left
      refine ⟨cid, us, by unfold ConIxEnv.keyOfCid; rw [hks]; exact hfn,
              by unfold ConstSoA.size; rw [hm0]; exact hlt,
              by unfold ConstSoA.meta0At; rw [hm0]; exact hpf,
              by unfold ConstSoA.meta0At; rw [hm0]; exact hus⟩
    · right; right
      refine ⟨fid, dom, hfn, ?_⟩
      rcases hts with ⟨d, b, hEq⟩ | ⟨dcid, dus, hfnD, hltD, hpfD, harD, hnaD, hdusD⟩
      · exact Or.inl ⟨d, b, hEq⟩
      · exact Or.inr ⟨dcid, dus, by unfold ConIxEnv.keyOfCid; rw [hks]; exact hfnD,
          by unfold ConstSoA.size; rw [hm0]; exact hltD,
          by unfold ConstSoA.meta0At; rw [hm0]; exact hpfD,
          by unfold ConstSoA.meta0At; rw [hm0]; exact harD,
          by unfold ConstSoA.meta0At; rw [hm0]; exact hnaD,
          by unfold ConstSoA.meta0At; rw [hm0]; exact hdusD⟩
  refine ⟨hwf2, hlv ▸ hce₁.lvlsMax, hex ▸ hce₁.pagesInv, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hcl := hce₁.lvlClosed u ((hliveL u).mp hu)
    have ag := hlInvEq u
    refine ⟨fun h => (hliveL _).mpr (by rw [ag.2.1]; exact hcl.1 (by unfold ConIxArena.lvlTag at h ⊢; rw [← ag.1]; exact h)),
            fun h => let ⟨c0, c1⟩ := hcl.2 (by unfold ConIxArena.lvlTag at h ⊢; rw [← ag.1]; exact h)
              ⟨(hliveL _).mpr (by rw [ag.2.1]; exact c0), (hliveL _).mpr (by rw [ag.2.2]; exact c1)⟩⟩
  · intro u L hd
    have hL1 : LvlDenotes (ConIxArena.ofEnv ce₁ 64 64) u L :=
      lvlDenotes_of_extLvls (hlv ▸ Nat.le_refl _) (fun _ _ => by rw [hlv]; exact ⟨rfl, rfl, rfl⟩) hd
    have hf := hce₁.lvlFlags hL1
    unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlIsNeverZero ConIxArena.lvlHasParam ConIxArena.lvlFlags at hf ⊢
    rw [(hlInvEq u).1]; exact hf
  · intro e hr
    have hcl := hce₁.exprClosed e ((hrealE e).mp hr)
    have ag := heInfoEq e
    have ht : (ConIxArena.ofEnv ce₂ 64 64).exprTag e = (ConIxArena.ofEnv ce₁ 64 64).exprTag e := by
      unfold ConIxArena.exprTag; rw [ag.1]
    rw [ht, ag.2.1, ag.2.2.1]
    refine ⟨fun h => (hrealE _).mpr (hcl.1 h), fun h => (hliveL _).mpr (hcl.2.1 h),
            fun h => (hliveL _).mpr (hcl.2.2.1 h), fun h => ?_,
            fun h => let ⟨c0, c1⟩ := hcl.2.2.2.2.1 h; ⟨(hrealE _).mpr c0, (hrealE _).mpr c1⟩,
            fun h => ?_,
            fun h => by have h0 := hcl.2.2.2.2.2.2.1 h; unfold LiveNatHandle at h0 ⊢; simpa only [env_ofEnv, hscrE, hex] using h0,
            fun h => by have h0 := hcl.2.2.2.2.2.2.2.1 h; unfold LiveStrHandle ConIxArena.strOffAt at h0 ⊢; simpa only [env_ofEnv, hscrE, hex] using h0,
            fun h => ?_⟩
    · obtain ⟨hsl, hel⟩ := hcl.2.2.2.1 h
      refine ⟨by unfold LiveLvlSlice at hsl ⊢; simpa only [env_ofEnv, hscrE, hex] using hsl,
              fun i hi => (hliveL _).mpr (by
                have hEl : (ConIxArena.ofEnv ce₂ 64 64).lvlSliceElemAt ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) i =
                    (ConIxArena.ofEnv ce₁ 64 64).lvlSliceElemAt ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) i := by
                  unfold ConIxArena.lvlSliceElemAt; simp only [env_ofEnv, hscrE, hex]
                rw [hEl]; exact hel i hi)⟩
    · obtain ⟨c0, cx, cx0, cx1⟩ := hcl.2.2.2.2.2.1 h
      have hx0 : (ConIxArena.ofEnv ce₂ 64 64).extra0At ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) =
          (ConIxArena.ofEnv ce₁ 64 64).extra0At ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) := by
        unfold ConIxArena.extra0At; simp only [env_ofEnv, hscrE, hex]
      have hx1 : (ConIxArena.ofEnv ce₂ 64 64).extra1At ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) =
          (ConIxArena.ofEnv ce₁ 64 64).extra1At ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) := by
        unfold ConIxArena.extra1At; simp only [env_ofEnv, hscrE, hex]
      exact ⟨(hrealE _).mpr c0, by unfold LiveExtraHandle at cx ⊢; simpa only [env_ofEnv, hscrE, hex] using cx,
             by rw [hx0]; exact (hrealE _).mpr cx0, by rw [hx1]; exact (hrealE _).mpr cx1⟩
    · obtain ⟨cx, cx1⟩ := hcl.2.2.2.2.2.2.2.2 h
      have hx1 : (ConIxArena.ofEnv ce₂ 64 64).extra1At ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) =
          (ConIxArena.ofEnv ce₁ 64 64).extra1At ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) := by
        unfold ConIxArena.extra1At; simp only [env_ofEnv, hscrE, hex]
      exact ⟨by unfold LiveExtraHandle at cx ⊢; simpa only [env_ofEnv, hscrE, hex] using cx,
             by rw [hx1]; exact (hrealE _).mpr cx1⟩
  · intro e E hd
    have hd1 : ExprDenotes (ConIxArena.ofEnv ce₁ 64 64) e E :=
      exprDenotes_of_extLvls_sameExprsKeys (hlv ▸ Nat.le_refl _)
        (fun _ _ => by rw [hlv]; exact ⟨rfl, rfl, rfl⟩) hex.symm (fun c => by unfold ConIxEnv.keyOfCid; rw [hks]) hd
    have hm := hce₁.metaOk hd1
    have ag := heInfoEq e
    refine ⟨fun k hk => by rw [ag.2.2.2.1, ag.2.2.2.2]; exact hm.mask k hk,
            fun hb => by unfold ConIxArena.exprBVarBound at hb ⊢; rw [ag.1] at hb ⊢; exact hm.bvb hb,
            fun hfv => hm.noFVar (by unfold ConIxArena.exprHasFVar at hfv ⊢; rw [← ag.1]; exact hfv),
            fun hlp => hm.noLP (by unfold ConIxArena.exprHasLP at hlp ⊢; rw [← ag.1]; exact hlp),
            fun hpf => by
              rw [env_ofEnv]
              have hpf1 : (ConIxArena.ofEnv ce₁ 64 64).exprIsProofFast e = true := by
                unfold ConIxArena.exprIsProofFast at hpf ⊢; rw [← ag.1]; exact hpf
              exact hpfEq E (by simpa [env_ofEnv] using hm.proofFast hpf1)⟩

private theorem transport_envDenotes {ce₁ ce₂ : ConIxEnv} {E : Expr .anon} {e : ExprId}
    (hce₁ : EnvSoAInv ce₁) (hext : ConIxEnvExt ce₁ ce₂) (hclean₁ : ConIxEnvKeysClean ce₁)
    (hneE : ExprNoEmptyKeys E)
    (hden : ∀ a : ConIxArena, a.env = ce₁ → ArenaInv a → ExprDenotes a e E) :
    ∀ a : ConIxArena, a.env = ce₂ → ArenaInv a → ExprDenotes a e E := by
  intro a ha _
  have h1 := hden (ConIxArena.ofEnv ce₁ 64 64) (env_ofEnv _ _ _) (ConIxArena.ofEnv_arenaInv hce₁ (by decide) (by decide))
  have h2 := exprDenotes_of_envExt_noEmptyKeys (a₁ := ConIxArena.ofEnv ce₁ 64 64) (a₂ := ConIxArena.ofEnv ce₂ 64 64)
    (by simpa [env_ofEnv] using hext) (by simpa [env_ofEnv] using hclean₁) rfl rfl h1 hneE
  exact exprDenotes_ofEnv_to_arena ha h2

private theorem transport_lvlDenotes {ce₁ ce₂ : ConIxEnv} {u : LevelId} {L : Level}
    (hext : ConIxEnvExt ce₁ ce₂)
    (hden : LvlDenotes (ConIxArena.ofEnv ce₁ 64 64) u L) :
    ∀ a : ConIxArena, a.env = ce₂ → LvlDenotes a u L := fun _ ha =>
  lvlDenotes_ofEnv_to_arena ha (lvlDenotes_of_extLvls hext.lvlsLe hext.lvlsAgree hden)

private theorem lvlIsAlwaysZero_of_ext {ce₁ ce₂ : ConIxEnv} (hext : ConIxEnvExt ce₁ ce₂)
    {u : LevelId} (hz : (ConIxArena.ofEnv ce₁ 64 64).lvlIsAlwaysZero u = true) :
    ∀ a : ConIxArena, a.env = ce₂ → a.lvlIsAlwaysZero u = true := by
  intro a ha
  unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlFlags ConIxArena.lvlInfo at hz ⊢
  cases hns : isScratchHandle u with
  | true =>
    simp only [hns, ↓reduceIte] at hz
    exfalso
    unfold ScratchLevelSoA.infoAt at hz
    by_cases hlt : scratchIndex u < (ConIxArena.ofEnv ce₁ 64 64).scratchLvls.info.size
    · have hlt64 : scratchIndex u < 64 := by
        unfold ConIxArena.ofEnv ScratchLevelSoA.empty at hlt; dsimp only at hlt; rw [mkFill32_size] at hlt; exact hlt
      have hg : ((mkFill32 64 0).getD (scratchIndex u) 0) ||| 0 = (0 : UInt32) := by
        rw [array_getD_eq_getElem! _ _ _ (by rw [mkFill32_size]; exact hlt64), mkFill32_getElem! 0 hlt64]; rfl
      rw [show (ConIxArena.ofEnv ce₁ 64 64).scratchLvls.info = mkFill32 64 0 from rfl, hg] at hz
      exact absurd hz (by decide)
    · have hg : ((ConIxArena.ofEnv ce₁ 64 64).scratchLvls.info.getD (scratchIndex u) 0) ||| 0 = (0 : UInt32) := by
        simp [Array.getD, hlt]
      rw [hg] at hz; exact absurd hz (by decide)
  | false =>
    simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, ha] at hz ⊢
    have hlt : u.toNat < ce₁.levels.info.size := by
      apply Classical.byContradiction; intro hge
      have hg : ce₁.levels.infoAt u.toNat = 0 := by unfold EnvLevelSoA.infoAt; simp [Array.getD, hge]
      rw [hg] at hz; exact absurd hz (by decide)
    rw [(hext.lvlsAgree u.toNat hlt).1]; exact hz

def exprPiSortArity : Expr .anon → Nat → Option Nat
  | .forallE _ bd _, acc => exprPiSortArity bd (acc + 1)
  | .sort _, acc => some acc
  | _, _ => none

private theorem cfkPiSortArity_eq_expr : ∀ (e : HExpr .anon) (acc : Nat),
    cfkPiSortArity e acc = exprPiSortArity e.toExpr acc
  | .forallE _ _ _ bd _, acc => cfkPiSortArity_eq_expr bd (acc + 1)
  | .sort _ _ _, _ => rfl
  | .bvar _ _ _, _ | .fvar _ _ _ _, _ | .const _ _ _ _, _ | .app _ _ _ _, _
  | .lam _ _ _ _ _, _ | .letE _ _ _ _ _ _, _ | .lit _ _ _, _ | .proj _ _ _ _ _, _ => rfl

private theorem exprPiSortArity_instLevels (ps : List LevelParam) (us : List Level) :
    ∀ (e : Expr .anon) (acc : Nat),
      exprPiSortArity (e.instantiateLevelParams ps us) acc = exprPiSortArity e acc
  | .forallE _ bd _, acc => exprPiSortArity_instLevels ps us bd (acc + 1)
  | .sort _, _ | .bvar _, _ | .fvar _ _, _ | .const _ _, _ | .app _ _, _
  | .lam _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

private theorem exprPiSortArity_inst1 (v : Expr .anon) :
    ∀ (e : Expr .anon) (d acc n : Nat),
      exprPiSortArity e acc = some n →
      exprPiSortArity (e.instantiate1 v d) acc = some n
  | .forallE _ bd _, d, acc, n, h => exprPiSortArity_inst1 v bd (d + 1) (acc + 1) n h
  | .sort _, _, _, _, h => h
  | .bvar _, _, _, _, h | .fvar _ _, _, _, _, h | .const _ _, _, _, _, h | .app _ _, _, _, _, h
  | .lam _ _ _, _, _, _, h | .letE _ _ _ _, _, _, _, h | .lit _, _, _, _, h | .proj _ _ _, _, _, _, h =>
    nomatch h

private theorem exprPiSortArity_piResidual :
    ∀ (args : List (Expr .anon)) (e : Expr .anon) (acc n : Nat) (u : Level),
      exprPiSortArity e acc = some n →
      piResidual e args = some (.sort u) →
      acc + args.length = n
  | [], e, acc, n, _, har, hpr => by
    cases e with
    | sort _ => simp only [exprPiSortArity, Option.some.injEq] at har; simp [har]
    | forallE _ _ _ => simp [piResidual] at hpr
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [exprPiSortArity] at har
  | a :: as, e, acc, n, u, har, hpr => by
    cases e with
    | forallE _ bd _ =>
      simp only [piResidual] at hpr
      have har' := exprPiSortArity_inst1 a bd 0 (acc + 1) n har
      have hih := exprPiSortArity_piResidual as (bd.instantiate1 a) (acc + 1) n u har' hpr
      simp only [List.length_cons]; omega
    | sort _ => simp [piResidual] at hpr
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [exprPiSortArity] at har

private theorem cfkPiSortArity_spec {e : HExpr .anon} {n : Nat}
    (h : cfkPiSortArity e 0 = some n)
    (ps : List LevelParam) (us : List Level) (args : List (Expr .anon)) (u : Level)
    (hpr : piResidual (e.toExpr.instantiateLevelParams ps us) args = some (.sort u)) :
    args.length = n := by
  rw [cfkPiSortArity_eq_expr] at h
  have har : exprPiSortArity (e.toExpr.instantiateLevelParams ps us) 0 = some n := by
    rw [exprPiSortArity_instLevels]; exact h
  have := exprPiSortArity_piResidual args _ 0 n u har hpr
  omega

theorem fastEnvSim_of_ext_sameConsts {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ce₁ ce₂ : ConIxEnv} (hctx : CfkCtxSpec ctx envAt)
    (hce₁ : EnvSoAInv ce₁) (hclean₁ : ConIxEnvKeysClean ce₁)
    (hsim₁ : FastEnvSim ce₁ envAt)
    (hpwf₁ : ProjTblSoAWF ce₁.projTbls) (hpwf₂ : ProjTblSoAWF ce₂.projTbls)
    (haux1P : ∀ c : ConstId, cmetaKind (ce₁.consts.meta0At c) ≠ ckindEmpty →
      let a1 := ce₁.consts.aux1At c
      a1 = (0 : UInt32) ∨ a1.toNat < ce₁.projTbls.structCid.size ∨ 16777216 ≤ a1.toNat)
    (haux1R : ∀ c : ConstId, cmetaKind (ce₁.consts.meta0At c) = ckindRec →
      recRulesStart (ce₁.consts.aux1At c) + recRulesCount (ce₁.consts.aux1At c) ≤ ce₁.recRules.size)
    (hext : ConIxEnvExt ce₁ ce₂) (hcs : ce₂.consts = ce₁.consts)
    (hce₂ : EnvSoAInv ce₂) (hclean₂ : ConIxEnvKeysClean ce₂) (hinj₂ : GlobalKeyInj ce₂) :
    FastEnvSim ce₂ envAt := by
  have hVisKey : ∀ {cid lim}, ce₂.consts.isVisibleAt cid lim = true →
      ce₁.consts.isVisibleAt cid lim = true ∧ cmetaKind (ce₁.consts.meta0At cid) ≠ ckindEmpty ∧
      ce₂.keyOfCid cid = ce₁.keyOfCid cid := by
    intro cid lim hvis
    have hvis1 : ce₁.consts.isVisibleAt cid lim = true := hcs ▸ hvis
    unfold ConstSoA.isVisibleAt at hvis1
    simp only [Bool.and_eq_true] at hvis1
    have hlt : cid.toNat < ce₁.consts.size := (nat_blt_eq_true _ _).mp hvis1.1.1
    have hne : cmetaKind (ce₁.consts.meta0At cid) ≠ ckindEmpty := fun he => by
      have := hvis1.1.2; rw [he] at this; exact absurd this (by decide)
    exact ⟨hcs ▸ hvis, hne, hext.keysAgree cid (hclean₁.instNonEmpty cid hlt hne)⟩
  have hOfEnv1 : ArenaInv (ConIxArena.ofEnv ce₁ 64 64) := ConIxArena.ofEnv_arenaInv hce₁ (by decide) (by decide)
  refine ⟨{
    envMono     := hsim₁.envMono
    storeNoLetE := hsim₁.storeNoLetE
    storeClosed := hsim₁.storeClosed
    pinnedRoles := fun cid r hr => hclean₂.roles cid r hr
    constInfo   := fun {cid lim} hvis htyNe => by
      obtain ⟨hvis1, _, hkEq⟩ := hVisKey hvis
      obtain ⟨ci, TyRaw, hfind, hnt, hnl, hnoL, hden, hinst⟩ := hsim₁.constInfo hvis1 (hcs ▸ htyNe)
      have hneTy := exprNoEmptyKeys_of_inst_eq hinst (storeNoEmpty_find?_ty (hctx.storeNoEmpty lim) hfind)
      refine ⟨ci, TyRaw, hkEq ▸ hfind, hnt, hcs ▸ hnl, hnoL,
              by rw [hcs]; exact transport_envDenotes hce₁ hext hclean₁ hneTy hden, hinst⟩
    defnUnfold  := fun {cid lim} hvis hkd hunf hvalNe => by
      obtain ⟨hvis1, _, hkEq⟩ := hVisKey hvis
      obtain ⟨cv, val, hint, ValRaw, hfind, hnl, hnoL, hden, hinst⟩ :=
        hsim₁.defnUnfold hvis1 (hcs ▸ hkd) (hcs ▸ hunf) (hcs ▸ hvalNe)
      have hneVal := exprNoEmptyKeys_of_inst_eq hinst (storeNoEmpty_find?_defn (hctx.storeNoEmpty lim) hfind)
      refine ⟨cv, val, hint, ValRaw, hkEq ▸ hfind, hcs ▸ hnl, hnoL,
              by rw [hcs]; exact transport_envDenotes hce₁ hext hclean₁ hneVal hden, hinst⟩
    projTable   := fun {structCid fieldIdx lim} hvis htblNe htblLt hfldLt => by
      obtain ⟨hvis1, hneS, hkEq⟩ := hVisKey hvis
      have ha1Eq : ce₂.consts.aux1At structCid = ce₁.consts.aux1At structCid := by rw [hcs]
      have htblLt1 : (ce₁.consts.aux1At structCid).toNat < ce₁.projTbls.structCid.size := by
        have hlt24 : (ce₁.consts.aux1At structCid).toNat < 16777216 := by
          have := hpwf₂.2.1; rw [← ha1Eq]; omega
        rcases haux1P structCid hneS with hz | hlt1 | hge24
        · exact absurd (ha1Eq.trans hz) htblNe
        · exact hlt1
        · omega
      have htiPos : 1 ≤ (ce₁.consts.aux1At structCid).toNat := by
        have : (ce₁.consts.aux1At structCid).toNat ≠ 0 := fun h => htblNe (ha1Eq.trans (u32_eq_of_toNat_eq_fs h))
        omega
      have hptAg := hext.projTblsAgree (ce₁.consts.aux1At structCid).toNat htblLt1
      have hnfEq : ((ce₂.projTbls.numFields.getD (ce₂.consts.aux1At structCid).toNat 0) ||| 0) =
          ((ce₁.projTbls.numFields.getD (ce₁.consts.aux1At structCid).toNat 0) ||| 0) := by
        rw [ha1Eq, hptAg.2.2.2.2.1]
      have hfldLt1 : fieldIdx.toNat < ((ce₁.projTbls.numFields.getD (ce₁.consts.aux1At structCid).toNat 0) ||| 0).toNat :=
        hnfEq ▸ hfldLt
      have hbdGd := hpwf₁.2.2.2.2.2.2.2.2.2 (ce₁.consts.aux1At structCid).toNat htiPos htblLt1
      have hbIdxEq : ((ce₂.projTbls.bodyStart.getD (ce₂.consts.aux1At structCid).toNat 0) ||| 0).toNat + fieldIdx.toNat =
          ((ce₁.projTbls.bodyStart.getD (ce₁.consts.aux1At structCid).toNat 0) ||| 0).toNat + fieldIdx.toNat := by
        rw [ha1Eq, hptAg.2.2.2.2.2.2.1]
      have hgIdxEq : ((ce₂.projTbls.guardStart.getD (ce₂.consts.aux1At structCid).toNat 0) ||| 0).toNat + fieldIdx.toNat =
          ((ce₁.projTbls.guardStart.getD (ce₁.consts.aux1At structCid).toNat 0) ||| 0).toNat + fieldIdx.toNat := by
        rw [ha1Eq, hptAg.2.2.2.2.2.2.2]
      have hbodyEq : ce₂.projTbls.bodies.getD (((ce₂.projTbls.bodyStart.getD (ce₂.consts.aux1At structCid).toNat 0) ||| 0).toNat + fieldIdx.toNat) nullHandle =
          ce₁.projTbls.bodies.getD (((ce₁.projTbls.bodyStart.getD (ce₁.consts.aux1At structCid).toNat 0) ||| 0).toNat + fieldIdx.toNat) nullHandle := by
        rw [hbIdxEq]; exact hext.projBodiesAgree _ (by omega)
      have hguardEq : ce₂.projTbls.guards.getD (((ce₂.projTbls.guardStart.getD (ce₂.consts.aux1At structCid).toNat 0) ||| 0).toNat + fieldIdx.toNat) 0 =
          ce₁.projTbls.guards.getD (((ce₁.projTbls.guardStart.getD (ce₁.consts.aux1At structCid).toNat 0) ||| 0).toNat + fieldIdx.toNat) 0 := by
        rw [hgIdxEq]; exact hext.projGuardsAgree _ (by omega)
      obtain ⟨entry, BodyRaw, hfp, hctor, hnp, hnf, hsum, hnl, hguard, hnoL, hbody, hinst⟩ :=
        hsim₁.projTable hvis1 (ha1Eq ▸ htblNe) htblLt1 hfldLt1
      have hpeNE := storeNoEmpty_findProj? (hctx.storeNoEmpty lim) hfp
      have hctorNE : ¬ isConIxEmptyKey (ce₁.keyOfCid ((ce₁.projTbls.ctorCid.getD (ce₁.consts.aux1At structCid).toNat 0) ||| 0)) :=
        hctor ▸ hpeNE.1
      have hneBody := exprNoEmptyKeys_of_inst_eq (fun us hus => hinst us (hus.trans hnl)) hpeNE.2
      obtain ⟨gL, hgL, hgZero⟩ := hguard (ConIxArena.ofEnv ce₁ 64 64) (env_ofEnv _ _ _) hOfEnv1
      refine ⟨entry, BodyRaw, hkEq ▸ hfp,
        by rw [ha1Eq, hptAg.2.1, hext.keysAgree _ hctorNE]; exact hctor,
        by rw [ha1Eq, hptAg.2.2.2.1]; exact hnp,
        by rw [hnfEq]; exact hnf,
        by rw [ha1Eq, hptAg.2.2.2.1, hptAg.2.2.2.2.1]; exact hsum,
        by rw [ha1Eq, hptAg.2.2.1]; exact hnl,
        fun a ha _ => ⟨gL, by rw [hguardEq]; exact transport_lvlDenotes hext hgL a ha, fun hze =>
          let ⟨haz, hle⟩ := hgZero hze
          ⟨by rw [ha1Eq, hptAg.2.2.2.2.2.1]; exact lvlIsAlwaysZero_of_ext hext haz a ha,
           fun us hus => hle us (by rw [ha1Eq, hptAg.2.2.1] at hus; exact hus)⟩⟩,
        hnoL,
        by rw [hbodyEq]; exact transport_envDenotes hce₁ hext hclean₁ hneBody hbody,
        fun us hus => hinst us (by rw [ha1Eq, hptAg.2.2.1] at hus; exact hus)⟩
    projCtorInfo := fun {structCid fieldIdx lim} hvis htblNe htblLt hfldLt hvisC => by
      obtain ⟨hvis1, hneS, _⟩ := hVisKey hvis
      have ha1Eq : ce₂.consts.aux1At structCid = ce₁.consts.aux1At structCid := by rw [hcs]
      have htblLt1 : (ce₁.consts.aux1At structCid).toNat < ce₁.projTbls.structCid.size := by
        have hlt24 : (ce₁.consts.aux1At structCid).toNat < 16777216 := by
          have := hpwf₂.2.1; rw [← ha1Eq]; omega
        rcases haux1P structCid hneS with hz | hlt1 | hge24
        · exact absurd (ha1Eq.trans hz) htblNe
        · exact hlt1
        · omega
      have hptAg := hext.projTblsAgree (ce₁.consts.aux1At structCid).toNat htblLt1
      have hccEq : ((ce₂.projTbls.ctorCid.getD (ce₂.consts.aux1At structCid).toNat 0) ||| 0) =
          ((ce₁.projTbls.ctorCid.getD (ce₁.consts.aux1At structCid).toNat 0) ||| 0) := by
        rw [ha1Eq, hptAg.2.1]
      have hnfEq : ((ce₂.projTbls.numFields.getD (ce₂.consts.aux1At structCid).toNat 0) ||| 0) =
          ((ce₁.projTbls.numFields.getD (ce₁.consts.aux1At structCid).toNat 0) ||| 0) := by
        rw [ha1Eq, hptAg.2.2.2.2.1]
      have hnlEq : ((ce₂.projTbls.numLvls.getD (ce₂.consts.aux1At structCid).toNat 0) ||| 0) =
          ((ce₁.projTbls.numLvls.getD (ce₁.consts.aux1At structCid).toNat 0) ||| 0) := by
        rw [ha1Eq, hptAg.2.2.1]
      obtain ⟨hvisC1, _, hkCEq⟩ := hVisKey (hccEq ▸ hvisC)
      obtain ⟨cvC, nP, nF, CtorTyRaw, hfindC, hnlC, hnoLC, hdenC, hinstC⟩ :=
        hsim₁.projCtorInfo hvis1 (ha1Eq ▸ htblNe) htblLt1 (hnfEq ▸ hfldLt) hvisC1
      have hneCTy := exprNoEmptyKeys_of_inst_eq (fun us hus => hinstC us (hus.trans hnlC)) (storeNoEmpty_find?_ty (hctx.storeNoEmpty lim) hfindC)
      refine ⟨cvC, nP, nF, CtorTyRaw, by rw [hccEq, hkCEq]; exact hfindC,
        by rw [hnlEq]; exact hnlC, hnoLC,
        by rw [hccEq, hcs]; exact transport_envDenotes hce₁ hext hclean₁ hneCTy hdenC,
        fun us hus => hinstC us (by rw [hnlEq] at hus; exact hus)⟩
    recRulePlain := fun {recCid lim ri} hvis hrec hriLo hriHi hvisC hni hpl => by
      obtain ⟨hvis1, _, hkREq⟩ := hVisKey hvis
      have hrec1 : cmetaKind (ce₁.consts.meta0At recCid) = ckindRec := hcs ▸ hrec
      have hriLt1 : ri < ce₁.recRules.size := by
        have := haux1R recCid hrec1; rw [hcs] at hriHi; omega
      have hrrAg := hext.recRulesAgree ri hriLt1
      have hccEq : ((ce₂.recRules.ctorCid.getD ri 0) ||| 0) = ((ce₁.recRules.ctorCid.getD ri 0) ||| 0) := by rw [hrrAg.1]
      have hcpEq : ((ce₂.recRules.ctorParams.getD ri 0) ||| 0) = ((ce₁.recRules.ctorParams.getD ri 0) ||| 0) := by rw [hrrAg.2.1]
      have hnfEq : ((ce₂.recRules.nfields.getD ri 0) ||| 0) = ((ce₁.recRules.nfields.getD ri 0) ||| 0) := by rw [hrrAg.2.2.1]
      have hrhEq : ((ce₂.recRules.rhs.getD ri nullHandle) ||| 0) = ((ce₁.recRules.rhs.getD ri nullHandle) ||| 0) := by rw [hrrAg.2.2.2.1]
      have hflEq : ((ce₂.recRules.flags.getD ri 0) ||| 0) = ((ce₁.recRules.flags.getD ri 0) ||| 0) := by rw [hrrAg.2.2.2.2]
      obtain ⟨hvisC1, _, hkCEq⟩ := hVisKey (hccEq ▸ hvisC)
      obtain ⟨cv, rules, rl, cvj, cnP, cnF, RecTyRaw, CtorTyRaw, RhsRaw,
              hfindR, hnlR, hfindC, hnlC, hrlFind, hcp, hnf, hleP, hleM, hsum, hfire, hpb, hsuf,
              hnoLR, hdenR, hinstR, hnoLC, hdenC, hinstC, hnoLRhs, hdenRhs, hinstRhs⟩ :=
        hsim₁.recRulePlain hvis1 hrec1 (hcs ▸ hriLo) (hcs ▸ hriHi) hvisC1 (hflEq ▸ hni) (hflEq ▸ hpl)
      have hneRTy := exprNoEmptyKeys_of_inst_eq hinstR (storeNoEmpty_find?_ty (hctx.storeNoEmpty lim) hfindR)
      have hneCTy := exprNoEmptyKeys_of_inst_eq hinstC (storeNoEmpty_find?_ty (hctx.storeNoEmpty lim) hfindC)
      have hrlMem : rl ∈ rules := List.mem_of_find?_eq_some hrlFind
      have hneRhs := exprNoEmptyKeys_of_inst_eq hinstRhs (storeNoEmpty_find?_rec (hctx.storeNoEmpty lim) hfindR hrlMem)
      refine ⟨cv, rules, rl, cvj, cnP, cnF, RecTyRaw, CtorTyRaw, RhsRaw,
        by rw [hkREq, hcs]; exact hfindR, hcs ▸ hnlR,
        by rw [hccEq, hkCEq]; exact hfindC, by rw [hccEq, hcs]; exact hnlC,
        by rw [hccEq, hkCEq]; exact hrlFind,
        hcpEq ▸ hcp, hnfEq ▸ hnf, hcpEq ▸ hcs ▸ hleP, hcs ▸ hleM, hcpEq ▸ hnfEq ▸ hsum,
        hfire, fun h => hpb (hflEq ▸ h), hsuf,
        hnoLR, by rw [hcs]; exact transport_envDenotes hce₁ hext hclean₁ hneRTy hdenR, hinstR,
        hnoLC, by rw [hccEq, hcs]; exact transport_envDenotes hce₁ hext hclean₁ hneCTy hdenC, hinstC,
        hnoLRhs, by rw [hrhEq]; exact transport_envDenotes hce₁ hext hclean₁ hneRhs hdenRhs, hinstRhs⟩
    proofFastConst := fun {cid lim us e} hvis hpf hus hnl hfn => by
      obtain ⟨hvis1, _, hkEq⟩ := hVisKey hvis
      exact hsim₁.proofFastConst hvis1 (hcs ▸ hpf) (hcs ▸ hus) hnl (hkEq ▸ hfn)
    typeSortPropConst := fun {dcid lim dus dom} hvis hpf har hnl hfn hna hdus => by
      obtain ⟨hvis1, _, hkEq⟩ := hVisKey hvis
      exact hsim₁.typeSortPropConst hvis1 (hcs ▸ hpf) (hcs ▸ har) hnl (hkEq ▸ hfn) (hcs ▸ hna) (hcs ▸ hdus)
    indEta := fun {sc lim} hvis hkind heta htblNe htblLt hvisC hkindC hnpC hnfC hnfPos => by
      obtain ⟨hvis1, hneS, hkEq⟩ := hVisKey hvis
      have ha1Eq : ce₂.consts.aux1At sc = ce₁.consts.aux1At sc := by rw [hcs]
      have htblLt1 : (ce₁.consts.aux1At sc).toNat < ce₁.projTbls.structCid.size := by
        have hlt24 : (ce₁.consts.aux1At sc).toNat < 16777216 := by
          have := hpwf₂.2.1; rw [← ha1Eq]; omega
        rcases haux1P sc hneS with hz | hlt1 | hge24
        · exact absurd (ha1Eq.trans hz) htblNe
        · exact hlt1
        · omega
      have hptAg := hext.projTblsAgree (ce₁.consts.aux1At sc).toNat htblLt1
      have hccEq : ((ce₂.projTbls.ctorCid.getD (ce₂.consts.aux1At sc).toNat 0) ||| 0) =
          ((ce₁.projTbls.ctorCid.getD (ce₁.consts.aux1At sc).toNat 0) ||| 0) := by rw [ha1Eq, hptAg.2.1]
      have hnpEq : ((ce₂.projTbls.numParams.getD (ce₂.consts.aux1At sc).toNat 0) ||| 0) =
          ((ce₁.projTbls.numParams.getD (ce₁.consts.aux1At sc).toNat 0) ||| 0) := by rw [ha1Eq, hptAg.2.2.2.1]
      have hnfEq : ((ce₂.projTbls.numFields.getD (ce₂.consts.aux1At sc).toNat 0) ||| 0) =
          ((ce₁.projTbls.numFields.getD (ce₁.consts.aux1At sc).toNat 0) ||| 0) := by rw [ha1Eq, hptAg.2.2.2.2.1]
      obtain ⟨hvisC1, _, hkCEq⟩ := hVisKey (hccEq ▸ hvisC)
      obtain ⟨cvT, caps, cvc, IndTyRaw, hfindI, hnlI, hEta, hEtaC, hEtaP, hEtaF, hNR1, hNR2, hfindC, hLpsEq, hnoL, hden, hinst⟩ :=
        hsim₁.indEta hvis1 (hcs ▸ hkind) (hcs ▸ heta) (ha1Eq ▸ htblNe) htblLt1 hvisC1
          (hccEq ▸ hcs ▸ hkindC) (hnpEq ▸ hccEq ▸ hcs ▸ hnpC) (hnfEq ▸ hccEq ▸ hcs ▸ hnfC) (hnfEq ▸ hnfPos)
      have hneTy := exprNoEmptyKeys_of_inst_eq hinst (storeNoEmpty_find?_ty (hctx.storeNoEmpty lim) hfindI)
      refine ⟨cvT, caps, cvc, IndTyRaw, hkEq ▸ hfindI, hcs ▸ hnlI, hEta,
        by rw [hccEq, hkCEq]; exact hEtaC, by rw [hnpEq]; exact hEtaP, by rw [hnfEq]; exact hEtaF,
        hkEq ▸ hNR1, by rw [hccEq, hkCEq]; exact hNR2,
        by rw [hccEq, hkCEq, hnpEq, hnfEq]; exact hfindC, hLpsEq, hnoL,
        by rw [hcs]; exact transport_envDenotes hce₁ hext hclean₁ hneTy hden, hinst⟩
    indUnitLike := fun {sc lim} hvis hneP hkind hunit => by
      obtain ⟨hvis1, _, hkEq⟩ := hVisKey hvis
      obtain ⟨cvT, caps, IndTyRaw, hfindI, hnlI, hUnit, hNR, hAr, hnoL, hden, hinst⟩ :=
        hsim₁.indUnitLike hvis1 hneP (hcs ▸ hkind) (hcs ▸ hunit)
      have hneTy := exprNoEmptyKeys_of_inst_eq hinst (storeNoEmpty_find?_ty (hctx.storeNoEmpty lim) hfindI)
      exact ⟨cvT, caps, IndTyRaw, hkEq ▸ hfindI, hcs ▸ hnlI, hUnit, hkEq ▸ hNR, hAr, hnoL,
        by rw [hcs]; exact transport_envDenotes hce₁ hext hclean₁ hneTy hden, hinst⟩
  }, fun _ _ heq => hinj₂ heq, ⟨hce₂.lvlClosed, hce₂.exprClosed⟩⟩

theorem reserveCfkCid_spec {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ce : ConIxEnv} {km : CfkKeyMap} {nuc : ConstId} {enm : HExprScratchMemo} {k : Key .anon}
    (hctx : CfkCtxSpec ctx envAt) (hinv : CfkMirrorInv ctx envAt ce km nuc enm)
    (hAbsent : km.getRaw k = notFound32) (hkNE : ¬ isConIxEmptyKey k)
    (hnucLt : nuc.toNat < 0x10000000) :
    let (ce0, km1, nuc1, cid) := reserveCfkCid ce km nuc k
    CfkMirrorInv ctx envAt ce0 km1 nuc1 enm ∧
    ConIxEnvExt ce ce0 ∧ ce0.consts = ce.consts ∧ ce0.levels = ce.levels ∧ ce0.exprs = ce.exprs ∧
    ce0.recRules = ce.recRules ∧ ce0.projTbls = ce.projTbls ∧
    nuc.toNat ≤ nuc1.toNat ∧
    cid ≠ notFound32 ∧ cid ≠ cfkFailedCid32 ∧
    ce0.keyOfCid cid = k ∧
    cmetaKind (ce0.consts.meta0At cid) = ckindEmpty ∧
    (∀ r : Role, cidToRole? cid = some r → k = .role r) ∧
    km1.getRaw k = cid ∧
    (∀ k' : Key .anon, k' ≠ k → km1.getRaw k' = km.getRaw k') ∧
    (∀ c : ConstId, c ≠ cid → ce0.keyOfCid c = ce.keyOfCid c) := by
  have h1 : ∀ (cid : ConstId) (nuc1 : ConstId),
      cid ≠ notFound32 → cid ≠ cfkFailedCid32 →
      (isConIxEmptyKey (ce.keyOfCid cid) ∨ ce.keyOfCid cid = k) →
      (∀ r : Role, cidToRole? cid = some r → k = .role r) →
      cmetaKind (ce.consts.meta0At cid) = ckindEmpty →
      (∀ c : ConstId, c ≠ cid → ce.keyOfCid c ≠ k) →
      nuc.toNat ≤ nuc1.toNat → nuc1.toNat ≤ 0x10000000 →
      (cidToRole? cid = none → cid.toNat < nuc1.toNat) →
      (∀ c : ConstId, nuc1.toNat ≤ c.toNat → c ≠ cid ∧ cmetaKind (ce.consts.meta0At c) = ckindEmpty ∧ isConIxEmptyKey (ce.keyOfCid c)) →
      (km.insert k cid).len.toNat ≤ nuc1.toNat →
      let ce0 := ce.setConstKey cid k
      let km1 := km.insert k cid
      CfkMirrorInv ctx envAt ce0 km1 nuc1 enm ∧
      ConIxEnvExt ce ce0 ∧ ce0.consts = ce.consts ∧ ce0.levels = ce.levels ∧ ce0.exprs = ce.exprs ∧
      ce0.recRules = ce.recRules ∧ ce0.projTbls = ce.projTbls ∧
      nuc.toNat ≤ nuc1.toNat ∧
      cid ≠ notFound32 ∧ cid ≠ cfkFailedCid32 ∧
      ce0.keyOfCid cid = k ∧ cmetaKind (ce0.consts.meta0At cid) = ckindEmpty ∧
      (∀ r : Role, cidToRole? cid = some r → k = .role r) ∧
      km1.getRaw k = cid ∧
      (∀ k' : Key .anon, k' ≠ k → km1.getRaw k' = km.getRaw k') ∧
      (∀ c : ConstId, c ≠ cid → ce0.keyOfCid c = ce.keyOfCid c) := by
    intro cid nuc1 hcidNF hcidFail hSlotOk hRoleOk hSlotEmp hOtherNe hnucLe hnuc1Max hcidLtN1 hunalloc1 hkmLen1
    have hsk := ConIxEnv.setConstKey_spec ce cid k hinv.envInv hinv.keysClean hinv.emptyMeta0 hkNE hSlotOk hRoleOk
    dsimp only at hsk
    obtain ⟨hlv, hex, hcs, hrr, hpt, _, _, hkeyCid, hkeyOth, hext, hclean', hem0', hce'⟩ := hsk
    have hkm := cfkKeyMap_insert_spec hinv.kmWF k cid hcidNF (Nat.le_trans hinv.kmLenLeNuc hinv.nucLeMax)
    dsimp only at hkm
    obtain ⟨hkmWF', _, _, _, hkmAtK, hkmOth⟩ := hkm
    have hinj' : GlobalKeyInj (ce.setConstKey cid k) := by
      intro c₁ c₂ heq
      by_cases h1c : c₁ = cid <;> by_cases h2c : c₂ = cid
      · exact h1c.trans h2c.symm
      · subst h1c; rw [hkeyCid, hkeyOth c₂ h2c] at heq
        exact absurd heq.symm (hOtherNe c₂ h2c)
      · subst h2c; rw [hkeyOth c₁ h1c, hkeyCid] at heq
        exact absurd heq (hOtherNe c₁ h1c)
      · rw [hkeyOth c₁ h1c, hkeyOth c₂ h2c] at heq
        exact hinv.globalInj heq
    have hsim' := fastEnvSim_of_ext_sameConsts hctx hinv.envInv hinv.keysClean hinv.fastSim
      hinv.projWF (hpt ▸ hinv.projWF) hinv.aux1ProjBd hinv.aux1RecBd hext hcs hce' hclean' hinj'
    refine ⟨{
      envInv     := hce'
      keysClean  := hclean'
      emptyMeta0 := hem0'
      globalInj  := hinj'
      fastSim    := hsim'
      projWF     := hpt ▸ hinv.projWF
      recWF      := hrr ▸ hinv.recWF
      projCtorSp := fun ti h1 hlt => by
        rw [hpt] at hlt ⊢
        obtain ⟨slotC, cvC, nP, nF, indO, slO, hfs, hne, hnl⟩ := hinv.projCtorSp ti h1 hlt
        have hkEq := hext.keysAgree _ hne
        exact ⟨slotC, cvC, nP, nF, indO, slO, hkEq ▸ hfs, hkEq ▸ hne, hnl⟩
      indEtaSp   := fun {sc} hkind heta => by
        rw [hcs] at hkind heta ⊢; rw [hpt]
        obtain ⟨h1, hlt, slotI, cvT, caps, slotC, cvC, indO, slO, hfsI, hEta, hEtaC, hEtaP, hEtaF, hNR1, hNR2, hfsC, hLps⟩ :=
          hinv.indEtaSp hkind heta
        have hltS : sc.toNat < ce.consts.size := by
          apply Classical.byContradiction; intro hge
          have : ce.consts.meta0At sc = 0 := by unfold ConstSoA.meta0At; simp [Array.getD, ConstSoA.size] at hge ⊢; omega
          rw [this] at hkind; exact absurd hkind (by decide)
        have hneS : cmetaKind (ce.consts.meta0At sc) ≠ ckindEmpty := by rw [hkind]; decide
        have hkS := hext.keysAgree sc (hinv.keysClean.instNonEmpty sc hltS hneS)
        have hneC := (hinv.projCtorSp _ h1 hlt).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
        have hkC := hext.keysAgree _ hneC
        exact ⟨h1, hlt, slotI, cvT, caps, slotC, cvC, indO, slO, hkS ▸ hfsI, hEta, hkC ▸ hEtaC,
          hEtaP, hEtaF, hkS ▸ hNR1, hkC ▸ hNR2, hkC ▸ hfsC, hLps⟩
      recRuleSp  := fun {rc ri} hrec hlo hhi hni hpl => by
        rw [hcs] at hrec hlo hhi ⊢
        rw [hrr] at hni hpl ⊢
        obtain ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RT, Rhs,
                hvisR, hnlR, hfsC, hneC, hfindR, hcp, hnf, hleP, hleM, hsum, hfire, hpb, hsuf,
                hnoLR, hneRT, hdenR, hinstR, hnoLRhs, hneRhs, hdenRhs, hinstRhs⟩ :=
          hinv.recRuleSp hrec hlo hhi hni hpl
        have hkC := hext.keysAgree _ hneC
        have hltR : rc.toNat < ce.consts.size := by
          apply Classical.byContradiction; intro hge
          have : ce.consts.meta0At rc = 0 := by unfold ConstSoA.meta0At; simp [Array.getD, ConstSoA.size] at hge ⊢; omega
          rw [this] at hrec; exact absurd hrec (by decide)
        have hneR : cmetaKind (ce.consts.meta0At rc) ≠ ckindEmpty := by rw [hrec]; decide
        have hkR := hext.keysAgree rc (hinv.keysClean.instNonEmpty rc hltR hneR)
        refine ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RT, Rhs,
          fun lim hv => by rw [hkR]; exact hvisR lim (hcs ▸ hv), hnlR, hkC ▸ hfsC, hkC ▸ hneC,
          hkC ▸ hfindR, hcp, hnf, hleP, hleM, hsum, hfire, hpb, hsuf,
          hnoLR, hneRT, exprDenotes_of_envExt_noEmptyKeys (a₁ := ConIxArena.ofEnv ce 64 64)
            (a₂ := ConIxArena.ofEnv (ce.setConstKey cid k) 64 64)
            (by simpa [env_ofEnv] using hext) (by simpa [env_ofEnv] using hinv.keysClean) rfl rfl hdenR hneRT,
          hinstR, hnoLRhs, hneRhs,
          exprDenotes_of_envExt_noEmptyKeys (a₁ := ConIxArena.ofEnv ce 64 64)
            (a₂ := ConIxArena.ofEnv (ce.setConstKey cid k) 64 64)
            (by simpa [env_ofEnv] using hext) (by simpa [env_ofEnv] using hinv.keysClean) rfl rfl hdenRhs hneRhs,
          hinstRhs⟩
      aux1ProjBd := fun c hne => by rw [hcs, hpt]; exact hinv.aux1ProjBd c (hcs ▸ hne)
      aux1RecBd  := fun c hrec => by rw [hcs, hrr]; exact hinv.aux1RecBd c (hcs ▸ hrec)
      nucGe64    := Nat.le_trans hinv.nucGe64 hnucLe
      nucLeMax   := hnuc1Max
      kmWF       := hkmWF'
      kmLenLeNuc := hkmLen1
      kmNoEmpty  := fun k' hem => by
        have hne : k' ≠ k := fun he => hkNE (he ▸ hem)
        rw [hkmOth k' hne]; exact hinv.kmNoEmpty k' hem
      kmSound    := fun k' hnf hfl => by
        by_cases heq : k' = k
        · subst heq; rw [hkmAtK]; exact ⟨hkeyCid, hkNE, hcidLtN1⟩
        · rw [hkmOth k' heq] at hnf hfl ⊢
          obtain ⟨hkc, hne', hlt'⟩ := hinv.kmSound k' hnf hfl
          have hneCid : km.getRaw k' ≠ cid := fun he => by
            rw [← he] at hSlotOk
            rcases hSlotOk with hem | hke
            · exact hne' (hkc ▸ hem)
            · exact heq (hkc.symm.trans hke)
          exact ⟨(hkeyOth _ hneCid).trans hkc, hne', fun hr => Nat.lt_of_lt_of_le (hlt' hr) hnucLe⟩
      slotBound  := fun c hneK hnr => by
        by_cases hcc : c = cid
        · subst hcc; rw [hkeyCid, hkmAtK]; exact hcidNF
        · rw [hkeyOth c hcc] at hneK ⊢
          have hneKey : ce.keyOfCid c ≠ k := hOtherNe c hcc
          rw [hkmOth _ hneKey]; exact hinv.slotBound c hneK hnr
      instBound  := fun c hneM => by
        have hneM0 : cmetaKind (ce.consts.meta0At c) ≠ ckindEmpty := hcs ▸ hneM
        have hcc : c ≠ cid := fun he => hneM0 (he ▸ hSlotEmp)
        rw [hkeyOth c hcc, hkmOth _ (hOtherNe c hcc), hcs]
        exact hinv.instBound c hneM0
      unalloc    := fun c hge => by
        obtain ⟨hneCid, hme, hke⟩ := hunalloc1 c hge
        rw [hcs, hkeyOth c hneCid]; exact ⟨hme, hke⟩
      enmInv     := hExprScratchMemoInv_mono hinv.enmInv (fun _ _ _ hp => envMemoPred_of_ext hext hinv.keysClean hp)
    }, hext, hcs, hlv, hex, hrr, hpt, hnucLe, hcidNF, hcidFail, hkeyCid, hcs ▸ hSlotEmp, hRoleOk, hkmAtK, hkmOth, hkeyOth⟩
  have hOtherNeGeneral : ∀ (cid : ConstId), (∀ r : Role, k = .role r → roleToCid? r = some cid) →
      ∀ c : ConstId, c ≠ cid → ce.keyOfCid c ≠ k := by
    intro cid hRoleEq c hne heq
    cases hcr : cidToRole? c with
    | some r =>
      have hkEq : ce.keyOfCid c = .role r := hinv.keysClean.roles c r hcr
      have hkr : k = .role r := heq.symm.trans hkEq
      have hrc := hRoleEq r hkr
      have hrc' := (roleToCid?_iff_cidToRole? r cid).mp hrc
      exact hne (cidToRole?_inj_m hcr hrc')
    | none =>
      have hneE : ¬ isConIxEmptyKey (ce.keyOfCid c) := heq ▸ hkNE
      have hbd := hinv.slotBound c hneE hcr
      rw [heq] at hbd; exact hbd hAbsent
  have hnfVal : notFound32.toNat = 4294967295 := by decide
  have hflVal : cfkFailedCid32.toNat = 4294967294 := by decide
  have h64Val : cidFirstUser.toNat = 64 := by decide
  cases hk : k with
  | role r =>
    cases hrc : roleToCid? r with
    | some pin =>
      have hcr : cidToRole? pin = some r := (roleToCid?_iff_cidToRole? r pin).mp hrc
      have hpinLt : pin.toNat < 50 := cidToRole?_lt_50 hcr
      have hpinKey : ce.keyOfCid pin = .role r := hinv.keysClean.roles pin r hcr
      have hpinEmp : cmetaKind (ce.consts.meta0At pin) = ckindEmpty := by
        apply Classical.byContradiction; intro hne
        have hkmP := (hinv.instBound pin hne).1
        rw [hpinKey, ← hk, hAbsent] at hkmP
        have := congrArg UInt32.toNat hkmP; omega
      have hpinEmpB : (cmetaKind (ce.consts.meta0At pin) == ckindEmpty) = true := (beqU32_eq_true _ _).mpr hpinEmp
      have hpinNF : pin ≠ notFound32 := fun h => by have := congrArg UInt32.toNat h; omega
      have hpinFL : pin ≠ cfkFailedCid32 := fun h => by have := congrArg UInt32.toNat h; omega
      have hkmIns := cfkKeyMap_insert_spec hinv.kmWF (.role r) pin hpinNF
        (Nat.le_trans hinv.kmLenLeNuc hinv.nucLeMax)
      have hres : reserveCfkCid ce km nuc k = (ce.setConstKey pin k, km.insert k pin, nuc, pin) := by
        unfold reserveCfkCid; rw [hk]; dsimp only; rw [hrc]; simp only [hpinEmpB, ↓reduceIte]
      rw [← hk, hres]; dsimp only
      refine h1 pin nuc hpinNF hpinFL
        (Or.inr (hpinKey.trans hk.symm))
        (fun r' hr' => by rw [hcr] at hr'; cases hr'; exact hk)
        hpinEmp
        (hOtherNeGeneral pin (fun r' hr' => by rw [hk] at hr'; cases hr'; exact hrc))
        (Nat.le_refl _) hinv.nucLeMax
        (fun hnone => by rw [hcr] at hnone; exact nomatch hnone)
        (fun c hge => ⟨fun he => by have := hinv.nucGe64; subst he; omega,
                       (hinv.unalloc c hge).1, (hinv.unalloc c hge).2⟩)
        (by rw [hk, hkmIns.2.2.2.1 r rfl]; exact hinv.kmLenLeNuc)
    | none =>
      have h32 : UInt32.size = 4294967296 := rfl
      have hnuc1Nat : (nuc + (1 : UInt32)).toNat = nuc.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hnucNF : nuc ≠ notFound32 := fun h => by have := congrArg UInt32.toNat h; omega
      have hnucFL : nuc ≠ cfkFailedCid32 := fun h => by have := congrArg UInt32.toNat h; omega
      have hkmIns := cfkKeyMap_insert_spec hinv.kmWF (.role r) nuc hnucNF
        (Nat.le_trans hinv.kmLenLeNuc hinv.nucLeMax)
      have hres : reserveCfkCid ce km nuc k = (ce.setConstKey nuc k, km.insert k nuc, nuc + (1 : UInt32), nuc) := by
        unfold reserveCfkCid; rw [hk]; dsimp only; rw [hrc]; rfl
      rw [← hk, hres]; dsimp only
      refine h1 nuc (nuc + (1 : UInt32)) hnucNF hnucFL
        (Or.inl (hinv.unalloc nuc (Nat.le_refl _)).2)
        (fun r' hr' => by rw [cidToRole?_none_of_ge_64 hinv.nucGe64] at hr'; exact nomatch hr')
        (hinv.unalloc nuc (Nat.le_refl _)).1
        (fun c hne heq => by
          cases hcr : cidToRole? c with
          | some r' =>
            have hkEq : ce.keyOfCid c = .role r' := hinv.keysClean.roles c r' hcr
            have hrr : r' = r := by rw [heq, hk] at hkEq; cases hkEq; rfl
            subst hrr; have := (roleToCid?_iff_cidToRole? r' c).mpr hcr; rw [hrc] at this; exact nomatch this
          | none =>
            have hbd := hinv.slotBound c (heq ▸ hkNE) hcr
            rw [heq] at hbd; exact hbd hAbsent)
        (by rw [hnuc1Nat]; omega) (by rw [hnuc1Nat]; omega)
        (fun _ => by rw [hnuc1Nat]; omega)
        (fun c hge => ⟨fun he => by subst he; rw [hnuc1Nat] at hge; omega,
                       (hinv.unalloc c (by rw [hnuc1Nat] at hge; omega)).1,
                       (hinv.unalloc c (by rw [hnuc1Nat] at hge; omega)).2⟩)
        (by rw [hk, hkmIns.2.2.2.1 r rfl, hnuc1Nat]; have := hinv.kmLenLeNuc; omega)
  | id kid =>
    have h32 : UInt32.size = 4294967296 := rfl
    have hnuc1Nat : (nuc + (1 : UInt32)).toNat = nuc.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hnucNF : nuc ≠ notFound32 := fun h => by have := congrArg UInt32.toNat h; omega
    have hnucFL : nuc ≠ cfkFailedCid32 := fun h => by have := congrArg UInt32.toNat h; omega
    have hkmIns := cfkKeyMap_insert_spec hinv.kmWF (.id kid) nuc hnucNF
      (Nat.le_trans hinv.kmLenLeNuc hinv.nucLeMax)
    have hres : reserveCfkCid ce km nuc k = (ce.setConstKey nuc k, km.insert k nuc, nuc + (1 : UInt32), nuc) := by
      unfold reserveCfkCid; rw [hk]; rfl
    rw [← hk, hres]; dsimp only
    refine h1 nuc (nuc + (1 : UInt32)) hnucNF hnucFL
      (Or.inl (hinv.unalloc nuc (Nat.le_refl _)).2)
      (fun r' hr' => by rw [cidToRole?_none_of_ge_64 hinv.nucGe64] at hr'; exact nomatch hr')
      (hinv.unalloc nuc (Nat.le_refl _)).1
      (hOtherNeGeneral nuc (fun r' hr' => by rw [hk] at hr'; exact nomatch hr'))
      (by rw [hnuc1Nat]; omega) (by rw [hnuc1Nat]; omega)
      (fun _ => by rw [hnuc1Nat]; omega)
      (fun c hge => ⟨fun he => by subst he; rw [hnuc1Nat] at hge; omega,
                     (hinv.unalloc c (by rw [hnuc1Nat] at hge; omega)).1,
                     (hinv.unalloc c (by rw [hnuc1Nat] at hge; omega)).2⟩)
      (by rw [hk, hnuc1Nat]; have := hkmIns.2.1; have := hinv.kmLenLeNuc; omega)
  | aux b d =>
    have h32 : UInt32.size = 4294967296 := rfl
    have hnuc1Nat : (nuc + (1 : UInt32)).toNat = nuc.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hnucNF : nuc ≠ notFound32 := fun h => by have := congrArg UInt32.toNat h; omega
    have hnucFL : nuc ≠ cfkFailedCid32 := fun h => by have := congrArg UInt32.toNat h; omega
    have hkmIns := cfkKeyMap_insert_spec hinv.kmWF (.aux b d) nuc hnucNF
      (Nat.le_trans hinv.kmLenLeNuc hinv.nucLeMax)
    have hres : reserveCfkCid ce km nuc k = (ce.setConstKey nuc k, km.insert k nuc, nuc + (1 : UInt32), nuc) := by
      unfold reserveCfkCid; rw [hk]; rfl
    rw [← hk, hres]; dsimp only
    refine h1 nuc (nuc + (1 : UInt32)) hnucNF hnucFL
      (Or.inl (hinv.unalloc nuc (Nat.le_refl _)).2)
      (fun r' hr' => by rw [cidToRole?_none_of_ge_64 hinv.nucGe64] at hr'; exact nomatch hr')
      (hinv.unalloc nuc (Nat.le_refl _)).1
      (hOtherNeGeneral nuc (fun r' hr' => by rw [hk] at hr'; exact nomatch hr'))
      (by rw [hnuc1Nat]; omega) (by rw [hnuc1Nat]; omega)
      (fun _ => by rw [hnuc1Nat]; omega)
      (fun c hge => ⟨fun he => by subst he; rw [hnuc1Nat] at hge; omega,
                     (hinv.unalloc c (by rw [hnuc1Nat] at hge; omega)).1,
                     (hinv.unalloc c (by rw [hnuc1Nat] at hge; omega)).2⟩)
      (by rw [hk, hnuc1Nat]; have := hkmIns.2.1; have := hinv.kmLenLeNuc; omega)

/-! ### `FastEnvSim` Preservation for `installConstWithMasks` and `.indInfo` `projTable` Patching -/

theorem fastEnvSim_of_installConst {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ce : ConIxEnv} {cid : ConstId} {key : Key .anon}
    {kind hintKind : UInt32} {canUnfold : Bool} {numLvls typeId valId aux0 aux1 declLim : UInt32}
    {slot : UInt32} {hci : HConstInfo .anon} {TyRaw : Expr .anon}
    (hctx : CfkCtxSpec ctx envAt)
    (hce : EnvSoAInv ce) (hclean : ConIxEnvKeysClean ce) (hem0 : ConIxEnvEmptyMetaZero ce)
    (hinj : GlobalKeyInj ce) (hsim : FastEnvSim ce envAt)
    (hpwf : ProjTblSoAWF ce.projTbls)
    (hpCtorSp : ProjCtorSpec ctx ce) (hrecSp : RecRuleEntrySpec ctx envAt ce)
    (hindEtaSp : IndEtaEntrySpec ctx ce)
    (hinstTyNe : ∀ c : ConstId, cmetaKind (ce.consts.meta0At c) ≠ ckindEmpty → ce.consts.typeIdAt c ≠ nullHandle)
    (hkNE : ¬ isConIxEmptyKey key) (hSlotKey : ce.keyOfCid cid = key)
    (hRoleOk : ∀ r : Role, cidToRole? cid = some r → key = .role r)
    (hSlotEmpty : cmetaKind (ce.consts.meta0At cid) = ckindEmpty)
    (hKindLt : kind.toNat < 8) (hKindNe0 : kind ≠ ckindEmpty) (hNumLvlsLt : numLvls.toNat < 64)
    (hSlot : ctx.findSlot? key = some (slot, hci)) (hSlotNe0 : slot ≠ (0 : UInt32))
    (hDeclLim : declLim = slot - (1 : UInt32))
    (hNotTower : hci.toConstInfo.isTowerEntry = false)
    (hLpsLen : hci.toConstInfo.toConstantVal.levelParams.length = numLvls.toNat)
    (hTyDen : ExprDenotes (ConIxArena.ofEnv ce 64 64) typeId TyRaw)
    (hTyNoLet : NoLetE TyRaw) (hTyNE : ExprNoEmptyKeys TyRaw)
    (hTyInst : ∀ us : List Level, us.length = numLvls.toNat →
      TyRaw.instantiateLevelParams (List.range us.length) us =
        hci.toConstInfo.toConstantVal.type.instantiateLevelParams hci.toConstInfo.toConstantVal.levelParams us)
    (hAux1New : aux1 = (0 : UInt32) ∨ 16777216 ≤ aux1.toNat)
    (hDefnSpec : kind = ckindDefn → canUnfold = true →
      ∃ (cv : ConstantVal .anon) (val : Expr .anon) (hint : Ix.Kernel.ReducibilityHint) (ValRaw : Expr .anon),
        hci.toConstInfo = .defnInfo cv val hint ∧
        NoLetE ValRaw ∧ ExprNoEmptyKeys ValRaw ∧
        ExprDenotes (ConIxArena.ofEnv ce 64 64) valId ValRaw ∧
        (∀ us : List Level, us.length = cv.levelParams.length →
          ValRaw.instantiateLevelParams (List.range us.length) us =
            val.instantiateLevelParams cv.levelParams us))
    (hRecSpec : kind = ckindRec → ∀ {ri : Nat},
      recRulesStart aux1 ≤ ri → ri < recRulesStart aux1 + recRulesCount aux1 →
      let ctorCid := (ce.recRules.ctorCid.getD ri 0) ||| 0
      let rFlags := (ce.recRules.flags.getD ri 0) ||| 0
      let ctorParams := (ce.recRules.ctorParams.getD ri 0) ||| 0
      let nfields := (ce.recRules.nfields.getD ri 0) ||| 0
      let rhsRaw := (ce.recRules.rhs.getD ri nullHandle) ||| 0
      (rFlags &&& rflagInert) = (0 : UInt32) → (rFlags &&& rflagPlain) ≠ (0 : UInt32) →
      ∃ (cv : ConstantVal .anon) (rules : List (RecRule .anon)) (rl : RecRule .anon)
        (slotC : UInt32) (cvC : Ix.Kernel.HConstantVal .anon) (cnP cnF : Nat)
        (indO : Option (Key .anon)) (slO : Bool) (RhsRaw : Expr .anon),
        hci.toConstInfo = .recInfo cv (hi16 aux0).toNat (lo16 aux0).toNat rules ∧
        ctx.findSlot? (ce.keyOfCid ctorCid) = some (slotC, .ctorInfo cvC cnP cnF indO slO) ∧
        ¬ isConIxEmptyKey (ce.keyOfCid ctorCid) ∧
        rules.find? (fun r' => r'.ctor == ce.keyOfCid ctorCid) = some rl ∧
        rl.ctorParams = ctorParams.toNat ∧ rl.nfields = nfields.toNat ∧
        ctorParams.toNat ≤ (lo16 aux0).toNat ∧ (lo16 aux0).toNat ≤ (hi16 aux0).toNat ∧
        ctorParams.toNat + nfields.toNat < 2 ^ 32 ∧ rl.fire = .plain ∧
        ((rFlags &&& rflagParamsBlind) ≠ (0 : UInt32) → rl.paramsBlind = true) ∧
        (cvC.levelParams.length ≤ cv.levelParams.length →
          cv.levelParams.length - cvC.levelParams.length ≤ 1 →
          ∀ (us : List Level), us.length = cv.levelParams.length →
          ∀ (j : Nat) (hj : j < cvC.levelParams.length),
            Level.subst cv.levelParams us (.param cvC.levelParams[j]) =
              us[cv.levelParams.length - cvC.levelParams.length + j]!) ∧
        NoLetE RhsRaw ∧ ExprNoEmptyKeys RhsRaw ∧
        ExprDenotes (ConIxArena.ofEnv ce 64 64) rhsRaw RhsRaw ∧
        (∀ us : List Level, us.length = cv.levelParams.length →
          RhsRaw.instantiateLevelParams (List.range us.length) us =
            rl.rhs.instantiateLevelParams cv.levelParams us))
    (hIndEtaZero : kind = ckindInd → (aux0 &&& indCapEta) = (0 : UInt32))
    (hIndUnitSpec : kind = ckindInd → (aux0 &&& indCapUnitLike) ≠ (0 : UInt32) →
      ∃ (cvT : ConstantVal .anon) (caps : Ix.Kernel.IndCaps .anon),
        hci.toConstInfo = .indInfo cvT caps ∧
        caps.unitlike = true ∧
        Ix.Kernel.reservedBasisNames.contains key = false ∧
        (∀ (us : List Level) (args : List (Expr .anon)) (u : Level),
          us.length = cvT.levelParams.length →
          piResidual (cvT.type.instantiateLevelParams cvT.levelParams us) args = some (.sort u) →
          args.length = caps.unitParams))
    (declLimEff : UInt32)
    (hEffGe : (cfkEffDeclLimForTy ce typeId declLim).toNat ≤ declLimEff.toNat) :
    let ce' := installConstWithMasks ce cid key kind hintKind canUnfold numLvls
      typeId valId aux0 aux1 declLimEff 0 0 0
    FastEnvSim ce' envAt ∧ GlobalKeyInj ce' ∧ ConIxEnvExt ce ce' ∧
    ConIxEnvKeysClean ce' ∧ ConIxEnvEmptyMetaZero ce' ∧ EnvSoAInv ce' ∧
    ProjCtorSpec ctx ce' ∧ RecRuleEntrySpec ctx envAt ce' ∧ IndEtaEntrySpec ctx ce' := by
  have heff := cfkEffDeclLimForTy_spec (declLim := declLim) hem0 hinj hTyDen
  dsimp only at heff
  have hpfSpec := computePropFlagsForConst_spec hce kind (0 : UInt32) hTyDen
  have hinst := installConstWithMasks_spec ce cid key kind hintKind canUnfold numLvls
    typeId valId aux0 aux1 declLimEff 0 0 0 hce hclean hem0 hkNE (Or.inr hSlotKey) hRoleOk
    hSlotEmpty hKindLt hKindNe0 hNumLvlsLt hTyDen
  rcases hpfEq : computePropFlagsForConst ce kind typeId (0 : UInt32) with ⟨pf, tar⟩
  rw [hpfEq] at hpfSpec hinst; dsimp only at hpfSpec hinst
  obtain ⟨hlv, hex, hrr, hpt, _, _, hcsLe, hcidLt', hkeyCid, hkeyOth, hKindCid, hUnfCid, hPfCid, hNlCid,
          hTarCid, hTyCid, hValCid, hA0Cid, hA1Cid, hDlCid, _, hOthCs, hNewCs, hext, hclean', hem0', hce'⟩ := hinst
  let ce' := installConstWithMasks ce cid key kind hintKind canUnfold numLvls
    typeId valId aux0 aux1 declLimEff 0 0 0
  have hkeyAll : ∀ c : ConstId, ce'.keyOfCid c = ce.keyOfCid c := fun c => by
    by_cases hcc : c = cid
    · subst hcc; exact hkeyCid.trans hSlotKey.symm
    · exact hkeyOth c hcc
  have hinj' : GlobalKeyInj ce' := fun h => hinj (by rw [← hkeyAll, ← hkeyAll]; exact h)
  have hVisOld : ∀ {c lim : UInt32}, c ≠ cid → ce'.consts.isVisibleAt c lim = true →
      ce.consts.isVisibleAt c lim = true ∧ c.toNat < ce.consts.size ∧
      cmetaKind (ce.consts.meta0At c) ≠ ckindEmpty := by
    intro c lim hne hvis
    unfold ConstSoA.isVisibleAt at hvis; simp only [Bool.and_eq_true] at hvis
    have hneM' : cmetaKind (ce'.consts.meta0At c) ≠ ckindEmpty := fun he => by
      have := hvis.1.2; rw [he] at this; exact absurd this (by decide)
    have hlt0 : c.toNat < ce.consts.size := by
      apply Classical.byContradiction; intro hge
      have hz := hNewCs c hne (by omega); rw [hz] at hneM'; exact hneM' rfl
    have hag := hOthCs c hne hlt0
    have hltB : Nat.blt c.toNat ce.consts.meta0.size = true := Nat.ble_eq_true_of_le hlt0
    have hneB : (cmetaKind (ce.consts.meta0At c) != ckindEmpty) = true := by rw [← hag.1]; exact hvis.1.2
    have hdlB : u32Lt (ce.consts.declLimitAt c) lim = true := by rw [← hag.2.2.2.2.2.1]; exact hvis.2
    exact ⟨by unfold ConstSoA.isVisibleAt; simp [hltB, hneB, hdlB], hlt0, by rw [← hag.1]; exact hneM'⟩
  have hVisCidSlot : ∀ {lim : UInt32}, ce'.consts.isVisibleAt cid lim = true →
      declLimEff.toNat < lim.toNat ∧ slot.toNat ≤ lim.toNat := by
    intro lim hvis
    unfold ConstSoA.isVisibleAt at hvis; simp only [Bool.and_eq_true] at hvis
    have hlt : (ce'.consts.declLimitAt cid).toNat < lim.toNat := (u32Lt_eq_true _ _).mp hvis.2
    rw [hDlCid] at hlt
    have h0u : (0 : UInt32).toNat = 0 := rfl
    have hslPos : 0 < slot.toNat := by
      apply Classical.byContradiction; intro h0
      exact hSlotNe0 (u32_eq_of_toNat_eq_fs (by omega))
    have h1u : (1 : UInt32).toNat = 1 := rfl
    have hdlSub : declLim.toNat = slot.toNat - 1 := by
      rw [hDeclLim, u32_sub_toNat_fs (by omega), h1u]
    have h1 : declLim.toNat ≤ declLimEff.toNat := Nat.le_trans heff.1 hEffGe
    exact ⟨hlt, by omega⟩
  have hDenSame : ∀ {e : ExprId} {E : Expr .anon},
      ExprDenotes (ConIxArena.ofEnv ce 64 64) e E →
      ∀ a : ConIxArena, a.env = ce' → ExprDenotes a e E := fun hE a ha =>
    exprDenotes_ofEnv_to_arena ha (exprDenotes_of_extLvls_sameExprsKeys (ce₁ := ce) (ce₂ := ce')
      (hlv ▸ Nat.le_refl _) (fun _ _ => by rw [hlv]; exact ⟨rfl, rfl, rfl⟩) hex hkeyAll hE)
  have hOfEnv : ArenaInv (ConIxArena.ofEnv ce 64 64) := ConIxArena.ofEnv_arenaInv hce (by decide) (by decide)
  have hTyNeNull : typeId ≠ nullHandle := fun h => by
    have ⟨_, hne0, _⟩ := (ofEnv_realExpr_iff 64 64 typeId).mp hTyDen.real
    rw [h] at hne0; exact absurd hne0 (by decide)
  have hInstTyNe' : ∀ c : ConstId, cmetaKind (ce'.consts.meta0At c) ≠ ckindEmpty → ce'.consts.typeIdAt c ≠ nullHandle := by
    intro c hneM'
    by_cases hcc : c = cid
    · subst c; rw [hTyCid]; exact hTyNeNull
    · have hlt0 : c.toNat < ce.consts.size := by
        apply Classical.byContradiction; intro hge
        have hz := hNewCs c hcc (by omega); rw [hz] at hneM'; exact hneM' rfl
      have hag := hOthCs c hcc hlt0
      rw [hag.2.1]; exact hinstTyNe c (hag.1 ▸ hneM')
  have hConstInfo' : ∀ {c lim : UInt32},
      ce'.consts.isVisibleAt c lim = true → ce'.consts.typeIdAt c ≠ nullHandle →
      ∃ (ci : ConstantInfo .anon) (TR : Expr .anon),
        (envAt lim).find? (ce'.keyOfCid c) = some ci ∧ ci.isTowerEntry = false ∧
        ci.toConstantVal.levelParams.length = (cmetaNumLvls (ce'.consts.meta0At c)).toNat ∧
        NoLetE TR ∧ (∀ a : ConIxArena, a.env = ce' → ArenaInv a → ExprDenotes a (ce'.consts.typeIdAt c) TR) ∧
        (∀ us : List Level, us.length = ci.toConstantVal.levelParams.length →
          TR.instantiateLevelParams (List.range us.length) us =
            ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) := by
    intro c lim hvis htyNe
    by_cases hcc : c = cid
    · subst c
      obtain ⟨_, hslLe⟩ := hVisCidSlot hvis
      exact ⟨hci.toConstInfo, TyRaw, hkeyCid ▸ hctx.findSlot_find hSlot hSlotNe0 hslLe,
             hNotTower, by rw [hNlCid, hLpsLen], hTyNoLet,
             fun a ha _ => by rw [hTyCid]; exact hDenSame hTyDen a ha,
             fun us hus => hTyInst us (by omega)⟩
    · obtain ⟨hvis0, hlt0, _⟩ := hVisOld hcc hvis
      have hag := hOthCs c hcc hlt0
      obtain ⟨ci, TR, hfind, hnt, hnl, hnoL, hden, hinst⟩ := hsim.constInfo hvis0 (hag.2.1 ▸ htyNe)
      refine ⟨ci, TR, hkeyAll c ▸ hfind, hnt, hag.1 ▸ hnl, hnoL,
              fun a ha _ => by rw [hag.2.1]; exact hDenSame (hden (ConIxArena.ofEnv ce 64 64) (env_ofEnv _ _ _) hOfEnv) a ha,
              hinst⟩
  have hpCtorSp' : ProjCtorSpec ctx ce' := fun ti h1 hlt => by
    rw [hpt] at hlt ⊢
    obtain ⟨slotC, cvC, nP, nF, indO, slO, hfs, hne, hnl⟩ := hpCtorSp ti h1 hlt
    exact ⟨slotC, cvC, nP, nF, indO, slO, by rw [hkeyAll]; exact hfs, by rw [hkeyAll]; exact hne, hnl⟩
  have hrecSp' : RecRuleEntrySpec ctx envAt ce' := by
    dsimp only [RecRuleEntrySpec]
    intro rc ri hrec hlo hhi hni hpl
    by_cases hcc : rc = cid
    · subst rc
      rw [hKindCid] at hrec; rw [hA1Cid] at hlo hhi; rw [hrr] at hni hpl ⊢
      obtain ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RhsRaw,
              hciEq, hfsC, hneC, hfindR, hcp, hnf, hleP, hleM, hsum, hfire, hpb, hsuf,
              hnoLRhs, hneRhs, hdenRhs, hinstRhs⟩ := hRecSpec hrec hlo hhi hni hpl
      have hnlCV : cv.levelParams.length = numLvls.toNat := by rw [← hLpsLen, hciEq]; rfl
      refine ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, TyRaw, RhsRaw,
        fun lim hv => by
          obtain ⟨_, hslLe⟩ := hVisCidSlot hv
          have hfd := hctx.findSlot_find hSlot hSlotNe0 hslLe
          rw [hciEq] at hfd; rw [hkeyCid, hA0Cid]; exact hfd,
        by rw [hNlCid, hnlCV], by rw [hkeyAll]; exact hfsC, by rw [hkeyAll]; exact hneC,
        by rw [hkeyAll]; exact hfindR, hcp, hnf, by rw [hA0Cid]; exact hleP,
        by rw [hA0Cid]; exact hleM, hsum, hfire, hpb, hsuf,
        hTyNoLet, hTyNE, by rw [hTyCid]; exact hDenSame hTyDen (ConIxArena.ofEnv ce' 64 64) (env_ofEnv _ _ _),
        fun us hus => by
          have := hTyInst us (by omega); rw [hciEq] at this; exact this,
        hnoLRhs, hneRhs, hDenSame hdenRhs (ConIxArena.ofEnv ce' 64 64) (env_ofEnv _ _ _), hinstRhs⟩
    · have hlt0 : rc.toNat < ce.consts.size := by
        apply Classical.byContradiction; intro hge
        have hz := hNewCs rc hcc (by omega); rw [hz] at hrec; exact absurd hrec (by decide)
      have hag := hOthCs rc hcc hlt0
      rw [hag.1] at hrec; rw [hag.2.2.2.2.1] at hlo hhi; rw [hrr] at hni hpl ⊢
      obtain ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RT, Rhs,
              hvisR, hnlR, hfsC, hneC, hfindR, hcp, hnf, hleP, hleM, hsum, hfire, hpb, hsuf,
              hnoLR, hneRT, hdenR, hinstR, hnoLRhs, hneRhs, hdenRhs, hinstRhs⟩ :=
        hrecSp hrec hlo hhi hni hpl
      refine ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RT, Rhs,
        fun lim hv => by
          obtain ⟨hv0, _, _⟩ := hVisOld hcc hv
          rw [hkeyAll, hag.2.2.2.1]; exact hvisR lim hv0,
        by rw [hag.1]; exact hnlR, by rw [hkeyAll]; exact hfsC, by rw [hkeyAll]; exact hneC,
        by rw [hkeyAll]; exact hfindR, hcp, hnf, by rw [hag.2.2.2.1]; exact hleP,
        by rw [hag.2.2.2.1]; exact hleM, hsum, hfire, hpb, hsuf,
        hnoLR, hneRT, by rw [hag.2.1]; exact hDenSame hdenR (ConIxArena.ofEnv ce' 64 64) (env_ofEnv _ _ _),
        hinstR, hnoLRhs, hneRhs, hDenSame hdenRhs (ConIxArena.ofEnv ce' 64 64) (env_ofEnv _ _ _), hinstRhs⟩
  have hTypeSortProp : ∀ {dcid lim : UInt32} {dus : List Level} {dom : Expr .anon},
      ce'.consts.isVisibleAt dcid lim = true →
      (cmetaPropFlags (ce'.consts.meta0At dcid) &&& pflagTypeAlwaysZero) ≠ (0 : UInt32) →
      cmetaTypeArity (ce'.consts.meta0At dcid) ≠ (0xFFFF : UInt32) →
      NoLetE dom → dom.getAppFn = .const (ce'.keyOfCid dcid) dus →
      dom.numArgs = (cmetaTypeArity (ce'.consts.meta0At dcid)).toNat →
      dus.length = (cmetaNumLvls (ce'.consts.meta0At dcid)).toNat →
      Ix.Kernel.typeSortPW (envAt lim).find? dom = some (.ifAllZero []) := by
    intro dcid lim dus dom hvis hpf har hnl hfn hna hdus
    by_cases hcc : dcid = cid
    · subst dcid
      obtain ⟨_, hslLe⟩ := hVisCidSlot hvis
      rw [hPfCid] at hpf; rw [hTarCid] at har hna; rw [hNlCid] at hdus; rw [hkeyCid] at hfn
      have hfind := hctx.findSlot_find hSlot hSlotNe0 hslLe
      obtain ⟨Lraw, hpeel, hLzero⟩ := hpfSpec.2.2.2 hpf har
      obtain ⟨Lcv, hcvPeel, hcvZero⟩ := peelNeverPis_sort_zero_reflect (ps := hci.toConstInfo.toConstantVal.levelParams)
        (fun us hus => hTyInst us (by omega)) hpeel hLzero
      have hhead : Ix.Kernel.headTypePW (envAt lim).find? (.const key dus) dom.numArgs = some (.ifAllZero []) := by
        unfold Ix.Kernel.headTypePW; rw [hfind]; dsimp only
        rw [hNotTower, hLpsLen, hdus, hna, hcvPeel]
        simp only [Bool.false_eq_true, ↓reduceIte, Ix.Kernel.residualPW, Option.map_some, Option.some.injEq]
        exact hcvZero dus (by omega)
      cases dom with
      | forallE _ _ _ | sort _ | bvar _ | fvar _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        simp [Expr.getAppFn] at hfn
      | const k' us' =>
        unfold Expr.getAppFn at hfn; unfold Ix.Kernel.typeSortPW
        have hna0 : (Expr.const k' us').numArgs = 0 := rfl
        rw [hna0] at hhead; rw [hfn]; exact hhead
      | app _ _ => unfold Ix.Kernel.typeSortPW; rw [hfn]; exact hhead
    · obtain ⟨hvis0, hlt0, _⟩ := hVisOld hcc hvis
      have hag := hOthCs dcid hcc hlt0
      exact hsim.typeSortPropConst hvis0 (hag.1 ▸ hpf) (hag.1 ▸ har) hnl
        (hkeyAll dcid ▸ hfn) (hag.1 ▸ hna) (hag.1 ▸ hdus)
  refine ⟨⟨{
    envMono     := hsim.envMono
    storeNoLetE := hsim.storeNoLetE
    storeClosed := hsim.storeClosed
    pinnedRoles := fun c r hr => hclean'.roles c r hr
    constInfo   := fun hvis htyNe => hConstInfo' hvis htyNe
    defnUnfold  := fun {c lim} hvis hkd hunf hvalNe => by
      by_cases hcc : c = cid
      · subst c
        obtain ⟨_, hslLe⟩ := hVisCidSlot hvis
        rw [hKindCid] at hkd; subst hkd
        rw [hUnfCid] at hunf
        have hcanT : canUnfold = true := (Bool.and_eq_true_iff.mp hunf).2
        obtain ⟨cv, val, hint, ValRaw, hciEq, hnoLV, _, hdenV, hinstV⟩ := hDefnSpec rfl hcanT
        have hfind := hctx.findSlot_find hSlot hSlotNe0 hslLe
        rw [hciEq] at hfind
        have hnlV : cv.levelParams.length = (cmetaNumLvls (ce'.consts.meta0At cid)).toNat := by
          rw [hNlCid, ← hLpsLen, hciEq]; rfl
        have hvalAt : ce'.consts.valAt cid = valId := by
          rw [hValCid, hcanT]
          split
          · rfl
          · rename_i hc; exfalso; exact hc (by decide)
        exact ⟨cv, val, hint, ValRaw, by rw [hkeyCid]; exact hfind, hnlV, hnoLV,
               fun a ha _ => by rw [hvalAt]; exact hDenSame hdenV a ha, hinstV⟩
      · obtain ⟨hvis0, hlt0, _⟩ := hVisOld hcc hvis
        have hag := hOthCs c hcc hlt0
        obtain ⟨cv, val, hint, VR, hfind, hnl, hnoL, hden, hinst⟩ :=
          hsim.defnUnfold hvis0 (hag.1 ▸ hkd) (hag.1 ▸ hunf) (hag.2.2.1 ▸ hvalNe)
        refine ⟨cv, val, hint, VR, hkeyAll c ▸ hfind, hag.1 ▸ hnl, hnoL,
                fun a ha _ => by rw [hag.2.2.1]; exact hDenSame (hden (ConIxArena.ofEnv ce 64 64) (env_ofEnv _ _ _) hOfEnv) a ha,
                hinst⟩
    projTable   := fun {sc fieldIdx lim} hvis htblNe htblLt hfldLt => by
      by_cases hcc : sc = cid
      · subst sc
        rw [hA1Cid] at htblNe htblLt; rw [hpt] at htblLt; have := hpwf.2.1
        rcases hAux1New with hz | hge24
        · exact absurd hz htblNe
        · omega
      · obtain ⟨hvis0, hlt0, _⟩ := hVisOld hcc hvis
        have hag := hOthCs sc hcc hlt0
        obtain ⟨entry, BR, hfp, hctor, hnp, hnf, hsum, hnl, hguard, hnoL, hbody, hinst⟩ :=
          hsim.projTable hvis0 (hag.2.2.2.2.1 ▸ htblNe) (hpt ▸ hag.2.2.2.2.1 ▸ htblLt) (hpt ▸ hag.2.2.2.2.1 ▸ hfldLt)
        obtain ⟨gL, hgL, hgZero⟩ := hguard (ConIxArena.ofEnv ce 64 64) (env_ofEnv _ _ _) hOfEnv
        refine ⟨entry, BR, hkeyAll sc ▸ hfp, by rw [hpt, hag.2.2.2.2.1, hkeyAll]; exact hctor,
          by rw [hpt, hag.2.2.2.2.1]; exact hnp, by rw [hpt, hag.2.2.2.2.1]; exact hnf,
          by rw [hpt, hag.2.2.2.2.1]; exact hsum, by rw [hpt, hag.2.2.2.2.1]; exact hnl,
          fun a ha _ => ⟨gL, by rw [hpt, hag.2.2.2.2.1]; exact transport_lvlDenotes hext hgL a ha,
            fun hze => let ⟨haz, hle⟩ := hgZero hze
              ⟨by rw [hpt, hag.2.2.2.2.1]; exact lvlIsAlwaysZero_of_ext hext haz a ha,
               fun us hus => hle us (by rw [hpt, hag.2.2.2.2.1] at hus; exact hus)⟩⟩,
          hnoL,
          fun a ha _ => by rw [hpt, hag.2.2.2.2.1]; exact hDenSame (hbody (ConIxArena.ofEnv ce 64 64) (env_ofEnv _ _ _) hOfEnv) a ha,
          fun us hus => hinst us (by rw [hpt, hag.2.2.2.2.1] at hus; exact hus)⟩
    projCtorInfo := fun {sc fieldIdx lim} hvis htblNe htblLt hfldLt hvisC => by
      have htiPos : 1 ≤ (ce'.consts.aux1At sc).toNat := by
        have : (ce'.consts.aux1At sc).toNat ≠ 0 := fun h => htblNe (u32_eq_of_toNat_eq_fs h)
        omega
      obtain ⟨slotC, cvC, nP, nF, indO, slO, hfsC, _, hnlC⟩ := hpCtorSp' (ce'.consts.aux1At sc).toNat htiPos htblLt
      have hneMC : cmetaKind (ce'.consts.meta0At ((ce'.projTbls.ctorCid.getD (ce'.consts.aux1At sc).toNat 0) ||| 0)) ≠ ckindEmpty := by
        unfold ConstSoA.isVisibleAt at hvisC; simp only [Bool.and_eq_true] at hvisC
        intro he; have := hvisC.1.2; rw [he] at this; exact absurd this (by decide)
      obtain ⟨ciC, CTR, hfindC, _, _, hnoLC, hdenC, hinstC⟩ :=
        hConstInfo' hvisC (hInstTyNe' _ hneMC)
      have hciEq := hctx.findSlot_agree hfsC hfindC
      rw [hciEq] at hfindC hinstC
      exact ⟨cvC.toConstantVal, nP, nF, CTR, hfindC, hnlC, hnoLC, hdenC,
             fun us hus => hinstC us (hus.trans hnlC.symm)⟩
    recRulePlain := fun {rc lim ri} hvis hrec hlo hhi hvisC hni hpl => by
      obtain ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RT, Rhs,
              hvisR, hnlR, hfsC, _, hfindR, hcp, hnf, hleP, hleM, hsum, hfire, hpb, hsuf,
              hnoLR, _, hdenR, hinstR, hnoLRhs, _, hdenRhs, hinstRhs⟩ :=
        hrecSp' hrec hlo hhi hni hpl
      have hneMC : cmetaKind (ce'.consts.meta0At ((ce'.recRules.ctorCid.getD ri 0) ||| 0)) ≠ ckindEmpty := by
        unfold ConstSoA.isVisibleAt at hvisC; simp only [Bool.and_eq_true] at hvisC
        intro he; have := hvisC.1.2; rw [he] at this; exact absurd this (by decide)
      obtain ⟨ciC, CTR, hfindC, _, hnlC, hnoLC, hdenC, hinstC⟩ :=
        hConstInfo' hvisC (hInstTyNe' _ hneMC)
      have hciEq := hctx.findSlot_agree hfsC hfindC
      rw [hciEq] at hfindC hnlC hinstC
      exact ⟨cv, rules, rl, cvC.toConstantVal, cnP, cnF, RT, CTR, Rhs,
        hvisR lim hvis, hnlR, hfindC, hnlC, hfindR, hcp, hnf, hleP, hleM, hsum, hfire, hpb, hsuf,
        hnoLR, fun a ha _ => exprDenotes_ofEnv_to_arena ha hdenR, hinstR,
        hnoLC, hdenC, hinstC,
        hnoLRhs, fun a ha _ => exprDenotes_ofEnv_to_arena ha hdenRhs, hinstRhs⟩
    proofFastConst := fun {c lim us e} hvis hpf hus hnl hfn => by
      by_cases hcc : c = cid
      · subst c
        obtain ⟨hdlLt, hslLe⟩ := hVisCidSlot hvis
        rw [hPfCid] at hpf; rw [hNlCid] at hus; rw [hkeyCid] at hfn
        have hfind := hctx.findSlot_find hSlot hSlotNe0 hslLe
        have htsEnv : isTypeSortPropEnv ce typeId = true := hpfSpec.2.2.1 hpf
        have hTyPW : Ix.Kernel.typeSortPW (envAt lim).find? hci.toConstInfo.toConstantVal.type = some (.ifAllZero []) := by
          rcases heff.2 htsEnv with ⟨d, b, m, htyEq, hmpw⟩ | ⟨hcid, hus0, hfn0, hltC, hneC, hdlLe, hpf0, har0, hna0, husLen0⟩
          · obtain ⟨d', b', m', hcvEq, hmpw'⟩ := forallE_alwaysProp_reflect
              (ps := hci.toConstInfo.toConstantVal.levelParams) (fun us hus => hTyInst us (by omega)) htyEq hmpw
            rw [hcvEq]; simp [Ix.Kernel.typeSortPW, hmpw']
          · obtain ⟨us', hcvFn, hcvNa, hcvLen⟩ := getAppFn_const_reflect
              (ps := hci.toConstInfo.toConstantVal.levelParams) (fun us hus => hTyInst us (by omega)) hfn0 hna0
            have hneH : hcid ≠ cid := fun he => hneC (he ▸ hSlotEmpty)
            have hdlLe' : (ce.consts.declLimitAt hcid).toNat ≤ declLimEff.toNat := Nat.le_trans hdlLe hEffGe
            have hvisH : ce.consts.isVisibleAt hcid lim = true := by
              unfold ConstSoA.isVisibleAt
              have hltB : Nat.blt hcid.toNat ce.consts.meta0.size = true := Nat.ble_eq_true_of_le hltC
              have hneB : (cmetaKind (ce.consts.meta0At hcid) != ckindEmpty) = true := by
                unfold bne; cases hb : (cmetaKind (ce.consts.meta0At hcid) == ckindEmpty) with
                | false => rfl | true => exact absurd ((beqU32_eq_true _ _).mp hb) hneC
              have hdlB : u32Lt (ce.consts.declLimitAt hcid) lim = true := (u32Lt_eq_true _ _).mpr (by omega)
              simp [hltB, hneB, hdlB]
            exact hsim.typeSortPropConst hvisH hpf0 har0 ((hctx.storeNoLetE lim).1 hfind)
              hcvFn hcvNa (hcvLen.trans husLen0)
        have hHeadPrf : Ix.Kernel.headProofPW (envAt lim).find? (.const key us) = some (.ifAllZero []) := by
          unfold Ix.Kernel.headProofPW; rw [hfind]; dsimp only
          rw [hNotTower, hLpsLen, hus, hTyPW]
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq]
          rw [Ix.Kernel.PropWhen.eq_iff_holds]; intro φ
          rw [Level.holds_substPW, Ix.Kernel.PropWhen.holds_ifAllZero, Ix.Kernel.PropWhen.holds_ifAllZero]; rfl
        unfold Ix.Kernel.isProofFast Ix.Kernel.proofPW
        cases e with
        | lam _ _ _ => simp [Expr.getAppFn] at hfn
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
          dsimp only; rw [hfn, hHeadPrf]; rfl
      · obtain ⟨hvis0, hlt0, _⟩ := hVisOld hcc hvis
        have hag := hOthCs c hcc hlt0
        exact hsim.proofFastConst hvis0 (hag.1 ▸ hpf) (hag.1 ▸ hus) hnl (hkeyAll c ▸ hfn)
    typeSortPropConst := fun hvis hpf har hnl hfn hna hdus =>
      hTypeSortProp hvis hpf har hnl hfn hna hdus
    indEta := fun {sc lim} hvis hkind heta htblNe htblLt hvisC _ _ _ _ => by
      have hindEta' : IndEtaEntrySpec ctx ce' := fun {s} hk he => by
        by_cases hcc : s = cid
        · subst s
          have hkd : kind = ckindInd := hKindCid.symm.trans hk
          rw [hA0Cid] at he; exact absurd (hIndEtaZero hkd) he
        · have hlt0 : s.toNat < ce.consts.size := by
            apply Classical.byContradiction; intro hge
            have hz := hNewCs s hcc (by omega); rw [hz] at hk; exact absurd hk (by decide)
          have hag := hOthCs s hcc hlt0
          obtain ⟨h1, hlt, slotI, cvT, caps, slotC, cvC, indO, slO, hfsI, hEta, hEtaC, hEtaP, hEtaF, hNR1, hNR2, hfsC, hLps⟩ :=
            hindEtaSp (hag.1 ▸ hk) (hag.2.2.2.1 ▸ he)
          refine ⟨by rw [hag.2.2.2.2.1]; exact h1, by rw [hag.2.2.2.2.1, hpt]; exact hlt,
            slotI, cvT, caps, slotC, cvC, indO, slO, by rw [hkeyAll]; exact hfsI, hEta,
            by rw [hag.2.2.2.2.1, hpt, hkeyAll]; exact hEtaC,
            by rw [hag.2.2.2.2.1, hpt]; exact hEtaP,
            by rw [hag.2.2.2.2.1, hpt]; exact hEtaF,
            by rw [hkeyAll]; exact hNR1,
            by rw [hag.2.2.2.2.1, hpt, hkeyAll]; exact hNR2,
            by rw [hag.2.2.2.2.1, hpt, hkeyAll]; exact hfsC, hLps⟩
      obtain ⟨_, _, slotI, cvT, caps, slotC, cvC, indO, slO, hfsI, hEta, hEtaC, hEtaP, hEtaF, hNR1, hNR2, hfsC, hLps⟩ :=
        hindEta' hkind heta
      have htyNeS : ce'.consts.typeIdAt sc ≠ nullHandle := by
        by_cases hcc : sc = cid
        · subst sc; rw [hTyCid]; exact hTyNeNull
        · obtain ⟨_, hlt0, hne0⟩ := hVisOld hcc hvis
          rw [(hOthCs sc hcc hlt0).2.1]; exact hinstTyNe sc hne0
      obtain ⟨ciI, ITR, hfindI, _, hnlI, hnoLI, hdenI, hinstI⟩ := hConstInfo' hvis htyNeS
      have hciIEq := hctx.findSlot_agree hfsI hfindI
      rw [hciIEq] at hfindI hnlI hinstI
      have htyNeC : ce'.consts.typeIdAt ((ce'.projTbls.ctorCid.getD (ce'.consts.aux1At sc).toNat 0) ||| 0) ≠ nullHandle := by
        by_cases hcc : ((ce'.projTbls.ctorCid.getD (ce'.consts.aux1At sc).toNat 0) ||| 0) = cid
        · rw [hcc, hTyCid]; exact hTyNeNull
        · obtain ⟨_, hlt0, hne0⟩ := hVisOld hcc hvisC
          rw [(hOthCs _ hcc hlt0).2.1]; exact hinstTyNe _ hne0
      obtain ⟨ciC, _, hfindC, _, _, _, _, _⟩ := hConstInfo' hvisC htyNeC
      have hciCEq := hctx.findSlot_agree hfsC hfindC
      rw [hciCEq] at hfindC
      exact ⟨cvT.toConstantVal, caps, cvC.toConstantVal, ITR, hfindI, hnlI, hEta, hEtaC, hEtaP, hEtaF,
        hNR1, hNR2, hfindC, hLps, hnoLI, hdenI, hinstI⟩
    indUnitLike := fun {sc lim} hvis hneP hkind hunit => by
      by_cases hcc : sc = cid
      · subst sc
        obtain ⟨_, hslLe⟩ := hVisCidSlot hvis
        have hfind := hctx.findSlot_find hSlot hSlotNe0 hslLe
        have hkd : kind = ckindInd := hKindCid.symm.trans hkind
        rw [hA0Cid] at hunit
        obtain ⟨cvT, caps, hciEq, hUnit, hNR, hAr⟩ := hIndUnitSpec hkd hunit
        rw [hciEq] at hfind hLpsLen hTyInst
        dsimp only [ConstantInfo.toConstantVal] at hLpsLen hTyInst
        exact ⟨cvT, caps, TyRaw, by rw [hkeyCid]; exact hfind, by rw [hNlCid]; exact hLpsLen,
          hUnit, by rw [hkeyCid]; exact hNR, hAr, hTyNoLet,
          by rw [hTyCid]; exact fun a ha _ => hDenSame hTyDen a ha,
          fun us hus => hTyInst us (by omega)⟩
      · obtain ⟨hvis0, hlt0, _⟩ := hVisOld hcc hvis
        have hag := hOthCs sc hcc hlt0
        obtain ⟨cvT, caps, IndTyRaw, hfindI, hnlI, hUnit, hNR, hAr, hnoL, hden, hinst⟩ :=
          hsim.indUnitLike hvis0 hneP (hag.1 ▸ hkind) (hag.2.2.2.1 ▸ hunit)
        exact ⟨cvT, caps, IndTyRaw, by rw [hkeyAll]; exact hfindI, by rw [hag.1]; exact hnlI,
          hUnit, by rw [hkeyAll]; exact hNR, hAr, hnoL,
          by rw [hag.2.1]; exact fun a ha _ => hDenSame (hden (ConIxArena.ofEnv ce 64 64) (env_ofEnv _ _ _) hOfEnv) a ha, hinst⟩
  }, fun _ _ heq => hinj' heq, ⟨hce'.lvlClosed, hce'.exprClosed⟩⟩,
  hinj', hext, hclean', hem0', hce', hpCtorSp', hrecSp', fun {s} hk he => by
    by_cases hcc : s = cid
    · subst s; rw [hA0Cid] at he; exact absurd (hIndEtaZero (hKindCid.symm.trans hk)) he
    · have hlt0 : s.toNat < ce.consts.size := by
        apply Classical.byContradiction; intro hge
        have hz := hNewCs s hcc (by omega); rw [hz] at hk; exact absurd hk (by decide)
      have hag := hOthCs s hcc hlt0
      obtain ⟨h1, hlt, slotI, cvT, caps, slotC, cvC, indO, slO, hfsI, hEta, hEtaC, hEtaP, hEtaF, hNR1, hNR2, hfsC, hLps⟩ :=
        hindEtaSp (hag.1 ▸ hk) (hag.2.2.2.1 ▸ he)
      exact ⟨by rw [hag.2.2.2.2.1]; exact h1, by rw [hag.2.2.2.2.1, hpt]; exact hlt,
        slotI, cvT, caps, slotC, cvC, indO, slO, by rw [hkeyAll]; exact hfsI, hEta,
        by rw [hag.2.2.2.2.1, hpt, hkeyAll]; exact hEtaC,
        by rw [hag.2.2.2.2.1, hpt]; exact hEtaP,
        by rw [hag.2.2.2.2.1, hpt]; exact hEtaF,
        by rw [hkeyAll]; exact hNR1,
        by rw [hag.2.2.2.2.1, hpt, hkeyAll]; exact hNR2,
        by rw [hag.2.2.2.2.1, hpt, hkeyAll]; exact hfsC, hLps⟩⟩

/-- Patching `.indInfo` slot `cid` with a newly pushed `ProjTableSoA` entry (`aux1[cid] := ptIdx`,
`declLimit[cid] := u32Max declLimEff (pSlot - 1)`) preserves ALL invariants (`FastEnvSim`,
`EnvSoAInv`, `ProjCtorSpec`, `RecRuleEntrySpec`, `ProjTblSoAWF`)! -/
theorem fastEnvSim_of_patchProjTable {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {el3 : EnvLevelSoA} {ex3 : EnvExprSoA} {cs3 : ConstSoA} {rr3 : RecRuleSoA} {pt3 : ProjTableSoA}
    {tk3 : TaskPermSoA} {ck3 : Array (Key .anon)} {fl3 : Bool}
    {cid cCid sSortId declLimEff pSlot : UInt32} {tbl : HProjTable .anon}
    {bodyIds : Array ExprId} {guardIds : Array LevelId}
    {slotC : UInt32} {cvC : Ix.Kernel.HConstantVal .anon} {cnP cnF : Nat} {indO : Option (Key .anon)} {slO : Bool}
    (hctx : CfkCtxSpec ctx envAt)
    (hce3 : EnvSoAInv ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩)
    (hclean3 : ConIxEnvKeysClean ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩)
    (hem03 : ConIxEnvEmptyMetaZero ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩)
    (hinj3 : GlobalKeyInj ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩)
    (hsim3 : FastEnvSim ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩ envAt)
    (hpwf3 : ProjTblSoAWF pt3)
    (hpCtor3 : ProjCtorSpec ctx ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩)
    (hrec3 : RecRuleEntrySpec ctx envAt ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩)
    (hindEta3 : IndEtaEntrySpec ctx ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩)
    (haux1P3 : ∀ c : ConstId, cmetaKind (cs3.meta0At c) ≠ ckindEmpty →
      let a1 := cs3.aux1At c
      a1 = (0 : UInt32) ∨ a1.toNat < pt3.structCid.size ∨ 16777216 ≤ a1.toNat)
    (hinstTyNe3 : ∀ c : ConstId, cmetaKind (cs3.meta0At c) ≠ ckindEmpty → cs3.typeIdAt c ≠ nullHandle)
    (hcidLt : cid.toNat < cs3.size) (hcidKind : cmetaKind (cs3.meta0At cid) = ckindInd)
    (hcidDl : cs3.declLimitAt cid = declLimEff)
    (hAux0NoEta : (cs3.aux0At cid &&& indCapEta) = (0 : UInt32))
    (hptSzLt : pt3.structCid.size < 16777216) (hptBdLt : pt3.bodies.size < 2 ^ 32) (hptGdLt : pt3.guards.size < 2 ^ 32)
    (hpSlot : ctx.findSlot? (projTableName ((ConIxEnv.mk el3 ex3 cs3 rr3 pt3 tk3 ck3 fl3).keyOfCid cid)) = some (pSlot, .projInfo tbl))
    (hpSlotNe0 : pSlot ≠ (0 : UInt32))
    (hLpsLt : tbl.levelParams.length < 64) (hLpsNd : LevelParam.nodup tbl.levelParams = true)
    (hNpLt : tbl.numParams < 65536) (hBdSz : tbl.bodies.size = tbl.numFields) (hGdLen : tbl.guards.length = tbl.numFields)
    (hSumLt : tbl.numParams + tbl.numFields < 2 ^ 32)
    (hCtorKey : (ConIxEnv.mk el3 ex3 cs3 rr3 pt3 tk3 ck3 fl3).keyOfCid cCid = tbl.ctor) (hCtorNE : ¬ isConIxEmptyKey tbl.ctor)
    (hCtorSlot : ctx.findSlot? tbl.ctor = some (slotC, .ctorInfo cvC cnP cnF indO slO))
    (hCtorLps : cvC.levelParams.length = tbl.levelParams.length)
    (hSSortZ : Ix.Kernel.Level.isEquiv tbl.structSort .zero = some true → el3.isAlwaysZeroAt sSortId.toNat = true ∧ isScratchHandle sSortId = false)
    (hBodySz : bodyIds.size = tbl.bodies.size)
    (hBodies : ∀ k, k < tbl.bodies.size →
      let bE := (tbl.bodies.getD k HExpr.dummy).toExpr
      bE.allLevelParamsDefined tbl.levelParams = true ∧ NoLetE bE ∧ ExprNoEmptyKeys bE ∧
      ExprDenotes (ConIxArena.ofEnv ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩ 64 64) (bodyIds.getD k 0) (cfkRenExpr tbl.levelParams bE))
    (hGuardSz : guardIds.size = tbl.guards.length)
    (hGuards : ∀ k (hk : k < tbl.guards.length),
      (tbl.guards[k]'hk).allParamsDefined tbl.levelParams = true ∧
      LvlDenotes (ConIxArena.ofEnv ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩ 64 64) (guardIds.getD k 0) (cfkRenLvl tbl.levelParams (tbl.guards[k]'hk)))
    (okEta : Bool)
    (hEtaSpec : okEta = true →
      ∃ (slotI : UInt32) (cvT : Ix.Kernel.HConstantVal .anon) (caps : Ix.Kernel.IndCaps .anon),
        ctx.findSlot? ((ConIxEnv.mk el3 ex3 cs3 rr3 pt3 tk3 ck3 fl3).keyOfCid cid) = some (slotI, .indInfo cvT caps) ∧
        caps.eta = true ∧
        caps.etaCtor = some tbl.ctor ∧
        caps.etaParams = tbl.numParams ∧
        caps.etaFields = tbl.numFields ∧
        cnP = tbl.numParams ∧
        cnF = tbl.numFields ∧
        cvC.levelParams = cvT.levelParams ∧
        Ix.Kernel.reservedBasisNames.contains ((ConIxEnv.mk el3 ex3 cs3 rr3 pt3 tk3 ck3 fl3).keyOfCid cid) = false ∧
        Ix.Kernel.reservedBasisNames.contains tbl.ctor = false) :
    let (pt', ptIdx) := pt3.pushTable cid cCid (UInt32.ofNat tbl.levelParams.length)
      (UInt32.ofNat tbl.numParams) sSortId bodyIds guardIds
    let effDeclLim := u32Max (u32Max declLimEff (pSlot - (1 : UInt32))) (slotC - (1 : UInt32))
    let a0' := if okEta then cs3.aux0.setIfInBounds cid.toNat ((cs3.aux0.getD cid.toNat 0) ||| indCapEta) else cs3.aux0
    let cs' : ConstSoA :=
      ⟨cs3.meta0, cs3.typeId, cs3.valOrOff, a0', cs3.aux1.setIfInBounds cid.toNat ptIdx,
       cs3.declLimit.setIfInBounds cid.toNat effDeclLim,
       cs3.npMaskLo, cs3.npMaskHi, cs3.maxDepKey, cs3.capsSnap⟩
    let ce' : ConIxEnv := ⟨el3, ex3, cs', rr3, pt', tk3, ck3, fl3⟩
    FastEnvSim ce' envAt ∧ GlobalKeyInj ce' ∧ ConIxEnvKeysClean ce' ∧ ConIxEnvEmptyMetaZero ce' ∧
    EnvSoAInv ce' ∧ ProjTblSoAWF pt' ∧ ProjCtorSpec ctx ce' ∧ RecRuleEntrySpec ctx envAt ce' ∧
    IndEtaEntrySpec ctx ce' ∧
    (∀ c : ConstId, cmetaKind (cs'.meta0At c) ≠ ckindEmpty →
      let a1 := cs'.aux1At c
      a1 = (0 : UInt32) ∨ a1.toNat < pt'.structCid.size ∨ 16777216 ≤ a1.toNat) := by
  let let_ce3 : ConIxEnv := ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩
  have hpush := ProjTableSoA.pushTable_spec pt3 cid cCid (UInt32.ofNat tbl.levelParams.length)
    (UInt32.ofNat tbl.numParams) sSortId bodyIds guardIds (by omega) hptBdLt hptGdLt
    ⟨hpwf3.2.2.1, hpwf3.2.2.2.1, hpwf3.2.2.2.2.1, hpwf3.2.2.2.2.2.1, hpwf3.2.2.2.2.2.2.1,
     hpwf3.2.2.2.2.2.2.2.1, hpwf3.2.2.2.2.2.2.2.2.1⟩
  rcases hpushEq : pt3.pushTable cid cCid (UInt32.ofNat tbl.levelParams.length)
    (UInt32.ofNat tbl.numParams) sSortId bodyIds guardIds with ⟨pt', ptIdx⟩
  rw [hpushEq] at hpush; dsimp only at hpush ⊢
  obtain ⟨hptIdxNat, hptSz', hptCols', hbdLe, hgdLe, hptOld, hbdOld, hgdOld,
          _, hptCC, hptNL, hptNP, hptNF, hptSS, hptBS, hptGS, hptBds, hptGds⟩ := hpush
  let effDeclLim := u32Max (u32Max declLimEff (pSlot - (1 : UInt32))) (slotC - (1 : UInt32))
  let a0' := if okEta then cs3.aux0.setIfInBounds cid.toNat ((cs3.aux0.getD cid.toNat 0) ||| indCapEta) else cs3.aux0
  let cs' : ConstSoA :=
    ⟨cs3.meta0, cs3.typeId, cs3.valOrOff, a0', cs3.aux1.setIfInBounds cid.toNat ptIdx,
     cs3.declLimit.setIfInBounds cid.toNat effDeclLim,
     cs3.npMaskLo, cs3.npMaskHi, cs3.maxDepKey, cs3.capsSnap⟩
  let ce' : ConIxEnv := ⟨el3, ex3, cs', rr3, pt', tk3, ck3, fl3⟩
  have hwfCs3 := hce3.wf.2.2.2.2.2.2.2
  have ha0Sz' : a0'.size = cs3.aux0.size := by dsimp only [a0']; split <;> simp
  have hwfCs' : cs'.wellFormed := by
    unfold ConstSoA.wellFormed at hwfCs3 ⊢; dsimp only [cs'] at hwfCs3 ⊢
    exact ⟨hwfCs3.1, hwfCs3.2.1, ha0Sz'.trans hwfCs3.2.2.1, by simp [hwfCs3.2.2.2.1], by simp [hwfCs3.2.2.2.2.1],
           hwfCs3.2.2.2.2.2.1, hwfCs3.2.2.2.2.2.2.1, hwfCs3.2.2.2.2.2.2.2.1, hwfCs3.2.2.2.2.2.2.2.2.1,
           hwfCs3.2.2.2.2.2.2.2.2.2⟩
  have hce' : EnvSoAInv ce' := envSoAInv_of_same_lvls_exprs_keys hce3 rfl rfl rfl rfl hwfCs'
  have hpwf' : ProjTblSoAWF pt' := by
    refine ⟨by have := hpwf3.1; omega, by omega,
            hptCols'.1, hptCols'.2.1, hptCols'.2.2.1, hptCols'.2.2.2.1, hptCols'.2.2.2.2.1,
            hptCols'.2.2.2.2.2.1, hptCols'.2.2.2.2.2.2, fun ti h1 hlt => ?_⟩
    by_cases htiOld : ti < pt3.structCid.size
    · have ho := hptOld ti htiOld
      have hbg := hpwf3.2.2.2.2.2.2.2.2.2 ti h1 htiOld
      rw [ho.2.2.2.2.1, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2]; omega
    · have htiEq : ti = ptIdx.toNat := by omega
      subst htiEq
      simp only [u32_or_zero]
      rw [hptNF, hptBS, hptGS, u32_ofNat_toNat (by omega)]
      have hbdSz' : pt'.bodies.size = pt3.bodies.size + bodyIds.size := by
        unfold ProjTableSoA.pushTable at hpushEq; simp only [Prod.mk.injEq] at hpushEq
        rw [← hpushEq.1]; dsimp only
        exact (appendU32Loop_spec bodyIds bodyIds.size 0 pt3.bodies (Nat.zero_add _)).1
      have hgdSz' : pt'.guards.size = pt3.guards.size + guardIds.size := by
        unfold ProjTableSoA.pushTable at hpushEq; simp only [Prod.mk.injEq] at hpushEq
        rw [← hpushEq.1]; dsimp only
        exact (appendU32Loop_spec guardIds guardIds.size 0 pt3.guards (Nat.zero_add _)).1
      omega
  have ha1Cid : cs'.aux1At cid = ptIdx := by
    unfold ConstSoA.aux1At; dsimp only [cs']
    rw [arr_getD_set_eq cs3.aux1 (by rw [hwfCs3.2.2.2.1]; exact hcidLt), u32_or_zero]
  have hdlCid : cs'.declLimitAt cid = effDeclLim := by
    unfold ConstSoA.declLimitAt; dsimp only [cs']
    rw [arr_getD_set_eq cs3.declLimit (by rw [hwfCs3.2.2.2.2.1]; exact hcidLt), u32_or_zero]
  have ha1Oth : ∀ c : ConstId, c ≠ cid → cs'.aux1At c = cs3.aux1At c := fun c hne => by
    unfold ConstSoA.aux1At; dsimp only [cs']
    rw [arr_getD_set_ne cs3.aux1 (fun h => hne (u32_eq_of_toNat_eq_fs h))]
  have hdlOth : ∀ c : ConstId, c ≠ cid → cs'.declLimitAt c = cs3.declLimitAt c := fun c hne => by
    unfold ConstSoA.declLimitAt; dsimp only [cs']
    rw [arr_getD_set_ne cs3.declLimit (fun h => hne (u32_eq_of_toNat_eq_fs h))]
  have hVisImp : ∀ {c lim : UInt32}, cs'.isVisibleAt c lim = true → cs3.isVisibleAt c lim = true := by
    intro c lim hvis
    unfold ConstSoA.isVisibleAt at hvis ⊢; simp only [Bool.and_eq_true] at hvis ⊢
    refine ⟨hvis.1, ?_⟩
    by_cases hcc : c = cid
    · subst c
      have hlt' : effDeclLim.toNat < lim.toNat := by
        have h2 := hvis.2; change u32Lt (cs'.declLimitAt cid) lim = true at h2
        rw [hdlCid] at h2; exact (u32Lt_eq_true _ _).mp h2
      have hge : declLimEff.toNat ≤ effDeclLim.toNat :=
        Nat.le_trans (u32Max_ge declLimEff (pSlot - (1 : UInt32))).1 (u32Max_ge _ (slotC - (1 : UInt32))).1
      rw [hcidDl]; exact (u32Lt_eq_true _ _).mpr (by omega)
    · have h2 := hvis.2; change u32Lt (cs'.declLimitAt c) lim = true at h2
      rw [hdlOth c hcc] at h2; exact h2
  have hDenSame : ∀ {e : ExprId} {E : Expr .anon},
      ExprDenotes (ConIxArena.ofEnv let_ce3 64 64) e E →
      ∀ a : ConIxArena, a.env = ce' → ExprDenotes a e E := fun hE a ha =>
    exprDenotes_ofEnv_to_arena ha (exprDenotes_of_extLvls_sameExprsKeys (ce₁ := let_ce3) (ce₂ := ce')
      (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl, rfl⟩) rfl (fun _ => rfl) hE)
  have hLvlSame : ∀ {u : LevelId} {L : Level},
      LvlDenotes (ConIxArena.ofEnv let_ce3 64 64) u L →
      ∀ a : ConIxArena, a.env = ce' → LvlDenotes a u L := fun hL a ha =>
    lvlDenotes_ofEnv_to_arena ha (lvlDenotes_of_extLvls (ce₁ := let_ce3) (ce₂ := ce')
      (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl, rfl⟩) hL)
  have hLazSame : ∀ {u : LevelId},
      (ConIxArena.ofEnv let_ce3 64 64).lvlIsAlwaysZero u = true →
      ∀ a : ConIxArena, a.env = ce' → a.lvlIsAlwaysZero u = true := by
    intro u hz a ha
    have h1 := lvlIsAlwaysZero_of_ext (ce₁ := let_ce3) (ce₂ := let_ce3) (ConIxEnvExt.refl _) hz
      (ConIxArena.ofEnv let_ce3 64 64) (env_ofEnv _ _ _)
    unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlFlags ConIxArena.lvlInfo at h1 ⊢
    cases hns : isScratchHandle u with
    | true =>
      simp only [hns, ↓reduceIte] at h1
      exfalso
      unfold ScratchLevelSoA.infoAt at h1
      by_cases hlt : scratchIndex u < (ConIxArena.ofEnv let_ce3 64 64).scratchLvls.info.size
      · have hlt64 : scratchIndex u < 64 := by
          unfold ConIxArena.ofEnv ScratchLevelSoA.empty at hlt; dsimp only at hlt; rw [mkFill32_size] at hlt; exact hlt
        have hg : ((mkFill32 64 0).getD (scratchIndex u) 0) ||| 0 = (0 : UInt32) := by
          rw [array_getD_eq_getElem! _ _ _ (by rw [mkFill32_size]; exact hlt64), mkFill32_getElem! 0 hlt64]; rfl
        rw [show (ConIxArena.ofEnv let_ce3 64 64).scratchLvls.info = mkFill32 64 0 from rfl, hg] at h1
        exact absurd h1 (by decide)
      · have hg : ((ConIxArena.ofEnv let_ce3 64 64).scratchLvls.info.getD (scratchIndex u) 0) ||| 0 = (0 : UInt32) := by
          simp [Array.getD, hlt]
        rw [hg] at h1; exact absurd h1 (by decide)
    | false =>
      simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, ha] at h1 ⊢; exact h1
  have hOfEnv3 : ArenaInv (ConIxArena.ofEnv let_ce3 64 64) := ConIxArena.ofEnv_arenaInv hce3 (by decide) (by decide)
  have hclean' : ConIxEnvKeysClean ce' :=
    ⟨hclean3.emptyIdx, hclean3.roles, hclean3.rolesInBounds, hclean3.instNonEmpty⟩
  have hem0' : ConIxEnvEmptyMetaZero ce' := hem03
  have hpCtor' : ProjCtorSpec ctx ce' := by
    intro ti h1 hlt
    change ti < pt'.structCid.size at hlt
    by_cases htiOld : ti < pt3.structCid.size
    · have ho := hptOld ti htiOld
      change ∃ slotC cvC nP nF indO slO, _
      rw [ho.2.1, ho.2.2.1]
      exact hpCtor3 ti h1 htiOld
    · have htiEq : ti = ptIdx.toNat := by omega
      subst htiEq
      change ∃ slotC cvC nP nF indO slO, _
      rw [hptCC, hptNL, u32_or_zero, u32_or_zero, u32_ofNat_toNat (by omega)]
      exact ⟨slotC, cvC, cnP, cnF, indO, slO, by change ctx.findSlot? (let_ce3.keyOfCid cCid) = _; rw [hCtorKey]; exact hCtorSlot,
             by change ¬ isConIxEmptyKey (let_ce3.keyOfCid cCid); rw [hCtorKey]; exact hCtorNE, hCtorLps⟩
  have ha0OthTop : ∀ c : ConstId, c ≠ cid → cs'.aux0At c = cs3.aux0At c := fun c hne => by
    unfold ConstSoA.aux0At; dsimp only [cs', a0']
    cases okEta with
    | false => rfl
    | true => simp only [↓reduceIte]; rw [arr_getD_set_ne cs3.aux0 (fun h => hne (u32_eq_of_toNat_eq_fs h))]
  have hrec' : RecRuleEntrySpec ctx envAt ce' := by
    dsimp only [RecRuleEntrySpec]
    intro rc ri hrec hlo hhi hni hpl
    have hneCid : rc ≠ cid := fun he => by
      subst rc; change cmetaKind (cs3.meta0At cid) = ckindRec at hrec
      rw [hcidKind] at hrec; exact absurd hrec (by decide)
    change recRulesStart (cs'.aux1At rc) ≤ ri at hlo
    change ri < recRulesStart (cs'.aux1At rc) + recRulesCount (cs'.aux1At rc) at hhi
    rw [ha1Oth rc hneCid] at hlo hhi
    obtain ⟨cv, rules, rl, slotC', cvC', cnP', cnF', indO', slO', RT, Rhs,
            hvisR, hnlR, hfsC, hneC, hfindR, hcp, hnf, hleP, hleM, hsum, hfire, hpb, hsuf,
            hnoLR, hneRT, hdenR, hinstR, hnoLRhs, hneRhs, hdenRhs, hinstRhs⟩ :=
      hrec3 hrec hlo hhi hni hpl
    have ha0Rc : ce'.consts.aux0At rc = cs3.aux0At rc := ha0OthTop rc hneCid
    exact ⟨cv, rules, rl, slotC', cvC', cnP', cnF', indO', slO', RT, Rhs,
      fun lim hv => by rw [ha0Rc]; exact hvisR lim (hVisImp hv), hnlR, hfsC, hneC, hfindR, hcp, hnf,
      by rw [ha0Rc]; exact hleP, by rw [ha0Rc]; exact hleM, hsum,
      hfire, hpb, hsuf, hnoLR, hneRT, hDenSame hdenR (ConIxArena.ofEnv ce' 64 64) (env_ofEnv _ _ _),
      hinstR, hnoLRhs, hneRhs, hDenSame hdenRhs (ConIxArena.ofEnv ce' 64 64) (env_ofEnv _ _ _), hinstRhs⟩
  have hConstInfo' : ∀ {c lim : UInt32},
      cs'.isVisibleAt c lim = true → cs'.typeIdAt c ≠ nullHandle →
      ∃ (ci : ConstantInfo .anon) (TR : Expr .anon),
        (envAt lim).find? (ce'.keyOfCid c) = some ci ∧ ci.isTowerEntry = false ∧
        ci.toConstantVal.levelParams.length = (cmetaNumLvls (cs'.meta0At c)).toNat ∧
        NoLetE TR ∧ (∀ a : ConIxArena, a.env = ce' → ArenaInv a → ExprDenotes a (cs'.typeIdAt c) TR) ∧
        (∀ us : List Level, us.length = ci.toConstantVal.levelParams.length →
          TR.instantiateLevelParams (List.range us.length) us =
            ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) := by
    intro c lim hvis htyNe
    obtain ⟨ci, TR, hfind, hnt, hnl, hnoL, hden, hinst⟩ := hsim3.constInfo (hVisImp hvis) htyNe
    exact ⟨ci, TR, hfind, hnt, hnl, hnoL,
           fun a ha _ => hDenSame (hden (ConIxArena.ofEnv let_ce3 64 64) (env_ofEnv _ _ _) hOfEnv3) a ha, hinst⟩
  have haux1P' : ∀ c : ConstId, cmetaKind (cs'.meta0At c) ≠ ckindEmpty →
      let a1 := cs'.aux1At c
      a1 = (0 : UInt32) ∨ a1.toNat < pt'.structCid.size ∨ 16777216 ≤ a1.toNat := by
    intro c hne
    by_cases hcc : c = cid
    · subst c; right; left; rw [ha1Cid, hptIdxNat, hptSz']; omega
    · rw [ha1Oth c hcc]; rcases haux1P3 c hne with hz | hlt | hge
      · exact Or.inl hz
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr hge)
  refine ⟨⟨{
    envMono     := hsim3.envMono
    storeNoLetE := hsim3.storeNoLetE
    storeClosed := hsim3.storeClosed
    pinnedRoles := fun c r hr => hclean3.roles c r hr
    constInfo   := fun hvis htyNe => hConstInfo' hvis htyNe
    defnUnfold  := fun hvis hkd hunf hvalNe => by
      obtain ⟨cv, val, hint, VR, hfind, hnl, hnoL, hden, hinst⟩ :=
        hsim3.defnUnfold (hVisImp hvis) hkd hunf hvalNe
      exact ⟨cv, val, hint, VR, hfind, hnl, hnoL,
             fun a ha _ => hDenSame (hden (ConIxArena.ofEnv let_ce3 64 64) (env_ofEnv _ _ _) hOfEnv3) a ha, hinst⟩
    projTable   := fun {sc fieldIdx lim} hvis htblNe htblLt hfldLt => by
      by_cases hcc : sc = cid
      · subst sc
        have hdlLt : effDeclLim.toNat < lim.toNat := by
          unfold ConstSoA.isVisibleAt at hvis; simp only [Bool.and_eq_true] at hvis
          have h2 := hvis.2; change u32Lt (cs'.declLimitAt cid) lim = true at h2
          rw [hdlCid] at h2; exact (u32Lt_eq_true _ _).mp h2
        have h0u : (0 : UInt32).toNat = 0 := rfl
        have hpPos : 0 < pSlot.toNat := by
          apply Classical.byContradiction; intro h0; exact hpSlotNe0 (u32_eq_of_toNat_eq_fs (by omega))
        have h1u : (1 : UInt32).toNat = 1 := rfl
        have hpSub : (pSlot - (1 : UInt32)).toNat = pSlot.toNat - 1 := by
          rw [u32_sub_toNat_fs (by omega), h1u]
        have hpLe : pSlot.toNat ≤ lim.toNat := by
          have hge2 : (pSlot - (1 : UInt32)).toNat ≤ effDeclLim.toNat :=
            Nat.le_trans (u32Max_ge declLimEff (pSlot - (1 : UInt32))).2 (u32Max_ge _ (slotC - (1 : UInt32))).1
          omega
        have hfindP : (envAt lim).find? (projTableName (ce'.keyOfCid cid)) = some (.projInfo tbl.toProjTable) :=
          hctx.findSlot_find hpSlot hpSlotNe0 hpLe
        have hnfCid : ((pt'.numFields.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat = tbl.numFields := by
          rw [ha1Cid, hptNF, u32_or_zero, u32_ofNat_toNat (by omega), hBodySz, hBdSz]
        have hfiLt : fieldIdx.toNat < tbl.numFields := by
          rw [← hnfCid]; exact hfldLt
        have hfp : (envAt lim).findProj? (ce'.keyOfCid cid) fieldIdx.toNat = some (tbl.toProjTable.entry fieldIdx.toNat) := by
          unfold Ix.Kernel.Env.findProj?
          rw [hfindP]; change (if fieldIdx.toNat < tbl.numFields then some (tbl.toProjTable.entry fieldIdx.toNat) else none) = _
          simp only [hfiLt, ↓reduceIte]
        have hbdSpec := hBodies fieldIdx.toNat (by omega)
        have hgdSpec := hGuards fieldIdx.toNat (by omega)
        have hEntryBody : (tbl.toProjTable.entry fieldIdx.toNat).body = (tbl.bodies.getD fieldIdx.toNat HExpr.dummy).toExpr := by
          unfold Ix.Kernel.ProjTable.entry; dsimp only
          exact hProjTable_toProjTable_bodies_getD tbl (by omega)
        have hEntryGuard : (tbl.toProjTable.entry fieldIdx.toNat).fieldSort = tbl.guards[fieldIdx.toNat]'(by omega) := by
          unfold Ix.Kernel.ProjTable.entry Ix.Kernel.HProjTable.toProjTable; dsimp only
          simp [List.getD, show fieldIdx.toNat < tbl.guards.length by omega]
        have hnlCid : ((pt'.numLvls.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat = tbl.levelParams.length := by
          rw [ha1Cid, hptNL, u32_or_zero, u32_ofNat_toNat (by omega)]
        have hnpCid : ((pt'.numParams.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat = tbl.numParams := by
          rw [ha1Cid, hptNP, u32_or_zero, u32_ofNat_toNat (by omega)]
        have hccCid : ((pt'.ctorCid.getD (cs'.aux1At cid).toNat 0) ||| 0) = cCid := by
          rw [ha1Cid, hptCC, u32_or_zero]
        have hbsCid : ((pt'.bodyStart.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat = pt3.bodies.size := by
          rw [ha1Cid, u32_or_zero, hptBS]
        have hgsCid : ((pt'.guardStart.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat = pt3.guards.size := by
          rw [ha1Cid, u32_or_zero, hptGS]
        have hssCid : ((pt'.structSort.getD (cs'.aux1At cid).toNat 0) ||| 0) = sSortId := by
          rw [ha1Cid, hptSS, u32_or_zero]
        refine ⟨tbl.toProjTable.entry fieldIdx.toNat, cfkRenExpr tbl.levelParams (tbl.bodies.getD fieldIdx.toNat HExpr.dummy).toExpr,
          hfp,
          by change tbl.ctor = ce'.keyOfCid ((pt'.ctorCid.getD (cs'.aux1At cid).toNat 0) ||| 0)
             rw [hccCid]; exact hCtorKey.symm,
          by change tbl.numParams = ((pt'.numParams.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat; exact hnpCid.symm,
          by change tbl.numFields = ((pt'.numFields.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat; exact hnfCid.symm,
          by change ((pt'.numParams.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat +
               ((pt'.numFields.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat < 2 ^ 32
             rw [hnpCid, hnfCid]; exact hSumLt,
          by change tbl.levelParams.length = ((pt'.numLvls.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat; exact hnlCid.symm,
          fun a ha _ => ?_,
          cfkRenExpr_noLetE hbdSpec.2.1,
          fun a ha _ => by
            change ExprDenotes a ((pt'.bodies.getD (((pt'.bodyStart.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat + fieldIdx.toNat) nullHandle) ||| 0) _
            rw [hbsCid, hptBds fieldIdx.toNat (by omega), u32_or_zero]
            exact hDenSame hbdSpec.2.2.2 a ha,
          fun us hus => by
            change us.length = ((pt'.numLvls.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat at hus
            rw [hnlCid] at hus
            rw [hEntryBody]; exact cfkRenExpr_inst hLpsNd hus _ hbdSpec.1⟩
        refine ⟨cfkRenLvl tbl.levelParams (tbl.guards[fieldIdx.toNat]'(by omega)),
          by change LvlDenotes a ((pt'.guards.getD (((pt'.guardStart.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat + fieldIdx.toNat) 0) ||| 0) _
             rw [hgsCid, hptGds fieldIdx.toNat (by omega), u32_or_zero]
             exact hLvlSame hgdSpec.2 a ha,
          fun hze => ?_⟩
        have ⟨haz, hns⟩ := hSSortZ hze
        refine ⟨by change a.lvlIsAlwaysZero ((pt'.structSort.getD (cs'.aux1At cid).toNat 0) ||| 0) = true
                   rw [hssCid]; unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlFlags ConIxArena.lvlInfo
                   simp only [hns, Bool.false_eq_true, ↓reduceIte, ha, u32_or_zero]; exact haz,
                fun us hus => by
                  change us.length = ((pt'.numLvls.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat at hus
                  rw [hnlCid] at hus
                  rw [hEntryGuard, cfkRenLvl_subst_eq hLpsNd hus _ hgdSpec.1]
                  exact fun _ => rfl⟩
      · have hvis0 := hVisImp hvis
        have ha1Eq := ha1Oth sc hcc
        have hneS : cmetaKind (cs3.meta0At sc) ≠ ckindEmpty := by
          unfold ConstSoA.isVisibleAt at hvis0; simp only [Bool.and_eq_true] at hvis0
          intro he; have := hvis0.1.2; rw [he] at this; exact absurd this (by decide)
        have htblLt3 : (cs3.aux1At sc).toNat < pt3.structCid.size := by
          have hlt24 : (cs3.aux1At sc).toNat < 16777216 := by
            have h1 : (cs'.aux1At sc).toNat < pt'.structCid.size := htblLt
            rw [ha1Eq] at h1; omega
          rcases haux1P3 sc hneS with hz | hlt3 | hge24
          · exact absurd (ha1Eq.trans hz) htblNe
          · exact hlt3
          · omega
        have htiPos : 1 ≤ (cs3.aux1At sc).toNat := by
          have : (cs3.aux1At sc).toNat ≠ 0 := fun h => htblNe (ha1Eq.trans (u32_eq_of_toNat_eq_fs h))
          omega
        have ho := hptOld (cs3.aux1At sc).toNat htblLt3
        have hbg := hpwf3.2.2.2.2.2.2.2.2.2 (cs3.aux1At sc).toNat htiPos htblLt3
        have hnfEq : ((pt'.numFields.getD (cs'.aux1At sc).toNat 0) ||| 0) = ((pt3.numFields.getD (cs3.aux1At sc).toNat 0) ||| 0) := by
          rw [ha1Eq, ho.2.2.2.2.1]
        have hnpEq : ((pt'.numParams.getD (cs'.aux1At sc).toNat 0) ||| 0) = ((pt3.numParams.getD (cs3.aux1At sc).toNat 0) ||| 0) := by
          rw [ha1Eq, ho.2.2.2.1]
        have hnlEq : ((pt'.numLvls.getD (cs'.aux1At sc).toNat 0) ||| 0) = ((pt3.numLvls.getD (cs3.aux1At sc).toNat 0) ||| 0) := by
          rw [ha1Eq, ho.2.2.1]
        have hccEq : ((pt'.ctorCid.getD (cs'.aux1At sc).toNat 0) ||| 0) = ((pt3.ctorCid.getD (cs3.aux1At sc).toNat 0) ||| 0) := by
          rw [ha1Eq, ho.2.1]
        have hssEq : ((pt'.structSort.getD (cs'.aux1At sc).toNat 0) ||| 0) = ((pt3.structSort.getD (cs3.aux1At sc).toNat 0) ||| 0) := by
          rw [ha1Eq, ho.2.2.2.2.2.1]
        have hbsEq : ((pt'.bodyStart.getD (cs'.aux1At sc).toNat 0) ||| 0) = ((pt3.bodyStart.getD (cs3.aux1At sc).toNat 0) ||| 0) := by
          rw [ha1Eq, ho.2.2.2.2.2.2.1]
        have hgsEq : ((pt'.guardStart.getD (cs'.aux1At sc).toNat 0) ||| 0) = ((pt3.guardStart.getD (cs3.aux1At sc).toNat 0) ||| 0) := by
          rw [ha1Eq, ho.2.2.2.2.2.2.2]
        have hfldLt3 : fieldIdx.toNat < ((pt3.numFields.getD (cs3.aux1At sc).toNat 0) ||| 0).toNat := by
          change fieldIdx.toNat < ((pt'.numFields.getD (cs'.aux1At sc).toNat 0) ||| 0).toNat at hfldLt
          rw [hnfEq] at hfldLt; exact hfldLt
        obtain ⟨entry, BR, hfp, hctor, hnp, hnf, hsum, hnl, hguard, hnoL, hbody, hinst⟩ :=
          hsim3.projTable hvis0 (ha1Eq ▸ htblNe) htblLt3 hfldLt3
        obtain ⟨gL, hgL, hgZero⟩ := hguard (ConIxArena.ofEnv let_ce3 64 64) (env_ofEnv _ _ _) hOfEnv3
        refine ⟨entry, BR, hfp,
          by change entry.ctor = ce'.keyOfCid ((pt'.ctorCid.getD (cs'.aux1At sc).toNat 0) ||| 0); rw [hccEq]; exact hctor,
          by change entry.numParams = ((pt'.numParams.getD (cs'.aux1At sc).toNat 0) ||| 0).toNat; rw [hnpEq]; exact hnp,
          by change entry.numFields = ((pt'.numFields.getD (cs'.aux1At sc).toNat 0) ||| 0).toNat; rw [hnfEq]; exact hnf,
          by change ((pt'.numParams.getD (cs'.aux1At sc).toNat 0) ||| 0).toNat +
               ((pt'.numFields.getD (cs'.aux1At sc).toNat 0) ||| 0).toNat < 2 ^ 32; rw [hnpEq, hnfEq]; exact hsum,
          by change entry.levelParams.length = ((pt'.numLvls.getD (cs'.aux1At sc).toNat 0) ||| 0).toNat; rw [hnlEq]; exact hnl,
          fun a ha _ => ⟨gL,
            by change LvlDenotes a ((pt'.guards.getD (((pt'.guardStart.getD (cs'.aux1At sc).toNat 0) ||| 0).toNat + fieldIdx.toNat) 0) ||| 0) gL
               rw [hgsEq, hgdOld _ (by omega)]; exact hLvlSame hgL a ha,
            fun hze => let ⟨haz, hle⟩ := hgZero hze
              ⟨by change a.lvlIsAlwaysZero ((pt'.structSort.getD (cs'.aux1At sc).toNat 0) ||| 0) = true
                  rw [hssEq]; exact hLazSame haz a ha,
               fun us hus => hle us (by change us.length = ((pt'.numLvls.getD (cs'.aux1At sc).toNat 0) ||| 0).toNat at hus; rw [hnlEq] at hus; exact hus)⟩⟩,
          hnoL,
          fun a ha _ => by
            change ExprDenotes a ((pt'.bodies.getD (((pt'.bodyStart.getD (cs'.aux1At sc).toNat 0) ||| 0).toNat + fieldIdx.toNat) nullHandle) ||| 0) BR
            rw [hbsEq]
            have hbdEq : pt'.bodies.getD (((pt3.bodyStart.getD (cs3.aux1At sc).toNat 0) ||| 0).toNat + fieldIdx.toNat) nullHandle =
                pt3.bodies.getD (((pt3.bodyStart.getD (cs3.aux1At sc).toNat 0) ||| 0).toNat + fieldIdx.toNat) nullHandle :=
              hbdOld _ (by omega)
            rw [hbdEq]; exact hDenSame (hbody (ConIxArena.ofEnv let_ce3 64 64) (env_ofEnv _ _ _) hOfEnv3) a ha,
          fun us hus => hinst us (by change us.length = ((pt'.numLvls.getD (cs'.aux1At sc).toNat 0) ||| 0).toNat at hus; rw [hnlEq] at hus; exact hus)⟩
    projCtorInfo := fun {sc fieldIdx lim} hvis htblNe htblLt hfldLt hvisC => by
      have htiPos : 1 ≤ (cs'.aux1At sc).toNat := by
        have : (cs'.aux1At sc).toNat ≠ 0 := fun h => htblNe (u32_eq_of_toNat_eq_fs h)
        omega
      obtain ⟨slotC', cvC', nP', nF', indO', slO', hfsC, _, hnlC⟩ := hpCtor' (cs'.aux1At sc).toNat htiPos htblLt
      have hneMC : cmetaKind (cs3.meta0At ((pt'.ctorCid.getD (cs'.aux1At sc).toNat 0) ||| 0)) ≠ ckindEmpty := by
        have hv0 := hVisImp hvisC
        unfold ConstSoA.isVisibleAt at hv0; simp only [Bool.and_eq_true] at hv0
        intro he; have := hv0.1.2; rw [he] at this; exact absurd this (by decide)
      obtain ⟨ciC, CTR, hfindC, _, _, hnoLC, hdenC, hinstC⟩ :=
        hConstInfo' hvisC (hinstTyNe3 _ hneMC)
      have hciEq := hctx.findSlot_agree hfsC hfindC
      rw [hciEq] at hfindC hinstC
      exact ⟨cvC'.toConstantVal, nP', nF', CTR, hfindC, hnlC, hnoLC, hdenC,
             fun us hus => hinstC us (hus.trans hnlC.symm)⟩
    recRulePlain := fun {rc lim ri} hvis hrec hlo hhi hvisC hni hpl => by
      obtain ⟨cv, rules, rl, slotC', cvC', cnP', cnF', indO', slO', RT, Rhs,
              hvisR, hnlR, hfsC, _, hfindR, hcp, hnf, hleP, hleM, hsum, hfire, hpb, hsuf,
              hnoLR, _, hdenR, hinstR, hnoLRhs, _, hdenRhs, hinstRhs⟩ :=
        hrec' hrec hlo hhi hni hpl
      have hneMC : cmetaKind (cs3.meta0At ((rr3.ctorCid.getD ri 0) ||| 0)) ≠ ckindEmpty := by
        have hv0 := hVisImp hvisC
        unfold ConstSoA.isVisibleAt at hv0; simp only [Bool.and_eq_true] at hv0
        intro he; have := hv0.1.2; rw [he] at this; exact absurd this (by decide)
      obtain ⟨ciC, CTR, hfindC, _, hnlC, hnoLC, hdenC, hinstC⟩ :=
        hConstInfo' hvisC (hinstTyNe3 _ hneMC)
      have hciEq := hctx.findSlot_agree hfsC hfindC
      rw [hciEq] at hfindC hnlC hinstC
      exact ⟨cv, rules, rl, cvC'.toConstantVal, cnP', cnF', RT, CTR, Rhs,
        hvisR lim hvis, hnlR, hfindC, hnlC, hfindR, hcp, hnf, hleP, hleM, hsum, hfire, hpb, hsuf,
        hnoLR, fun a ha _ => exprDenotes_ofEnv_to_arena ha hdenR, hinstR,
        hnoLC, hdenC, hinstC,
        hnoLRhs, fun a ha _ => exprDenotes_ofEnv_to_arena ha hdenRhs, hinstRhs⟩
    proofFastConst := fun hvis hpf hus hnl hfn =>
      hsim3.proofFastConst (hVisImp hvis) hpf hus hnl hfn
    typeSortPropConst := fun hvis hpf har hnl hfn hna hdus =>
      hsim3.typeSortPropConst (hVisImp hvis) hpf har hnl hfn hna hdus
    indEta := fun {sc lim} hvis hkind heta _ _ hvisC _ _ _ _ => by
      have ha0Cid : cs'.aux0At cid = if okEta then (cs3.aux0At cid ||| indCapEta) else cs3.aux0At cid := by
        unfold ConstSoA.aux0At; dsimp only [cs', a0']
        cases okEta with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          rw [arr_getD_set_eq cs3.aux0 (by rw [hwfCs3.2.2.1]; exact hcidLt), u32_or_zero, u32_or_zero]
      have ha0Oth : ∀ c : ConstId, c ≠ cid → cs'.aux0At c = cs3.aux0At c := fun c hne => by
        unfold ConstSoA.aux0At; dsimp only [cs', a0']
        cases okEta with
        | false => rfl
        | true => simp only [↓reduceIte]; rw [arr_getD_set_ne cs3.aux0 (fun h => hne (u32_eq_of_toNat_eq_fs h))]
      have hindEta' : IndEtaEntrySpec ctx ce' := fun {s} hk he => by
        by_cases hcc : s = cid
        · subst s
          have hok : okEta = true := by
            cases hok0 : okEta with
            | true => rfl
            | false =>
              exfalso; rw [ha0Cid, hok0] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
              exact he hAux0NoEta
          obtain ⟨slotI, cvT, caps, hfsI, hEta, hEtaC, hEtaP, hEtaF, hcnP, hcnF, hLps, hNR1, hNR2⟩ := hEtaSpec hok
          refine ⟨by rw [ha1Cid, hptIdxNat]; have := hpwf3.1; omega,
            by rw [ha1Cid, hptIdxNat, hptSz']; omega,
            slotI, cvT, caps, slotC, cvC, indO, slO, hfsI, hEta,
            by change caps.etaCtor = some (let_ce3.keyOfCid ((pt'.ctorCid.getD (cs'.aux1At cid).toNat 0) ||| 0))
               rw [ha1Cid, hptCC, u32_or_zero, hCtorKey]; exact hEtaC,
            by change caps.etaParams = ((pt'.numParams.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat
               rw [ha1Cid, hptNP, u32_or_zero, u32_ofNat_toNat (by omega)]; exact hEtaP,
            by change caps.etaFields = ((pt'.numFields.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat
               rw [ha1Cid, hptNF, u32_or_zero, u32_ofNat_toNat (by omega), hBodySz, hBdSz]; exact hEtaF,
            hNR1,
            by change Ix.Kernel.reservedBasisNames.contains (let_ce3.keyOfCid ((pt'.ctorCid.getD (cs'.aux1At cid).toNat 0) ||| 0)) = false
               rw [ha1Cid, hptCC, u32_or_zero, hCtorKey]; exact hNR2,
            by change ctx.findSlot? (let_ce3.keyOfCid ((pt'.ctorCid.getD (cs'.aux1At cid).toNat 0) ||| 0)) =
                 some (slotC, .ctorInfo cvC ((pt'.numParams.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat
                   ((pt'.numFields.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat indO slO)
               rw [ha1Cid, hptCC, hptNP, hptNF, u32_or_zero, u32_or_zero, u32_or_zero,
                   u32_ofNat_toNat (by omega), u32_ofNat_toNat (by omega), hBodySz, hBdSz, hCtorKey, ← hcnP, ← hcnF]
               exact hCtorSlot,
            hLps⟩
        · have he3 : (cs3.aux0At s &&& indCapEta) ≠ (0 : UInt32) := by
            change (cs'.aux0At s &&& indCapEta) ≠ (0 : UInt32) at he; rwa [ha0Oth s hcc] at he
          obtain ⟨h1, hlt, slotI, cvT, caps, slotC', cvC', indO', slO', hfsI, hEta, hEtaC, hEtaP, hEtaF, hNR1, hNR2, hfsC, hLps⟩ :=
            hindEta3 hk he3
          have ho := hptOld (cs3.aux1At s).toNat hlt
          refine ⟨by change 1 ≤ (cs'.aux1At s).toNat; rw [ha1Oth s hcc]; exact h1,
            by change (cs'.aux1At s).toNat < pt'.structCid.size; rw [ha1Oth s hcc, hptSz']; exact Nat.lt_succ_of_lt hlt,
            slotI, cvT, caps, slotC', cvC', indO', slO', hfsI, hEta,
            by change caps.etaCtor = some (let_ce3.keyOfCid ((pt'.ctorCid.getD (cs'.aux1At s).toNat 0) ||| 0))
               rw [ha1Oth s hcc, ho.2.1]; exact hEtaC,
            by change caps.etaParams = ((pt'.numParams.getD (cs'.aux1At s).toNat 0) ||| 0).toNat
               rw [ha1Oth s hcc, ho.2.2.2.1]; exact hEtaP,
            by change caps.etaFields = ((pt'.numFields.getD (cs'.aux1At s).toNat 0) ||| 0).toNat
               rw [ha1Oth s hcc, ho.2.2.2.2.1]; exact hEtaF,
            hNR1,
            by change Ix.Kernel.reservedBasisNames.contains (let_ce3.keyOfCid ((pt'.ctorCid.getD (cs'.aux1At s).toNat 0) ||| 0)) = false
               rw [ha1Oth s hcc, ho.2.1]; exact hNR2,
            by change ctx.findSlot? (let_ce3.keyOfCid ((pt'.ctorCid.getD (cs'.aux1At s).toNat 0) ||| 0)) =
                 some (slotC', .ctorInfo cvC' ((pt'.numParams.getD (cs'.aux1At s).toNat 0) ||| 0).toNat
                   ((pt'.numFields.getD (cs'.aux1At s).toNat 0) ||| 0).toNat indO' slO')
               rw [ha1Oth s hcc, ho.2.1, ho.2.2.2.1, ho.2.2.2.2.1]; exact hfsC,
            hLps⟩
      obtain ⟨_, _, slotI, cvT, caps, slotC', cvC', indO', slO', hfsI, hEta, hEtaC, hEtaP, hEtaF, hNR1, hNR2, hfsC, hLps⟩ :=
        hindEta' hkind heta
      have hneMS : cmetaKind (cs3.meta0At sc) ≠ ckindEmpty := by
        have hv0 := hVisImp hvis; unfold ConstSoA.isVisibleAt at hv0; simp only [Bool.and_eq_true] at hv0
        intro he; have := hv0.1.2; rw [he] at this; exact absurd this (by decide)
      obtain ⟨ciI, ITR, hfindI, _, hnlI, hnoLI, hdenI, hinstI⟩ := hConstInfo' hvis (hinstTyNe3 sc hneMS)
      have hciIEq := hctx.findSlot_agree hfsI hfindI
      rw [hciIEq] at hfindI hnlI hinstI
      have hneMC : cmetaKind (cs3.meta0At ((pt'.ctorCid.getD (cs'.aux1At sc).toNat 0) ||| 0)) ≠ ckindEmpty := by
        have hv0 := hVisImp hvisC; unfold ConstSoA.isVisibleAt at hv0; simp only [Bool.and_eq_true] at hv0
        intro he; have := hv0.1.2; rw [he] at this; exact absurd this (by decide)
      obtain ⟨ciC, _, hfindC, _, _, _, _, _⟩ := hConstInfo' hvisC (hinstTyNe3 _ hneMC)
      have hciCEq := hctx.findSlot_agree hfsC hfindC
      rw [hciCEq] at hfindC
      exact ⟨cvT.toConstantVal, caps, cvC'.toConstantVal, ITR, hfindI, hnlI, hEta, hEtaC, hEtaP, hEtaF,
        hNR1, hNR2, hfindC, hLps, hnoLI, hdenI, hinstI⟩
    indUnitLike := fun {sc lim} hvis hneP hkind hunit => by
      have hunit3 : (cs3.aux0At sc &&& indCapUnitLike) ≠ (0 : UInt32) := by
        by_cases hcc : sc = cid
        · subst sc
          have ha0Cid : cs'.aux0At cid = if okEta then (cs3.aux0At cid ||| indCapEta) else cs3.aux0At cid := by
            unfold ConstSoA.aux0At; dsimp only [cs', a0']
            cases okEta with
            | false => rfl
            | true =>
              simp only [↓reduceIte]
              rw [arr_getD_set_eq cs3.aux0 (by rw [hwfCs3.2.2.1]; exact hcidLt), u32_or_zero, u32_or_zero]
          change (cs'.aux0At cid &&& indCapUnitLike) ≠ (0 : UInt32) at hunit
          rw [ha0Cid] at hunit
          cases okEta with
          | false => exact hunit
          | true =>
            simp only [↓reduceIte] at hunit
            have hdisj : ((cs3.aux0At cid ||| indCapEta) &&& indCapUnitLike) = (cs3.aux0At cid &&& indCapUnitLike) := by
              apply UInt32.eq_of_toBitVec_eq
              rw [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_and, BitVec.and_or_distrib_right]
              have hz : indCapEta.toBitVec &&& indCapUnitLike.toBitVec = 0#32 := by decide
              rw [hz, BitVec.or_zero]
            rwa [hdisj] at hunit
        · have ha0Oth : cs'.aux0At sc = cs3.aux0At sc := by
            unfold ConstSoA.aux0At; dsimp only [cs', a0']
            cases okEta with
            | false => rfl
            | true => simp only [↓reduceIte]; rw [arr_getD_set_ne cs3.aux0 (fun h => hcc (u32_eq_of_toNat_eq_fs h))]
          change (cs'.aux0At sc &&& indCapUnitLike) ≠ (0 : UInt32) at hunit
          rwa [ha0Oth] at hunit
      obtain ⟨cvT, caps, ITR, hfindI, hnlI, hUnit, hNR, hAr, hnoL, hden, hinst⟩ :=
        hsim3.indUnitLike (hVisImp hvis) hneP hkind hunit3
      exact ⟨cvT, caps, ITR, hfindI, hnlI, hUnit, hNR, hAr, hnoL,
        fun a ha _ => hDenSame (hden (ConIxArena.ofEnv let_ce3 64 64) (env_ofEnv _ _ _) hOfEnv3) a ha, hinst⟩
  }, fun _ _ heq => hinj3 heq, ⟨hce'.lvlClosed, hce'.exprClosed⟩⟩,
  hinj3, hclean', hem0', hce', hpwf', hpCtor', hrec', fun {s} hk he => by
    have ha0Cid : cs'.aux0At cid = if okEta then (cs3.aux0At cid ||| indCapEta) else cs3.aux0At cid := by
      unfold ConstSoA.aux0At; dsimp only [cs', a0']
      cases okEta with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        rw [arr_getD_set_eq cs3.aux0 (by rw [hwfCs3.2.2.1]; exact hcidLt), u32_or_zero, u32_or_zero]
    have ha0Oth : ∀ c : ConstId, c ≠ cid → cs'.aux0At c = cs3.aux0At c := fun c hne => by
      unfold ConstSoA.aux0At; dsimp only [cs', a0']
      cases okEta with
      | false => rfl
      | true => simp only [↓reduceIte]; rw [arr_getD_set_ne cs3.aux0 (fun h => hne (u32_eq_of_toNat_eq_fs h))]
    by_cases hcc : s = cid
    · subst s
      have hok : okEta = true := by
        cases hok0 : okEta with
        | true => rfl
        | false =>
          exfalso; rw [ha0Cid, hok0] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
          exact he hAux0NoEta
      obtain ⟨slotI, cvT, caps, hfsI, hEta, hEtaC, hEtaP, hEtaF, hcnP, hcnF, hLps, hNR1, hNR2⟩ := hEtaSpec hok
      refine ⟨by rw [ha1Cid, hptIdxNat]; have := hpwf3.1; omega,
        by rw [ha1Cid, hptIdxNat, hptSz']; omega,
        slotI, cvT, caps, slotC, cvC, indO, slO, hfsI, hEta,
        by change caps.etaCtor = some (let_ce3.keyOfCid ((pt'.ctorCid.getD (cs'.aux1At cid).toNat 0) ||| 0))
           rw [ha1Cid, hptCC, u32_or_zero, hCtorKey]; exact hEtaC,
        by change caps.etaParams = ((pt'.numParams.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat
           rw [ha1Cid, hptNP, u32_or_zero, u32_ofNat_toNat (by omega)]; exact hEtaP,
        by change caps.etaFields = ((pt'.numFields.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat
           rw [ha1Cid, hptNF, u32_or_zero, u32_ofNat_toNat (by omega), hBodySz, hBdSz]; exact hEtaF,
        hNR1,
        by change Ix.Kernel.reservedBasisNames.contains (let_ce3.keyOfCid ((pt'.ctorCid.getD (cs'.aux1At cid).toNat 0) ||| 0)) = false
           rw [ha1Cid, hptCC, u32_or_zero, hCtorKey]; exact hNR2,
        by change ctx.findSlot? (let_ce3.keyOfCid ((pt'.ctorCid.getD (cs'.aux1At cid).toNat 0) ||| 0)) =
             some (slotC, .ctorInfo cvC ((pt'.numParams.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat
               ((pt'.numFields.getD (cs'.aux1At cid).toNat 0) ||| 0).toNat indO slO)
           rw [ha1Cid, hptCC, hptNP, hptNF, u32_or_zero, u32_or_zero, u32_or_zero,
               u32_ofNat_toNat (by omega), u32_ofNat_toNat (by omega), hBodySz, hBdSz, hCtorKey, ← hcnP, ← hcnF]
           exact hCtorSlot,
        hLps⟩
    · have he3 : (cs3.aux0At s &&& indCapEta) ≠ (0 : UInt32) := by
        change (cs'.aux0At s &&& indCapEta) ≠ (0 : UInt32) at he; rwa [ha0Oth s hcc] at he
      obtain ⟨h1, hlt, slotI, cvT, caps, slotC', cvC', indO', slO', hfsI, hEta, hEtaC, hEtaP, hEtaF, hNR1, hNR2, hfsC, hLps⟩ :=
        hindEta3 hk he3
      have ho := hptOld (cs3.aux1At s).toNat hlt
      refine ⟨by change 1 ≤ (cs'.aux1At s).toNat; rw [ha1Oth s hcc]; exact h1,
        by change (cs'.aux1At s).toNat < pt'.structCid.size; rw [ha1Oth s hcc, hptSz']; exact Nat.lt_succ_of_lt hlt,
        slotI, cvT, caps, slotC', cvC', indO', slO', hfsI, hEta,
        by change caps.etaCtor = some (let_ce3.keyOfCid ((pt'.ctorCid.getD (cs'.aux1At s).toNat 0) ||| 0))
           rw [ha1Oth s hcc, ho.2.1]; exact hEtaC,
        by change caps.etaParams = ((pt'.numParams.getD (cs'.aux1At s).toNat 0) ||| 0).toNat
           rw [ha1Oth s hcc, ho.2.2.2.1]; exact hEtaP,
        by change caps.etaFields = ((pt'.numFields.getD (cs'.aux1At s).toNat 0) ||| 0).toNat
           rw [ha1Oth s hcc, ho.2.2.2.2.1]; exact hEtaF,
        hNR1,
        by change Ix.Kernel.reservedBasisNames.contains (let_ce3.keyOfCid ((pt'.ctorCid.getD (cs'.aux1At s).toNat 0) ||| 0)) = false
           rw [ha1Oth s hcc, ho.2.1]; exact hNR2,
        by change ctx.findSlot? (let_ce3.keyOfCid ((pt'.ctorCid.getD (cs'.aux1At s).toNat 0) ||| 0)) =
             some (slotC', .ctorInfo cvC' ((pt'.numParams.getD (cs'.aux1At s).toNat 0) ||| 0).toNat
               ((pt'.numFields.getD (cs'.aux1At s).toNat 0) ||| 0).toNat indO' slO')
           rw [ha1Oth s hcc, ho.2.1, ho.2.2.2.1, ho.2.2.2.2.1]; exact hfsC,
        hLps⟩, haux1P'⟩

/-! ## Section 5: 4-Way Mutual Induction (`cfkMirrorConst`, `cfkInternProjBodies`, `cfkInternRecRules`, `cfkInternEnvExpr`) -/

private theorem cfkMirrorInv_of_markFailed {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ceilLim : Nat} {ce0 ce : ConIxEnv} {km0 km : CfkKeyMap} {nuc0 nuc cid : ConstId}
    {enm : HExprScratchMemo} {k : Key .anon}
    (hinv : CfkMirrorInv ctx envAt ce km nuc enm)
    (hAbsent0 : km0.getRaw k = notFound32)
    (hstep : CfkStepRel ctx ceilLim ce0 km0 nuc0 ce km nuc)
    (hkAt : km.getRaw k = cid) (hcidNF : cid ≠ notFound32)
    (hEmp : cmetaKind (ce.consts.meta0At cid) = ckindEmpty)
    (hkNE : ¬ isConIxEmptyKey k) :
    CfkMirrorInv ctx envAt ce (km.insert k cfkFailedCid32) nuc enm ∧
    CfkStepRel ctx ceilLim ce0 km0 nuc0 ce (km.insert k cfkFailedCid32) nuc := by
  have hflNF : cfkFailedCid32 ≠ notFound32 := by decide
  have hins := cfkKeyMap_insert_spec hinv.kmWF k cfkFailedCid32 hflNF
    (Nat.le_trans hinv.kmLenLeNuc hinv.nucLeMax)
  dsimp only at hins
  obtain ⟨hkmWF', _, hLenSame, _, hAtK, hOth⟩ := hins
  have hLenEq : (km.insert k cfkFailedCid32).len = km.len := hLenSame (hkAt ▸ hcidNF)
  refine ⟨{
    envInv     := hinv.envInv
    keysClean  := hinv.keysClean
    emptyMeta0 := hinv.emptyMeta0
    globalInj  := hinv.globalInj
    fastSim    := hinv.fastSim
    projWF     := hinv.projWF
    recWF      := hinv.recWF
    projCtorSp := hinv.projCtorSp
    recRuleSp  := hinv.recRuleSp
    indEtaSp   := hinv.indEtaSp
    aux1ProjBd := hinv.aux1ProjBd
    aux1RecBd  := hinv.aux1RecBd
    nucGe64    := hinv.nucGe64
    nucLeMax   := hinv.nucLeMax
    kmWF       := hkmWF'
    kmLenLeNuc := hLenEq ▸ hinv.kmLenLeNuc
    kmNoEmpty  := fun k' hem => by
      have hne : k' ≠ k := fun he => hkNE (he ▸ hem)
      rw [hOth k' hne]; exact hinv.kmNoEmpty k' hem
    kmSound    := fun k' hnf hfl => by
      by_cases he : k' = k
      · subst he; rw [hAtK] at hfl; exact absurd rfl hfl
      · rw [hOth k' he] at hnf hfl ⊢; exact hinv.kmSound k' hnf hfl
    slotBound  := fun c hneK hnr => by
      by_cases he : ce.keyOfCid c = k
      · rw [he, hAtK]; exact hflNF
      · rw [hOth _ he]; exact hinv.slotBound c hneK hnr
    instBound  := fun c hneM => by
      have hbd := hinv.instBound c hneM
      have hneKey : ce.keyOfCid c ≠ k := fun he => by
        have hcEq : c = cid := by rw [← hbd.1, he, hkAt]
        exact hneM (hcEq ▸ hEmp)
      rw [hOth _ hneKey]; exact hbd
    unalloc    := hinv.unalloc
    enmInv     := hinv.enmInv
  }, {
    envExt       := hstep.envExt
    nucLe        := hstep.nucLe
    kmMono       := fun k' hne => by
      have hneK : k' ≠ k := fun he => hne (he ▸ hAbsent0)
      rw [hOth k' hneK]; exact hstep.kmMono k' hne
    inProg       := hstep.inProg
    natSuccNoNew := hstep.natSuccNoNew
  }⟩

private theorem cfkMirrorInv_of_sameConsts_envExt {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ceilLim : Nat} {ce ce' : ConIxEnv} {km : CfkKeyMap} {nuc : ConstId} {enm : HExprScratchMemo}
    (hctx : CfkCtxSpec ctx envAt)
    (hinv : CfkMirrorInv ctx envAt ce km nuc enm)
    (hext : ConIxEnvExt ce ce') (hce' : EnvSoAInv ce')
    (hcs : ce'.consts = ce.consts) (hrr : ce'.recRules = ce.recRules)
    (hpt : ce'.projTbls = ce.projTbls) (hks : ce'.constKeys = ce.constKeys) :
    CfkMirrorInv ctx envAt ce' km nuc enm ∧
    CfkStepRel ctx ceilLim ce km nuc ce' km nuc := by
  have hkeyAll : ∀ c : ConstId, ce'.keyOfCid c = ce.keyOfCid c := fun c => by
    unfold ConIxEnv.keyOfCid; rw [hks]
  have hclean' : ConIxEnvKeysClean ce' :=
    ⟨fun c h => by rw [hkeyAll] at h ⊢; exact hinv.keysClean.emptyIdx c h,
     fun c r hr => by rw [hkeyAll]; exact hinv.keysClean.roles c r hr,
     fun c r hr => by rw [hks]; exact hinv.keysClean.rolesInBounds c r hr,
     fun c hlt hne => by rw [hkeyAll]; exact hinv.keysClean.instNonEmpty c (hcs ▸ hlt) (hcs ▸ hne)⟩
  have hem0' : ConIxEnvEmptyMetaZero ce' := fun c h => by rw [hcs] at h ⊢; exact hinv.emptyMeta0 c h
  have hinj' : GlobalKeyInj ce' := fun h => hinv.globalInj (by rw [← hkeyAll, ← hkeyAll]; exact h)
  have hsim' := fastEnvSim_of_ext_sameConsts hctx hinv.envInv hinv.keysClean hinv.fastSim
    hinv.projWF (hpt ▸ hinv.projWF) hinv.aux1ProjBd hinv.aux1RecBd hext hcs hce' hclean' hinj'
  refine ⟨{
    envInv     := hce'
    keysClean  := hclean'
    emptyMeta0 := hem0'
    globalInj  := hinj'
    fastSim    := hsim'
    projWF     := hpt ▸ hinv.projWF
    recWF      := hrr ▸ hinv.recWF
    projCtorSp := fun ti h1 hlt => by
      rw [hpt] at hlt ⊢
      obtain ⟨slotC, cvC, nP, nF, indO, slO, hfs, hne, hnl⟩ := hinv.projCtorSp ti h1 hlt
      exact ⟨slotC, cvC, nP, nF, indO, slO, by rw [hkeyAll]; exact hfs, by rw [hkeyAll]; exact hne, hnl⟩
    recRuleSp  := by
      dsimp only [RecRuleEntrySpec]
      intro rc ri hrec hlo hhi hni hpl
      rw [hcs] at hrec hlo hhi; rw [hrr] at hni hpl ⊢
      obtain ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RT, Rhs,
              hvisR, hnlR, hfsC, hneC, hfindR, hcp, hnf, hleP, hleM, hsum, hfire, hpb, hsuf,
              hnoLR, hneRT, hdenR, hinstR, hnoLRhs, hneRhs, hdenRhs, hinstRhs⟩ :=
        hinv.recRuleSp hrec hlo hhi hni hpl
      refine ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RT, Rhs,
        fun lim hv => by rw [hkeyAll, hcs]; exact hvisR lim (hcs ▸ hv),
        by rw [hcs]; exact hnlR, by rw [hkeyAll]; exact hfsC, by rw [hkeyAll]; exact hneC,
        by rw [hkeyAll]; exact hfindR, hcp, hnf, by rw [hcs]; exact hleP, by rw [hcs]; exact hleM,
        hsum, hfire, hpb, hsuf, hnoLR, hneRT,
        by rw [hcs]; exact exprDenotes_of_envExt_noEmptyKeys (a₁ := ConIxArena.ofEnv ce 64 64)
             (a₂ := ConIxArena.ofEnv ce' 64 64) (by simpa [env_ofEnv] using hext)
             (by simpa [env_ofEnv] using hinv.keysClean) rfl rfl hdenR hneRT,
        hinstR, hnoLRhs, hneRhs,
        exprDenotes_of_envExt_noEmptyKeys (a₁ := ConIxArena.ofEnv ce 64 64)
          (a₂ := ConIxArena.ofEnv ce' 64 64) (by simpa [env_ofEnv] using hext)
          (by simpa [env_ofEnv] using hinv.keysClean) rfl rfl hdenRhs hneRhs,
        hinstRhs⟩
    indEtaSp   := fun {sc} hkind heta => by
      rw [hcs] at hkind heta ⊢; rw [hpt]
      obtain ⟨h1, hlt, slotI, cvT, caps, slotC, cvC, indO, slO, hfsI, hEta, hEtaC, hEtaP, hEtaF, hNR1, hNR2, hfsC, hLps⟩ :=
        hinv.indEtaSp hkind heta
      exact ⟨h1, hlt, slotI, cvT, caps, slotC, cvC, indO, slO,
        by rw [hkeyAll]; exact hfsI, hEta, by rw [hkeyAll]; exact hEtaC,
        hEtaP, hEtaF, by rw [hkeyAll]; exact hNR1, by rw [hkeyAll]; exact hNR2,
        by rw [hkeyAll]; exact hfsC, hLps⟩
    aux1ProjBd := fun c hne => by rw [hcs, hpt]; exact hinv.aux1ProjBd c (hcs ▸ hne)
    aux1RecBd  := fun c hrec => by rw [hcs, hrr]; exact hinv.aux1RecBd c (hcs ▸ hrec)
    nucGe64    := hinv.nucGe64
    nucLeMax   := hinv.nucLeMax
    kmWF       := hinv.kmWF
    kmLenLeNuc := hinv.kmLenLeNuc
    kmNoEmpty  := hinv.kmNoEmpty
    kmSound    := fun k' hnf hfl => by
      obtain ⟨hkc, hne, hlt⟩ := hinv.kmSound k' hnf hfl
      exact ⟨(hkeyAll _).trans hkc, hne, hlt⟩
    slotBound  := fun c hne hnr => by rw [hkeyAll] at hne ⊢; exact hinv.slotBound c hne hnr
    instBound  := fun c hne => by rw [hkeyAll, hcs]; exact hinv.instBound c (hcs ▸ hne)
    unalloc    := fun c hge => by rw [hcs, hkeyAll]; exact hinv.unalloc c hge
    enmInv     := hExprScratchMemoInv_mono hinv.enmInv (fun _ _ _ hp => envMemoPred_of_ext hext hinv.keysClean hp)
  }, ⟨hext, Nat.le_refl _, fun _ _ => rfl, fun c he _ => by rw [hcs]; exact he, fun _ lim => by rw [hcs]⟩⟩

private theorem cfkMirrorInv_of_enmInsert {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ce : ConIxEnv} {km : CfkKeyMap} {nuc : ConstId} {enm : HExprScratchMemo}
    {lps : List LevelParam} {lpsTag : UInt64} {e : HExpr .anon} {id : ExprId}
    (hinv : CfkMirrorInv ctx envAt ce km nuc enm)
    (hTag : lpsTag = cfkPackLpsTag lps)
    (hDef : e.toExpr.allLevelParamsDefined lps = true)
    (hNoL : NoLetE e.toExpr) (hNE : ExprNoEmptyKeys e.toExpr)
    (hDen : ExprDenotes (ConIxArena.ofEnv ce 64 64) id (cfkRenExpr lps e.toExpr)) :
    CfkMirrorInv ctx envAt ce km nuc
      (if lpsTag != (0xFFFFFFFFFFFFFFFF : UInt64) then enm.insert e lpsTag id (1 : UInt32) false else enm) := by
  cases hcm : (lpsTag != (0xFFFFFFFFFFFFFFFF : UInt64)) with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv
  | true =>
    simp only [↓reduceIte]
    have hTagNe : lpsTag ≠ (0xFFFFFFFFFFFFFFFF : UInt64) := fun h => by
      rw [h] at hcm; exact absurd hcm (by decide)
    have hpk := cfkPackLpsTag_spec lps (hTag ▸ hTagNe)
    rw [← hTag] at hpk
    have hidNF : id ≠ notFound32 := fun h => by
      have ⟨_, _, hlt⟩ := (ofEnv_realExpr_iff 64 64 id).mp hDen.real
      have hmax := hinv.envInv.pagesInv.totalLtMax
      have hmaxV : maxPhaseAHandles = 2 ^ 29 := by decide
      have hnfV : notFound32.toNat = 4294967295 := by decide
      rw [h] at hlt; omega
    have hPred : EnvMemoPred ce e ((lpsTag &&& keyMask63) ||| (0 : UInt64)) id := by
      unfold EnvMemoPred; rw [hpk.1, hpk.2]; exact ⟨hDef, hNoL, hNE, hDen⟩
    exact { hinv with enmInv := hExprScratchMemo_insert_inv hinv.enmInv e lpsTag id false hidNF hPred }

private theorem cfkMirrorInv_of_appendRecRules {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ceilLim : Nat} {ce : ConIxEnv} {km : CfkKeyMap} {nuc : ConstId} {enm : HExprScratchMemo}
    {buf : RecRuleSoA}
    (hctx : CfkCtxSpec ctx envAt)
    (hinv : CfkMirrorInv ctx envAt ce km nuc enm) (hbufWF : RecRuleSoAWF buf) :
    let ce' : ConIxEnv := { ce with recRules := cfkAppendRecRules ce.recRules buf }
    CfkMirrorInv ctx envAt ce' km nuc enm ∧
    CfkStepRel ctx ceilLim ce km nuc ce' km nuc := by
  have happ := cfkAppendRecRules_spec hinv.recWF hbufWF
  dsimp only at happ
  let ce' : ConIxEnv := { ce with recRules := cfkAppendRecRules ce.recRules buf }
  have hext : ConIxEnvExt ce ce' :=
    { ConIxEnvExt.refl ce with
      recRulesLe := by dsimp [ce']; omega
      recRulesAgree := fun i hi => happ.2.2.1 i hi }
  have hce' : EnvSoAInv ce' := envSoAInv_of_same_lvls_exprs_keys hinv.envInv rfl rfl rfl rfl hinv.envInv.wf.2.2.2.2.2.2.2
  have hclean' : ConIxEnvKeysClean ce' :=
    ⟨hinv.keysClean.emptyIdx, hinv.keysClean.roles, hinv.keysClean.rolesInBounds, hinv.keysClean.instNonEmpty⟩
  have hem0' : ConIxEnvEmptyMetaZero ce' := hinv.emptyMeta0
  have hinj' : GlobalKeyInj ce' := hinv.globalInj
  have hsim' := fastEnvSim_of_ext_sameConsts (ce₂ := ce') hctx hinv.envInv hinv.keysClean hinv.fastSim
    hinv.projWF hinv.projWF hinv.aux1ProjBd hinv.aux1RecBd hext rfl hce' hclean' hinj'
  refine ⟨{
    envInv     := hce'
    keysClean  := hclean'
    emptyMeta0 := hem0'
    globalInj  := hinj'
    fastSim    := hsim'
    projWF     := hinv.projWF
    recWF      := happ.2.1
    projCtorSp := hinv.projCtorSp
    recRuleSp  := by
      dsimp only [RecRuleEntrySpec]
      intro rc ri hrec hlo hhi hni hpl
      have hriLt : ri < ce.recRules.size := by have := hinv.aux1RecBd rc hrec; omega
      have hag := happ.2.2.1 ri hriLt
      rw [hag.2.2.2.2] at hni hpl
      obtain ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RT, Rhs,
              hvisR, hnlR, hfsC, hneC, hfindR, hcp, hnf, hleP, hleM, hsum, hfire, hpb, hsuf,
              hnoLR, hneRT, hdenR, hinstR, hnoLRhs, hneRhs, hdenRhs, hinstRhs⟩ :=
        hinv.recRuleSp hrec hlo hhi hni hpl
      exact ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RT, Rhs,
        hvisR, hnlR, by rw [hag.1]; exact hfsC, by rw [hag.1]; exact hneC,
        by rw [hag.1]; exact hfindR, by rw [hag.2.1]; exact hcp, by rw [hag.2.2.1]; exact hnf,
        by rw [hag.2.1]; exact hleP, hleM, by rw [hag.2.1, hag.2.2.1]; exact hsum,
        hfire, by rw [hag.2.2.2.2]; exact hpb, hsuf,
        hnoLR, hneRT, exprDenotes_of_extLvls_sameExprsKeys (ce₁ := ce) (ce₂ := ce')
          (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl, rfl⟩) rfl (fun _ => rfl) hdenR,
        hinstR, hnoLRhs, hneRhs,
        by rw [hag.2.2.2.1]; exact exprDenotes_of_extLvls_sameExprsKeys (ce₁ := ce) (ce₂ := ce')
             (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl, rfl⟩) rfl (fun _ => rfl) hdenRhs,
        hinstRhs⟩
    indEtaSp   := hinv.indEtaSp
    aux1ProjBd := hinv.aux1ProjBd
    aux1RecBd  := fun c hrec => by have := hinv.aux1RecBd c hrec; dsimp [ce']; omega
    nucGe64    := hinv.nucGe64
    nucLeMax   := hinv.nucLeMax
    kmWF       := hinv.kmWF
    kmLenLeNuc := hinv.kmLenLeNuc
    kmNoEmpty  := hinv.kmNoEmpty
    kmSound    := hinv.kmSound
    slotBound  := hinv.slotBound
    instBound  := hinv.instBound
    unalloc    := hinv.unalloc
    enmInv     := hExprScratchMemoInv_mono hinv.enmInv (fun _ _ _ hp => envMemoPred_of_ext hext hinv.keysClean hp)
  }, ⟨hext, Nat.le_refl _, fun _ _ => rfl, fun _ he _ => he, fun _ _ => rfl⟩⟩

private theorem cfkMirrorInv_of_installConst {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ceilLim : Nat} {ce0 ce : ConIxEnv} {km0 km : CfkKeyMap} {nuc0 nuc cid : ConstId}
    {enm : HExprScratchMemo} {key : Key .anon}
    {kind hintKind : UInt32} {canUnfold : Bool} {numLvls typeId valId aux0 aux1 declLim slot : UInt32}
    {hci : HConstInfo .anon} {TyRaw : Expr .anon}
    (hctx : CfkCtxSpec ctx envAt)
    (hnoE0 : ∀ k, isConIxEmptyKey k → km0.getRaw k = notFound32)
    (hinv : CfkMirrorInv ctx envAt ce km nuc enm)
    (hAbsent0 : km0.getRaw key = notFound32)
    (hnuc0Lt : nuc0.toNat < 268435456)
    (hstep : CfkStepRel ctx ceilLim ce0 km0 nuc0 ce km nuc)
    (hSlotLeCeil : Nat.ble slot.toNat ceilLim = true)
    (hkAt : km.getRaw key = cid) (hcidNF : cid ≠ notFound32) (hcidFL : cid ≠ cfkFailedCid32)
    (hkNE : ¬ isConIxEmptyKey key) (hSlotKey : ce.keyOfCid cid = key)
    (hRoleOk : ∀ r : Role, cidToRole? cid = some r → key = .role r)
    (hSlotEmpty : cmetaKind (ce.consts.meta0At cid) = ckindEmpty)
    (hSlotEmpty0 : cmetaKind (ce0.consts.meta0At cid) = ckindEmpty)
    (hCidLtNuc : cidToRole? cid = none → cid.toNat < nuc.toNat)
    (hKindLt : kind.toNat < 8) (hKindNe0 : kind ≠ ckindEmpty) (hNumLvlsLt : numLvls.toNat < 64)
    (hSlot : ctx.findSlot? key = some (slot, hci)) (hSlotNe0 : slot ≠ (0 : UInt32))
    (hDeclLim : declLim = slot - (1 : UInt32))
    (hNotTower : hci.toConstInfo.isTowerEntry = false)
    (hLpsLen : hci.toConstInfo.toConstantVal.levelParams.length = numLvls.toNat)
    (hTyDen : ExprDenotes (ConIxArena.ofEnv ce 64 64) typeId TyRaw)
    (hTyNoLet : NoLetE TyRaw) (hTyNE : ExprNoEmptyKeys TyRaw)
    (hTyInst : ∀ us : List Level, us.length = numLvls.toNat →
      TyRaw.instantiateLevelParams (List.range us.length) us =
        hci.toConstInfo.toConstantVal.type.instantiateLevelParams hci.toConstInfo.toConstantVal.levelParams us)
    (hAux1New : aux1 = (0 : UInt32) ∨ 16777216 ≤ aux1.toNat)
    (hAux1RecNew : kind = ckindRec → recRulesStart aux1 + recRulesCount aux1 ≤ ce.recRules.size)
    (hDefnSpec : kind = ckindDefn → canUnfold = true →
      ∃ (cv : ConstantVal .anon) (val : Expr .anon) (hint : Ix.Kernel.ReducibilityHint) (ValRaw : Expr .anon),
        hci.toConstInfo = .defnInfo cv val hint ∧
        NoLetE ValRaw ∧ ExprNoEmptyKeys ValRaw ∧
        ExprDenotes (ConIxArena.ofEnv ce 64 64) valId ValRaw ∧
        (∀ us : List Level, us.length = cv.levelParams.length →
          ValRaw.instantiateLevelParams (List.range us.length) us =
            val.instantiateLevelParams cv.levelParams us))
    (hRecSpec : kind = ckindRec → ∀ {ri : Nat},
      recRulesStart aux1 ≤ ri → ri < recRulesStart aux1 + recRulesCount aux1 →
      let ctorCid := (ce.recRules.ctorCid.getD ri 0) ||| 0
      let rFlags := (ce.recRules.flags.getD ri 0) ||| 0
      let ctorParams := (ce.recRules.ctorParams.getD ri 0) ||| 0
      let nfields := (ce.recRules.nfields.getD ri 0) ||| 0
      let rhsRaw := (ce.recRules.rhs.getD ri nullHandle) ||| 0
      (rFlags &&& rflagInert) = (0 : UInt32) → (rFlags &&& rflagPlain) ≠ (0 : UInt32) →
      ∃ (cv : ConstantVal .anon) (rules : List (RecRule .anon)) (rl : RecRule .anon)
        (slotC : UInt32) (cvC : Ix.Kernel.HConstantVal .anon) (cnP cnF : Nat)
        (indO : Option (Key .anon)) (slO : Bool) (RhsRaw : Expr .anon),
        hci.toConstInfo = .recInfo cv (hi16 aux0).toNat (lo16 aux0).toNat rules ∧
        ctx.findSlot? (ce.keyOfCid ctorCid) = some (slotC, .ctorInfo cvC cnP cnF indO slO) ∧
        ¬ isConIxEmptyKey (ce.keyOfCid ctorCid) ∧
        rules.find? (fun r' => r'.ctor == ce.keyOfCid ctorCid) = some rl ∧
        rl.ctorParams = ctorParams.toNat ∧ rl.nfields = nfields.toNat ∧
        ctorParams.toNat ≤ (lo16 aux0).toNat ∧ (lo16 aux0).toNat ≤ (hi16 aux0).toNat ∧
        ctorParams.toNat + nfields.toNat < 2 ^ 32 ∧ rl.fire = .plain ∧
        ((rFlags &&& rflagParamsBlind) ≠ (0 : UInt32) → rl.paramsBlind = true) ∧
        (cvC.levelParams.length ≤ cv.levelParams.length →
          cv.levelParams.length - cvC.levelParams.length ≤ 1 →
          ∀ (us : List Level), us.length = cv.levelParams.length →
          ∀ (j : Nat) (hj : j < cvC.levelParams.length),
            Level.subst cv.levelParams us (.param cvC.levelParams[j]) =
              us[cv.levelParams.length - cvC.levelParams.length + j]!) ∧
        NoLetE RhsRaw ∧ ExprNoEmptyKeys RhsRaw ∧
        ExprDenotes (ConIxArena.ofEnv ce 64 64) rhsRaw RhsRaw ∧
        (∀ us : List Level, us.length = cv.levelParams.length →
          RhsRaw.instantiateLevelParams (List.range us.length) us =
            rl.rhs.instantiateLevelParams cv.levelParams us))
    (declLimEff : UInt32)
    (hEffGe : (cfkEffDeclLimForTy ce typeId declLim).toNat ≤ declLimEff.toNat)
    (hIndEtaZero : kind = ckindInd → (aux0 &&& indCapEta) = (0 : UInt32))
    (hIndUnitSpec : kind = ckindInd → (aux0 &&& indCapUnitLike) ≠ (0 : UInt32) →
      ∃ (cvT : ConstantVal .anon) (caps : Ix.Kernel.IndCaps .anon),
        hci.toConstInfo = .indInfo cvT caps ∧
        caps.unitlike = true ∧
        Ix.Kernel.reservedBasisNames.contains key = false ∧
        (∀ (us : List Level) (args : List (Expr .anon)) (u : Level),
          us.length = cvT.levelParams.length →
          piResidual (cvT.type.instantiateLevelParams cvT.levelParams us) args = some (.sort u) →
          args.length = caps.unitParams)) :
    let ce' := installConstWithMasks ce cid key kind hintKind canUnfold numLvls
      typeId valId aux0 aux1 declLimEff 0 0 0
    CfkMirrorInv ctx envAt ce' km nuc enm ∧
    CfkStepRel ctx ceilLim ce0 km0 nuc0 ce' km nuc ∧
    ce'.keyOfCid cid = key ∧ cid.toNat < ce'.consts.size ∧
    cmetaKind (ce'.consts.meta0At cid) = kind ∧
    ce'.consts.declLimitAt cid = declLimEff := by
  let ce' := installConstWithMasks ce cid key kind hintKind canUnfold numLvls
    typeId valId aux0 aux1 declLimEff 0 0 0
  have hfs := fastEnvSim_of_installConst (hintKind := hintKind) hctx hinv.envInv hinv.keysClean hinv.emptyMeta0
    hinv.globalInj hinv.fastSim hinv.projWF hinv.projCtorSp hinv.recRuleSp hinv.indEtaSp
    (fun c hne => (hinv.instBound c hne).2) hkNE hSlotKey hRoleOk hSlotEmpty hKindLt hKindNe0 hNumLvlsLt
    hSlot hSlotNe0 hDeclLim hNotTower hLpsLen hTyDen hTyNoLet hTyNE hTyInst hAux1New hDefnSpec hRecSpec
    hIndEtaZero hIndUnitSpec declLimEff hEffGe
  have hinst := installConstWithMasks_spec ce cid key kind hintKind canUnfold numLvls
    typeId valId aux0 aux1 declLimEff 0 0 0 hinv.envInv hinv.keysClean hinv.emptyMeta0
    hkNE (Or.inr hSlotKey) hRoleOk hSlotEmpty hKindLt hKindNe0 hNumLvlsLt hTyDen
  dsimp only at hfs hinst
  obtain ⟨hsim', hinj', hext, hclean', hem0', hce', hpCtor', hrec', hindEta'⟩ := hfs
  obtain ⟨_, _, hrr, hpt, _, _, hcsLe, hcidLt', hkeyCid, hkeyOth, hKindCid, _, _, _, _,
          hTyCid, _, _, hA1Cid, hDlCid, _, hOthCs, hNewCs, _, _, _, _⟩ := hinst
  have hkeyAll : ∀ c : ConstId, ce'.keyOfCid c = ce.keyOfCid c := fun c => by
    by_cases hcc : c = cid
    · subst c; exact hkeyCid.trans hSlotKey.symm
    · exact hkeyOth c hcc
  have hTyNeNull : typeId ≠ nullHandle := fun h => by
    have ⟨_, hne0, _⟩ := (ofEnv_realExpr_iff 64 64 typeId).mp hTyDen.real
    rw [h] at hne0; exact absurd hne0 (by decide)
  have h64u : cidFirstUser.toNat = 64 := by decide
  have hCidLtNucAll : cid.toNat < nuc.toNat := by
    cases hcr : cidToRole? cid with
    | some r => have := cidToRole?_lt_50 hcr; have := hinv.nucGe64; omega
    | none => exact hCidLtNuc hcr
  have hCidNeOfInProg : ∀ c : ConstId, km0.getRaw (ce0.keyOfCid c) ≠ notFound32 → c ≠ cid := by
    intro c hne0 heq
    subst c
    have hneKey0 : ¬ isConIxEmptyKey (ce0.keyOfCid cid) := fun hem => hne0 (hnoE0 _ hem)
    have hkEq : ce.keyOfCid cid = ce0.keyOfCid cid := hstep.envExt.keysAgree cid hneKey0
    rw [hSlotKey] at hkEq; rw [← hkEq] at hne0; exact hne0 hAbsent0
  have hCidNeNatSucc :
      CfkNatSuccClosed ctx ceilLim ce0 km0 nuc0 → cid ≠ cidNatSucc := by
    intro hns heq
    subst heq
    have hcrNS : cidToRole? cidNatSucc = some .natSucc := by decide
    have hkNS : key = .role .natSucc := hRoleOk .natSucc hcrNS
    rcases hns with h1 | h2 | h3 | ⟨hci0, h4⟩ | h5
    · exact h1 hSlotEmpty0
    · rw [hkNS] at hAbsent0; exact h2 hAbsent0
    · have hfl := finalHEnv_hasAt_role_false h3 (hkNS ▸ hSlot)
      rw [hSlotLeCeil] at hfl; exact Bool.noConfusion hfl
    · rw [hkNS] at hSlot; rw [hSlot] at h4
      exact hSlotNe0 (Prod.mk.inj (Option.some.inj h4)).1
    · omega
  have hVisOth : ∀ {c lim : UInt32}, c ≠ cid →
      ce'.consts.isVisibleAt c lim = ce.consts.isVisibleAt c lim := by
    intro c lim hne
    unfold ConstSoA.isVisibleAt
    by_cases hlt : c.toNat < ce.consts.size
    · have hag := hOthCs c hne hlt
      have hlt' : c.toNat < ce'.consts.size := Nat.lt_of_lt_of_le hlt hcsLe
      have hb1 : Nat.blt c.toNat ce.consts.meta0.size = true := Nat.ble_eq_true_of_le hlt
      have hb2 : Nat.blt c.toNat ce'.consts.meta0.size = true := Nat.ble_eq_true_of_le hlt'
      dsimp only [ce'] at hb2 ⊢
      simp [hb1, hb2, hag.1, hag.2.2.2.2.2.1]
    · have hz' := hNewCs c hne (by omega)
      have hz : ce.consts.meta0At c = 0 := by
        unfold ConstSoA.meta0At; simp [Array.getD, ConstSoA.size] at hlt ⊢; omega
      have hke' : (cmetaKind (ce'.consts.meta0At c) != ckindEmpty) = false := by rw [hz']; decide
      have hke : (cmetaKind (ce.consts.meta0At c) != ckindEmpty) = false := by rw [hz]; decide
      simp [hke', hke]
  refine ⟨{
    envInv     := hce'
    keysClean  := hclean'
    emptyMeta0 := hem0'
    globalInj  := hinj'
    fastSim    := hsim'
    projWF     := hpt ▸ hinv.projWF
    recWF      := hrr ▸ hinv.recWF
    projCtorSp := hpCtor'
    recRuleSp  := hrec'
    indEtaSp   := hindEta'
    aux1ProjBd := fun c hne => by
      by_cases hcc : c = cid
      · subst c; rw [hA1Cid]
        rcases hAux1New with hz | hge
        · exact Or.inl hz
        · exact Or.inr (Or.inr hge)
      · have hlt0 : c.toNat < ce.consts.size := by
          apply Classical.byContradiction; intro hge
          have hz := hNewCs c hcc (by omega); rw [hz] at hne; exact hne rfl
        have hag := hOthCs c hcc hlt0
        rw [hag.2.2.2.2.1, hpt]; exact hinv.aux1ProjBd c (hag.1 ▸ hne)
    aux1RecBd  := fun c hrec => by
      by_cases hcc : c = cid
      · subst c; rw [hKindCid] at hrec; rw [hA1Cid, hrr]; exact hAux1RecNew hrec
      · have hlt0 : c.toNat < ce.consts.size := by
          apply Classical.byContradiction; intro hge
          have hz := hNewCs c hcc (by omega); rw [hz] at hrec; exact absurd hrec (by decide)
        have hag := hOthCs c hcc hlt0
        rw [hag.2.2.2.2.1, hrr]; exact hinv.aux1RecBd c (hag.1 ▸ hrec)
    nucGe64    := hinv.nucGe64
    nucLeMax   := hinv.nucLeMax
    kmWF       := hinv.kmWF
    kmLenLeNuc := hinv.kmLenLeNuc
    kmNoEmpty  := hinv.kmNoEmpty
    kmSound    := fun k' hnf hfl => by
      obtain ⟨hkc, hne, hlt⟩ := hinv.kmSound k' hnf hfl
      exact ⟨(hkeyAll _).trans hkc, hne, hlt⟩
    slotBound  := fun c hne hnr => by rw [hkeyAll] at hne ⊢; exact hinv.slotBound c hne hnr
    instBound  := fun c hne => by
      by_cases hcc : c = cid
      · subst c; rw [hkeyCid, hTyCid]; exact ⟨hkAt, hTyNeNull⟩
      · have hlt0 : c.toNat < ce.consts.size := by
          apply Classical.byContradiction; intro hge
          have hz := hNewCs c hcc (by omega); rw [hz] at hne; exact hne rfl
        have hag := hOthCs c hcc hlt0
        rw [hkeyOth c hcc, hag.2.1]; exact hinv.instBound c (hag.1 ▸ hne)
    unalloc    := fun c hge => by
      have hcc : c ≠ cid := fun he => by subst c; omega
      have h0 := hinv.unalloc c hge
      rw [hkeyOth c hcc]
      by_cases hlt0 : c.toNat < ce.consts.size
      · rw [(hOthCs c hcc hlt0).1]; exact h0
      · rw [hNewCs c hcc (by omega)]; exact ⟨rfl, h0.2⟩
    enmInv     := hExprScratchMemoInv_mono hinv.enmInv (fun _ _ _ hp => envMemoPred_of_ext hext hinv.keysClean hp)
  }, {
    envExt       := hstep.envExt.trans hext
    nucLe        := hstep.nucLe
    kmMono       := hstep.kmMono
    inProg       := fun c he0 hne0 => by
      have hcc := hCidNeOfInProg c hne0
      have he1 := hstep.inProg c he0 hne0
      by_cases hlt0 : c.toNat < ce.consts.size
      · rw [(hOthCs c hcc hlt0).1]; exact he1
      · rw [hNewCs c hcc (by omega)]; rfl
    natSuccNoNew := fun hns lim => by
      have hcc := hCidNeNatSucc hns
      exact (hVisOth hcc.symm).trans (hstep.natSuccNoNew hns lim)
  }, hkeyCid, hcidLt', hKindCid, hDlCid⟩

private theorem cfkMirrorInv_of_patchProjTable {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ceilLim : Nat} {ce0 : ConIxEnv} {km0 km : CfkKeyMap} {nuc0 nuc cid cCid sSortId declLimEff pSlot : ConstId}
    {enm : HExprScratchMemo} {key : Key .anon}
    {el3 : EnvLevelSoA} {ex3 : EnvExprSoA} {cs3 : ConstSoA} {rr3 : RecRuleSoA} {pt3 : ProjTableSoA}
    {tk3 : TaskPermSoA} {ck3 : Array (Key .anon)} {fl3 : Bool}
    {tbl : HProjTable .anon} {bodyIds : Array ExprId} {guardIds : Array LevelId}
    {slotC : UInt32} {cvC : Ix.Kernel.HConstantVal .anon} {cnP cnF : Nat}
    {indO : Option (Key .anon)} {slO : Bool} {slot : UInt32} {hci : HConstInfo .anon}
    (hctx : CfkCtxSpec ctx envAt)
    (hinv3 : CfkMirrorInv ctx envAt ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩ km nuc enm)
    (hAbsent0 : km0.getRaw key = notFound32)
    (hnuc0Lt : nuc0.toNat < 268435456)
    (hstep3 : CfkStepRel ctx ceilLim ce0 km0 nuc0 ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩ km nuc)
    (hSlotLeCeil : Nat.ble slot.toNat ceilLim = true)
    (hSlot : ctx.findSlot? key = some (slot, hci)) (hSlotNe0 : slot ≠ (0 : UInt32))
    (hSlotKey : (ConIxEnv.mk el3 ex3 cs3 rr3 pt3 tk3 ck3 fl3).keyOfCid cid = key)
    (hRoleOk : ∀ r : Role, cidToRole? cid = some r → key = .role r)
    (hSlotEmpty0 : cmetaKind (ce0.consts.meta0At cid) = ckindEmpty)
    (hcidLt : cid.toNat < cs3.size) (hcidKind : cmetaKind (cs3.meta0At cid) = ckindInd)
    (hcidDl : cs3.declLimitAt cid = declLimEff)
    (hAux0NoEta : (cs3.aux0At cid &&& indCapEta) = (0 : UInt32))
    (hptSzLt : pt3.structCid.size < 16777216) (hptBdLt : pt3.bodies.size < 2 ^ 32) (hptGdLt : pt3.guards.size < 2 ^ 32)
    (hpSlot : ctx.findSlot? (projTableName ((ConIxEnv.mk el3 ex3 cs3 rr3 pt3 tk3 ck3 fl3).keyOfCid cid)) = some (pSlot, .projInfo tbl))
    (hpSlotNe0 : pSlot ≠ (0 : UInt32))
    (hLpsLt : tbl.levelParams.length < 64) (hLpsNd : LevelParam.nodup tbl.levelParams = true)
    (hNpLt : tbl.numParams < 65536) (hBdSz : tbl.bodies.size = tbl.numFields) (hGdLen : tbl.guards.length = tbl.numFields)
    (hSumLt : tbl.numParams + tbl.numFields < 2 ^ 32)
    (hCtorKey : (ConIxEnv.mk el3 ex3 cs3 rr3 pt3 tk3 ck3 fl3).keyOfCid cCid = tbl.ctor) (hCtorNE : ¬ isConIxEmptyKey tbl.ctor)
    (hCtorSlot : ctx.findSlot? tbl.ctor = some (slotC, .ctorInfo cvC cnP cnF indO slO))
    (hCtorLps : cvC.levelParams.length = tbl.levelParams.length)
    (hSSortZ : Ix.Kernel.Level.isEquiv tbl.structSort .zero = some true → el3.isAlwaysZeroAt sSortId.toNat = true ∧ isScratchHandle sSortId = false)
    (hBodySz : bodyIds.size = tbl.bodies.size)
    (hBodies : ∀ k, k < tbl.bodies.size →
      let bE := (tbl.bodies.getD k HExpr.dummy).toExpr
      bE.allLevelParamsDefined tbl.levelParams = true ∧ NoLetE bE ∧ ExprNoEmptyKeys bE ∧
      ExprDenotes (ConIxArena.ofEnv ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩ 64 64) (bodyIds.getD k 0) (cfkRenExpr tbl.levelParams bE))
    (hGuardSz : guardIds.size = tbl.guards.length)
    (hGuards : ∀ k (hk : k < tbl.guards.length),
      (tbl.guards[k]'hk).allParamsDefined tbl.levelParams = true ∧
      LvlDenotes (ConIxArena.ofEnv ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩ 64 64) (guardIds.getD k 0) (cfkRenLvl tbl.levelParams (tbl.guards[k]'hk)))
    (okEta : Bool)
    (hEtaSpec : okEta = true →
      ∃ (slotI : UInt32) (cvT : Ix.Kernel.HConstantVal .anon) (caps : Ix.Kernel.IndCaps .anon),
        ctx.findSlot? ((ConIxEnv.mk el3 ex3 cs3 rr3 pt3 tk3 ck3 fl3).keyOfCid cid) = some (slotI, .indInfo cvT caps) ∧
        caps.eta = true ∧
        caps.etaCtor = some tbl.ctor ∧
        caps.etaParams = tbl.numParams ∧
        caps.etaFields = tbl.numFields ∧
        cnP = tbl.numParams ∧
        cnF = tbl.numFields ∧
        cvC.levelParams = cvT.levelParams ∧
        Ix.Kernel.reservedBasisNames.contains ((ConIxEnv.mk el3 ex3 cs3 rr3 pt3 tk3 ck3 fl3).keyOfCid cid) = false ∧
        Ix.Kernel.reservedBasisNames.contains tbl.ctor = false) :
    let (pt', ptIdx) := pt3.pushTable cid cCid (UInt32.ofNat tbl.levelParams.length)
      (UInt32.ofNat tbl.numParams) sSortId bodyIds guardIds
    let effDeclLim := u32Max (u32Max declLimEff (pSlot - (1 : UInt32))) (slotC - (1 : UInt32))
    let a0' := if okEta then cs3.aux0.setIfInBounds cid.toNat ((cs3.aux0.getD cid.toNat 0) ||| indCapEta) else cs3.aux0
    let cs' : ConstSoA :=
      ⟨cs3.meta0, cs3.typeId, cs3.valOrOff, a0', cs3.aux1.setIfInBounds cid.toNat ptIdx,
       cs3.declLimit.setIfInBounds cid.toNat effDeclLim,
       cs3.npMaskLo, cs3.npMaskHi, cs3.maxDepKey, cs3.capsSnap⟩
    let ce' : ConIxEnv := ⟨el3, ex3, cs', rr3, pt', tk3, ck3, fl3⟩
    CfkMirrorInv ctx envAt ce' km nuc enm ∧
    CfkStepRel ctx ceilLim ce0 km0 nuc0 ce' km nuc := by
  let let_ce3 : ConIxEnv := ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩
  have hfp := fastEnvSim_of_patchProjTable hctx hinv3.envInv hinv3.keysClean hinv3.emptyMeta0
    hinv3.globalInj hinv3.fastSim hinv3.projWF hinv3.projCtorSp hinv3.recRuleSp hinv3.indEtaSp
    hinv3.aux1ProjBd (fun c hne => (hinv3.instBound c hne).2)
    hcidLt hcidKind hcidDl hAux0NoEta hptSzLt hptBdLt hptGdLt hpSlot hpSlotNe0 hLpsLt hLpsNd
    hNpLt hBdSz hGdLen hSumLt hCtorKey hCtorNE hCtorSlot hCtorLps hSSortZ hBodySz hBodies hGuardSz hGuards
    okEta hEtaSpec
  have hpush := ProjTableSoA.pushTable_spec pt3 cid cCid (UInt32.ofNat tbl.levelParams.length)
    (UInt32.ofNat tbl.numParams) sSortId bodyIds guardIds (by omega) hptBdLt hptGdLt
    ⟨hinv3.projWF.2.2.1, hinv3.projWF.2.2.2.1, hinv3.projWF.2.2.2.2.1, hinv3.projWF.2.2.2.2.2.1,
     hinv3.projWF.2.2.2.2.2.2.1, hinv3.projWF.2.2.2.2.2.2.2.1, hinv3.projWF.2.2.2.2.2.2.2.2.1⟩
  rcases hpushEq : pt3.pushTable cid cCid (UInt32.ofNat tbl.levelParams.length)
    (UInt32.ofNat tbl.numParams) sSortId bodyIds guardIds with ⟨pt', ptIdx⟩
  rw [hpushEq] at hfp hpush; dsimp only at hfp hpush ⊢
  obtain ⟨hsim', hinj', hclean', hem0', hce', hpwf', hpCtor', hrec', hindEta', haux1P'⟩ := hfp
  obtain ⟨_, hptSz', _, hbdLe, hgdLe, hptOld, hbdOld, hgdOld, _⟩ := hpush
  let effDeclLim := u32Max (u32Max declLimEff (pSlot - (1 : UInt32))) (slotC - (1 : UInt32))
  let a0' := if okEta then cs3.aux0.setIfInBounds cid.toNat ((cs3.aux0.getD cid.toNat 0) ||| indCapEta) else cs3.aux0
  let cs' : ConstSoA :=
    ⟨cs3.meta0, cs3.typeId, cs3.valOrOff, a0', cs3.aux1.setIfInBounds cid.toNat ptIdx,
     cs3.declLimit.setIfInBounds cid.toNat effDeclLim,
     cs3.npMaskLo, cs3.npMaskHi, cs3.maxDepKey, cs3.capsSnap⟩
  let ce' : ConIxEnv := ⟨el3, ex3, cs', rr3, pt', tk3, ck3, fl3⟩
  have hCidNeNatSucc :
      CfkNatSuccClosed ctx ceilLim ce0 km0 nuc0 → cid ≠ cidNatSucc := by
    intro hns heq
    subst heq
    have hcrNS : cidToRole? cidNatSucc = some .natSucc := by decide
    have hkNS : key = .role .natSucc := hRoleOk .natSucc hcrNS
    rcases hns with h1 | h2 | h3 | ⟨hci0, h4⟩ | h5
    · exact h1 hSlotEmpty0
    · rw [hkNS] at hAbsent0; exact h2 hAbsent0
    · have hfl := finalHEnv_hasAt_role_false h3 (hkNS ▸ hSlot)
      rw [hSlotLeCeil] at hfl; exact Bool.noConfusion hfl
    · rw [hkNS] at hSlot; rw [hSlot] at h4
      exact hSlotNe0 (Prod.mk.inj (Option.some.inj h4)).1
    · omega
  have ha0Oth : ∀ c : ConstId, c ≠ cid → cs'.aux0At c = cs3.aux0At c := fun c hne => by
    unfold ConstSoA.aux0At; dsimp only [cs', a0']
    cases okEta with
    | false => rfl
    | true => simp only [↓reduceIte]; rw [arr_getD_set_ne cs3.aux0 (fun h => hne (u32_eq_of_toNat_eq_fs h))]
  have ha1Oth : ∀ c : ConstId, c ≠ cid → cs'.aux1At c = cs3.aux1At c := fun c hne => by
    unfold ConstSoA.aux1At; dsimp only [cs']
    rw [arr_getD_set_ne cs3.aux1 (fun h => hne (u32_eq_of_toNat_eq_fs h))]
  have hdlOth : ∀ c : ConstId, c ≠ cid → cs'.declLimitAt c = cs3.declLimitAt c := fun c hne => by
    unfold ConstSoA.declLimitAt; dsimp only [cs']
    rw [arr_getD_set_ne cs3.declLimit (fun h => hne (u32_eq_of_toNat_eq_fs h))]
  have hext0 : ConIxEnvExt ce0 ce' :=
    { hstep3.envExt with
      constsLe      := hstep3.envExt.constsLe
      constsAgree   := fun c hlt hne => by
        have hcc : c ≠ cid := fun he => hne (he ▸ hSlotEmpty0)
        have hag := hstep3.envExt.constsAgree c hlt hne
        exact ⟨hag.1, hag.2.1, hag.2.2.1, (ha0Oth c hcc).trans hag.2.2.2.1, (ha1Oth c hcc).trans hag.2.2.2.2.1,
               (hdlOth c hcc).trans hag.2.2.2.2.2⟩
      projTblsLe    := Nat.le_trans hstep3.envExt.projTblsLe (by dsimp [ce']; omega)
      projTblsAgree := fun i hi => by
        have hi3 : i < pt3.structCid.size := Nat.lt_of_lt_of_le hi hstep3.envExt.projTblsLe
        have h1 := hstep3.envExt.projTblsAgree i hi
        have h2 := hptOld i hi3
        exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
               h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
               h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩
      projBodiesLe  := Nat.le_trans hstep3.envExt.projBodiesLe hbdLe
      projBodiesAgree := fun i hi => by
        have hi3 : i < pt3.bodies.size := Nat.lt_of_lt_of_le hi hstep3.envExt.projBodiesLe
        exact (hbdOld i hi3).trans (hstep3.envExt.projBodiesAgree i hi)
      projGuardsLe  := Nat.le_trans hstep3.envExt.projGuardsLe hgdLe
      projGuardsAgree := fun i hi => by
        have hi3 : i < pt3.guards.size := Nat.lt_of_lt_of_le hi hstep3.envExt.projGuardsLe
        exact (hgdOld i hi3).trans (hstep3.envExt.projGuardsAgree i hi) }
  refine ⟨{
    envInv     := hce'
    keysClean  := hclean'
    emptyMeta0 := hem0'
    globalInj  := hinj'
    fastSim    := hsim'
    projWF     := hpwf'
    recWF      := hinv3.recWF
    projCtorSp := hpCtor'
    recRuleSp  := hrec'
    indEtaSp   := hindEta'
    aux1ProjBd := haux1P'
    aux1RecBd  := fun c hrec => by
      have hcc : c ≠ cid := fun he => by subst c; change cmetaKind (cs3.meta0At cid) = ckindRec at hrec; rw [hcidKind] at hrec; exact absurd hrec (by decide)
      change recRulesStart (cs'.aux1At c) + recRulesCount (cs'.aux1At c) ≤ rr3.size
      rw [ha1Oth c hcc]; exact hinv3.aux1RecBd c hrec
    nucGe64    := hinv3.nucGe64
    nucLeMax   := hinv3.nucLeMax
    kmWF       := hinv3.kmWF
    kmLenLeNuc := hinv3.kmLenLeNuc
    kmNoEmpty  := hinv3.kmNoEmpty
    kmSound    := hinv3.kmSound
    slotBound  := hinv3.slotBound
    instBound  := hinv3.instBound
    unalloc    := hinv3.unalloc
    enmInv     := hExprScratchMemoInv_mono hinv3.enmInv (fun _ _ _ hp =>
      ⟨hp.1, hp.2.1, hp.2.2.1, exprDenotes_of_extLvls_sameExprsKeys (ce₁ := let_ce3) (ce₂ := ce')
        (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl, rfl⟩) rfl (fun _ => rfl) hp.2.2.2⟩)
  }, {
    envExt       := hext0
    nucLe        := hstep3.nucLe
    kmMono       := hstep3.kmMono
    inProg       := hstep3.inProg
    natSuccNoNew := fun hns lim => by
      have hcc := hCidNeNatSucc hns
      have hvisEq : cs'.isVisibleAt cidNatSucc lim = cs3.isVisibleAt cidNatSucc lim := by
        unfold ConstSoA.isVisibleAt; dsimp only [cs']; rw [show cs'.declLimitAt cidNatSucc = cs3.declLimitAt cidNatSucc from hdlOth cidNatSucc hcc.symm]; rfl
      exact hvisEq.trans (hstep3.natSuccNoNew hns lim)
  }⟩

/-- Specification predicates for the 4 mutually recursive mirroring functions at `fuel`. -/
private def CfkMirrorConstSpec (ctx : FinalHEnv .anon) (envAt : UInt32 → Env .anon) (ceilLim fuel : Nat) : Prop :=
  ∀ (k : Key .anon) (env : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo),
    CfkMirrorInv ctx envAt env km nuc enm →
    let (ok, env', km', nuc', enm', cid) := cfkMirrorConst ctx ceilLim fuel k env km nuc enm
    CfkMirrorInv ctx envAt env' km' nuc' enm' ∧
    CfkStepRel ctx ceilLim env km nuc env' km' nuc' ∧
    (ok = true →
      cid ≠ notFound32 ∧ cid ≠ cfkFailedCid32 ∧
      env'.keyOfCid cid = k ∧ ¬ isConIxEmptyKey k) ∧
    (0 < fuel → k = .role .natSucc → CfkNatSuccClosed ctx ceilLim env' km' nuc')

private def CfkInternProjBodiesSpec (ctx : FinalHEnv .anon) (envAt : UInt32 → Env .anon) (ceilLim fuel : Nat) : Prop :=
  ∀ (lps : List LevelParam) (lpsTag : UInt64) (bodies : Array (HExpr .anon)) (i : Nat)
    (env : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo) (acc : Array ExprId),
    lps.length < 2 ^ 32 → LevelParam.nodup lps = true → lpsTag = cfkPackLpsTag lps →
    CfkMirrorInv ctx envAt env km nuc enm →
    let (ok, env', km', nuc', enm', out) :=
      cfkInternProjBodies ctx ceilLim lps lpsTag bodies fuel i env km nuc enm acc
    CfkMirrorInv ctx envAt env' km' nuc' enm' ∧
    CfkStepRel ctx ceilLim env km nuc env' km' nuc' ∧
    (ok = true →
      out.size = acc.size + (bodies.size - i) ∧
      (∀ j, j < acc.size → out.getD j 0 = acc.getD j 0) ∧
      (∀ k, k < bodies.size - i →
        let bE := (bodies.getD (i + k) HExpr.dummy).toExpr
        bE.allLevelParamsDefined lps = true ∧ NoLetE bE ∧ ExprNoEmptyKeys bE ∧
        ExprDenotes (ConIxArena.ofEnv env' 64 64) (out.getD (acc.size + k) 0) (cfkRenExpr lps bE)))

private def CfkInternRecRulesSpec (ctx : FinalHEnv .anon) (envAt : UInt32 → Env .anon) (ceilLim fuel : Nat) : Prop :=
  ∀ (lps : List LevelParam) (lpsTag : UInt64) (rP : Nat) (rules : List (HRecRule .anon))
    (env : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo) (buf : RecRuleSoA),
    lps.length < 2 ^ 32 → LevelParam.nodup lps = true → lpsTag = cfkPackLpsTag lps →
    CfkMirrorInv ctx envAt env km nuc enm → RecRuleSoAWF buf →
    let (ok, env', km', nuc', enm', buf') :=
      cfkInternRecRules ctx ceilLim lps lpsTag rP fuel rules env km nuc enm buf
    CfkMirrorInv ctx envAt env' km' nuc' enm' ∧
    CfkStepRel ctx ceilLim env km nuc env' km' nuc' ∧
    RecRuleSoAWF buf' ∧
    (ok = true →
      buf'.size = buf.size + rules.length ∧
      (∀ j, j < buf.size →
        buf'.ctorCid.getD j 0 = buf.ctorCid.getD j 0 ∧
        buf'.ctorParams.getD j 0 = buf.ctorParams.getD j 0 ∧
        buf'.nfields.getD j 0 = buf.nfields.getD j 0 ∧
        buf'.rhs.getD j nullHandle = buf.rhs.getD j nullHandle ∧
        buf'.flags.getD j 0 = buf.flags.getD j 0) ∧
      (∀ k (hk : k < rules.length),
        let rl := rules[k]'hk
        let cc := (buf'.ctorCid.getD (buf.size + k) 0) ||| 0
        let cp := (buf'.ctorParams.getD (buf.size + k) 0) ||| 0
        let nf := (buf'.nfields.getD (buf.size + k) 0) ||| 0
        let rh := (buf'.rhs.getD (buf.size + k) nullHandle) ||| 0
        let fl := (buf'.flags.getD (buf.size + k) 0) ||| 0
        env'.keyOfCid cc = rl.ctor ∧ ¬ isConIxEmptyKey rl.ctor ∧
        (∃ (slotC : UInt32) (cvC : Ix.Kernel.HConstantVal .anon) (cnP cnF : Nat)
           (indO : Option (Key .anon)) (slO : Bool),
          ctx.findSlot? rl.ctor = some (slotC, .ctorInfo cvC cnP cnF indO slO) ∧
          cfkRecLpsSuffixOk lps cvC.levelParams = true) ∧
        cp.toNat = rl.ctorParams ∧ nf.toNat = rl.nfields ∧
        rl.ctorParams ≤ rP ∧ rl.ctorParams + rl.nfields < 2 ^ 32 ∧
        fl = ((match rl.fire with | .inert => rflagInert | .plain => rflagPlain | .nested _ _ => rflagInert) |||
              (if rl.k then rflagIsK else 0) ||| (if rl.eta then rflagIsEta else 0) |||
              (if rl.paramsBlind then rflagParamsBlind else 0)) ∧
        rl.rhs.toExpr.allLevelParamsDefined lps = true ∧ NoLetE rl.rhs.toExpr ∧
        ExprNoEmptyKeys rl.rhs.toExpr ∧
        ExprDenotes (ConIxArena.ofEnv env' 64 64) rh (cfkRenExpr lps rl.rhs.toExpr)))

private def CfkInternEnvExprSpec (ctx : FinalHEnv .anon) (envAt : UInt32 → Env .anon) (ceilLim fuel : Nat) : Prop :=
  ∀ (lps : List LevelParam) (lpsTag : UInt64) (e : HExpr .anon)
    (env : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo) (budget : Nat),
    lps.length < 2 ^ 32 → LevelParam.nodup lps = true → lpsTag = cfkPackLpsTag lps →
    CfkMirrorInv ctx envAt env km nuc enm →
    let (ok, env', km', nuc', enm', id, _) :=
      cfkInternEnvExpr ctx ceilLim lps lpsTag fuel e env km nuc enm budget
    CfkMirrorInv ctx envAt env' km' nuc' enm' ∧
    CfkStepRel ctx ceilLim env km nuc env' km' nuc' ∧
    (ok = true →
      e.toExpr.allLevelParamsDefined lps = true ∧ NoLetE e.toExpr ∧ ExprNoEmptyKeys e.toExpr ∧
      ExprDenotes (ConIxArena.ofEnv env' 64 64) id (cfkRenExpr lps e.toExpr))

private theorem cfkInternProjBodies_step {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ceilLim fuel' : Nat}
    (ihProj : CfkInternProjBodiesSpec ctx envAt ceilLim fuel')
    (ihExpr : CfkInternEnvExprSpec ctx envAt ceilLim fuel') :
    CfkInternProjBodiesSpec ctx envAt ceilLim (fuel' + 1) := by
  intro lps lpsTag bodies i env km nuc enm acc hlt hnd hTag hinv
  unfold cfkInternProjBodies; dsimp only
  cases hge : Nat.ble bodies.size i with
  | true =>
    simp only [↓reduceIte]
    have hle : bodies.size ≤ i := Nat.le_of_ble_eq_true hge
    exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun _ => ⟨by omega, fun _ _ => trivial, fun _ hk => by omega⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hilt : i < bodies.size := by
      apply Classical.byContradiction; intro hnl
      have := Nat.ble_eq_true_of_le (show bodies.size ≤ i by omega); rw [this] at hge; exact Bool.noConfusion hge
    have he := ihExpr lps lpsTag (bodies.getD i HExpr.dummy) env km nuc enm cfkEnvInternBudget hlt hnd hTag hinv
    rcases hr1 : cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' (bodies.getD i HExpr.dummy) env km nuc enm cfkEnvInternBudget with
      ⟨okB, env1, km1, nuc1, enm1, bid, bRem⟩
    rw [hr1] at he; dsimp only at he ⊢
    obtain ⟨hinv1, hstep1, hok1⟩ := he
    cases okB with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact ⟨hinv1, hstep1, fun h => Bool.noConfusion h⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hbDef, hbNoL, hbNE, hbDen⟩ := hok1 rfl
      have hr := ihProj lps lpsTag bodies (i + 1) env1 km1 nuc1 enm1 (acc.push bid) hlt hnd hTag hinv1
      rcases hr2 : cfkInternProjBodies ctx ceilLim lps lpsTag bodies fuel' (i + 1) env1 km1 nuc1 enm1 (acc.push bid) with
        ⟨ok2, env2, km2, nuc2, enm2, out⟩
      rw [hr2] at hr; dsimp only at hr ⊢
      obtain ⟨hinv2, hstep2, hok2⟩ := hr
      refine ⟨hinv2, hstep1.trans hinv.kmNoEmpty hstep2, fun hok => ?_⟩
      obtain ⟨hsz, hold, hnew⟩ := hok2 hok
      refine ⟨by rw [hsz, Array.size_push]; omega, fun j hj => ?_, fun k hk => ?_⟩
      · rw [hold j (by rw [Array.size_push]; omega)]
        rw [array_getD_eq_getElem! _ j _ (by simp; omega), getElem!_pos _ j (by simp; omega),
            Array.getElem_push_lt hj, ← getElem!_pos acc j hj, ← array_getD_eq_getElem! acc j _ hj]
      · cases k with
        | zero =>
          simp only [Nat.add_zero]
          have hAt := hold acc.size (by simp)
          rw [array_getD_eq_getElem! (acc.push bid) acc.size _ (by simp), getElem!_pos (acc.push bid) acc.size (by simp),
              Array.getElem_push_eq] at hAt
          rw [hAt]
          exact ⟨hbDef, hbNoL, hbNE,
            exprDenotes_of_envExt_noEmptyKeys (a₁ := ConIxArena.ofEnv env1 64 64)
              (a₂ := ConIxArena.ofEnv env2 64 64) (by simpa [env_ofEnv] using hstep2.envExt)
              (by simpa [env_ofEnv] using hinv1.keysClean) rfl rfl hbDen (cfkRenExpr_noEmptyKeys _ _ hbNE)⟩
        | succ k' =>
          have h1 : acc.size + (k' + 1) = (acc.push bid).size + k' := by simp; omega
          have h2 : i + (k' + 1) = (i + 1) + k' := by omega
          rw [h1, h2]; exact hnew k' (by omega)

private theorem cfkInternRecRules_step {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ceilLim fuel' : Nat}
    (ihConst : CfkMirrorConstSpec ctx envAt ceilLim fuel')
    (ihRec : CfkInternRecRulesSpec ctx envAt ceilLim fuel')
    (ihExpr : CfkInternEnvExprSpec ctx envAt ceilLim fuel') :
    CfkInternRecRulesSpec ctx envAt ceilLim (fuel' + 1) := by
  intro lps lpsTag rP rules env km nuc enm buf hlt hnd hTag hinv hbufWF
  unfold cfkInternRecRules; dsimp only
  cases rules with
  | nil =>
    exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, hbufWF,
           fun _ => ⟨by simp, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ hk => nomatch hk⟩⟩
  | cons rl rest =>
    dsimp only
    cases hfsC : ctx.findSlot? rl.ctor with
    | none =>
      simp only [Bool.not_false, Bool.or_true, ↓reduceIte]
      exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, hbufWF, fun h => Bool.noConfusion h⟩
    | some pC =>
      rcases pC with ⟨slotC, hciC⟩
      cases hciC with
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ _ | projInfo _ =>
        simp only [Bool.not_false, Bool.or_true, ↓reduceIte]
        exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, hbufWF, fun h => Bool.noConfusion h⟩
      | ctorInfo cvC cnP cnF indO slO =>
        dsimp only
        cases hbad : (!Nat.blt rl.ctorParams 65536 || !Nat.blt rl.nfields 65536 ||
            !Nat.ble rl.ctorParams rP || !Nat.blt (rl.ctorParams + rl.nfields) 0x100000000 ||
            !(Nat.ble slotC.toNat ceilLim && cfkRecLpsSuffixOk lps cvC.levelParams)) with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, hbufWF, fun h => Bool.noConfusion h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨h1234, hclB⟩ := Bool.or_eq_false_iff.mp hbad
          obtain ⟨h123, hsumB⟩ := Bool.or_eq_false_iff.mp h1234
          obtain ⟨h12, hleB⟩ := Bool.or_eq_false_iff.mp h123
          obtain ⟨hcpB, hnfB⟩ := Bool.or_eq_false_iff.mp h12
          have hcpLt : rl.ctorParams < 65536 := by
            cases hb : Nat.blt rl.ctorParams 65536 with
            | true => exact (nat_blt_eq_true _ _).mp hb | false => rw [hb] at hcpB; exact Bool.noConfusion hcpB
          have hnfLt : rl.nfields < 65536 := by
            cases hb : Nat.blt rl.nfields 65536 with
            | true => exact (nat_blt_eq_true _ _).mp hb | false => rw [hb] at hnfB; exact Bool.noConfusion hnfB
          have hcpLe : rl.ctorParams ≤ rP := by
            cases hb : Nat.ble rl.ctorParams rP with
            | true => exact Nat.le_of_ble_eq_true hb | false => rw [hb] at hleB; exact Bool.noConfusion hleB
          have hsumLt : rl.ctorParams + rl.nfields < 2 ^ 32 := by
            cases hb : Nat.blt (rl.ctorParams + rl.nfields) 0x100000000 with
            | true => exact (nat_blt_eq_true _ _).mp hb | false => rw [hb] at hsumB; exact Bool.noConfusion hsumB
          have hclOk : cfkRecLpsSuffixOk lps cvC.levelParams = true := by
            cases hb : (Nat.ble slotC.toNat ceilLim && cfkRecLpsSuffixOk lps cvC.levelParams) with
            | true => exact (Bool.and_eq_true_iff.mp hb).2 | false => rw [hb] at hclB; exact Bool.noConfusion hclB
          have hCtorSlot : ∃ (slotC : UInt32) (cvC : Ix.Kernel.HConstantVal .anon) (cnP cnF : Nat)
              (indO : Option (Key .anon)) (slO : Bool),
              ctx.findSlot? rl.ctor = some (slotC, .ctorInfo cvC cnP cnF indO slO) ∧
              cfkRecLpsSuffixOk lps cvC.levelParams = true :=
            ⟨slotC, cvC, cnP, cnF, indO, slO, hfsC, hclOk⟩
          have hc := ihConst rl.ctor env km nuc enm hinv
          rcases hrC : cfkMirrorConst ctx ceilLim fuel' rl.ctor env km nuc enm with
            ⟨okC, env1, km1, nuc1, enm1, cCid⟩
          rw [hrC] at hc; dsimp only at hc ⊢
          obtain ⟨hinv1, hstep1, hokC, _⟩ := hc
          cases okC with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact ⟨hinv1, hstep1, hbufWF, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨_, _, hCtorKey1, hCtorNE⟩ := hokC rfl
            have he := ihExpr lps lpsTag rl.rhs env1 km1 nuc1 enm1 cfkEnvInternBudget hlt hnd hTag hinv1
            rcases hrR : cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' rl.rhs env1 km1 nuc1 enm1 cfkEnvInternBudget with
              ⟨okR, env2, km2, nuc2, enm2, rhsId, bRem⟩
            rw [hrR] at he; dsimp only at he ⊢
            obtain ⟨hinv2, hstep2, hokR⟩ := he
            cases okR with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              exact ⟨hinv2, hstep1.trans hinv.kmNoEmpty hstep2, hbufWF, fun h => Bool.noConfusion h⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hRhsDef, hRhsNoL, hRhsNE, hRhsDen⟩ := hokR rfl
              let fl : UInt32 :=
                (match rl.fire with | .inert => rflagInert | .plain => rflagPlain | .nested _ _ => rflagInert) |||
                (if rl.k then rflagIsK else 0) ||| (if rl.eta then rflagIsEta else 0) |||
                (if rl.paramsBlind then rflagParamsBlind else 0)
              rcases buf with ⟨bcc, bcp, bnf, brh, bfl⟩
              unfold RecRuleSoAWF at hbufWF; dsimp only at hbufWF
              let buf1 : RecRuleSoA :=
                ⟨bcc.push (cCid ||| 0), bcp.push (UInt32.ofNat rl.ctorParams ||| 0),
                 bnf.push (UInt32.ofNat rl.nfields ||| 0), brh.push (rhsId ||| 0), bfl.push (fl ||| 0)⟩
              have hbuf1WF : RecRuleSoAWF buf1 := by
                unfold RecRuleSoAWF; dsimp only [buf1]
                exact ⟨by simp [hbufWF.1], by simp [hbufWF.2.1], by simp [hbufWF.2.2.1], by simp [hbufWF.2.2.2]⟩
              have hr := ihRec lps lpsTag rP rest env2 km2 nuc2 enm2 buf1 hlt hnd hTag hinv2 hbuf1WF
              unfold RecRuleSoA.pushRule; dsimp only
              rcases hrRest : cfkInternRecRules ctx ceilLim lps lpsTag rP fuel' rest env2 km2 nuc2 enm2 buf1 with
                ⟨ok3, env3, km3, nuc3, enm3, buf3⟩
              rw [hrRest] at hr; dsimp only at hr ⊢
              obtain ⟨hinv3, hstep3, hbuf3WF, hok3⟩ := hr
              have hstep12 := hstep1.trans hinv.kmNoEmpty hstep2
              have hstep123 := hstep12.trans hinv.kmNoEmpty hstep3
              refine ⟨hinv3, hstep123, hbuf3WF, fun hok => ?_⟩
              obtain ⟨hsz3, hold3, hnew3⟩ := hok3 hok
              have hpushLt : ∀ (arr : Array UInt32) (v d : UInt32) (j : Nat), j < arr.size →
                  (arr.push v).getD j d = arr.getD j d := fun arr v d j hj => by
                rw [array_getD_eq_getElem! _ j _ (by simp; omega), getElem!_pos _ j (by simp; omega),
                    Array.getElem_push_lt hj, ← getElem!_pos arr j hj, ← array_getD_eq_getElem! arr j _ hj]
              have hpushEq : ∀ (arr : Array UInt32) (v d : UInt32), (arr.push v).getD arr.size d = v := fun arr v d => by
                rw [array_getD_eq_getElem! _ arr.size _ (by simp), getElem!_pos _ arr.size (by simp), Array.getElem_push_eq]
              have hbuf1Sz : buf1.size = bcc.size + 1 := by simp [buf1, RecRuleSoA.size]
              refine ⟨by change buf3.size = bcc.size + (rest.length + 1); rw [hsz3, hbuf1Sz]; omega,
                fun j hj => by
                  change j < bcc.size at hj
                  have h1 := hold3 j (by rw [hbuf1Sz]; omega)
                  dsimp only [buf1] at h1
                  exact ⟨h1.1.trans (hpushLt bcc _ 0 j hj), h1.2.1.trans (hpushLt bcp _ 0 j (hbufWF.1 ▸ hj)),
                         h1.2.2.1.trans (hpushLt bnf _ 0 j (hbufWF.2.1 ▸ hj)),
                         h1.2.2.2.1.trans (hpushLt brh _ nullHandle j (hbufWF.2.2.1 ▸ hj)),
                         h1.2.2.2.2.trans (hpushLt bfl _ 0 j (hbufWF.2.2.2 ▸ hj))⟩,
                fun k hk => ?_⟩
              cases k with
              | zero =>
                simp only [Nat.add_zero, List.getElem_cons_zero]
                have hAt := hold3 bcc.size (by rw [hbuf1Sz]; omega)
                dsimp only [buf1] at hAt
                have hccAt : buf3.ctorCid.getD bcc.size 0 = cCid := by rw [hAt.1, hpushEq, u32_or_zero]
                have hcpAt : buf3.ctorParams.getD bcc.size 0 = UInt32.ofNat rl.ctorParams := by rw [hAt.2.1, hbufWF.1, hpushEq, u32_or_zero]
                have hnfAt : buf3.nfields.getD bcc.size 0 = UInt32.ofNat rl.nfields := by rw [hAt.2.2.1, hbufWF.2.1, hpushEq, u32_or_zero]
                have hrhAt : buf3.rhs.getD bcc.size nullHandle = rhsId := by rw [hAt.2.2.2.1, hbufWF.2.2.1, hpushEq, u32_or_zero]
                have hflAt : buf3.flags.getD bcc.size 0 = fl := by rw [hAt.2.2.2.2, hbufWF.2.2.2, hpushEq, u32_or_zero]
                have hCtorKey3 : env3.keyOfCid cCid = rl.ctor :=
                  ((hstep2.envExt.trans hstep3.envExt).keysAgree cCid (hCtorKey1 ▸ hCtorNE)).trans hCtorKey1
                have hRhsDen3 := exprDenotes_of_envExt_noEmptyKeys (a₁ := ConIxArena.ofEnv env2 64 64)
                  (a₂ := ConIxArena.ofEnv env3 64 64) (by simpa [env_ofEnv] using hstep3.envExt)
                  (by simpa [env_ofEnv] using hinv2.keysClean) rfl rfl hRhsDen (cfkRenExpr_noEmptyKeys _ _ hRhsNE)
                dsimp only [RecRuleSoA.size]
                rw [hccAt, hcpAt, hnfAt, hrhAt, hflAt]
                simp only [u32_or_zero]
                exact ⟨hCtorKey3, hCtorNE, hCtorSlot, u32_ofNat_toNat (by omega), u32_ofNat_toNat (by omega),
                       hcpLe, hsumLt, rfl, hRhsDef, hRhsNoL, hRhsNE, hRhsDen3⟩
              | succ k' =>
                have hk' : k' < rest.length := by simp at hk; omega
                have hidx : bcc.size + (k' + 1) = buf1.size + k' := by rw [hbuf1Sz]; omega
                have hn := hnew3 k' hk'
                dsimp only [RecRuleSoA.size]
                rw [hidx]; simpa [List.getElem_cons_succ] using hn

private theorem cfkInternEnvExpr_step {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ceilLim fuel' : Nat}
    (hctx : CfkCtxSpec ctx envAt)
    (ihConst : CfkMirrorConstSpec ctx envAt ceilLim fuel')
    (ihExpr : CfkInternEnvExprSpec ctx envAt ceilLim fuel') :
    CfkInternEnvExprSpec ctx envAt ceilLim (fuel' + 1) := by
  intro lps lpsTag e env km nuc enm budget hlt hnd hTag hinv
  unfold cfkInternEnvExpr; dsimp only
  let canMemo := lpsTag != (0xFFFFFFFFFFFFFFFF : UInt64)
  let hit := if canMemo then enm.getRaw e lpsTag (1 : UInt32) false else notFound32
  cases hhit : (hit != notFound32) with
  | true =>
    simp only [↓reduceIte]
    refine ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun _ => ?_⟩
    have hhitNe : hit ≠ notFound32 := fun h => by rw [h] at hhit; exact absurd hhit (by decide)
    have hcmT : canMemo = true := by
      cases hcm : canMemo with
      | true => rfl
      | false => exfalso; apply hhitNe; dsimp only [hit]; rw [hcm]; rfl
    have hTagNe : lpsTag ≠ (0xFFFFFFFFFFFFFFFF : UInt64) := fun h => by
      dsimp only [canMemo] at hcmT; rw [h] at hcmT; exact absurd hcmT (by decide)
    have hpk := cfkPackLpsTag_spec lps (hTag ▸ hTagNe)
    rw [← hTag] at hpk
    have hgetNe : enm.getRaw e lpsTag (1 : UInt32) false ≠ notFound32 := by
      dsimp only [hit] at hhitNe; rw [hcmT] at hhitNe; exact hhitNe
    obtain ⟨k', hkEq, hpred⟩ := hExprScratchMemo_getRaw_sound hinv.enmInv e lpsTag false hgetNe
    unfold EnvMemoPred at hpred; rw [hkEq rfl, hpk.1, hpk.2] at hpred
    have hcmT' : (lpsTag != (0xFFFFFFFFFFFFFFFF : UInt64)) = true := hcmT
    simp only [hcmT', ↓reduceIte]
    exact hpred
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hb0 : (Nat.beq budget 0 || !u32Lt env.exprs.totalSize (393216 : UInt32)) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun h => Bool.noConfusion h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases e with
      | bvar hB mB i =>
        dsimp only
        cases hi : Nat.blt i 0x100000000 with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hiLt : i < 2 ^ 32 := (nat_blt_eq_true _ _).mp hi
          have hmk := ConIxEnv.mkBVar_spec env (UInt32.ofNat i) hinv.envInv
          rcases hmkEq : env.mkBVar (UInt32.ofNat i) with ⟨e1, id⟩
          rw [hmkEq] at hmk; dsimp only at hmk ⊢
          obtain ⟨_, hcs, hrr, hpt, _, hks, _, hext, hce1, hden⟩ := hmk
          obtain ⟨hinv1, hstep1⟩ := cfkMirrorInv_of_sameConsts_envExt (ceilLim := ceilLim) hctx hinv hext hce1 hcs hrr hpt hks
          cases hs : isSentinel32 id with
          | true => simp only [↓reduceIte]; exact ⟨hinv1, hstep1, fun h => Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hD : ExprDenotes (ConIxArena.ofEnv e1 64 64) id (cfkRenExpr lps (HExpr.bvar hB mB i).toExpr) := by
              have h1 := hden hs; rw [u32_ofNat_toNat hiLt] at h1; exact h1
            exact ⟨cfkMirrorInv_of_enmInsert hinv1 hTag rfl trivial trivial hD, hstep1, fun _ => ⟨rfl, trivial, trivial, hD⟩⟩
      | fvar _ _ _ _ =>
        exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun h => Bool.noConfusion h⟩
      | sort hS mS u =>
        rcases env with ⟨lv, ex, cs, rr, pt, tk, ck, fl⟩
        dsimp only
        have hu := cfkInternEnvLevel_spec hinv.envInv hlt hnd u
        rcases huEq : cfkInternEnvLevel lv lps u with ⟨l1, uid⟩
        rw [huEq] at hu; dsimp only at hu ⊢
        obtain ⟨hextL, hce1, huSpec⟩ := hu
        obtain ⟨hinv1, hstep1⟩ := cfkMirrorInv_of_sameConsts_envExt (ceilLim := ceilLim) hctx hinv hextL hce1 rfl rfl rfl rfl
        cases hs1 : isSentinel32 uid with
        | true => simp only [↓reduceIte]; exact ⟨hinv1, hstep1, fun h => Bool.noConfusion h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨huDef, huDen⟩ := huSpec hs1
          let env1 : ConIxEnv := ⟨l1, ex, cs, rr, pt, tk, ck, fl⟩
          have hmk := ConIxEnv.mkSort_spec env1 uid hce1 huDen
          rcases hmkEq : env1.mkSort uid with ⟨e1, id⟩
          rw [hmkEq] at hmk; dsimp only at hmk ⊢
          obtain ⟨_, hcs, hrr, hpt, _, hks, _, hext2, hce2, hden⟩ := hmk
          obtain ⟨hinv2, hstep2⟩ := cfkMirrorInv_of_sameConsts_envExt (ceilLim := ceilLim) hctx hinv1 hext2 hce2 hcs hrr hpt hks
          cases hs2 : isSentinel32 id with
          | true => simp only [↓reduceIte]; exact ⟨hinv2, hstep1.trans hinv.kmNoEmpty hstep2, fun h => Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hD : ExprDenotes (ConIxArena.ofEnv e1 64 64) id (cfkRenExpr lps (HExpr.sort hS mS u).toExpr) := hden hs2
            exact ⟨cfkMirrorInv_of_enmInsert hinv2 hTag huDef trivial trivial hD,
                   hstep1.trans hinv.kmNoEmpty hstep2, fun _ => ⟨huDef, trivial, trivial, hD⟩⟩
      | const hC mC k us =>
        dsimp only
        have hc := ihConst k env km nuc enm hinv
        rcases hrC : cfkMirrorConst ctx ceilLim fuel' k env km nuc enm with ⟨okC, env1, km1, nuc1, enm1, cid⟩
        rw [hrC] at hc; dsimp only at hc ⊢
        obtain ⟨hinv1, hstep1, hokC, _⟩ := hc
        cases okC with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨hinv1, hstep1, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨_, _, hkeyC, hkNE⟩ := hokC rfl
          rcases env1 with ⟨lv1, ex1, cs1, rr1, pt1, tk1, ck1, fl1⟩
          dsimp only at hinv1 hstep1 hkeyC ⊢
          have hus := cfkInternEnvLevels_spec hlt hnd us ⟨lv1, ex1, cs1, rr1, pt1, tk1, ck1, fl1⟩
            (emptyU32 us.length) [] hinv1.envInv (by simp [emptyU32]) (fun _ hi => nomatch hi)
          rcases huEq : cfkInternEnvLevels lps us lv1 (emptyU32 us.length) with ⟨okU, l1, uIds⟩
          rw [huEq] at hus; dsimp only at hus ⊢
          obtain ⟨hextL, hce2, huSpec⟩ := hus
          obtain ⟨hinv2, hstep2⟩ := cfkMirrorInv_of_sameConsts_envExt (ceilLim := ceilLim) hctx hinv1 hextL hce2 rfl rfl rfl rfl
          have hstep12 := hstep1.trans hinv.kmNoEmpty hstep2
          cases okU with
          | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨hinv2, hstep12, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨huDefs, huSz, huDens⟩ := huSpec rfl
            let env2 : ConIxEnv := ⟨l1, ex1, cs1, rr1, pt1, tk1, ck1, fl1⟩
            have hmk := ConIxEnv.mkConst_spec env2 cid uIds (Ls := us.map (cfkRenLvl lps)) hce2
              (by simp [huSz]) (fun i hi => by simpa using huDens i (by simpa using hi))
            rcases hmkEq : env2.mkConst cid uIds with ⟨e1, id⟩
            rw [hmkEq] at hmk; dsimp only at hmk ⊢
            obtain ⟨_, hcs, hrr, hpt, _, hks, _, hext3, hce3, hden⟩ := hmk
            obtain ⟨hinv3, hstep3⟩ := cfkMirrorInv_of_sameConsts_envExt (ceilLim := ceilLim) hctx hinv2 hext3 hce3 hcs hrr hpt hks
            cases hs : isSentinel32 id with
            | true => simp only [↓reduceIte]; exact ⟨hinv3, hstep12.trans hinv.kmNoEmpty hstep3, fun h => Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hDef : (HExpr.const hC mC k us).toExpr.allLevelParamsDefined lps = true :=
                List.all_eq_true.mpr huDefs
              have hD : ExprDenotes (ConIxArena.ofEnv e1 64 64) id (cfkRenExpr lps (HExpr.const hC mC k us).toExpr) := by
                have h1 := hden hs
                have hk2 : env2.keyOfCid cid = k := hkeyC
                rw [hk2] at h1; exact h1
              exact ⟨cfkMirrorInv_of_enmInsert hinv3 hTag hDef trivial hkNE hD,
                     hstep12.trans hinv.kmNoEmpty hstep3, fun _ => ⟨hDef, trivial, hkNE, hD⟩⟩
      | app hA mA f a =>
        dsimp only
        have h1 := ihExpr lps lpsTag f env km nuc enm (budget - 1) hlt hnd hTag hinv
        rcases hr1 : cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' f env km nuc enm (budget - 1) with
          ⟨ok1, e1, km1, nuc1, enm1, fid, b1⟩
        rw [hr1] at h1; dsimp only at h1 ⊢
        obtain ⟨hinv1, hstep1, hok1⟩ := h1
        cases ok1 with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨hinv1, hstep1, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hfDef, hfNoL, hfNE, hfDen⟩ := hok1 rfl
          have h2 := ihExpr lps lpsTag a e1 km1 nuc1 enm1 b1 hlt hnd hTag hinv1
          rcases hr2 : cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' a e1 km1 nuc1 enm1 b1 with
            ⟨ok2, e2, km2, nuc2, enm2, aid, b2⟩
          rw [hr2] at h2; dsimp only at h2 ⊢
          obtain ⟨hinv2, hstep2, hok2⟩ := h2
          have hstep12 := hstep1.trans hinv.kmNoEmpty hstep2
          cases ok2 with
          | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨hinv2, hstep12, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨haDef, haNoL, haNE, haDen⟩ := hok2 rfl
            have hfDen2 := exprDenotes_of_envExt_noEmptyKeys (a₁ := ConIxArena.ofEnv e1 64 64)
              (a₂ := ConIxArena.ofEnv e2 64 64) (by simpa [env_ofEnv] using hstep2.envExt)
              (by simpa [env_ofEnv] using hinv1.keysClean) rfl rfl hfDen (cfkRenExpr_noEmptyKeys _ _ hfNE)
            have hmk := ConIxEnv.mkApp_spec e2 fid aid hinv2.envInv hfDen2 haDen
            rcases hmkEq : e2.mkApp fid aid with ⟨e3, id⟩
            rw [hmkEq] at hmk; dsimp only at hmk ⊢
            obtain ⟨_, hcs, hrr, hpt, _, hks, _, hext3, hce3, hden⟩ := hmk
            obtain ⟨hinv3, hstep3⟩ := cfkMirrorInv_of_sameConsts_envExt (ceilLim := ceilLim) hctx hinv2 hext3 hce3 hcs hrr hpt hks
            cases hs : isSentinel32 id with
            | true => simp only [↓reduceIte]; exact ⟨hinv3, hstep12.trans hinv.kmNoEmpty hstep3, fun h => Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hDef : (HExpr.app hA mA f a).toExpr.allLevelParamsDefined lps = true := by
                simp [HExpr.toExpr, Expr.allLevelParamsDefined, hfDef, haDef]
              have hD : ExprDenotes (ConIxArena.ofEnv e3 64 64) id (cfkRenExpr lps (HExpr.app hA mA f a).toExpr) := hden hs
              exact ⟨cfkMirrorInv_of_enmInsert hinv3 hTag hDef ⟨hfNoL, haNoL⟩ ⟨hfNE, haNE⟩ hD,
                     hstep12.trans hinv.kmNoEmpty hstep3, fun _ => ⟨hDef, ⟨hfNoL, haNoL⟩, ⟨hfNE, haNE⟩, hD⟩⟩
      | lam hL mL ty bd bm =>
        dsimp only
        cases hpw : pwCodeValid (cfkEncodePwCode lps bm.pw) with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hpwDef := cfkEncodePwCode_paramsDefined hlt hnd hpw
          have hpwSub := cfkEncodePwCode_eq_substPW hlt hnd hpw
          have h1 := ihExpr lps lpsTag ty env km nuc enm (budget - 1) hlt hnd hTag hinv
          rcases hr1 : cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' ty env km nuc enm (budget - 1) with
            ⟨ok1, e1, km1, nuc1, enm1, tid, b1⟩
          rw [hr1] at h1; dsimp only at h1 ⊢
          obtain ⟨hinv1, hstep1, hok1⟩ := h1
          cases ok1 with
          | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨hinv1, hstep1, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨htDef, htNoL, htNE, htDen⟩ := hok1 rfl
            have h2 := ihExpr lps lpsTag bd e1 km1 nuc1 enm1 b1 hlt hnd hTag hinv1
            rcases hr2 : cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' bd e1 km1 nuc1 enm1 b1 with
              ⟨ok2, e2, km2, nuc2, enm2, bid, b2⟩
            rw [hr2] at h2; dsimp only at h2 ⊢
            obtain ⟨hinv2, hstep2, hok2⟩ := h2
            have hstep12 := hstep1.trans hinv.kmNoEmpty hstep2
            cases ok2 with
            | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨hinv2, hstep12, fun h => Bool.noConfusion h⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hbDef, hbNoL, hbNE, hbDen⟩ := hok2 rfl
              have htDen2 := exprDenotes_of_envExt_noEmptyKeys (a₁ := ConIxArena.ofEnv e1 64 64)
                (a₂ := ConIxArena.ofEnv e2 64 64) (by simpa [env_ofEnv] using hstep2.envExt)
                (by simpa [env_ofEnv] using hinv1.keysClean) rfl rfl htDen (cfkRenExpr_noEmptyKeys _ _ htNE)
              have hmk := ConIxEnv.mkLam_spec e2 tid bid (cfkEncodePwCode lps bm.pw) hinv2.envInv htDen2 hbDen
              rcases hmkEq : e2.mkLam tid bid (cfkEncodePwCode lps bm.pw) with ⟨e3, id⟩
              rw [hmkEq] at hmk; dsimp only at hmk ⊢
              obtain ⟨_, hcs, hrr, hpt, _, hks, _, hext3, hce3, hden⟩ := hmk
              obtain ⟨hinv3, hstep3⟩ := cfkMirrorInv_of_sameConsts_envExt (ceilLim := ceilLim) hctx hinv2 hext3 hce3 hcs hrr hpt hks
              cases hs : isSentinel32 id with
              | true => simp only [↓reduceIte]; exact ⟨hinv3, hstep12.trans hinv.kmNoEmpty hstep3, fun h => Bool.noConfusion h⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hDef : (HExpr.lam hL mL ty bd bm).toExpr.allLevelParamsDefined lps = true := by
                  simp [HExpr.toExpr, Expr.allLevelParamsDefined, htDef, hbDef, hpwDef]
                have hD : ExprDenotes (ConIxArena.ofEnv e3 64 64) id (cfkRenExpr lps (HExpr.lam hL mL ty bd bm).toExpr) := by
                  have h1 := hden hs; rw [hpwSub] at h1
                  have hbm : ({ pw := Level.substPW lps (List.map Level.param (List.range lps.length)) bm.pw } : BinderMeta) =
                      { bm with pw := Level.substPW lps (List.map Level.param (List.range lps.length)) bm.pw } :=
                    congrArg (BinderMeta.mk _) (Subsingleton.elim _ _)
                  rw [hbm] at h1; exact h1
                exact ⟨cfkMirrorInv_of_enmInsert hinv3 hTag hDef ⟨htNoL, hbNoL⟩ ⟨htNE, hbNE⟩ hD,
                       hstep12.trans hinv.kmNoEmpty hstep3, fun _ => ⟨hDef, ⟨htNoL, hbNoL⟩, ⟨htNE, hbNE⟩, hD⟩⟩
      | forallE hF mF ty bd bm =>
        dsimp only
        cases hpw : pwCodeValid (cfkEncodePwCode lps bm.pw) with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hpwDef := cfkEncodePwCode_paramsDefined hlt hnd hpw
          have hpwSub := cfkEncodePwCode_eq_substPW hlt hnd hpw
          have h1 := ihExpr lps lpsTag ty env km nuc enm (budget - 1) hlt hnd hTag hinv
          rcases hr1 : cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' ty env km nuc enm (budget - 1) with
            ⟨ok1, e1, km1, nuc1, enm1, tid, b1⟩
          rw [hr1] at h1; dsimp only at h1 ⊢
          obtain ⟨hinv1, hstep1, hok1⟩ := h1
          cases ok1 with
          | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨hinv1, hstep1, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨htDef, htNoL, htNE, htDen⟩ := hok1 rfl
            have h2 := ihExpr lps lpsTag bd e1 km1 nuc1 enm1 b1 hlt hnd hTag hinv1
            rcases hr2 : cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' bd e1 km1 nuc1 enm1 b1 with
              ⟨ok2, e2, km2, nuc2, enm2, bid, b2⟩
            rw [hr2] at h2; dsimp only at h2 ⊢
            obtain ⟨hinv2, hstep2, hok2⟩ := h2
            have hstep12 := hstep1.trans hinv.kmNoEmpty hstep2
            cases ok2 with
            | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨hinv2, hstep12, fun h => Bool.noConfusion h⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hbDef, hbNoL, hbNE, hbDen⟩ := hok2 rfl
              have htDen2 := exprDenotes_of_envExt_noEmptyKeys (a₁ := ConIxArena.ofEnv e1 64 64)
                (a₂ := ConIxArena.ofEnv e2 64 64) (by simpa [env_ofEnv] using hstep2.envExt)
                (by simpa [env_ofEnv] using hinv1.keysClean) rfl rfl htDen (cfkRenExpr_noEmptyKeys _ _ htNE)
              have hmk := ConIxEnv.mkForallE_spec e2 tid bid (cfkEncodePwCode lps bm.pw) hinv2.envInv htDen2 hbDen
              rcases hmkEq : e2.mkForallE tid bid (cfkEncodePwCode lps bm.pw) with ⟨e3, id⟩
              rw [hmkEq] at hmk; dsimp only at hmk ⊢
              obtain ⟨_, hcs, hrr, hpt, _, hks, _, hext3, hce3, hden⟩ := hmk
              obtain ⟨hinv3, hstep3⟩ := cfkMirrorInv_of_sameConsts_envExt (ceilLim := ceilLim) hctx hinv2 hext3 hce3 hcs hrr hpt hks
              cases hs : isSentinel32 id with
              | true => simp only [↓reduceIte]; exact ⟨hinv3, hstep12.trans hinv.kmNoEmpty hstep3, fun h => Bool.noConfusion h⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hDef : (HExpr.forallE hF mF ty bd bm).toExpr.allLevelParamsDefined lps = true := by
                  simp [HExpr.toExpr, Expr.allLevelParamsDefined, htDef, hbDef, hpwDef]
                have hD : ExprDenotes (ConIxArena.ofEnv e3 64 64) id (cfkRenExpr lps (HExpr.forallE hF mF ty bd bm).toExpr) := by
                  have h1 := hden hs; rw [hpwSub] at h1
                  have hbm : ({ pw := Level.substPW lps (List.map Level.param (List.range lps.length)) bm.pw } : BinderMeta) =
                      { bm with pw := Level.substPW lps (List.map Level.param (List.range lps.length)) bm.pw } :=
                    congrArg (BinderMeta.mk _) (Subsingleton.elim _ _)
                  rw [hbm] at h1; exact h1
                exact ⟨cfkMirrorInv_of_enmInsert hinv3 hTag hDef ⟨htNoL, hbNoL⟩ ⟨htNE, hbNE⟩ hD,
                       hstep12.trans hinv.kmNoEmpty hstep3, fun _ => ⟨hDef, ⟨htNoL, hbNoL⟩, ⟨htNE, hbNE⟩, hD⟩⟩
      | letE _ _ _ _ _ _ =>
        exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun h => Bool.noConfusion h⟩
      | lit hLt mLt l =>
        cases l with
        | natVal n =>
          dsimp only
          have hmk := ConIxEnv.mkNatLit_spec env n hinv.envInv
          rcases hmkEq : env.mkNatLit n with ⟨e1, id⟩
          rw [hmkEq] at hmk; dsimp only at hmk ⊢
          obtain ⟨_, hcs, hrr, hpt, _, hks, _, hext, hce1, hden⟩ := hmk
          obtain ⟨hinv1, hstep1⟩ := cfkMirrorInv_of_sameConsts_envExt (ceilLim := ceilLim) hctx hinv hext hce1 hcs hrr hpt hks
          cases hs : isSentinel32 id with
          | true => simp only [↓reduceIte]; exact ⟨hinv1, hstep1, fun h => Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hD : ExprDenotes (ConIxArena.ofEnv e1 64 64) id (cfkRenExpr lps (HExpr.lit hLt mLt (.natVal n)).toExpr) := hden hs
            exact ⟨cfkMirrorInv_of_enmInsert hinv1 hTag rfl trivial trivial hD, hstep1, fun _ => ⟨rfl, trivial, trivial, hD⟩⟩
        | strVal s =>
          dsimp only
          cases hbs : Nat.blt s.toUTF8.data.size 0x100000000 with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hmk := ConIxEnv.mkStrLit_spec env s.toUTF8.data hinv.envInv
            rcases hmkEq : env.mkStrLit s.toUTF8.data with ⟨e1, id⟩
            rw [hmkEq] at hmk; dsimp only at hmk ⊢
            obtain ⟨_, hcs, hrr, hpt, _, hks, _, hext, hce1, hden⟩ := hmk
            obtain ⟨hinv1, hstep1⟩ := cfkMirrorInv_of_sameConsts_envExt (ceilLim := ceilLim) hctx hinv hext hce1 hcs hrr hpt hks
            cases hs : isSentinel32 id with
            | true => simp only [↓reduceIte]; exact ⟨hinv1, hstep1, fun h => Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hD0, hStr⟩ := hden hs
              rw [hStr s rfl] at hD0
              have hD : ExprDenotes (ConIxArena.ofEnv e1 64 64) id (cfkRenExpr lps (HExpr.lit hLt mLt (.strVal s)).toExpr) := hD0
              exact ⟨cfkMirrorInv_of_enmInsert hinv1 hTag rfl trivial trivial hD, hstep1, fun _ => ⟨rfl, trivial, trivial, hD⟩⟩
      | proj hP mP sn i sub =>
        dsimp only
        cases hi : Nat.blt i 0x100000000 with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hiLt : i < 2 ^ 32 := (nat_blt_eq_true _ _).mp hi
          have hc := ihConst sn env km nuc enm hinv
          rcases hrC : cfkMirrorConst ctx ceilLim fuel' sn env km nuc enm with ⟨okC, e1, km1, nuc1, enm1, scid⟩
          rw [hrC] at hc; dsimp only at hc ⊢
          obtain ⟨hinv1, hstep1, hokC, _⟩ := hc
          cases okC with
          | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨hinv1, hstep1, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨_, _, hkeyS, hsnNE⟩ := hokC rfl
            have hs1 := ihExpr lps lpsTag sub e1 km1 nuc1 enm1 (budget - 1) hlt hnd hTag hinv1
            rcases hrS : cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' sub e1 km1 nuc1 enm1 (budget - 1) with
              ⟨ok1, e2, km2, nuc2, enm2, sid, b1⟩
            rw [hrS] at hs1; dsimp only at hs1 ⊢
            obtain ⟨hinv2, hstep2, hok1⟩ := hs1
            have hstep12 := hstep1.trans hinv.kmNoEmpty hstep2
            cases ok1 with
            | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨hinv2, hstep12, fun h => Bool.noConfusion h⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hsDef, hsNoL, hsNE, hsDen⟩ := hok1 rfl
              have hkeyS2 : e2.keyOfCid scid = sn :=
                (hstep2.envExt.keysAgree scid (hkeyS ▸ hsnNE)).trans hkeyS
              have hmk := ConIxEnv.mkProj_spec e2 scid (UInt32.ofNat i) sid hinv2.envInv hsDen
              rcases hmkEq : e2.mkProj scid (UInt32.ofNat i) sid with ⟨e3, id⟩
              rw [hmkEq] at hmk; dsimp only at hmk ⊢
              obtain ⟨_, hcs, hrr, hpt, _, hks, _, hext3, hce3, hden⟩ := hmk
              obtain ⟨hinv3, hstep3⟩ := cfkMirrorInv_of_sameConsts_envExt (ceilLim := ceilLim) hctx hinv2 hext3 hce3 hcs hrr hpt hks
              cases hs : isSentinel32 id with
              | true => simp only [↓reduceIte]; exact ⟨hinv3, hstep12.trans hinv.kmNoEmpty hstep3, fun h => Bool.noConfusion h⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hD : ExprDenotes (ConIxArena.ofEnv e3 64 64) id (cfkRenExpr lps (HExpr.proj hP mP sn i sub).toExpr) := by
                  have h1 := hden hs; rw [hkeyS2, u32_ofNat_toNat hiLt] at h1; exact h1
                exact ⟨cfkMirrorInv_of_enmInsert hinv3 hTag hsDef hsNoL ⟨hsnNE, hsNE⟩ hD,
                       hstep12.trans hinv.kmNoEmpty hstep3, fun _ => ⟨hsDef, hsNoL, ⟨hsnNE, hsNE⟩, hD⟩⟩

private theorem cfkMirrorConst_step {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ceilLim fuel' : Nat}
    (hctx : CfkCtxSpec ctx envAt)
    (ihConst : CfkMirrorConstSpec ctx envAt ceilLim fuel')
    (ihProj : CfkInternProjBodiesSpec ctx envAt ceilLim fuel')
    (ihRec : ∀ ceilLim' : Nat, CfkInternRecRulesSpec ctx envAt ceilLim' fuel')
    (ihExpr : CfkInternEnvExprSpec ctx envAt ceilLim fuel') :
    CfkMirrorConstSpec ctx envAt ceilLim (fuel' + 1) := by
  intro k env km nuc enm hinv
  unfold cfkMirrorConst; dsimp only
  cases hfl : (km.getRaw k == cfkFailedCid32) with
  | true =>
    simp only [↓reduceIte]
    exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun h => Bool.noConfusion h,
      fun _ hk => Or.inr (Or.inl (by rw [← hk, (beqU32_eq_true _ _).mp hfl]; decide))⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hNeFl : km.getRaw k ≠ cfkFailedCid32 := fun h => by rw [h] at hfl; exact absurd hfl (by decide)
    cases hnf : (km.getRaw k != notFound32) with
    | true =>
      simp only [↓reduceIte]
      have hNeNF : km.getRaw k ≠ notFound32 := fun h => by rw [h] at hnf; exact absurd hnf (by decide)
      obtain ⟨hkeyHit, hkNE, _⟩ := hinv.kmSound k hNeNF hNeFl
      cases hneE : (cmetaKind (env.consts.meta0At (km.getRaw k)) != ckindEmpty) with
      | true =>
        simp only [↓reduceIte]
        exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun _ => ⟨hNeNF, hNeFl, hkeyHit, hkNE⟩,
          fun _ hk => Or.inr (Or.inl (hk ▸ hNeNF))⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun _ => ⟨hNeNF, hNeFl, hkeyHit, hkNE⟩,
          fun _ hk => Or.inr (Or.inl (hk ▸ hNeNF))⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hAbsent : km.getRaw k = notFound32 := by
        apply Classical.byContradiction; intro hne
        have : (km.getRaw k != notFound32) = true := by
          unfold bne; cases hb : (km.getRaw k == notFound32) with
          | false => rfl | true => exact absurd ((beqU32_eq_true _ _).mp hb) hne
        rw [this] at hnf; exact Bool.noConfusion hnf
      cases hfs : ctx.findSlot? k with
      | none =>
        refine ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun h => Bool.noConfusion h, fun _ hk => ?_⟩
        refine Or.inr (Or.inr (Or.inl ?_))
        unfold Ix.Kernel.FinalHEnv.hasAt; unfold Ix.Kernel.FinalHEnv.findSlot? at hfs
        rw [hk] at hfs; dsimp only at hfs ⊢; rw [hfs]
      | some p =>
        rcases p with ⟨slot, hci⟩; dsimp only
        cases hbad : (!Nat.ble slot.toNat ceilLim || slot == (0 : UInt32) ||
            isReservedCfkEmptyKey k || !u32Lt nuc (0x10000000 : UInt32)) with
        | true =>
          simp only [↓reduceIte]
          refine ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun h => Bool.noConfusion h, fun _ hk => ?_⟩
          rcases Bool.or_eq_true_iff.mp hbad with h123 | h4
          · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
            · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
              · refine Or.inr (Or.inr (Or.inl ?_))
                unfold Ix.Kernel.FinalHEnv.hasAt; unfold Ix.Kernel.FinalHEnv.findSlot? at hfs
                rw [hk] at hfs; dsimp only at hfs ⊢; rw [hfs]
                cases hb : Nat.ble slot.toNat ceilLim <;> simp [hb] at h1 ⊢
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hci, by rw [← hk, ← (beqU32_eq_true _ _).mp h2]; exact hfs⟩)))
            · rw [hk] at h3; exact absurd h3 (by decide)
          · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
            cases hb : u32Lt nuc 268435456 with
            | true => simp [hb] at h4
            | false =>
              apply Classical.byContradiction; intro hlt
              have h268 : (268435456 : UInt32).toNat = 268435456 := by decide
              rw [(u32Lt_eq_true _ _).mpr (by omega)] at hb; exact Bool.noConfusion hb
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨h123, hnucB⟩ := Bool.or_eq_false_iff.mp hbad
          obtain ⟨h12, hresB⟩ := Bool.or_eq_false_iff.mp h123
          obtain ⟨hceilB, hslot0B⟩ := Bool.or_eq_false_iff.mp h12
          have hSlotLeCeil : Nat.ble slot.toNat ceilLim = true := by
            cases hb : Nat.ble slot.toNat ceilLim with
            | true => rfl | false => rw [hb] at hceilB; exact Bool.noConfusion hceilB
          have hSlotNe0 : slot ≠ (0 : UInt32) := fun h => by
            rw [h] at hslot0B; exact absurd hslot0B (by decide)
          have hkNE : ¬ isConIxEmptyKey k := not_isConIxEmptyKey_of_not_reserved hresB
          have hnucLt : nuc.toNat < 0x10000000 := by
            cases hb : u32Lt nuc (0x10000000 : UInt32) with
            | true => exact (u32Lt_eq_true _ _).mp hb
            | false => rw [hb] at hnucB; exact Bool.noConfusion hnucB
          have hres := reserveCfkCid_spec hctx hinv hAbsent hkNE hnucLt
          rcases hresEq : reserveCfkCid env km nuc k with ⟨env0, km1, nuc1, cid⟩
          rw [hresEq] at hres; dsimp only at hres ⊢
          obtain ⟨hinv0, hext0, hcs0, _, _, _, _, hnucLe0, hcidNF, hcidFL, hkey0, hEmp0, hRole0, hkm1K, hkm1Oth, _⟩ := hres
          have hstep0 : CfkStepRel ctx ceilLim env km nuc env0 km1 nuc1 :=
            ⟨hext0, hnucLe0, fun k' hne => hkm1Oth k' (fun he => hne (he ▸ hAbsent)),
             fun c he _ => hcs0 ▸ he, fun _ lim => by rw [hcs0]⟩
          have hEmpOrig : cmetaKind (env.consts.meta0At cid) = ckindEmpty := hcs0 ▸ hEmp0
          have hFailFrom : ∀ (envX : ConIxEnv) (kmX : CfkKeyMap) (nucX : ConstId) (enmX : HExprScratchMemo),
              CfkMirrorInv ctx envAt envX kmX nucX enmX →
              CfkStepRel ctx ceilLim env0 km1 nuc1 envX kmX nucX →
              CfkMirrorInv ctx envAt envX (kmX.insert k cfkFailedCid32) nucX enmX ∧
              CfkStepRel ctx ceilLim env km nuc envX (kmX.insert k cfkFailedCid32) nucX ∧
              (kmX.insert k cfkFailedCid32).getRaw k ≠ notFound32 := fun envX kmX nucX enmX hinvX hstX =>
            let ⟨hiF, hsF⟩ := cfkMirrorInv_of_markFailed hinvX hAbsent (hstep0.trans hinv.kmNoEmpty hstX)
              ((hstX.kmMono k (hkm1K ▸ hcidNF)).trans hkm1K) hcidNF
              (hstX.inProg cid hEmp0 (by rw [hkey0, hkm1K]; exact hcidNF)) hkNE
            let hiIns := cfkKeyMap_insert_spec hinvX.kmWF k cfkFailedCid32 (by decide)
              (Nat.le_trans hinvX.kmLenLeNuc hinvX.nucLeMax)
            ⟨hiF, hsF, by rw [hiIns.2.2.2.2.1]; decide⟩
          have hNotProj : ∀ (hci' : HConstInfo .anon),
              hci = hci' → (match hci' with | .projInfo _ => False | _ => True) →
              let cv := hci'.toConstantVal
              let lps := cv.levelParams
              let res :=
                if !Nat.blt lps.length 64 || !natListNodupFO lps then
                  (false, env0, km1.insert k cfkFailedCid32, nuc1, enm, notFound32)
                else
                  let lpsTag := cfkPackLpsTag lps
                  let nLvls := UInt32.ofNat lps.length
                  let (okT, env1, km2, nuc2, enm1, tyId, _) :=
                    cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' cv.type env0 km1 nuc1 enm cfkEnvInternBudget
                  if !okT then
                    (false, env1, km2.insert k cfkFailedCid32, nuc2, enm1, notFound32)
                  else
                    let declLimEff := cfkEffDeclLimForTy env1 tyId (slot - (1 : UInt32))
                    match hci' with
                    | .axiomInfo _ =>
                      (true, installConstWithMasks env1 cid cv.name ckindAxiom hintOpaque false nLvls tyId nullHandle 0 0 declLimEff 0 0, km2, nuc2, enm1, cid)
                    | .thmInfo _ _ =>
                      (true, installConstWithMasks env1 cid cv.name ckindThm hintOpaque false nLvls tyId nullHandle 0 0 declLimEff 0 0, km2, nuc2, enm1, cid)
                    | .defnInfo _ valH hint =>
                      let (okV, env2, km3, nuc3, enm2, valId, _) :=
                        cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' valH env1 km2 nuc2 enm1 cfkEnvInternBudget
                      let safeVal := if okV then valId else nullHandle
                      let (hKind, hHeight) := match hint with
                        | .abbrev => (hintAbbrev, (0 : UInt32))
                        | .regular h => (hintRegular, UInt32.ofNat h)
                        | .opaque => (hintOpaque, (0 : UInt32))
                      (true, installConstWithMasks env2 cid cv.name ckindDefn hKind okV nLvls tyId safeVal hHeight 0 (cfkEffDeclLimForTy env2 tyId (slot - (1 : UInt32))) 0 0, km3, nuc3, enm2, cid)
                    | .ctorInfo _ nP nF _ _ =>
                      if !Nat.blt nP 65536 || !Nat.blt nF 65536 then
                        (false, env1, km2.insert k cfkFailedCid32, nuc2, enm1, notFound32)
                      else
                        (true, installConstWithMasks env1 cid cv.name ckindCtor hintOpaque false nLvls tyId nullHandle (packHiLo16 (UInt32.ofNat nP) (UInt32.ofNat nF)) (0 : UInt32) declLimEff 0 0, km2, nuc2, enm1, cid)
                    | .indInfo _ caps =>
                      let okUnit := caps.unitlike && !keyListContainsFO reservedBasisNames cv.name &&
                        match cfkPiSortArity cv.type 0 with
                        | some n => Nat.beq n caps.unitParams
                        | none => false
                      let cBits : UInt32 :=
                        (if okUnit then indCapUnitLike else 0) ||| (if caps.ruleK then indCapRuleK else 0)
                      let envInd := installConstWithMasks env1 cid cv.name ckindInd hintOpaque false nLvls tyId nullHandle cBits 0 declLimEff 0 0
                      match ctx.findSlot? (projTableName cv.name) with
                      | some (pSlot, .projInfo tbl) =>
                        let (ctorMatch, cSlot, etaCtorOk) := match ctx.findSlot? tbl.ctor with
                          | some (cs, .ctorInfo cvC cnP cnF _ _) =>
                            (Nat.ble cs.toNat ceilLim && cs != (0 : UInt32) &&
                             Nat.beq cvC.levelParams.length tbl.levelParams.length,
                             cs,
                             Nat.beq cnP tbl.numParams && Nat.beq cnF tbl.numFields &&
                             cfkNatListEq cvC.levelParams cv.levelParams)
                          | _ => (false, (0 : UInt32), false)
                        if !Nat.ble pSlot.toNat ceilLim || pSlot == (0 : UInt32) ||
                            !Nat.blt tbl.levelParams.length 64 || !natListNodupFO tbl.levelParams ||
                            !cfkNatListEq tbl.levelParams cv.levelParams || !ctorMatch ||
                            !Nat.blt tbl.numParams 65536 ||
                            !Nat.beq tbl.bodies.size tbl.numFields || !Nat.beq tbl.guards.length tbl.numFields ||
                            !Nat.blt (tbl.numParams + tbl.numFields) 0x100000000 then
                          (true, envInd, km2, nuc2, enm1, cid)
                        else
                          let (okC, env2, km3, nuc3, enm2, cCid) := cfkMirrorConst ctx ceilLim fuel' tbl.ctor envInd km2 nuc2 enm1
                          if !okC then (true, env2, km3, nuc3, enm2, cid)
                          else
                            let ⟨el0, ex0, cs0, rr0, pt0, tk0, ck0, fl0⟩ := env2
                            let (l1, sSortId) := cfkInternEnvLevel el0 tbl.levelParams tbl.structSort
                            let env2a : ConIxEnv := ⟨l1, ex0, cs0, rr0, pt0, tk0, ck0, fl0⟩
                            if isSentinel32 sSortId || (Ix.Kernel.Level.isEquiv tbl.structSort .zero == some true && !l1.isAlwaysZeroAt sSortId.toNat) then
                              (true, env2a, km3, nuc3, enm2, cid)
                            else
                              let (okBs, env3, km4, nuc4, enm3, bodyIds) :=
                                cfkInternProjBodies ctx ceilLim tbl.levelParams (cfkPackLpsTag tbl.levelParams) tbl.bodies fuel' 0 env2a km3 nuc3 enm2 (emptyU32 tbl.bodies.size)
                              if !okBs then (true, env3, km4, nuc4, enm3, cid)
                              else
                                let ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩ := env3
                                let (okGs, l2, guardIds) := cfkInternEnvLevels tbl.levelParams tbl.guards el3 (emptyU32 tbl.guards.length)
                                if !okGs || !Nat.blt pt3.structCid.size 16777216 || !Nat.blt pt3.bodies.size 0x100000000 || !Nat.blt pt3.guards.size 0x100000000 then
                                  (true, ⟨l2, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩, km4, nuc4, enm3, cid)
                                else
                                  let (pt', ptIdx) := pt3.pushTable cid cCid (UInt32.ofNat tbl.levelParams.length) (UInt32.ofNat tbl.numParams) sSortId bodyIds guardIds
                                  let effDeclLim := u32Max (u32Max declLimEff (pSlot - (1 : UInt32))) (cSlot - (1 : UInt32))
                                  let okEta := caps.eta && etaCtorOk &&
                                    optKeyEqFO caps.etaCtor (some tbl.ctor) &&
                                    Nat.beq caps.etaParams tbl.numParams &&
                                    Nat.beq caps.etaFields tbl.numFields &&
                                    !keyListContainsFO reservedBasisNames cv.name &&
                                    !keyListContainsFO reservedBasisNames tbl.ctor
                                  let ⟨m0, ty, val, a0, a1, dl, nLo, nHi, md, cp⟩ := cs3
                                  let a0' := if okEta then a0.setIfInBounds cid.toNat ((a0.getD cid.toNat 0) ||| indCapEta) else a0
                                  (true, ⟨l2, ex3, ⟨m0, ty, val, a0', a1.setIfInBounds cid.toNat ptIdx, dl.setIfInBounds cid.toNat effDeclLim, nLo, nHi, md, cp⟩, rr3, pt', tk3, ck3, fl3⟩, km4, nuc4, enm3, cid)
                      | _ => (true, envInd, km2, nuc2, enm1, cid)
                    | .recInfo _ mI rP rules _ =>
                      if !Nat.blt mI 65536 || !Nat.blt rP 65536 then
                        (false, env1, km2.insert k cfkFailedCid32, nuc2, enm1, notFound32)
                      else
                        let (okRs, env2, km3, nuc3, enm2, rBuf) :=
                          if Nat.ble rP mI && cfkRecRulesUniqueCtors rules then
                            cfkInternRecRules ctx slot.toNat lps lpsTag rP fuel' rules env1 km2 nuc2 enm1 (RecRuleSoA.empty 4)
                          else (false, env1, km2, nuc2, enm1, RecRuleSoA.empty 0)
                        let a0 := packHiLo16 (UInt32.ofNat mI) (UInt32.ofNat rP)
                        let (env3, a1, recDeclLim) :=
                          if okRs && !Nat.beq rBuf.size 0 && Nat.blt env2.recRules.size 16777216 && Nat.blt rBuf.size 256 then
                            let ⟨elR, exR, csR, rrR, ptR, tkR, ckR, flR⟩ := env2
                            let envA : ConIxEnv := ⟨elR, exR, csR, cfkAppendRecRules rrR rBuf, ptR, tkR, ckR, flR⟩
                            (envA, packRecRulesSlice (UInt32.ofNat env2.recRules.size) (UInt32.ofNat rBuf.size),
                             cfkRecRulesMaxDeclLim envA rBuf rBuf.size 0 (cfkEffDeclLimForTy envA tyId (slot - (1 : UInt32))))
                          else (env2, (0 : UInt32), cfkEffDeclLimForTy env2 tyId (slot - (1 : UInt32)))
                        (true, installConstWithMasks env3 cid cv.name ckindRec hintOpaque false nLvls tyId nullHandle a0 a1 recDeclLim 0 0, km3, nuc3, enm2, cid)
                    | .projInfo _ => (false, env1, km2.insert k cfkFailedCid32, nuc2, enm1, notFound32)
              let (ok, env', km', nuc', enm', cidOut) := res
              CfkMirrorInv ctx envAt env' km' nuc' enm' ∧
              CfkStepRel ctx ceilLim env km nuc env' km' nuc' ∧
              (ok = true → cidOut ≠ notFound32 ∧ cidOut ≠ cfkFailedCid32 ∧ env'.keyOfCid cidOut = k ∧ ¬ isConIxEmptyKey k) ∧
              (0 < fuel' + 1 → k = .role .natSucc → CfkNatSuccClosed ctx ceilLim env' km' nuc') := by
            intro hci' hhciEq hnp
            subst hci
            dsimp only
            let cv := hci'.toConstantVal
            cases hlpBad : (!Nat.blt cv.levelParams.length 64 || !natListNodupFO cv.levelParams) with
            | true =>
              simp only [↓reduceIte]
              obtain ⟨hiF, hsF, hkmF⟩ := hFailFrom env0 km1 nuc1 enm hinv0 (CfkStepRel.refl _ _ _ _ _)
              exact ⟨hiF, hsF, fun h => Bool.noConfusion h, fun _ hk => Or.inr (Or.inl (hk ▸ hkmF))⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hlpLenB, hlpNdB⟩ := Bool.or_eq_false_iff.mp hlpBad
              have hLpsLt64 : cv.levelParams.length < 64 := by
                cases hb : Nat.blt cv.levelParams.length 64 with
                | true => exact (nat_blt_eq_true _ _).mp hb | false => rw [hb] at hlpLenB; exact Bool.noConfusion hlpLenB
              have hLpsNd : LevelParam.nodup cv.levelParams = true := by
                rw [← Ix.Kernel.natListNodupFO_eq]
                cases hb : natListNodupFO cv.levelParams with
                | true => rfl | false => rw [hb] at hlpNdB; exact Bool.noConfusion hlpNdB
              have hTy := ihExpr cv.levelParams (cfkPackLpsTag cv.levelParams) cv.type env0 km1 nuc1 enm
                cfkEnvInternBudget (by omega) hLpsNd rfl hinv0
              let rTy := cfkInternEnvExpr ctx ceilLim cv.levelParams (cfkPackLpsTag cv.levelParams) fuel'
                  cv.type env0 km1 nuc1 enm cfkEnvInternBudget
              obtain ⟨okT, env1, km2, nuc2, enm1, tyId, bRemT, hTyEq⟩ :
                  ∃ a b c d e f g, rTy = (a, b, c, d, e, f, g) :=
                ⟨rTy.1, rTy.2.1, rTy.2.2.1, rTy.2.2.2.1, rTy.2.2.2.2.1, rTy.2.2.2.2.2.1, rTy.2.2.2.2.2.2, rfl⟩
              change cfkInternEnvExpr ctx ceilLim cv.levelParams (cfkPackLpsTag cv.levelParams) fuel'
                  cv.type env0 km1 nuc1 enm cfkEnvInternBudget = _ at hTyEq
              dsimp only [cv] at hTy hTyEq
              simp only [hTyEq] at hTy ⊢
              obtain ⟨hinv1, hstep1, hokT⟩ := hTy
              cases okT with
              | false =>
                simp only [Bool.not_false, ↓reduceIte]
                obtain ⟨hiF, hsF, hkmF⟩ := hFailFrom env1 km2 nuc2 enm1 hinv1 hstep1
                exact ⟨hiF, hsF, fun h => Bool.noConfusion h, fun _ hk => Or.inr (Or.inl (hk ▸ hkmF))⟩
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨hTyDef, hTyNoL, hTyNE, hTyDen⟩ := hokT rfl
                have hstep01 := hstep0.trans hinv.kmNoEmpty hstep1
                have hkm2K : km2.getRaw k = cid := (hstep1.kmMono k (hkm1K ▸ hcidNF)).trans hkm1K
                have hkey1 : env1.keyOfCid cid = k := (hstep1.envExt.keysAgree cid (hkey0 ▸ hkNE)).trans hkey0
                have hEmp1 : cmetaKind (env1.consts.meta0At cid) = ckindEmpty :=
                  hstep1.inProg cid hEmp0 (by rw [hkey0, hkm1K]; exact hcidNF)
                have hCidLt2 : cidToRole? cid = none → cid.toNat < nuc2.toNat :=
                  (hinv1.kmSound k (hkm2K ▸ hcidNF) (hkm2K ▸ hcidFL)).2.2 |> fun f => by rw [hkm2K] at f; exact f
                have hnLvlsNat : (UInt32.ofNat cv.levelParams.length).toNat = cv.levelParams.length := u32_ofNat_toNat (by omega)
                have hTyInst : ∀ us : List Level, us.length = (UInt32.ofNat cv.levelParams.length).toNat →
                    (cfkRenExpr cv.levelParams cv.type.toExpr).instantiateLevelParams (List.range us.length) us =
                      cv.type.toExpr.instantiateLevelParams cv.levelParams us := fun us hus =>
                  cfkRenExpr_inst hLpsNd (hus.trans hnLvlsNat) _ hTyDef
                cases hci' with
                | projInfo _ => exact False.elim hnp
                | axiomInfo cv0 =>
                  have hcvName : cv0.name = k := hctx.findSlot_name hfs hSlotNe0
                  dsimp only [cv, HConstInfo.toConstantVal] at hLpsLt64 hLpsNd hTyDef hTyNoL hTyNE hTyDen hnLvlsNat hTyInst ⊢
                  rw [hcvName]
                  obtain ⟨hinvF, hstepF, hkeyF, _, _, _⟩ := cfkMirrorInv_of_installConst
                    (kind := ckindAxiom) (hintKind := hintOpaque) (canUnfold := false) (valId := nullHandle) (aux0 := 0) (aux1 := 0)
                    hctx hinv.kmNoEmpty hinv1 hAbsent hnucLt
                    hstep01 hSlotLeCeil hkm2K hcidNF hcidFL hkNE hkey1 hRole0 hEmp1 hEmpOrig hCidLt2
                    (by decide) (by decide) (by omega) hfs hSlotNe0 rfl rfl hnLvlsNat.symm
                    hTyDen (cfkRenExpr_noLetE hTyNoL) (cfkRenExpr_noEmptyKeys _ _ hTyNE) hTyInst
                    (Or.inl rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) _ (Nat.le_refl _) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                  exact ⟨hinvF, hstepF, fun _ => ⟨hcidNF, hcidFL, hkeyF, hkNE⟩,
                    fun _ hk => Or.inr (Or.inl (by rw [← hk, hkm2K]; exact hcidNF))⟩
                | thmInfo cv0 _ =>
                  have hcvName : cv0.name = k := hctx.findSlot_name hfs hSlotNe0
                  dsimp only [cv, HConstInfo.toConstantVal] at hLpsLt64 hLpsNd hTyDef hTyNoL hTyNE hTyDen hnLvlsNat hTyInst ⊢
                  rw [hcvName]
                  obtain ⟨hinvF, hstepF, hkeyF, _, _, _⟩ := cfkMirrorInv_of_installConst
                    (kind := ckindThm) (hintKind := hintOpaque) (canUnfold := false) (valId := nullHandle) (aux0 := 0) (aux1 := 0)
                    hctx hinv.kmNoEmpty hinv1 hAbsent hnucLt
                    hstep01 hSlotLeCeil hkm2K hcidNF hcidFL hkNE hkey1 hRole0 hEmp1 hEmpOrig hCidLt2
                    (by decide) (by decide) (by omega) hfs hSlotNe0 rfl rfl hnLvlsNat.symm
                    hTyDen (cfkRenExpr_noLetE hTyNoL) (cfkRenExpr_noEmptyKeys _ _ hTyNE) hTyInst
                    (Or.inl rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) _ (Nat.le_refl _) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                  exact ⟨hinvF, hstepF, fun _ => ⟨hcidNF, hcidFL, hkeyF, hkNE⟩,
                    fun _ hk => Or.inr (Or.inl (by rw [← hk, hkm2K]; exact hcidNF))⟩
                | defnInfo cv0 valH hint =>
                  have hcvName : cv0.name = k := hctx.findSlot_name hfs hSlotNe0
                  dsimp only [cv, HConstInfo.toConstantVal] at hLpsLt64 hLpsNd hTyDef hTyNoL hTyNE hTyDen hnLvlsNat hTyInst ⊢
                  have hVal := ihExpr cv0.levelParams (cfkPackLpsTag cv0.levelParams) valH env1 km2 nuc2 enm1
                    cfkEnvInternBudget (by omega) hLpsNd rfl hinv1
                  let rV := cfkInternEnvExpr ctx ceilLim cv0.levelParams (cfkPackLpsTag cv0.levelParams) fuel'
                      valH env1 km2 nuc2 enm1 cfkEnvInternBudget
                  obtain ⟨okV, env2, km3, nuc3, enm2, valId, bRemV, hValEq⟩ :
                      ∃ a b c d e f g, rV = (a, b, c, d, e, f, g) :=
                    ⟨rV.1, rV.2.1, rV.2.2.1, rV.2.2.2.1, rV.2.2.2.2.1, rV.2.2.2.2.2.1, rV.2.2.2.2.2.2, rfl⟩
                  change cfkInternEnvExpr ctx ceilLim cv0.levelParams (cfkPackLpsTag cv0.levelParams) fuel'
                      valH env1 km2 nuc2 enm1 cfkEnvInternBudget = _ at hValEq
                  simp only [hValEq] at hVal ⊢
                  obtain ⟨hinv2, hstep2, hokV⟩ := hVal
                  have hstep02 := hstep01.trans hinv.kmNoEmpty hstep2
                  have hkm3K : km3.getRaw k = cid := (hstep2.kmMono k (hkm2K ▸ hcidNF)).trans hkm2K
                  have hkey2 : env2.keyOfCid cid = k := (hstep2.envExt.keysAgree cid (hkey1 ▸ hkNE)).trans hkey1
                  have hEmp2 : cmetaKind (env2.consts.meta0At cid) = ckindEmpty :=
                    hstep2.inProg cid hEmp1 (by rw [hkey1, hkm2K]; exact hcidNF)
                  have hCidLt3 : cidToRole? cid = none → cid.toNat < nuc3.toNat :=
                    (hinv2.kmSound k (hkm3K ▸ hcidNF) (hkm3K ▸ hcidFL)).2.2 |> fun f => by rw [hkm3K] at f; exact f
                  have hTyDen2 := exprDenotes_of_envExt_noEmptyKeys (a₁ := ConIxArena.ofEnv env1 64 64)
                    (a₂ := ConIxArena.ofEnv env2 64 64) (by simpa [env_ofEnv] using hstep2.envExt)
                    (by simpa [env_ofEnv] using hinv1.keysClean) rfl rfl hTyDen (cfkRenExpr_noEmptyKeys _ _ hTyNE)
                  have hDefnSp : ckindDefn = ckindDefn → okV = true →
                      ∃ (cv' : ConstantVal .anon) (val : Expr .anon) (hint' : Ix.Kernel.ReducibilityHint) (ValRaw : Expr .anon),
                        (HConstInfo.defnInfo cv0 valH hint).toConstInfo = .defnInfo cv' val hint' ∧
                        NoLetE ValRaw ∧ ExprNoEmptyKeys ValRaw ∧
                        ExprDenotes (ConIxArena.ofEnv env2 64 64) (if okV = true then valId else nullHandle) ValRaw ∧
                        (∀ us : List Level, us.length = cv'.levelParams.length →
                          ValRaw.instantiateLevelParams (List.range us.length) us =
                            val.instantiateLevelParams cv'.levelParams us) := fun _ hok => by
                    obtain ⟨hvDef, hvNoL, hvNE, hvDen⟩ := hokV hok
                    refine ⟨cv0.toConstantVal, valH.toExpr, hint, cfkRenExpr cv0.levelParams valH.toExpr, rfl,
                            cfkRenExpr_noLetE hvNoL, cfkRenExpr_noEmptyKeys _ _ hvNE, by simp only [hok, ↓reduceIte]; exact hvDen,
                            fun us hus => cfkRenExpr_inst hLpsNd hus _ hvDef⟩
                  rw [hcvName]
                  let hintPair := match hint with
                    | .abbrev => (hintAbbrev, (0 : UInt32))
                    | .regular h => (hintRegular, UInt32.ofNat h)
                    | .opaque => (hintOpaque, (0 : UInt32))
                  obtain ⟨hinvF, hstepF, hkeyF, _, _, _⟩ := cfkMirrorInv_of_installConst
                    (kind := ckindDefn) (hintKind := hintPair.1)
                    (canUnfold := okV) (valId := if okV = true then valId else nullHandle)
                    (aux0 := hintPair.2) (aux1 := 0)
                    hctx hinv.kmNoEmpty hinv2 hAbsent hnucLt
                    hstep02 hSlotLeCeil hkm3K hcidNF hcidFL hkNE hkey2 hRole0 hEmp2 hEmpOrig hCidLt3
                    (by decide) (by decide) (by omega) hfs hSlotNe0 rfl rfl hnLvlsNat.symm
                    hTyDen2 (cfkRenExpr_noLetE hTyNoL) (cfkRenExpr_noEmptyKeys _ _ hTyNE) hTyInst
                    (Or.inl rfl) (fun h => absurd h (by decide)) hDefnSp (fun h => absurd h (by decide)) _ (Nat.le_refl _) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                  exact ⟨hinvF, hstepF, fun _ => ⟨hcidNF, hcidFL, hkeyF, hkNE⟩,
                    fun _ hk => Or.inr (Or.inl (by rw [← hk, hkm3K]; exact hcidNF))⟩
                | ctorInfo cv0 nP nF indO slO =>
                  have hcvName : cv0.name = k := hctx.findSlot_name hfs hSlotNe0
                  dsimp only [cv, HConstInfo.toConstantVal] at hLpsLt64 hLpsNd hTyDef hTyNoL hTyNE hTyDen hnLvlsNat hTyInst ⊢
                  cases hctBad : (!Nat.blt nP 65536 || !Nat.blt nF 65536) with
                  | true =>
                    simp only [↓reduceIte]
                    obtain ⟨hiF, hsF, hkmF⟩ := hFailFrom env1 km2 nuc2 enm1 hinv1 hstep1
                    exact ⟨hiF, hsF, fun h => Bool.noConfusion h, fun _ hk => Or.inr (Or.inl (hk ▸ hkmF))⟩
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hcvName]
                    obtain ⟨hinvF, hstepF, hkeyF, _, _, _⟩ := cfkMirrorInv_of_installConst
                      (kind := ckindCtor) (hintKind := hintOpaque) (canUnfold := false) (valId := nullHandle)
                      (aux0 := packHiLo16 (UInt32.ofNat nP) (UInt32.ofNat nF)) (aux1 := 0)
                      hctx hinv.kmNoEmpty hinv1 hAbsent hnucLt
                      hstep01 hSlotLeCeil hkm2K hcidNF hcidFL hkNE hkey1 hRole0 hEmp1 hEmpOrig hCidLt2
                      (by decide) (by decide) (by omega) hfs hSlotNe0 rfl rfl hnLvlsNat.symm
                      hTyDen (cfkRenExpr_noLetE hTyNoL) (cfkRenExpr_noEmptyKeys _ _ hTyNE) hTyInst
                      (Or.inl rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) _ (Nat.le_refl _) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                    exact ⟨hinvF, hstepF, fun _ => ⟨hcidNF, hcidFL, hkeyF, hkNE⟩,
                      fun _ hk => Or.inr (Or.inl (by rw [← hk, hkm2K]; exact hcidNF))⟩
                | indInfo cv0 caps =>
                  have hcvName : cv0.name = k := hctx.findSlot_name hfs hSlotNe0
                  dsimp only [cv, HConstInfo.toConstantVal] at hLpsLt64 hLpsNd hTyDef hTyNoL hTyNE hTyDen hnLvlsNat hTyInst ⊢
                  simp only [hcvName]
                  let okUnit := caps.unitlike && !keyListContainsFO reservedBasisNames k &&
                    match cfkPiSortArity cv0.type 0 with
                    | some n => Nat.beq n caps.unitParams
                    | none => false
                  let cBitsInd : UInt32 :=
                    (if okUnit then indCapUnitLike else 0) ||| (if caps.ruleK then indCapRuleK else 0)
                  have hNoEtaInit : (cBitsInd &&& indCapEta) = (0 : UInt32) := by
                    dsimp only [cBitsInd]
                    cases okUnit <;> cases caps.ruleK <;> decide
                  have hUnitSp : ckindInd = ckindInd → (cBitsInd &&& indCapUnitLike) ≠ (0 : UInt32) →
                      ∃ (cvT : ConstantVal .anon) (caps' : Ix.Kernel.IndCaps .anon),
                        (HConstInfo.indInfo cv0 caps).toConstInfo = .indInfo cvT caps' ∧
                        caps'.unitlike = true ∧
                        Ix.Kernel.reservedBasisNames.contains k = false ∧
                        (∀ (us : List Level) (args : List (Expr .anon)) (u : Level),
                          us.length = cvT.levelParams.length →
                          piResidual (cvT.type.instantiateLevelParams cvT.levelParams us) args = some (.sort u) →
                          args.length = caps'.unitParams) := fun _ hu => by
                    have hokU : okUnit = true := by
                      cases h1 : okUnit with
                      | true => rfl
                      | false =>
                        exfalso; dsimp only [cBitsInd] at hu; rw [h1] at hu
                        cases hrc : caps.ruleK <;> rw [hrc] at hu <;> exact hu (by decide)
                    dsimp only [okUnit] at hokU
                    obtain ⟨hu12, huAr⟩ := Bool.and_eq_true_iff.mp hokU
                    obtain ⟨hCapU, hNRB⟩ := Bool.and_eq_true_iff.mp hu12
                    have hNR : Ix.Kernel.reservedBasisNames.contains k = false := by
                      rw [← keyListContainsFO_eq]
                      cases hb : keyListContainsFO reservedBasisNames k with
                      | false => rfl | true => rw [hb] at hNRB; exact Bool.noConfusion hNRB
                    have hArEq : cfkPiSortArity cv0.type 0 = some caps.unitParams := by
                      cases har : cfkPiSortArity cv0.type 0 with
                      | none => rw [har] at huAr; exact Bool.noConfusion huAr
                      | some n =>
                        rw [har] at huAr; exact congrArg some (Nat.eq_of_beq_eq_true huAr)
                    exact ⟨cv0.toConstantVal, caps, rfl, hCapU, hNR,
                      fun us args u _ hpr => cfkPiSortArity_spec hArEq cv0.levelParams us args u hpr⟩
                  obtain ⟨hinvInd, hstepInd, hkeyInd, hcidLtInd, hKindInd, hDlInd⟩ :=
                    cfkMirrorInv_of_installConst
                      (kind := ckindInd) (hintKind := hintOpaque) (canUnfold := false) (valId := nullHandle)
                      (aux0 := cBitsInd) (aux1 := 0)
                      hctx hinv.kmNoEmpty hinv1 hAbsent hnucLt
                      hstep01 hSlotLeCeil hkm2K hcidNF hcidFL hkNE hkey1 hRole0 hEmp1 hEmpOrig hCidLt2
                      (by decide) (by decide) (by omega) hfs hSlotNe0 rfl rfl hnLvlsNat.symm
                      hTyDen (cfkRenExpr_noLetE hTyNoL) (cfkRenExpr_noEmptyKeys _ _ hTyNE) hTyInst
                      (Or.inl rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                      _ (Nat.le_refl _) (fun _ => hNoEtaInit) hUnitSp
                  let envInd := installConstWithMasks env1 cid k ckindInd hintOpaque false
                    (UInt32.ofNat cv0.levelParams.length) tyId nullHandle cBitsInd 0
                    (cfkEffDeclLimForTy env1 tyId (slot - (1 : UInt32))) 0 0 0
                  have hA0Ind : envInd.consts.aux0At cid = cBitsInd := by
                    have hinstInd := installConstWithMasks_spec env1 cid k ckindInd hintOpaque false
                      (UInt32.ofNat cv0.levelParams.length) tyId nullHandle cBitsInd 0
                      (cfkEffDeclLimForTy env1 tyId (slot - (1 : UInt32))) 0 0 0
                      hinv1.envInv hinv1.keysClean hinv1.emptyMeta0 hkNE (Or.inr hkey1) hRole0 hEmp1
                      (by decide) (by decide) (by omega) hTyDen
                    exact hinstInd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  cases hpfs : ctx.findSlot? (projTableName k) with
                  | none =>
                    exact ⟨hinvInd, hstepInd, fun _ => ⟨hcidNF, hcidFL, hkeyInd, hkNE⟩,
                      fun _ hk => Or.inr (Or.inl (by rw [← hk, hkm2K]; exact hcidNF))⟩
                  | some pp =>
                    rcases pp with ⟨pSlot, hpci⟩
                    cases hpci with
                    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ _ _ | indInfo _ _ | recInfo _ _ _ _ _ =>
                      exact ⟨hinvInd, hstepInd, fun _ => ⟨hcidNF, hcidFL, hkeyInd, hkNE⟩,
                        fun _ hk => Or.inr (Or.inl (by rw [← hk, hkm2K]; exact hcidNF))⟩
                    | projInfo tbl =>
                      dsimp only
                      rcases hCtorMatch : (match ctx.findSlot? tbl.ctor with
                        | some (cs, .ctorInfo cvC cnP cnF _ _) =>
                          (Nat.ble cs.toNat ceilLim && cs != (0 : UInt32) &&
                           Nat.beq cvC.levelParams.length tbl.levelParams.length,
                           cs,
                           Nat.beq cnP tbl.numParams && Nat.beq cnF tbl.numFields &&
                           cfkNatListEq cvC.levelParams cv0.levelParams)
                        | _ => (false, (0 : UInt32), false)) with ⟨ctorMatch, cSlot, etaCtorOk⟩
                      simp only [hCtorMatch]
                      cases hpBad : (!Nat.ble pSlot.toNat ceilLim || pSlot == (0 : UInt32) ||
                          !Nat.blt tbl.levelParams.length 64 || !natListNodupFO tbl.levelParams ||
                          !cfkNatListEq tbl.levelParams cv0.levelParams || !ctorMatch ||
                          !Nat.blt tbl.numParams 65536 ||
                          !Nat.beq tbl.bodies.size tbl.numFields || !Nat.beq tbl.guards.length tbl.numFields ||
                          !Nat.blt (tbl.numParams + tbl.numFields) 0x100000000) with
                      | true =>
                        simp only [↓reduceIte]
                        exact ⟨hinvInd, hstepInd, fun _ => ⟨hcidNF, hcidFL, hkeyInd, hkNE⟩,
                          fun _ hk => Or.inr (Or.inl (by rw [← hk, hkm2K]; exact hcidNF))⟩
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        obtain ⟨hp123456789, hpSumB⟩ := Bool.or_eq_false_iff.mp hpBad
                        obtain ⟨hp12345678, hpGdB⟩ := Bool.or_eq_false_iff.mp hp123456789
                        obtain ⟨hp1234567, hpBdB⟩ := Bool.or_eq_false_iff.mp hp12345678
                        obtain ⟨hp123456, hpNpB⟩ := Bool.or_eq_false_iff.mp hp1234567
                        obtain ⟨hp12345, hpCmB⟩ := Bool.or_eq_false_iff.mp hp123456
                        obtain ⟨hp1234, _⟩ := Bool.or_eq_false_iff.mp hp12345
                        obtain ⟨hp123, hpNdB⟩ := Bool.or_eq_false_iff.mp hp1234
                        obtain ⟨hp12, hpLpB⟩ := Bool.or_eq_false_iff.mp hp123
                        obtain ⟨_, hpSl0B⟩ := Bool.or_eq_false_iff.mp hp12
                        have hpSlotNe0 : pSlot ≠ (0 : UInt32) := fun h => by rw [h] at hpSl0B; exact absurd hpSl0B (by decide)
                        have hpLpsLt : tbl.levelParams.length < 64 := by
                          cases hb : Nat.blt tbl.levelParams.length 64 with
                          | true => exact (nat_blt_eq_true _ _).mp hb | false => rw [hb] at hpLpB; exact Bool.noConfusion hpLpB
                        have hpLpsNd : LevelParam.nodup tbl.levelParams = true := by
                          rw [← Ix.Kernel.natListNodupFO_eq]
                          cases hb : natListNodupFO tbl.levelParams with
                          | true => rfl | false => rw [hb] at hpNdB; exact Bool.noConfusion hpNdB
                        have hpNpLt : tbl.numParams < 65536 := by
                          cases hb : Nat.blt tbl.numParams 65536 with
                          | true => exact (nat_blt_eq_true _ _).mp hb | false => rw [hb] at hpNpB; exact Bool.noConfusion hpNpB
                        have hpBdSz : tbl.bodies.size = tbl.numFields := by
                          cases hb : Nat.beq tbl.bodies.size tbl.numFields with
                          | true => exact Nat.eq_of_beq_eq_true hb | false => rw [hb] at hpBdB; exact Bool.noConfusion hpBdB
                        have hpGdLen : tbl.guards.length = tbl.numFields := by
                          cases hb : Nat.beq tbl.guards.length tbl.numFields with
                          | true => exact Nat.eq_of_beq_eq_true hb | false => rw [hb] at hpGdB; exact Bool.noConfusion hpGdB
                        have hpSumLt : tbl.numParams + tbl.numFields < 2 ^ 32 := by
                          cases hb : Nat.blt (tbl.numParams + tbl.numFields) 0x100000000 with
                          | true => exact (nat_blt_eq_true _ _).mp hb | false => rw [hb] at hpSumB; exact Bool.noConfusion hpSumB
                        have hCtorInfo : ∃ (cvC : Ix.Kernel.HConstantVal .anon) (cnP cnF : Nat)
                            (indO : Option (Key .anon)) (slO : Bool),
                            ctx.findSlot? tbl.ctor = some (cSlot, .ctorInfo cvC cnP cnF indO slO) ∧
                            cvC.levelParams.length = tbl.levelParams.length ∧
                            (etaCtorOk = true → cnP = tbl.numParams ∧ cnF = tbl.numFields ∧ cvC.levelParams = cv0.levelParams) := by
                          have hcmT : ctorMatch = true := by
                            cases ctorMatch with | true => rfl | false => exact Bool.noConfusion hpCmB
                          cases hfc : ctx.findSlot? tbl.ctor with
                          | none => rw [hfc] at hCtorMatch; rw [hcmT] at hCtorMatch; cases hCtorMatch
                          | some pc =>
                            rcases pc with ⟨cs, hciC⟩; rw [hfc] at hCtorMatch
                            cases hciC with
                            | ctorInfo cvC cnP cnF indO slO =>
                              simp only [Prod.mk.injEq] at hCtorMatch
                              have hcsEq : cs = cSlot := hCtorMatch.2.1
                              subst hcsEq
                              have hcmEq := hCtorMatch.1.trans hcmT
                              have hetaEq := hCtorMatch.2.2
                              refine ⟨cvC, cnP, cnF, indO, slO, rfl, Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp hcmEq).2, fun hok => ?_⟩
                              have hetaT := hetaEq.trans hok
                              obtain ⟨h12, hlpB⟩ := Bool.and_eq_true_iff.mp hetaT
                              obtain ⟨hnpB, hnfB⟩ := Bool.and_eq_true_iff.mp h12
                              exact ⟨Nat.eq_of_beq_eq_true hnpB, Nat.eq_of_beq_eq_true hnfB, cfkNatListEq_sound hlpB⟩
                            | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ _ | projInfo _ =>
                              simp only [Prod.mk.injEq] at hCtorMatch; rw [hcmT] at hCtorMatch; cases hCtorMatch.1
                        obtain ⟨cvC, cnP, cnF, indO, slO, hCtorSlot, hCtorLps, hEtaCtorSp⟩ := hCtorInfo
                        let slotC := cSlot
                        have hC := ihConst tbl.ctor envInd km2 nuc2 enm1 hinvInd
                        rcases hrC : cfkMirrorConst ctx ceilLim fuel' tbl.ctor envInd km2 nuc2 enm1 with
                          ⟨okC, env2, km3, nuc3, enm2, cCid⟩
                        rw [hrC] at hC; dsimp only at hC ⊢
                        obtain ⟨hinv2, hstep2, hokC, _⟩ := hC
                        have hkm3K : km3.getRaw k = cid := (hstep2.kmMono k (hkm2K ▸ hcidNF)).trans hkm2K
                        have hstep02 := hstepInd.trans hinv.kmNoEmpty hstep2
                        have hkey2 : env2.keyOfCid cid = k := (hstep2.envExt.keysAgree cid (hkeyInd ▸ hkNE)).trans hkeyInd
                        cases okC with
                        | false =>
                          simp only [Bool.not_false, ↓reduceIte]
                          exact ⟨hinv2, hstep02, fun _ => ⟨hcidNF, hcidFL, hkey2, hkNE⟩,
                            fun _ hk => Or.inr (Or.inl (by rw [← hk, hkm3K]; exact hcidNF))⟩
                        | true =>
                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          obtain ⟨_, _, hCtorKey2, hCtorNE⟩ := hokC rfl
                          rcases env2 with ⟨el0, ex0, cs0, rr0, pt0, tk0, ck0, fl0⟩
                          dsimp only at hinv2 hstep2 hstep02 hkey2 hCtorKey2 ⊢
                          have hss := cfkInternEnvLevel_spec hinv2.envInv (by omega) hpLpsNd tbl.structSort
                          rcases hssEq : cfkInternEnvLevel el0 tbl.levelParams tbl.structSort with ⟨l1, sSortId⟩
                          rw [hssEq] at hss; dsimp only at hss ⊢
                          obtain ⟨hextS, hce2a, hssSpec⟩ := hss
                          obtain ⟨hinv2a, hstep2a⟩ := cfkMirrorInv_of_sameConsts_envExt (ceilLim := ceilLim) hctx hinv2 hextS hce2a rfl rfl rfl rfl
                          have hstep02a := hstep02.trans hinv.kmNoEmpty hstep2a
                          cases hssBad : (isSentinel32 sSortId ||
                              (Ix.Kernel.Level.isEquiv tbl.structSort .zero == some true && !l1.isAlwaysZeroAt sSortId.toNat)) with
                          | true =>
                            simp only [↓reduceIte]
                            exact ⟨hinv2a, hstep02a, fun _ => ⟨hcidNF, hcidFL, hkey2, hkNE⟩,
                              fun _ hk => Or.inr (Or.inl (by rw [← hk, hkm3K]; exact hcidNF))⟩
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte]
                            obtain ⟨hssNS, hssZ0⟩ := Bool.or_eq_false_iff.mp hssBad
                            obtain ⟨_, hssDen⟩ := hssSpec hssNS
                            have ⟨hssNotScr, hssLive1⟩ := (ofEnv_liveLvl_iff 64 64 sSortId).mp hssDen.live
                            have hssAz1 : Ix.Kernel.Level.isEquiv tbl.structSort .zero = some true → l1.isAlwaysZeroAt sSortId.toNat = true := by
                              intro hze
                              cases haz : l1.isAlwaysZeroAt sSortId.toNat with
                              | true => rfl
                              | false =>
                                have hEqB : (Ix.Kernel.Level.isEquiv tbl.structSort .zero == some true) = true := by rw [hze]; decide
                                rw [hEqB, haz] at hssZ0; exact Bool.noConfusion hssZ0
                            let env2a : ConIxEnv := ⟨l1, ex0, cs0, rr0, pt0, tk0, ck0, fl0⟩
                            have hBs := ihProj tbl.levelParams (cfkPackLpsTag tbl.levelParams) tbl.bodies 0 env2a km3 nuc3 enm2
                              (emptyU32 tbl.bodies.size) (by omega) hpLpsNd rfl hinv2a
                            rcases hBsEq : cfkInternProjBodies ctx ceilLim tbl.levelParams (cfkPackLpsTag tbl.levelParams)
                                tbl.bodies fuel' 0 env2a km3 nuc3 enm2 (emptyU32 tbl.bodies.size) with
                              ⟨okBs, env3, km4, nuc4, enm3, bodyIds⟩
                            rw [hBsEq] at hBs; dsimp only at hBs ⊢
                            obtain ⟨hinv3, hstep3, hokBs⟩ := hBs
                            have hkm4K : km4.getRaw k = cid := (hstep3.kmMono k (hkm3K ▸ hcidNF)).trans hkm3K
                            have hstep03 := hstep02a.trans hinv.kmNoEmpty hstep3
                            have hkey3 : env3.keyOfCid cid = k := (hstep3.envExt.keysAgree cid (hkey2 ▸ hkNE)).trans hkey2
                            cases okBs with
                            | false =>
                              simp only [Bool.not_false, ↓reduceIte]
                              exact ⟨hinv3, hstep03, fun _ => ⟨hcidNF, hcidFL, hkey3, hkNE⟩,
                                fun _ hk => Or.inr (Or.inl (by rw [← hk, hkm4K]; exact hcidNF))⟩
                            | true =>
                              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                              obtain ⟨hBodySz0, _, hBodies3⟩ := hokBs rfl
                              have hBodySz : bodyIds.size = tbl.bodies.size := by simp [emptyU32] at hBodySz0; exact hBodySz0
                              rcases env3 with ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩
                              dsimp only at hinv3 hstep3 hstep03 hkey3 hBodies3 ⊢
                              have hGs := cfkInternEnvLevels_spec (by omega) hpLpsNd tbl.guards
                                ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩ (emptyU32 tbl.guards.length) []
                                hinv3.envInv (by simp [emptyU32]) (fun _ hi => nomatch hi)
                              rcases hGsEq : cfkInternEnvLevels tbl.levelParams tbl.guards el3 (emptyU32 tbl.guards.length) with
                                ⟨okGs, l2, guardIds⟩
                              rw [hGsEq] at hGs; dsimp only at hGs ⊢
                              obtain ⟨hextG, hce3g, hgsSpec⟩ := hGs
                              obtain ⟨hinv3g, hstep3g⟩ := cfkMirrorInv_of_sameConsts_envExt (ceilLim := ceilLim) hctx hinv3 hextG hce3g rfl rfl rfl rfl
                              have hstep03g := hstep03.trans hinv.kmNoEmpty hstep3g
                              cases hgBad : (!okGs || !Nat.blt pt3.structCid.size 16777216 ||
                                  !Nat.blt pt3.bodies.size 0x100000000 || !Nat.blt pt3.guards.size 0x100000000) with
                              | true =>
                                simp only [↓reduceIte]
                                exact ⟨hinv3g, hstep03g, fun _ => ⟨hcidNF, hcidFL, hkey3, hkNE⟩,
                                  fun _ hk => Or.inr (Or.inl (by rw [← hk, hkm4K]; exact hcidNF))⟩
                              | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte]
                                obtain ⟨hg123, hptGdB⟩ := Bool.or_eq_false_iff.mp hgBad
                                obtain ⟨hg12, hptBdB⟩ := Bool.or_eq_false_iff.mp hg123
                                obtain ⟨hokGsB, hptSzB⟩ := Bool.or_eq_false_iff.mp hg12
                                have hokGs : okGs = true := by
                                  cases okGs with | true => rfl | false => exact Bool.noConfusion hokGsB
                                have hptSzLt : pt3.structCid.size < 16777216 := by
                                  cases hb : Nat.blt pt3.structCid.size 16777216 with
                                  | true => exact (nat_blt_eq_true _ _).mp hb | false => rw [hb] at hptSzB; exact Bool.noConfusion hptSzB
                                have hptBdLt : pt3.bodies.size < 2 ^ 32 := by
                                  cases hb : Nat.blt pt3.bodies.size 0x100000000 with
                                  | true => exact (nat_blt_eq_true _ _).mp hb | false => rw [hb] at hptBdB; exact Bool.noConfusion hptBdB
                                have hptGdLt : pt3.guards.size < 2 ^ 32 := by
                                  cases hb : Nat.blt pt3.guards.size 0x100000000 with
                                  | true => exact (nat_blt_eq_true _ _).mp hb | false => rw [hb] at hptGdB; exact Bool.noConfusion hptGdB
                                obtain ⟨hGdDefs, hGdSz0, hGdDens⟩ := hgsSpec hokGs
                                have hExtInd3g : ConIxEnvExt envInd ⟨l2, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩ :=
                                  ((hstep2.envExt.trans hstep2a.envExt).trans hstep3.envExt).trans hextG
                                have hcidLt3 : cid.toNat < cs3.size := Nat.lt_of_lt_of_le hcidLtInd hExtInd3g.constsLe
                                have hcidAg := hExtInd3g.constsAgree cid hcidLtInd (by rw [hKindInd]; decide)
                                have hCtorKey3 : (ConIxEnv.mk l2 ex3 cs3 rr3 pt3 tk3 ck3 fl3).keyOfCid cCid = tbl.ctor :=
                                  (((hstep2a.envExt.trans hstep3.envExt).trans hextG).keysAgree cCid (hCtorKey2 ▸ hCtorNE)).trans hCtorKey2
                                have hSSortZ : Ix.Kernel.Level.isEquiv tbl.structSort .zero = some true →
                                    l2.isAlwaysZeroAt sSortId.toNat = true ∧ isScratchHandle sSortId = false := fun hze => by
                                  have h1 := hssAz1 hze
                                  have hAgL := (hstep3.envExt.trans hextG).lvlsAgree sSortId.toNat hssLive1
                                  refine ⟨?_, hssNotScr⟩
                                  unfold EnvLevelSoA.isAlwaysZeroAt EnvLevelSoA.flagsAt at h1 ⊢; rw [hAgL.1]; exact h1
                                have hBodies3g : ∀ j, j < tbl.bodies.size →
                                    let bE := (tbl.bodies.getD j HExpr.dummy).toExpr
                                    bE.allLevelParamsDefined tbl.levelParams = true ∧ NoLetE bE ∧ ExprNoEmptyKeys bE ∧
                                    ExprDenotes (ConIxArena.ofEnv ⟨l2, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩ 64 64)
                                      (bodyIds.getD j 0) (cfkRenExpr tbl.levelParams bE) := fun j hj => by
                                  have hEmpSzB : (emptyU32 tbl.bodies.size).size = 0 := by simp [emptyU32]
                                  have hB := hBodies3 j (by omega)
                                  rw [hEmpSzB, Nat.zero_add] at hB
                                  exact ⟨hB.1, hB.2.1, hB.2.2.1,
                                    exprDenotes_of_extLvls_sameExprsKeys (ce₁ := ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩)
                                      (ce₂ := ⟨l2, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩) hextG.lvlsLe hextG.lvlsAgree
                                      rfl (fun _ => rfl) hB.2.2.2⟩
                                have hGuards3g : ∀ j (hj : j < tbl.guards.length),
                                    (tbl.guards[j]'hj).allParamsDefined tbl.levelParams = true ∧
                                    LvlDenotes (ConIxArena.ofEnv ⟨l2, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩ 64 64)
                                      (guardIds.getD j 0) (cfkRenLvl tbl.levelParams (tbl.guards[j]'hj)) := fun j hj =>
                                  ⟨hGdDefs _ (List.getElem_mem hj), by simpa using hGdDens j (by simpa using hj)⟩
                                have hkey3g : (ConIxEnv.mk l2 ex3 cs3 rr3 pt3 tk3 ck3 fl3).keyOfCid cid = k := hkey3
                                have hAux0NoEta3 : (cs3.aux0At cid &&& indCapEta) = (0 : UInt32) := by
                                  rw [hcidAg.2.2.2.1, hA0Ind]; exact hNoEtaInit
                                let okEtaVal := caps.eta && etaCtorOk &&
                                  optKeyEqFO caps.etaCtor (some tbl.ctor) &&
                                  Nat.beq caps.etaParams tbl.numParams &&
                                  Nat.beq caps.etaFields tbl.numFields &&
                                  !keyListContainsFO reservedBasisNames k &&
                                  !keyListContainsFO reservedBasisNames tbl.ctor
                                have hEtaSp3 : okEtaVal = true →
                                    ∃ (slotI : UInt32) (cvT : Ix.Kernel.HConstantVal .anon) (caps' : Ix.Kernel.IndCaps .anon),
                                      ctx.findSlot? ((ConIxEnv.mk l2 ex3 cs3 rr3 pt3 tk3 ck3 fl3).keyOfCid cid) = some (slotI, .indInfo cvT caps') ∧
                                      caps'.eta = true ∧ caps'.etaCtor = some tbl.ctor ∧
                                      caps'.etaParams = tbl.numParams ∧ caps'.etaFields = tbl.numFields ∧
                                      cnP = tbl.numParams ∧ cnF = tbl.numFields ∧
                                      cvC.levelParams = cvT.levelParams ∧
                                      Ix.Kernel.reservedBasisNames.contains ((ConIxEnv.mk l2 ex3 cs3 rr3 pt3 tk3 ck3 fl3).keyOfCid cid) = false ∧
                                      Ix.Kernel.reservedBasisNames.contains tbl.ctor = false := fun hok => by
                                  dsimp only [okEtaVal] at hok
                                  obtain ⟨he123456, hnrCB⟩ := Bool.and_eq_true_iff.mp hok
                                  obtain ⟨he12345, hnrKB⟩ := Bool.and_eq_true_iff.mp he123456
                                  obtain ⟨he1234, hefB⟩ := Bool.and_eq_true_iff.mp he12345
                                  obtain ⟨he123, hepB⟩ := Bool.and_eq_true_iff.mp he1234
                                  obtain ⟨he12, hecB⟩ := Bool.and_eq_true_iff.mp he123
                                  obtain ⟨hCapE, hecoT⟩ := Bool.and_eq_true_iff.mp he12
                                  obtain ⟨hcnP, hcnF, hLpsC⟩ := hEtaCtorSp hecoT
                                  have hecEq : caps.etaCtor = some tbl.ctor := by
                                    rw [optKeyEqFO_eq] at hecB; exact beq_iff_eq.mp hecB
                                  have hnrK : Ix.Kernel.reservedBasisNames.contains k = false := by
                                    rw [← keyListContainsFO_eq]
                                    cases hb : keyListContainsFO reservedBasisNames k with
                                    | false => rfl | true => rw [hb] at hnrKB; exact Bool.noConfusion hnrKB
                                  have hnrC : Ix.Kernel.reservedBasisNames.contains tbl.ctor = false := by
                                    rw [← keyListContainsFO_eq]
                                    cases hb : keyListContainsFO reservedBasisNames tbl.ctor with
                                    | false => rfl | true => rw [hb] at hnrCB; exact Bool.noConfusion hnrCB
                                  exact ⟨slot, cv0, caps, hkey3g ▸ hfs, hCapE, hecEq,
                                    Nat.eq_of_beq_eq_true hepB, Nat.eq_of_beq_eq_true hefB,
                                    hcnP, hcnF, hLpsC, hkey3g ▸ hnrK, hnrC⟩
                                have hpp := cfkMirrorInv_of_patchProjTable hctx hinv3g hAbsent hnucLt hstep03g hSlotLeCeil hfs hSlotNe0
                                  hkey3g hRole0 hEmpOrig hcidLt3 ((congrArg cmetaKind hcidAg.1).trans hKindInd) (hcidAg.2.2.2.2.2.trans hDlInd)
                                  hAux0NoEta3 hptSzLt hptBdLt hptGdLt (by rw [hkey3g]; exact hpfs) hpSlotNe0 hpLpsLt hpLpsNd
                                  hpNpLt hpBdSz hpGdLen hpSumLt hCtorKey3 hCtorNE hCtorSlot hCtorLps
                                  hSSortZ hBodySz hBodies3g (by simpa using hGdSz0) hGuards3g okEtaVal hEtaSp3
                                rcases hpushEq : pt3.pushTable cid cCid (UInt32.ofNat tbl.levelParams.length)
                                    (UInt32.ofNat tbl.numParams) sSortId bodyIds guardIds with ⟨pt', ptIdx⟩
                                rw [hpushEq] at hpp; dsimp only at hpp ⊢
                                exact ⟨hpp.1, hpp.2, fun _ => ⟨hcidNF, hcidFL, hkey3, hkNE⟩,
                                  fun _ hk => Or.inr (Or.inl (by rw [← hk, hkm4K]; exact hcidNF))⟩
                | recInfo cv0 mI rP rules isK =>
                  have hcvName : cv0.name = k := hctx.findSlot_name hfs hSlotNe0
                  dsimp only [cv, HConstInfo.toConstantVal] at hLpsLt64 hLpsNd hTyDef hTyNoL hTyNE hTyDen hnLvlsNat hTyInst
                  simp only [HConstInfo.toConstantVal]
                  cases hrcBad : (!Nat.blt mI 65536 || !Nat.blt rP 65536) with
                  | true =>
                    simp only [↓reduceIte]
                    obtain ⟨hiF, hsF, hkmF⟩ := hFailFrom env1 km2 nuc2 enm1 hinv1 hstep1
                    exact ⟨hiF, hsF, fun h => Bool.noConfusion h, fun _ hk => Or.inr (Or.inl (hk ▸ hkmF))⟩
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    obtain ⟨hmIB, hrPB⟩ := Bool.or_eq_false_iff.mp hrcBad
                    have hmILt : mI < 65536 := by
                      cases hb : Nat.blt mI 65536 with
                      | true => exact (nat_blt_eq_true _ _).mp hb | false => rw [hb] at hmIB; exact Bool.noConfusion hmIB
                    have hrPLt : rP < 65536 := by
                      cases hb : Nat.blt rP 65536 with
                      | true => exact (nat_blt_eq_true _ _).mp hb | false => rw [hb] at hrPB; exact Bool.noConfusion hrPB
                    have hmINat : (UInt32.ofNat mI).toNat = mI := u32_ofNat_toNat (by omega)
                    have hrPNat : (UInt32.ofNat rP).toNat = rP := u32_ofNat_toNat (by omega)
                    have hA0_0 := packHiLo16_decode (hi := UInt32.ofNat mI) (lo := UInt32.ofNat rP) (by omega) (by omega)
                    have hA0 : (hi16 (packHiLo16 (UInt32.ofNat mI) (UInt32.ofNat rP))).toNat = mI ∧
                        (lo16 (packHiLo16 (UInt32.ofNat mI) (UInt32.ofNat rP))).toNat = rP :=
                      ⟨by rw [hA0_0.1, hmINat], by rw [hA0_0.2, hrPNat]⟩
                    have hRsStep : ∃ (okRs : Bool) (env2 : ConIxEnv) (km3 : CfkKeyMap) (nuc3 : ConstId)
                        (enm2 : HExprScratchMemo) (rBuf : RecRuleSoA),
                        (if (Nat.ble rP mI && cfkRecRulesUniqueCtors rules) = true then
                          cfkInternRecRules ctx slot.toNat cv0.levelParams (cfkPackLpsTag cv0.levelParams) rP fuel' rules env1 km2 nuc2 enm1 (RecRuleSoA.empty 4)
                        else (false, env1, km2, nuc2, enm1, RecRuleSoA.empty 0)) =
                          (okRs, env2, km3, nuc3, enm2, rBuf) ∧
                        CfkMirrorInv ctx envAt env2 km3 nuc3 enm2 ∧
                        CfkStepRel ctx ceilLim env1 km2 nuc2 env2 km3 nuc3 ∧
                        RecRuleSoAWF rBuf ∧
                        (okRs = true →
                          rP ≤ mI ∧ cfkRecRulesUniqueCtors rules = true ∧ rBuf.size = rules.length ∧
                          ∀ k (hk : k < rules.length),
                            let rl := rules[k]'hk
                            let cc := (rBuf.ctorCid.getD k 0) ||| 0
                            let cp := (rBuf.ctorParams.getD k 0) ||| 0
                            let nf := (rBuf.nfields.getD k 0) ||| 0
                            let rh := (rBuf.rhs.getD k nullHandle) ||| 0
                            let fl := (rBuf.flags.getD k 0) ||| 0
                            env2.keyOfCid cc = rl.ctor ∧ ¬ isConIxEmptyKey rl.ctor ∧
                            (∃ (slotC : UInt32) (cvC : Ix.Kernel.HConstantVal .anon) (cnP cnF : Nat)
                               (indO : Option (Key .anon)) (slO : Bool),
                              ctx.findSlot? rl.ctor = some (slotC, .ctorInfo cvC cnP cnF indO slO) ∧
                              cfkRecLpsSuffixOk cv0.levelParams cvC.levelParams = true) ∧
                            cp.toNat = rl.ctorParams ∧ nf.toNat = rl.nfields ∧
                            rl.ctorParams ≤ rP ∧ rl.ctorParams + rl.nfields < 2 ^ 32 ∧
                            fl = ((match rl.fire with | .inert => rflagInert | .plain => rflagPlain | .nested _ _ => rflagInert) |||
                                  (if rl.k then rflagIsK else 0) ||| (if rl.eta then rflagIsEta else 0) |||
                                  (if rl.paramsBlind then rflagParamsBlind else 0)) ∧
                            rl.rhs.toExpr.allLevelParamsDefined cv0.levelParams = true ∧ NoLetE rl.rhs.toExpr ∧
                            ExprNoEmptyKeys rl.rhs.toExpr ∧
                            ExprDenotes (ConIxArena.ofEnv env2 64 64) rh (cfkRenExpr cv0.levelParams rl.rhs.toExpr)) := by
                      cases hcond : (Nat.ble rP mI && cfkRecRulesUniqueCtors rules) with
                      | false =>
                        refine ⟨false, env1, km2, nuc2, enm1, RecRuleSoA.empty 0, by simp,
                                hinv1, CfkStepRel.refl _ _ _ _ _, by unfold RecRuleSoAWF RecRuleSoA.empty; simp,
                                fun h => Bool.noConfusion h⟩
                      | true =>
                        obtain ⟨hrpLeB, huniq⟩ := Bool.and_eq_true_iff.mp hcond
                        have hEmpWF : RecRuleSoAWF (RecRuleSoA.empty 4) := by unfold RecRuleSoAWF RecRuleSoA.empty; simp
                        have hEmpSz : (RecRuleSoA.empty 4).size = 0 := by decide
                        have hr := ihRec slot.toNat cv0.levelParams (cfkPackLpsTag cv0.levelParams) rP rules env1 km2 nuc2 enm1 (RecRuleSoA.empty 4)
                          (by omega) hLpsNd rfl hinv1 hEmpWF
                        rcases hrEq : cfkInternRecRules ctx slot.toNat cv0.levelParams (cfkPackLpsTag cv0.levelParams) rP fuel' rules env1 km2 nuc2 enm1 (RecRuleSoA.empty 4) with
                          ⟨okRs, env2, km3, nuc3, enm2, rBuf⟩
                        rw [hrEq] at hr; dsimp only at hr
                        refine ⟨okRs, env2, km3, nuc3, enm2, rBuf, by simp, hr.1,
                                hr.2.1.mono_ceilLim (Nat.le_of_ble_eq_true hSlotLeCeil), hr.2.2.1, fun hok => ?_⟩
                        obtain ⟨hsz, _, hent⟩ := hr.2.2.2 hok
                        rw [hEmpSz, Nat.zero_add] at hsz
                        exact ⟨Nat.le_of_ble_eq_true hrpLeB, huniq, hsz, fun k hk => by
                          have h1 := hent k hk; rw [hEmpSz, Nat.zero_add] at h1; exact h1⟩
                    obtain ⟨okRs, env2, km3, nuc3, enm2, rBuf, hRsEq, hinv2, hstep2, hbufWF, hRsSpec⟩ := hRsStep
                    simp only [hRsEq]
                    have hstep02 := hstep01.trans hinv.kmNoEmpty hstep2
                    have hkm3K : km3.getRaw k = cid := (hstep2.kmMono k (hkm2K ▸ hcidNF)).trans hkm2K
                    have hkey2 : env2.keyOfCid cid = k := (hstep2.envExt.keysAgree cid (hkey1 ▸ hkNE)).trans hkey1
                    have hEmp2 : cmetaKind (env2.consts.meta0At cid) = ckindEmpty :=
                      hstep2.inProg cid hEmp1 (by rw [hkey1, hkm2K]; exact hcidNF)
                    have hCidLt3 : cidToRole? cid = none → cid.toNat < nuc3.toNat :=
                      (hinv2.kmSound k (hkm3K ▸ hcidNF) (hkm3K ▸ hcidFL)).2.2 |> fun f => by rw [hkm3K] at f; exact f
                    have hTyDen2 := exprDenotes_of_envExt_noEmptyKeys (a₁ := ConIxArena.ofEnv env1 64 64)
                      (a₂ := ConIxArena.ofEnv env2 64 64) (by simpa [env_ofEnv] using hstep2.envExt)
                      (by simpa [env_ofEnv] using hinv1.keysClean) rfl rfl hTyDen (cfkRenExpr_noEmptyKeys _ _ hTyNE)
                    cases hAppCond : (okRs && !Nat.beq rBuf.size 0 && Nat.blt env2.recRules.size 16777216 && Nat.blt rBuf.size 256) with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hcvName]
                      obtain ⟨hinvF, hstepF, hkeyF, _, _, _⟩ := cfkMirrorInv_of_installConst
                        (kind := ckindRec) (hintKind := hintOpaque) (canUnfold := false) (valId := nullHandle)
                        (aux0 := packHiLo16 (UInt32.ofNat mI) (UInt32.ofNat rP)) (aux1 := 0)
                        hctx hinv.kmNoEmpty hinv2 hAbsent hnucLt
                        hstep02 hSlotLeCeil hkm3K hcidNF hcidFL hkNE hkey2 hRole0 hEmp2 hEmpOrig hCidLt3
                        (by decide) (by decide) (by omega) hfs hSlotNe0 rfl rfl hnLvlsNat.symm
                        hTyDen2 (cfkRenExpr_noLetE hTyNoL) (cfkRenExpr_noEmptyKeys _ _ hTyNE) hTyInst
                        (Or.inl rfl) (fun _ => by change recRulesStart 0 + recRulesCount 0 ≤ env2.recRules.size; have h0 : recRulesStart 0 + recRulesCount 0 = 0 := (by decide); rw [h0]; exact Nat.zero_le _)
                        (fun h => absurd h (by decide))
                        (fun _ {ri} hlo hhi _ _ => by have hc0 : recRulesCount 0 = 0 := (by decide); rw [hc0] at hhi; omega) _ (Nat.le_refl _) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                      exact ⟨hinvF, hstepF, fun _ => ⟨hcidNF, hcidFL, hkeyF, hkNE⟩,
                        fun _ hk => Or.inr (Or.inl (by rw [← hk, hkm3K]; exact hcidNF))⟩
                    | true =>
                      simp only [↓reduceIte]
                      obtain ⟨ha123, hCntLtB⟩ := Bool.and_eq_true_iff.mp hAppCond
                      obtain ⟨ha12, hStartLtB⟩ := Bool.and_eq_true_iff.mp ha123
                      obtain ⟨hokRs, hCntNe0B⟩ := Bool.and_eq_true_iff.mp ha12
                      have hStartLt : env2.recRules.size < 16777216 := (nat_blt_eq_true _ _).mp hStartLtB
                      have hCntLt : rBuf.size < 256 := (nat_blt_eq_true _ _).mp hCntLtB
                      have hCntPos : 1 ≤ rBuf.size := by
                        cases hb : Nat.beq rBuf.size 0 with
                        | true => rw [hb] at hCntNe0B; exact Bool.noConfusion hCntNe0B
                        | false =>
                          apply Classical.byContradiction; intro h0
                          have : rBuf.size = 0 := by omega
                          rw [this] at hb; exact absurd hb (by decide)
                      obtain ⟨hrpLe, huniq, hBufSz, hBufEnt⟩ := hRsSpec hokRs
                      have hSl0 := packRecRulesSlice_decode (start := UInt32.ofNat env2.recRules.size) (count := UInt32.ofNat rBuf.size)
                        (by rw [u32_ofNat_toNat (by omega)]; exact hStartLt)
                        (by rw [u32_ofNat_toNat (by omega)]; exact hCntLt)
                      have hSl : recRulesStart (packRecRulesSlice (UInt32.ofNat env2.recRules.size) (UInt32.ofNat rBuf.size)) = env2.recRules.size ∧
                          recRulesCount (packRecRulesSlice (UInt32.ofNat env2.recRules.size) (UInt32.ofNat rBuf.size)) = rBuf.size ∧
                          16777216 ≤ (packRecRulesSlice (UInt32.ofNat env2.recRules.size) (UInt32.ofNat rBuf.size)).toNat :=
                        ⟨hSl0.1.trans (u32_ofNat_toNat (by omega)), hSl0.2.1.trans (u32_ofNat_toNat (by omega)),
                         by rw [hSl0.2.2, u32_ofNat_toNat (by omega), u32_ofNat_toNat (by omega)]; omega⟩
                      obtain ⟨hinv3, hstep3⟩ := cfkMirrorInv_of_appendRecRules (ceilLim := ceilLim) hctx hinv2 hbufWF
                      have happ := cfkAppendRecRules_spec hinv2.recWF hbufWF
                      dsimp only at happ
                      let env3 : ConIxEnv := { env2 with recRules := cfkAppendRecRules env2.recRules rBuf }
                      have hstep03 := hstep02.trans hinv.kmNoEmpty hstep3
                      have hTyDen3 : ExprDenotes (ConIxArena.ofEnv env3 64 64) tyId (cfkRenExpr cv0.levelParams cv0.type.toExpr) :=
                        exprDenotes_of_extLvls_sameExprsKeys (ce₁ := env2) (ce₂ := env3) (Nat.le_refl _)
                          (fun _ _ => ⟨rfl, rfl, rfl⟩) rfl (fun _ => rfl) hTyDen2
                      have hRecSp : ckindRec = ckindRec → ∀ {ri : Nat},
                          recRulesStart (packRecRulesSlice (UInt32.ofNat env2.recRules.size) (UInt32.ofNat rBuf.size)) ≤ ri →
                          ri < recRulesStart (packRecRulesSlice (UInt32.ofNat env2.recRules.size) (UInt32.ofNat rBuf.size)) +
                               recRulesCount (packRecRulesSlice (UInt32.ofNat env2.recRules.size) (UInt32.ofNat rBuf.size)) →
                          let ctorCid := (env3.recRules.ctorCid.getD ri 0) ||| 0
                          let rFlags := (env3.recRules.flags.getD ri 0) ||| 0
                          let ctorParams := (env3.recRules.ctorParams.getD ri 0) ||| 0
                          let nfields := (env3.recRules.nfields.getD ri 0) ||| 0
                          let rhsRaw := (env3.recRules.rhs.getD ri nullHandle) ||| 0
                          (rFlags &&& rflagInert) = (0 : UInt32) → (rFlags &&& rflagPlain) ≠ (0 : UInt32) →
                          ∃ (cv' : ConstantVal .anon) (rules' : List (RecRule .anon)) (rl : RecRule .anon)
                            (slotC : UInt32) (cvC : Ix.Kernel.HConstantVal .anon) (cnP cnF : Nat)
                            (indO : Option (Key .anon)) (slO : Bool) (RhsRaw : Expr .anon),
                            (HConstInfo.recInfo cv0 mI rP rules isK).toConstInfo =
                              .recInfo cv' (hi16 (packHiLo16 (UInt32.ofNat mI) (UInt32.ofNat rP))).toNat
                                (lo16 (packHiLo16 (UInt32.ofNat mI) (UInt32.ofNat rP))).toNat rules' ∧
                            ctx.findSlot? (env3.keyOfCid ctorCid) = some (slotC, .ctorInfo cvC cnP cnF indO slO) ∧
                            ¬ isConIxEmptyKey (env3.keyOfCid ctorCid) ∧
                            rules'.find? (fun r' => r'.ctor == env3.keyOfCid ctorCid) = some rl ∧
                            rl.ctorParams = ctorParams.toNat ∧ rl.nfields = nfields.toNat ∧
                            ctorParams.toNat ≤ (lo16 (packHiLo16 (UInt32.ofNat mI) (UInt32.ofNat rP))).toNat ∧
                            (lo16 (packHiLo16 (UInt32.ofNat mI) (UInt32.ofNat rP))).toNat ≤
                              (hi16 (packHiLo16 (UInt32.ofNat mI) (UInt32.ofNat rP))).toNat ∧
                            ctorParams.toNat + nfields.toNat < 2 ^ 32 ∧ rl.fire = .plain ∧
                            ((rFlags &&& rflagParamsBlind) ≠ (0 : UInt32) → rl.paramsBlind = true) ∧
                            (cvC.levelParams.length ≤ cv'.levelParams.length →
                              cv'.levelParams.length - cvC.levelParams.length ≤ 1 →
                              ∀ (us : List Level), us.length = cv'.levelParams.length →
                              ∀ (j : Nat) (hj : j < cvC.levelParams.length),
                                Level.subst cv'.levelParams us (.param cvC.levelParams[j]) =
                                  us[cv'.levelParams.length - cvC.levelParams.length + j]!) ∧
                            NoLetE RhsRaw ∧ ExprNoEmptyKeys RhsRaw ∧
                            ExprDenotes (ConIxArena.ofEnv env3 64 64) rhsRaw RhsRaw ∧
                            (∀ us : List Level, us.length = cv'.levelParams.length →
                              RhsRaw.instantiateLevelParams (List.range us.length) us =
                                rl.rhs.instantiateLevelParams cv'.levelParams us) := by
                        intro _ ri hlo hhi
                        dsimp only
                        intro hni hpl
                        rw [hSl.1] at hlo hhi
                        rw [hSl.2.1] at hhi
                        let idx := ri - env2.recRules.size
                        have hidxLt : idx < rules.length := by omega
                        have hriEq : ri = env2.recRules.size + idx := by omega
                        have hag := happ.2.2.2 idx (by omega)
                        have hent := hBufEnt idx hidxLt
                        dsimp only at hent
                        obtain ⟨hCk, hCne, ⟨slotC, cvC, cnP, cnF, indO, slO, hCfs, hCsuf⟩,
                                hcpEq, hnfEq, hcpLe, hsumLt, hflEq, hrDef, hrNoL, hrNE, hrDen⟩ := hent
                        have hccE : ((env3.recRules.ctorCid.getD ri 0) ||| 0) = ((rBuf.ctorCid.getD idx 0) ||| 0) := by
                          change (((cfkAppendRecRules env2.recRules rBuf).ctorCid.getD ri 0) ||| 0) = _; rw [hriEq, hag.1]
                        have hcpE : ((env3.recRules.ctorParams.getD ri 0) ||| 0) = ((rBuf.ctorParams.getD idx 0) ||| 0) := by
                          change (((cfkAppendRecRules env2.recRules rBuf).ctorParams.getD ri 0) ||| 0) = _; rw [hriEq, hag.2.1]
                        have hnfE : ((env3.recRules.nfields.getD ri 0) ||| 0) = ((rBuf.nfields.getD idx 0) ||| 0) := by
                          change (((cfkAppendRecRules env2.recRules rBuf).nfields.getD ri 0) ||| 0) = _; rw [hriEq, hag.2.2.1]
                        have hrhE : ((env3.recRules.rhs.getD ri nullHandle) ||| 0) = ((rBuf.rhs.getD idx nullHandle) ||| 0) := by
                          change (((cfkAppendRecRules env2.recRules rBuf).rhs.getD ri nullHandle) ||| 0) = _; rw [hriEq, hag.2.2.2.1]
                        have hflE : ((env3.recRules.flags.getD ri 0) ||| 0) = ((rBuf.flags.getD idx 0) ||| 0) := by
                          change (((cfkAppendRecRules env2.recRules rBuf).flags.getD ri 0) ||| 0) = _; rw [hriEq, hag.2.2.2.2]
                        have hrf := rflag_decode (rules[idx]'hidxLt).fire (rules[idx]'hidxLt).k
                          (rules[idx]'hidxLt).eta (rules[idx]'hidxLt).paramsBlind
                        have hflEq3 : ((env3.recRules.flags.getD ri 0) ||| 0) = _ := hflE.trans hflEq
                        have hFirePlain : (rules[idx]'hidxLt).toRecRule.fire = .plain := hrf.1 (hflEq3 ▸ hni) (hflEq3 ▸ hpl)
                        have hPbImp : (((env3.recRules.flags.getD ri 0) ||| 0) &&& rflagParamsBlind) ≠ (0 : UInt32) →
                            (rules[idx]'hidxLt).paramsBlind = true := fun hp => hrf.2 (hflEq3 ▸ hp)
                        have hKey3 : env3.keyOfCid ((env3.recRules.ctorCid.getD ri 0) ||| 0) = (rules[idx]'hidxLt).ctor := by
                          rw [hccE]; exact hCk
                        have hFindR := cfkRecRulesUniqueCtors_find? huniq (rules[idx]'hidxLt) (List.getElem_mem hidxLt)
                        refine ⟨cv0.toConstantVal, Ix.Kernel.HRecRule.toList rules, (rules[idx]'hidxLt).toRecRule,
                          slotC, cvC, cnP, cnF, indO, slO, cfkRenExpr cv0.levelParams (rules[idx]'hidxLt).rhs.toExpr,
                          by rw [hA0.1, hA0.2]; rfl,
                          by rw [hKey3]; exact hCfs, by rw [hKey3]; exact hCne,
                          by rw [hKey3, hRecRule_toList_eq_map]; exact hFindR,
                          by rw [hcpE, hcpEq]; rfl, by rw [hnfE, hnfEq]; rfl,
                          by rw [hcpE, hcpEq, hA0.2]; exact hcpLe, by rw [hA0.1, hA0.2]; exact hrpLe,
                          by rw [hcpE, hnfE, hcpEq, hnfEq]; exact hsumLt,
                          hFirePlain, hPbImp,
                          fun hle hdiff _ hus _ hj => cfkRecLpsSuffixOk_spec hLpsNd hCsuf hle hdiff hus hj,
                          cfkRenExpr_noLetE hrNoL, cfkRenExpr_noEmptyKeys _ _ hrNE,
                          by rw [hrhE]; exact exprDenotes_of_extLvls_sameExprsKeys (ce₁ := env2) (ce₂ := env3)
                               (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl, rfl⟩) rfl (fun _ => rfl) hrDen,
                          fun us hus => cfkRenExpr_inst hLpsNd hus _ hrDef⟩
                      rw [hcvName]
                      obtain ⟨hinvF, hstepF, hkeyF, _, _, _⟩ := cfkMirrorInv_of_installConst
                        (kind := ckindRec) (hintKind := hintOpaque) (canUnfold := false) (valId := nullHandle)
                        (aux0 := packHiLo16 (UInt32.ofNat mI) (UInt32.ofNat rP))
                        (aux1 := packRecRulesSlice (UInt32.ofNat env2.recRules.size) (UInt32.ofNat rBuf.size))
                        hctx hinv.kmNoEmpty hinv3 hAbsent hnucLt
                        hstep03 hSlotLeCeil hkm3K hcidNF hcidFL hkNE hkey2 hRole0 hEmp2 hEmpOrig hCidLt3
                        (by decide) (by decide) (by omega) hfs hSlotNe0 rfl rfl hnLvlsNat.symm
                        hTyDen3 (cfkRenExpr_noLetE hTyNoL) (cfkRenExpr_noEmptyKeys _ _ hTyNE) hTyInst
                        (Or.inr hSl.2.2)
                        (fun _ => by rw [hSl.1, hSl.2.1]; change env2.recRules.size + rBuf.size ≤ (cfkAppendRecRules env2.recRules rBuf).size; omega)
                        (fun h => absurd h (by decide)) hRecSp
                        (cfkRecRulesMaxDeclLim env3 rBuf rBuf.size 0 (cfkEffDeclLimForTy env3 tyId (slot - (1 : UInt32))))
                        (cfkRecRulesMaxDeclLim_ge env3 rBuf rBuf.size 0 _)
                        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                      exact ⟨hinvF, hstepF, fun _ => ⟨hcidNF, hcidFL, hkeyF, hkNE⟩,
                        fun _ hk => Or.inr (Or.inl (by rw [← hk, hkm3K]; exact hcidNF))⟩
          cases hci with
          | projInfo tbl =>
            dsimp only
            obtain ⟨hiF, hsF, hkmF⟩ := hFailFrom env0 km1 nuc1 enm hinv0 (CfkStepRel.refl _ _ _ _ _)
            exact ⟨hiF, hsF, fun h => Bool.noConfusion h, fun _ hk => Or.inr (Or.inl (hk ▸ hkmF))⟩
          | axiomInfo _ => exact hNotProj _ rfl trivial
          | thmInfo _ _ => exact hNotProj _ rfl trivial
          | defnInfo _ _ _ => exact hNotProj _ rfl trivial
          | ctorInfo _ _ _ _ _ => exact hNotProj _ rfl trivial
          | indInfo _ _ => exact hNotProj _ rfl trivial
          | recInfo _ _ _ _ _ => exact hNotProj _ rfl trivial

private theorem cfkMirror_mutual_spec (ctx : FinalHEnv .anon) (envAt : UInt32 → Env .anon)
    (hctx : CfkCtxSpec ctx envAt) :
    ∀ (fuel : Nat) (ceilLim : Nat),
      CfkMirrorConstSpec ctx envAt ceilLim fuel ∧
      CfkInternProjBodiesSpec ctx envAt ceilLim fuel ∧
      CfkInternRecRulesSpec ctx envAt ceilLim fuel ∧
      CfkInternEnvExprSpec ctx envAt ceilLim fuel
  | 0, _ =>
    ⟨fun _ _ _ _ _ hinv => by unfold cfkMirrorConst; exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun h => Bool.noConfusion h, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩,
     fun _ _ bodies i _ _ _ _ acc _ _ _ hinv => by
       unfold cfkInternProjBodies
       refine ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun hle => ?_⟩
       have h1 : bodies.size ≤ i := Nat.le_of_ble_eq_true hle
       exact ⟨by omega, fun _ _ => rfl, fun _ hk => by omega⟩,
     fun _ _ _ rules _ _ _ _ buf _ _ _ hinv hbwf => by
       unfold cfkInternRecRules
       cases rules with
       | nil => exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, hbwf, fun _ => ⟨by simp, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ hk => nomatch hk⟩⟩
       | cons _ _ => exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, hbwf, fun h => Bool.noConfusion h⟩,
     fun _ _ _ _ _ _ _ _ _ _ _ hinv => by unfold cfkInternEnvExpr; exact ⟨hinv, CfkStepRel.refl _ _ _ _ _, fun h => Bool.noConfusion h⟩⟩
  | fuel' + 1, ceilLim =>
    let ih := cfkMirror_mutual_spec ctx envAt hctx fuel' ceilLim
    ⟨cfkMirrorConst_step hctx ih.1 ih.2.1 (fun cl => (cfkMirror_mutual_spec ctx envAt hctx fuel' cl).2.2.1) ih.2.2.2,
     cfkInternProjBodies_step ih.2.1 ih.2.2.2,
     cfkInternRecRules_step ih.1 ih.2.2.1 ih.2.2.2,
     cfkInternEnvExpr_step hctx ih.1 ih.2.2.2⟩

/-- Standalone soundness specification for `cfkMirrorConst`. -/
theorem cfkMirrorConst_spec {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ceilLim fuel : Nat} {k : Key .anon} {env : ConIxEnv} {km : CfkKeyMap}
    {nuc : ConstId} {enm : HExprScratchMemo}
    (hctx : CfkCtxSpec ctx envAt) (hinv : CfkMirrorInv ctx envAt env km nuc enm) :
    let (ok, env', km', nuc', enm', cid) := cfkMirrorConst ctx ceilLim fuel k env km nuc enm
    CfkMirrorInv ctx envAt env' km' nuc' enm' ∧
    CfkStepRel ctx ceilLim env km nuc env' km' nuc' ∧
    (ok = true →
      cid ≠ notFound32 ∧ cid ≠ cfkFailedCid32 ∧
      env'.keyOfCid cid = k ∧ ¬ isConIxEmptyKey k) :=
  let h := (cfkMirror_mutual_spec ctx envAt hctx fuel ceilLim).1 k env km nuc enm hinv
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Every non-zero-fuel `cfkMirrorConst` call on `.role .natSucc` starting from a valid
`CfkMirrorInv` state ALWAYS establishes `CfkNatSuccClosed ctx ceilLim env' km' nuc'`! -/
theorem cfkMirrorConst_natSuccClosed {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ceilLim fuel' : Nat} {env : ConIxEnv} {km : CfkKeyMap}
    {nuc : ConstId} {enm : HExprScratchMemo}
    (hctx : CfkCtxSpec ctx envAt) (hinv : CfkMirrorInv ctx envAt env km nuc enm) :
    let (_, env', km', nuc', _, _) := cfkMirrorConst ctx ceilLim (fuel' + 1) (.role .natSucc) env km nuc enm
    CfkNatSuccClosed ctx ceilLim env' km' nuc' :=
  ((cfkMirror_mutual_spec ctx envAt hctx (fuel' + 1) ceilLim).1 (.role .natSucc) env km nuc enm hinv).2.2.2
    (Nat.zero_lt_succ _) rfl

/-- Standalone soundness specification for `cfkInternEnvExpr`. -/
theorem cfkInternEnvExpr_spec {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {ceilLim fuel budget : Nat} {lps : List LevelParam} {lpsTag : UInt64}
    {e : HExpr .anon} {env : ConIxEnv} {km : CfkKeyMap} {nuc : ConstId} {enm : HExprScratchMemo}
    (hctx : CfkCtxSpec ctx envAt)
    (hlt : lps.length < 2 ^ 32) (hnd : LevelParam.nodup lps = true) (hTag : lpsTag = cfkPackLpsTag lps)
    (hinv : CfkMirrorInv ctx envAt env km nuc enm) :
    let (ok, env', km', nuc', enm', id, _) :=
      cfkInternEnvExpr ctx ceilLim lps lpsTag fuel e env km nuc enm budget
    CfkMirrorInv ctx envAt env' km' nuc' enm' ∧
    CfkStepRel ctx ceilLim env km nuc env' km' nuc' ∧
    (ok = true →
      e.toExpr.allLevelParamsDefined lps = true ∧ NoLetE e.toExpr ∧ ExprNoEmptyKeys e.toExpr ∧
      ExprDenotes (ConIxArena.ofEnv env' 64 64) id (cfkRenExpr lps e.toExpr)) :=
  (cfkMirror_mutual_spec ctx envAt hctx fuel ceilLim).2.2.2 lps lpsTag e env km nuc enm budget hlt hnd hTag hinv

end Ix.ConIx.Verify
