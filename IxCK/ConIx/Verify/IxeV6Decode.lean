module

public import IxCK.ConIx.Verify.IxeV6Helpers
import all IxCK.ConIx.Verify.IxeV6Helpers

public section

/-!
# Soundness of `.ixe` v6 Phase-A & Phase-B Level/Expression Decoders (`IxCK.ConIx.Verify.IxeV6Decode`)

Proves Phase-A (`EnvLevelSoA` / `EnvExprSoA`) and Phase-B (`ScratchLevelSoA` / `ScratchExprSoA`)
decoding soundness for `IxCK.ConIx.Ingress.IxeV6`:
1. `EnvLvlsExprsExt`: levels-and-expressions-only `ConIxEnv` extension preserving `consts`,
   `recRules`, `projTbls`, `tasks`, `constKeys`, `failed`, and exact identity `ExprDenotes`.
2. Phase-A `readUnivToEnv_spec`, `readUnivsEnvLoop_spec`, `materializeDagToEnvLoop_spec`.
3. Phase-A exact-syntax `internIxeLvlToEnv_spec` and `internIxeHExprToEnv_spec` (producing
   exact `ExprDenotes _ id e.toExpr`, `NoLetE`, `hasFvar = false`, `allLevelParamsDefined`,
   and `ExprNoEmptyKeys` syntactically without `EnvWF`).
4. Phase-B `readUnivToScratch_spec`, `readUnivsScratchLoop_spec`,
   `inferSpineBinderPwScratch_spec`, `materializeDagToScratchLoop_spec`, and
   `decodeIxeV6TaskProofToScratch_spec` (preserving `ArenaExt` + `ArenaInv` and proving
   `Val.allLevelParamsDefined (List.range expectedNumLvls.toNat) = true`).
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Expr HExpr Key Level LevelParam Literal BinderMeta PropWhen KeyTrie)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

private theorem beq_self_u32_d (x : UInt32) : (x == x) = true := (beqU32_eq_true x x).mpr rfl

private theorem nat_blt_true_lt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem nat_ble_false_gt {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  by_cases hlt : b < a
  · exact hlt
  · exfalso; rw [Nat.ble_eq_true_of_le (by omega)] at h; exact Bool.noConfusion h

private theorem array_getD_push_lt {α : Type} (a : Array α) (x d : α) {i : Nat} (hi : i < a.size) :
    (a.push x).getD i d = a.getD i d := by
  unfold Array.getD
  rw [dite_eq_left (show i < (a.push x).size by rw [Array.size_push]; omega), dite_eq_left hi]
  exact Array.getElem_push_lt hi

private theorem array_getD_push_eq {α : Type} (a : Array α) (x d : α) :
    (a.push x).getD a.size d = x := by
  unfold Array.getD
  rw [dite_eq_left (show a.size < (a.push x).size by rw [Array.size_push]; omega)]
  exact Array.getElem_push_eq

private theorem array_getD_of_ge {α : Type} (a : Array α) (d : α) {i : Nat} (hi : a.size ≤ i) :
    a.getD i d = d := by
  unfold Array.getD
  exact dite_eq_right (by omega)

private theorem lt_size_of_getD_ne {α : Type} (a : Array α) (d : α) {i : Nat}
    (h : a.getD i d ≠ d) : i < a.size := by
  by_cases hlt : i < a.size
  · exact hlt
  · exact absurd (array_getD_of_ge a d (by omega)) h

private theorem isValidHandle32_ne_null {e : ExprId} (h : isValidHandle32 e = true) :
    e ≠ nullHandle := by
  unfold isValidHandle32 at h
  have h1 := (Bool.and_eq_true_iff.mp h).1
  intro heq; subst heq; exact absurd h1 (by decide)

/-! ## Section 1: `EnvLvlsExprsExt` (Levels & Exprs-Only `ConIxEnv` Extension) -/

structure EnvLvlsExprsExt (ce₁ ce₂ : ConIxEnv) : Prop where
  ext      : ConIxEnvExt ce₁ ce₂
  consts   : ce₂.consts = ce₁.consts
  recRules : ce₂.recRules = ce₁.recRules
  projTbls : ce₂.projTbls = ce₁.projTbls
  tasks    : ce₂.tasks = ce₁.tasks
  keys     : ce₂.constKeys = ce₁.constKeys
  failed   : ce₂.failed = ce₁.failed

theorem EnvLvlsExprsExt.refl (ce : ConIxEnv) : EnvLvlsExprsExt ce ce :=
  ⟨ConIxEnvExt.refl ce, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EnvLvlsExprsExt.trans {ce₁ ce₂ ce₃ : ConIxEnv}
    (h12 : EnvLvlsExprsExt ce₁ ce₂) (h23 : EnvLvlsExprsExt ce₂ ce₃) :
    EnvLvlsExprsExt ce₁ ce₃ :=
  ⟨h12.ext.trans h23.ext, h23.consts.trans h12.consts, h23.recRules.trans h12.recRules,
   h23.projTbls.trans h12.projTbls, h23.tasks.trans h12.tasks, h23.keys.trans h12.keys,
   h23.failed.trans h12.failed⟩

theorem EnvLvlsExprsExt.keyOfCid_eq {ce₁ ce₂ : ConIxEnv} (h : EnvLvlsExprsExt ce₁ ce₂) (c : ConstId) :
    ce₂.keyOfCid c = ce₁.keyOfCid c := by
  unfold ConIxEnv.keyOfCid; rw [h.keys]

theorem EnvLvlsExprsExt.keysClean {ce₁ ce₂ : ConIxEnv} (h : EnvLvlsExprsExt ce₁ ce₂)
    (hc : ConIxEnvKeysClean ce₁) : ConIxEnvKeysClean ce₂ :=
  ⟨fun c h0 => by
     rw [h.keyOfCid_eq] at h0 ⊢
     exact hc.emptyIdx c h0,
   fun c r hr => by rw [h.keyOfCid_eq]; exact hc.roles c r hr,
   fun c r hr => by rw [h.keys]; exact hc.rolesInBounds c r hr,
   fun c hlt hne => by
     have hlt' : c.toNat < ce₁.consts.size := by rw [← h.consts]; exact hlt
     have hne' : cmetaKind (ce₁.consts.meta0At c) ≠ ckindEmpty := by rw [← h.consts]; exact hne
     rw [h.keyOfCid_eq]; exact hc.instNonEmpty c hlt' hne'⟩

theorem EnvLvlsExprsExt.emptyMetaZero {ce₁ ce₂ : ConIxEnv} (h : EnvLvlsExprsExt ce₁ ce₂)
    (he : ConIxEnvEmptyMetaZero ce₁) : ConIxEnvEmptyMetaZero ce₂ := fun c hk => by
  rw [h.consts] at hk ⊢; exact he c hk

theorem lvlDenotes_of_lvlsExprsExt {ce₁ ce₂ : ConIxEnv} (h : EnvLvlsExprsExt ce₁ ce₂)
    {u : LevelId} {L : Level} (hd : LvlDenotes (ConIxArena.ofEnv ce₁ 64 64) u L) :
    LvlDenotes (ConIxArena.ofEnv ce₂ 64 64) u L :=
  lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ce₁ 64 64) (a₂ := ConIxArena.ofEnv ce₂ 64 64)
    (by simpa [env_ofEnv] using h.ext) rfl hd

theorem exprDenotes_of_lvlsExprsExt {ce₁ ce₂ : ConIxEnv} (h : EnvLvlsExprsExt ce₁ ce₂)
    {e : ExprId} {E : Expr .anon} (hd : ExprDenotes (ConIxArena.ofEnv ce₁ 64 64) e E) :
    ExprDenotes (ConIxArena.ofEnv ce₂ 64 64) e E :=
  exprDenotes_of_envExt_sameKeys (a₁ := ConIxArena.ofEnv ce₁ 64 64) (a₂ := ConIxArena.ofEnv ce₂ 64 64)
    (by simpa [env_ofEnv] using h.ext) (by simpa [env_ofEnv] using h.keys) rfl rfl hd

/-! ## Section 2: Phase-A `readUnivToEnv`, `readUnivsEnvLoop`, & `materializeDagToEnvLoop` -/

theorem applyEnvSuccLoop_spec {numLvls : Nat} :
    ∀ (n : Nat) {ce : ConIxEnv} {u : LevelId} {L : Level},
      EnvSoAInv ce →
      LvlDenotes (ConIxArena.ofEnv ce 64 64) u L →
      L.allParamsDefined (List.range numLvls) = true →
      let (el', r) := applyEnvSuccLoop n ce.levels u
      let ce' := { ce with levels := el' }
      EnvLvlsExprsExt ce ce' ∧ EnvSoAInv ce' ∧
      (isSentinel32 r = false →
        ∃ L', LvlDenotes (ConIxArena.ofEnv ce' 64 64) r L' ∧
              L'.allParamsDefined (List.range numLvls) = true)
  | 0, ce, _, L, hce, hu, hdef =>
    ⟨EnvLvlsExprsExt.refl ce, hce, fun _ => ⟨L, hu, hdef⟩⟩
  | n + 1, ce, u, L, hce, hu, hdef => by
    unfold applyEnvSuccLoop
    have h1 := EnvLevelSoA.mkSucc_spec hce hu
    rcases hEq1 : ce.levels.mkSucc u with ⟨el1, su⟩
    rw [hEq1] at h1; dsimp only at h1 ⊢
    obtain ⟨hext1, hce1, hden1⟩ := h1
    have hle1 : EnvLvlsExprsExt ce { ce with levels := el1 } := ⟨hext1, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases hs : isSentinel32 su with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hle1, hce1, fun hc => by rw [hs] at hc; exact Bool.noConfusion hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hdenS := hden1 hs
      have h2 := applyEnvSuccLoop_spec (numLvls := numLvls) n hce1 hdenS (by simpa [Level.allParamsDefined] using hdef)
      rcases hEq2 : applyEnvSuccLoop n el1 su with ⟨el2, r⟩
      rw [hEq2] at h2; dsimp only at h2 ⊢
      exact ⟨hle1.trans h2.1, h2.2.1, h2.2.2⟩

theorem readUnivToEnv_spec (bs : Array UInt8) (endPos numLvls : Nat) :
    ∀ (fuel pos : Nat) {ce : ConIxEnv},
      EnvSoAInv ce →
      let (ok, _, el', u) := readUnivToEnv bs endPos numLvls fuel pos ce.levels
      let ce' := { ce with levels := el' }
      EnvLvlsExprsExt ce ce' ∧ EnvSoAInv ce' ∧
      (ok = true →
        ∃ L, LvlDenotes (ConIxArena.ofEnv ce' 64 64) u L ∧
             L.allParamsDefined (List.range numLvls) = true)
  | 0, _, ce, hce => ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
  | fuel + 1, pos, ce, hce => by
    unfold readUnivToEnv; dsimp only
    cases hr : (bsReadTagN2 bs endPos pos).ok with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      let r := bsReadTagN2 bs endPos pos
      cases hf0 : (r.flag == (0 : UInt8)) with
      | true =>
        simp only [↓reduceIte]
        cases hv0 : Nat.beq r.val 0 with
        | true =>
          simp only [↓reduceIte]
          refine ⟨EnvLvlsExprsExt.refl ce, hce, fun _ => ⟨.zero, ?_, rfl⟩⟩
          exact .zero ((ofEnv_liveLvl_iff 64 64 0).mpr ⟨by decide, hce.wf.1⟩)
            (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp; exact hce.wf.2.2.2.1)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hbig : Nat.blt 200 r.val with
          | true =>
            simp only [↓reduceIte]; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hrec := readUnivToEnv_spec bs endPos numLvls fuel r.pos hce
            rcases hR : readUnivToEnv bs endPos numLvls fuel r.pos ce.levels with ⟨okB, p1, el1, base⟩
            rw [hR] at hrec; dsimp only at hrec ⊢
            cases okB with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              exact ⟨hrec.1, hrec.2.1, fun h => Bool.noConfusion h⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨Lb, hLb, hLbDef⟩ := hrec.2.2 rfl
              have hsu := applyEnvSuccLoop_spec (numLvls := numLvls) r.val hrec.2.1 hLb hLbDef
              rcases hS : applyEnvSuccLoop r.val el1 base with ⟨el2, res⟩
              rw [hS] at hsu; dsimp only at hsu ⊢
              refine ⟨hrec.1.trans hsu.1, hsu.2.1, fun hok => ?_⟩
              exact hsu.2.2 (by cases h : isSentinel32 res <;> simp_all)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hf1 : (r.flag == (1 : UInt8)) with
        | true =>
          simp only [↓reduceIte]
          cases hv0 : Nat.beq r.val 0 with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hA := readUnivToEnv_spec bs endPos numLvls fuel r.pos hce
            rcases hRA : readUnivToEnv bs endPos numLvls fuel r.pos ce.levels with ⟨okA, p1, el1, a⟩
            rw [hRA] at hA; dsimp only at hA ⊢
            cases okA with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              exact ⟨hA.1, hA.2.1, fun h => Bool.noConfusion h⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨La, hLa, hLaDef⟩ := hA.2.2 rfl
              have hB := readUnivToEnv_spec bs endPos numLvls fuel p1 hA.2.1
              rcases hRB : readUnivToEnv bs endPos numLvls fuel p1 el1 with ⟨okB, p2, el2, b⟩
              rw [hRB] at hB; dsimp only at hB ⊢
              cases okB with
              | false =>
                simp only [Bool.not_false, ↓reduceIte]
                exact ⟨hA.1.trans hB.1, hB.2.1, fun h => Bool.noConfusion h⟩
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨Lb, hLb, hLbDef⟩ := hB.2.2 rfl
                have hLa2 := lvlDenotes_of_lvlsExprsExt hB.1 hLa
                have hm := EnvLevelSoA.mkMax_spec hB.2.1 hLa2 hLb
                rcases hM : el2.mkMax a b with ⟨el3, res⟩
                rw [hM] at hm; dsimp only at hm ⊢
                have hle3 : EnvLvlsExprsExt { ce with levels := el2 } { ce with levels := el3 } :=
                  ⟨hm.1, rfl, rfl, rfl, rfl, rfl, rfl⟩
                refine ⟨(hA.1.trans hB.1).trans hle3, hm.2.1, fun hok => ?_⟩
                obtain ⟨Lm, hLm, _, hLmDef⟩ := hm.2.2 (by cases h : isSentinel32 res <;> simp_all)
                exact ⟨Lm, hLm, hLmDef _ hLaDef hLbDef⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hf2 : (r.flag == (2 : UInt8)) with
          | true =>
            simp only [↓reduceIte]
            cases hv0 : Nat.beq r.val 0 with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hA := readUnivToEnv_spec bs endPos numLvls fuel r.pos hce
              rcases hRA : readUnivToEnv bs endPos numLvls fuel r.pos ce.levels with ⟨okA, p1, el1, a⟩
              rw [hRA] at hA; dsimp only at hA ⊢
              cases okA with
              | false =>
                simp only [Bool.not_false, ↓reduceIte]
                exact ⟨hA.1, hA.2.1, fun h => Bool.noConfusion h⟩
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨La, hLa, hLaDef⟩ := hA.2.2 rfl
                have hB := readUnivToEnv_spec bs endPos numLvls fuel p1 hA.2.1
                rcases hRB : readUnivToEnv bs endPos numLvls fuel p1 el1 with ⟨okB, p2, el2, b⟩
                rw [hRB] at hB; dsimp only at hB ⊢
                cases okB with
                | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  exact ⟨hA.1.trans hB.1, hB.2.1, fun h => Bool.noConfusion h⟩
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨Lb, hLb, hLbDef⟩ := hB.2.2 rfl
                  have hLa2 := lvlDenotes_of_lvlsExprsExt hB.1 hLa
                  have hm := EnvLevelSoA.mkIMax_spec hB.2.1 hLa2 hLb
                  rcases hM : el2.mkIMax a b with ⟨el3, res⟩
                  rw [hM] at hm; dsimp only at hm ⊢
                  have hle3 : EnvLvlsExprsExt { ce with levels := el2 } { ce with levels := el3 } :=
                    ⟨hm.1, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  refine ⟨(hA.1.trans hB.1).trans hle3, hm.2.1, fun hok => ?_⟩
                  obtain ⟨Lm, hLm, _, hLmDef⟩ := hm.2.2 (by cases h : isSentinel32 res <;> simp_all)
                  exact ⟨Lm, hLm, hLmDef _ hLaDef hLbDef⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hf3 : (r.flag == (3 : UInt8)) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => False.elim h⟩
            | true =>
              simp only [↓reduceIte]
              cases hbd : (Nat.ble 65536 r.val || !Nat.blt r.val numLvls) with
              | true =>
                simp only [↓reduceIte]
                exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                obtain ⟨h65, hltN⟩ := Bool.or_eq_false_iff.mp hbd
                have h65' : r.val < 65536 := nat_ble_false_gt h65
                have hltN' : r.val < numLvls := nat_blt_true_lt (by cases h : Nat.blt r.val numLvls <;> simp_all)
                have hp := EnvLevelSoA.mkParam_spec hce (UInt32.ofNat r.val)
                rcases hP : ce.levels.mkParam (UInt32.ofNat r.val) with ⟨el1, res⟩
                rw [hP] at hp; dsimp only at hp ⊢
                have hle1 : EnvLvlsExprsExt ce { ce with levels := el1 } := ⟨hp.1, rfl, rfl, rfl, rfl, rfl, rfl⟩
                refine ⟨hle1, hp.2.1, fun hok => ?_⟩
                have hns : isSentinel32 res = false := by cases h : isSentinel32 res <;> simp_all
                refine ⟨.param (UInt32.ofNat r.val).toNat, hp.2.2 hns, ?_⟩
                rw [u32_ofNat_toNat_fs (by omega)]
                exact list_contains_range_iff.mpr hltN'

theorem readUnivsEnvLoop_spec (bs : Array UInt8) (endPos numLvls : Nat) :
    ∀ (rem pos : Nat) {ce : ConIxEnv} (acc : Array LevelId),
      EnvSoAInv ce →
      (∀ i, i < acc.size → ∃ L, LvlDenotes (ConIxArena.ofEnv ce 64 64) (acc.getD i 0) L ∧
        L.allParamsDefined (List.range numLvls) = true) →
      let (ok, _, el', out) := readUnivsEnvLoop bs endPos numLvls rem pos ce.levels acc
      let ce' := { ce with levels := el' }
      EnvLvlsExprsExt ce ce' ∧ EnvSoAInv ce' ∧
      (ok = true →
        ∀ i, i < out.size → ∃ L, LvlDenotes (ConIxArena.ofEnv ce' 64 64) (out.getD i 0) L ∧
          L.allParamsDefined (List.range numLvls) = true)
  | 0, _, ce, acc, hce, hacc => ⟨EnvLvlsExprsExt.refl ce, hce, fun _ => hacc⟩
  | rem + 1, pos, ce, acc, hce, hacc => by
    unfold readUnivsEnvLoop
    have h1 := readUnivToEnv_spec bs endPos numLvls 64 pos hce
    rcases hR : readUnivToEnv bs endPos numLvls 64 pos ce.levels with ⟨ok, p1, el1, u⟩
    rw [hR] at h1; dsimp only at h1 ⊢
    cases hfail : (!ok || !envLvlDepthOk el1 200 u) with
    | true => simp only [↓reduceIte]; exact ⟨h1.1, h1.2.1, fun hc => Bool.noConfusion hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hok : ok = true := by cases ok <;> simp_all
      obtain ⟨Lu, hLu, hLuDef⟩ := h1.2.2 hok
      have hacc1 : ∀ i, i < (acc.push u).size →
          ∃ L, LvlDenotes (ConIxArena.ofEnv { ce with levels := el1 } 64 64) ((acc.push u).getD i 0) L ∧
            L.allParamsDefined (List.range numLvls) = true := by
        intro i hi; rw [Array.size_push] at hi
        by_cases hlt : i < acc.size
        · rw [array_getD_push_lt acc u 0 hlt]
          obtain ⟨L, hL, hLd⟩ := hacc i hlt
          exact ⟨L, lvlDenotes_of_lvlsExprsExt h1.1 hL, hLd⟩
        · have hiEq : i = acc.size := by omega
          subst hiEq; rw [array_getD_push_eq]; exact ⟨Lu, hLu, hLuDef⟩
      have h2 := readUnivsEnvLoop_spec bs endPos numLvls rem p1 (acc.push u) h1.2.1 hacc1
      rcases hR2 : readUnivsEnvLoop bs endPos numLvls rem p1 el1 (acc.push u) with ⟨ok2, p2, el2, out⟩
      rw [hR2] at h2; dsimp only at h2 ⊢
      exact ⟨h1.1.trans h2.1, h2.2.1, h2.2.2⟩

theorem buildAppSpineEnvLoop_spec (dag : ParsedV6Dag) (sOff : Nat) (nodeIds : Array ExprId) :
    ∀ (rem j : Nat) {ce : ConIxEnv} {acc : ExprId} {Acc : Expr .anon},
      EnvSoAInv ce →
      (∀ k, k < nodeIds.size → nodeIds.getD k nullHandle ≠ nullHandle →
        ∃ E, ExprDenotes (ConIxArena.ofEnv ce 64 64) (nodeIds.getD k nullHandle) E) →
      ExprDenotes (ConIxArena.ofEnv ce 64 64) acc Acc →
      let (ce', r) := buildAppSpineEnvLoop dag sOff nodeIds rem j ce acc
      EnvLvlsExprsExt ce ce' ∧ EnvSoAInv ce' ∧
      (isSentinel32 r = false → ∃ R, ExprDenotes (ConIxArena.ofEnv ce' 64 64) r R)
  | 0, _, ce, _, Acc, hce, _, hAcc =>
    ⟨EnvLvlsExprsExt.refl ce, hce, fun _ => ⟨Acc, hAcc⟩⟩
  | rem + 1, j, ce, acc, Acc, hce, hnodes, hAcc => by
    unfold buildAppSpineEnvLoop; dsimp only
    let argNode := (dag.resolvedIds.getD (sOff + j) 0).toNat
    let argId := nodeIds.getD argNode nullHandle
    cases hnull : (argId == nullHandle) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨EnvLvlsExprsExt.refl ce, hce, fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : argId ≠ nullHandle := fun h => by rw [h, beq_self_u32_d] at hnull; exact Bool.noConfusion hnull
      obtain ⟨Arg, hArg⟩ := hnodes argNode (lt_size_of_getD_ne nodeIds nullHandle hne) hne
      have hmk := ConIxEnv.mkApp_spec ce acc argId hce hAcc hArg
      rcases hM : ce.mkApp acc argId with ⟨ce1, acc1⟩
      rw [hM] at hmk; dsimp only at hmk ⊢
      obtain ⟨_, hc1, hr1, hp1, ht1, hk1, hf1, hext1, hce1, hden1⟩ := hmk
      have hle1 : EnvLvlsExprsExt ce ce1 := ⟨hext1, hc1, hr1, hp1, ht1, hk1, hf1⟩
      cases hs : isSentinel32 acc1 with
      | true => simp only [↓reduceIte]; exact ⟨hle1, hce1, fun h => by rw [hs] at h; exact Bool.noConfusion h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnodes1 : ∀ k, k < nodeIds.size → nodeIds.getD k nullHandle ≠ nullHandle →
            ∃ E, ExprDenotes (ConIxArena.ofEnv ce1 64 64) (nodeIds.getD k nullHandle) E := fun k hk hkn =>
          let ⟨E, hE⟩ := hnodes k hk hkn; ⟨E, exprDenotes_of_lvlsExprsExt hle1 hE⟩
        have h2 := buildAppSpineEnvLoop_spec dag sOff nodeIds rem (j + 1) hce1 hnodes1 (hden1 hs)
        rcases hR : buildAppSpineEnvLoop dag sOff nodeIds rem (j + 1) ce1 acc1 with ⟨ce2, r⟩
        rw [hR] at h2; dsimp only at h2 ⊢
        exact ⟨hle1.trans h2.1, h2.2.1, h2.2.2⟩

theorem buildBinderSpineEnvLoop_spec (isLam : Bool) (dag : ParsedV6Dag) (sOff k : Nat)
    (nodeIds : Array ExprId) :
    ∀ (j : Nat) {ce : ConIxEnv} {acc : ExprId} {Acc : Expr .anon},
      EnvSoAInv ce →
      (∀ m, m < nodeIds.size → nodeIds.getD m nullHandle ≠ nullHandle →
        ∃ E, ExprDenotes (ConIxArena.ofEnv ce 64 64) (nodeIds.getD m nullHandle) E) →
      ExprDenotes (ConIxArena.ofEnv ce 64 64) acc Acc →
      let (ce', r) := buildBinderSpineEnvLoop isLam dag sOff k nodeIds j ce acc
      EnvLvlsExprsExt ce ce' ∧ EnvSoAInv ce' ∧
      (isSentinel32 r = false → ∃ R, ExprDenotes (ConIxArena.ofEnv ce' 64 64) r R)
  | 0, ce, _, Acc, hce, _, hAcc => ⟨EnvLvlsExprsExt.refl ce, hce, fun _ => ⟨Acc, hAcc⟩⟩
  | j + 1, ce, acc, Acc, hce, hnodes, hAcc => by
    unfold buildBinderSpineEnvLoop; dsimp only
    let domNode := (dag.resolvedIds.getD (sOff + j) 0).toNat
    let domId := nodeIds.getD domNode nullHandle
    cases hnull : (domId == nullHandle) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨EnvLvlsExprsExt.refl ce, hce, fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : domId ≠ nullHandle := fun h => by rw [h, beq_self_u32_d] at hnull; exact Bool.noConfusion hnull
      obtain ⟨Dom, hDom⟩ := hnodes domNode (lt_size_of_getD_ne nodeIds nullHandle hne) hne
      let pw := inferSpineBinderPwEnv isLam ce dag sOff k nodeIds domId acc
      have hstep :
          let (ce1, acc1) := if isLam then ce.mkLam domId acc pw else ce.mkForallE domId acc pw
          EnvLvlsExprsExt ce ce1 ∧ EnvSoAInv ce1 ∧
          (isSentinel32 acc1 = false → ∃ A1, ExprDenotes (ConIxArena.ofEnv ce1 64 64) acc1 A1) := by
        cases isLam with
        | true =>
          simp only [↓reduceIte]
          have hm := ConIxEnv.mkLam_spec ce domId acc pw hce hDom hAcc
          rcases hM : ce.mkLam domId acc pw with ⟨ce1, acc1⟩
          rw [hM] at hm; dsimp only at hm ⊢
          exact ⟨⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
                 hm.2.2.2.2.2.2.2.2.1, fun hs => ⟨_, hm.2.2.2.2.2.2.2.2.2 hs⟩⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hm := ConIxEnv.mkForallE_spec ce domId acc pw hce hDom hAcc
          rcases hM : ce.mkForallE domId acc pw with ⟨ce1, acc1⟩
          rw [hM] at hm; dsimp only at hm ⊢
          exact ⟨⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
                 hm.2.2.2.2.2.2.2.2.1, fun hs => ⟨_, hm.2.2.2.2.2.2.2.2.2 hs⟩⟩
      rcases hM : (if isLam = true then ce.mkLam domId acc pw else ce.mkForallE domId acc pw) with ⟨ce1, acc1⟩
      rw [hM] at hstep; dsimp only at hstep ⊢
      cases hs : isSentinel32 acc1 with
      | true => simp only [↓reduceIte]; exact ⟨hstep.1, hstep.2.1, fun h => by rw [hs] at h; exact Bool.noConfusion h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨A1, hA1⟩ := hstep.2.2 hs
        have hnodes1 : ∀ m, m < nodeIds.size → nodeIds.getD m nullHandle ≠ nullHandle →
            ∃ E, ExprDenotes (ConIxArena.ofEnv ce1 64 64) (nodeIds.getD m nullHandle) E := fun m hm hmn =>
          let ⟨E, hE⟩ := hnodes m hm hmn; ⟨E, exprDenotes_of_lvlsExprsExt hstep.1 hE⟩
        have h2 := buildBinderSpineEnvLoop_spec isLam dag sOff k nodeIds j hstep.2.1 hnodes1 hA1
        rcases hR : buildBinderSpineEnvLoop isLam dag sOff k nodeIds j ce1 acc1 with ⟨ce2, r⟩
        rw [hR] at h2; dsimp only at h2 ⊢
        exact ⟨hstep.1.trans h2.1, h2.2.1, h2.2.2⟩

private theorem array_getD_lvl_zero_denotes {ce : ConIxEnv} (hce : EnvSoAInv ce)
    {univIds : Array LevelId}
    (huniv : ∀ j, j < univIds.size → ∃ L, LvlDenotes (ConIxArena.ofEnv ce 64 64) (univIds.getD j 0) L)
    (idx : Nat) :
    ∃ L, LvlDenotes (ConIxArena.ofEnv ce 64 64) (univIds.getD idx 0) L := by
  by_cases h : idx < univIds.size
  · exact huniv idx h
  · rw [array_getD_of_ge univIds 0 (by omega)]
    exact ⟨.zero, .zero ((ofEnv_liveLvl_iff 64 64 0).mpr ⟨by decide, hce.wf.1⟩)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp; exact hce.wf.2.2.2.1)⟩

private theorem exist_lvl_list_of_arr {a : ConIxArena} (us : Array LevelId)
    (h : ∀ k, k < us.size → ∃ L, LvlDenotes a (us.getD k 0) L) :
    ∃ Ls : List Level, Ls.length = us.size ∧
      ∀ (i : Nat) (hi : i < Ls.length), LvlDenotes a (us.getD i 0) Ls[i] := by
  have hgo : ∀ (n : Nat), n ≤ us.size →
      ∃ Ls : List Level, Ls.length = n ∧
        ∀ (i : Nat) (hi : i < Ls.length), LvlDenotes a (us.getD i 0) Ls[i] := by
    intro n; induction n with
    | zero => intro _; exact ⟨[], rfl, fun _ hi => by simp at hi⟩
    | succ n ih =>
      intro hle
      obtain ⟨Ls, hlen, hden⟩ := ih (by omega)
      obtain ⟨Ln, hLn⟩ := h n (by omega)
      refine ⟨Ls ++ [Ln], by simp [hlen], fun i hi => ?_⟩
      simp only [List.length_append, List.length_singleton, hlen] at hi
      by_cases hlt : i < n
      · rw [List.getElem_append_left (by omega)]; exact hden i (by omega)
      · have hiEq : i = n := by omega
        subst i
        rw [List.getElem_append_right (by omega)]
        simpa [hlen] using hLn
  exact hgo us.size (Nat.le_refl _)

private theorem materializeOneDagNodeToEnv_spec (bs : Array UInt8) (ix : IxeV6Index) (dag : ParsedV6Dag)
    (refCids natBlobRanks strBlobRanks univIds : Array UInt32) (i : Nat)
    {ce : ConIxEnv} (out : Array ExprId)
    (hce : EnvSoAInv ce)
    (huniv : ∀ j, j < univIds.size → ∃ L, LvlDenotes (ConIxArena.ofEnv ce 64 64) (univIds.getD j 0) L)
    (hout : ∀ k, k < out.size → out.getD k nullHandle ≠ nullHandle →
      ∃ E, ExprDenotes (ConIxArena.ofEnv ce 64 64) (out.getD k nullHandle) E) :
    let (ok, ce1, eid) :=
      materializeOneDagNodeToEnv bs ix dag refCids natBlobRanks strBlobRanks univIds i ce out
    EnvLvlsExprsExt ce ce1 ∧ EnvSoAInv ce1 ∧
    (ok = true → ∃ E, ExprDenotes (ConIxArena.ofEnv ce1 64 64) eid E) := by
  unfold materializeOneDagNodeToEnv; dsimp only
  let op := dag.nodeOp.getD i 0
  let a0 := dag.nodeAux0.getD i 0
  let a1 := dag.nodeAux1.getD i 0
  let sOff := (dag.nodeSlotOff.getD i 0).toNat
  let sLen := (dag.nodeSlotLen.getD i 0).toNat
  by_cases h0 : (op == (0x0 : UInt32)) = true
  · rw [ite_eq_left h0]
    by_cases hlt : (!Nat.blt a0.toNat univIds.size) = true
    · rw [ite_eq_left hlt]; dsimp only; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hlt]; dsimp only
    obtain ⟨L, hL⟩ := array_getD_lvl_zero_denotes hce huniv a0.toNat
    have hm := ConIxEnv.mkSort_spec ce (univIds.getD a0.toNat 0) hce hL
    rcases hM : ce.mkSort (univIds.getD a0.toNat 0) with ⟨e1, id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
           hm.2.2.2.2.2.2.2.2.1, fun hok => ⟨_, hm.2.2.2.2.2.2.2.2.2 (by cases h : isSentinel32 id <;> simp_all)⟩⟩
  rw [ite_eq_right h0]
  by_cases h1 : (op == (0x1 : UInt32)) = true
  · rw [ite_eq_left h1]; dsimp only
    have hm := ConIxEnv.mkBVar_spec ce a0 hce
    rcases hM : ce.mkBVar a0 with ⟨e1, id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
           hm.2.2.2.2.2.2.2.2.1, fun hok => ⟨_, hm.2.2.2.2.2.2.2.2.2 (by cases h : isSentinel32 id <;> simp_all)⟩⟩
  rw [ite_eq_right h1]
  by_cases h2 : (op == (0x2 : UInt32)) = true
  · rw [ite_eq_left h2]
    by_cases hnf : (refCids.getD a0.toNat notFound32 == notFound32) = true
    · rw [ite_eq_left hnf]; dsimp only; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hnf]
    have hgu : ∀ (r j : Nat) (acc : Array LevelId),
        (∀ k, k < acc.size → ∃ L, LvlDenotes (ConIxArena.ofEnv ce 64 64) (acc.getD k 0) L) →
        ∀ k, k < (gatherIxeDagUnivsLoop dag univIds (lvlSliceStart a1) r j acc).2.size →
          ∃ L, LvlDenotes (ConIxArena.ofEnv ce 64 64) ((gatherIxeDagUnivsLoop dag univIds (lvlSliceStart a1) r j acc).2.getD k 0) L := by
      intro r; induction r with
      | zero => intro _ _ hacc; exact hacc
      | succ r ih =>
        intro j acc hacc
        unfold gatherIxeDagUnivsLoop; dsimp only
        split
        · exact hacc
        · split
          · exact hacc
          · apply ih (j + 1)
            intro k hk; rw [Array.size_push] at hk
            by_cases hlt : k < acc.size
            · rw [array_getD_push_lt _ _ 0 hlt]; exact hacc k hlt
            · have hkEq : k = acc.size := by omega
              subst hkEq; rw [array_getD_push_eq]; exact array_getD_lvl_zero_denotes hce huniv _
    have hus := hgu (lvlSliceLen a1) 0 (emptyU32 (lvlSliceLen a1)) (fun _ hk => by simp [emptyU32] at hk)
    rcases hG : gatherIxeDagUnivsLoop dag univIds (lvlSliceStart a1) (lvlSliceLen a1) 0 (emptyU32 (lvlSliceLen a1)) with ⟨okU, us⟩
    rw [hG] at hus; dsimp only at hus ⊢
    by_cases hoku : (!okU) = true
    · rw [ite_eq_left hoku]; dsimp only; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hoku]; dsimp only
    obtain ⟨Ls, hlen, hden⟩ := exist_lvl_list_of_arr _ hus
    have hm := ConIxEnv.mkConst_spec ce (refCids.getD a0.toNat notFound32) us hce hlen hden
    rcases hM : ce.mkConst (refCids.getD a0.toNat notFound32) us with ⟨e1, id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
           hm.2.2.2.2.2.2.2.2.1, fun hok => ⟨_, hm.2.2.2.2.2.2.2.2.2 (by cases h : isSentinel32 id <;> simp_all)⟩⟩
  rw [ite_eq_right h2]
  by_cases h4 : (op == (0x4 : UInt32)) = true
  · rw [ite_eq_left h4]
    by_cases hg : (refCids.getD a0.toNat notFound32 == notFound32 ||
        out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle == nullHandle) = true
    · rw [ite_eq_left hg]; dsimp only; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hg]; dsimp only
    have hgF := Bool.eq_false_iff.mpr hg
    have hne : out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle ≠ nullHandle := fun h => by
      have h2' := (Bool.or_eq_false_iff.mp hgF).2; rw [h, beq_self_u32_d] at h2'; exact Bool.noConfusion h2'
    obtain ⟨Sub, hSub⟩ := hout _ (lt_size_of_getD_ne out nullHandle hne) hne
    have hm := ConIxEnv.mkProj_spec ce (refCids.getD a0.toNat notFound32) a1 _ hce hSub
    rcases hM : ce.mkProj (refCids.getD a0.toNat notFound32) a1 _ with ⟨e1, id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
           hm.2.2.2.2.2.2.2.2.1, fun hok => ⟨_, hm.2.2.2.2.2.2.2.2.2 (by cases h : isSentinel32 id <;> simp_all)⟩⟩
  rw [ite_eq_right h4]
  by_cases h5 : (op == (0x5 : UInt32)) = true
  · rw [ite_eq_left h5]
    rcases hB : ixeBlobSpanAt bs ix (strBlobRanks.getD a0.toNat notFound32).toNat with ⟨okB, bOff, bLen, _⟩
    dsimp only
    cases okB with
    | false => rw [ite_eq_left (by decide)]; dsimp only; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
    | true =>
      rw [ite_eq_right (by decide)]; dsimp only
      have hm := ConIxEnv.mkStrLit_spec ce (bsSliceU8 bs bOff bLen) hce
      rcases hM : ce.mkStrLit (bsSliceU8 bs bOff bLen) with ⟨e1, id⟩
      rw [hM] at hm; dsimp only at hm ⊢
      exact ⟨⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
             hm.2.2.2.2.2.2.2.2.1, fun hok => ⟨_, (hm.2.2.2.2.2.2.2.2.2 (by cases h : isSentinel32 id <;> simp_all)).1⟩⟩
  rw [ite_eq_right h5]
  by_cases h6 : (op == (0x6 : UInt32)) = true
  · rw [ite_eq_left h6]; dsimp only
    have hm := ConIxEnv.mkNatLit_spec ce (dag.natImmPool.getD a0.toNat 0) hce
    rcases hM : ce.mkNatLit (dag.natImmPool.getD a0.toNat 0) with ⟨e1, id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
           hm.2.2.2.2.2.2.2.2.1, fun hok => ⟨_, hm.2.2.2.2.2.2.2.2.2 (by cases h : isSentinel32 id <;> simp_all)⟩⟩
  rw [ite_eq_right h6]
  by_cases h7 : (op == (0x7 : UInt32)) = true
  · rw [ite_eq_left h7]
    rcases hB : ixeBlobSpanAt bs ix (natBlobRanks.getD a0.toNat notFound32).toNat with ⟨okB, bOff, bLen, _⟩
    dsimp only
    cases okB with
    | false => rw [ite_eq_left (by decide)]; dsimp only; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
    | true =>
      rw [ite_eq_right (by decide)]
      rcases hN : decodeBigNatV6Slice bs bOff bLen with ⟨okN, v⟩
      dsimp only
      cases okN with
      | false => rw [ite_eq_left (by decide)]; dsimp only; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
      | true =>
        rw [ite_eq_right (by decide)]; dsimp only
        have hm := ConIxEnv.mkNatLit_spec ce v hce
        rcases hM : ce.mkNatLit v with ⟨e1, id⟩
        rw [hM] at hm; dsimp only at hm ⊢
        exact ⟨⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
               hm.2.2.2.2.2.2.2.2.1, fun hok => ⟨_, hm.2.2.2.2.2.2.2.2.2 (by cases h : isSentinel32 id <;> simp_all)⟩⟩
  rw [ite_eq_right h7]
  by_cases h8 : (op == (0x8 : UInt32)) = true
  · rw [ite_eq_left h8]
    by_cases hg : (out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle == nullHandle) = true
    · rw [ite_eq_left hg]; dsimp only; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hg]; dsimp only
    have hne : out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle ≠ nullHandle := fun h => by
      rw [h, beq_self_u32_d] at hg; exact hg rfl
    obtain ⟨Fn, hFn⟩ := hout _ (lt_size_of_getD_ne out nullHandle hne) hne
    have hm := buildAppSpineEnvLoop_spec dag sOff out (sLen - 1) 1 hce hout hFn
    rcases hM : buildAppSpineEnvLoop dag sOff out (sLen - 1) 1 ce _ with ⟨e1, id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨hm.1, hm.2.1, fun hok => hm.2.2 (by cases h : isSentinel32 id <;> simp_all)⟩
  rw [ite_eq_right h8]
  by_cases h9 : (op == (0x9 : UInt32) || op == (0xD : UInt32)) = true
  · rw [ite_eq_left h9]
    by_cases hg : (out.getD (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat nullHandle == nullHandle) = true
    · rw [ite_eq_left hg]; dsimp only; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hg]; dsimp only
    have hne : out.getD (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat nullHandle ≠ nullHandle := fun h => by
      rw [h, beq_self_u32_d] at hg; exact hg rfl
    obtain ⟨Bd, hBd⟩ := hout _ (lt_size_of_getD_ne out nullHandle hne) hne
    have hm := buildBinderSpineEnvLoop_spec true dag sOff (sLen - 1) out (sLen - 1) hce hout hBd
    rcases hM : buildBinderSpineEnvLoop true dag sOff (sLen - 1) out (sLen - 1) ce _ with ⟨e1, id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨hm.1, hm.2.1, fun hok => hm.2.2 (by cases h : isSentinel32 id <;> simp_all)⟩
  rw [ite_eq_right h9]
  by_cases hA : (op == (0xA : UInt32) || op == (0xE : UInt32)) = true
  · rw [ite_eq_left hA]
    by_cases hg : (out.getD (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat nullHandle == nullHandle) = true
    · rw [ite_eq_left hg]; dsimp only; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hg]; dsimp only
    have hne : out.getD (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat nullHandle ≠ nullHandle := fun h => by
      rw [h, beq_self_u32_d] at hg; exact hg rfl
    obtain ⟨Bd, hBd⟩ := hout _ (lt_size_of_getD_ne out nullHandle hne) hne
    have hm := buildBinderSpineEnvLoop_spec false dag sOff (sLen - 1) out (sLen - 1) hce hout hBd
    rcases hM : buildBinderSpineEnvLoop false dag sOff (sLen - 1) out (sLen - 1) ce _ with ⟨e1, id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨hm.1, hm.2.1, fun hok => hm.2.2 (by cases h : isSentinel32 id <;> simp_all)⟩
  rw [ite_eq_right hA]
  by_cases hB : (op == (0xB : UInt32) || op == (0xC : UInt32)) = true
  · rw [ite_eq_left hB]
    by_cases hg : (out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle == nullHandle ||
        out.getD (dag.resolvedIds.getD (sOff + 1) 0).toNat nullHandle == nullHandle ||
        out.getD (dag.resolvedIds.getD (sOff + 2) 0).toNat nullHandle == nullHandle) = true
    · rw [ite_eq_left hg]; dsimp only; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hg]; dsimp only
    have hgF := Bool.eq_false_iff.mpr hg
    obtain ⟨hg12, hg3⟩ := Bool.or_eq_false_iff.mp hgF
    obtain ⟨hg1, hg2⟩ := Bool.or_eq_false_iff.mp hg12
    have hne1 : out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle ≠ nullHandle := fun h => by
      rw [h, beq_self_u32_d] at hg1; exact Bool.noConfusion hg1
    have hne2 : out.getD (dag.resolvedIds.getD (sOff + 1) 0).toNat nullHandle ≠ nullHandle := fun h => by
      rw [h, beq_self_u32_d] at hg2; exact Bool.noConfusion hg2
    have hne3 : out.getD (dag.resolvedIds.getD (sOff + 2) 0).toNat nullHandle ≠ nullHandle := fun h => by
      rw [h, beq_self_u32_d] at hg3; exact Bool.noConfusion hg3
    obtain ⟨T, hT⟩ := hout _ (lt_size_of_getD_ne out nullHandle hne1) hne1
    obtain ⟨V, hV⟩ := hout _ (lt_size_of_getD_ne out nullHandle hne2) hne2
    obtain ⟨B, hB⟩ := hout _ (lt_size_of_getD_ne out nullHandle hne3) hne3
    have hm := ConIxEnv.mkLetE_spec ce _ _ _ hce hT hV hB
    rcases hM : ce.mkLetE _ _ _ with ⟨e1, id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
           hm.2.2.2.2.2.2.2.2.1, fun hok => ⟨_, hm.2.2.2.2.2.2.2.2.2 (by cases h : isSentinel32 id <;> simp_all)⟩⟩
  · rw [ite_eq_right hB]; dsimp only
    exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩

theorem materializeDagToEnvLoop_spec (bs : Array UInt8) (ix : IxeV6Index) (dag : ParsedV6Dag)
    (refCids natBlobRanks strBlobRanks univIds : Array UInt32) (marks : Array UInt8) :
    ∀ (rem i : Nat) {ce : ConIxEnv} (out : Array ExprId),
      EnvSoAInv ce →
      (∀ j, j < univIds.size → ∃ L, LvlDenotes (ConIxArena.ofEnv ce 64 64) (univIds.getD j 0) L) →
      (∀ k, k < out.size → out.getD k nullHandle ≠ nullHandle →
        ∃ E, ExprDenotes (ConIxArena.ofEnv ce 64 64) (out.getD k nullHandle) E) →
      let (ok, ce', out') :=
        materializeDagToEnvLoop bs ix dag refCids natBlobRanks strBlobRanks univIds marks rem i ce out
      EnvLvlsExprsExt ce ce' ∧ EnvSoAInv ce' ∧
      (ok = true →
        ∀ k, k < out'.size → out'.getD k nullHandle ≠ nullHandle →
          ∃ E, ExprDenotes (ConIxArena.ofEnv ce' 64 64) (out'.getD k nullHandle) E)
  | 0, _, ce, out, hce, _, hout => ⟨EnvLvlsExprsExt.refl ce, hce, fun _ => hout⟩
  | rem + 1, i, ce, out, hce, huniv, hout => by
    unfold materializeDagToEnvLoop
    cases hdone : Nat.ble dag.nodeOp.size i with
    | true => simp only [↓reduceIte]; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun _ => hout⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hmk0 : (marks.getD i (0 : UInt8) == (0 : UInt8)) with
      | true =>
        simp only [↓reduceIte]
        have hout' : ∀ k, k < (out.push nullHandle).size → (out.push nullHandle).getD k nullHandle ≠ nullHandle →
            ∃ E, ExprDenotes (ConIxArena.ofEnv ce 64 64) ((out.push nullHandle).getD k nullHandle) E := by
          intro k hk hne; rw [Array.size_push] at hk
          by_cases hlt : k < out.size
          · rw [array_getD_push_lt out nullHandle nullHandle hlt] at hne ⊢; exact hout k hlt hne
          · have hkEq : k = out.size := by omega
            subst hkEq; exact absurd (array_getD_push_eq out nullHandle nullHandle) hne
        exact materializeDagToEnvLoop_spec bs ix dag refCids natBlobRanks strBlobRanks univIds marks
          rem (i + 1) (out.push nullHandle) hce huniv hout'
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := materializeOneDagNodeToEnv_spec bs ix dag refCids natBlobRanks strBlobRanks univIds i out hce huniv hout
        rcases hS : materializeOneDagNodeToEnv bs ix dag refCids natBlobRanks strBlobRanks univIds i ce out with ⟨ok1, ce1, eid⟩
        rw [hS] at h1; dsimp only at h1 ⊢
        cases ok1 with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨h1.1, h1.2.1, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨Enew, hEnew⟩ := h1.2.2 rfl
          have huniv1 : ∀ j, j < univIds.size → ∃ L, LvlDenotes (ConIxArena.ofEnv ce1 64 64) (univIds.getD j 0) L :=
            fun j hj => let ⟨L, hL⟩ := huniv j hj; ⟨L, lvlDenotes_of_lvlsExprsExt h1.1 hL⟩
          have hout1 : ∀ k, k < (out.push eid).size → (out.push eid).getD k nullHandle ≠ nullHandle →
              ∃ E, ExprDenotes (ConIxArena.ofEnv ce1 64 64) ((out.push eid).getD k nullHandle) E := by
            intro k hk hne; rw [Array.size_push] at hk
            by_cases hlt : k < out.size
            · rw [array_getD_push_lt out eid nullHandle hlt] at hne ⊢
              obtain ⟨E, hE0⟩ := hout k hlt hne
              exact ⟨E, exprDenotes_of_lvlsExprsExt h1.1 hE0⟩
            · have hkEq : k = out.size := by omega
              subst hkEq; rw [array_getD_push_eq]; exact ⟨Enew, hEnew⟩
          have h2 := materializeDagToEnvLoop_spec bs ix dag refCids natBlobRanks strBlobRanks univIds marks
            rem (i + 1) (out.push eid) h1.2.1 huniv1 hout1
          rcases hR : materializeDagToEnvLoop bs ix dag refCids natBlobRanks strBlobRanks univIds marks
              rem (i + 1) ce1 (out.push eid) with ⟨ok2, ce2, out2⟩
          rw [hR] at h2; dsimp only at h2 ⊢
          exact ⟨h1.1.trans h2.1, h2.2.1, h2.2.2⟩

/-! ## Section 3: Phase-A Exact-Syntax `internIxeLvlToEnv` & `internIxeHExprToEnv` -/

theorem internIxeLvlToEnv_spec (numLvls : Nat) :
    ∀ (L : Level) {ce : ConIxEnv},
      EnvSoAInv ce →
      let (el', id) := internIxeLvlToEnv ce.levels numLvls L
      let ce' := { ce with levels := el' }
      EnvLvlsExprsExt ce ce' ∧ EnvSoAInv ce' ∧
      (isSentinel32 id = false →
        LvlDenotes (ConIxArena.ofEnv ce' 64 64) id L ∧
        L.allParamsDefined (List.range numLvls) = true)
  | .zero, ce, hce => by
    unfold internIxeLvlToEnv; dsimp only
    refine ⟨EnvLvlsExprsExt.refl ce, hce, fun _ => ⟨?_, rfl⟩⟩
    exact .zero ((ofEnv_liveLvl_iff 64 64 0).mpr ⟨by decide, hce.wf.1⟩)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp; exact hce.wf.2.2.2.1)
  | .succ u, ce, hce => by
    unfold internIxeLvlToEnv
    have h1 := internIxeLvlToEnv_spec numLvls u hce
    rcases hR1 : internIxeLvlToEnv ce.levels numLvls u with ⟨el1, uid⟩
    rw [hR1] at h1; dsimp only at h1 ⊢
    cases hs : isSentinel32 uid with
    | true => simp only [↓reduceIte]; exact ⟨h1.1, h1.2.1, fun hc => by rw [hs] at hc; exact Bool.noConfusion hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hu, huDef⟩ := h1.2.2 hs
      have h2 := EnvLevelSoA.mkSucc_spec h1.2.1 hu
      rcases hR2 : el1.mkSucc uid with ⟨el2, id⟩
      rw [hR2] at h2; dsimp only at h2 ⊢
      exact ⟨h1.1.trans ⟨h2.1, rfl, rfl, rfl, rfl, rfl, rfl⟩, h2.2.1,
             fun hns => ⟨h2.2.2 hns, by simpa [Level.allParamsDefined] using huDef⟩⟩
  | .max u v, ce, hce => by
    unfold internIxeLvlToEnv
    have h1 := internIxeLvlToEnv_spec numLvls u hce
    rcases hR1 : internIxeLvlToEnv ce.levels numLvls u with ⟨el1, uid⟩
    rw [hR1] at h1; dsimp only at h1 ⊢
    cases hs1 : isSentinel32 uid with
    | true => simp only [↓reduceIte]; exact ⟨h1.1, h1.2.1, fun hc => by rw [hs1] at hc; exact Bool.noConfusion hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hu, huDef⟩ := h1.2.2 hs1
      have h2 := internIxeLvlToEnv_spec numLvls v h1.2.1
      rcases hR2 : internIxeLvlToEnv el1 numLvls v with ⟨el2, vid⟩
      rw [hR2] at h2; dsimp only at h2 ⊢
      cases hs2 : isSentinel32 vid with
      | true => simp only [↓reduceIte]; exact ⟨h1.1.trans h2.1, h2.2.1, fun hc => by rw [hs2] at hc; exact Bool.noConfusion hc⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hv, hvDef⟩ := h2.2.2 hs2
        have h3 := mkEnvMaxExact_spec h2.2.1 (lvlDenotes_of_lvlsExprsExt h2.1 hu) hv
        unfold mkEnvMaxExactIxe; dsimp only at h3 ⊢
        rcases hR3 : el2.internRaw ltagMax uid vid
            (((el2.flagsAt uid.toNat ||| el2.flagsAt vid.toNat) &&& (lflagHasParam ||| lflagNeverZero)) |||
             ((el2.flagsAt uid.toNat &&& el2.flagsAt vid.toNat) &&& lflagAlwaysZero)) with ⟨el3, id⟩
        rw [hR3] at h3; dsimp only at h3 ⊢
        exact ⟨(h1.1.trans h2.1).trans ⟨h3.1, rfl, rfl, rfl, rfl, rfl, rfl⟩, h3.2.1,
               fun hns => ⟨h3.2.2 hns, by simp [Level.allParamsDefined, huDef, hvDef]⟩⟩
  | .imax u v, ce, hce => by
    unfold internIxeLvlToEnv
    have h1 := internIxeLvlToEnv_spec numLvls u hce
    rcases hR1 : internIxeLvlToEnv ce.levels numLvls u with ⟨el1, uid⟩
    rw [hR1] at h1; dsimp only at h1 ⊢
    cases hs1 : isSentinel32 uid with
    | true => simp only [↓reduceIte]; exact ⟨h1.1, h1.2.1, fun hc => by rw [hs1] at hc; exact Bool.noConfusion hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hu, huDef⟩ := h1.2.2 hs1
      have h2 := internIxeLvlToEnv_spec numLvls v h1.2.1
      rcases hR2 : internIxeLvlToEnv el1 numLvls v with ⟨el2, vid⟩
      rw [hR2] at h2; dsimp only at h2 ⊢
      cases hs2 : isSentinel32 vid with
      | true => simp only [↓reduceIte]; exact ⟨h1.1.trans h2.1, h2.2.1, fun hc => by rw [hs2] at hc; exact Bool.noConfusion hc⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hv, hvDef⟩ := h2.2.2 hs2
        have h3 := mkEnvIMaxExact_spec h2.2.1 (lvlDenotes_of_lvlsExprsExt h2.1 hu) hv
        unfold mkEnvIMaxExactIxe; dsimp only at h3 ⊢
        rcases hR3 : el2.internRaw ltagIMax uid vid
            (((el2.flagsAt uid.toNat ||| el2.flagsAt vid.toNat) &&& lflagHasParam) |||
             (el2.flagsAt vid.toNat &&& (lflagAlwaysZero ||| lflagNeverZero))) with ⟨el3, id⟩
        rw [hR3] at h3; dsimp only at h3 ⊢
        exact ⟨(h1.1.trans h2.1).trans ⟨h3.1, rfl, rfl, rfl, rfl, rfl, rfl⟩, h3.2.1,
               fun hns => ⟨h3.2.2 hns, by simp [Level.allParamsDefined, huDef, hvDef]⟩⟩
  | .param p, ce, hce => by
    unfold internIxeLvlToEnv
    cases hbd : (!Nat.blt p numLvls || Nat.ble 65536 p) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨EnvLvlsExprsExt.refl ce, hce, fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hltN, h65⟩ := Bool.or_eq_false_iff.mp hbd
      have hltN' : p < numLvls := nat_blt_true_lt (by cases h : Nat.blt p numLvls <;> simp_all)
      have h65' : p < 65536 := nat_ble_false_gt h65
      have hp := EnvLevelSoA.mkParam_spec hce (UInt32.ofNat p)
      rcases hP : ce.levels.mkParam (UInt32.ofNat p) with ⟨el1, id⟩
      rw [hP] at hp; dsimp only at hp ⊢
      refine ⟨⟨hp.1, rfl, rfl, rfl, rfl, rfl, rfl⟩, hp.2.1, fun hns => ?_⟩
      have hden := hp.2.2 hns
      rw [u32_ofNat_toNat_fs (Nat.lt_trans h65' (by decide))] at hden
      exact ⟨hden, list_contains_range_iff.mpr hltN'⟩

private theorem encodeIxePwCode_paramsDefined {numLvls : Nat} {pw : PropWhen}
    (hpw : pwCodeValid (encodeIxePwCode numLvls pw) = true) :
    pw.paramsDefined (List.range numLvls) = true := by
  have hvalidOv : pwCodeValid pwCodeOverflow = false := by decide
  unfold encodeIxePwCode at hpw
  cases htl : pw.toList? with
  | none =>
    have : pw = .never := by cases h0 : pw <;> simp_all [PropWhen.toList?_ifAllZero]
    rw [this]; exact PropWhen.paramsDefined_never _
  | some qs =>
    rw [htl] at hpw
    have hne : pw ≠ .never := fun h => by rw [h, PropWhen.toList?_never] at htl; cases htl
    have hpwEq : pw = PropWhen.ifAllZero qs := by
      have h1 : pw.toList = qs := by
        cases h0 : pw with
        | never => exact absurd h0 hne
        | ifAllZero ps =>
          rw [h0, PropWhen.toList?_ifAllZero] at htl
          rw [← Option.some.inj htl, PropWhen.toList_ifAllZero]
      rw [← h1, PropWhen.ifAllZero_toList hne]
    rcases qs with _ | ⟨p, _ | ⟨q, _ | _⟩⟩
    · rw [hpwEq, PropWhen.paramsDefined_ifAllZero]; rfl
    · dsimp only at hpw
      cases hb : (Nat.blt p numLvls && Nat.blt p 65536) with
      | false => simp only [hb, Bool.false_eq_true, ↓reduceIte, hvalidOv] at hpw
      | true =>
        rw [hpwEq, PropWhen.paramsDefined_ifAllZero]
        simp only [List.all_cons, List.all_nil, Bool.and_true]
        exact list_contains_range_iff.mpr (nat_blt_true_lt (Bool.and_eq_true_iff.mp hb).1)
    · dsimp only at hpw
      cases hb : (Nat.blt p numLvls && Nat.blt q numLvls && Nat.blt p 65536 && Nat.blt q 65536) with
      | false => simp only [hb, Bool.false_eq_true, ↓reduceIte, hvalidOv] at hpw
      | true =>
        have h12 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hb).1).1
        rw [hpwEq, PropWhen.paramsDefined_ifAllZero]
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        exact ⟨list_contains_range_iff.mpr (nat_blt_true_lt (Bool.and_eq_true_iff.mp h12).1),
               list_contains_range_iff.mpr (nat_blt_true_lt (Bool.and_eq_true_iff.mp h12).2)⟩
    · dsimp only at hpw; rw [hvalidOv] at hpw; exact Bool.noConfusion hpw

theorem internIxeHExprToEnvGo_spec (keyToCid : KeyTrie .anon ConstId) (numLvls : Nat) :
    ∀ (fuel : Nat) (e : HExpr .anon) {ce : ConIxEnv} (budget : Nat),
      EnvSoAInv ce →
      (∀ k c, keyToCid.find? k = some c → ce.keyOfCid c = k ∧ ¬ isConIxEmptyKey k) →
      let (ok, ce', id, _) := internIxeHExprToEnvGo keyToCid numLvls fuel e ce budget
      EnvLvlsExprsExt ce ce' ∧ EnvSoAInv ce' ∧
      (ok = true →
        isSentinel32 id = false ∧
        ExprDenotes (ConIxArena.ofEnv ce' 64 64) id e.toExpr ∧
        NoLetE e.toExpr ∧
        e.toExpr.hasFvar = false ∧
        e.toExpr.allLevelParamsDefined (List.range numLvls) = true ∧
        ExprNoEmptyKeys e.toExpr)
  | 0, _, ce, _, hce, _ => ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
  | fuel + 1, e, ce, budget, hce, hktc => by
    unfold internIxeHExprToEnvGo
    cases hb0 : Nat.beq budget 0 with
    | true => simp only [↓reduceIte]; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases e with
      | bvar _ _ i =>
        dsimp only
        cases hlt : Nat.blt i 0x100000000 with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hm := ConIxEnv.mkBVar_spec ce (UInt32.ofNat i) hce
          rcases hM : ce.mkBVar (UInt32.ofNat i) with ⟨e1, id⟩
          rw [hM] at hm; dsimp only at hm ⊢
          refine ⟨⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
                  hm.2.2.2.2.2.2.2.2.1, fun hok => ?_⟩
          have hns : isSentinel32 id = false := by cases h : isSentinel32 id <;> simp_all
          have hden := hm.2.2.2.2.2.2.2.2.2 hns
          rw [u32_ofNat_toNat_fs (nat_blt_true_lt hlt)] at hden
          exact ⟨hns, hden, trivial, rfl, rfl, trivial⟩
      | fvar _ _ _ _ => dsimp only; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
      | sort _ _ u =>
        rcases ce with ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩
        dsimp only
        have h1 := internIxeLvlToEnv_spec numLvls u (ce := ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩) hce
        rcases hL1 : internIxeLvlToEnv levels numLvls u with ⟨l1, uid⟩
        rw [hL1] at h1; dsimp only at h1 ⊢
        cases hs : isSentinel32 uid with
        | true => simp only [↓reduceIte]; exact ⟨h1.1, h1.2.1, fun h => Bool.noConfusion h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hu, huDef⟩ := h1.2.2 hs
          have hm := ConIxEnv.mkSort_spec ⟨l1, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ uid h1.2.1 hu
          rcases hM : ConIxEnv.mkSort ⟨l1, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ uid with ⟨e1, id⟩
          rw [hM] at hm; dsimp only at hm ⊢
          refine ⟨h1.1.trans ⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
                  hm.2.2.2.2.2.2.2.2.1, fun hok => ?_⟩
          have hns : isSentinel32 id = false := by cases h : isSentinel32 id <;> simp_all
          exact ⟨hns, hm.2.2.2.2.2.2.2.2.2 hns, trivial, rfl, huDef, trivial⟩
      | const _ _ k us =>
        dsimp only
        cases hfk : keyToCid.find? k with
        | none => exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
        | some cid =>
          dsimp only
          have ⟨hkEq, hkNE⟩ := hktc k cid hfk
          rcases ce with ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩
          dsimp only at hkEq ⊢
          have hgu : ∀ (vs : List Level) (el0 : EnvLevelSoA) (acc : Array LevelId) (Ls0 : List Level),
              EnvSoAInv ⟨el0, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ →
              Ls0.length = acc.size →
              (∀ (i : Nat) (hi : i < Ls0.length),
                LvlDenotes (ConIxArena.ofEnv ⟨el0, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ 64 64)
                  (acc.getD i 0) Ls0[i]) →
              let (okU, el', out) := internIxeHExprToEnvGo.gatherUs numLvls vs el0 acc
              EnvLvlsExprsExt ⟨el0, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩
                              ⟨el', exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ ∧
              EnvSoAInv ⟨el', exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ ∧
              (okU = true →
                (Ls0 ++ vs).length = out.size ∧
                (∀ (i : Nat) (hi : i < (Ls0 ++ vs).length),
                  LvlDenotes (ConIxArena.ofEnv ⟨el', exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ 64 64)
                    (out.getD i 0) (Ls0 ++ vs)[i]) ∧
                vs.all (Level.allParamsDefined (List.range numLvls)) = true) := by
            intro vs; induction vs with
            | nil =>
              intro el0 acc Ls0 hce0 hlen0 hden0
              refine ⟨EnvLvlsExprsExt.refl _, hce0, fun _ => ⟨by simpa using hlen0, ?_, rfl⟩⟩
              intro i hi; simp only [List.append_nil] at hi ⊢; exact hden0 i hi
            | cons u rest ih =>
              intro el0 acc Ls0 hce0 hlen0 hden0
              unfold internIxeHExprToEnvGo.gatherUs
              have h1 := internIxeLvlToEnv_spec numLvls u (ce := ⟨el0, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩) hce0
              rcases hR1 : internIxeLvlToEnv el0 numLvls u with ⟨el1, uid⟩
              rw [hR1] at h1; dsimp only at h1 ⊢
              cases hs : isSentinel32 uid with
              | true => simp only [↓reduceIte]; exact ⟨h1.1, h1.2.1, fun hc => Bool.noConfusion hc⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                obtain ⟨hu, huDef⟩ := h1.2.2 hs
                have hlen1 : (Ls0 ++ [u]).length = (acc.push uid).size := by simp [hlen0]
                have hden1 : ∀ (i : Nat) (hi : i < (Ls0 ++ [u]).length),
                    LvlDenotes (ConIxArena.ofEnv ⟨el1, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ 64 64)
                      ((acc.push uid).getD i 0) (Ls0 ++ [u])[i] := by
                  intro i hi; simp only [List.length_append, List.length_singleton] at hi
                  by_cases hlt : i < Ls0.length
                  · rw [array_getD_push_lt acc uid 0 (hlen0 ▸ hlt), List.getElem_append_left hlt]
                    exact lvlDenotes_of_lvlsExprsExt h1.1 (hden0 i hlt)
                  · have hiEq : i = Ls0.length := by omega
                    subst i
                    rw [List.getElem_append_right (Nat.le_refl _)]
                    have harg : (acc.push uid).getD Ls0.length 0 = uid := by rw [hlen0]; exact array_getD_push_eq acc uid 0
                    rw [harg]; simpa using hu
                have h2 := ih el1 (acc.push uid) (Ls0 ++ [u]) h1.2.1 hlen1 hden1
                rcases hR2 : internIxeHExprToEnvGo.gatherUs numLvls rest el1 (acc.push uid) with ⟨ok2, el2, out⟩
                rw [hR2] at h2; dsimp only at h2 ⊢
                refine ⟨h1.1.trans h2.1, h2.2.1, fun hok => ?_⟩
                obtain ⟨hl2, hd2, hdf2⟩ := h2.2.2 hok
                have hAssoc : Ls0 ++ (u :: rest) = (Ls0 ++ [u]) ++ rest := by simp [List.append_assoc]
                refine ⟨hAssoc ▸ hl2, fun i hi => ?_, by simp [huDef, hdf2]⟩
                have hget : (Ls0 ++ u :: rest)[i] = ((Ls0 ++ [u]) ++ rest)[i]'(hAssoc ▸ hi) := by
                  simp only [hAssoc]
                rw [hget]; exact hd2 i (hAssoc ▸ hi)
          have hg := hgu us levels (emptyU32 us.length) [] hce (by simp [emptyU32]) (fun _ hi => by simp at hi)
          rcases hG : internIxeHExprToEnvGo.gatherUs numLvls us levels (emptyU32 us.length) with ⟨okU, l1, uIds⟩
          rw [hG] at hg; dsimp only at hg ⊢
          cases okU with
          | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨hg.1, hg.2.1, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hlenU, hdenU, hdefU⟩ := hg.2.2 rfl
            simp only [List.nil_append] at hlenU hdenU
            have hm := ConIxEnv.mkConst_spec ⟨l1, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩
              cid uIds hg.2.1 hlenU hdenU
            rcases hM : ConIxEnv.mkConst ⟨l1, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ cid uIds with ⟨e1, id⟩
            rw [hM] at hm; dsimp only at hm ⊢
            refine ⟨hg.1.trans ⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
                    hm.2.2.2.2.2.2.2.2.1, fun hok => ?_⟩
            have hns : isSentinel32 id = false := by cases h : isSentinel32 id <;> simp_all
            have hden := hm.2.2.2.2.2.2.2.2.2 hns
            rw [(hg.1.keyOfCid_eq cid).trans hkEq] at hden
            exact ⟨hns, hden, trivial, rfl, hdefU, hkNE⟩
      | app _ _ f a =>
        dsimp only
        have h1 := internIxeHExprToEnvGo_spec keyToCid numLvls fuel f (budget - 1) hce hktc
        rcases hR1 : internIxeHExprToEnvGo keyToCid numLvls fuel f ce (budget - 1) with ⟨ok1, e1, fid, b1⟩
        rw [hR1] at h1; dsimp only at h1 ⊢
        cases ok1 with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨h1.1, h1.2.1, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨_, hfd, hfnl, hffv, hflp, hfne⟩ := h1.2.2 rfl
          have hktc1 : ∀ k c, keyToCid.find? k = some c → e1.keyOfCid c = k ∧ ¬ isConIxEmptyKey k :=
            fun k c hf => ⟨(h1.1.keyOfCid_eq c).trans (hktc k c hf).1, (hktc k c hf).2⟩
          have h2 := internIxeHExprToEnvGo_spec keyToCid numLvls fuel a b1 h1.2.1 hktc1
          rcases hR2 : internIxeHExprToEnvGo keyToCid numLvls fuel a e1 b1 with ⟨ok2, e2, aid, b2⟩
          rw [hR2] at h2; dsimp only at h2 ⊢
          cases ok2 with
          | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨h1.1.trans h2.1, h2.2.1, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨_, had, hanl, hafv, halp, hane⟩ := h2.2.2 rfl
            have hm := ConIxEnv.mkApp_spec e2 fid aid h2.2.1 (exprDenotes_of_lvlsExprsExt h2.1 hfd) had
            rcases hM : e2.mkApp fid aid with ⟨e3, id⟩
            rw [hM] at hm; dsimp only at hm ⊢
            refine ⟨(h1.1.trans h2.1).trans ⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
                    hm.2.2.2.2.2.2.2.2.1, fun hok => ?_⟩
            have hns : isSentinel32 id = false := by cases h : isSentinel32 id <;> simp_all
            exact ⟨hns, hm.2.2.2.2.2.2.2.2.2 hns, ⟨hfnl, hanl⟩,
                   by simp [HExpr.toExpr, Expr.hasFvar, hffv, hafv],
                   by simp [HExpr.toExpr, Expr.allLevelParamsDefined, hflp, halp], ⟨hfne, hane⟩⟩
      | lam _ _ ty bd bm =>
        dsimp only
        cases hpw : pwCodeValid (encodeIxePwCode numLvls bm.pw) with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have h1 := internIxeHExprToEnvGo_spec keyToCid numLvls fuel ty (budget - 1) hce hktc
          rcases hR1 : internIxeHExprToEnvGo keyToCid numLvls fuel ty ce (budget - 1) with ⟨ok1, e1, tid, b1⟩
          rw [hR1] at h1; dsimp only at h1 ⊢
          cases ok1 with
          | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨h1.1, h1.2.1, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨_, htd, htnl, htfv, htlp, htne⟩ := h1.2.2 rfl
            have hktc1 : ∀ k c, keyToCid.find? k = some c → e1.keyOfCid c = k ∧ ¬ isConIxEmptyKey k :=
              fun k c hf => ⟨(h1.1.keyOfCid_eq c).trans (hktc k c hf).1, (hktc k c hf).2⟩
            have h2 := internIxeHExprToEnvGo_spec keyToCid numLvls fuel bd b1 h1.2.1 hktc1
            rcases hR2 : internIxeHExprToEnvGo keyToCid numLvls fuel bd e1 b1 with ⟨ok2, e2, bid, b2⟩
            rw [hR2] at h2; dsimp only at h2 ⊢
            cases ok2 with
            | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨h1.1.trans h2.1, h2.2.1, fun h => Bool.noConfusion h⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨_, hbd, hbnl, hbfv, hblp, hbne⟩ := h2.2.2 rfl
              have hm := ConIxEnv.mkLam_spec e2 tid bid (encodeIxePwCode numLvls bm.pw) h2.2.1 (exprDenotes_of_lvlsExprsExt h2.1 htd) hbd
              rcases hM : e2.mkLam tid bid (encodeIxePwCode numLvls bm.pw) with ⟨e3, id⟩
              rw [hM] at hm; dsimp only at hm ⊢
              refine ⟨(h1.1.trans h2.1).trans ⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
                      hm.2.2.2.2.2.2.2.2.1, fun hok => ?_⟩
              have hns : isSentinel32 id = false := by cases h : isSentinel32 id <;> simp_all
              have hden := hm.2.2.2.2.2.2.2.2.2 hns
              have hbmEq : ({ pw := bm.pw } : BinderMeta) = bm := by
                cases bm; congr; exact Subsingleton.elim _ _
              rw [encodeIxePwCode_decode hpw, hbmEq] at hden
              exact ⟨hns, hden, ⟨htnl, hbnl⟩,
                     by simp [HExpr.toExpr, Expr.hasFvar, htfv, hbfv],
                     by simp [HExpr.toExpr, Expr.allLevelParamsDefined, htlp, hblp, encodeIxePwCode_paramsDefined hpw],
                     ⟨htne, hbne⟩⟩
      | forallE _ _ ty bd bm =>
        dsimp only
        cases hpw : pwCodeValid (encodeIxePwCode numLvls bm.pw) with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have h1 := internIxeHExprToEnvGo_spec keyToCid numLvls fuel ty (budget - 1) hce hktc
          rcases hR1 : internIxeHExprToEnvGo keyToCid numLvls fuel ty ce (budget - 1) with ⟨ok1, e1, tid, b1⟩
          rw [hR1] at h1; dsimp only at h1 ⊢
          cases ok1 with
          | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨h1.1, h1.2.1, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨_, htd, htnl, htfv, htlp, htne⟩ := h1.2.2 rfl
            have hktc1 : ∀ k c, keyToCid.find? k = some c → e1.keyOfCid c = k ∧ ¬ isConIxEmptyKey k :=
              fun k c hf => ⟨(h1.1.keyOfCid_eq c).trans (hktc k c hf).1, (hktc k c hf).2⟩
            have h2 := internIxeHExprToEnvGo_spec keyToCid numLvls fuel bd b1 h1.2.1 hktc1
            rcases hR2 : internIxeHExprToEnvGo keyToCid numLvls fuel bd e1 b1 with ⟨ok2, e2, bid, b2⟩
            rw [hR2] at h2; dsimp only at h2 ⊢
            cases ok2 with
            | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨h1.1.trans h2.1, h2.2.1, fun h => Bool.noConfusion h⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨_, hbd, hbnl, hbfv, hblp, hbne⟩ := h2.2.2 rfl
              have hm := ConIxEnv.mkForallE_spec e2 tid bid (encodeIxePwCode numLvls bm.pw) h2.2.1 (exprDenotes_of_lvlsExprsExt h2.1 htd) hbd
              rcases hM : e2.mkForallE tid bid (encodeIxePwCode numLvls bm.pw) with ⟨e3, id⟩
              rw [hM] at hm; dsimp only at hm ⊢
              refine ⟨(h1.1.trans h2.1).trans ⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
                      hm.2.2.2.2.2.2.2.2.1, fun hok => ?_⟩
              have hns : isSentinel32 id = false := by cases h : isSentinel32 id <;> simp_all
              have hden := hm.2.2.2.2.2.2.2.2.2 hns
              have hbmEq : ({ pw := bm.pw } : BinderMeta) = bm := by
                cases bm; congr; exact Subsingleton.elim _ _
              rw [encodeIxePwCode_decode hpw, hbmEq] at hden
              exact ⟨hns, hden, ⟨htnl, hbnl⟩,
                     by simp [HExpr.toExpr, Expr.hasFvar, htfv, hbfv],
                     by simp [HExpr.toExpr, Expr.allLevelParamsDefined, htlp, hblp, encodeIxePwCode_paramsDefined hpw],
                     ⟨htne, hbne⟩⟩
      | letE _ _ _ _ _ _ => dsimp only; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
      | lit _ _ l =>
        cases l with
        | natVal n =>
          dsimp only
          have hm := ConIxEnv.mkNatLit_spec ce n hce
          rcases hM : ce.mkNatLit n with ⟨e1, id⟩
          rw [hM] at hm; dsimp only at hm ⊢
          refine ⟨⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
                  hm.2.2.2.2.2.2.2.2.1, fun hok => ?_⟩
          have hns : isSentinel32 id = false := by cases h : isSentinel32 id <;> simp_all
          exact ⟨hns, hm.2.2.2.2.2.2.2.2.2 hns, trivial, rfl, rfl, trivial⟩
        | strVal s =>
          dsimp only
          cases hlt : Nat.blt s.toUTF8.data.size 0x100000000 with
          | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hm := ConIxEnv.mkStrLit_spec ce s.toUTF8.data hce
            rcases hM : ce.mkStrLit s.toUTF8.data with ⟨e1, id⟩
            rw [hM] at hm; dsimp only at hm ⊢
            refine ⟨⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
                    hm.2.2.2.2.2.2.2.2.1, fun hok => ?_⟩
            have hns : isSentinel32 id = false := by cases h : isSentinel32 id <;> simp_all
            obtain ⟨hden, hrt⟩ := hm.2.2.2.2.2.2.2.2.2 hns
            rw [hrt s rfl] at hden
            exact ⟨hns, hden, trivial, rfl, rfl, trivial⟩
      | proj _ _ sn i sub =>
        dsimp only
        cases hlt : Nat.blt i 0x100000000 with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hfk : keyToCid.find? sn with
          | none => exact ⟨EnvLvlsExprsExt.refl ce, hce, fun h => Bool.noConfusion h⟩
          | some scid =>
            have ⟨hkEq, hkNE⟩ := hktc sn scid hfk
            have h1 := internIxeHExprToEnvGo_spec keyToCid numLvls fuel sub (budget - 1) hce hktc
            rcases hR1 : internIxeHExprToEnvGo keyToCid numLvls fuel sub ce (budget - 1) with ⟨ok1, e1, sid, b1⟩
            rw [hR1] at h1; dsimp only at h1 ⊢
            cases ok1 with
            | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨h1.1, h1.2.1, fun h => Bool.noConfusion h⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨_, hsd, hsnl, hsfv, hslp, hsne⟩ := h1.2.2 rfl
              have hm := ConIxEnv.mkProj_spec e1 scid (UInt32.ofNat i) sid h1.2.1 hsd
              rcases hM : e1.mkProj scid (UInt32.ofNat i) sid with ⟨e2, id⟩
              rw [hM] at hm; dsimp only at hm ⊢
              refine ⟨h1.1.trans ⟨hm.2.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩,
                      hm.2.2.2.2.2.2.2.2.1, fun hok => ?_⟩
              have hns : isSentinel32 id = false := by cases h : isSentinel32 id <;> simp_all
              have hden := hm.2.2.2.2.2.2.2.2.2 hns
              rw [(h1.1.keyOfCid_eq scid).trans hkEq, u32_ofNat_toNat_fs (nat_blt_true_lt hlt)] at hden
              exact ⟨hns, hden, hsnl, hsfv, hslp, ⟨hkNE, hsne⟩⟩

theorem internIxeHExprToEnv_spec (keyToCid : KeyTrie .anon ConstId) (numLvls fuel : Nat)
    (e : HExpr .anon) {ce : ConIxEnv}
    (hce : EnvSoAInv ce)
    (hktc : ∀ k c, keyToCid.find? k = some c → ce.keyOfCid c = k ∧ ¬ isConIxEmptyKey k) :
    let (ok, ce', id) := internIxeHExprToEnv keyToCid numLvls fuel e ce
    EnvLvlsExprsExt ce ce' ∧ EnvSoAInv ce' ∧
    (ok = true →
      isSentinel32 id = false ∧
      ExprDenotes (ConIxArena.ofEnv ce' 64 64) id e.toExpr ∧
      NoLetE e.toExpr ∧
      e.toExpr.hasFvar = false ∧
      e.toExpr.allLevelParamsDefined (List.range numLvls) = true ∧
      ExprNoEmptyKeys e.toExpr) :=
  internIxeHExprToEnvGo_spec keyToCid numLvls fuel e 32768 hce hktc

/-! ## Section 4: Phase-B Lazy Proof Scratch Decoder (`decodeIxeV6TaskProofToScratch`) -/

private theorem mkLvlMaxCore_params_spec (ps : List LevelParam) :
    ∀ (fuel : Nat) (a : ConIxArena) (u v epoch : UInt32) {Lu Lv : Level},
      ArenaInv a → LvlDenotes a u Lu → LvlDenotes a v Lv →
      Lu.allParamsDefined ps = true → Lv.allParamsDefined ps = true →
      let (a', r) := ConIxArena.mkLvlMaxCore fuel a u v epoch
      isSentinel32 r = false →
      ArenaExt a a' ∧ ArenaInv a' ∧
      ∃ Lr, LvlDenotes a' r Lr ∧ Lr.allParamsDefined ps = true
  | 0, a, u, v, epoch, Lu, Lv, hi, hu, hv, huD, hvD => by
    intro hns
    have hsp := mkLvlMaxCore_spec 0 a u v epoch hi.lvlInv hu hv hns
    obtain ⟨hext, hexpr, hlInv, _, _, _⟩ := hsp
    have hi' : ArenaInv (ConIxArena.mkLvlMaxCore 0 a u v epoch).1 :=
      arenaInv_of_same_exprCount hi hext hlInv (hexpr ▸ hi.sizesOk) (congrArg ScratchExprSoA.exprCount hexpr)
    have hraw := mkLvlRaw_spec a ltagMax u v
      (((a.lvlFlags u ||| a.lvlFlags v) &&& (lflagHasParam ||| lflagNeverZero)) |||
       ((a.lvlFlags u &&& a.lvlFlags v) &&& lflagAlwaysZero)) epoch hi.lvlInv hns
    obtain ⟨_, _, _, hlive, htg, ha0, ha1, _⟩ := hraw
    have hden : LvlDenotes (ConIxArena.mkLvlMaxCore 0 a u v epoch).1
        (ConIxArena.mkLvlMaxCore 0 a u v epoch).2 (.max Lu Lv) :=
      .max hlive (htg.trans (by decide)) ha0 ha1 (hu.mono hext) (hv.mono hext)
    exact ⟨hext, hi', .max Lu Lv, hden, by simp [Level.allParamsDefined, huD, hvD]⟩
  | fuel + 1, a, u, v, epoch, Lu, Lv, hi, hu, hv, huD, hvD => by
    unfold ConIxArena.mkLvlMaxCore
    cases h1 : (u == v) with
    | true => simp only [↓reduceIte]; intro _; exact ⟨ArenaExt.refl a, hi, Lu, hu, huD⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : a.lvlIsAlwaysZero u with
      | true => simp only [↓reduceIte]; intro _; exact ⟨ArenaExt.refl a, hi, Lv, hv, hvD⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases h3 : a.lvlIsAlwaysZero v with
        | true => simp only [↓reduceIte]; intro _; exact ⟨ArenaExt.refl a, hi, Lu, hu, huD⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h4 : (a.lvlTag u == ltagSucc && a.lvlTag v == ltagSucc) with
          | true =>
            simp only [↓reduceIte]
            obtain ⟨htU, htV⟩ := Bool.and_eq_true_iff.mp h4
            have htU' := (beqU32_eq_true _ _).mp htU
            have htV' := (beqU32_eq_true _ _).mp htV
            cases hu with
            | succ _ _ ha0U hu0 =>
              cases hv with
              | succ _ _ ha0V hv0 =>
                rw [ha0U, ha0V]
                have hrec := mkLvlMaxCore_params_spec ps fuel a _ _ epoch hi hu0 hv0 huD hvD
                rcases hR : ConIxArena.mkLvlMaxCore fuel a _ _ epoch with ⟨a1, m⟩
                rw [hR] at hrec; dsimp only at hrec ⊢
                cases hsm : isSentinel32 m with
                | true => simp only [↓reduceIte]; intro hc; simp [hsm] at hc
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨hext1, hi1, Lm, hLm, hLmD⟩ := hrec hsm
                  intro hns
                  have hsu := mkLvlSucc_spec a1 m epoch hi1.lvlInv hLm hns
                  obtain ⟨hext2, hexpr2, hlInv2, hden2⟩ := hsu
                  have hi2 : ArenaInv (a1.mkLvlSucc m epoch).1 :=
                    arenaInv_of_same_exprCount hi1 hext2 hlInv2 (hexpr2 ▸ hi1.sizesOk) (congrArg ScratchExprSoA.exprCount hexpr2)
                  exact ⟨hext1.trans hext2, hi2, .succ Lm, hden2, by simpa [Level.allParamsDefined] using hLmD⟩
              | zero _ h | max _ h _ _ _ _ | imax _ h _ _ _ _ | param _ h _ =>
                rw [h] at htV'; exact absurd htV' (by decide)
            | zero _ h | max _ h _ _ _ _ | imax _ h _ _ _ _ | param _ h _ =>
              rw [h] at htU'; exact absurd htU' (by decide)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            intro hns
            have hsp := mkLvlMaxCore_spec (fuel + 1) a u v epoch hi.lvlInv hu hv
            unfold ConIxArena.mkLvlMaxCore at hsp
            simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte] at hsp
            obtain ⟨hext, hexpr, hlInv, _, _, _⟩ := hsp hns
            have hi' : ArenaInv (a.mkLvlRaw ltagMax u v ((a.lvlFlags u ||| a.lvlFlags v) &&& (lflagHasParam ||| lflagNeverZero)) epoch).1 :=
              arenaInv_of_same_exprCount hi hext hlInv (hexpr ▸ hi.sizesOk) (congrArg ScratchExprSoA.exprCount hexpr)
            have hraw := mkLvlRaw_spec a ltagMax u v ((a.lvlFlags u ||| a.lvlFlags v) &&& (lflagHasParam ||| lflagNeverZero)) epoch hi.lvlInv hns
            obtain ⟨_, _, _, hlive, htg, ha0, ha1, _⟩ := hraw
            exact ⟨hext, hi', .max Lu Lv, .max hlive (htg.trans (by decide)) ha0 ha1 (hu.mono hext) (hv.mono hext),
                   by simp [Level.allParamsDefined, huD, hvD]⟩

private theorem mkLvlIMax_params_spec (ps : List LevelParam)
    (a : ConIxArena) (u v epoch : UInt32) {Lu Lv : Level}
    (hi : ArenaInv a) (hu : LvlDenotes a u Lu) (hv : LvlDenotes a v Lv)
    (huD : Lu.allParamsDefined ps = true) (hvD : Lv.allParamsDefined ps = true) :
    let (a', r) := a.mkLvlIMax u v epoch
    isSentinel32 r = false →
    ArenaExt a a' ∧ ArenaInv a' ∧
    ∃ Lr, LvlDenotes a' r Lr ∧ Lr.allParamsDefined ps = true := by
  unfold ConIxArena.mkLvlIMax
  cases h1 : a.lvlIsAlwaysZero v with
  | true => simp only [↓reduceIte]; intro _; exact ⟨ArenaExt.refl a, hi, .zero, hi.lvlInv.zero_denotes, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h2 : a.lvlIsNeverZero v with
    | true => simp only [↓reduceIte]; exact mkLvlMaxCore_params_spec ps 64 a u v epoch hi hu hv huD hvD
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h3 : a.lvlIsAlwaysZero u with
      | true => simp only [↓reduceIte]; intro _; exact ⟨ArenaExt.refl a, hi, Lv, hv, hvD⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases h4 : (a.lvlTag u == ltagSucc && a.lvlIsAlwaysZero (a.lvlArg0 u)) with
        | true => simp only [↓reduceIte]; intro _; exact ⟨ArenaExt.refl a, hi, Lv, hv, hvD⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h5 : (u == v) with
          | true => simp only [↓reduceIte]; intro _; exact ⟨ArenaExt.refl a, hi, Lu, hu, huD⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            intro hns
            have hsp := mkLvlIMax_spec a u v epoch hi.lvlInv hu hv
            unfold ConIxArena.mkLvlIMax at hsp
            simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte] at hsp
            obtain ⟨hext, hexpr, hlInv, _, _, _⟩ := hsp hns
            have hi' := arenaInv_of_same_exprCount hi hext hlInv (hexpr ▸ hi.sizesOk) (congrArg ScratchExprSoA.exprCount hexpr)
            have hraw := mkLvlRaw_spec a ltagIMax u v ((a.lvlFlags u ||| a.lvlFlags v) &&& lflagHasParam) epoch hi.lvlInv hns
            obtain ⟨_, _, _, hlive, htg, ha0, ha1, _⟩ := hraw
            exact ⟨hext, hi', .imax Lu Lv, .imax hlive (htg.trans (by decide)) ha0 ha1 (hu.mono hext) (hv.mono hext),
                   by simp [Level.allParamsDefined, huD, hvD]⟩

theorem applyScratchSuccLoop_spec (epoch : UInt32) {numLvls : Nat} :
    ∀ (n : Nat) {a : ConIxArena} {u : LevelId} {L : Level},
      ArenaInv a → LvlDenotes a u L →
      L.allParamsDefined (List.range numLvls) = true →
      let (a', r) := applyScratchSuccLoop epoch n a u
      isSentinel32 r = false →
      ArenaExt a a' ∧ ArenaInv a' ∧
      ∃ L', LvlDenotes a' r L' ∧ L'.allParamsDefined (List.range numLvls) = true
  | 0, a, _, L, hi, hu, hdef => fun _ => ⟨ArenaExt.refl a, hi, L, hu, hdef⟩
  | n + 1, a, u, L, hi, hu, hdef => by
    unfold applyScratchSuccLoop
    have h1 := mkLvlSucc_spec a u epoch hi.lvlInv hu
    rcases hR1 : a.mkLvlSucc u epoch with ⟨a1, su⟩
    rw [hR1] at h1; dsimp only at h1 ⊢
    cases hs : isSentinel32 su with
    | true => simp only [↓reduceIte]; intro hc; simp [hs] at hc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hext1, hexpr1, hlInv1, hden1⟩ := h1 hs
      have hi1 : ArenaInv a1 := arenaInv_of_same_exprCount hi hext1 hlInv1 (hexpr1 ▸ hi.sizesOk) (congrArg ScratchExprSoA.exprCount hexpr1)
      intro hns
      obtain ⟨hext2, hi2, L', hL', hL'D⟩ := applyScratchSuccLoop_spec epoch (numLvls := numLvls) n hi1 hden1
        (by simpa [Level.allParamsDefined] using hdef) hns
      exact ⟨hext1.trans hext2, hi2, L', hL', hL'D⟩

theorem readUnivToScratch_spec (bs : Array UInt8) (endPos numLvls : Nat) (epoch : UInt32) :
    ∀ (fuel pos : Nat) {a : ConIxArena},
      ArenaInv a →
      let (ok, _, a', u) := readUnivToScratch bs endPos numLvls epoch fuel pos a
      ok = true →
      ArenaExt a a' ∧ ArenaInv a' ∧
      ∃ L, LvlDenotes a' u L ∧ L.allParamsDefined (List.range numLvls) = true
  | 0, _, _, _ => fun h => Bool.noConfusion h
  | fuel + 1, pos, a, hi => by
    unfold readUnivToScratch; dsimp only
    cases hr : (bsReadTagN2 bs endPos pos).ok with
    | false => simp only [Bool.not_false, ↓reduceIte]; intro h; exact Bool.noConfusion h
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      let r := bsReadTagN2 bs endPos pos
      cases hf0 : (r.flag == (0 : UInt8)) with
      | true =>
        simp only [↓reduceIte]
        cases hv0 : Nat.beq r.val 0 with
        | true => simp only [↓reduceIte]; intro _; exact ⟨ArenaExt.refl a, hi, .zero, hi.lvlInv.zero_denotes, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hbig : Nat.blt 200 r.val with
          | true => simp only [↓reduceIte]; intro h; exact Bool.noConfusion h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hrec := readUnivToScratch_spec bs endPos numLvls epoch fuel r.pos hi
            rcases hR : readUnivToScratch bs endPos numLvls epoch fuel r.pos a with ⟨okB, p1, a1, base⟩
            rw [hR] at hrec; dsimp only at hrec ⊢
            cases okB with
            | false => simp only [Bool.not_false, ↓reduceIte]; intro h; exact Bool.noConfusion h
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hext1, hi1, Lb, hLb, hLbDef⟩ := hrec rfl
              have hsu := applyScratchSuccLoop_spec epoch (numLvls := numLvls) r.val hi1 hLb hLbDef
              rcases hS : applyScratchSuccLoop epoch r.val a1 base with ⟨a2, res⟩
              rw [hS] at hsu; dsimp only at hsu ⊢
              intro hok
              have hns : isSentinel32 res = false := by cases h : isSentinel32 res <;> simp_all
              obtain ⟨hext2, hi2, L', hL', hL'D⟩ := hsu hns
              exact ⟨hext1.trans hext2, hi2, L', hL', hL'D⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hf1 : (r.flag == (1 : UInt8)) with
        | true =>
          simp only [↓reduceIte]
          cases hv0 : Nat.beq r.val 0 with
          | false => simp only [Bool.not_false, ↓reduceIte]; intro h; exact Bool.noConfusion h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hA := readUnivToScratch_spec bs endPos numLvls epoch fuel r.pos hi
            rcases hRA : readUnivToScratch bs endPos numLvls epoch fuel r.pos a with ⟨okA, p1, a1, u⟩
            rw [hRA] at hA; dsimp only at hA ⊢
            cases okA with
            | false => simp only [Bool.not_false, ↓reduceIte]; intro h; exact Bool.noConfusion h
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hext1, hi1, Lu, hLu, hLuDef⟩ := hA rfl
              have hB := readUnivToScratch_spec bs endPos numLvls epoch fuel p1 hi1
              rcases hRB : readUnivToScratch bs endPos numLvls epoch fuel p1 a1 with ⟨okB, p2, a2, v⟩
              rw [hRB] at hB; dsimp only at hB ⊢
              cases okB with
              | false => simp only [Bool.not_false, ↓reduceIte]; intro h; exact Bool.noConfusion h
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨hext2, hi2, Lv, hLv, hLvDef⟩ := hB rfl
                intro hok
                unfold ConIxArena.mkLvlMax at hok ⊢
                have hns : isSentinel32 (ConIxArena.mkLvlMaxCore 64 a2 u v epoch).2 = false := by
                  cases h : isSentinel32 (ConIxArena.mkLvlMaxCore 64 a2 u v epoch).2 <;> simp_all
                obtain ⟨hext3, hi3, Lm, hLm, hLmD⟩ := mkLvlMaxCore_params_spec (List.range numLvls) 64 a2 u v epoch
                  hi2 (hLu.mono hext2) hLv hLuDef hLvDef hns
                exact ⟨(hext1.trans hext2).trans hext3, hi3, Lm, hLm, hLmD⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hf2 : (r.flag == (2 : UInt8)) with
          | true =>
            simp only [↓reduceIte]
            cases hv0 : Nat.beq r.val 0 with
            | false => simp only [Bool.not_false, ↓reduceIte]; intro h; exact Bool.noConfusion h
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hA := readUnivToScratch_spec bs endPos numLvls epoch fuel r.pos hi
              rcases hRA : readUnivToScratch bs endPos numLvls epoch fuel r.pos a with ⟨okA, p1, a1, u⟩
              rw [hRA] at hA; dsimp only at hA ⊢
              cases okA with
              | false => simp only [Bool.not_false, ↓reduceIte]; intro h; exact Bool.noConfusion h
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨hext1, hi1, Lu, hLu, hLuDef⟩ := hA rfl
                have hB := readUnivToScratch_spec bs endPos numLvls epoch fuel p1 hi1
                rcases hRB : readUnivToScratch bs endPos numLvls epoch fuel p1 a1 with ⟨okB, p2, a2, v⟩
                rw [hRB] at hB; dsimp only at hB ⊢
                cases okB with
                | false => simp only [Bool.not_false, ↓reduceIte]; intro h; exact Bool.noConfusion h
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨hext2, hi2, Lv, hLv, hLvDef⟩ := hB rfl
                  intro hok
                  have hns : isSentinel32 (a2.mkLvlIMax u v epoch).2 = false := by
                    cases h : isSentinel32 (a2.mkLvlIMax u v epoch).2 <;> simp_all
                  obtain ⟨hext3, hi3, Lm, hLm, hLmD⟩ := mkLvlIMax_params_spec (List.range numLvls) a2 u v epoch
                    hi2 (hLu.mono hext2) hLv hLuDef hLvDef hns
                  exact ⟨(hext1.trans hext2).trans hext3, hi3, Lm, hLm, hLmD⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hf3 : (r.flag == (3 : UInt8)) with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; intro h; exact False.elim h
            | true =>
              simp only [↓reduceIte]
              cases hbd : (Nat.ble 65536 r.val || !Nat.blt r.val numLvls) with
              | true => simp only [↓reduceIte]; intro h; exact Bool.noConfusion h
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                obtain ⟨h65, hltN⟩ := Bool.or_eq_false_iff.mp hbd
                have h65' : r.val < 65536 := nat_ble_false_gt h65
                have hltN' : r.val < numLvls := nat_blt_true_lt (by cases h : Nat.blt r.val numLvls <;> simp_all)
                have hp := mkLvlParam_spec a (UInt32.ofNat r.val) epoch hi.lvlInv
                rcases hP : a.mkLvlParam (UInt32.ofNat r.val) epoch with ⟨a1, res⟩
                rw [hP] at hp; dsimp only at hp ⊢
                intro hok
                have hns : isSentinel32 res = false := by cases h : isSentinel32 res <;> simp_all
                obtain ⟨hext1, hexpr1, hlInv1, hden1⟩ := hp hns
                have hi1 := arenaInv_of_same_exprCount hi hext1 hlInv1 (hexpr1 ▸ hi.sizesOk) (congrArg ScratchExprSoA.exprCount hexpr1)
                refine ⟨hext1, hi1, .param (UInt32.ofNat r.val).toNat, hden1, ?_⟩
                rw [u32_ofNat_toNat_fs (Nat.lt_trans h65' (by decide))]
                exact list_contains_range_iff.mpr hltN'

theorem readUnivsScratchLoop_spec (bs : Array UInt8) (endPos numLvls : Nat) (epoch : UInt32) :
    ∀ (rem pos : Nat) {a : ConIxArena} (acc : Array LevelId),
      ArenaInv a →
      (∀ i, i < acc.size → ∃ L, LvlDenotes a (acc.getD i 0) L ∧ L.allParamsDefined (List.range numLvls) = true) →
      let (ok, _, a', out) := readUnivsScratchLoop bs endPos numLvls epoch rem pos a acc
      ok = true →
      ArenaExt a a' ∧ ArenaInv a' ∧
      ∀ i, i < out.size → ∃ L, LvlDenotes a' (out.getD i 0) L ∧ L.allParamsDefined (List.range numLvls) = true
  | 0, _, a, acc, hi, hacc => fun _ => ⟨ArenaExt.refl a, hi, hacc⟩
  | rem + 1, pos, a, acc, hi, hacc => by
    unfold readUnivsScratchLoop
    have h1 := readUnivToScratch_spec bs endPos numLvls epoch 64 pos hi
    rcases hR : readUnivToScratch bs endPos numLvls epoch 64 pos a with ⟨ok, p1, a1, u⟩
    rw [hR] at h1; dsimp only at h1 ⊢
    cases hfail : (!ok || !arenaLvlDepthOk a1 200 u) with
    | true => simp only [↓reduceIte]; intro hc; exact Bool.noConfusion hc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hok : ok = true := by cases ok <;> simp_all
      obtain ⟨hext1, hi1, Lu, hLu, hLuDef⟩ := h1 hok
      have hacc1 : ∀ i, i < (acc.push u).size →
          ∃ L, LvlDenotes a1 ((acc.push u).getD i 0) L ∧ L.allParamsDefined (List.range numLvls) = true := by
        intro i hi; rw [Array.size_push] at hi
        by_cases hlt : i < acc.size
        · rw [array_getD_push_lt acc u 0 hlt]
          obtain ⟨L, hL, hLd⟩ := hacc i hlt
          exact ⟨L, hL.mono hext1, hLd⟩
        · have hiEq : i = acc.size := by omega
          subst hiEq; rw [array_getD_push_eq]; exact ⟨Lu, hLu, hLuDef⟩
      intro hok2
      obtain ⟨hext2, hi2, hout⟩ := readUnivsScratchLoop_spec bs endPos numLvls epoch rem p1 (acc.push u) hi1 hacc1 hok2
      exact ⟨hext1.trans hext2, hi2, hout⟩

private theorem pwCodeOfOne_lt_256 (p : UInt32) : (pwCodeOfOne p).toNat < 256 := by
  unfold pwCodeOfOne
  cases h : u32Lt p (128 : UInt32) with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; decide
  | true =>
    simp only [↓reduceIte]
    have hp : p.toNat < 128 := (u32Lt_eq_true _ _).mp h
    rw [u32_add_toNat_fs (by show 3 + p.toNat < 2 ^ 32; omega)]
    show 3 + p.toNat < 256; omega

private theorem pwCodeOfTwo_lt_256 (p q : UInt32) : (pwCodeOfTwo p q).toNat < 256 := by
  unfold pwCodeOfTwo
  cases heq : (p == q) with
  | true => simp only [↓reduceIte]; exact pwCodeOfOne_lt_256 p
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hlt : u32Lt (u32Max p q) (16 : UInt32) with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; decide
    | true =>
      simp only [↓reduceIte]
      have hmax : (u32Max p q).toNat < 16 := (u32Lt_eq_true _ _).mp hlt
      have hpne : p ≠ q := fun h => by subst h; rw [beq_self_u32_d] at heq; exact Bool.noConfusion heq
      have hminLt : (u32Min p q).toNat < (u32Max p q).toNat := by
        unfold u32Min u32Max
        cases hle : u32Le p q with
        | true =>
          have h := (u32Le_eq_true _ _).mp hle
          have hne' : p.toNat ≠ q.toNat := fun h0 => hpne (u32_eq_of_toNat_eq_fs h0)
          simp only [↓reduceIte]; omega
        | false =>
          have hgt : q.toNat < p.toNat := by
            by_cases h0 : q.toNat < p.toNat
            · exact h0
            · exfalso; rw [(u32Le_eq_true _ _).mpr (by omega)] at hle; exact Bool.noConfusion hle
          simp only [Bool.false_eq_true, ↓reduceIte]; exact hgt
      have ⟨henc, _⟩ := decodePair16_encodePair16 hminLt hmax
      rw [u32_add_toNat_fs (by show 131 + (encodePair16 _ _).toNat < 2 ^ 32; omega)]
      show 131 + (encodePair16 _ _).toNat < 256; omega

private theorem pwCodeInter_lt_256 {a b : UInt32} (ha : a.toNat < 256) (hb : b.toNat < 256) :
    (pwCodeInter a b).toNat < 256 := by
  unfold pwCodeInter
  split; decide
  split; exact hb
  split; exact ha
  split; exact ha
  split; decide
  dsimp only
  split; exact pwCodeOfTwo_lt_256 _ _
  split; · split; exact hb; decide
  split; · split; exact ha; decide
  decide

private theorem lvlZeronessPwCodeGo_lt_256 (a : ConIxArena) :
    ∀ (fuel : Nat) (u : LevelId), (a.lvlZeronessPwCodeGo fuel u).toNat < 256
  | 0, _ => by unfold ConIxArena.lvlZeronessPwCodeGo; decide
  | fuel + 1, u => by
    unfold ConIxArena.lvlZeronessPwCodeGo
    cases a.lvlIsAlwaysZero u with
    | true => simp only [↓reduceIte]; decide
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases a.lvlIsNeverZero u with
      | true => simp only [↓reduceIte]; decide
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases (a.lvlTag u == ltagParam) with
        | true => simp only [↓reduceIte]; exact pwCodeOfOne_lt_256 _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases (a.lvlTag u == ltagIMax) with
          | true => simp only [↓reduceIte]; exact lvlZeronessPwCodeGo_lt_256 a fuel _
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases (a.lvlTag u == ltagMax) with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; decide
            | true =>
              simp only [↓reduceIte]
              cases (a.lvlZeronessPwCodeGo fuel (a.lvlArg0 u) == pwCodeNever) with
              | true => simp only [↓reduceIte]; decide
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact pwCodeInter_lt_256 (lvlZeronessPwCodeGo_lt_256 a fuel _) (lvlZeronessPwCodeGo_lt_256 a fuel _)

private theorem exprPwCode_lt_256 (a : ConIxArena) (e : ExprId) : (a.exprPwCode e).toNat < 256 := by
  unfold ConIxArena.exprPwCode infoPwCode
  rw [UInt32.toNat_and, show (0xFF : UInt32).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem u32_and_0xff_of_lt_d {x : UInt32} (hx : x.toNat < 256) : (x &&& (0xFF : UInt32)) = x := by
  apply u32_eq_of_toNat_eq_fs
  rw [UInt32.toNat_and, show (0xFF : UInt32).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

private theorem decodePw_const_paramsDefined (n : Nat) :
    (decodePwCode8 pwCodeNever).paramsDefined (List.range n) = true ∧
    (decodePwCode8 pwCodeAlways).paramsDefined (List.range n) = true ∧
    (decodePwCode8 pwCodeUnknown).paramsDefined (List.range n) = true := by
  refine ⟨?_, ?_, ?_⟩
  · have h : decodePwCode8 pwCodeNever = .never := by
      unfold decodePwCode8; simp only [show (pwCodeNever == pwCodeNever) = true by decide, ↓reduceIte]
    rw [h]; exact PropWhen.paramsDefined_never _
  · have h : decodePwCode8 pwCodeAlways = .ifAllZero [] := by
      unfold decodePwCode8
      simp only [show (pwCodeAlways == pwCodeNever) = false by decide,
        show (pwCodeAlways == pwCodeAlways) = true by decide, Bool.false_eq_true, ↓reduceIte]
    rw [h, PropWhen.paramsDefined_ifAllZero]; rfl
  · have h : decodePwCode8 pwCodeUnknown = .never := by
      unfold decodePwCode8
      simp only [show (pwCodeUnknown == pwCodeNever) = false by decide,
        show (pwCodeUnknown == pwCodeAlways) = false by decide,
        show (u32Le pwCodeOneBase pwCodeUnknown && u32Lt pwCodeUnknown pwCodeTwoBase) = false by decide,
        show (u32Le pwCodeTwoBase pwCodeUnknown && u32Lt pwCodeUnknown 251) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
    rw [h]; exact PropWhen.paramsDefined_never _

private theorem exprPwCode_paramsDefined_of_denotes {a : ConIxArena} {e : ExprId} {E : Expr .anon} {n : Nat}
    (hd : ExprDenotes a e E) (hdef : E.allLevelParamsDefined (List.range n) = true)
    (ht : a.exprTag e = etagLam ∨ a.exprTag e = etagForallE) :
    (decodePwCode8 (a.exprPwCode e)).paramsDefined (List.range n) = true := by
  cases hd with
  | lam _ _ _ _ _ _ | forallE _ _ _ _ _ _ =>
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hdef; exact hdef.2
  | bvar _ h _ | fvar _ h _ _ _ | sort _ h _ _ | const0 _ h _ | const1 _ h _ _ _
  | const _ h _ _ _ _ _ | app _ h _ _ _ _ | letE _ h _ _ _ _ _ _ _ _ | natImm _ h _ _
  | natBig _ h _ _ | strLit _ h _ _ _ | proj _ h _ _ _ _ _ _ =>
    rw [h] at ht; rcases ht with hc | hc <;> exact absurd hc (by decide)

theorem inferSpineBinderPwScratch_spec (isLam : Bool) {a : ConIxArena}
    (dag : ParsedV6Dag) (sOff k numLvls : Nat) (nodeIds : Array ExprId)
    {domId bodyId : ExprId} {Dom Body : Expr .anon}
    (hi : ArenaInv a)
    (hnodes : ∀ m, m < nodeIds.size → nodeIds.getD m nullHandle ≠ nullHandle →
      ∃ E, ExprDenotes a (nodeIds.getD m nullHandle) E ∧ E.allLevelParamsDefined (List.range numLvls) = true)
    (hDom : ExprDenotes a domId Dom) (hDomDef : Dom.allLevelParamsDefined (List.range numLvls) = true)
    (hBody : ExprDenotes a bodyId Body) (hBodyDef : Body.allLevelParamsDefined (List.range numLvls) = true) :
    let pw := inferSpineBinderPwScratch isLam a dag sOff k nodeIds domId bodyId
    pw.toNat < 256 ∧ (decodePwCode8 pw).paramsDefined (List.range numLvls) = true := by
  have ⟨hNev, hAlw, hUnk⟩ := decodePw_const_paramsDefined numLvls
  have hDirect :
      let d := if isLam then inferScratchLamPwCode a domId bodyId else inferScratchBinderPwCode a domId bodyId
      d.toNat < 256 ∧ (decodePwCode8 d).paramsDefined (List.range numLvls) = true := by
    cases isLam with
    | true =>
      simp only [↓reduceIte]; unfold inferScratchLamPwCode; dsimp only
      cases ht : (a.exprTag bodyId == etagLam) with
      | true =>
        simp only [↓reduceIte]
        cases pwCodeValid (a.exprPwCode bodyId) with
        | true => simp only [↓reduceIte]; exact ⟨exprPwCode_lt_256 a bodyId, exprPwCode_paramsDefined_of_denotes hBody hBodyDef (Or.inl ((beqU32_eq_true _ _).mp ht))⟩
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by decide, hUnk⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases a.exprIsProofFast bodyId with
        | true => simp only [↓reduceIte]; exact ⟨by decide, hAlw⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases (a.exprTag bodyId == etagBVar && a.exprArg0 bodyId == (0 : UInt32)) with
          | true =>
            simp only [↓reduceIte]
            cases (a.exprTag domId == etagSort) with
            | true => simp only [↓reduceIte]; exact ⟨by decide, hNev⟩
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by decide, hUnk⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases (isNatTag (a.exprTag bodyId) || a.exprTag bodyId == etagStrLit || a.exprTag bodyId == etagSort) with
            | true => simp only [↓reduceIte]; exact ⟨by decide, hNev⟩
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by decide, hUnk⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; unfold inferScratchBinderPwCode; dsimp only
      cases ht1 : (a.exprTag bodyId == etagSort) with
      | true => simp only [↓reduceIte]; exact ⟨by decide, hNev⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases ht2 : (a.exprTag bodyId == etagForallE) with
        | true =>
          simp only [↓reduceIte]
          cases pwCodeValid (a.exprPwCode bodyId) with
          | true => simp only [↓reduceIte]; exact ⟨exprPwCode_lt_256 a bodyId, exprPwCode_paramsDefined_of_denotes hBody hBodyDef (Or.inr ((beqU32_eq_true _ _).mp ht2))⟩
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by decide, hUnk⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases ht3 : (a.exprTag bodyId == etagBVar && a.exprArg0 bodyId == (0 : UInt32) &&
              a.exprTag domId == etagSort) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by decide, hUnk⟩
          | true =>
            simp only [↓reduceIte]
            have hdomS : a.exprTag domId = etagSort := (beqU32_eq_true _ _).mp (Bool.and_eq_true_iff.mp ht3).2
            cases hDom with
            | sort _ _ ha0 hu =>
              have hlt := lvlZeronessPwCodeGo_lt_256 a 64 (a.exprArg0 domId)
              rw [ha0] at hlt ⊢
              unfold ConIxArena.lvlZeronessPwCode
              have hp := lvlZeronessPwCode_paramsDefined hi.lvlInv 64 hu hDomDef
              rw [u32_and_0xff_of_lt_d hlt] at hp
              exact ⟨hlt, hp⟩
            | bvar _ h _ | fvar _ h _ _ _ | const0 _ h _ | const1 _ h _ _ _ | const _ h _ _ _ _ _
            | app _ h _ _ _ _ | lam _ h _ _ _ _ | forallE _ h _ _ _ _ | letE _ h _ _ _ _ _ _ _ _
            | natImm _ h _ _ | natBig _ h _ _ | strLit _ h _ _ _ | proj _ h _ _ _ _ _ _ =>
              rw [h] at hdomS; exact absurd hdomS (by decide)
  unfold inferSpineBinderPwScratch; dsimp only
  cases pwCodeValid (if isLam = true then inferScratchLamPwCode a domId bodyId else inferScratchBinderPwCode a domId bodyId) with
  | true => simp only [↓reduceIte]; exact hDirect
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (!isLam && a.exprTag bodyId == etagBVar) with
    | true =>
      simp only [↓reduceIte]
      cases Nat.blt (a.exprArg0 bodyId).toNat k with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by decide, hUnk⟩
      | true =>
        simp only [↓reduceIte]
        let refDom := nodeIds.getD (dag.resolvedIds.getD (sOff + (k - 1 - (a.exprArg0 bodyId).toNat)) 0).toNat nullHandle
        cases hst : (a.exprTag refDom == etagSort) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by decide, hUnk⟩
        | true =>
          simp only [↓reduceIte]
          have htag := (beqU32_eq_true _ _).mp hst
          by_cases hne : refDom = nullHandle
          · exfalso
            have h0 : a.exprTag nullHandle = (0 : UInt32) := by
              unfold ConIxArena.exprTag ConIxArena.exprInfo nullHandle
              simp only [show isScratchHandle (0 : UInt32) = false by decide, Bool.false_eq_true, ↓reduceIte,
                hi.envNullZero]; decide
            rw [hne, h0] at htag; exact absurd htag (by decide)
          · obtain ⟨RD, hRD, hRDDef⟩ := hnodes _ (lt_size_of_getD_ne nodeIds nullHandle hne) hne
            cases hRD with
            | sort _ _ ha0 hu =>
              have hlt := lvlZeronessPwCodeGo_lt_256 a 64 (a.exprArg0 refDom)
              change (a.lvlZeronessPwCode (a.exprArg0 refDom)).toNat < 256 ∧ _
              rw [ha0] at hlt ⊢
              unfold ConIxArena.lvlZeronessPwCode
              have hp := lvlZeronessPwCode_paramsDefined hi.lvlInv 64 hu hRDDef
              rw [u32_and_0xff_of_lt_d hlt] at hp
              exact ⟨hlt, hp⟩
            | bvar _ h _ | fvar _ h _ _ _ | const0 _ h _ | const1 _ h _ _ _ | const _ h _ _ _ _ _
            | app _ h _ _ _ _ | lam _ h _ _ _ _ | forallE _ h _ _ _ _ | letE _ h _ _ _ _ _ _ _ _
            | natImm _ h _ _ | natBig _ h _ _ | strLit _ h _ _ _ | proj _ h _ _ _ _ _ _ =>
              rw [h] at htag; exact absurd htag (by decide)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases (isLam && a.exprTag bodyId == etagBVar && Nat.ble 2 k) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by decide, hUnk⟩
      | true =>
        simp only [↓reduceIte]
        cases Nat.blt (a.exprArg0 bodyId).toNat k with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by decide, hUnk⟩
        | true =>
          simp only [↓reduceIte]
          cases (a.exprTag _ == etagBVar) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by decide, hUnk⟩
          | true =>
            simp only [↓reduceIte]
            cases Nat.blt _ _ with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by decide, hUnk⟩
            | true =>
              simp only [↓reduceIte]
              cases (a.exprTag _ == etagSort && a.lvlIsAlwaysZero _) with
              | true => simp only [↓reduceIte]; exact ⟨by decide, hAlw⟩
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by decide, hUnk⟩

theorem buildAppSpineScratchLoop_spec (dag : ParsedV6Dag) (sOff numLvls : Nat)
    (nodeIds : Array ExprId) (epoch : UInt32) :
    ∀ (rem j : Nat) {a : ConIxArena} {acc : ExprId} {Acc : Expr .anon},
      ArenaInv a →
      (∀ m, m < nodeIds.size → nodeIds.getD m nullHandle ≠ nullHandle →
        ∃ E, ExprDenotes a (nodeIds.getD m nullHandle) E ∧ E.allLevelParamsDefined (List.range numLvls) = true) →
      ExprDenotes a acc Acc → Acc.allLevelParamsDefined (List.range numLvls) = true →
      let (a', r) := buildAppSpineScratchLoop dag sOff nodeIds epoch rem j a acc
      ArenaExt a a' ∧ ArenaInv a' ∧
      (isSentinel32 r = false →
        ∃ R, ExprDenotes a' r R ∧ R.allLevelParamsDefined (List.range numLvls) = true)
  | 0, _, a, _, Acc, hi, _, hAcc, hAccDef => ⟨ArenaExt.refl a, hi, fun _ => ⟨Acc, hAcc, hAccDef⟩⟩
  | rem + 1, j, a, acc, Acc, hi, hnodes, hAcc, hAccDef => by
    unfold buildAppSpineScratchLoop; dsimp only
    let argNode := (dag.resolvedIds.getD (sOff + j) 0).toNat
    let argId := nodeIds.getD argNode nullHandle
    cases hnull : (argId == nullHandle) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨ArenaExt.refl a, hi, fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : argId ≠ nullHandle := fun h => by rw [h, beq_self_u32_d] at hnull; exact Bool.noConfusion hnull
      obtain ⟨Arg, hArg, hArgDef⟩ := hnodes argNode (lt_size_of_getD_ne nodeIds nullHandle hne) hne
      have hm := mkApp_spec a acc argId epoch hi hAcc hArg
      rcases hM : a.mkApp acc argId epoch with ⟨a1, acc1⟩
      rw [hM] at hm; dsimp only at hm ⊢
      cases hs : isSentinel32 acc1 with
      | true => simp only [↓reduceIte]; exact ⟨hm.1, hm.2.1, fun hc => by rw [hs] at hc; exact Bool.noConfusion hc⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnodes1 : ∀ m, m < nodeIds.size → nodeIds.getD m nullHandle ≠ nullHandle →
            ∃ E, ExprDenotes a1 (nodeIds.getD m nullHandle) E ∧ E.allLevelParamsDefined (List.range numLvls) = true :=
          fun m hm0 hmn => let ⟨E, hE, hEd⟩ := hnodes m hm0 hmn; ⟨E, hE.mono hm.1, hEd⟩
        have h2 := buildAppSpineScratchLoop_spec dag sOff numLvls nodeIds epoch rem (j + 1)
          hm.2.1 hnodes1 (hm.2.2 hs) (by simp [Expr.allLevelParamsDefined, hAccDef, hArgDef])
        rcases hR : buildAppSpineScratchLoop dag sOff nodeIds epoch rem (j + 1) a1 acc1 with ⟨a2, r⟩
        rw [hR] at h2; dsimp only at h2 ⊢
        exact ⟨hm.1.trans h2.1, h2.2.1, h2.2.2⟩

theorem buildBinderSpineScratchLoop_spec (isLam : Bool) (dag : ParsedV6Dag) (sOff k numLvls : Nat)
    (nodeIds : Array ExprId) (epoch : UInt32) :
    ∀ (j : Nat) {a : ConIxArena} {acc : ExprId} {Acc : Expr .anon},
      ArenaInv a →
      (∀ m, m < nodeIds.size → nodeIds.getD m nullHandle ≠ nullHandle →
        ∃ E, ExprDenotes a (nodeIds.getD m nullHandle) E ∧ E.allLevelParamsDefined (List.range numLvls) = true) →
      ExprDenotes a acc Acc → Acc.allLevelParamsDefined (List.range numLvls) = true →
      let (a', r) := buildBinderSpineScratchLoop isLam dag sOff k nodeIds epoch j a acc
      ArenaExt a a' ∧ ArenaInv a' ∧
      (isSentinel32 r = false →
        ∃ R, ExprDenotes a' r R ∧ R.allLevelParamsDefined (List.range numLvls) = true)
  | 0, a, _, Acc, hi, _, hAcc, hAccDef => ⟨ArenaExt.refl a, hi, fun _ => ⟨Acc, hAcc, hAccDef⟩⟩
  | j + 1, a, acc, Acc, hi, hnodes, hAcc, hAccDef => by
    unfold buildBinderSpineScratchLoop; dsimp only
    let domNode := (dag.resolvedIds.getD (sOff + j) 0).toNat
    let domId := nodeIds.getD domNode nullHandle
    cases hnull : (domId == nullHandle) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨ArenaExt.refl a, hi, fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : domId ≠ nullHandle := fun h => by rw [h, beq_self_u32_d] at hnull; exact Bool.noConfusion hnull
      obtain ⟨Dom, hDom, hDomDef⟩ := hnodes domNode (lt_size_of_getD_ne nodeIds nullHandle hne) hne
      let pw := inferSpineBinderPwScratch isLam a dag sOff k nodeIds domId acc
      obtain ⟨hpwLt, hpwDef⟩ := inferSpineBinderPwScratch_spec isLam dag sOff k numLvls nodeIds
        hi hnodes hDom hDomDef hAcc hAccDef
      have hstep :
          let (a1, acc1) := if isLam then a.mkLam domId acc pw epoch else a.mkForallE domId acc pw epoch
          ArenaExt a a1 ∧ ArenaInv a1 ∧
          (isSentinel32 acc1 = false →
            ∃ A1, ExprDenotes a1 acc1 A1 ∧ A1.allLevelParamsDefined (List.range numLvls) = true) := by
        cases isLam with
        | true =>
          simp only [↓reduceIte]
          have hm := mkLam_spec a domId acc pw epoch hi hDom hAcc hpwLt
          rcases hM : a.mkLam domId acc pw epoch with ⟨a1, acc1⟩
          rw [hM] at hm; dsimp only at hm ⊢
          exact ⟨hm.1, hm.2.1, fun hs =>
            ⟨_, hm.2.2 hs, by simp only [Expr.allLevelParamsDefined, hDomDef, hAccDef, Bool.true_and]; exact hpwDef⟩⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hm := mkForallE_spec a domId acc pw epoch hi hDom hAcc hpwLt
          rcases hM : a.mkForallE domId acc pw epoch with ⟨a1, acc1⟩
          rw [hM] at hm; dsimp only at hm ⊢
          exact ⟨hm.1, hm.2.1, fun hs =>
            ⟨_, hm.2.2 hs, by simp only [Expr.allLevelParamsDefined, hDomDef, hAccDef, Bool.true_and]; exact hpwDef⟩⟩
      rcases hM : (if isLam = true then a.mkLam domId acc pw epoch else a.mkForallE domId acc pw epoch) with ⟨a1, acc1⟩
      rw [hM] at hstep; dsimp only at hstep ⊢
      cases hs : isSentinel32 acc1 with
      | true => simp only [↓reduceIte]; exact ⟨hstep.1, hstep.2.1, fun h => by rw [hs] at h; exact Bool.noConfusion h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨A1, hA1, hA1Def⟩ := hstep.2.2 hs
        have hnodes1 : ∀ m, m < nodeIds.size → nodeIds.getD m nullHandle ≠ nullHandle →
            ∃ E, ExprDenotes a1 (nodeIds.getD m nullHandle) E ∧ E.allLevelParamsDefined (List.range numLvls) = true :=
          fun m hm0 hmn => let ⟨E, hE, hEd⟩ := hnodes m hm0 hmn; ⟨E, hE.mono hstep.1, hEd⟩
        have h2 := buildBinderSpineScratchLoop_spec isLam dag sOff k numLvls nodeIds epoch j
          hstep.2.1 hnodes1 hA1 hA1Def
        rcases hR : buildBinderSpineScratchLoop isLam dag sOff k nodeIds epoch j a1 acc1 with ⟨a2, r⟩
        rw [hR] at h2; dsimp only at h2 ⊢
        exact ⟨hstep.1.trans h2.1, h2.2.1, h2.2.2⟩

private theorem array_getD_lvl_zero_scratch {a : ConIxArena} (hi : ArenaInv a) {numLvls : Nat}
    {univIds : Array LevelId}
    (huniv : ∀ j, j < univIds.size → ∃ L, LvlDenotes a (univIds.getD j 0) L ∧ L.allParamsDefined (List.range numLvls) = true)
    (idx : Nat) :
    ∃ L, LvlDenotes a (univIds.getD idx 0) L ∧ L.allParamsDefined (List.range numLvls) = true := by
  by_cases h : idx < univIds.size
  · exact huniv idx h
  · rw [array_getD_of_ge univIds 0 (by omega)]; exact ⟨.zero, hi.lvlInv.zero_denotes, rfl⟩

private theorem exist_lvl_list_def_of_arr {a : ConIxArena} {numLvls : Nat} (us : Array LevelId)
    (h : ∀ k, k < us.size → ∃ L, LvlDenotes a (us.getD k 0) L ∧ L.allParamsDefined (List.range numLvls) = true) :
    ∃ Ls : List Level, Ls.length = us.size ∧
      (∀ (i : Nat) (hi : i < Ls.length), LvlDenotes a (us.getD i 0) Ls[i]) ∧
      Ls.all (Level.allParamsDefined (List.range numLvls)) = true := by
  have hgo : ∀ (n : Nat), n ≤ us.size →
      ∃ Ls : List Level, Ls.length = n ∧
        (∀ (i : Nat) (hi : i < Ls.length), LvlDenotes a (us.getD i 0) Ls[i]) ∧
        Ls.all (Level.allParamsDefined (List.range numLvls)) = true := by
    intro n; induction n with
    | zero => intro _; exact ⟨[], rfl, fun _ hi => by simp at hi, rfl⟩
    | succ n ih =>
      intro hle
      obtain ⟨Ls, hlen, hden, hdef⟩ := ih (by omega)
      obtain ⟨Ln, hLn, hLnDef⟩ := h n (by omega)
      refine ⟨Ls ++ [Ln], by simp [hlen], fun i hi => ?_, by simp [hdef, hLnDef]⟩
      simp only [List.length_append, List.length_singleton, hlen] at hi
      by_cases hlt : i < n
      · rw [List.getElem_append_left (by omega)]; exact hden i (by omega)
      · have hiEq : i = n := by omega
        subst i; rw [List.getElem_append_right (by omega)]; simpa [hlen] using hLn
  exact hgo us.size (Nat.le_refl _)

private theorem materializeOneDagNodeToScratch_spec (bs : Array UInt8) (ix : IxeV6Index) (dag : ParsedV6Dag)
    (refCids natBlobRanks strBlobRanks univIds : Array UInt32) (epoch : UInt32) (numLvls i : Nat)
    {a : ConIxArena} (out : Array ExprId)
    (hi : ArenaInv a)
    (huniv : ∀ j, j < univIds.size → ∃ L, LvlDenotes a (univIds.getD j 0) L ∧ L.allParamsDefined (List.range numLvls) = true)
    (hout : ∀ k, k < out.size → out.getD k nullHandle ≠ nullHandle →
      ∃ E, ExprDenotes a (out.getD k nullHandle) E ∧ E.allLevelParamsDefined (List.range numLvls) = true) :
    let (ok, a1', eid) :=
      materializeOneDagNodeToScratch bs ix dag refCids natBlobRanks strBlobRanks univIds epoch i a out
    ArenaExt a a1' ∧ ArenaInv a1' ∧
    (ok = true → ∃ E, ExprDenotes a1' eid E ∧ E.allLevelParamsDefined (List.range numLvls) = true) := by
  unfold materializeOneDagNodeToScratch; dsimp only
  let op := dag.nodeOp.getD i 0
  let a0 := dag.nodeAux0.getD i 0
  let a1 := dag.nodeAux1.getD i 0
  let sOff := (dag.nodeSlotOff.getD i 0).toNat
  let sLen := (dag.nodeSlotLen.getD i 0).toNat
  by_cases h0 : (op == (0x0 : UInt32)) = true
  · rw [ite_eq_left h0]
    by_cases hlt : (!Nat.blt a0.toNat univIds.size) = true
    · rw [ite_eq_left hlt]; dsimp only; exact ⟨ArenaExt.refl a, hi, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hlt]; dsimp only
    obtain ⟨L, hL, hLd⟩ := array_getD_lvl_zero_scratch hi huniv a0.toNat
    have hm := mkSort_spec a (univIds.getD a0.toNat 0) epoch hi hL
    rcases hM : a.mkSort (univIds.getD a0.toNat 0) epoch with ⟨a1', id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨hm.1, hm.2.1, fun hok => ⟨_, hm.2.2 (by cases h : isSentinel32 id <;> simp_all), hLd⟩⟩
  rw [ite_eq_right h0]
  by_cases h1 : (op == (0x1 : UInt32)) = true
  · rw [ite_eq_left h1]; dsimp only
    have hm := mkBVar_spec a a0 epoch hi
    rcases hM : a.mkBVar a0 epoch with ⟨a1', id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨hm.1, hm.2.1, fun hok => ⟨_, hm.2.2 (by cases h : isSentinel32 id <;> simp_all), rfl⟩⟩
  rw [ite_eq_right h1]
  by_cases h2 : (op == (0x2 : UInt32)) = true
  · rw [ite_eq_left h2]
    by_cases hnf : (refCids.getD a0.toNat notFound32 == notFound32) = true
    · rw [ite_eq_left hnf]; dsimp only; exact ⟨ArenaExt.refl a, hi, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hnf]
    have hgu : ∀ (r j : Nat) (acc : Array LevelId),
        (∀ k, k < acc.size → ∃ L, LvlDenotes a (acc.getD k 0) L ∧ L.allParamsDefined (List.range numLvls) = true) →
        ∀ k, k < (gatherIxeDagUnivsLoop dag univIds (lvlSliceStart a1) r j acc).2.size →
          ∃ L, LvlDenotes a ((gatherIxeDagUnivsLoop dag univIds (lvlSliceStart a1) r j acc).2.getD k 0) L ∧
            L.allParamsDefined (List.range numLvls) = true := by
      intro r; induction r with
      | zero => intro _ _ hacc; exact hacc
      | succ r ih =>
        intro j acc hacc
        unfold gatherIxeDagUnivsLoop; dsimp only
        split
        · exact hacc
        · split
          · exact hacc
          · apply ih (j + 1)
            intro k hk; rw [Array.size_push] at hk
            by_cases hlt : k < acc.size
            · rw [array_getD_push_lt _ _ 0 hlt]; exact hacc k hlt
            · have hkEq : k = acc.size := by omega
              subst hkEq; rw [array_getD_push_eq]; exact array_getD_lvl_zero_scratch hi huniv _
    have hus := hgu (lvlSliceLen a1) 0 (emptyU32 (lvlSliceLen a1)) (fun _ hk => by simp [emptyU32] at hk)
    rcases hG : gatherIxeDagUnivsLoop dag univIds (lvlSliceStart a1) (lvlSliceLen a1) 0 (emptyU32 (lvlSliceLen a1)) with ⟨okU, us⟩
    rw [hG] at hus; dsimp only at hus ⊢
    by_cases hoku : (!okU) = true
    · rw [ite_eq_left hoku]; dsimp only; exact ⟨ArenaExt.refl a, hi, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hoku]; dsimp only
    obtain ⟨Ls, hlen, hden, hdef⟩ := exist_lvl_list_def_of_arr _ hus
    have hm := mkConst_spec a (refCids.getD a0.toNat notFound32) us epoch hi hlen hden
    rcases hM : a.mkConst (refCids.getD a0.toNat notFound32) us epoch with ⟨a1', id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨hm.1, hm.2.1, fun hok => ⟨_, hm.2.2 (by cases h : isSentinel32 id <;> simp_all), hdef⟩⟩
  rw [ite_eq_right h2]
  by_cases h4 : (op == (0x4 : UInt32)) = true
  · rw [ite_eq_left h4]
    by_cases hg : (refCids.getD a0.toNat notFound32 == notFound32 ||
        out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle == nullHandle) = true
    · rw [ite_eq_left hg]; dsimp only; exact ⟨ArenaExt.refl a, hi, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hg]; dsimp only
    have hgF := Bool.eq_false_iff.mpr hg
    have hne : out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle ≠ nullHandle := fun h => by
      have h2' := (Bool.or_eq_false_iff.mp hgF).2; rw [h, beq_self_u32_d] at h2'; exact Bool.noConfusion h2'
    obtain ⟨Sub, hSub, hSubDef⟩ := hout _ (lt_size_of_getD_ne out nullHandle hne) hne
    have hm := mkProj_spec a (refCids.getD a0.toNat notFound32) a1 _ epoch hi hSub
    rcases hM : a.mkProj (refCids.getD a0.toNat notFound32) a1 _ epoch with ⟨a1', id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨hm.1, hm.2.1, fun hok => ⟨_, hm.2.2 (by cases h : isSentinel32 id <;> simp_all), hSubDef⟩⟩
  rw [ite_eq_right h4]
  by_cases h5 : (op == (0x5 : UInt32)) = true
  · rw [ite_eq_left h5]
    rcases hB : ixeBlobSpanAt bs ix (strBlobRanks.getD a0.toNat notFound32).toNat with ⟨okB, bOff, bLen, _⟩
    dsimp only
    cases okB with
    | false => rw [ite_eq_left (by decide)]; dsimp only; exact ⟨ArenaExt.refl a, hi, fun h => Bool.noConfusion h⟩
    | true =>
      rw [ite_eq_right (by decide)]; dsimp only
      have hm := ConIxArena.mkStrLit_spec a (bsSliceU8 bs bOff bLen) epoch hi
      rcases hM : a.mkStrLit (bsSliceU8 bs bOff bLen) epoch with ⟨a1', id⟩
      rw [hM] at hm; dsimp only at hm ⊢
      exact ⟨hm.1, hm.2.1, fun hok => ⟨_, (hm.2.2 (by cases h : isSentinel32 id <;> simp_all)).1, rfl⟩⟩
  rw [ite_eq_right h5]
  by_cases h6 : (op == (0x6 : UInt32)) = true
  · rw [ite_eq_left h6]; dsimp only
    have hm := mkNatLit_spec a (dag.natImmPool.getD a0.toNat 0) epoch hi
    rcases hM : a.mkNatLit (dag.natImmPool.getD a0.toNat 0) epoch with ⟨a1', id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨hm.1, hm.2.1, fun hok => ⟨_, hm.2.2 (by cases h : isSentinel32 id <;> simp_all), rfl⟩⟩
  rw [ite_eq_right h6]
  by_cases h7 : (op == (0x7 : UInt32)) = true
  · rw [ite_eq_left h7]
    rcases hB : ixeBlobSpanAt bs ix (natBlobRanks.getD a0.toNat notFound32).toNat with ⟨okB, bOff, bLen, _⟩
    dsimp only
    cases okB with
    | false => rw [ite_eq_left (by decide)]; dsimp only; exact ⟨ArenaExt.refl a, hi, fun h => Bool.noConfusion h⟩
    | true =>
      rw [ite_eq_right (by decide)]
      rcases hN : decodeBigNatV6Slice bs bOff bLen with ⟨okN, v⟩
      dsimp only
      cases okN with
      | false => rw [ite_eq_left (by decide)]; dsimp only; exact ⟨ArenaExt.refl a, hi, fun h => Bool.noConfusion h⟩
      | true =>
        rw [ite_eq_right (by decide)]; dsimp only
        have hm := mkNatLit_spec a v epoch hi
        rcases hM : a.mkNatLit v epoch with ⟨a1', id⟩
        rw [hM] at hm; dsimp only at hm ⊢
        exact ⟨hm.1, hm.2.1, fun hok => ⟨_, hm.2.2 (by cases h : isSentinel32 id <;> simp_all), rfl⟩⟩
  rw [ite_eq_right h7]
  by_cases h8 : (op == (0x8 : UInt32)) = true
  · rw [ite_eq_left h8]
    by_cases hg : (out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle == nullHandle) = true
    · rw [ite_eq_left hg]; dsimp only; exact ⟨ArenaExt.refl a, hi, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hg]; dsimp only
    have hne : out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle ≠ nullHandle := fun h => by
      rw [h, beq_self_u32_d] at hg; exact hg rfl
    obtain ⟨Fn, hFn, hFnDef⟩ := hout _ (lt_size_of_getD_ne out nullHandle hne) hne
    have hm := buildAppSpineScratchLoop_spec dag sOff numLvls out epoch (sLen - 1) 1 hi hout hFn hFnDef
    rcases hM : buildAppSpineScratchLoop dag sOff out epoch (sLen - 1) 1 a _ with ⟨a1', id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨hm.1, hm.2.1, fun hok => hm.2.2 (by cases h : isSentinel32 id <;> simp_all)⟩
  rw [ite_eq_right h8]
  by_cases h9 : (op == (0x9 : UInt32) || op == (0xD : UInt32)) = true
  · rw [ite_eq_left h9]
    by_cases hg : (out.getD (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat nullHandle == nullHandle) = true
    · rw [ite_eq_left hg]; dsimp only; exact ⟨ArenaExt.refl a, hi, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hg]; dsimp only
    have hne : out.getD (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat nullHandle ≠ nullHandle := fun h => by
      rw [h, beq_self_u32_d] at hg; exact hg rfl
    obtain ⟨Bd, hBd, hBdDef⟩ := hout _ (lt_size_of_getD_ne out nullHandle hne) hne
    have hm := buildBinderSpineScratchLoop_spec true dag sOff (sLen - 1) numLvls out epoch (sLen - 1) hi hout hBd hBdDef
    rcases hM : buildBinderSpineScratchLoop true dag sOff (sLen - 1) out epoch (sLen - 1) a _ with ⟨a1', id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨hm.1, hm.2.1, fun hok => hm.2.2 (by cases h : isSentinel32 id <;> simp_all)⟩
  rw [ite_eq_right h9]
  by_cases hA : (op == (0xA : UInt32) || op == (0xE : UInt32)) = true
  · rw [ite_eq_left hA]
    by_cases hg : (out.getD (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat nullHandle == nullHandle) = true
    · rw [ite_eq_left hg]; dsimp only; exact ⟨ArenaExt.refl a, hi, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hg]; dsimp only
    have hne : out.getD (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat nullHandle ≠ nullHandle := fun h => by
      rw [h, beq_self_u32_d] at hg; exact hg rfl
    obtain ⟨Bd, hBd, hBdDef⟩ := hout _ (lt_size_of_getD_ne out nullHandle hne) hne
    have hm := buildBinderSpineScratchLoop_spec false dag sOff (sLen - 1) numLvls out epoch (sLen - 1) hi hout hBd hBdDef
    rcases hM : buildBinderSpineScratchLoop false dag sOff (sLen - 1) out epoch (sLen - 1) a _ with ⟨a1', id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨hm.1, hm.2.1, fun hok => hm.2.2 (by cases h : isSentinel32 id <;> simp_all)⟩
  rw [ite_eq_right hA]
  by_cases hB : (op == (0xB : UInt32) || op == (0xC : UInt32)) = true
  · rw [ite_eq_left hB]
    by_cases hg : (out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle == nullHandle ||
        out.getD (dag.resolvedIds.getD (sOff + 1) 0).toNat nullHandle == nullHandle ||
        out.getD (dag.resolvedIds.getD (sOff + 2) 0).toNat nullHandle == nullHandle) = true
    · rw [ite_eq_left hg]; dsimp only; exact ⟨ArenaExt.refl a, hi, fun h => Bool.noConfusion h⟩
    rw [ite_eq_right hg]; dsimp only
    have hgF := Bool.eq_false_iff.mpr hg
    obtain ⟨hg12, hg3⟩ := Bool.or_eq_false_iff.mp hgF
    obtain ⟨hg1, hg2⟩ := Bool.or_eq_false_iff.mp hg12
    have hne1 : out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle ≠ nullHandle := fun h => by
      rw [h, beq_self_u32_d] at hg1; exact Bool.noConfusion hg1
    have hne2 : out.getD (dag.resolvedIds.getD (sOff + 1) 0).toNat nullHandle ≠ nullHandle := fun h => by
      rw [h, beq_self_u32_d] at hg2; exact Bool.noConfusion hg2
    have hne3 : out.getD (dag.resolvedIds.getD (sOff + 2) 0).toNat nullHandle ≠ nullHandle := fun h => by
      rw [h, beq_self_u32_d] at hg3; exact Bool.noConfusion hg3
    obtain ⟨T, hT, hTd⟩ := hout _ (lt_size_of_getD_ne out nullHandle hne1) hne1
    obtain ⟨V, hV, hVd⟩ := hout _ (lt_size_of_getD_ne out nullHandle hne2) hne2
    obtain ⟨B, hB, hBd⟩ := hout _ (lt_size_of_getD_ne out nullHandle hne3) hne3
    have hm := mkLetE_spec a _ _ _ epoch hi hT hV hB
    rcases hM : a.mkLetE _ _ _ epoch with ⟨a1', id⟩
    rw [hM] at hm; dsimp only at hm ⊢
    exact ⟨hm.1, hm.2.1, fun hok =>
      ⟨_, hm.2.2 (by cases h : isSentinel32 id <;> simp_all),
       by simp [Expr.allLevelParamsDefined, hTd, hVd, hBd]⟩⟩
  · rw [ite_eq_right hB]; dsimp only
    exact ⟨ArenaExt.refl a, hi, fun h => Bool.noConfusion h⟩

theorem materializeDagToScratchLoop_spec (bs : Array UInt8) (ix : IxeV6Index) (dag : ParsedV6Dag)
    (refCids natBlobRanks strBlobRanks univIds : Array UInt32) (marks : Array UInt8)
    (epoch : UInt32) (numLvls : Nat) :
    ∀ (rem i : Nat) {a : ConIxArena} (out : Array ExprId),
      ArenaInv a →
      (∀ j, j < univIds.size → ∃ L, LvlDenotes a (univIds.getD j 0) L ∧ L.allParamsDefined (List.range numLvls) = true) →
      (∀ k, k < out.size → out.getD k nullHandle ≠ nullHandle →
        ∃ E, ExprDenotes a (out.getD k nullHandle) E ∧ E.allLevelParamsDefined (List.range numLvls) = true) →
      let (ok, a', out') :=
        materializeDagToScratchLoop bs ix dag refCids natBlobRanks strBlobRanks univIds marks epoch rem i a out
      ArenaExt a a' ∧ ArenaInv a' ∧
      (ok = true →
        ∀ k, k < out'.size → out'.getD k nullHandle ≠ nullHandle →
          ∃ E, ExprDenotes a' (out'.getD k nullHandle) E ∧ E.allLevelParamsDefined (List.range numLvls) = true)
  | 0, _, a, out, hi, _, hout => ⟨ArenaExt.refl a, hi, fun _ => hout⟩
  | rem + 1, i, a, out, hi, huniv, hout => by
    unfold materializeDagToScratchLoop
    cases hdone : Nat.ble dag.nodeOp.size i with
    | true => simp only [↓reduceIte]; exact ⟨ArenaExt.refl a, hi, fun _ => hout⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hmk0 : (marks.getD i (0 : UInt8) == (0 : UInt8)) with
      | true =>
        simp only [↓reduceIte]
        have hout' : ∀ k, k < (out.push nullHandle).size → (out.push nullHandle).getD k nullHandle ≠ nullHandle →
            ∃ E, ExprDenotes a ((out.push nullHandle).getD k nullHandle) E ∧ E.allLevelParamsDefined (List.range numLvls) = true := by
          intro k hk hne; rw [Array.size_push] at hk
          by_cases hlt : k < out.size
          · rw [array_getD_push_lt out nullHandle nullHandle hlt] at hne ⊢; exact hout k hlt hne
          · have hkEq : k = out.size := by omega
            subst hkEq; exact absurd (array_getD_push_eq out nullHandle nullHandle) hne
        exact materializeDagToScratchLoop_spec bs ix dag refCids natBlobRanks strBlobRanks univIds marks
          epoch numLvls rem (i + 1) (out.push nullHandle) hi huniv hout'
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := materializeOneDagNodeToScratch_spec bs ix dag refCids natBlobRanks strBlobRanks univIds epoch numLvls i out hi huniv hout
        rcases hS : materializeOneDagNodeToScratch bs ix dag refCids natBlobRanks strBlobRanks univIds epoch i a out with ⟨ok1, a1', eid⟩
        rw [hS] at h1; dsimp only at h1 ⊢
        cases ok1 with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨h1.1, h1.2.1, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨Enew, hEnew, hEnewDef⟩ := h1.2.2 rfl
          have huniv1 : ∀ j, j < univIds.size → ∃ L, LvlDenotes a1' (univIds.getD j 0) L ∧
              L.allParamsDefined (List.range numLvls) = true := fun j hj =>
            let ⟨L, hL, hLd⟩ := huniv j hj; ⟨L, hL.mono h1.1, hLd⟩
          have hout1 : ∀ k, k < (out.push eid).size → (out.push eid).getD k nullHandle ≠ nullHandle →
              ∃ E, ExprDenotes a1' ((out.push eid).getD k nullHandle) E ∧ E.allLevelParamsDefined (List.range numLvls) = true := by
            intro k hk hne; rw [Array.size_push] at hk
            by_cases hlt : k < out.size
            · rw [array_getD_push_lt out eid nullHandle hlt] at hne ⊢
              obtain ⟨E, hE0, hEd0⟩ := hout k hlt hne
              exact ⟨E, hE0.mono h1.1, hEd0⟩
            · have hkEq : k = out.size := by omega
              subst hkEq; rw [array_getD_push_eq]; exact ⟨Enew, hEnew, hEnewDef⟩
          have h2 := materializeDagToScratchLoop_spec bs ix dag refCids natBlobRanks strBlobRanks univIds marks
            epoch numLvls rem (i + 1) (out.push eid) h1.2.1 huniv1 hout1
          rcases hR : materializeDagToScratchLoop bs ix dag refCids natBlobRanks strBlobRanks univIds marks epoch
              rem (i + 1) a1' (out.push eid) with ⟨ok2, a2', out2⟩
          rw [hR] at h2; dsimp only at h2 ⊢
          exact ⟨h1.1.trans h2.1, h2.2.1, h2.2.2⟩

theorem decodeIxeV6TaskProofToScratch_spec (bs : Array UInt8) (ix : IxeV6Index)
    (rankToCid : Array ConstId) (proofOff proofLen : Nat) (expectedNumLvls : UInt32)
    (a : ConIxArena) (epoch : UInt32) (hi : ArenaInv a) :
    let (ok, a', _, valId) :=
      decodeIxeV6TaskProofToScratch bs ix rankToCid proofOff proofLen expectedNumLvls a epoch
    ok = true →
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isValidHandle32 valId = true →
      ∃ Val : Expr .anon,
        ExprDenotes a' valId Val ∧
        Val.allLevelParamsDefined (List.range expectedNumLvls.toNat) = true) := by
  unfold decodeIxeV6TaskProofToScratch decodeIxeV6TaskProofToScratchGo decodeIxeV6TaskProofToScratchBody
  dsimp only
  cases h0 : (!Nat.ble (proofOff + proofLen) bs.size || Nat.beq proofLen 0) with
  | true => simp only [↓reduceIte]; intro h; exact Bool.noConfusion h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    generalize hHdr : parseVariantHdrV6 bs (proofOff + proofLen) proofOff = hdr
    cases hhd : (!hdr.ok || hdr.isProj || Nat.blt hdr.nRoots 2 || hdr.numLvls != expectedNumLvls) with
    | true => simp only [↓reduceIte]; intro h; exact Bool.noConfusion h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnlEq : hdr.numLvls = expectedNumLvls := by
        have h4 := (Bool.or_eq_false_iff.mp hhd).2
        cases heq : (hdr.numLvls == expectedNumLvls) with
        | true => exact (beqU32_eq_true _ _).mp heq
        | false =>
          have : (hdr.numLvls != expectedNumLvls) = true := by simp [bne, heq]
          rw [this] at h4; exact Bool.noConfusion h4
      generalize hRNR : bsReadTagN0 bs (proofOff + proofLen) hdr.pos = rNR
      generalize hRNN : bsReadTagN0 bs (proofOff + proofLen) rNR.pos = rNN
      generalize hRNS : bsReadTagN0 bs (proofOff + proofLen) rNN.pos = rNS
      generalize hRNU : bsReadTagN0 bs (proofOff + proofLen) rNS.pos = rNU
      generalize hRND : bsReadTagN0 bs (proofOff + proofLen) rNU.pos = rND
      cases htags : (!rNR.ok || !rNN.ok || !rNS.ok || !rNU.ok || !rND.ok || Nat.beq rND.val 0) with
      | true => simp only [↓reduceIte]; intro h; exact Bool.noConfusion h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hRefs : resolveRefAddrsToCidsLoop bs ix rankToCid (proofOff + proofLen) rNR.val rND.pos (emptyU32 rNR.val) with ⟨okRefs, p1, refCids⟩
        dsimp only
        cases okRefs with
        | false => simp only [Bool.not_false, ↓reduceIte]; intro h; exact Bool.noConfusion h
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rcases hNats : resolveBlobAddrsLoop bs ix (proofOff + proofLen) rNN.val p1 (emptyU32 rNN.val) with ⟨okNats, p2, natRanks⟩
          dsimp only
          rcases hStrs : (if okNats = true then resolveBlobAddrsLoop bs ix (proofOff + proofLen) rNS.val p2 (emptyU32 rNS.val) else (false, p2, emptyU32 0)) with ⟨okStrs, p3, strRanks⟩
          dsimp only
          cases okStrs with
          | false => simp only [Bool.not_false, ↓reduceIte]; intro h; exact Bool.noConfusion h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := readUnivsScratchLoop_spec bs (proofOff + proofLen) hdr.numLvls.toNat epoch rNU.val p3 (emptyU32 rNU.val) hi (fun _ hk => by simp [emptyU32] at hk)
            rcases hR1 : readUnivsScratchLoop bs (proofOff + proofLen) hdr.numLvls.toNat epoch rNU.val p3 a (emptyU32 rNU.val) with ⟨okUs, p4, a1, univIds⟩
            rw [hR1] at h1; dsimp only at h1 ⊢
            cases okUs with
            | false => simp only [Bool.not_false, ↓reduceIte]; intro h; exact Bool.noConfusion h
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hext1, hi1, huniv⟩ := h1 rfl
              generalize hDag0 : parseNodesV6Loop bs (proofOff + proofLen) rNR.val rNN.val rNS.val rNU.val rND.val
                  rND.val 0 p4 (emptyU32 rND.val) (emptyU32 rND.val) (emptyU32 rND.val)
                  (emptyU32 rND.val) (emptyU32 rND.val) (emptyU8 rND.val)
                  (emptyU32 rND.val) (emptyU32 (rND.val * 2)) (emptyU32 16) (emptyNat 8 0) = dag0
              cases hdg : dag0.ok with
              | false => simp only [Bool.not_false, ↓reduceIte]; intro h; exact Bool.noConfusion h
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rcases hRts : parseRootsLoop bs (proofOff + proofLen) rND.val hdr.nRoots dag0.pos (emptyU32 hdr.nRoots) with ⟨okRts, p5, rootIds⟩
                dsimp only
                cases hrtBad : (!okRts || !Nat.beq p5 (proofOff + proofLen)) with
                | true => simp only [↓reduceIte]; intro h; exact Bool.noConfusion h
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  let dag : ParsedV6Dag := { dag0 with rootIds }
                  let allMarks : Array UInt8 := mkFillU8 dag0.nodeOp.size (1 : UInt8)
                  split
                  · intro h; exact Bool.noConfusion h
                  · have h2 := materializeDagToScratchLoop_spec bs ix dag refCids natRanks strRanks univIds allMarks epoch
                      hdr.numLvls.toNat dag0.nodeOp.size 0 (emptyU32 dag0.nodeOp.size) hi1 huniv (fun _ hk _ => by simp [emptyU32] at hk)
                    rcases hR2 : materializeDagToScratchLoop bs ix dag refCids natRanks strRanks univIds allMarks epoch
                        dag0.nodeOp.size 0 a1 (emptyU32 dag0.nodeOp.size) with ⟨okM, a2, nodeIds⟩
                    dsimp only [dag, allMarks] at hR2 h2
                    rw [hdg] at hR2 h2
                    rw [hR2] at h2 ⊢; dsimp only at h2 ⊢
                    cases okM with
                    | false => simp only [Bool.not_false, ↓reduceIte]; intro h; exact Bool.noConfusion h
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      intro _
                      refine ⟨hext1.trans h2.1, h2.2.1, fun hval => ?_⟩
                      have hne := isValidHandle32_ne_null hval
                      obtain ⟨Val, hVal, hValDef⟩ := h2.2.2 rfl _ (lt_size_of_getD_ne nodeIds nullHandle hne) hne
                      rw [hnlEq] at hValDef
                      exact ⟨Val, hVal, hValDef⟩

end Ix.ConIx.Verify
