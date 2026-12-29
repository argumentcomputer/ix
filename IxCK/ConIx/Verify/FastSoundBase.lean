module

public import IxCK.ConIx.Fast
public import IxCK.ConIx.Verify.EpochTable
public import IxCK.ConIx.Verify.BVarMask
public import IxCK.ConIx.Verify.NonProofMask
public import IxCK.ConIx.Verify.RenameFVar
public import IxCK.ConIx.Verify.MachineRed
public import IxCK.Kernel.Rules.Inversion
public import IxCK.Kernel.Verify.Utf8Nat
import all IxCK.Kernel.PropWhen

public section

/-!
# Soundness of `ConIx-KHM` Fast-Path Type Inference & Conversion (`IxCK.ConIx.Verify.FastSound`)

Machine-checked soundness proofs for Module 6 of `ConIx-KHM` (`Ix 0.6.0` "Bourbaki"):
Composes Modules 1–5 (`EpochTable`, `BVarMask`, `NonProofMask`, `RenameFVar`, `MachineRed`)
to prove that whenever `checkTypeFast` or `checkValTaskFast` returns `1` (`acceptVerdict32`)
on a well-formed `ConIxWorker`, the corresponding translated `IxCK` terms satisfy
`Ix.Kernel.Rules.{Annot, Infer, Red, DefEq}` at the declaration's prefix environment `< declLimit`!
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.ConIx.ScopedFVarTable (OccFVarExpr renFVarExpr)
open Ix.Kernel (Env Expr Key Level LevelParam Literal BinderMeta ConstantInfo ConstantVal
  RecRule ProjEntry PropWhen EnvExt StoreClosed unfoldDefinition natLitSupported
  strLitSupported natOpStored natOpResult natLitToConstructor strLitToConstructor rawNatLit?
  piResidual recFireComparands isProofFast isUnitLikeTy typeSortPW
  natName natZeroName natSuccName natAddName stringName stringOfListName
  listNilName listConsName charName charOfNatName punitName)
open Ix.Kernel.Rules (Grade FireSem Annot Infer Red DefEq Certs DefEqList
  natAddTyOk natOffsetOf natOffsetAdd natOffsetStep)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## 1. `FastEnvSim`, `packPair30_denotes_eq`, `renCanon`, & `KhmRules` Algebra -/

/-- Environment simulation contract for `FastSound`: extends `EnvSim` with:
1. `keyInj`: distinct installed `ConstId`s map to distinct `Ix.Kernel.Key`s,
2. `envClosed`: Phase-A `ce` is self-closed (every Phase-A node points only to Phase-A children,
   preserving `ArenaInv` and Phase-A `ExprDenotes` across `O(1)` `resetSession`). -/
structure FastEnvSim (ce : ConIxEnv) (envAt : UInt32 → Env .anon) extends EnvSim ce envAt where
  keyInj    : ∀ {c₁ c₂ : ConstId}, c₁.toNat < ce.consts.size → c₂.toNat < ce.consts.size →
    ce.keyOfCid c₁ = ce.keyOfCid c₂ → c₁ = c₂
  envClosed : ArenaLvlClosed (ConIxArena.ofEnv ce 64 64) ∧ ArenaExprClosed (ConIxArena.ofEnv ce 64 64)

/-- The set of raw canonical `fvarId`s currently on `t.activeStack[0 .. activeDepth)`. -/
@[expose] def ActiveSet (t : ScopedFVarTable) (v : Nat) : Prop :=
  ∃ m, m < t.activeDepth.toNat ∧ (t.activeStack[m]!).toNat = v

/-- Static well-orderedness of `fvar` domains (every `fvar` in the domain of `.fvar i ty` is `< i`). -/
@[expose] def FVarsSelfOrdered (e : Expr .anon) : Prop :=
  FVarsOrdered (fun _ => True) e

/-- Every raw `fvar` occurring in `e₁` also occurs in `e₂`. -/
@[expose] def FVarsSub (e₁ e₂ : Expr .anon) : Prop :=
  ∀ v : Nat, OccFVarExpr e₁ v → OccFVarExpr e₂ v

/-- Session-invariant canonical sequential renaming of `zeta E` via `canonDepth t`. -/
@[expose] def renCanon (t : ScopedFVarTable) (E : Expr .anon) : Expr .anon :=
  renFVarExpr (canonDepth t) (zeta E)

/-- Well-scopedness of an expression relative to the currently active binder stack `t`:
every `fvar` in `E` (including inside `letE` annotations/values) is active on `t.activeStack`
and domains are self-ordered. -/
@[expose] def ActiveExpr (t : ScopedFVarTable) (E : Expr .anon) : Prop :=
  FVarsOrdered (ActiveSet t) E

/-- Canonical-domain `KhmRed` modulo `LevelEquivExpr` (inputs already `NoLetE` & renamed). -/
@[expose] def KhmRedLE_C (env : Env .anon) (d : Nat) (E₁ E₂ : Expr .anon) : Prop :=
  ∃ K : Expr .anon, KhmRed env d E₁ K ∧ LevelEquivExpr K E₂

/-- Canonical-domain `KhmInfer` modulo `LevelEquivExpr` (inputs already `NoLetE` & renamed). -/
@[expose] def KhmInferLE_C (env : Env .anon) (g : Grade) (d : Nat) (E T : Expr .anon) : Prop :=
  ∃ K : Expr .anon, KhmInfer env g d E K ∧ LevelEquivExpr K T

/-! ### 1.1 Small Boolean, Bitwise, & `packPair30` Handle-Equivalence Helpers -/

theorem u32_eq_of_toNat_eq_fs {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u32_sub_toNat_fs {a b : UInt32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt32.toNat_sub_of_le a b (UInt32.le_iff_toNat_le.mpr h)

theorem u32_ofNat_toNat_fs {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem u32_add_toNat_fs {a b : UInt32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

theorem ite_true_fs {α : Sort _} (t e : α) : (if true = true then t else e) = t := rfl
theorem ite_false_fs {α : Sort _} (t e : α) : (if false = true then t else e) = e := rfl

theorem u32Max_spec_fs (a b : UInt32) :
    a.toNat ≤ (u32Max a b).toNat ∧ b.toNat ≤ (u32Max a b).toNat ∧
    (u32Max a b = a ∨ u32Max a b = b) := by
  unfold u32Max
  cases h : u32Le a b with
  | true =>
    rw [ite_true_fs]
    exact ⟨(u32Le_eq_true _ _).mp h, Nat.le_refl _, Or.inr rfl⟩
  | false =>
    rw [ite_false_fs]
    have hlt : b.toNat < a.toNat := by
      by_cases h0 : b.toNat < a.toNat
      · exact h0
      · exfalso; rw [(u32Le_eq_true _ _).mpr (by omega)] at h; exact Bool.noConfusion h
    exact ⟨Nat.le_refl _, by omega, Or.inl rfl⟩

theorem u32Max_le_fs {a b c : UInt32} (ha : a.toNat ≤ c.toNat) (hb : b.toNat ≤ c.toNat) :
    (u32Max a b).toNat ≤ c.toNat := by
  rcases (u32Max_spec_fs a b).2.2 with h | h <;> rw [h] <;> assumption

theorem ite_elim_fs {α : Sort _} {P : α → Prop} {b : Bool} {t e : α}
    (ht : b = true → P t) (he : b = false → P e) : P (if b = true then t else e) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

theorem ite_not_elim_fs {α : Sort _} {P : α → Prop} {b : Bool} {t e : α}
    (hf : b = false → P t) (ht : b = true → P e) : P (if (!b) = true then t else e) := by
  cases b with
  | true => exact ht rfl
  | false => exact hf rfl

private theorem ite_prod_elim_fs {α β : Sort _} {P : α → β → Prop} {b : Bool} {t e : α × β}
    (ht : b = true → P t.1 t.2) (he : b = false → P e.1 e.2) :
    (let (x, y) := if b = true then t else e; P x y) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

private theorem ite_prod_not_elim_fs {α β : Sort _} {P : α → β → Prop} {b : Bool} {t e : α × β}
    (hf : b = false → P t.1 t.2) (ht : b = true → P e.1 e.2) :
    (let (x, y) := if (!b) = true then t else e; P x y) := by
  cases b with
  | true => exact ht rfl
  | false => exact hf rfl

private def Prod2Post {α β : Type _} (Q : α → β → Prop) (p : α × β) : Prop :=
  Q p.1 p.2

theorem prod_casesOn_mk_fs {α β γ : Type _} (a : α) (b : β) (k : α → β → γ) :
    Prod.casesOn (motive := fun _ => γ) (a, b) k = k a b := rfl

theorem prod_fst_mk_fs {α β : Type _} (a : α) (b : β) : (a, b).1 = a := rfl
theorem prod_snd_mk_fs {α β : Type _} (a : α) (b : β) : (a, b).2 = b := rfl

theorem isSentinel32_fallback_fs : isSentinel32 fallbackSentinel32 = true := by decide
private theorem isSentinel32_notFound_fs : isSentinel32 notFound32 = true := by decide

theorem bvarBound_zero_of_exprMaskClosed {a : ConIxArena} (hi : ArenaInv a)
    {e : ExprId} {E : Expr .anon} (hE : ExprDenotes a e E) (hcl : exprMaskClosed a e = true) :
    E.bvarBound = 0 :=
  Nat.le_zero.mp ((looseBVarsBounded_iff_bvarBound_le E 0).mp
    (maskIsClosed_looseBVarsBounded (hi.metaOk hE).mask hcl))

private theorem bvarBound_getAppArgs_zero : ∀ {e : Expr .anon}, e.bvarBound = 0 →
    ∀ a ∈ e.getAppArgs, a.bvarBound = 0
  | .app f x, h, a, ha => by
    simp only [Expr.bvarBound, Nat.max_eq_zero_iff] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha
    rcases ha with h1 | rfl
    · exact bvarBound_getAppArgs_zero h.1 a h1
    · exact h.2
  | .bvar _, _, _, ha | .fvar _ _, _, _, ha | .sort _, _, _, ha | .const _ _, _, _, ha
  | .lam _ _ _, _, _, ha | .forallE _ _ _, _, _, ha | .letE _ _ _ _, _, _, ha
  | .lit _, _, _, ha | .proj _ _ _, _, _, ha => by simp [Expr.getAppArgs] at ha

private theorem exprDenotes_of_same_slot_fs {a : ConIxArena} {e f : ExprId} {E : Expr .anon}
    (hf : RealExprHandle a f)
    (hi : a.exprInfo f = a.exprInfo e) (h0 : a.exprArg0 f = a.exprArg0 e)
    (h1 : a.exprArg1 f = a.exprArg1 e) (hd : ExprDenotes a e E) : ExprDenotes a f E := by
  have ht : a.exprTag f = a.exprTag e := by unfold ConIxArena.exprTag; rw [hi]
  have hpw : a.exprPwCode f = a.exprPwCode e := by unfold ConIxArena.exprPwCode; rw [hi]
  cases hd with
  | bvar _ ht' ha0' => exact .bvar hf (ht.trans ht') (h0.trans ha0')
  | fvar _ ht' ha0' ha1' hty => exact .fvar hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hty
  | sort _ ht' ha0' hu => exact .sort hf (ht.trans ht') (h0.trans ha0') hu
  | const0 _ ht' ha0' => exact .const0 hf (ht.trans ht') (h0.trans ha0')
  | const1 _ ht' ha0' ha1' hu => exact .const1 hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hu
  | const _ ht' ha0' ha1' hsl hlen hus =>
    exact .const hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hsl hlen hus
  | app _ ht' ha0' ha1' hF hX => exact .app hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hF hX
  | lam _ ht' ha0' ha1' hD hB =>
    rw [← hpw]; exact .lam hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hD hB
  | forallE _ ht' ha0' ha1' hD hB =>
    rw [← hpw]; exact .forallE hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hD hB
  | letE _ ht' ha0' ha1' hex hx0 hx1 hT hV hB =>
    exact .letE hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hex hx0 hx1 hT hV hB
  | natImm _ ht' ha0' ha1' => exact .natImm hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1')
  | natBig _ ht' ha0' hnat => exact .natBig hf (ht.trans ht') (h0.trans ha0') hnat
  | strLit _ ht' ha0' ha1' hstr =>
    have hs : a.strLitToString f = a.strLitToString e := by
      unfold ConIxArena.strLitToString; rw [h0, h1]
    rw [← hs]; exact .strLit hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hstr
  | proj _ ht' ha0' ha1' hex hx0 hx1 hS =>
    exact .proj hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hex hx0 hx1 hS

private theorem u32_and_handleMag_sub (x m : UInt32) (hsub : handleMagMask32 &&& m = m) :
    (x &&& handleMagMask32) &&& m = x &&& m := by
  apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
  have hm := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) hsub
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and] at hm ⊢
  rw [Bool.and_assoc, hm]

private theorem u32_and_handleMag_eq_of_lt {x : UInt32} (hx : x.toNat < 2 ^ 30) :
    x &&& handleMagMask32 = x := by
  apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and]
  by_cases h30 : i < 30
  · have hm : handleMagMask32.toBitVec.getLsbD i = true := by
      rw [BitVec.getLsbD, UInt32.toNat_toBitVec, show handleMagMask32.toNat = 2 ^ 30 - 1 by decide,
          Nat.testBit_two_pow_sub_one]
      exact decide_eq_true h30
    rw [hm, Bool.and_true]
  · have hz : x.toBitVec.getLsbD i = false := by
      rw [BitVec.getLsbD, UInt32.toNat_toBitVec]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hz, Bool.false_and]

private theorem isScratchHandle_and_idx_of_mag_eq {e₁ e₂ : ExprId}
    (h : e₁ &&& handleMagMask32 = e₂ &&& handleMagMask32) :
    isScratchHandle e₁ = isScratchHandle e₂ ∧ scratchIndex e₁ = scratchIndex e₂ := by
  have hsf : e₁ &&& scratchFlag32 = e₂ &&& scratchFlag32 := by
    rw [← u32_and_handleMag_sub e₁ scratchFlag32 (by decide),
        ← u32_and_handleMag_sub e₂ scratchFlag32 (by decide), h]
  have hsi : e₁ &&& scratchIdxMask32 = e₂ &&& scratchIdxMask32 := by
    rw [← u32_and_handleMag_sub e₁ scratchIdxMask32 (by decide),
        ← u32_and_handleMag_sub e₂ scratchIdxMask32 (by decide), h]
  exact ⟨by unfold isScratchHandle; rw [hsf], by unfold scratchIndex; rw [hsi]⟩

theorem exprDenotes_of_mag_eq {a : ConIxArena} (hi : ArenaInv a) {e₁ e₂ : ExprId} {E : Expr .anon}
    (h1 : ExprDenotes a e₁ E) (hr2 : RealExprHandle a e₂)
    (hmag : e₁ &&& handleMagMask32 = e₂ &&& handleMagMask32) :
    ExprDenotes a e₂ E := by
  have ⟨hsEq, hiEq⟩ := isScratchHandle_and_idx_of_mag_eq hmag
  cases hs : isScratchHandle e₁ with
  | true =>
    have hs2 : isScratchHandle e₂ = true := hsEq.symm.trans hs
    refine exprDenotes_of_same_slot_fs hr2 ?_ ?_ ?_ h1
    · unfold ConIxArena.exprInfo; simp [hs, hs2, hiEq]
    · unfold ConIxArena.exprArg0; simp [hs, hs2, hiEq]
    · unfold ConIxArena.exprArg1; simp [hs, hs2, hiEq]
  | false =>
    have hs2 : isScratchHandle e₂ = false := hsEq.symm.trans hs
    have hr1 := h1.real
    unfold RealExprHandle at hr1 hr2
    simp only [hs, hs2, Bool.false_eq_true, ↓reduceIte] at hr1 hr2
    have hmax := hi.envMax
    have hmaxVal : maxPhaseAHandles = 2 ^ 29 := by decide
    have he1Lt : e₁.toNat < 2 ^ 30 := by omega
    have he2Lt : e₂.toNat < 2 ^ 30 := by omega
    rw [u32_and_handleMag_eq_of_lt he1Lt, u32_and_handleMag_eq_of_lt he2Lt] at hmag
    exact hmag ▸ h1

theorem packPair30_mag_eq {a₁ b₁ a₂ b₂ : UInt32}
    (h : packPair30 a₁ b₁ = packPair30 a₂ b₂) :
    a₁ &&& handleMagMask32 = a₂ &&& handleMagMask32 ∧
    b₁ &&& handleMagMask32 = b₂ &&& handleMagMask32 := by
  have hnat := congrArg UInt64.toNat h
  rw [packPair30_toNat, packPair30_toNat] at hnat
  have hlt : ∀ x : UInt32, (x &&& handleMagMask32).toNat < 2 ^ 30 := fun x => by
    have hle : (x &&& handleMagMask32).toNat ≤ handleMagMask32.toNat := Nat.and_le_right
    have hm : handleMagMask32.toNat = 2 ^ 30 - 1 := by decide
    omega
  have ha1 := hlt a₁; have hb1 := hlt b₁; have ha2 := hlt a₂; have hb2 := hlt b₂
  exact ⟨u32_eq_of_toNat_eq_fs (by omega), u32_eq_of_toNat_eq_fs (by omega)⟩

theorem packPair30_denotes_eq {a : ConIxArena} (hi : ArenaInv a)
    {x₁ y₁ x₂ y₂ : ExprId} {X₁ Y₁ X₂ Y₂ : Expr .anon}
    (hx1 : ExprDenotes a x₁ X₁) (hy1 : ExprDenotes a y₁ Y₁)
    (hx2 : ExprDenotes a x₂ X₂) (hy2 : ExprDenotes a y₂ Y₂)
    (heq : packPair30 x₁ y₁ = packPair30 x₂ y₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ := by
  have ⟨hmX, hmY⟩ := packPair30_mag_eq heq
  exact ⟨(exprDenotes_of_mag_eq hi hx1 hx2.real hmX).det hx2,
         (exprDenotes_of_mag_eq hi hy1 hy2.real hmY).det hy2⟩

theorem packDefEqKey_cases (x y : ExprId) :
    (packDefEqKey x y = packPair30 x y) ∨ (packDefEqKey x y = packPair30 y x) := by
  unfold packDefEqKey
  cases u32Le x y <;> simp

theorem packDefEqKey_and_keyMask63 (x y : ExprId) :
    packDefEqKey x y &&& keyMask63 = packDefEqKey x y := by
  rcases packDefEqKey_cases x y with h | h <;> rw [h, packPair30_and_keyMask63]

/-! ### 1.2 `FVarsOrdered`, `ActiveExpr`, `renCanon`, & `KhmRules` Combinators -/

theorem fVarsOrdered_iff_in_and_self {md : Ix.Kernel.Mode} {S : Nat → Prop} {e : Expr md} :
    FVarsOrdered S e ↔ (∀ v, OccFVarExpr e v → S v) ∧ FVarsOrdered (fun _ => True) e := by
  induction e generalizing S with
  | bvar _ | sort _ | const _ _ | lit _ =>
    exact ⟨fun _ => ⟨fun _ h => False.elim h, trivial⟩, fun _ => trivial⟩
  | fvar i ty ih =>
    constructor
    · rintro ⟨hSi, hty⟩
      have h1 := (@ih (fun j => S j ∧ j < i)).mp hty
      refine ⟨fun v hv => ?_, trivial, (@ih (fun j => True ∧ j < i)).mpr ⟨fun v hv => ⟨trivial, (h1.1 v hv).2⟩, h1.2⟩⟩
      rcases hv with rfl | hv
      · exact hSi
      · exact (h1.1 v hv).1
    · rintro ⟨hin, _, hty⟩
      have h1 := (@ih (fun j => True ∧ j < i)).mp hty
      exact ⟨hin i (Or.inl rfl),
        (@ih (fun j => S j ∧ j < i)).mpr ⟨fun v hv => ⟨hin v (Or.inr hv), (h1.1 v hv).2⟩, h1.2⟩⟩
  | app _ _ ih1 ih2 =>
    constructor
    · rintro ⟨h1, h2⟩
      have ⟨a1, b1⟩ := (@ih1 S).mp h1; have ⟨a2, b2⟩ := (@ih2 S).mp h2
      exact ⟨fun v hv => hv.elim (a1 v) (a2 v), b1, b2⟩
    · rintro ⟨hin, b1, b2⟩
      exact ⟨(@ih1 S).mpr ⟨fun v hv => hin v (Or.inl hv), b1⟩,
             (@ih2 S).mpr ⟨fun v hv => hin v (Or.inr hv), b2⟩⟩
  | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    constructor
    · rintro ⟨h1, h2⟩
      have ⟨a1, b1⟩ := (@ih1 S).mp h1; have ⟨a2, b2⟩ := (@ih2 S).mp h2
      exact ⟨fun v hv => hv.elim (a1 v) (a2 v), b1, b2⟩
    · rintro ⟨hin, b1, b2⟩
      exact ⟨(@ih1 S).mpr ⟨fun v hv => hin v (Or.inl hv), b1⟩,
             (@ih2 S).mpr ⟨fun v hv => hin v (Or.inr hv), b2⟩⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    constructor
    · rintro ⟨h1, h2, h3⟩
      have ⟨a1, b1⟩ := (@ih1 S).mp h1; have ⟨a2, b2⟩ := (@ih2 S).mp h2; have ⟨a3, b3⟩ := (@ih3 S).mp h3
      exact ⟨fun v hv => by rcases hv with h | h | h; exact a1 v h; exact a2 v h; exact a3 v h, b1, b2, b3⟩
    · rintro ⟨hin, b1, b2, b3⟩
      exact ⟨(@ih1 S).mpr ⟨fun v hv => hin v (Or.inl hv), b1⟩,
             (@ih2 S).mpr ⟨fun v hv => hin v (Or.inr (Or.inl hv)), b2⟩,
             (@ih3 S).mpr ⟨fun v hv => hin v (Or.inr (Or.inr hv)), b3⟩⟩
  | proj _ _ _ ih => exact ih

theorem fVarsOrdered_of_sub {S : Nat → Prop} {e₁ e₂ : Expr .anon}
    (he₂ : FVarsOrdered S e₂) (hsub : FVarsSub e₁ e₂) (hself : FVarsSelfOrdered e₁) :
    FVarsOrdered S e₁ :=
  fVarsOrdered_iff_in_and_self.mpr ⟨fun v hv => fVarsOrdered_to_fVarsIn he₂ v (hsub v hv), hself⟩

theorem fVarsSub_refl (e : Expr .anon) : FVarsSub e e := fun _ h => h

theorem fVarsSub_trans {e₁ e₂ e₃ : Expr .anon} (h1 : FVarsSub e₁ e₂) (h2 : FVarsSub e₂ e₃) :
    FVarsSub e₁ e₃ := fun v hv => h2 v (h1 v hv)

theorem fVarsSub_of_fVarsOrdered_in {e₁ e₂ : Expr .anon}
    (h : FVarsOrdered (OccFVarExpr e₂) e₁) : FVarsSub e₁ e₂ ∧ FVarsSelfOrdered e₁ :=
  fVarsOrdered_iff_in_and_self.mp h

theorem fVarsOrdered_min {d₁ d₂ : Nat} {e : Expr .anon}
    (h1 : FVarsOrdered (· < d₁) e) (h2 : FVarsOrdered (· < d₂) e) :
    FVarsOrdered (· < min d₁ d₂) e := by
  have ⟨a1, s1⟩ := fVarsOrdered_iff_in_and_self.mp h1
  have ⟨a2, _⟩ := fVarsOrdered_iff_in_and_self.mp h2
  exact fVarsOrdered_iff_in_and_self.mpr ⟨fun v hv => Nat.lt_min.mpr ⟨a1 v hv, a2 v hv⟩, s1⟩

theorem occFVarExpr_levelEquiv {e₁ e₂ : Expr .anon} (h : LevelEquivExpr e₁ e₂) :
    ∀ v, OccFVarExpr e₁ v ↔ OccFVarExpr e₂ v := by
  induction h with
  | bvar | sort _ | const _ | lit => intro _; exact Iff.rfl
  | fvar _ ih => intro v; simp [OccFVarExpr, ih v]
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => intro v; simp [OccFVarExpr, ih1 v, ih2 v]
  | proj _ ih => intro v; exact ih v

theorem fVarsOrdered_levelEquiv {S : Nat → Prop} {e₁ e₂ : Expr .anon} (h : LevelEquivExpr e₁ e₂) :
    FVarsOrdered S e₁ ↔ FVarsOrdered S e₂ := by
  induction h generalizing S with
  | bvar | sort _ | const _ | lit => exact Iff.rfl
  | fvar _ ih => exact and_congr Iff.rfl ih
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => exact and_congr ih1 ih2
  | proj _ ih => exact ih

theorem activeSet_lt_nextFVarId {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep)
    {v : Nat} (hv : ActiveSet t v) : 0 < v ∧ v < t.nextFVarId.toNat := by
  rcases hv with ⟨m, hm, rfl⟩
  exact hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m hm

theorem canonDepth_strictMono_active {t : ScopedFVarTable} {ep : UInt32}
    (hsv : t.ScopeValid ep) (hac : ActiveChainExact t) {i j : Nat}
    (hi : ActiveSet t i) (hj : ActiveSet t j) (hji : j < i) :
    canonDepth t j < canonDepth t i := by
  rcases hi with ⟨mi, hmi, rfl⟩
  rcases hj with ⟨mj, hmj, rfl⟩
  rw [canonDepth_active hsv hac mi hmi, canonDepth_active hsv hac mj hmj]
  have hsa := hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases hlt : mj < mi
  · exact hlt
  · by_cases heq : mj = mi
    · subst heq; omega
    · have := hsa mi mj (by omega) hmj; omega

theorem canonDepth_lt_activeDepth {t : ScopedFVarTable} {ep : UInt32}
    (hsv : t.ScopeValid ep) (hac : ActiveChainExact t) {v : Nat} (hv : ActiveSet t v) :
    canonDepth t v < t.activeDepth.toNat := by
  rcases hv with ⟨m, hm, rfl⟩
  rw [canonDepth_active hsv hac m hm]; exact hm

private theorem fVarsOrdered_liftLooseBVars_fs {S : Nat → Prop} (n : Nat) :
    ∀ (c : Nat) {e : Expr .anon}, FVarsOrdered S e → FVarsOrdered S (Expr.liftLooseBVars n c e) := by
  intro c e
  induction e generalizing c with
  | bvar i => intro _; unfold Expr.liftLooseBVars; split <;> trivial
  | fvar _ _ _ => intro h; exact h
  | sort _ | const _ _ | lit _ => intro _; trivial
  | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 c h1, ih2 c h2⟩
  | lam _ _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 c h1, ih2 (c + 1) h2⟩
  | forallE _ _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 c h1, ih2 (c + 1) h2⟩
  | letE _ _ _ _ ih1 ih2 ih3 => intro ⟨h1, h2, h3⟩; exact ⟨ih1 c h1, ih2 c h2, ih3 (c + 1) h3⟩
  | proj _ _ _ ih => intro h; exact ih c h

private theorem fVarsOrdered_instantiate1Lift_fs {S : Nat → Prop} {v : Expr .anon}
    (hv : FVarsOrdered S v) :
    ∀ (k : Nat) {e : Expr .anon}, FVarsOrdered S e → FVarsOrdered S (e.instantiate1Lift v k) := by
  intro k e
  induction e generalizing k with
  | bvar i =>
    intro _
    unfold Expr.instantiate1Lift
    split
    · exact fVarsOrdered_liftLooseBVars_fs k 0 hv
    · split <;> trivial
  | fvar _ _ _ => intro h; exact h
  | sort _ | const _ _ | lit _ => intro _; trivial
  | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 k h1, ih2 k h2⟩
  | lam _ _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 k h1, ih2 (k + 1) h2⟩
  | forallE _ _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 k h1, ih2 (k + 1) h2⟩
  | letE _ _ _ _ ih1 ih2 ih3 => intro ⟨h1, h2, h3⟩; exact ⟨ih1 k h1, ih2 k h2, ih3 (k + 1) h3⟩
  | proj _ _ _ ih => intro h; exact ih k h

theorem fVarsOrdered_zeta {S : Nat → Prop} {e : Expr .anon} (h : FVarsOrdered S e) :
    FVarsOrdered S (zeta e) := by
  induction e generalizing S with
  | bvar _ | sort _ | const _ _ | lit _ => trivial
  | fvar _ _ ih => exact ⟨h.1, ih h.2⟩
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ _ _ ih2 ih3 =>
    simp only [zeta]
    exact fVarsOrdered_instantiate1Lift_fs (ih2 h.2.1) 0 (ih3 h.2.2)
  | proj _ _ _ ih => exact ih h

theorem fVarsOrdered_mkAppN_iff_fs {S : Nat → Prop} :
    ∀ (f : Expr .anon) (as : List (Expr .anon)),
      FVarsOrdered S (Expr.mkAppN f as) ↔ FVarsOrdered S f ∧ ∀ a ∈ as, FVarsOrdered S a
  | f, [] => by simp [Expr.mkAppN]
  | f, a :: as => by
    rw [Expr.mkAppN, fVarsOrdered_mkAppN_iff_fs (.app f a) as]
    constructor
    · rintro ⟨⟨hf, ha⟩, hrest⟩
      refine ⟨hf, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ha
      · exact hrest x hmem
    · rintro ⟨hf, hall⟩
      exact ⟨⟨hf, hall a (List.Mem.head _)⟩, fun x hx => hall x (List.Mem.tail _ hx)⟩

theorem activeExpr_renCanon_ordered {t : ScopedFVarTable} {ep : UInt32}
    (hsv : t.ScopeValid ep) (hac : ActiveChainExact t) {E : Expr .anon} (hE : ActiveExpr t E) :
    FVarsOrdered (· < t.activeDepth.toNat) (renCanon t E) := by
  unfold renCanon
  rw [renFVarExpr_eq_renFV]
  exact fVarsOrdered_renFV (fun _ hv => canonDepth_lt_activeDepth hsv hac hv)
    (fun _ _ hi hj hji => canonDepth_strictMono_active hsv hac hi hj hji) (fVarsOrdered_zeta hE)

theorem activeExpr_in_session {t : ScopedFVarTable} {ep : UInt32}
    (hsv : t.ScopeValid ep) {E : Expr .anon} (hE : ActiveExpr t E) :
    FVarsOrdered (fun u => 0 < u ∧ u < t.nextFVarId.toNat) E :=
  fVarsOrdered_mono (fun _ hv => activeSet_lt_nextFVarId hsv hv) hE

theorem renCanon_noLetE (t : ScopedFVarTable) (E : Expr .anon) : NoLetE (renCanon t E) := by
  unfold renCanon; rw [renFVarExpr_eq_renFV]
  have aux : ∀ e : Expr .anon, NoLetE e → NoLetE (e.renFV (canonDepth t)) := by
    intro e; induction e with
    | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
    | fvar _ _ ih => intro h; exact ih h
    | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
      intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
    | letE _ _ _ _ => intro h; exact False.elim h
    | proj _ _ _ ih => intro h; exact ih h
  exact aux (zeta E) (noLetE_zeta E)

theorem khmRedLE_to_canon {env : Env .anon} (hsc : StoreClosed env)
    {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) (hac : ActiveChainExact t)
    {E Out : Expr .anon} (hE : ActiveExpr t E)
    (hred : KhmRedLE env t.nextFVarId.toNat E Out) :
    KhmRedLE_C env t.activeDepth.toNat (renCanon t E) (renCanon t Out) := by
  obtain ⟨K, hK, hKle⟩ := hred
  have hEZ : FVarsOrdered (ActiveSet t) (zeta E) := fVarsOrdered_zeta hE
  have hKO : FVarsOrdered (ActiveSet t) K :=
    khmRed_fVarsOrdered hsc hK (fun _ hv => (activeSet_lt_nextFVarId hsv hv).2) hEZ
  have hK' : KhmRed env t.nextFVarId.toNat (renFVarExpr (fun x => x) (zeta E))
      (renFVarExpr (fun x => x) K) := by
    rw [renFVarExpr_eq_renFV, renFVarExpr_eq_renFV,
        Expr.renFV_of_id (fun _ => rfl), Expr.renFV_of_id (fun _ => rfl)]
    exact hK
  have hRc : KhmRed env t.activeDepth.toNat (renFVarExpr (canonDepth t) (zeta E))
      (renFVarExpr (canonDepth t) K) :=
    khmRed_renFVar_two (EnvExt.refl _) hsc
      (fun _ _ _ _ h => h)
      (fun _ hv => (activeSet_lt_nextFVarId hsv hv).2)
      (fun _ hv => canonDepth_lt_activeDepth hsv hac hv)
      (fun _ _ _ _ h => h) hEZ hKO hK'
  refine ⟨renFVarExpr (canonDepth t) K, hRc, ?_⟩
  unfold renCanon; rw [renFVarExpr_eq_renFV, renFVarExpr_eq_renFV]
  exact LevelEquivExpr.renFV (canonDepth t) hKle

theorem khmRedLE_C_refl {env : Env .anon} {d : Nat} {E : Expr .anon} (hnl : NoLetE E) :
    KhmRedLE_C env d E E :=
  ⟨E, .refl, noLetE_levelEquiv_refl hnl⟩

theorem khmRedLE_C_trans {env : Env .anon} (hnl : StoreNoLetE env) {d : Nat} {E₁ E₂ E₃ : Expr .anon}
    (h1 : KhmRedLE_C env d E₁ E₂) (h2 : KhmRedLE_C env d E₂ E₃) :
    KhmRedLE_C env d E₁ E₃ := by
  obtain ⟨K₁, hr1, hle1⟩ := h1
  obtain ⟨K₂, hr2, hle2⟩ := h2
  obtain ⟨K₃, hle3, hr3⟩ := khmRed_levelEquiv hnl hr2 hle1.symm
  exact ⟨K₃, .trans hr1 hr3, hle3.symm.trans hle2⟩

theorem khmRedLE_C_lower_lift {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env)
    {p d₁ d₂ : Nat} (h1 : p ≤ d₁) (h2 : p ≤ d₂) {E₁ E₂ : Expr .anon}
    (he : FVarsOrdered (· < p) E₁) (hr : KhmRedLE_C env d₁ E₁ E₂) :
    KhmRedLE_C env' d₂ E₁ E₂ := by
  obtain ⟨K, hK, hKle⟩ := hr
  exact ⟨K, (khmRed_lower_lift hExt hsc h1 h2 he hK).2, hKle⟩

theorem khmInferLE_C_lower_lift {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env)
    {g : Grade} {p d₁ d₂ : Nat} (h1 : p ≤ d₁) (h2 : p ≤ d₂) {E T : Expr .anon}
    (he : FVarsOrdered (· < p) E) (hi : KhmInferLE_C env g d₁ E T) :
    KhmInferLE_C env' g d₂ E T := by
  obtain ⟨K, hK, hKle⟩ := hi
  exact ⟨K, (khmInfer_lower_lift hExt hsc h1 h2 he hK).2, hKle⟩

theorem khmRedLE_C_to_defEq {env : Env .anon} {d : Nat} {E₁ E₂ : Expr .anon}
    (hr : KhmRedLE_C env d E₁ E₂) : KhmDefEq env d E₁ E₂ := by
  obtain ⟨K, hK, hKle⟩ := hr
  exact .redL hK hKle.to_khmDefEq

theorem khmRedLE_C_defEq_left {env : Env .anon} (hnl : StoreNoLetE env) {d : Nat}
    {A A' B : Expr .anon} (hr : KhmRedLE_C env d A A') (hd : KhmDefEq env d A' B)
    (hB : NoLetE B) : KhmDefEq env d A B := by
  obtain ⟨K, hK, hKle⟩ := hr
  exact .redL hK (khmDefEq_levelEquiv hnl hd hKle.symm (noLetE_levelEquiv_refl hB))

theorem khmRedLE_C_defEq_right {env : Env .anon} (hnl : StoreNoLetE env) {d : Nat}
    {A B B' : Expr .anon} (hr : KhmRedLE_C env d B B') (hd : KhmDefEq env d A B')
    (hA : NoLetE A) : KhmDefEq env d A B :=
  .symm (khmRedLE_C_defEq_left hnl hr (.symm hd) hA)

theorem khmRed_sort_inv {env : Env .anon} :
    ∀ {d : Nat} {e₁ e₂ : Expr .anon}, KhmRed env d e₁ e₂ →
      ∀ {u : Level}, e₁ = .sort u → e₂ = .sort u
  | _, _, _, .refl, _, h => h
  | _, _, _, .trans h1 h2, _, h => khmRed_sort_inv h2 (khmRed_sort_inv h1 h)
  | _, _, _, .appFn _, _, h | _, _, _, .projArg _, _, h
  | _, _, _, .betaGate _, _, h | _, _, _, .beta _ _, _, h
  | _, _, _, .natLit _, _, h | _, _, _, .strLit _, _, h | _, _, _, .natSucc _ _ _, _, h
  | _, _, _, .natPred _ _ _, _, h | _, _, _, .natOp _ _ _ _ _ _ _, _, h
  | _, _, _, .natAddSucc _ _, _, h | _, _, _, .natAddZero _ _ _ _, _, h
  | _, _, _, .proj _ _ _ _ _ _ _ _, _, h => nomatch h
  | _, _, _, .delta hu, _, h => by subst h; simp [unfoldDefinition, Expr.getAppFn] at hu
  | _, _, _, .iota hfn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, _, h => by subst h; simp [Expr.getAppFn] at hfn

theorem zeronessOf_imax (u v : Level) : Level.zeronessOf (.imax u v) = Level.zeronessOf v := by
  rw [PropWhen.eq_iff_holds]
  intro φ
  rw [PropWhen.zeronessOf_sound, PropWhen.zeronessOf_sound]
  simp only [Level.eval]
  by_cases hv : Level.eval φ v = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    have hne : max (Level.eval φ u) (Level.eval φ v) ≠ 0 := by omega
    have h1 : (max (Level.eval φ u) (Level.eval φ v) == 0) = false := by
      cases h : Nat.beq (max (Level.eval φ u) (Level.eval φ v)) 0 with
      | false => exact h
      | true => exact absurd (Nat.eq_of_beq_eq_true h) hne
    have h2 : (Level.eval φ v == 0) = false := by
      cases h : Nat.beq (Level.eval φ v) 0 with
      | false => exact h
      | true => exact absurd (Nat.eq_of_beq_eq_true h) hv
    exact h1.trans h2.symm

theorem khmInfer_lam_pw_of_sort {env : Env .anon} {g : Grade} {d : Nat}
    {Body Ty Bt Btt : Expr .anon} {v : Level} {pwI : PropWhen}
    (hbt : KhmInferLE_C env g (d + 1) (Body.instantiate1 (.fvar d Ty) 0) Bt)
    (hbtt : KhmInferLE_C env .io (d + 1) Bt Btt)
    (hrv : KhmRedLE_C env (d + 1) Btt (.sort v))
    (hlpw : Body.lamPw = some pwI) :
    Level.zeronessOf v = pwI := by
  cases Body with
  | lam ty2 b2 m2 =>
    simp only [Expr.lamPw, Option.some.injEq] at hlpw
    subst hlpw
    obtain ⟨BtK, hBtK, hBtLE⟩ := hbt
    simp only [Expr.instantiate1] at hBtK
    have hm2 : ∃ ty2' b2', BtK = .forallE ty2' b2' m2 := by
      cases hBtK with
      | lam _ _ _ _ _ _ _ => exact ⟨_, _, rfl⟩
      | lamPW _ _ _ _ _ => exact ⟨_, _, rfl⟩
    obtain ⟨ty2', b2', rfl⟩ := hm2
    cases hBtLE with
    | forallE _ _ =>
      obtain ⟨BttK, hBttK, hBttLE⟩ := hbtt
      have hu2v2 : ∃ u2 v2, BttK = .sort (.imax u2 v2) ∧ Level.zeronessOf v2 = m2.pw := by
        cases hBttK with
        | forallE _ _ _ _ hpw => exact ⟨_, _, rfl, hpw⟩
      obtain ⟨u2, v2, rfl, hpw2⟩ := hu2v2
      cases hBttLE with
      | sort hEq1 =>
        obtain ⟨Kv, hKv, hKvLE⟩ := hrv
        have hKvEq := khmRed_sort_inv hKv rfl
        subst hKvEq
        cases hKvLE with
        | sort hEq2 =>
          have hEq : LevelEquiv (.imax u2 v2) v := fun φ => (hEq1 φ).trans (hEq2 φ)
          rw [← levelEquiv_zeronessOf hEq, zeronessOf_imax, hpw2]
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    simp [Expr.lamPw] at hlpw

theorem khmRedLE_C_sort_inv {env : Env .anon} {d : Nat} {E : Expr .anon} {u : Level}
    (hr : KhmRedLE_C env d E (.sort u)) :
    ∃ u', KhmRed env d E (.sort u') ∧ LevelEquiv u' u := by
  obtain ⟨K, hK, hKle⟩ := hr
  cases hKle with
  | sort hu => exact ⟨_, hK, hu⟩

theorem khmRedLE_C_forallE_inv {env : Env .anon} {d : Nat} {E Dom Body : Expr .anon} {mb : BinderMeta}
    (hr : KhmRedLE_C env d E (.forallE Dom Body mb)) :
    ∃ Dom' Body', KhmRed env d E (.forallE Dom' Body' mb) ∧
      LevelEquivExpr Dom' Dom ∧ LevelEquivExpr Body' Body := by
  obtain ⟨K, hK, hKle⟩ := hr
  cases hKle with
  | forallE h1 h2 => exact ⟨_, _, hK, h1, h2⟩

theorem khmDefEq_mkAppN {env : Env .anon} {d : Nat} :
    ∀ {as bs : List (Expr .anon)} {f₁ f₂ : Expr .anon},
      KhmDefEq env d f₁ f₂ → KhmDefEqList env d as bs →
      KhmDefEq env d (Expr.mkAppN f₁ as) (Expr.mkAppN f₂ bs)
  | [], [], _, _, hf, .nil => hf
  | a :: as, b :: bs, f₁, f₂, hf, .cons ha hrest =>
    khmDefEq_mkAppN (as := as) (bs := bs) (f₁ := .app f₁ a) (f₂ := .app f₂ b) (.app hf ha) hrest

/-! ### 1.3 `instantiateList` / `wmInst1` / `wmInstEnv` Closed Commutation Lemmas -/

theorem instantiateList_cons_closed {a : Expr .anon} {vs : List (Expr .anon)}
    (ha : a.bvarBound = 0) (hvs : ∀ v ∈ vs, v.bvarBound = 0) :
    ∀ (e : Expr .anon) (k : Nat),
      e.instantiateList (a :: vs) k = (e.instantiateList vs (k + 1)).instantiate1 a k
  | .bvar i, k => by
    unfold Expr.instantiateList
    by_cases hlt : i < k
    · have hlt1 : i < k + 1 := by omega
      simp only [hlt, hlt1, ↓reduceIte]
      unfold Expr.instantiate1
      simp only [show ¬ (i = k) by omega, show ¬ (i > k) by omega, ↓reduceIte]
    · by_cases hik : i = k
      · subst hik
        have hlt1 : i < i + 1 := by omega
        simp only [Nat.lt_irrefl, hlt1, ↓reduceIte, Nat.sub_self, List.length_cons,
          Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, List.take_zero]
        rw [Expr.instantiateList_of_bvarBound_le a [] i (by omega)]
        simp [Expr.instantiate1]
      · have hng1 : ¬ (i < k + 1) := by omega
        simp only [hlt, hng1, ↓reduceIte, List.length_cons]
        by_cases hin : i - (k + 1) < vs.length
        · have hin' : i - k < vs.length + 1 := by omega
          simp only [hin, hin', ↓reduceDIte]
          have hsub : i - k = (i - (k + 1)) + 1 := by omega
          have hget : (a :: vs)[i - k]'hin' = vs[i - (k + 1)]'hin := by
            simp [hsub]
          rw [hget]
          have hbv : (vs[i - (k + 1)]'hin).bvarBound = 0 := hvs _ (List.getElem_mem hin)
          rw [Expr.instantiateList_of_bvarBound_le _ _ k (by omega),
              Expr.instantiateList_of_bvarBound_le _ _ (k + 1) (by omega),
              Expr.instantiate1_of_bvarBound_le _ _ k (by omega)]
        · have hin' : ¬ (i - k < vs.length + 1) := by omega
          simp only [hin, hin', ↓reduceDIte]
          unfold Expr.instantiate1
          have hne : ¬ (i - vs.length = k) := by omega
          have hgt : i - vs.length > k := by omega
          simp only [hne, hgt, ↓reduceIte, show i - (vs.length + 1) = i - vs.length - 1 by omega]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by
    simp [Expr.instantiateList, Expr.instantiate1]
  | .app f x, k => by
    simp only [Expr.instantiateList, Expr.instantiate1,
      instantiateList_cons_closed ha hvs f k, instantiateList_cons_closed ha hvs x k]
  | .lam t b _, k => by
    simp only [Expr.instantiateList, Expr.instantiate1,
      instantiateList_cons_closed ha hvs t k, instantiateList_cons_closed ha hvs b (k + 1)]
  | .forallE t b _, k => by
    simp only [Expr.instantiateList, Expr.instantiate1,
      instantiateList_cons_closed ha hvs t k, instantiateList_cons_closed ha hvs b (k + 1)]
  | .letE t v b _, k => by
    simp only [Expr.instantiateList, Expr.instantiate1,
      instantiateList_cons_closed ha hvs t k, instantiateList_cons_closed ha hvs v k,
      instantiateList_cons_closed ha hvs b (k + 1)]
  | .proj _ _ s, k => by
    simp only [Expr.instantiateList, Expr.instantiate1, instantiateList_cons_closed ha hvs s k]

theorem instantiateList_nil_fs : ∀ (e : Expr .anon) (k : Nat), e.instantiateList [] k = e
  | .bvar i, k => by
    unfold Expr.instantiateList
    by_cases hlt : i < k <;> simp [hlt]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by
    simp [Expr.instantiateList]
  | .app f x, k => by simp [Expr.instantiateList, instantiateList_nil_fs f k, instantiateList_nil_fs x k]
  | .lam t b _, k => by simp [Expr.instantiateList, instantiateList_nil_fs t k, instantiateList_nil_fs b (k + 1)]
  | .forallE t b _, k => by simp [Expr.instantiateList, instantiateList_nil_fs t k, instantiateList_nil_fs b (k + 1)]
  | .letE t v b _, k => by
    simp [Expr.instantiateList, instantiateList_nil_fs t k, instantiateList_nil_fs v k, instantiateList_nil_fs b (k + 1)]
  | .proj _ _ s, k => by simp [Expr.instantiateList, instantiateList_nil_fs s k]

theorem zeta_instantiateList_closed : ∀ {vs : List (Expr .anon)},
    (∀ v ∈ vs, v.bvarBound = 0) →
    ∀ (e : Expr .anon) (k : Nat),
      zeta (e.instantiateList vs k) = (zeta e).instantiateList (vs.map zeta) k
  | [], _, e, k => by simp [instantiateList_nil_fs]
  | a :: vs, hvs, e, k => by
    have ha : a.bvarBound = 0 := hvs a (List.Mem.head _)
    have hrest : ∀ v ∈ vs, v.bvarBound = 0 := fun v hv => hvs v (List.Mem.tail _ hv)
    have haZ : (zeta a).bvarBound = 0 := Nat.le_zero.mp (Nat.le_trans (bvarBound_zeta a) (by omega))
    have hrestZ : ∀ v ∈ vs.map zeta, v.bvarBound = 0 := by
      intro v hv; rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      exact Nat.le_zero.mp (Nat.le_trans (bvarBound_zeta w) (by rw [hrest w hw]; exact Nat.le_refl 0))
    rw [instantiateList_cons_closed ha hrest e k, zeta_instantiate1 ha,
        zeta_instantiateList_closed hrest e (k + 1), List.map_cons,
        instantiateList_cons_closed haZ hrestZ (zeta e) k]

theorem renFV_instantiateList_closed (ρ : Nat → Nat) : ∀ {vs : List (Expr .anon)},
    (∀ v ∈ vs, v.bvarBound = 0) →
    ∀ (e : Expr .anon) (k : Nat),
      (e.instantiateList vs k).renFV ρ = (e.renFV ρ).instantiateList (vs.map (Expr.renFV ρ)) k
  | [], _, e, k => by simp [instantiateList_nil_fs]
  | a :: vs, hvs, e, k => by
    have ha : a.bvarBound = 0 := hvs a (List.Mem.head _)
    have hrest : ∀ v ∈ vs, v.bvarBound = 0 := fun v hv => hvs v (List.Mem.tail _ hv)
    have hbvRen : ∀ x : Expr .anon, (x.renFV ρ).bvarBound = x.bvarBound := by
      intro x; induction x with
      | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => rfl
      | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
        simp [Expr.renFV, Expr.bvarBound, ih1, ih2]
      | letE _ _ _ _ ih1 ih2 ih3 => simp [Expr.renFV, Expr.bvarBound, ih1, ih2, ih3]
      | proj _ _ _ ih => simp [Expr.renFV, Expr.bvarBound, ih]
    have haR : (a.renFV ρ).bvarBound = 0 := by rw [hbvRen]; exact ha
    have hrestR : ∀ v ∈ vs.map (Expr.renFV ρ), v.bvarBound = 0 := by
      intro v hv; rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      rw [hbvRen]; exact hrest w hw
    rw [instantiateList_cons_closed ha hrest e k, Expr.renFV_instantiate1,
        renFV_instantiateList_closed ρ hrest e (k + 1), List.map_cons,
        instantiateList_cons_closed haR hrestR (e.renFV ρ) k]

theorem renCanon_instantiateList_closed (t : ScopedFVarTable) {vs : List (Expr .anon)}
    (hvs : ∀ v ∈ vs, v.bvarBound = 0) (e : Expr .anon) (k : Nat) :
    renCanon t (e.instantiateList vs k) = (renCanon t e).instantiateList (vs.map (renCanon t)) k := by
  have hvsZ : ∀ v ∈ vs.map zeta, v.bvarBound = 0 := by
    intro v hv; rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
    exact Nat.le_zero.mp (Nat.le_trans (bvarBound_zeta w) (by rw [hvs w hw]; exact Nat.le_refl 0))
  unfold renCanon
  rw [zeta_instantiateList_closed hvs e k, renFVarExpr_eq_renFV, renFVarExpr_eq_renFV,
      renFV_instantiateList_closed (canonDepth t) hvsZ (zeta e) k, List.map_map]
  congr 1
  apply List.map_congr_left
  intro w _; exact (renFVarExpr_eq_renFV (canonDepth t) (zeta w)).symm

theorem isClosedExact_looseBVarsBounded {a : ConIxArena} (hi : ArenaInv a)
    {e : ExprId} {E : Expr .anon} (hE : ExprDenotes a e E) (hcl : a.isClosedExact e = true) :
    E.looseBVarsBounded 0 = true :=
  (looseBVarsBounded_iff_bvarBound_le E 0).mpr (Nat.le_of_eq (bvarBound_zero_of_isClosedExact hi hE hcl))

theorem isClosedExact_instantiateList_eq_self {a : ConIxArena} (hi : ArenaInv a)
    {e : ExprId} {E : Expr .anon} (hE : ExprDenotes a e E) (hcl : a.isClosedExact e = true)
    (vs : List (Expr .anon)) (k : Nat) :
    E.instantiateList vs k = E :=
  Expr.instantiateList_of_bvarBound_le E vs k (by have := bvarBound_zero_of_isClosedExact hi hE hcl; omega)

theorem wmInst1_zeta_eq {fuel : Nat} {a : ConIxArena} {wm : WmArea} {body arg epoch : UInt32}
    {Body Arg : Expr .anon} (hi : ArenaInv a)
    (hbody : ExprDenotes a body Body) (harg : ExprDenotes a arg Arg)
    (hns : isSentinel32 (wmInst1 fuel a wm body arg epoch).2.2 = false) :
    zeta (Body.instantiate1 Arg 0) = (zeta Body).instantiate1 (zeta Arg) 0 := by
  unfold wmInst1 at hns
  cases hclB : a.isClosedExact body with
  | true =>
    have hb0 : Body.bvarBound = 0 := bvarBound_zero_of_isClosedExact hi hbody hclB
    have hzb0 : (zeta Body).bvarBound = 0 := Nat.le_zero.mp (Nat.le_trans (bvarBound_zeta Body) (by omega))
    rw [Expr.instantiate1_of_bvarBound_le Body Arg 0 (by omega),
        Expr.instantiate1_of_bvarBound_le (zeta Body) (zeta Arg) 0 (by omega)]
  | false =>
    simp only [hclB, Bool.false_eq_true, ↓reduceIte] at hns
    cases hbv0 : (a.exprTag body == etagBVar && a.exprArg0 body == (0 : UInt32)) with
    | true =>
      have ⟨ht, ha0⟩ := (Bool.and_eq_true _ _).mp hbv0
      have htEq := (beqU32_eq_true _ _).mp ht
      have ha0Eq := (beqU32_eq_true _ _).mp ha0
      cases hbody with
      | bvar _ _ ha0' => rw [ha0'] at ha0Eq; subst ha0Eq; rfl
      | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htEq] at ht'; exact absurd ht' (by decide)
    | false =>
      simp only [hbv0, Bool.false_eq_true, ↓reduceIte] at hns
      cases hclA : a.isClosedExact arg with
      | false =>
        simp only [hclA, Bool.not_false, ↓reduceIte, isSentinel32_fallback_fs] at hns
        exact Bool.noConfusion hns
      | true =>
        exact zeta_instantiate1 (bvarBound_zero_of_isClosedExact hi harg hclA) Body 0

theorem wmInst1_zeta_let_eq {fuel : Nat} {a : ConIxArena} {wm : WmArea} {body arg epoch : UInt32}
    {Body Arg : Expr .anon} (hi : ArenaInv a)
    (hbody : ExprDenotes a body Body) (harg : ExprDenotes a arg Arg)
    (hns : isSentinel32 (wmInst1 fuel a wm body arg epoch).2.2 = false) :
    zeta (Body.instantiate1 Arg 0) = (zeta Body).instantiate1Lift (zeta Arg) 0 := by
  unfold wmInst1 at hns
  cases hclB : a.isClosedExact body with
  | true =>
    have hb0 : Body.bvarBound = 0 := bvarBound_zero_of_isClosedExact hi hbody hclB
    have hzb0 : (zeta Body).bvarBound = 0 := Nat.le_zero.mp (Nat.le_trans (bvarBound_zeta Body) (by omega))
    rw [Expr.instantiate1_of_bvarBound_le Body Arg 0 (by omega),
        Expr.instantiate1Lift_of_bvarBound_le (zeta Body) (zeta Arg) 0 (by omega)]
  | false =>
    simp only [hclB, Bool.false_eq_true, ↓reduceIte] at hns
    cases hbv0 : (a.exprTag body == etagBVar && a.exprArg0 body == (0 : UInt32)) with
    | true =>
      have ⟨ht, ha0⟩ := (Bool.and_eq_true _ _).mp hbv0
      have htEq := (beqU32_eq_true _ _).mp ht
      have ha0Eq := (beqU32_eq_true _ _).mp ha0
      cases hbody with
      | bvar _ _ ha0' =>
        rw [ha0'] at ha0Eq; subst ha0Eq
        have hlift0 : ∀ (e : Expr .anon) (c : Nat), Expr.liftLooseBVars 0 c e = e := by
          intro e; induction e with
          | bvar i => intro c; by_cases h : i ≥ c <;> simp [Expr.liftLooseBVars, h]
          | fvar _ _ | sort _ | const _ _ | lit _ => intro _; rfl
          | app _ _ ih1 ih2 => intro c; simp [Expr.liftLooseBVars, ih1 c, ih2 c]
          | lam _ _ _ ih1 ih2 => intro c; simp [Expr.liftLooseBVars, ih1 c, ih2 (c + 1)]
          | forallE _ _ _ ih1 ih2 => intro c; simp [Expr.liftLooseBVars, ih1 c, ih2 (c + 1)]
          | letE _ _ _ _ ih1 ih2 ih3 => intro c; simp [Expr.liftLooseBVars, ih1 c, ih2 c, ih3 (c + 1)]
          | proj _ _ _ ih => intro c; simp [Expr.liftLooseBVars, ih c]
        simp [Expr.instantiate1, Expr.instantiate1Lift, zeta, hlift0 (zeta Arg) 0]
      | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htEq] at ht'; exact absurd ht' (by decide)
    | false =>
      simp only [hbv0, Bool.false_eq_true, ↓reduceIte] at hns
      cases hclA : a.isClosedExact arg with
      | false =>
        simp only [hclA, Bool.not_false, ↓reduceIte, isSentinel32_fallback_fs] at hns
        exact Bool.noConfusion hns
      | true =>
        have ha0 : Arg.bvarBound = 0 := bvarBound_zero_of_isClosedExact hi harg hclA
        have hza0 : (zeta Arg).bvarBound = 0 := Nat.le_zero.mp (Nat.le_trans (bvarBound_zeta Arg) (by omega))
        rw [zeta_instantiate1 ha0 Body 0, instantiate1Lift_eq_instantiate1 hza0 (zeta Body) 0]

/-! ## 2. `ScopedFVarTable` Extension, Entry Invariants, & `openBinder` / `closeBinder` Specs -/

/-- Entry denotation invariant for `ScopedFVarTable`: every canonical `fvarId` `v ∈ [1, nextFVarId)`
has its recorded `domOf v` and `exprOf v` denoting `Dom` and `.fvar v.toNat Dom`, with non-sentinel
`exprOf v`, and `activeCap < 2^16` (ensuring 16-step binary search in `activeIndexOf` is exact). -/
structure FVarEntriesInv (a : ConIxArena) (t : ScopedFVarTable) : Prop where
  activeCapLt : t.activeCap.toNat < 2 ^ 16
  entries : ∀ v : UInt32, 0 < v.toNat → v.toNat < t.nextFVarId.toNat →
    isSentinel32 (t.exprOf v) = false ∧
    ∃ Dom : Expr .anon,
      ExprDenotes a (t.domOf v) Dom ∧
      ExprDenotes a (t.exprOf v) (.fvar v.toNat Dom)

theorem FVarEntriesInv.mono {a a' : ConIxArena} (hext : ArenaExt a a') {t : ScopedFVarTable}
    (h : FVarEntriesInv a t) : FVarEntriesInv a' t :=
  ⟨h.activeCapLt, fun v h1 h2 =>
    let ⟨hns, Dom, hd, he⟩ := h.entries v h1 h2
    ⟨hns, Dom, hd.mono hext, he.mono hext⟩⟩

/-- Session-monotone extension of `ScopedFVarTable`: `nextFVarId` only grows and existing
`fvarParent` links remain immutable, preserving `canonDepth` on all previously minted IDs. -/
structure FVarTableExt (t t' : ScopedFVarTable) : Prop where
  maxFVars_eq  : t'.maxFVars = t.maxFVars
  activeCap_eq : t'.activeCap = t.activeCap
  nextFVar_le  : t.nextFVarId.toNat ≤ t'.nextFVarId.toNat
  parent_agree : ∀ v, v < t.nextFVarId.toNat → t'.fvarParent[v]! = t.fvarParent[v]!

theorem FVarTableExt.refl (t : ScopedFVarTable) : FVarTableExt t t :=
  ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl⟩

theorem FVarTableExt.trans {t₁ t₂ t₃ : ScopedFVarTable}
    (h12 : FVarTableExt t₁ t₂) (h23 : FVarTableExt t₂ t₃) : FVarTableExt t₁ t₃ :=
  ⟨h23.maxFVars_eq.trans h12.maxFVars_eq,
   h23.activeCap_eq.trans h12.activeCap_eq,
   Nat.le_trans h12.nextFVar_le h23.nextFVar_le,
   fun v hv => (h23.parent_agree v (Nat.lt_of_lt_of_le hv h12.nextFVar_le)).trans (h12.parent_agree v hv)⟩

/-- Balanced-scope extension of `ScopedFVarTable`: extends `FVarTableExt` while leaving the
active binder stack `activeStack[0 .. activeDepth)` identical! -/
structure FVarSameActive (t t' : ScopedFVarTable) extends FVarTableExt t t' where
  activeDepth_eq : t'.activeDepth = t.activeDepth
  activeStack_eq : ∀ m < t.activeDepth.toNat, t'.activeStack[m]! = t.activeStack[m]!

theorem FVarSameActive.refl (t : ScopedFVarTable) : FVarSameActive t t :=
  ⟨FVarTableExt.refl t, rfl, fun _ _ => rfl⟩

theorem FVarSameActive.trans {t₁ t₂ t₃ : ScopedFVarTable}
    (h12 : FVarSameActive t₁ t₂) (h23 : FVarSameActive t₂ t₃) : FVarSameActive t₁ t₃ :=
  ⟨h12.toFVarTableExt.trans h23.toFVarTableExt,
   h23.activeDepth_eq.trans h12.activeDepth_eq,
   fun m hm => (h23.activeStack_eq m (h12.activeDepth_eq.symm ▸ hm)).trans (h12.activeStack_eq m hm)⟩

theorem FVarSameActive.activeSet_iff {t t' : ScopedFVarTable} (h : FVarSameActive t t') (v : Nat) :
    ActiveSet t' v ↔ ActiveSet t v := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hm' : m < t.activeDepth.toNat := h.activeDepth_eq ▸ hm
    exact ⟨m, hm', by rw [h.activeStack_eq m hm']⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, h.activeDepth_eq.symm ▸ hm, by rw [h.activeStack_eq m hm]⟩

theorem FVarSameActive.activeExpr_iff {t t' : ScopedFVarTable} (h : FVarSameActive t t')
    (E : Expr .anon) : ActiveExpr t' E ↔ ActiveExpr t E :=
  ⟨fun hE => fVarsOrdered_mono (fun v hv => (h.activeSet_iff v).mp hv) hE,
   fun hE => fVarsOrdered_mono (fun v hv => (h.activeSet_iff v).mpr hv) hE⟩

theorem renCanon_ext {t t' : ScopedFVarTable} {ep : UInt32}
    (hsv : t.ScopeValid ep) (hsv' : t'.ScopeValid ep) (hext : FVarTableExt t t')
    {E : Expr .anon} (hIn : FVarsOrdered (fun u => 0 < u ∧ u < t.nextFVarId.toNat) E) :
    renCanon t' E = renCanon t E := by
  unfold renCanon
  rw [renFVarExpr_eq_renFV, renFVarExpr_eq_renFV]
  exact renFV_congr_occ (fun v hv =>
    let ⟨h1, h2⟩ := fVarsOrdered_to_fVarsIn (fVarsOrdered_zeta hIn) v hv
    canonDepth_ext hsv hsv' hext.nextFVar_le hext.parent_agree v h1 h2)

theorem renCanon_sameActive {t t' : ScopedFVarTable} {ep : UInt32}
    (hsv : t.ScopeValid ep) (hsv' : t'.ScopeValid ep) (hsa : FVarSameActive t t')
    {E : Expr .anon} (hE : ActiveExpr t E) :
    renCanon t' E = renCanon t E :=
  renCanon_ext hsv hsv' hsa.toFVarTableExt (activeExpr_in_session hsv hE)

theorem closeBinder_spec {t : ScopedFVarTable} {a : ConIxArena} {ep : UInt32}
    (hsv : t.ScopeValid ep) (hac : ActiveChainExact t) (hent : FVarEntriesInv a t) :
    t.closeBinder.ScopeValid ep ∧ ActiveChainExact t.closeBinder ∧
    FVarEntriesInv a t.closeBinder ∧ FVarTableExt t t.closeBinder := by
  have ⟨hsv', hac'⟩ := closeBinder_scopeValid hsv hac
  refine ⟨hsv', hac', ?_, ?_⟩
  · unfold ScopedFVarTable.closeBinder
    split
    · exact hent
    · exact ⟨hent.activeCapLt, fun v h1 h2 => hent.entries v h1 h2⟩
  · unfold ScopedFVarTable.closeBinder
    split
    · exact FVarTableExt.refl t
    · exact ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl⟩

theorem openBinder_spec {t : ScopedFVarTable} {a : ConIxArena} {domTy ep : UInt32} {isPrf : Bool}
    {Dom : Expr .anon}
    (hi : ArenaInv a) (hsv : t.ScopeValid ep) (hac : ActiveChainExact t) (hent : FVarEntriesInv a t)
    (hdom : ExprDenotes a domTy Dom) (hprf : isPrf = true → TypeSortPropSpec a.env Dom) :
    let (t', res) := t.openBinder a domTy ep isPrf
    ArenaExt a res.arena ∧ ArenaInv res.arena ∧ FVarTableExt t t' ∧
    t'.ScopeValid ep ∧ ActiveChainExact t' ∧ FVarEntriesInv res.arena t' ∧
    (isSentinel32 res.fvarExpr = true → t' = t) ∧
    (isSentinel32 res.fvarExpr = false →
      t'.activeDepth.toNat = t.activeDepth.toNat + 1 ∧
      (∀ m < t.activeDepth.toNat, t'.activeStack[m]! = t.activeStack[m]!) ∧
      t'.activeStack[t.activeDepth.toNat]! = res.fvarId ∧
      0 < res.fvarId.toNat ∧ res.fvarId.toNat < t'.nextFVarId.toNat ∧
      (∀ u, ActiveSet t u → u < res.fvarId.toNat) ∧
      canonDepth t' res.fvarId.toNat = t.activeDepth.toNat ∧
      ExprDenotes res.arena res.fvarExpr (.fvar res.fvarId.toNat Dom) ∧
      FVarSameActive t t'.closeBinder) := by
  have hobSV := openBinder_scopeValid (a := a) (domTy := domTy) (isPrf := isPrf) hsv hac
  have ⟨_, _, _, _, hnfv1, hnfvLe, hdomSz, hexprSz, hparSz, _, _, hadCap, hstkSz, hsa, hab, _⟩ := hsv
  have hfail : ∀ a1 : ConIxArena, ArenaExt a a1 → ArenaInv a1 →
      ArenaExt a a1 ∧ ArenaInv a1 ∧ FVarTableExt t t ∧
      t.ScopeValid ep ∧ ActiveChainExact t ∧ FVarEntriesInv a1 t ∧
      (isSentinel32 fallbackSentinel32 = true → t = t) ∧
      (isSentinel32 fallbackSentinel32 = false →
        t.activeDepth.toNat = t.activeDepth.toNat + 1 ∧
        (∀ m < t.activeDepth.toNat, t.activeStack[m]! = t.activeStack[m]!) ∧
        t.activeStack[t.activeDepth.toNat]! = notFound32 ∧
        0 < notFound32.toNat ∧ notFound32.toNat < t.nextFVarId.toNat ∧
        (∀ u, ActiveSet t u → u < notFound32.toNat) ∧
        canonDepth t notFound32.toNat = t.activeDepth.toNat ∧
        ExprDenotes a1 fallbackSentinel32 (.fvar notFound32.toNat Dom) ∧
        FVarSameActive t t.closeBinder) :=
    fun a1 hext1 hi1 => ⟨hext1, hi1, FVarTableExt.refl t, hsv, hac, hent.mono hext1,
      fun _ => rfl, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  have hcurPar : ∀ u, ActiveSet t u → u ≤ t.currentParent.toNat := by
    rintro u ⟨m, hm, rfl⟩
    unfold ScopedFVarTable.currentParent
    have hne : (t.activeDepth == (0 : UInt32)) = false := (beqU32_eq_false _ _).mpr (fun h => by
      have : t.activeDepth.toNat = 0 := congrArg UInt32.toNat h; omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hsub1 : (t.activeDepth - (1 : UInt32)).toNat = t.activeDepth.toNat - 1 :=
      u32_sub_toNat_fs (by show (1 : UInt32).toNat ≤ t.activeDepth.toNat; change 1 ≤ _; omega)
    rw [hsub1, array_getD_eq_getElem! _ _ _ (by omega), u32_or_zero]
    by_cases hlast : m = t.activeDepth.toNat - 1
    · subst hlast; exact Nat.le_refl _
    · exact Nat.le_of_lt (hsa m (t.activeDepth.toNat - 1) (by omega) (by omega))
  unfold ScopedFVarTable.openBinder at hobSV ⊢
  cases hcap : u32Le t.activeCap t.activeDepth with
  | true =>
    rw [ite_true_fs]
    exact hfail a (ArenaExt.refl a) hi
  | false =>
    rw [hcap] at hobSV
    rw [ite_false_fs] at hobSV ⊢
    have hadLtCap : t.activeDepth.toNat < t.activeCap.toNat := by
      by_cases h : t.activeDepth.toNat < t.activeCap.toNat
      · exact h
      · exfalso; rw [(u32Le_eq_true _ _).mpr (by omega)] at hcap; exact Bool.noConfusion hcap
    have hadAdd : (t.activeDepth + (1 : UInt32)).toNat = t.activeDepth.toNat + 1 :=
      u32_add_toNat_fs (by have := t.activeCap.toNat_lt; show t.activeDepth.toNat + 1 < 2 ^ 32; omega)
    have hadSuccNe0 : ((t.activeDepth + (1 : UInt32)) == (0 : UInt32)) = false :=
      (beqU32_eq_false _ _).mpr (fun h => by
        have h0 := congrArg UInt32.toNat h; rw [hadAdd] at h0; change t.activeDepth.toNat + 1 = 0 at h0; omega)
    have hadSubCancel : t.activeDepth + (1 : UInt32) - (1 : UInt32) = t.activeDepth := by
      apply u32_eq_of_toNat_eq_fs
      rw [u32_sub_toNat_fs (by show (1 : UInt32).toNat ≤ _; rw [hadAdd]; change 1 ≤ _; omega), hadAdd]
      change t.activeDepth.toNat + 1 - 1 = _; omega
    dsimp only at hobSV ⊢
    let hit := t.byParentDom.getSessionRaw (packPair31 t.currentParent domTy) ep
    cases hvh : (hit != notFound32 &&
      u32Lt t.currentParent hit &&
      u32Lt hit t.nextFVarId &&
      t.parentOf hit == t.currentParent &&
      t.domOf hit == domTy &&
      t.letValOf hit == nullHandle &&
      a.exprIsProofFast (t.exprOf hit) == isPrf) with
    | true =>
      rw [hvh] at hobSV
      rw [ite_true_fs] at hobSV ⊢
      obtain ⟨hsv', hac', _⟩ := hobSV
      have hvh' := hvh
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          Bool.and_eq_true, Bool.and_eq_true] at hvh'
      have hparLtHit : t.currentParent.toNat < hit.toNat := (u32Lt_eq_true _ _).mp hvh'.1.1.1.1.1.2
      have hhitLtNfv : hit.toNat < t.nextFVarId.toNat := (u32Lt_eq_true _ _).mp hvh'.1.1.1.1.2
      have hdomEq : t.domOf hit = domTy := (beqU32_eq_true _ _).mp hvh'.1.1.2
      have hhitPos : 0 < hit.toNat := by omega
      obtain ⟨hnsHit, DomHit, hDomHit, hExprHit⟩ := hent.entries hit hhitPos hhitLtNfv
      rw [hdomEq] at hDomHit
      obtain rfl := hDomHit.det hdom
      rcases t with ⟨bpd, blk, fd, fe, fp, flv, foc, stk, ad, nfv, mf, ac⟩
      dsimp only at hsv' hac' hcap hadLtCap hadAdd hadSuccNe0 hadSubCancel hparLtHit hhitLtNfv hdomEq hhitPos hnsHit hExprHit hcurPar hstkSz ⊢
      have hstkAt : (stk.setIfInBounds ad.toNat hit)[ad.toNat]! = hit := by
        rw [array_setIfInBounds_getElem! stk ad.toNat ad.toNat hit (by omega)]; simp
      have hstkOld : ∀ m < ad.toNat, (stk.setIfInBounds ad.toNat hit)[m]! = stk[m]! := by
        intro m hm
        rw [array_setIfInBounds_getElem! stk ad.toNat m hit (by omega)]
        simp [Nat.ne_of_lt hm]
      have hcd : canonDepth ⟨bpd, blk, fd, fe, fp, flv, foc, stk.setIfInBounds ad.toNat hit,
          ad + (1 : UInt32), nfv, mf, ac⟩ hit.toNat = ad.toNat := by
        have h := canonDepth_active hsv' hac' ad.toNat (by dsimp only; omega)
        dsimp only at h
        rwa [hstkAt] at h
      refine ⟨ArenaExt.refl a, hi, ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl⟩, hsv', hac',
        ⟨hent.activeCapLt, fun v h1 h2 => hent.entries v h1 h2⟩,
        fun h => by rw [hnsHit] at h; exact Bool.noConfusion h,
        fun _ => ⟨hadAdd, hstkOld, hstkAt, hhitPos, hhitLtNfv,
          fun u hu => Nat.lt_of_le_of_lt (hcurPar u hu) hparLtHit, hcd, hExprHit, ?_⟩⟩
      unfold ScopedFVarTable.closeBinder
      simp only [hadSuccNe0, Bool.false_eq_true, ↓reduceIte, hadSubCancel]
      exact ⟨⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl⟩, rfl, hstkOld⟩
    | false =>
      rw [hvh] at hobSV
      rw [ite_false_fs] at hobSV ⊢
      cases hov : (u32Le t.maxFVars t.nextFVarId || !u32Lt t.currentParent t.nextFVarId) with
      | true =>
        rw [ite_true_fs]
        exact hfail a (ArenaExt.refl a) hi
      | false =>
        rw [hov] at hobSV
        rw [ite_false_fs] at hobSV ⊢
        have ⟨hov1, hov2⟩ := Bool.or_eq_false_iff.mp hov
        have hnfvLtMax : t.nextFVarId.toNat < t.maxFVars.toNat := by
          by_cases h : t.nextFVarId.toNat < t.maxFVars.toNat
          · exact h
          · rw [(u32Le_eq_true _ _).mpr (by omega)] at hov1; exact Bool.noConfusion hov1
        have hparLtNfv : t.currentParent.toNat < t.nextFVarId.toNat := by
          cases hb : u32Lt t.currentParent t.nextFVarId with
          | true => exact (u32Lt_eq_true _ _).mp hb
          | false => rw [hb] at hov2; exact Bool.noConfusion hov2
        have hnfvAdd : (t.nextFVarId + (1 : UInt32)).toNat = t.nextFVarId.toNat + 1 :=
          u32_add_toNat_fs (by have := t.maxFVars.toNat_lt; show t.nextFVarId.toNat + 1 < 2 ^ 32; omega)
        have hmk := mkFVar_spec a t.nextFVarId domTy ep isPrf hi hdom hprf
        rcases hrmk : a.mkFVar t.nextFVarId domTy ep isPrf with ⟨a1, fExpr⟩
        rw [hrmk] at hmk
        try rw [hrmk] at hobSV
        dsimp only at hmk hobSV ⊢
        obtain ⟨hext1, hi1, hfExprD⟩ := hmk
        cases hsent : isSentinel32 fExpr with
        | true =>
          rw [ite_true_fs]
          exact ⟨hext1, hi1, FVarTableExt.refl t, hsv, hac, hent.mono hext1, fun _ => rfl,
                 fun h => by simp [isSentinel32_fallback_fs] at h⟩
        | false =>
          rw [hsent] at hobSV
          rw [ite_false_fs] at hobSV ⊢
          obtain ⟨hsv', hac', _⟩ := hobSV
          have hfeD := hfExprD hsent
          have hdom1 := hdom.mono hext1
          rcases t with ⟨bpd, blk, fd, fe, fp, flv, foc, stk, ad, nfv, mf, ac⟩
          dsimp only at hsv' hac' hcap hadLtCap hadAdd hadSuccNe0 hadSubCancel hnfv1 hnfvLe hdomSz hexprSz hparSz hstkSz hnfvLtMax hparLtNfv hnfvAdd hcurPar ⊢
          have hstkAt : (stk.setIfInBounds ad.toNat nfv)[ad.toNat]! = nfv := by
            rw [array_setIfInBounds_getElem! stk ad.toNat ad.toNat nfv (by omega)]; simp
          have hstkOld : ∀ m < ad.toNat, (stk.setIfInBounds ad.toNat nfv)[m]! = stk[m]! := by
            intro m hm
            rw [array_setIfInBounds_getElem! stk ad.toNat m nfv (by omega)]
            simp [Nat.ne_of_lt hm]
          let par := ScopedFVarTable.currentParent ⟨bpd, blk, fd, fe, fp, flv, foc, stk, ad, nfv, mf, ac⟩
          have hparOld : ∀ v < nfv.toNat, (fp.setIfInBounds nfv.toNat par)[v]! = fp[v]! := by
            intro v hv
            rw [array_setIfInBounds_getElem! fp nfv.toNat v par (by omega)]
            simp [Nat.ne_of_lt hv]
          have htblExt : FVarTableExt ⟨bpd, blk, fd, fe, fp, flv, foc, stk, ad, nfv, mf, ac⟩
              ⟨bpd.insertSession (packPair31 par domTy) nfv ep, blk,
               fd.setIfInBounds nfv.toNat domTy, fe.setIfInBounds nfv.toNat fExpr,
               fp.setIfInBounds nfv.toNat par, flv.setIfInBounds nfv.toNat nullHandle,
               foc.setIfInBounds nfv.toNat (0 : UInt32), stk.setIfInBounds ad.toNat nfv,
               ad + (1 : UInt32), nfv + (1 : UInt32), mf, ac⟩ :=
            ⟨rfl, rfl, by show nfv.toNat ≤ (nfv + (1 : UInt32)).toNat; rw [hnfvAdd]; omega, hparOld⟩
          have hcd : canonDepth ⟨bpd.insertSession (packPair31 par domTy) nfv ep, blk,
               fd.setIfInBounds nfv.toNat domTy, fe.setIfInBounds nfv.toNat fExpr,
               fp.setIfInBounds nfv.toNat par, flv.setIfInBounds nfv.toNat nullHandle,
               foc.setIfInBounds nfv.toNat (0 : UInt32), stk.setIfInBounds ad.toNat nfv,
               ad + (1 : UInt32), nfv + (1 : UInt32), mf, ac⟩ nfv.toNat = ad.toNat := by
            have h := canonDepth_active hsv' hac' ad.toNat (by dsimp only; omega)
            dsimp only at h; rwa [hstkAt] at h
          have hent' : FVarEntriesInv a1 ⟨bpd.insertSession (packPair31 par domTy) nfv ep, blk,
               fd.setIfInBounds nfv.toNat domTy, fe.setIfInBounds nfv.toNat fExpr,
               fp.setIfInBounds nfv.toNat par, flv.setIfInBounds nfv.toNat nullHandle,
               foc.setIfInBounds nfv.toNat (0 : UInt32), stk.setIfInBounds ad.toNat nfv,
               ad + (1 : UInt32), nfv + (1 : UInt32), mf, ac⟩ := by
            refine ⟨hent.activeCapLt, fun v hv1 hv2 => ?_⟩
            dsimp only at hv2
            unfold ScopedFVarTable.domOf ScopedFVarTable.exprOf
            dsimp only
            rw [array_getD_eq_getElem! _ v.toNat _ (by simp; omega),
                array_getD_eq_getElem! _ v.toNat _ (by simp; omega),
                array_setIfInBounds_getElem! fd nfv.toNat v.toNat domTy (by omega),
                array_setIfInBounds_getElem! fe nfv.toNat v.toNat fExpr (by omega)]
            by_cases hvn : v.toNat = nfv.toNat
            · simp only [hvn, ↓reduceIte, u32_or_zero]
              have hveq : v = nfv := u32_eq_of_toNat_eq_fs hvn
              subst hveq
              exact ⟨hsent, Dom, hdom1, hfeD⟩
            · simp only [hvn, ↓reduceIte, u32_or_zero]
              have hvOld : v.toNat < nfv.toNat := by omega
              obtain ⟨hnsV, DomV, hDV, hEV⟩ := hent.entries v hv1 hvOld
              unfold ScopedFVarTable.domOf at hDV
              unfold ScopedFVarTable.exprOf at hnsV hEV
              rw [array_getD_eq_getElem! fd v.toNat _ (by omega), u32_or_zero] at hDV
              rw [array_getD_eq_getElem! fe v.toNat _ (by omega), u32_or_zero] at hnsV hEV
              exact ⟨hnsV, DomV, hDV.mono hext1, hEV.mono hext1⟩
          refine ⟨hext1, hi1, htblExt, hsv', hac', hent',
            fun h => by rw [hsent] at h; exact Bool.noConfusion h,
            fun _ => ⟨hadAdd, hstkOld, hstkAt, by omega, by omega,
              fun u hu => Nat.lt_of_le_of_lt (hcurPar u hu) hparLtNfv, hcd, hfeD, ?_⟩⟩
          unfold ScopedFVarTable.closeBinder
          simp only [hadSuccNe0, Bool.false_eq_true, ↓reduceIte, hadSubCancel]
          exact ⟨⟨rfl, rfl, by show nfv.toNat ≤ (nfv + (1 : UInt32)).toNat; rw [hnfvAdd]; omega, hparOld⟩, rfl, hstkOld⟩

/-- Helper for opening a binder and immediately lifting `renCanon` / `ActiveExpr`. -/
theorem renCanon_open_binder {t t' : ScopedFVarTable} {ep v : UInt32}
    (hsv : t.ScopeValid ep) (hsv' : t'.ScopeValid ep) (_hac : ActiveChainExact t) (_hac' : ActiveChainExact t')
    (hext : FVarTableExt t t')
    (had : t'.activeDepth.toNat = t.activeDepth.toNat + 1)
    (hstkOld : ∀ m < t.activeDepth.toNat, t'.activeStack[m]! = t.activeStack[m]!)
    (hstkTop : t'.activeStack[t.activeDepth.toNat]! = v)
    (hlt : ∀ u, ActiveSet t u → u < v.toNat)
    (hcd : canonDepth t' v.toNat = t.activeDepth.toNat)
    {Dom Body : Expr .anon} (hDom : ActiveExpr t Dom) (hBody : ActiveExpr t Body) :
    ActiveExpr t' (Body.instantiate1 (.fvar v.toNat Dom) 0) ∧
    (zeta (Body.instantiate1 (.fvar v.toNat Dom) 0) = (zeta Body).instantiate1 (.fvar v.toNat (zeta Dom)) 0 →
      renCanon t' (Body.instantiate1 (.fvar v.toNat Dom) 0) =
        (renCanon t Body).instantiate1 (.fvar t.activeDepth.toNat (renCanon t Dom)) 0) := by
  have hActSub : ∀ u, ActiveSet t u → ActiveSet t' u := by
    rintro u ⟨m, hm, rfl⟩
    exact ⟨m, by omega, by rw [hstkOld m hm]⟩
  have hActV : ActiveSet t' v.toNat := ⟨t.activeDepth.toNat, by omega, by rw [hstkTop]⟩
  have hFvOrd : FVarsOrdered (ActiveSet t') (.fvar v.toNat Dom) :=
    ⟨hActV, fVarsOrdered_mono (fun u hu => ⟨hActSub u hu, hlt u hu⟩) hDom⟩
  have hBody' : FVarsOrdered (ActiveSet t') Body :=
    fVarsOrdered_mono hActSub hBody
  have hZeq : zeta (Body.instantiate1 (.fvar v.toNat Dom) 0) =
      (zeta Body).instantiate1 (.fvar v.toNat (zeta Dom)) 0 :=
    zeta_instantiate1 rfl Body 0
  constructor
  · exact fVarsOrdered_instantiate1 hFvOrd 0 hBody'
  · intro _
    unfold renCanon
    rw [hZeq, renFVarExpr_eq_renFV, Expr.renFV_instantiate1]
    show ((zeta Body).renFV (canonDepth t')).instantiate1
        (.fvar (canonDepth t' v.toNat) ((zeta Dom).renFV (canonDepth t'))) 0 = _
    rw [hcd]
    have hB : (zeta Body).renFV (canonDepth t') = renCanon t Body := by
      rw [← renFVarExpr_eq_renFV]; exact renCanon_ext hsv hsv' hext (activeExpr_in_session hsv hBody)
    have hD : (zeta Dom).renFV (canonDepth t') = renCanon t Dom := by
      rw [← renFVarExpr_eq_renFV]; exact renCanon_ext hsv hsv' hext (activeExpr_in_session hsv hDom)
    rw [hB, hD]; rfl

/-- Helper for closing a binder and abstracting `v` out of `Bt` (`inferCoreKhm` `etagLam`). -/
theorem renCanon_abstract_top {t t' t'' : ScopedFVarTable} {ep v : UInt32}
    (hsv : t.ScopeValid ep) (hsv' : t'.ScopeValid ep) (hsv'' : t''.ScopeValid ep)
    (hac : ActiveChainExact t) (_hac' : ActiveChainExact t')
    (hext1 : FVarTableExt t t') (hsa : FVarSameActive t t'') (hext2 : FVarTableExt t' t'')
    (had : t'.activeDepth.toNat = t.activeDepth.toNat + 1)
    (hstkOld : ∀ m < t.activeDepth.toNat, t'.activeStack[m]! = t.activeStack[m]!)
    (hstkTop : t'.activeStack[t.activeDepth.toNat]! = v)
    (hlt : ∀ u, ActiveSet t u → u < v.toNat)
    (hcd : canonDepth t' v.toNat = t.activeDepth.toNat)
    {Bt : Expr .anon} (hBt : ActiveExpr t' Bt) :
    ActiveExpr t'' (Bt.abstract1 v.toNat 0) ∧
    renCanon t'' (Bt.abstract1 v.toNat 0) = (renCanon t' Bt).abstract1 t.activeDepth.toNat 0 := by
  have hAct' : ∀ u, ActiveSet t' u → ActiveSet t u ∨ u = v.toNat := by
    rintro u ⟨m, hm, rfl⟩
    by_cases hltm : m < t.activeDepth.toNat
    · left; exact ⟨m, hltm, by rw [hstkOld m hltm]⟩
    · right; have heq : m = t.activeDepth.toNat := by omega
      subst heq; rw [hstkTop]
  have hBtSplit : FVarsOrdered (fun u => ActiveSet t u ∨ u = v.toNat) Bt :=
    fVarsOrdered_mono hAct' hBt
  have hAbsOrd : FVarsOrdered (ActiveSet t) (Bt.abstract1 v.toNat 0) :=
    fVarsOrdered_abstract1_top hlt 0 hBtSplit
  have hAbsOrd'' : ActiveExpr t'' (Bt.abstract1 v.toNat 0) :=
    (hsa.activeExpr_iff _).mpr hAbsOrd
  refine ⟨hAbsOrd'', ?_⟩
  have hren1 : renCanon t'' (Bt.abstract1 v.toNat 0) = renCanon t' (Bt.abstract1 v.toNat 0) := by
    have hIn : FVarsOrdered (fun u => 0 < u ∧ u < t'.nextFVarId.toNat) (Bt.abstract1 v.toNat 0) :=
      fVarsOrdered_mono (fun u hu => activeSet_lt_nextFVarId hsv' (by
        rcases hu with ⟨m, hm, rfl⟩; exact ⟨m, by omega, by rw [hstkOld m hm]⟩)) hAbsOrd
    exact renCanon_ext hsv' hsv'' hext2 hIn
  rw [hren1]
  unfold renCanon
  rw [zeta_abstract1, renFVarExpr_eq_renFV, renFVarExpr_eq_renFV]
  have hInj : ∀ i, ActiveSet t' i → canonDepth t' i = canonDepth t' v.toNat → i = v.toNat := by
    intro i hi heq
    rw [hcd] at heq
    rcases hAct' i hi with hOld | rfl
    · have := canonDepth_lt_activeDepth hsv hac hOld
      have hsame : canonDepth t' i = canonDepth t i :=
        canonDepth_ext hsv hsv' hext1.nextFVar_le hext1.parent_agree i
          (activeSet_lt_nextFVarId hsv hOld).1 (activeSet_lt_nextFVarId hsv hOld).2
      omega
    · rfl
  rw [renFV_abstract1_partial hInj (zeta Bt) 0 (fVarsOrdered_to_fVarsIn (fVarsOrdered_zeta hBt)), hcd]

/-! ## 3. Positive Cache Invariants, `WorkerInv`, `WorkerPostBase`, `resetSession`, & `beginTask` -/

/-- Semantic cache entry for `whnfCoreC` / `whnfC` (`EpochMap32`):
session-invariant under `ArenaExt` and `FVarTableExt`! -/
@[expose] def WhnfCacheEntry (envAt : UInt32 → Env .anon) (a : ConIxArena) (t : ScopedFVarTable)
    (k v reqLim caps : UInt32) : Prop :=
  isSentinel32 v = false ∧
  ∃ E Out : Expr .anon,
    ExprDenotes a k E ∧ ExprDenotes a v Out ∧
    FVarsOrdered (fun u => 0 < u ∧ u < t.nextFVarId.toNat) E ∧
    FVarsSub Out E ∧ FVarsSelfOrdered Out ∧
    ∀ (lim c : UInt32) (d : Nat),
      reqLim.toNat ≤ lim.toNat → capsCompatible caps c = true →
      CapsSound a.env envAt lim c →
      FVarsOrdered (· < d) (renCanon t E) →
      KhmRedLE_C (envAt lim) d (renCanon t E) (renCanon t Out)

/-- Semantic cache entry for `inferC` (`g = .full`) and `inferIOC` (`g = .io`). -/
@[expose] def InferCacheEntry (envAt : UInt32 → Env .anon) (g : Grade)
    (a : ConIxArena) (t : ScopedFVarTable) (k v reqLim caps : UInt32) : Prop :=
  isSentinel32 v = false ∧
  ∃ E T : Expr .anon,
    ExprDenotes a k E ∧ ExprDenotes a v T ∧
    FVarsOrdered (fun u => 0 < u ∧ u < t.nextFVarId.toNat) E ∧
    FVarsSub T E ∧ FVarsSelfOrdered T ∧
    ∀ (lim c : UInt32) (d : Nat),
      reqLim.toNat ≤ lim.toNat → capsCompatible caps c = true →
      CapsSound a.env envAt lim c →
      FVarsOrdered (· < d) (renCanon t E) →
      KhmInferLE_C (envAt lim) g d (renCanon t E) (renCanon t T)

/-- Semantic cache entry for `defeqC` (`EpochMap64`, keyed by `packPair30`). -/
@[expose] def DefEqCacheEntry (envAt : UInt32 → Env .anon)
    (a : ConIxArena) (t : ScopedFVarTable) (key : UInt64) (v reqLim caps : UInt32) : Prop :=
  v = acceptVerdict32 →
  ∃ (x y : ExprId) (X Y : Expr .anon),
    key = packPair30 x y ∧
    ExprDenotes a x X ∧ ExprDenotes a y Y ∧
    FVarsOrdered (fun u => 0 < u ∧ u < t.nextFVarId.toNat) X ∧
    FVarsOrdered (fun u => 0 < u ∧ u < t.nextFVarId.toNat) Y ∧
    ∀ (lim c : UInt32) (d : Nat),
      reqLim.toNat ≤ lim.toNat → capsCompatible caps c = true →
      CapsSound a.env envAt lim c →
      FVarsOrdered (· < d) (renCanon t X) →
      FVarsOrdered (· < d) (renCanon t Y) →
      KhmDefEq (envAt lim) d (renCanon t X) (renCanon t Y)

theorem whnfCacheInv_mono {envAt : UInt32 → Env .anon} {a a' : ConIxArena}
    {t t' : ScopedFVarTable} {ep : UInt32} {m : EpochMap32}
    (hextA : ArenaExt a a') (hsv : t.ScopeValid ep) (hsv' : t'.ScopeValid ep)
    (hextT : FVarTableExt t t') (hinv : m.Inv (WhnfCacheEntry envAt a t) ep) :
    m.Inv (WhnfCacheEntry envAt a' t') ep := by
  refine ⟨hinv.1, hinv.2.1, fun i hi hst => ?_⟩
  obtain ⟨hns, E, Out, hE, hOut, hIn, hSub, hSelf, hRed⟩ := hinv.2.2 i hi hst
  have hOutIn : FVarsOrdered (fun u => 0 < u ∧ u < t.nextFVarId.toNat) Out :=
    fVarsOrdered_of_sub hIn hSub hSelf
  have hrcE := renCanon_ext hsv hsv' hextT hIn
  have hrcO := renCanon_ext hsv hsv' hextT hOutIn
  refine ⟨hns, E, Out, hE.mono hextA, hOut.mono hextA,
    fVarsOrdered_mono (fun _ ⟨h1, h2⟩ => ⟨h1, Nat.lt_of_lt_of_le h2 hextT.nextFVar_le⟩) hIn,
    hSub, hSelf, fun lim c d hlim hcomp hcs hOrd => ?_⟩
  rw [hrcE] at hOrd ⊢; rw [hrcO]
  exact hRed lim c d hlim hcomp (hextA.env_eq_get ▸ hcs) hOrd

theorem inferCacheInv_mono {envAt : UInt32 → Env .anon} {g : Grade} {a a' : ConIxArena}
    {t t' : ScopedFVarTable} {ep : UInt32} {m : EpochMap32}
    (hextA : ArenaExt a a') (hsv : t.ScopeValid ep) (hsv' : t'.ScopeValid ep)
    (hextT : FVarTableExt t t') (hinv : m.Inv (InferCacheEntry envAt g a t) ep) :
    m.Inv (InferCacheEntry envAt g a' t') ep := by
  refine ⟨hinv.1, hinv.2.1, fun i hi hst => ?_⟩
  obtain ⟨hns, E, T, hE, hT, hIn, hSub, hSelf, hInf⟩ := hinv.2.2 i hi hst
  have hTIn : FVarsOrdered (fun u => 0 < u ∧ u < t.nextFVarId.toNat) T :=
    fVarsOrdered_of_sub hIn hSub hSelf
  have hrcE := renCanon_ext hsv hsv' hextT hIn
  have hrcT := renCanon_ext hsv hsv' hextT hTIn
  refine ⟨hns, E, T, hE.mono hextA, hT.mono hextA,
    fVarsOrdered_mono (fun _ ⟨h1, h2⟩ => ⟨h1, Nat.lt_of_lt_of_le h2 hextT.nextFVar_le⟩) hIn,
    hSub, hSelf, fun lim c d hlim hcomp hcs hOrd => ?_⟩
  rw [hrcE] at hOrd ⊢; rw [hrcT]
  exact hInf lim c d hlim hcomp (hextA.env_eq_get ▸ hcs) hOrd

theorem defEqCacheInv_mono {envAt : UInt32 → Env .anon} {a a' : ConIxArena}
    {t t' : ScopedFVarTable} {ep : UInt32} {m : EpochMap64}
    (hextA : ArenaExt a a') (hsv : t.ScopeValid ep) (hsv' : t'.ScopeValid ep)
    (hextT : FVarTableExt t t') (hinv : m.Inv (DefEqCacheEntry envAt a t) ep) :
    m.Inv (DefEqCacheEntry envAt a' t') ep := by
  refine ⟨hinv.1, hinv.2.1, fun i hi hst hacc => ?_⟩
  obtain ⟨x, y, X, Y, hkey, hX, hY, hInX, hInY, hDe⟩ := hinv.2.2 i hi hst hacc
  have hrcX := renCanon_ext hsv hsv' hextT hInX
  have hrcY := renCanon_ext hsv hsv' hextT hInY
  refine ⟨x, y, X, Y, hkey, hX.mono hextA, hY.mono hextA,
    fVarsOrdered_mono (fun _ ⟨h1, h2⟩ => ⟨h1, Nat.lt_of_lt_of_le h2 hextT.nextFVar_le⟩) hInX,
    fVarsOrdered_mono (fun _ ⟨h1, h2⟩ => ⟨h1, Nat.lt_of_lt_of_le h2 hextT.nextFVar_le⟩) hInY,
    fun lim c d hlim hcomp hcs hOrdX hOrdY => ?_⟩
  rw [hrcX] at hOrdX ⊢; rw [hrcY] at hOrdY ⊢
  exact hDe lim c d hlim hcomp (hextA.env_eq_get ▸ hcs) hOrdX hOrdY

/-- Complete per-worker soundness invariant for `ConIxWorker`. -/
structure WorkerInv (envAt : UInt32 → Env .anon) (w : ConIxWorker) : Prop where
  epNe0       : w.curEpoch ≠ (0 : UInt32)
  arenaInv    : ArenaInv w.arena
  wmWF        : w.wm.WellFormed
  fvarValid   : w.fvars.ScopeValid w.curEpoch
  fvarChain   : ActiveChainExact w.fvars
  fvarEntries : FVarEntriesInv w.arena w.fvars
  whnfCoreInv : w.whnfCoreC.Inv (WhnfCacheEntry envAt w.arena w.fvars) w.curEpoch
  whnfInv     : w.whnfC.Inv (WhnfCacheEntry envAt w.arena w.fvars) w.curEpoch
  rawWhnfInv  : w.rawWhnfC.Inv (WmWhnfCacheEntry envAt w.arena) w.curEpoch
  deltaInv    : w.deltaC.Inv (DeltaCacheEntry envAt w.arena) w.curEpoch
  instInv     : w.instC.Inv (InstCacheEntry w.arena) w.curEpoch
  inferInv    : w.inferC.Inv (InferCacheEntry envAt .full w.arena w.fvars) w.curEpoch
  inferIOInv  : w.inferIOC.Inv (InferCacheEntry envAt .io w.arena w.fvars) w.curEpoch
  defeqInv    : w.defeqC.Inv (DefEqCacheEntry envAt w.arena w.fvars) w.curEpoch
  lvlCacheInv : LvlLeqCacheInv w.arena w.curEpoch w.lvlLeqC
  envSim      : FastEnvSim w.arena.env envAt
  capsSound   : CapsSound w.arena.env envAt w.taskLimit w.taskCaps
  readLimLe   : w.maxReadLim.toNat ≤ w.taskLimit.toNat

/-- Base frame preservation for every recursive fast-path operation on `ConIxWorker`
(LIFO stack preservation for `argStack`, `projStack`, `envExprs`, monotonic `ArenaExt`,
balanced `FVarSameActive`, constant `(curEpoch, taskLimit, taskCaps)`, and monotone `maxReadLim`). -/
structure WorkerPostBase (envAt : UInt32 → Env .anon) (w w' : ConIxWorker) : Prop where
  arenaExt  : ArenaExt w.arena w'.arena
  inv'      : WorkerInv envAt w'
  fvarSame  : FVarSameActive w.fvars w'.fvars
  epEq      : w'.curEpoch = w.curEpoch
  tlEq      : w'.taskLimit = w.taskLimit
  tcEq      : w'.taskCaps = w.taskCaps
  mrLe      : w.maxReadLim.toNat ≤ w'.maxReadLim.toNat
  argSpEq   : w'.wm.argSp = w.wm.argSp
  argCapEq  : w'.wm.argCap = w.wm.argCap
  argKept   : ∀ idx : UInt32, idx.toNat < w.wm.argSp.toNat → w'.wm.argAt idx = w.wm.argAt idx
  projSpEq  : w'.wm.projSp = w.wm.projSp
  projCapEq : w'.wm.projCap = w.wm.projCap
  projKept  : ∀ idx : Nat, idx < w.wm.projSp.toNat →
    w'.wm.projStruct.getD idx 0 = w.wm.projStruct.getD idx 0 ∧
    w'.wm.projField.getD idx 0 = w.wm.projField.getD idx 0 ∧
    w'.wm.projArgMark.getD idx 0 = w.wm.projArgMark.getD idx 0
  envKept   : WmEnvKept w.wm w'.wm

theorem WorkerPostBase.refl {envAt : UInt32 → Env .anon} {w : ConIxWorker} (hw : WorkerInv envAt w) :
    WorkerPostBase envAt w w :=
  ⟨ArenaExt.refl _, hw, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
   rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩

theorem WorkerPostBase.trans {envAt : UInt32 → Env .anon} {w₁ w₂ w₃ : ConIxWorker}
    (h12 : WorkerPostBase envAt w₁ w₂) (h23 : WorkerPostBase envAt w₂ w₃) :
    WorkerPostBase envAt w₁ w₃ :=
  ⟨h12.arenaExt.trans h23.arenaExt, h23.inv', h12.fvarSame.trans h23.fvarSame,
   h23.epEq.trans h12.epEq, h23.tlEq.trans h12.tlEq, h23.tcEq.trans h12.tcEq,
   Nat.le_trans h12.mrLe h23.mrLe,
   h23.argSpEq.trans h12.argSpEq, h23.argCapEq.trans h12.argCapEq,
   fun idx hidx => (h23.argKept idx (h12.argSpEq.symm ▸ hidx)).trans (h12.argKept idx hidx),
   h23.projSpEq.trans h12.projSpEq, h23.projCapEq.trans h12.projCapEq,
   fun idx hidx =>
     let ⟨p1, p2, p3⟩ := h23.projKept idx (h12.projSpEq.symm ▸ hidx)
     let ⟨q1, q2, q3⟩ := h12.projKept idx hidx
     ⟨p1.trans q1, p2.trans q2, p3.trans q3⟩,
   h12.envKept.trans h23.envKept⟩

theorem WorkerInv.toWmState_inv {envAt : UInt32 → Env .anon} {w : ConIxWorker}
    (hw : WorkerInv envAt w) : WmFullStateInv envAt w.toWmState :=
  ⟨hw.arenaInv, hw.wmWF, hw.rawWhnfInv, hw.deltaInv, hw.instInv, hw.lvlCacheInv,
   hw.envSim.toEnvSim, hw.capsSound, hw.readLimLe⟩

theorem WorkerInv.ofWmState_inv {envAt : UInt32 → Env .anon} {w : ConIxWorker} {st : WmState}
    (hw : WorkerInv envAt w) (hext : ArenaExt w.arena st.arena)
    (hst : WmFullStateInv envAt st) (hep : st.curEpoch = w.curEpoch)
    (htl : st.taskLimit = w.taskLimit) (_htc : st.taskCaps = w.taskCaps) :
    WorkerInv envAt (w.ofWmState st) :=
  ⟨hw.epNe0, hst.arenaInv, hst.wmWF, hw.fvarValid, hw.fvarChain,
   hw.fvarEntries.mono hext,
   whnfCacheInv_mono hext hw.fvarValid hw.fvarValid (FVarTableExt.refl _) hw.whnfCoreInv,
   whnfCacheInv_mono hext hw.fvarValid hw.fvarValid (FVarTableExt.refl _) hw.whnfInv,
   by dsimp only [ConIxWorker.ofWmState]; rw [← hep]; exact hst.rawWhnfCache,
   by dsimp only [ConIxWorker.ofWmState]; rw [← hep]; exact hst.deltaCache,
   by dsimp only [ConIxWorker.ofWmState]; rw [← hep]; exact hst.instCache,
   inferCacheInv_mono hext hw.fvarValid hw.fvarValid (FVarTableExt.refl _) hw.inferInv,
   inferCacheInv_mono hext hw.fvarValid hw.fvarValid (FVarTableExt.refl _) hw.inferIOInv,
   defEqCacheInv_mono hext hw.fvarValid hw.fvarValid (FVarTableExt.refl _) hw.defeqInv,
   by dsimp only [ConIxWorker.ofWmState]; rw [← hep]; exact hst.lvlCache,
   by dsimp only [ConIxWorker.ofWmState]; rw [hext.env_eq_get]; exact hw.envSim,
   by dsimp only [ConIxWorker.ofWmState]; rw [hext.env_eq_get]; exact hw.capsSound,
   by dsimp only [ConIxWorker.ofWmState]; rw [← htl]; exact hst.readLimLe⟩

theorem WorkerInv.withArena {envAt : UInt32 → Env .anon} {w : ConIxWorker} {a' : ConIxArena}
    (hw : WorkerInv envAt w) (hext : ArenaExt w.arena a') (hi' : ArenaInv a') :
    WorkerInv envAt { w with arena := a' } :=
  ⟨hw.epNe0, hi', hw.wmWF, hw.fvarValid, hw.fvarChain, hw.fvarEntries.mono hext,
   whnfCacheInv_mono hext hw.fvarValid hw.fvarValid (FVarTableExt.refl _) hw.whnfCoreInv,
   whnfCacheInv_mono hext hw.fvarValid hw.fvarValid (FVarTableExt.refl _) hw.whnfInv,
   rawWhnfCacheInv_mono hext hw.rawWhnfInv,
   deltaCacheInv_mono hext hw.deltaInv,
   instCacheInv_mono hext hw.instInv,
   inferCacheInv_mono hext hw.fvarValid hw.fvarValid (FVarTableExt.refl _) hw.inferInv,
   inferCacheInv_mono hext hw.fvarValid hw.fvarValid (FVarTableExt.refl _) hw.inferIOInv,
   defEqCacheInv_mono hext hw.fvarValid hw.fvarValid (FVarTableExt.refl _) hw.defeqInv,
   lvlLeqCacheInv_mono hext hw.lvlCacheInv,
   hext.env_eq_get ▸ hw.envSim, hext.env_eq_get ▸ hw.capsSound, hw.readLimLe⟩

theorem WorkerInv.withWm {envAt : UInt32 → Env .anon} {w : ConIxWorker} {wm' : WmArea}
    (hw : WorkerInv envAt w) (hwm' : wm'.WellFormed) :
    WorkerInv envAt { w with wm := wm' } :=
  ⟨hw.epNe0, hw.arenaInv, hwm', hw.fvarValid, hw.fvarChain, hw.fvarEntries,
   hw.whnfCoreInv, hw.whnfInv, hw.rawWhnfInv, hw.deltaInv, hw.instInv,
   hw.inferInv, hw.inferIOInv, hw.defeqInv,
   hw.lvlCacheInv, hw.envSim, hw.capsSound, hw.readLimLe⟩

theorem WorkerInv.withArenaWm {envAt : UInt32 → Env .anon} {w : ConIxWorker}
    {a' : ConIxArena} {wm' : WmArea}
    (hw : WorkerInv envAt w) (hext : ArenaExt w.arena a') (hi' : ArenaInv a')
    (hwm' : wm'.WellFormed) :
    WorkerInv envAt { w with arena := a', wm := wm' } :=
  (hw.withArena hext hi').withWm hwm'

theorem WorkerInv.withFVars {envAt : UInt32 → Env .anon} {w : ConIxWorker} {t' : ScopedFVarTable}
    (hw : WorkerInv envAt w) (hext : FVarTableExt w.fvars t')
    (hsv' : t'.ScopeValid w.curEpoch) (hac' : ActiveChainExact t') (hent' : FVarEntriesInv w.arena t') :
    WorkerInv envAt { w with fvars := t' } :=
  ⟨hw.epNe0, hw.arenaInv, hw.wmWF, hsv', hac', hent',
   whnfCacheInv_mono (ArenaExt.refl _) hw.fvarValid hsv' hext hw.whnfCoreInv,
   whnfCacheInv_mono (ArenaExt.refl _) hw.fvarValid hsv' hext hw.whnfInv,
   hw.rawWhnfInv, hw.deltaInv, hw.instInv,
   inferCacheInv_mono (ArenaExt.refl _) hw.fvarValid hsv' hext hw.inferInv,
   inferCacheInv_mono (ArenaExt.refl _) hw.fvarValid hsv' hext hw.inferIOInv,
   defEqCacheInv_mono (ArenaExt.refl _) hw.fvarValid hsv' hext hw.defeqInv,
   hw.lvlCacheInv, hw.envSim, hw.capsSound, hw.readLimLe⟩

theorem WorkerInv.withMaxReadLim {envAt : UInt32 → Env .anon} {w : ConIxWorker} {lim : UInt32}
    (hw : WorkerInv envAt w) (hle : lim.toNat ≤ w.taskLimit.toNat) :
    WorkerInv envAt { w with maxReadLim := lim } :=
  ⟨hw.epNe0, hw.arenaInv, hw.wmWF, hw.fvarValid, hw.fvarChain, hw.fvarEntries,
   hw.whnfCoreInv, hw.whnfInv, hw.rawWhnfInv, hw.deltaInv, hw.instInv,
   hw.inferInv, hw.inferIOInv, hw.defeqInv,
   hw.lvlCacheInv, hw.envSim, hw.capsSound, hle⟩

theorem WorkerInv.withDefeqFailC {envAt : UInt32 → Env .anon} {w : ConIxWorker}
    {dfc : EpochMap64} {lim : UInt32}
    (hw : WorkerInv envAt w) (hle : lim.toNat ≤ w.taskLimit.toNat) :
    WorkerInv envAt { w with defeqFailC := dfc, maxReadLim := lim } :=
  ⟨hw.epNe0, hw.arenaInv, hw.wmWF, hw.fvarValid, hw.fvarChain, hw.fvarEntries,
   hw.whnfCoreInv, hw.whnfInv, hw.rawWhnfInv, hw.deltaInv, hw.instInv,
   hw.inferInv, hw.inferIOInv, hw.defeqInv,
   hw.lvlCacheInv, hw.envSim, hw.capsSound, hle⟩

theorem noteReadLim_workerInv {envAt : UInt32 → Env .anon} {w : ConIxWorker} {lim : UInt32}
    (hw : WorkerInv envAt w) (hle : lim.toNat ≤ w.taskLimit.toNat) :
    let w' := w.noteReadLim lim
    WorkerPostBase envAt w w' ∧
    w'.arena = w.arena ∧ w'.wm = w.wm ∧ w'.fvars = w.fvars ∧
    lim.toNat ≤ w'.maxReadLim.toNat := by
  unfold ConIxWorker.noteReadLim
  cases h : u32Le lim w.maxReadLim with
  | true =>
    rw [ite_true_fs]
    exact ⟨WorkerPostBase.refl hw, rfl, rfl, rfl, (u32Le_eq_true _ _).mp h⟩
  | false =>
    rw [ite_false_fs]
    have hlt : w.maxReadLim.toNat < lim.toNat := by
      by_cases h0 : w.maxReadLim.toNat < lim.toNat
      · exact h0
      · exfalso; rw [(u32Le_eq_true _ _).mpr (by omega)] at h; exact Bool.noConfusion h
    exact ⟨⟨ArenaExt.refl _, hw.withMaxReadLim hle, FVarSameActive.refl _, rfl, rfl, rfl,
            by dsimp only; omega, rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
            WmEnvKept.refl _⟩, rfl, rfl, rfl, Nat.le_refl _⟩

/-! ### 3.1 `resetBump` / `resetSession` / `beginTask` Preservation -/

@[simp] private theorem envBox_wrap_get_fs (ce : ConIxEnv) :
    (ConIxEnvBox.wrap ce).get = ce := by
  unfold ConIxEnvBox.wrap; split <;> rfl

@[simp] private theorem env_ofEnv_fs (ce : ConIxEnv) (ec lc : Nat) :
    (ConIxArena.ofEnv ce ec lc).env = ce := envBox_wrap_get_fs ce

@[simp] private theorem env_resetBump_fs (a : ConIxArena) :
    a.resetBump.env = a.env := rfl

@[simp] private theorem env_clearStamps_fs (a : ConIxArena) :
    a.clearStamps.env = a.env := rfl

private theorem liveLvlHandle_resetBump_iff (a : ConIxArena) (u : LevelId) :
    LiveLvlHandle a.resetBump u ↔ LiveLvlHandle (ConIxArena.ofEnv a.env 64 64) u := by
  unfold LiveLvlHandle
  cases isScratchHandle u with
  | true => simp [ConIxArena.resetBump, ScratchLevelSoA.resetBump, ConIxArena.ofEnv, ScratchLevelSoA.empty]
  | false => simp [env_resetBump_fs, env_ofEnv_fs]

private theorem realExprHandle_resetBump_iff (a : ConIxArena) (e : ExprId) :
    RealExprHandle a.resetBump e ↔ RealExprHandle (ConIxArena.ofEnv a.env 64 64) e := by
  unfold RealExprHandle
  cases isScratchHandle e with
  | true => simp [firstNodeHandle, ConIxArena.resetBump, ScratchExprSoA.resetBump, ConIxArena.ofEnv, ScratchExprSoA.empty]
  | false => simp [env_resetBump_fs, env_ofEnv_fs]

private theorem liveLvlSlice_resetBump_iff (a : ConIxArena) (p : UInt32) :
    LiveLvlSlice a.resetBump p ↔ LiveLvlSlice (ConIxArena.ofEnv a.env 64 64) p := by
  unfold LiveLvlSlice
  dsimp only
  cases Nat.ble 0x02000000 (lvlSliceStart p) with
  | true => simp [ConIxArena.resetBump, ScratchExprSoA.resetBump, ConIxArena.ofEnv, ScratchExprSoA.empty]
  | false => simp [env_resetBump_fs, env_ofEnv_fs]

private theorem liveLvlHandle_of_resetBump {a : ConIxArena} {u : LevelId}
    (h : LiveLvlHandle a.resetBump u) : isScratchHandle u = false ∧ LiveLvlHandle a u := by
  unfold LiveLvlHandle ConIxArena.resetBump ScratchLevelSoA.resetBump at h
  unfold LiveLvlHandle
  cases hs : isScratchHandle u with
  | true => simp [hs] at h
  | false => simp [hs] at h ⊢; exact h

private theorem realExprHandle_of_resetBump {a : ConIxArena} {e : ExprId}
    (h : RealExprHandle a.resetBump e) : isScratchHandle e = false ∧ RealExprHandle a e := by
  unfold RealExprHandle ConIxArena.resetBump ScratchExprSoA.resetBump at h
  unfold RealExprHandle
  cases hs : isScratchHandle e with
  | true => simp [hs, firstNodeHandle] at h; omega
  | false => simp [hs] at h ⊢; exact h

private theorem lvlDenotes_resetBump_to_orig {a : ConIxArena} {u : LevelId} {L : Level}
    (h : LvlDenotes a.resetBump u L) : LvlDenotes a u L := by
  induction h with
  | zero hl ht =>
    have ⟨hns, hl'⟩ := liveLvlHandle_of_resetBump hl
    refine .zero hl' ?_
    unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns] using ht
  | succ hl ht ha0 _ ih =>
    have ⟨hns, hl'⟩ := liveLvlHandle_of_resetBump hl
    refine .succ hl' ?_ ?_ ih
    · unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns] using ht
    · unfold ConIxArena.lvlArg0 at ha0 ⊢; simpa [hns] using ha0
  | max hl ht ha0 ha1 _ _ ih0 ih1 =>
    have ⟨hns, hl'⟩ := liveLvlHandle_of_resetBump hl
    refine .max hl' ?_ ?_ ?_ ih0 ih1
    · unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns] using ht
    · unfold ConIxArena.lvlArg0 at ha0 ⊢; simpa [hns] using ha0
    · unfold ConIxArena.lvlArg1 at ha1 ⊢; simpa [hns] using ha1
  | imax hl ht ha0 ha1 _ _ ih0 ih1 =>
    have ⟨hns, hl'⟩ := liveLvlHandle_of_resetBump hl
    refine .imax hl' ?_ ?_ ?_ ih0 ih1
    · unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns] using ht
    · unfold ConIxArena.lvlArg0 at ha0 ⊢; simpa [hns] using ha0
    · unfold ConIxArena.lvlArg1 at ha1 ⊢; simpa [hns] using ha1
  | param hl ht ha0 =>
    have ⟨hns, hl'⟩ := liveLvlHandle_of_resetBump hl
    refine .param hl' ?_ ?_
    · unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns] using ht
    · unfold ConIxArena.lvlArg0 at ha0 ⊢; simpa [hns] using ha0

private theorem exprDenotes_resetBump_to_orig {a : ConIxArena} {e : ExprId} {E : Expr .anon}
    (h : ExprDenotes a.resetBump e E) : ExprDenotes a e E := by
  have hInfo : ∀ x, isScratchHandle x = false → a.resetBump.exprInfo x = a.exprInfo x := fun x hx => by
    unfold ConIxArena.exprInfo; simp [hx, env_resetBump_fs]
  have hTag : ∀ x, isScratchHandle x = false → a.resetBump.exprTag x = a.exprTag x := fun x hx => by
    unfold ConIxArena.exprTag; rw [hInfo x hx]
  have hA0 : ∀ x, isScratchHandle x = false → a.resetBump.exprArg0 x = a.exprArg0 x := fun x hx => by
    unfold ConIxArena.exprArg0; simp [hx, env_resetBump_fs]
  have hA1 : ∀ x, isScratchHandle x = false → a.resetBump.exprArg1 x = a.exprArg1 x := fun x hx => by
    unfold ConIxArena.exprArg1; simp [hx, env_resetBump_fs]
  have hPw : ∀ x, isScratchHandle x = false → a.resetBump.exprPwCode x = a.exprPwCode x := fun x hx => by
    unfold ConIxArena.exprPwCode; rw [hInfo x hx]
  induction h with
  | bvar hr ht ha0 =>
    have ⟨hns, hr'⟩ := realExprHandle_of_resetBump hr
    exact .bvar hr' ((hTag _ hns).symm.trans ht) ((hA0 _ hns).symm.trans ha0)
  | fvar hr ht ha0 ha1 _ ih =>
    have ⟨hns, hr'⟩ := realExprHandle_of_resetBump hr
    exact .fvar hr' ((hTag _ hns).symm.trans ht) ((hA0 _ hns).symm.trans ha0) ((hA1 _ hns).symm.trans ha1) ih
  | sort hr ht ha0 hu =>
    have ⟨hns, hr'⟩ := realExprHandle_of_resetBump hr
    exact .sort hr' ((hTag _ hns).symm.trans ht) ((hA0 _ hns).symm.trans ha0) (lvlDenotes_resetBump_to_orig hu)
  | const0 hr ht ha0 =>
    have ⟨hns, hr'⟩ := realExprHandle_of_resetBump hr
    exact .const0 hr' ((hTag _ hns).symm.trans ht) ((hA0 _ hns).symm.trans ha0)
  | const1 hr ht ha0 ha1 hu =>
    have ⟨hns, hr'⟩ := realExprHandle_of_resetBump hr
    exact .const1 hr' ((hTag _ hns).symm.trans ht) ((hA0 _ hns).symm.trans ha0)
      ((hA1 _ hns).symm.trans ha1) (lvlDenotes_resetBump_to_orig hu)
  | @const e0 cid0 p0 us0 hr ht ha0 ha1 hsl hlen hus =>
    have ⟨hns, hr'⟩ := realExprHandle_of_resetBump hr
    have hsl' : LiveLvlSlice a p0 := by
      unfold LiveLvlSlice at hsl ⊢; dsimp only at hsl ⊢
      cases hb : Nat.ble 0x02000000 (lvlSliceStart p0) with
      | true => simp [hb, ConIxArena.resetBump, ScratchExprSoA.resetBump] at hsl ⊢; omega
      | false => simpa [hb, env_resetBump_fs] using hsl
    refine .const hr' ((hTag _ hns).symm.trans ht) ((hA0 _ hns).symm.trans ha0)
      ((hA1 _ hns).symm.trans ha1) hsl' hlen (fun i hi => ?_)
    have h1 := lvlDenotes_resetBump_to_orig (hus i hi)
    have hnb : Nat.ble 0x02000000 (lvlSliceStart p0) = false := by
      unfold LiveLvlSlice at hsl; dsimp only at hsl
      cases hb : Nat.ble 0x02000000 (lvlSliceStart p0) with
      | true => simp [hb, ConIxArena.resetBump, ScratchExprSoA.resetBump] at hsl; omega
      | false => rfl
    unfold ConIxArena.lvlSliceElemAt at h1 ⊢; simpa [hnb, env_resetBump_fs] using h1
  | app hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ⟨hns, hr'⟩ := realExprHandle_of_resetBump hr
    exact .app hr' ((hTag _ hns).symm.trans ht) ((hA0 _ hns).symm.trans ha0) ((hA1 _ hns).symm.trans ha1) ih1 ih2
  | lam hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ⟨hns, hr'⟩ := realExprHandle_of_resetBump hr
    rw [hPw _ hns]
    exact .lam hr' ((hTag _ hns).symm.trans ht) ((hA0 _ hns).symm.trans ha0) ((hA1 _ hns).symm.trans ha1) ih1 ih2
  | forallE hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ⟨hns, hr'⟩ := realExprHandle_of_resetBump hr
    rw [hPw _ hns]
    exact .forallE hr' ((hTag _ hns).symm.trans ht) ((hA0 _ hns).symm.trans ha0) ((hA1 _ hns).symm.trans ha1) ih1 ih2
  | @letE e0 ty0 ex0 v0 b0 Ty0 V0 B0 hr ht ha0 ha1 hex hx0 hx1 _ _ _ ih1 ih2 ih3 =>
    have ⟨hns, hr'⟩ := realExprHandle_of_resetBump hr
    have hnsE : isScratchHandle ex0 = false := by
      unfold LiveExtraHandle ConIxArena.resetBump ScratchExprSoA.resetBump at hex
      cases hb : isScratchHandle ex0 with | true => simp [hb] at hex | false => rfl
    have hex' : LiveExtraHandle a ex0 := by
      unfold LiveExtraHandle at hex ⊢; simpa [hnsE, env_resetBump_fs] using hex
    have hx0' : a.extra0At ex0 = v0 := by unfold ConIxArena.extra0At at hx0 ⊢; simpa [hnsE, env_resetBump_fs] using hx0
    have hx1' : a.extra1At ex0 = b0 := by unfold ConIxArena.extra1At at hx1 ⊢; simpa [hnsE, env_resetBump_fs] using hx1
    exact .letE hr' ((hTag _ hns).symm.trans ht) ((hA0 _ hns).symm.trans ha0)
      ((hA1 _ hns).symm.trans ha1) hex' hx0' hx1' ih1 ih2 ih3
  | natImm hr ht ha0 ha1 =>
    have ⟨hns, hr'⟩ := realExprHandle_of_resetBump hr
    exact .natImm hr' ((hTag _ hns).symm.trans ht) ((hA0 _ hns).symm.trans ha0) ((hA1 _ hns).symm.trans ha1)
  | @natBig e0 n0 hr ht ha0 hnat =>
    have ⟨hns, hr'⟩ := realExprHandle_of_resetBump hr
    have hnsN : isScratchHandle n0 = false := by
      unfold LiveNatHandle ConIxArena.resetBump ScratchExprSoA.resetBump at hnat
      cases hb : isScratchHandle n0 with | true => simp [hb] at hnat | false => rfl
    have hnat' : LiveNatHandle a n0 := by
      unfold LiveNatHandle at hnat ⊢; simpa [hnsN, env_resetBump_fs] using hnat
    have hnp : a.resetBump.natPoolAt n0 = a.natPoolAt n0 := by
      unfold ConIxArena.natPoolAt; simp [hnsN, env_resetBump_fs]
    rw [hnp]
    exact .natBig hr' ((hTag _ hns).symm.trans ht) ((hA0 _ hns).symm.trans ha0) hnat'
  | @strLit e0 s0 len0 hr ht ha0 ha1 hstr =>
    have ⟨hns, hr'⟩ := realExprHandle_of_resetBump hr
    have hnsS : isScratchHandle s0 = false := by
      unfold LiveStrHandle ConIxArena.resetBump ScratchExprSoA.resetBump at hstr
      cases hb : isScratchHandle s0 with | true => simp [hb] at hstr | false => rfl
    have hstr' : LiveStrHandle a s0 len0.toNat := by
      unfold LiveStrHandle ConIxArena.strOffAt at hstr ⊢; simpa [hnsS, env_resetBump_fs] using hstr
    have hstEq : a.resetBump.strLitToString e0 = a.strLitToString e0 := by
      unfold ConIxArena.strLitToString ConIxArena.strOffAt
      have ha0' : a.exprArg0 e0 = s0 := (hA0 _ hns).symm.trans ha0
      have ha1' : a.exprArg1 e0 = len0 := (hA1 _ hns).symm.trans ha1
      rw [ha0, ha1, ha0', ha1']; simp only [hnsS, Bool.false_eq_true, ↓reduceIte, env_resetBump_fs]
      have hloop : ∀ (rem i : Nat) (acc : ByteArray),
          ConIxArena.strLitBytesLoop a.resetBump false ((a.env.exprs.strOff.getD s0.toNat 0 ||| 0).toNat) len0.toNat rem i acc =
          ConIxArena.strLitBytesLoop a false ((a.env.exprs.strOff.getD s0.toNat 0 ||| 0).toNat) len0.toNat rem i acc := by
        intro rem; induction rem with
        | zero => intro _ _; rfl
        | succ rem ih =>
          intro i acc; unfold ConIxArena.strLitBytesLoop; split
          · rfl
          · have hb : a.resetBump.strByteAt false ((a.env.exprs.strOff.getD s0.toNat 0 ||| 0).toNat + i) =
                a.strByteAt false ((a.env.exprs.strOff.getD s0.toNat 0 ||| 0).toNat + i) := by
              unfold ConIxArena.strByteAt; simp [env_resetBump_fs]
            rw [hb]; exact ih (i + 1) _
      rw [hloop]
    rw [hstEq]
    exact .strLit hr' ((hTag _ hns).symm.trans ht) ((hA0 _ hns).symm.trans ha0)
      ((hA1 _ hns).symm.trans ha1) hstr'
  | @proj e0 cid0 ex0 fidx0 sub0 Sub0 hr ht ha0 ha1 hex hx0 hx1 _ ih =>
    have ⟨hns, hr'⟩ := realExprHandle_of_resetBump hr
    have hnsE : isScratchHandle ex0 = false := by
      unfold LiveExtraHandle ConIxArena.resetBump ScratchExprSoA.resetBump at hex
      cases hb : isScratchHandle ex0 with | true => simp [hb] at hex | false => rfl
    have hex' : LiveExtraHandle a ex0 := by
      unfold LiveExtraHandle at hex ⊢; simpa [hnsE, env_resetBump_fs] using hex
    have hx0' : a.extra0At ex0 = fidx0 := by unfold ConIxArena.extra0At at hx0 ⊢; simpa [hnsE, env_resetBump_fs] using hx0
    have hx1' : a.extra1At ex0 = sub0 := by unfold ConIxArena.extra1At at hx1 ⊢; simpa [hnsE, env_resetBump_fs] using hx1
    exact .proj hr' ((hTag _ hns).symm.trans ht) ((hA0 _ hns).symm.trans ha0)
      ((hA1 _ hns).symm.trans ha1) hex' hx0' hx1' ih

private theorem lvlDenotes_phaseA_resetBump {a : ConIxArena}
    (hcl : ArenaLvlClosed (ConIxArena.ofEnv a.env 64 64))
    {u : LevelId} {L : Level} (h : LvlDenotes a u L) (hns : isScratchHandle u = false) :
    LvlDenotes a.resetBump u L := by
  induction h with
  | @zero u0 hl ht =>
    have hl' : LiveLvlHandle a.resetBump u0 := by
      unfold LiveLvlHandle at hl ⊢; simpa [hns, env_resetBump_fs] using hl
    exact .zero hl' (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns, env_resetBump_fs] using ht)
  | @succ u0 a0 L0 hl ht ha0 _ ih =>
    have hl' : LiveLvlHandle a.resetBump u0 := by
      unfold LiveLvlHandle at hl ⊢; simpa [hns, env_resetBump_fs] using hl
    have hc := (hcl u0 ((liveLvlHandle_resetBump_iff a u0).mp hl')).1
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns, env_ofEnv_fs] using ht)
    have hns0 : isScratchHandle a0 = false := by
      have h0 := (liveLvlHandle_of_resetBump ((liveLvlHandle_resetBump_iff a _).mpr hc)).1
      have ha0' : (ConIxArena.ofEnv a.env 64 64).lvlArg0 u0 = a0 := by
        unfold ConIxArena.lvlArg0 at ha0 ⊢; simpa [hns, env_ofEnv_fs] using ha0
      rwa [ha0'] at h0
    exact .succ hl' (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns, env_resetBump_fs] using ht)
      (by unfold ConIxArena.lvlArg0 at ha0 ⊢; simpa [hns, env_resetBump_fs] using ha0) (ih hns0)
  | @max u0 a0 a1 L0 L1 hl ht ha0 ha1 _ _ ih0 ih1 =>
    have hl' : LiveLvlHandle a.resetBump u0 := by
      unfold LiveLvlHandle at hl ⊢; simpa [hns, env_resetBump_fs] using hl
    have ⟨hc0, hc1⟩ := (hcl u0 ((liveLvlHandle_resetBump_iff a u0).mp hl')).2
      (Or.inl (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns, env_ofEnv_fs] using ht))
    have hns0 : isScratchHandle a0 = false := by
      have h0 := (liveLvlHandle_of_resetBump ((liveLvlHandle_resetBump_iff a _).mpr hc0)).1
      have ha0' : (ConIxArena.ofEnv a.env 64 64).lvlArg0 u0 = a0 := by
        unfold ConIxArena.lvlArg0 at ha0 ⊢; simpa [hns, env_ofEnv_fs] using ha0
      rwa [ha0'] at h0
    have hns1 : isScratchHandle a1 = false := by
      have h1 := (liveLvlHandle_of_resetBump ((liveLvlHandle_resetBump_iff a _).mpr hc1)).1
      have ha1' : (ConIxArena.ofEnv a.env 64 64).lvlArg1 u0 = a1 := by
        unfold ConIxArena.lvlArg1 at ha1 ⊢; simpa [hns, env_ofEnv_fs] using ha1
      rwa [ha1'] at h1
    exact .max hl' (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns, env_resetBump_fs] using ht)
      (by unfold ConIxArena.lvlArg0 at ha0 ⊢; simpa [hns, env_resetBump_fs] using ha0)
      (by unfold ConIxArena.lvlArg1 at ha1 ⊢; simpa [hns, env_resetBump_fs] using ha1)
      (ih0 hns0) (ih1 hns1)
  | @imax u0 a0 a1 L0 L1 hl ht ha0 ha1 _ _ ih0 ih1 =>
    have hl' : LiveLvlHandle a.resetBump u0 := by
      unfold LiveLvlHandle at hl ⊢; simpa [hns, env_resetBump_fs] using hl
    have ⟨hc0, hc1⟩ := (hcl u0 ((liveLvlHandle_resetBump_iff a u0).mp hl')).2
      (Or.inr (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns, env_ofEnv_fs] using ht))
    have hns0 : isScratchHandle a0 = false := by
      have h0 := (liveLvlHandle_of_resetBump ((liveLvlHandle_resetBump_iff a _).mpr hc0)).1
      have ha0' : (ConIxArena.ofEnv a.env 64 64).lvlArg0 u0 = a0 := by
        unfold ConIxArena.lvlArg0 at ha0 ⊢; simpa [hns, env_ofEnv_fs] using ha0
      rwa [ha0'] at h0
    have hns1 : isScratchHandle a1 = false := by
      have h1 := (liveLvlHandle_of_resetBump ((liveLvlHandle_resetBump_iff a _).mpr hc1)).1
      have ha1' : (ConIxArena.ofEnv a.env 64 64).lvlArg1 u0 = a1 := by
        unfold ConIxArena.lvlArg1 at ha1 ⊢; simpa [hns, env_ofEnv_fs] using ha1
      rwa [ha1'] at h1
    exact .imax hl' (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns, env_resetBump_fs] using ht)
      (by unfold ConIxArena.lvlArg0 at ha0 ⊢; simpa [hns, env_resetBump_fs] using ha0)
      (by unfold ConIxArena.lvlArg1 at ha1 ⊢; simpa [hns, env_resetBump_fs] using ha1)
      (ih0 hns0) (ih1 hns1)
  | @param u0 p0 hl ht ha0 =>
    have hl' : LiveLvlHandle a.resetBump u0 := by
      unfold LiveLvlHandle at hl ⊢; simpa [hns, env_resetBump_fs] using hl
    exact .param hl' (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns, env_resetBump_fs] using ht)
      (by unfold ConIxArena.lvlArg0 at ha0 ⊢; simpa [hns, env_resetBump_fs] using ha0)

private theorem exprDenotes_phaseA_resetBump {a : ConIxArena}
    (hLcl : ArenaLvlClosed (ConIxArena.ofEnv a.env 64 64))
    (hEcl : ArenaExprClosed (ConIxArena.ofEnv a.env 64 64))
    {e : ExprId} {E : Expr .anon} (h : ExprDenotes a e E) (hns : isScratchHandle e = false) :
    ExprDenotes a.resetBump e E := by
  have hOfTag : ∀ x, isScratchHandle x = false → (ConIxArena.ofEnv a.env 64 64).exprTag x = a.exprTag x := fun x hx => by
    unfold ConIxArena.exprTag ConIxArena.exprInfo; simp [hx, env_ofEnv_fs]
  have hOfA0 : ∀ x, isScratchHandle x = false → (ConIxArena.ofEnv a.env 64 64).exprArg0 x = a.exprArg0 x := fun x hx => by
    unfold ConIxArena.exprArg0; simp [hx, env_ofEnv_fs]
  have hOfA1 : ∀ x, isScratchHandle x = false → (ConIxArena.ofEnv a.env 64 64).exprArg1 x = a.exprArg1 x := fun x hx => by
    unfold ConIxArena.exprArg1; simp [hx, env_ofEnv_fs]
  have hRbTag : ∀ x, isScratchHandle x = false → a.resetBump.exprTag x = a.exprTag x := fun x hx => by
    unfold ConIxArena.exprTag ConIxArena.exprInfo; simp [hx, env_resetBump_fs]
  have hRbA0 : ∀ x, isScratchHandle x = false → a.resetBump.exprArg0 x = a.exprArg0 x := fun x hx => by
    unfold ConIxArena.exprArg0; simp [hx, env_resetBump_fs]
  have hRbA1 : ∀ x, isScratchHandle x = false → a.resetBump.exprArg1 x = a.exprArg1 x := fun x hx => by
    unfold ConIxArena.exprArg1; simp [hx, env_resetBump_fs]
  have hRbPw : ∀ x, isScratchHandle x = false → a.resetBump.exprPwCode x = a.exprPwCode x := fun x hx => by
    unfold ConIxArena.exprPwCode ConIxArena.exprInfo; simp [hx, env_resetBump_fs]
  have hReal : ∀ x, isScratchHandle x = false → RealExprHandle a x → RealExprHandle a.resetBump x := fun x hx hr => by
    unfold RealExprHandle at hr ⊢; simpa [hx, env_resetBump_fs] using hr
  induction h with
  | bvar hr ht ha0 =>
    exact .bvar (hReal _ hns hr) ((hRbTag _ hns).trans ht) ((hRbA0 _ hns).trans ha0)
  | @fvar e0 fid0 ty0 Ty0 hr ht ha0 ha1 _ ih =>
    have hr' := hReal _ hns hr
    have hc := (hEcl _ ((realExprHandle_resetBump_iff a _).mp hr')).1 ((hOfTag _ hns).trans ht)
    have hns1 : isScratchHandle ty0 = false := by
      have h0 := (realExprHandle_of_resetBump ((realExprHandle_resetBump_iff a _).mpr hc)).1
      rwa [(hOfA1 _ hns).trans ha1] at h0
    exact .fvar hr' ((hRbTag _ hns).trans ht) ((hRbA0 _ hns).trans ha0) ((hRbA1 _ hns).trans ha1) (ih hns1)
  | @sort e0 u0 L0 hr ht ha0 hu =>
    have hr' := hReal _ hns hr
    have hc := (hEcl _ ((realExprHandle_resetBump_iff a _).mp hr')).2.1 ((hOfTag _ hns).trans ht)
    have hns0 : isScratchHandle u0 = false := by
      have h0 := (liveLvlHandle_of_resetBump ((liveLvlHandle_resetBump_iff a _).mpr hc)).1
      rwa [(hOfA0 _ hns).trans ha0] at h0
    exact .sort hr' ((hRbTag _ hns).trans ht) ((hRbA0 _ hns).trans ha0) (lvlDenotes_phaseA_resetBump hLcl hu hns0)
  | const0 hr ht ha0 =>
    exact .const0 (hReal _ hns hr) ((hRbTag _ hns).trans ht) ((hRbA0 _ hns).trans ha0)
  | @const1 e0 cid0 u0 L0 hr ht ha0 ha1 hu =>
    have hr' := hReal _ hns hr
    have hc := (hEcl _ ((realExprHandle_resetBump_iff a _).mp hr')).2.2.1 ((hOfTag _ hns).trans ht)
    have hns1 : isScratchHandle u0 = false := by
      have h0 := (liveLvlHandle_of_resetBump ((liveLvlHandle_resetBump_iff a _).mpr hc)).1
      rwa [(hOfA1 _ hns).trans ha1] at h0
    exact .const1 hr' ((hRbTag _ hns).trans ht) ((hRbA0 _ hns).trans ha0)
      ((hRbA1 _ hns).trans ha1) (lvlDenotes_phaseA_resetBump hLcl hu hns1)
  | @const e0 cid0 p0 us0 hr ht ha0 ha1 hsl hlen hus =>
    have hr' := hReal _ hns hr
    have ⟨hcS, hcEl⟩ := (hEcl _ ((realExprHandle_resetBump_iff a _).mp hr')).2.2.2.1 ((hOfTag _ hns).trans ht)
    rw [(hOfA1 _ hns).trans ha1] at hcS hcEl
    have hsl' : LiveLvlSlice a.resetBump p0 := (liveLvlSlice_resetBump_iff a p0).mpr hcS
    refine .const hr' ((hRbTag _ hns).trans ht) ((hRbA0 _ hns).trans ha0)
      ((hRbA1 _ hns).trans ha1) hsl' hlen (fun i hi => ?_)
    have hnb : Nat.ble 0x02000000 (lvlSliceStart p0) = false := by
      unfold LiveLvlSlice at hcS; dsimp only at hcS
      cases hb : Nat.ble 0x02000000 (lvlSliceStart p0) with
      | true => simp [hb, ConIxArena.ofEnv, ScratchExprSoA.empty] at hcS; omega
      | false => rfl
    have hci := hcEl i (hlen ▸ hi)
    have hnsi : isScratchHandle (a.lvlSliceElemAt p0 i) = false := by
      have h0 := (liveLvlHandle_of_resetBump ((liveLvlHandle_resetBump_iff a _).mpr hci)).1
      have heq : (ConIxArena.ofEnv a.env 64 64).lvlSliceElemAt p0 i = a.lvlSliceElemAt p0 i := by
        unfold ConIxArena.lvlSliceElemAt; simp [hnb, env_ofEnv_fs]
      rwa [heq] at h0
    have h1 := lvlDenotes_phaseA_resetBump hLcl (hus i hi) hnsi
    have heq2 : a.resetBump.lvlSliceElemAt p0 i = a.lvlSliceElemAt p0 i := by
      unfold ConIxArena.lvlSliceElemAt; simp [hnb, env_resetBump_fs]
    rwa [heq2]
  | @app e0 f0 x0 F0 X0 hr ht ha0 ha1 _ _ ih1 ih2 =>
    have hr' := hReal _ hns hr
    have ⟨hc0, hc1⟩ := (hEcl _ ((realExprHandle_resetBump_iff a _).mp hr')).2.2.2.2.1 (Or.inl ((hOfTag _ hns).trans ht))
    have hns0 : isScratchHandle f0 = false := by
      have h0 := (realExprHandle_of_resetBump ((realExprHandle_resetBump_iff a _).mpr hc0)).1
      rwa [(hOfA0 _ hns).trans ha0] at h0
    have hns1 : isScratchHandle x0 = false := by
      have h1 := (realExprHandle_of_resetBump ((realExprHandle_resetBump_iff a _).mpr hc1)).1
      rwa [(hOfA1 _ hns).trans ha1] at h1
    exact .app hr' ((hRbTag _ hns).trans ht) ((hRbA0 _ hns).trans ha0) ((hRbA1 _ hns).trans ha1) (ih1 hns0) (ih2 hns1)
  | @lam e0 d0 b0 D0 B0 hr ht ha0 ha1 _ _ ih1 ih2 =>
    have hr' := hReal _ hns hr
    have ⟨hc0, hc1⟩ := (hEcl _ ((realExprHandle_resetBump_iff a _).mp hr')).2.2.2.2.1 (Or.inr (Or.inl ((hOfTag _ hns).trans ht)))
    have hns0 : isScratchHandle d0 = false := by
      have h0 := (realExprHandle_of_resetBump ((realExprHandle_resetBump_iff a _).mpr hc0)).1
      rwa [(hOfA0 _ hns).trans ha0] at h0
    have hns1 : isScratchHandle b0 = false := by
      have h1 := (realExprHandle_of_resetBump ((realExprHandle_resetBump_iff a _).mpr hc1)).1
      rwa [(hOfA1 _ hns).trans ha1] at h1
    rw [← hRbPw _ hns]
    exact .lam hr' ((hRbTag _ hns).trans ht) ((hRbA0 _ hns).trans ha0) ((hRbA1 _ hns).trans ha1) (ih1 hns0) (ih2 hns1)
  | @forallE e0 d0 b0 D0 B0 hr ht ha0 ha1 _ _ ih1 ih2 =>
    have hr' := hReal _ hns hr
    have ⟨hc0, hc1⟩ := (hEcl _ ((realExprHandle_resetBump_iff a _).mp hr')).2.2.2.2.1 (Or.inr (Or.inr ((hOfTag _ hns).trans ht)))
    have hns0 : isScratchHandle d0 = false := by
      have h0 := (realExprHandle_of_resetBump ((realExprHandle_resetBump_iff a _).mpr hc0)).1
      rwa [(hOfA0 _ hns).trans ha0] at h0
    have hns1 : isScratchHandle b0 = false := by
      have h1 := (realExprHandle_of_resetBump ((realExprHandle_resetBump_iff a _).mpr hc1)).1
      rwa [(hOfA1 _ hns).trans ha1] at h1
    rw [← hRbPw _ hns]
    exact .forallE hr' ((hRbTag _ hns).trans ht) ((hRbA0 _ hns).trans ha0) ((hRbA1 _ hns).trans ha1) (ih1 hns0) (ih2 hns1)
  | @letE e0 ty0 ex0 v0 b0 Ty0 V0 B0 hr ht ha0 ha1 hex hx0 hx1 _ _ _ ih1 ih2 ih3 =>
    have hr' := hReal _ hns hr
    have ⟨hcT, hcEx, hcV, hcB⟩ := (hEcl _ ((realExprHandle_resetBump_iff a _).mp hr')).2.2.2.2.2.1 ((hOfTag _ hns).trans ht)
    rw [(hOfA0 _ hns).trans ha0] at hcT
    rw [(hOfA1 _ hns).trans ha1] at hcEx hcV hcB
    have hnsT := (realExprHandle_of_resetBump ((realExprHandle_resetBump_iff a _).mpr hcT)).1
    have hnsEx : isScratchHandle ex0 = false := by
      unfold LiveExtraHandle ConIxArena.ofEnv ScratchExprSoA.empty at hcEx
      cases hb : isScratchHandle ex0 with | true => simp [hb] at hcEx | false => rfl
    have hx0Of : (ConIxArena.ofEnv a.env 64 64).extra0At ex0 = v0 := by
      unfold ConIxArena.extra0At at hx0 ⊢; simpa [hnsEx, env_ofEnv_fs] using hx0
    have hx1Of : (ConIxArena.ofEnv a.env 64 64).extra1At ex0 = b0 := by
      unfold ConIxArena.extra1At at hx1 ⊢; simpa [hnsEx, env_ofEnv_fs] using hx1
    rw [hx0Of] at hcV; rw [hx1Of] at hcB
    have hnsV := (realExprHandle_of_resetBump ((realExprHandle_resetBump_iff a _).mpr hcV)).1
    have hnsB := (realExprHandle_of_resetBump ((realExprHandle_resetBump_iff a _).mpr hcB)).1
    have hex' : LiveExtraHandle a.resetBump ex0 := by
      unfold LiveExtraHandle at hcEx ⊢; simpa [hnsEx, env_resetBump_fs, env_ofEnv_fs] using hcEx
    have hx0' : a.resetBump.extra0At ex0 = v0 := by unfold ConIxArena.extra0At at hx0 ⊢; simpa [hnsEx, env_resetBump_fs] using hx0
    have hx1' : a.resetBump.extra1At ex0 = b0 := by unfold ConIxArena.extra1At at hx1 ⊢; simpa [hnsEx, env_resetBump_fs] using hx1
    exact .letE hr' ((hRbTag _ hns).trans ht) ((hRbA0 _ hns).trans ha0) ((hRbA1 _ hns).trans ha1)
      hex' hx0' hx1' (ih1 hnsT) (ih2 hnsV) (ih3 hnsB)
  | natImm hr ht ha0 ha1 =>
    exact .natImm (hReal _ hns hr) ((hRbTag _ hns).trans ht) ((hRbA0 _ hns).trans ha0) ((hRbA1 _ hns).trans ha1)
  | @natBig e0 n0 hr ht ha0 hnat =>
    have hr' := hReal _ hns hr
    have hcN := (hEcl _ ((realExprHandle_resetBump_iff a _).mp hr')).2.2.2.2.2.2.1 ((hOfTag _ hns).trans ht)
    rw [(hOfA0 _ hns).trans ha0] at hcN
    have hnsN : isScratchHandle n0 = false := by
      unfold LiveNatHandle ConIxArena.ofEnv ScratchExprSoA.empty at hcN
      cases hb : isScratchHandle n0 with | true => simp [hb] at hcN | false => rfl
    have hnat' : LiveNatHandle a.resetBump n0 := by
      unfold LiveNatHandle at hcN ⊢; simpa [hnsN, env_resetBump_fs, env_ofEnv_fs] using hcN
    have hnp : a.resetBump.natPoolAt n0 = a.natPoolAt n0 := by
      unfold ConIxArena.natPoolAt; simp [hnsN, env_resetBump_fs]
    rw [← hnp]
    exact .natBig hr' ((hRbTag _ hns).trans ht) ((hRbA0 _ hns).trans ha0) hnat'
  | @strLit e0 s0 len0 hr ht ha0 ha1 hstr =>
    have hr' := hReal _ hns hr
    have hcS := (hEcl _ ((realExprHandle_resetBump_iff a _).mp hr')).2.2.2.2.2.2.2.1 ((hOfTag _ hns).trans ht)
    rw [(hOfA0 _ hns).trans ha0, (hOfA1 _ hns).trans ha1] at hcS
    have hnsS : isScratchHandle s0 = false := by
      unfold LiveStrHandle ConIxArena.ofEnv ScratchExprSoA.empty at hcS
      cases hb : isScratchHandle s0 with | true => simp [hb] at hcS | false => rfl
    have hstr' : LiveStrHandle a.resetBump s0 len0.toNat := by
      unfold LiveStrHandle ConIxArena.strOffAt at hcS ⊢
      simpa [hnsS, env_resetBump_fs, env_ofEnv_fs] using hcS
    have hstEq : a.resetBump.strLitToString e0 = a.strLitToString e0 := by
      unfold ConIxArena.strLitToString ConIxArena.strOffAt
      rw [hRbA0 _ hns, hRbA1 _ hns, ha0, ha1]; simp only [hnsS, Bool.false_eq_true, ↓reduceIte, env_resetBump_fs]
      have hloop : ∀ (rem i : Nat) (acc : ByteArray),
          ConIxArena.strLitBytesLoop a.resetBump false ((a.env.exprs.strOff.getD s0.toNat 0 ||| 0).toNat) len0.toNat rem i acc =
          ConIxArena.strLitBytesLoop a false ((a.env.exprs.strOff.getD s0.toNat 0 ||| 0).toNat) len0.toNat rem i acc := by
        intro rem; induction rem with
        | zero => intro _ _; rfl
        | succ rem ih =>
          intro i acc; unfold ConIxArena.strLitBytesLoop; split
          · rfl
          · have hb : a.resetBump.strByteAt false ((a.env.exprs.strOff.getD s0.toNat 0 ||| 0).toNat + i) =
                a.strByteAt false ((a.env.exprs.strOff.getD s0.toNat 0 ||| 0).toNat + i) := by
              unfold ConIxArena.strByteAt; simp [env_resetBump_fs]
            rw [hb]; exact ih (i + 1) _
      rw [hloop]
    rw [← hstEq]
    exact .strLit hr' ((hRbTag _ hns).trans ht) ((hRbA0 _ hns).trans ha0) ((hRbA1 _ hns).trans ha1) hstr'
  | @proj e0 cid0 ex0 fidx0 sub0 Sub0 hr ht ha0 ha1 hex hx0 hx1 _ ih =>
    have hr' := hReal _ hns hr
    have ⟨hcEx, hcS⟩ := (hEcl _ ((realExprHandle_resetBump_iff a _).mp hr')).2.2.2.2.2.2.2.2 ((hOfTag _ hns).trans ht)
    rw [(hOfA1 _ hns).trans ha1] at hcEx hcS
    have hnsEx : isScratchHandle ex0 = false := by
      unfold LiveExtraHandle ConIxArena.ofEnv ScratchExprSoA.empty at hcEx
      cases hb : isScratchHandle ex0 with | true => simp [hb] at hcEx | false => rfl
    have hx1Of : (ConIxArena.ofEnv a.env 64 64).extra1At ex0 = sub0 := by
      unfold ConIxArena.extra1At at hx1 ⊢; simpa [hnsEx, env_ofEnv_fs] using hx1
    rw [hx1Of] at hcS
    have hnsS := (realExprHandle_of_resetBump ((realExprHandle_resetBump_iff a _).mpr hcS)).1
    have hex' : LiveExtraHandle a.resetBump ex0 := by
      unfold LiveExtraHandle at hcEx ⊢; simpa [hnsEx, env_resetBump_fs, env_ofEnv_fs] using hcEx
    have hx0' : a.resetBump.extra0At ex0 = fidx0 := by unfold ConIxArena.extra0At at hx0 ⊢; simpa [hnsEx, env_resetBump_fs] using hx0
    have hx1' : a.resetBump.extra1At ex0 = sub0 := by unfold ConIxArena.extra1At at hx1 ⊢; simpa [hnsEx, env_resetBump_fs] using hx1
    exact .proj hr' ((hRbTag _ hns).trans ht) ((hRbA0 _ hns).trans ha0)
      ((hRbA1 _ hns).trans ha1) hex' hx0' hx1' (ih hnsS)

private theorem arenaInv_resetBump {a : ConIxArena} (hi : ArenaInv a)
    (hLcl : ArenaLvlClosed (ConIxArena.ofEnv a.env 64 64))
    (hEcl : ArenaExprClosed (ConIxArena.ofEnv a.env 64 64)) :
    ArenaInv a.resetBump := by
  have hLvlInv : ArenaLvlInv a.resetBump := by
    refine ⟨hi.lvlInv.envZeroPos, hi.lvlInv.envMax, hi.lvlInv.envTag0,
      ⟨hi.lvlInv.sizesOk.1, Nat.zero_le _, hi.lvlInv.sizesOk.2.2.1, hi.lvlInv.sizesOk.2.2.2.1,
       hi.lvlInv.sizesOk.2.2.2.2⟩,
      fun u hu => ?_, fun {u0 _} hu => ?_⟩
    · have ⟨hns, _⟩ := liveLvlHandle_of_resetBump hu
      have h1 := hLcl u ((liveLvlHandle_resetBump_iff a u).mp hu)
      have htag : a.resetBump.lvlTag u = (ConIxArena.ofEnv a.env 64 64).lvlTag u := by
        unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hns, env_resetBump_fs, env_ofEnv_fs]
      have ha0 : a.resetBump.lvlArg0 u = (ConIxArena.ofEnv a.env 64 64).lvlArg0 u := by
        unfold ConIxArena.lvlArg0; simp [hns, env_resetBump_fs, env_ofEnv_fs]
      have ha1 : a.resetBump.lvlArg1 u = (ConIxArena.ofEnv a.env 64 64).lvlArg1 u := by
        unfold ConIxArena.lvlArg1; simp [hns, env_resetBump_fs, env_ofEnv_fs]
      rw [htag, ha0, ha1]
      exact ⟨fun h => (liveLvlHandle_resetBump_iff a _).mpr (h1.1 h),
             fun h => ⟨(liveLvlHandle_resetBump_iff a _).mpr (h1.2 h).1,
                       (liveLvlHandle_resetBump_iff a _).mpr (h1.2 h).2⟩⟩
    · have ⟨hns, _⟩ := liveLvlHandle_of_resetBump hu.live
      have hfl := hi.lvlInv.flagsSound (lvlDenotes_resetBump_to_orig hu)
      have hflEq : a.resetBump.lvlFlags u0 = a.lvlFlags u0 := by
        unfold ConIxArena.lvlFlags ConIxArena.lvlInfo; simp [hns, env_resetBump_fs]
      unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlIsNeverZero ConIxArena.lvlHasParam at hfl ⊢
      rw [hflEq]; exact hfl
  have hSz := hi.sizesOk
  have hSz' : ScratchExprSizesOk a.resetBump.scratchExprs := by
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22⟩ := hSz
    have h2Le : firstNodeHandle.toNat ≤ a.scratchExprs.exprCap.toNat := by
      have := hi.scrCountGe2; change 2 ≤ _; omega
    exact ⟨s1, h2Le, s3, s4, s5, s6, s7, s8, s9, Nat.zero_le _, s11, s12,
           Nat.zero_le _, s14, s15, Nat.zero_le _, s17, s18, Nat.zero_le _, s20, Nat.zero_le _, s22⟩
  refine ⟨hLvlInv, hi.envMax, hi.envNullZero, show 2 ≤ firstNodeHandle.toNat by decide,
    hi.scrSlot0Zero, hi.scrSlot1Zero, hSz', hi.envWF, fun e he => ?_, fun {e0 _} hE => ?_, hi.substMemoOk⟩
  · have ⟨hns, _⟩ := realExprHandle_of_resetBump he
    have hc := hEcl e ((realExprHandle_resetBump_iff a e).mp he)
    have ht : a.resetBump.exprTag e = (ConIxArena.ofEnv a.env 64 64).exprTag e := by
      unfold ConIxArena.exprTag ConIxArena.exprInfo; simp [hns, env_resetBump_fs, env_ofEnv_fs]
    have ha0 : a.resetBump.exprArg0 e = (ConIxArena.ofEnv a.env 64 64).exprArg0 e := by
      unfold ConIxArena.exprArg0; simp [hns, env_resetBump_fs, env_ofEnv_fs]
    have ha1 : a.resetBump.exprArg1 e = (ConIxArena.ofEnv a.env 64 64).exprArg1 e := by
      unfold ConIxArena.exprArg1; simp [hns, env_resetBump_fs, env_ofEnv_fs]
    rw [ht, ha0, ha1]
    refine ⟨fun h => (realExprHandle_resetBump_iff a _).mpr (hc.1 h),
            fun h => (liveLvlHandle_resetBump_iff a _).mpr (hc.2.1 h),
            fun h => (liveLvlHandle_resetBump_iff a _).mpr (hc.2.2.1 h),
            fun h => ?_,
            fun h => ⟨(realExprHandle_resetBump_iff a _).mpr (hc.2.2.2.2.1 h).1,
                      (realExprHandle_resetBump_iff a _).mpr (hc.2.2.2.2.1 h).2⟩,
            fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨hs, hel⟩ := hc.2.2.2.1 h
      refine ⟨(liveLvlSlice_resetBump_iff a _).mpr hs, fun i hi' => ?_⟩
      have hnb : Nat.ble 0x02000000 (lvlSliceStart ((ConIxArena.ofEnv a.env 64 64).exprArg1 e)) = false := by
        unfold LiveLvlSlice at hs; dsimp only at hs
        cases hb : Nat.ble 0x02000000 (lvlSliceStart ((ConIxArena.ofEnv a.env 64 64).exprArg1 e)) with
        | true =>
          rw [hb] at hs; simp only [↓reduceIte, ConIxArena.ofEnv, ScratchExprSoA.empty] at hs
          change _ + lvlSliceLen ((ConIxArena.ofEnv a.env 64 64).exprArg1 e) ≤ 0 at hs; omega
        | false => rfl
      have heq : a.resetBump.lvlSliceElemAt ((ConIxArena.ofEnv a.env 64 64).exprArg1 e) i =
          (ConIxArena.ofEnv a.env 64 64).lvlSliceElemAt ((ConIxArena.ofEnv a.env 64 64).exprArg1 e) i := by
        unfold ConIxArena.lvlSliceElemAt; simp [hnb, env_resetBump_fs, env_ofEnv_fs]
      rw [heq]; exact (liveLvlHandle_resetBump_iff a _).mpr (hel i hi')
    · obtain ⟨h1, h2, h3, h4⟩ := hc.2.2.2.2.2.1 h
      have hnsE : isScratchHandle ((ConIxArena.ofEnv a.env 64 64).exprArg1 e) = false := by
        unfold LiveExtraHandle at h2
        cases hb : isScratchHandle ((ConIxArena.ofEnv a.env 64 64).exprArg1 e) with
        | true =>
          rw [hb] at h2; simp only [↓reduceIte] at h2
          unfold ConIxArena.ofEnv ScratchExprSoA.empty at h2; exact absurd h2 (Nat.not_lt_zero _)
        | false => rfl
      have he0 : a.resetBump.extra0At ((ConIxArena.ofEnv a.env 64 64).exprArg1 e) =
          (ConIxArena.ofEnv a.env 64 64).extra0At ((ConIxArena.ofEnv a.env 64 64).exprArg1 e) := by
        unfold ConIxArena.extra0At; simp [hnsE, env_resetBump_fs, env_ofEnv_fs]
      have he1 : a.resetBump.extra1At ((ConIxArena.ofEnv a.env 64 64).exprArg1 e) =
          (ConIxArena.ofEnv a.env 64 64).extra1At ((ConIxArena.ofEnv a.env 64 64).exprArg1 e) := by
        unfold ConIxArena.extra1At; simp [hnsE, env_resetBump_fs, env_ofEnv_fs]
      exact ⟨(realExprHandle_resetBump_iff a _).mpr h1,
             by unfold LiveExtraHandle at h2 ⊢; simpa [hnsE, env_resetBump_fs, env_ofEnv_fs] using h2,
             by rw [he0]; exact (realExprHandle_resetBump_iff a _).mpr h3,
             by rw [he1]; exact (realExprHandle_resetBump_iff a _).mpr h4⟩
    · have h1 := hc.2.2.2.2.2.2.1 h
      have hnsN : isScratchHandle ((ConIxArena.ofEnv a.env 64 64).exprArg0 e) = false := by
        unfold LiveNatHandle at h1
        cases hb : isScratchHandle ((ConIxArena.ofEnv a.env 64 64).exprArg0 e) with
        | true =>
          rw [hb] at h1; simp only [↓reduceIte] at h1
          unfold ConIxArena.ofEnv ScratchExprSoA.empty at h1; exact absurd h1 (Nat.not_lt_zero _)
        | false => rfl
      unfold LiveNatHandle at h1 ⊢; simpa [hnsN, env_resetBump_fs, env_ofEnv_fs] using h1
    · have h1 := hc.2.2.2.2.2.2.2.1 h
      have hnsS : isScratchHandle ((ConIxArena.ofEnv a.env 64 64).exprArg0 e) = false := by
        unfold LiveStrHandle at h1
        cases hb : isScratchHandle ((ConIxArena.ofEnv a.env 64 64).exprArg0 e) with
        | true =>
          rw [hb] at h1; simp only [↓reduceIte] at h1
          unfold ConIxArena.ofEnv ScratchExprSoA.empty at h1; exact absurd h1.1 (Nat.not_lt_zero _)
        | false => rfl
      unfold LiveStrHandle ConIxArena.strOffAt at h1 ⊢
      simpa [hnsS, env_resetBump_fs, env_ofEnv_fs] using h1
    · obtain ⟨h1, h2⟩ := hc.2.2.2.2.2.2.2.2 h
      have hnsE : isScratchHandle ((ConIxArena.ofEnv a.env 64 64).exprArg1 e) = false := by
        unfold LiveExtraHandle at h1
        cases hb : isScratchHandle ((ConIxArena.ofEnv a.env 64 64).exprArg1 e) with
        | true =>
          rw [hb] at h1; simp only [↓reduceIte] at h1
          unfold ConIxArena.ofEnv ScratchExprSoA.empty at h1; exact absurd h1 (Nat.not_lt_zero _)
        | false => rfl
      have he1 : a.resetBump.extra1At ((ConIxArena.ofEnv a.env 64 64).exprArg1 e) =
          (ConIxArena.ofEnv a.env 64 64).extra1At ((ConIxArena.ofEnv a.env 64 64).exprArg1 e) := by
        unfold ConIxArena.extra1At; simp [hnsE, env_resetBump_fs, env_ofEnv_fs]
      exact ⟨by unfold LiveExtraHandle at h1 ⊢; simpa [hnsE, env_resetBump_fs, env_ofEnv_fs] using h1,
             by rw [he1]; exact (realExprHandle_resetBump_iff a _).mpr h2⟩
  · have ⟨hns, _⟩ := realExprHandle_of_resetBump hE.real
    have hm := hi.metaOk (exprDenotes_resetBump_to_orig hE)
    have hinfo : a.resetBump.exprInfo e0 = a.exprInfo e0 := by unfold ConIxArena.exprInfo; simp [hns, env_resetBump_fs]
    have hlo : a.resetBump.exprMaskLo e0 = a.exprMaskLo e0 := by unfold ConIxArena.exprMaskLo; simp [hns, env_resetBump_fs]
    have hhi : a.resetBump.exprMaskHi e0 = a.exprMaskHi e0 := by unfold ConIxArena.exprMaskHi; simp [hns, env_resetBump_fs]
    refine ⟨by rw [hlo, hhi]; exact hm.mask,
            by unfold ConIxArena.exprBVarBound; rw [hinfo]; exact hm.bvb,
            by unfold ConIxArena.exprHasFVar; rw [hinfo]; exact hm.noFVar,
            by unfold ConIxArena.exprHasLP; rw [hinfo]; exact hm.noLP,
            by unfold ConIxArena.exprIsProofFast; rw [hinfo]; exact hm.proofFast⟩

private theorem strLitBytesLoop_clearStamps (a : ConIxArena) (isScr : Bool) (off len : Nat) :
    ∀ (rem i : Nat) (acc : ByteArray),
      ConIxArena.strLitBytesLoop a.clearStamps isScr off len rem i acc =
      ConIxArena.strLitBytesLoop a isScr off len rem i acc
  | 0, _, _ => rfl
  | rem + 1, i, acc => by
    unfold ConIxArena.strLitBytesLoop
    split
    · rfl
    · exact strLitBytesLoop_clearStamps a isScr off len rem (i + 1) _

private theorem strLitToString_clearStamps (a : ConIxArena) (e : ExprId) :
    a.clearStamps.strLitToString e = a.strLitToString e := by
  unfold ConIxArena.strLitToString
  dsimp only
  have h := strLitBytesLoop_clearStamps a (isScratchHandle (a.exprArg0 e))
    (a.strOffAt (a.exprArg0 e)).toNat (a.exprArg1 e).toNat (a.exprArg1 e).toNat 0 ByteArray.empty
  exact congrArg (fun b => match String.fromUTF8? b with | some s => s | none => "") h

private theorem arenaInv_clearStamps {a : ConIxArena} (hi : ArenaInv a) :
    ArenaInv a.clearStamps := by
  have h3 : ∀ u L, LvlDenotes a.clearStamps u L ↔ LvlDenotes a u L := fun u L => by
    constructor <;> (intro hd; induction hd with
      | zero hl ht => exact .zero hl ht
      | succ hl ht ha0 _ ih => exact .succ hl ht ha0 ih
      | max hl ht ha0 ha1 _ _ ih0 ih1 => exact .max hl ht ha0 ha1 ih0 ih1
      | imax hl ht ha0 ha1 _ _ ih0 ih1 => exact .imax hl ht ha0 ha1 ih0 ih1
      | param hl ht ha0 => exact .param hl ht ha0)
  have h4 : ∀ e E, ExprDenotes a.clearStamps e E → ExprDenotes a e E := fun e E hd => by
    induction hd with
    | bvar hr ht ha0 => exact .bvar hr ht ha0
    | fvar hr ht ha0 ha1 _ ih => exact .fvar hr ht ha0 ha1 ih
    | sort hr ht ha0 hu => exact .sort hr ht ha0 ((h3 _ _).mp hu)
    | const0 hr ht ha0 => exact .const0 hr ht ha0
    | const1 hr ht ha0 ha1 hu => exact .const1 hr ht ha0 ha1 ((h3 _ _).mp hu)
    | const hr ht ha0 ha1 hsl hlen hus =>
      exact .const hr ht ha0 ha1 hsl hlen (fun i hi => (h3 _ _).mp (hus i hi))
    | app hr ht ha0 ha1 _ _ ih1 ih2 => exact .app hr ht ha0 ha1 ih1 ih2
    | lam hr ht ha0 ha1 _ _ ih1 ih2 => exact .lam hr ht ha0 ha1 ih1 ih2
    | forallE hr ht ha0 ha1 _ _ ih1 ih2 => exact .forallE hr ht ha0 ha1 ih1 ih2
    | letE hr ht ha0 ha1 hex hx0 hx1 _ _ _ ih1 ih2 ih3 => exact .letE hr ht ha0 ha1 hex hx0 hx1 ih1 ih2 ih3
    | natImm hr ht ha0 ha1 => exact .natImm hr ht ha0 ha1
    | natBig hr ht ha0 hnat => exact .natBig hr ht ha0 hnat
    | strLit hr ht ha0 ha1 hstr =>
      rw [strLitToString_clearStamps]; exact .strLit hr ht ha0 ha1 hstr
    | proj hr ht ha0 ha1 hex hx0 hx1 _ ih => exact .proj hr ht ha0 ha1 hex hx0 hx1 ih
  exact ⟨⟨hi.lvlInv.envZeroPos, hi.lvlInv.envMax, hi.lvlInv.envTag0, hi.lvlInv.sizesOk,
          hi.lvlInv.closed, fun hu => hi.lvlInv.flagsSound ((h3 _ _).mp hu)⟩,
         hi.envMax, hi.envNullZero, hi.scrCountGe2, hi.scrSlot0Zero, hi.scrSlot1Zero,
         hi.sizesOk, hi.envWF, hi.exprClosed, fun hE =>
           let hm := hi.metaOk (h4 _ _ hE)
           ⟨hm.mask, hm.bvb, hm.noFVar, hm.noLP, hm.proofFast⟩,
         ⟨EpochMap64.clearStamps_wellFormed hi.substMemoOk.1,
          EpochMap64.clearStamps_stampsBounded _ _,
          show (1 : UInt32) ≠ 0 by decide⟩⟩

private theorem exprDenotes_clearStamps {a : ConIxArena} {e : ExprId} {E : Expr .anon}
    (h : ExprDenotes a e E) : ExprDenotes a.clearStamps e E := by
  have h3 : ∀ u L, LvlDenotes a u L → LvlDenotes a.clearStamps u L := fun u L hd => by
    induction hd with
    | zero hl ht => exact .zero hl ht
    | succ hl ht ha0 _ ih => exact .succ hl ht ha0 ih
    | max hl ht ha0 ha1 _ _ ih0 ih1 => exact .max hl ht ha0 ha1 ih0 ih1
    | imax hl ht ha0 ha1 _ _ ih0 ih1 => exact .imax hl ht ha0 ha1 ih0 ih1
    | param hl ht ha0 => exact .param hl ht ha0
  induction h with
  | bvar hr ht ha0 => exact .bvar hr ht ha0
  | fvar hr ht ha0 ha1 _ ih => exact .fvar hr ht ha0 ha1 ih
  | sort hr ht ha0 hu => exact .sort hr ht ha0 (h3 _ _ hu)
  | const0 hr ht ha0 => exact .const0 hr ht ha0
  | const1 hr ht ha0 ha1 hu => exact .const1 hr ht ha0 ha1 (h3 _ _ hu)
  | const hr ht ha0 ha1 hsl hlen hus => exact .const hr ht ha0 ha1 hsl hlen (fun i hi => h3 _ _ (hus i hi))
  | app hr ht ha0 ha1 _ _ ih1 ih2 => exact .app hr ht ha0 ha1 ih1 ih2
  | lam hr ht ha0 ha1 _ _ ih1 ih2 => exact .lam hr ht ha0 ha1 ih1 ih2
  | forallE hr ht ha0 ha1 _ _ ih1 ih2 => exact .forallE hr ht ha0 ha1 ih1 ih2
  | letE hr ht ha0 ha1 hex hx0 hx1 _ _ _ ih1 ih2 ih3 => exact .letE hr ht ha0 ha1 hex hx0 hx1 ih1 ih2 ih3
  | natImm hr ht ha0 ha1 => exact .natImm hr ht ha0 ha1
  | natBig hr ht ha0 hnat => exact .natBig hr ht ha0 hnat
  | strLit hr ht ha0 ha1 hstr =>
    rw [← strLitToString_clearStamps]; exact .strLit hr ht ha0 ha1 hstr
  | proj hr ht ha0 ha1 hex hx0 hx1 _ ih => exact .proj hr ht ha0 ha1 hex hx0 hx1 ih

theorem resetSession_workerInv {envAt : UInt32 → Env .anon} {w : ConIxWorker}
    (hw : WorkerInv envAt w) :
    let w' := w.resetSession
    WorkerInv envAt w' ∧
    w'.arena.env = w.arena.env ∧
    w'.fvars.activeDepth = (0 : UInt32) ∧
    w'.taskLimit = w.taskLimit ∧ w'.taskCaps = w.taskCaps ∧
    w'.maxReadLim = (0 : UInt32) ∧
    (∀ e E, isScratchHandle e = false → ExprDenotes w.arena e E → ExprDenotes w'.arena e E) := by
  have hspec := nextEpoch_spec w.curEpoch
  unfold ConIxWorker.resetSession
  dsimp (config := { zeta := true, iota := false }) only
  rcases hne : nextEpoch w.curEpoch with ⟨ep', wrapped⟩
  rw [hne] at hspec
  dsimp only at hspec ⊢
  have hhiRb := arenaInv_resetBump hw.arenaInv hw.envSim.envClosed.1 hw.envSim.envClosed.2
  have hfvRs := resetSession_scopeValid hw.fvarValid
  cases wrapped with
  | true =>
    rw [ite_true_fs]
    have ⟨hEqMax, hEpInit⟩ := hspec.2.2 rfl
    have hepNe0 : ep' ≠ (0 : UInt32) := hspec.1
    have hhiCs := arenaInv_clearStamps hhiRb
    have hfvCs := clearStamps_scopeValid (ep2 := ep') hfvRs.1 hfvRs.2
    refine ⟨⟨hepNe0, hhiCs, WmArea.reset_wf hw.wmWF, hfvCs.1, hfvCs.2,
      ⟨hw.fvarEntries.activeCapLt, fun v h1 h2 => by dsimp [ScopedFVarTable.resetSession, ScopedFVarTable.clearStamps] at h2; omega⟩,
      EpochMap32.clearStamps_inv hw.whnfCoreInv.1 hepNe0 _,
      EpochMap32.clearStamps_inv hw.whnfInv.1 hepNe0 _,
      EpochMap32.clearStamps_inv hw.rawWhnfInv.1 hepNe0 _,
      EpochMap32.clearStamps_inv hw.deltaInv.1 hepNe0 _,
      EpochMap64.clearStamps_inv hw.instInv.1 hepNe0 _,
      EpochMap32.clearStamps_inv hw.inferInv.1 hepNe0 _,
      EpochMap32.clearStamps_inv hw.inferIOInv.1 hepNe0 _,
      EpochMap64.clearStamps_inv hw.defeqInv.1 hepNe0 _,
      EpochMap64.clearStamps_inv hw.lvlCacheInv.1 hepNe0 _,
      hw.envSim, hw.capsSound, Nat.zero_le _⟩,
      rfl, rfl, rfl, rfl, rfl,
      fun e E hns hE => exprDenotes_clearStamps (exprDenotes_phaseA_resetBump hw.envSim.envClosed.1 hw.envSim.envClosed.2 hE hns)⟩
  | false =>
    rw [ite_false_fs]
    have ⟨hNeMax, hEpSucc, hLt⟩ := hspec.2.1 rfl
    have hepNe0 : ep' ≠ (0 : UInt32) := hspec.1
    have hfvMono := scopeValid_mono_epoch (Nat.le_of_lt hLt) hfvRs.1
    refine ⟨⟨hepNe0, hhiRb, WmArea.reset_wf hw.wmWF, hfvMono, hfvRs.2,
      ⟨hw.fvarEntries.activeCapLt, fun v h1 h2 => by dsimp [ScopedFVarTable.resetSession] at h2; omega⟩,
      hEpSucc ▸ EpochMap32.inv_bump_epoch hw.whnfCoreInv.1 hw.whnfCoreInv.2.1 hNeMax _,
      hEpSucc ▸ EpochMap32.inv_bump_epoch hw.whnfInv.1 hw.whnfInv.2.1 hNeMax _,
      hEpSucc ▸ EpochMap32.inv_bump_epoch hw.rawWhnfInv.1 hw.rawWhnfInv.2.1 hNeMax _,
      hEpSucc ▸ EpochMap32.inv_bump_epoch hw.deltaInv.1 hw.deltaInv.2.1 hNeMax _,
      hEpSucc ▸ EpochMap64.inv_bump_epoch hw.instInv.1 hw.instInv.2.1 hNeMax _,
      hEpSucc ▸ EpochMap32.inv_bump_epoch hw.inferInv.1 hw.inferInv.2.1 hNeMax _,
      hEpSucc ▸ EpochMap32.inv_bump_epoch hw.inferIOInv.1 hw.inferIOInv.2.1 hNeMax _,
      hEpSucc ▸ EpochMap64.inv_bump_epoch hw.defeqInv.1 hw.defeqInv.2.1 hNeMax _,
      hEpSucc ▸ EpochMap64.inv_bump_epoch hw.lvlCacheInv.1 hw.lvlCacheInv.2.1 hNeMax _,
      hw.envSim, hw.capsSound, Nat.zero_le _⟩,
      rfl, rfl, rfl, rfl, rfl,
      fun e E hns hE => exprDenotes_phaseA_resetBump hw.envSim.envClosed.1 hw.envSim.envClosed.2 hE hns⟩

theorem beginTask_workerInv {envAt : UInt32 → Env .anon} {w : ConIxWorker}
    {declLimit capsSnap : UInt32}
    (hw : WorkerInv envAt w) (hcs : CapsSound w.arena.env envAt declLimit capsSnap) :
    let w0 := w.beginTask declLimit capsSnap
    WorkerInv envAt w0 ∧
    w0.arena.env = w.arena.env ∧
    w0.fvars.activeDepth = (0 : UInt32) ∧
    w0.taskLimit = declLimit ∧ w0.taskCaps = capsSnap ∧
    w0.maxReadLim = (0 : UInt32) ∧
    (∀ e E, (isScratchHandle e = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false)) →
      ExprDenotes w.arena e E → ExprDenotes w0.arena e E) := by
  unfold ConIxWorker.beginTask
  cases hnr : (w.arena.needsReset || w.fvars.needsReset) with
  | true =>
    rw [ite_true_fs]
    have hrs := resetSession_workerInv hw
    obtain ⟨hw1, henv1, had1, _, _, _, hden1⟩ := hrs
    rcases nextEpoch w.resetSession.taskEpoch with ⟨te', twr⟩
    refine ⟨⟨hw1.epNe0, hw1.arenaInv, hw1.wmWF, hw1.fvarValid, hw1.fvarChain, hw1.fvarEntries,
             hw1.whnfCoreInv, hw1.whnfInv, hw1.rawWhnfInv, hw1.deltaInv, hw1.instInv,
             hw1.inferInv, hw1.inferIOInv, hw1.defeqInv,
             hw1.lvlCacheInv, hw1.envSim, henv1.symm ▸ hcs, Nat.zero_le _⟩,
            henv1, had1, rfl, rfl, rfl, fun e E hcond hE => ?_⟩
    rcases hcond with hns | ⟨h1, h2⟩
    · exact hden1 e E hns hE
    · rw [h1, h2] at hnr; exact Bool.noConfusion hnr
  | false =>
    rw [ite_false_fs]
    have hrad := resetActiveDepth_scopeValid hw.fvarValid
    have hextF : FVarTableExt w.fvars w.fvars.resetActiveDepth := ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl⟩
    rcases nextEpoch w.taskEpoch with ⟨te', twr⟩
    refine ⟨⟨hw.epNe0, hw.arenaInv, WmArea.reset_wf hw.wmWF, hrad.1, hrad.2,
             ⟨hw.fvarEntries.activeCapLt, fun v h1 h2 => hw.fvarEntries.entries v h1 h2⟩,
             whnfCacheInv_mono (ArenaExt.refl _) hw.fvarValid hrad.1 hextF hw.whnfCoreInv,
             whnfCacheInv_mono (ArenaExt.refl _) hw.fvarValid hrad.1 hextF hw.whnfInv,
             hw.rawWhnfInv, hw.deltaInv, hw.instInv,
             inferCacheInv_mono (ArenaExt.refl _) hw.fvarValid hrad.1 hextF hw.inferInv,
             inferCacheInv_mono (ArenaExt.refl _) hw.fvarValid hrad.1 hextF hw.inferIOInv,
             defEqCacheInv_mono (ArenaExt.refl _) hw.fvarValid hrad.1 hextF hw.defeqInv,
             hw.lvlCacheInv, hw.envSim, hcs, Nat.zero_le _⟩,
            rfl, rfl, rfl, rfl, rfl, fun _ _ _ hE => hE⟩

/-! ## 4. Non-Recursive Helper Soundness (`getAppHeadLoop`, `isTypeSortPropArena`,
`checkProofFastVisible`, `unfoldHeadOnce`, `pushProjParamsLoop`, `inferProjFinish`) -/

theorem getAppHeadLoop_spec (a : ConIxArena) :
    ∀ (fuel : Nat) (e : ExprId) (n : Nat) {E : Expr .anon},
      ExprDenotes a e E →
      let (h, m) := getAppHeadLoop a fuel e n
      a.exprTag h ≠ etagApp →
      ExprDenotes a h E.getAppFn ∧ E.numArgs + n = m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e n E hE hne
    cases E with
    | app _ _ => cases hE with | app _ ht _ _ _ _ => exact absurd ht hne
    | _ => exact ⟨hE, by simp [Expr.numArgs]⟩
  | succ fuel ih =>
    intro e n E hE
    unfold getAppHeadLoop
    cases happ : (a.exprTag e == etagApp) with
    | true =>
      rw [ite_true_fs]
      intro hne
      have htEq := (beqU32_eq_true _ _).mp happ
      cases hE with
      | app _ _ ha0 _ hf _ =>
        rw [ha0] at hne ⊢
        have ⟨h1, h2⟩ := ih _ (n + 1) hf hne
        exact ⟨h1, by simp only [Expr.numArgs]; omega⟩
      | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htEq] at ht'; exact absurd ht' (by decide)
    | false =>
      rw [ite_false_fs]
      intro hne
      cases E with
      | app _ _ => cases hE with | app _ ht _ _ _ _ => exact absurd ht hne
      | _ => exact ⟨hE, by simp [Expr.numArgs]⟩

private theorem unwindArenaAppLoop_denotes_spec (a : ConIxArena) :
    ∀ (fuel : Nat) (e : ExprId) (n : Nat) {E : Expr .anon},
      ExprDenotes a e E →
      let (h, m) := unwindArenaAppLoop a fuel e n
      a.exprTag h ≠ etagApp →
      ExprDenotes a h E.getAppFn ∧ E.numArgs + n = m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e n E hE hne
    cases E with
    | app _ _ => cases hE with | app _ ht _ _ _ _ => exact absurd ht hne
    | _ => exact ⟨hE, by simp [Expr.numArgs]⟩
  | succ fuel ih =>
    intro e n E hE
    unfold unwindArenaAppLoop
    cases happ : (a.exprTag e == etagApp) with
    | true =>
      rw [ite_true_fs]
      intro hne
      have htEq := (beqU32_eq_true _ _).mp happ
      cases hE with
      | app _ _ ha0 _ hf _ =>
        rw [ha0] at hne ⊢
        have ⟨h1, h2⟩ := ih _ (n + 1) hf hne
        exact ⟨h1, by simp only [Expr.numArgs]; omega⟩
      | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htEq] at ht'; exact absurd ht' (by decide)
    | false =>
      rw [ite_false_fs]
      intro hne
      cases E with
      | app _ _ => cases hE with | app _ ht _ _ _ _ => exact absurd ht hne
      | _ => exact ⟨hE, by simp [Expr.numArgs]⟩

theorem isTypeSortPropArena_denotes_spec {a : ConIxArena} {e : ExprId} {E : Expr .anon}
    (hE : ExprDenotes a e E) (hprop : isTypeSortPropArena a e = true) :
    TypeSortPropSpec a.env E := by
  unfold isTypeSortPropArena at hprop
  cases hfa : (a.exprTag e == etagForallE) with
  | true =>
    simp only [hfa, ↓reduceIte] at hprop
    have htEq := (beqU32_eq_true _ _).mp hfa
    have hpw := (beqU32_eq_true _ _).mp hprop
    cases hE with
    | forallE _ _ _ _ _ _ =>
      rw [hpw]; left
      exact ⟨_, _, rfl⟩
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
    | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
      rw [htEq] at ht'; exact absurd ht' (by decide)
  | false =>
    simp only [hfa, Bool.false_eq_true, ↓reduceIte] at hprop
    cases hso : (a.exprTag e == etagSort) with
    | true => simp only [hso, ↓reduceIte] at hprop; exact Bool.noConfusion hprop
    | false =>
      simp only [hso, Bool.false_eq_true, ↓reduceIte] at hprop
      rcases hu : unwindArenaAppLoop a 256 e 0 with ⟨head, nArgs⟩
      rw [hu] at hprop; dsimp only at hprop
      cases hct : isConstTag (a.exprTag head) with
      | false => simp only [hct, Bool.false_eq_true, ↓reduceIte] at hprop
      | true =>
        simp only [hct, ↓reduceIte] at hprop
        cases hcid : Nat.blt (a.exprArg0 head).toNat a.env.consts.size with
        | false => simp only [hcid, Bool.false_eq_true, ↓reduceIte] at hprop
        | true =>
          simp only [hcid, ↓reduceIte] at hprop
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hprop
          have hnotApp : a.exprTag head ≠ etagApp := fun h => by rw [h] at hct; exact Bool.noConfusion hct
          have hus := unwindArenaAppLoop_denotes_spec a 256 e 0 hE
          rw [hu] at hus
          obtain ⟨hheadD, hna⟩ := hus hnotApp
          obtain ⟨us, hfnEq, hlenEq, _⟩ := hheadD.const_inv hct
          right
          exact ⟨a.exprArg0 head, us, hfnEq, (nat_blt_eq_true _ _).mp hcid,
                 (bneU32_eq_true _ _).mp hprop.1.1.1, (bneU32_eq_true _ _).mp hprop.1.1.2,
                 by have := (nat_beq_eq_true _ _).mp hprop.1.2; omega,
                 hlenEq.trans ((nat_beq_eq_true _ _).mp hprop.2)⟩

private theorem zeta_getAppFn_const : ∀ (E : Expr .anon) {k : Key .anon} {us : List Level},
    E.getAppFn = .const k us → (zeta E).getAppFn = .const k us ∧ (zeta E).numArgs = E.numArgs
  | .app f x, _, _, h => by
    have ⟨h1, h2⟩ := zeta_getAppFn_const f h
    exact ⟨h1, by simp [zeta, Expr.numArgs, h2]⟩
  | .const _ _, _, _, h => ⟨h, rfl⟩
  | .bvar _, _, _, h | .fvar _ _, _, _, h | .sort _, _, _, h
  | .lam _ _ _, _, _, h | .forallE _ _ _, _, _, h | .letE _ _ _ _, _, _, h
  | .lit _, _, _, h | .proj _ _ _, _, _, h => nomatch h

private theorem zeta_getAppFn_fvar : ∀ (E : Expr .anon) {fid : Nat} {Dom : Expr .anon},
    E.getAppFn = .fvar fid Dom → (zeta E).getAppFn = .fvar fid (zeta Dom)
  | .app f x, _, _, h => zeta_getAppFn_fvar f h
  | .fvar _ _, _, _, h => by cases h; rfl
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h
  | .lam _ _ _, _, _, h | .forallE _ _ _, _, _, h | .letE _ _ _ _, _, _, h
  | .lit _, _, _, h | .proj _ _ _, _, _, h => nomatch h

private theorem renFV_getAppFn_fvar (ρ : Nat → Nat) : ∀ (E : Expr .anon) {fid : Nat} {Dom : Expr .anon},
    E.getAppFn = .fvar fid Dom → (E.renFV ρ).getAppFn = .fvar (ρ fid) (Dom.renFV ρ)
  | .app f x, _, _, h => renFV_getAppFn_fvar ρ f h
  | .fvar _ _, _, _, h => by cases h; rfl
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h
  | .lam _ _ _, _, _, h | .forallE _ _ _, _, _, h | .letE _ _ _ _, _, _, h
  | .lit _, _, _, h | .proj _ _ _, _, _, h => nomatch h

private theorem renFV_numArgs (ρ : Nat → Nat) : ∀ E : Expr .anon, (E.renFV ρ).numArgs = E.numArgs
  | .app f x => by simp [Expr.renFV, Expr.numArgs, renFV_numArgs ρ f]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _
  | .lit _ | .proj _ _ _ => rfl

theorem checkProofFastVisible_sound {envAt : UInt32 → Env .anon} {w : ConIxWorker}
    {e : ExprId} {E : Expr .anon}
    (hw : WorkerInv envAt w) (hE : ExprDenotes w.arena e E) :
    let (w', ok) := checkProofFastVisible w e
    WorkerPostBase envAt w w' ∧
    w'.arena = w.arena ∧ w'.wm = w.wm ∧ w'.fvars = w.fvars ∧
    (ok = true → ∀ lim : UInt32, w'.maxReadLim.toNat ≤ lim.toNat →
      isProofFast (envAt lim).find? (renCanon w.fvars E) = true) := by
  have hFalse : WorkerPostBase envAt w w ∧ w.arena = w.arena ∧ w.wm = w.wm ∧ w.fvars = w.fvars ∧
      (false = true → ∀ lim : UInt32, w.maxReadLim.toNat ≤ lim.toNat →
        isProofFast (envAt lim).find? (renCanon w.fvars E) = true) :=
    ⟨WorkerPostBase.refl hw, rfl, rfl, rfl, fun h => Bool.noConfusion h⟩
  unfold checkProofFastVisible
  cases hpf : isProofFastExpr w.arena e with
  | false => rw [Bool.not_false, ite_true_fs]; exact hFalse
  | true =>
    rw [Bool.not_true, ite_false_fs]
    have hpfBitOrLam : w.arena.exprIsProofFast e = true ∨
        (w.arena.exprTag e = etagLam ∧ w.arena.exprPwCode e = pwCodeAlways) := by
      unfold isProofFastExpr at hpf
      rw [Bool.or_eq_true, Bool.or_eq_true] at hpf
      rcases hpf with (hbl | hbit) | hlam
      · left
        have heq := (beqU32_eq_true _ _).mp hbl
        subst heq
        unfold ConIxArena.exprIsProofFast ConIxArena.exprInfo
        have hns : isScratchHandle blankHandle = false := by decide
        simp only [hns, Bool.false_eq_true, ↓reduceIte, u32_or_zero]
        exact hw.arenaInv.envWF.2.2.2.2.2.2.1
      · left; exact hbit
      · right; rw [Bool.and_eq_true] at hlam
        exact ⟨(beqU32_eq_true _ _).mp hlam.1, (beqU32_eq_true _ _).mp hlam.2⟩
    have hmetaE := hw.arenaInv.metaOk hE
    cases hlam : (w.arena.exprTag e == etagLam) with
    | true =>
      rw [ite_true_fs]
      have htLam := (beqU32_eq_true _ _).mp hlam
      refine ⟨WorkerPostBase.refl hw, rfl, rfl, rfl, fun _ lim _ => ?_⟩
      cases hE with
      | lam _ _ _ _ _ _ =>
        rcases hpfBitOrLam with hbit | ⟨_, hpw⟩
        · exfalso
          rcases hmetaE.proofFast hbit with h0 | ⟨_, _, h1, _⟩ | ⟨_, _, h2, _⟩
          · simp [Expr.getAppFn] at h0
          · simp [Expr.getAppFn] at h1
          · simp [Expr.getAppFn] at h2
        · unfold renCanon; rw [renFVarExpr_eq_renFV, hpw]
          simp [zeta, Expr.renFV, isProofFast, Ix.Kernel.proofPW, PropWhen.isProp,
                decodePwCode8, pwCodeAlways, pwCodeNever]
      | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htLam] at ht'; exact absurd ht' (by decide)
    | false =>
      rw [ite_false_fs]
      have hbit : w.arena.exprIsProofFast e = true := by
        rcases hpfBitOrLam with hb | ⟨htL, _⟩
        · exact hb
        · rw [htL] at hlam; exact absurd hlam (by decide)
      have hspec := hmetaE.proofFast hbit
      rcases hgh : getAppHeadLoop w.arena 256 e 0 with ⟨h, nA⟩
      dsimp only
      cases hfv : (w.arena.exprTag h == etagFVar) with
      | true =>
        rw [ite_true_fs]
        have htFv := (beqU32_eq_true _ _).mp hfv
        have hnotApp : w.arena.exprTag h ≠ etagApp := by rw [htFv]; decide
        have hghSp := getAppHeadLoop_spec w.arena 256 e 0 hE
        rw [hgh] at hghSp
        obtain ⟨hhD, _⟩ := hghSp hnotApp
        generalize hfnDef : E.getAppFn = Efn at hhD
        cases hhD with
        | @fvar _ fid dom Dom _ _ _ ha1 hdomD =>
          rw [ha1] at *
          have hDomSpec : TypeSortPropSpec w.arena.env Dom := by
            rcases hspec with h0 | ⟨_, _, h1, _⟩ | ⟨_, Dom0, h2, hTS⟩
            · rw [hfnDef] at h0; cases h0
            · rw [hfnDef] at h1; cases h1
            · rw [hfnDef] at h2; injection h2 with _ hDeq; rwa [hDeq]
          have hfnRC : (renCanon w.fvars E).getAppFn = .fvar (canonDepth w.fvars fid.toNat) (renCanon w.fvars Dom) := by
            unfold renCanon; rw [renFVarExpr_eq_renFV, renFVarExpr_eq_renFV]
            exact renFV_getAppFn_fvar (canonDepth w.fvars) (zeta E) (zeta_getAppFn_fvar E hfnDef)
          have hnotLamRC : ∀ t b m, renCanon w.fvars E ≠ .lam t b m := fun t b m hEq => by
            have := congrArg Expr.getAppFn hEq; rw [hfnRC] at this; exact nomatch this
          have hpfEq : ∀ lim, isProofFast (envAt lim).find? (renCanon w.fvars E) =
              match typeSortPW (envAt lim).find? (renCanon w.fvars Dom) with
              | some pw => pw.isProp | none => false := fun lim => by
            unfold isProofFast Ix.Kernel.proofPW
            cases hrc : renCanon w.fvars E with
            | lam t b m => exact False.elim (hnotLamRC t b m hrc)
            | _ =>
              have hfn' : (renCanon w.fvars E).getAppFn = _ := hfnRC
              rw [hrc] at hfn'; dsimp only; rw [hfn']; rfl
          cases hdfa : (w.arena.exprTag dom == etagForallE && w.arena.exprPwCode dom == pwCodeAlways) with
          | true =>
            rw [ite_true_fs]
            have ⟨hdt, hdpw⟩ := (Bool.and_eq_true _ _).mp hdfa
            have hdtEq := (beqU32_eq_true _ _).mp hdt
            have hdpwEq := (beqU32_eq_true _ _).mp hdpw
            refine ⟨WorkerPostBase.refl hw, rfl, rfl, rfl, fun _ lim _ => ?_⟩
            rw [hpfEq lim]
            cases hdomD with
            | forallE _ _ _ _ _ _ =>
              unfold renCanon; rw [renFVarExpr_eq_renFV, hdpwEq]
              simp [zeta, Expr.renFV, typeSortPW, decodePwCode8, pwCodeAlways, pwCodeNever, PropWhen.isProp]
            | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
            | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _
            | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
            | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
              rw [hdtEq] at ht'; exact absurd ht' (by decide)
          | false =>
            rw [ite_false_fs]
            rcases hdgh : getAppHeadLoop w.arena 256 dom 0 with ⟨dh, _⟩
            dsimp only
            cases hdct : isConstTag (w.arena.exprTag dh) with
            | false => rw [ite_false_fs]; exact hFalse
            | true =>
              rw [ite_true_fs]
              have hdNotApp : w.arena.exprTag dh ≠ etagApp := fun h0 => by rw [h0] at hdct; exact Bool.noConfusion hdct
              have hdSp := getAppHeadLoop_spec w.arena 256 dom 0 hdomD
              rw [hdgh] at hdSp
              obtain ⟨hdhD, _⟩ := hdSp hdNotApp
              obtain ⟨dus', hdFnEq, _, _⟩ := hdhD.const_inv hdct
              cases hvis : w.arena.env.consts.isVisibleAt (w.arena.exprArg0 dh) w.taskLimit with
              | false => rw [Bool.not_false, ite_true_fs]; exact hFalse
              | true =>
                rw [Bool.not_true, ite_false_fs]
                have hlimLe := (declLimit_succ_le_of_visible hvis).2
                have ⟨hpb, haEq, hwmEq, hfvEq, hlimRec⟩ := noteReadLim_workerInv hw hlimLe
                refine ⟨hpb, haEq, hwmEq, hfvEq, fun _ lim hlim => ?_⟩
                rw [hpfEq lim]
                have hdVisLim := isVisibleAt_of_declLimit_succ_le hvis (Nat.le_trans hlimRec hlim)
                have hdLt : (w.arena.exprArg0 dh).toNat < w.arena.env.consts.size := by
                  unfold ConstSoA.isVisibleAt at hvis
                  exact (nat_blt_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hvis).1).1
                rcases hDomSpec with ⟨_, _, hFa⟩ | ⟨dcid0, dus0, hfn0, hlt0, hpf0, har0, hna0, hlen0⟩
                · rw [hFa] at hdFnEq; simp [Expr.getAppFn] at hdFnEq
                · rw [hdFnEq] at hfn0; injection hfn0 with hkEq husEq
                  have hcidEq : w.arena.exprArg0 dh = dcid0 := hw.envSim.keyInj hdLt hlt0 hkEq
                  subst hcidEq; subst husEq
                  have ⟨hZfn, hZna⟩ := zeta_getAppFn_const Dom hdFnEq
                  have hRCfn : (renCanon w.fvars Dom).getAppFn = .const (w.arena.env.keyOfCid (w.arena.exprArg0 dh)) dus' := by
                    unfold renCanon; rw [renFVarExpr_eq_renFV]; exact Expr.getAppFn_renFV_const hZfn
                  have hRCna : (renCanon w.fvars Dom).numArgs = Dom.numArgs := by
                    unfold renCanon; rw [renFVarExpr_eq_renFV, renFV_numArgs, hZna]
                  have hts := hw.envSim.typeSortPropConst hdVisLim hpf0 har0
                    (renCanon_noLetE w.fvars Dom) hRCfn (hRCna.trans hna0) hlen0
                  rw [hts]; rfl
        | bvar _ ht' _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
        | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
        | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
        | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
          rw [htFv] at ht'; exact absurd ht' (by decide)
      | false =>
        rw [ite_false_fs]
        cases hct : isConstTag (w.arena.exprTag h) with
        | false => rw [ite_false_fs]; exact hFalse
        | true =>
          rw [ite_true_fs]
          have hnotApp : w.arena.exprTag h ≠ etagApp := fun h0 => by rw [h0] at hct; exact Bool.noConfusion hct
          have hghSp := getAppHeadLoop_spec w.arena 256 e 0 hE
          rw [hgh] at hghSp
          obtain ⟨hhD, _⟩ := hghSp hnotApp
          obtain ⟨us', hfnEq, _, _⟩ := hhD.const_inv hct
          cases hvis : w.arena.env.consts.isVisibleAt (w.arena.exprArg0 h) w.taskLimit with
          | false => rw [Bool.not_false, ite_true_fs]; exact hFalse
          | true =>
            rw [Bool.not_true, ite_false_fs]
            have hlimLe := (declLimit_succ_le_of_visible hvis).2
            have ⟨hpb, haEq, hwmEq, hfvEq, hlimRec⟩ := noteReadLim_workerInv hw hlimLe
            refine ⟨hpb, haEq, hwmEq, hfvEq, fun _ lim hlim => ?_⟩
            have hVisLim := isVisibleAt_of_declLimit_succ_le hvis (Nat.le_trans hlimRec hlim)
            have hLt : (w.arena.exprArg0 h).toNat < w.arena.env.consts.size := by
              unfold ConstSoA.isVisibleAt at hvis
              exact (nat_blt_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hvis).1).1
            rcases hspec with h0 | ⟨cid0, us0, hfn0, hlt0, hpf0, hlen0⟩ | ⟨_, _, h2, _⟩
            · rw [hfnEq] at h0; cases h0
            · rw [hfnEq] at hfn0; injection hfn0 with hkEq husEq
              have hcidEq : w.arena.exprArg0 h = cid0 := hw.envSim.keyInj hLt hlt0 hkEq
              subst hcidEq; subst husEq
              have ⟨hZfn, _⟩ := zeta_getAppFn_const E hfnEq
              have hRCfn : (renCanon w.fvars E).getAppFn = .const (w.arena.env.keyOfCid (w.arena.exprArg0 h)) us' := by
                unfold renCanon; rw [renFVarExpr_eq_renFV]; exact Expr.getAppFn_renFV_const hZfn
              exact hw.envSim.proofFastConst hVisLim hpf0 hlen0 (renCanon_noLetE w.fvars E) hRCfn
            · rw [hfnEq] at h2; cases h2

private def WmEK_fs (wm0 : WmArea) (r : WmState × ExprId) : Prop :=
  WmEnvKept wm0 r.1.wm

private theorem wmDeltaAfterNote_envKept_fs (st1 : WmState) (e valId declReq : ExprId)
    (nLvls f : Nat) (hwm : st1.wm.WellFormed) :
    WmEK_fs st1.wm (wmDeltaAfterNote st1 e valId declReq nLvls f) := by
  unfold wmDeltaAfterNote
  dsimp (config := { zeta := true, iota := false }) only
  refine ite_elim_fs (P := WmEK_fs st1.wm) (fun _ => WmEnvKept.refl _) (fun _ => ?_)
  have hp := pushConstLvlsLoop_spec st1.arena e nLvls nLvls 0 st1.wm (Nat.zero_add _) hwm
  rcases hr : pushConstLvlsLoop st1.arena e nLvls nLvls 0 st1.wm with ⟨wm1, ok⟩
  rw [hr] at hp; dsimp only at hp ⊢
  obtain ⟨_, _, _, _, heS1, heSp1, heC1, _⟩ := hp
  have h1 : WmEnvKept st1.wm wm1 := ⟨heSp1, heC1, fun idx _ => by unfold WmArea.envAt; rw [heS1]⟩
  refine ite_elim_fs (P := WmEK_fs st1.wm) (fun _ => h1) (fun _ => ?_)
  rcases hri : exprInstLevels wm1 st1.wm.lvlSp (UInt32.ofNat nLvls) st1.curEpoch f st1.arena valId with ⟨a1, res⟩
  dsimp only
  refine ite_elim_fs (P := WmEK_fs st1.wm) (fun _ => h1) (fun _ => h1)

private theorem wmDeltaMiss_envKept_fs (st : WmState) (e : ExprId) (f : Nat) (hwm : st.wm.WellFormed) :
    WmEK_fs st.wm (wmDeltaMiss st e f) := by
  unfold wmDeltaMiss
  refine ite_elim_fs (P := WmEK_fs st.wm) (fun _ => WmEnvKept.refl _) (fun _ =>
    ite_elim_fs (P := WmEK_fs st.wm) (fun _ => WmEnvKept.refl _) (fun _ =>
    ite_elim_fs (P := WmEK_fs st.wm) (fun _ => WmEnvKept.refl _) (fun _ =>
    ite_elim_fs (P := WmEK_fs st.wm) (fun _ => WmEnvKept.refl _) (fun _ => ?_))))
  have hw1 : (st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 e) + (1 : UInt32))).wm = st.wm := by
    unfold WmState.noteReadLim; split <;> rfl
  have h := wmDeltaAfterNote_envKept_fs
    (st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 e) + (1 : UInt32)))
    e (st.arena.env.consts.valAt (st.arena.exprArg0 e))
    (st.arena.env.consts.declLimitAt (st.arena.exprArg0 e) + (1 : UInt32))
    (st.arena.exprConstLvlCount e) f (hw1 ▸ hwm)
  unfold WmEK_fs at h ⊢; rwa [hw1] at h

private theorem wmDelta_envKept_fs (st : WmState) (e : ExprId) (f : Nat) (hwm : st.wm.WellFormed) :
    WmEK_fs st.wm (wmDelta st e f) := by
  unfold wmDelta
  refine ite_elim_fs (P := WmEK_fs st.wm) (fun _ => ?_) (fun _ => wmDeltaMiss_envKept_fs st e f hwm)
  refine ite_elim_fs (P := WmEK_fs st.wm)
    (fun _ => by unfold WmEK_fs; dsimp only; unfold WmState.noteReadLim; split <;> exact WmEnvKept.refl _)
    (fun _ => wmDeltaMiss_envKept_fs st e f hwm)

private theorem runWmDelta_inv {w w1 : ConIxWorker} {wm1 : WmArea} {head : ExprId} {fuel : Nat}
    {r : ExprId} (h : w.runWmDelta wm1 head fuel = ⟨w1, r⟩) :
    ∃ st1 : WmState, wmDelta ({ w with wm := wm1 }).toWmState head fuel = (st1, r) ∧
      w1 = w.ofWmState st1 := by
  cases w
  unfold ConIxWorker.runWmDelta at h
  dsimp only [ConIxWorker.toWmState, ConIxWorker.ofWmState] at h ⊢
  rcases hp : wmDelta _ head fuel with ⟨s, x⟩
  rw [hp] at h; cases h; exact ⟨s, rfl, rfl⟩

theorem runWmInstLevelsCached_inv {w w1 : ConIxWorker} {constExpr rawExpr : ExprId}
    {nLvls fuel : Nat} {r : ExprId}
    (h : w.runWmInstLevelsCached constExpr rawExpr nLvls fuel = ⟨w1, r⟩) :
    ∃ st1 : WmState, wmInstLevelsCached w.toWmState constExpr rawExpr nLvls fuel = (st1, r) ∧
      w1 = w.ofWmState st1 := by
  cases w
  unfold ConIxWorker.runWmInstLevelsCached at h
  dsimp only [ConIxWorker.toWmState, ConIxWorker.ofWmState] at h ⊢
  rcases hp : wmInstLevelsCached _ constExpr rawExpr nLvls fuel with ⟨s, x⟩
  rw [hp] at h; cases h; exact ⟨s, rfl, rfl⟩

theorem runWmRunLoop_inv {w w1 : ConIxWorker} {fuel : Nat} {doDelta allowZeta : Bool}
    {cur argBase projBase : UInt32} {r : WmStepRes}
    (h : w.runWmRunLoop fuel doDelta allowZeta cur argBase projBase = ⟨w1, r⟩) :
    ∃ st1 : WmState, wmRunLoop fuel doDelta allowZeta w.toWmState cur argBase projBase = (st1, r) ∧
      w1 = w.ofWmState st1 := by
  cases w
  unfold ConIxWorker.runWmRunLoop ConIxWorker.runWmRunLoopGo at h
  dsimp only [ConIxWorker.toWmState, ConIxWorker.ofWmState] at h ⊢
  rcases hp : wmRunLoop fuel doDelta allowZeta _ cur argBase projBase with ⟨s, x⟩
  rw [hp] at h; cases h; exact ⟨s, rfl, rfl⟩

theorem runWmIotaAfterMajor_inv {w w1 : ConIxWorker}
    {recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop outerArgBase outerProjBase : UInt32}
    {r : WmStepRes}
    (h : w.runWmIotaAfterMajor recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop outerArgBase outerProjBase = ⟨w1, r⟩) :
    ∃ st1 : WmState,
      wmIotaAfterMajor 1024 512 w.toWmState w.arena.env.consts recHead majW recCid majorIdx rulePrefix
        needArgs numLvls recTop outerArgBase outerProjBase = (st1, r) ∧
      w1 = w.ofWmState st1 := by
  cases w
  unfold ConIxWorker.runWmIotaAfterMajor at h
  dsimp only [ConIxWorker.toWmState, ConIxWorker.ofWmState] at h ⊢
  rcases hp : wmIotaAfterMajor 1024 512 _ _ recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop outerArgBase outerProjBase with ⟨s, x⟩
  rw [hp] at h; cases h; exact ⟨s, rfl, rfl⟩

theorem runWmFinishStuck_inv {w w1 : ConIxWorker} {fuel : Nat} {allowZeta : Bool}
    {cur argBase projBase : UInt32} {r : WmStepRes}
    (h : w.runWmFinishStuck fuel allowZeta cur argBase projBase = ⟨w1, r⟩) :
    ∃ st1 : WmState, wmFinishStuck fuel allowZeta w.toWmState cur argBase projBase = (st1, r) ∧
      w1 = w.ofWmState st1 := by
  cases w
  unfold ConIxWorker.runWmFinishStuck at h
  dsimp only [ConIxWorker.toWmState, ConIxWorker.ofWmState] at h ⊢
  rcases hp : wmFinishStuck fuel allowZeta _ cur argBase projBase with ⟨s, x⟩
  rw [hp] at h; cases h; exact ⟨s, rfl, rfl⟩

@[simp] theorem restoreWmStacks_eq (w : ConIxWorker) (ab pb : UInt32) :
    restoreWmStacks w ab pb = { w with wm := (w.wm.setArgSp ab).setProjSp pb } := by
  cases w; rfl

@[simp] theorem setWorkerArgSp_eq (w : ConIxWorker) (wm : WmArea) (ab : UInt32) :
    setWorkerArgSp w wm ab = { w with wm := wm.setArgSp ab } := by
  cases w; rfl

theorem runConstLvlsIsEquiv_inv {w w1 : ConIxWorker} {wm2 : WmArea} {h1 h2 : ExprId}
    {r : Bool} (h : w.runConstLvlsIsEquiv wm2 h1 h2 = ⟨w1, r⟩) :
    ∃ st1 : WmState, constLvlsIsEquiv ({ w with wm := wm2 }).toWmState h1 h2 = (st1, r) ∧
      w1 = w.ofWmState st1 := by
  cases w
  unfold ConIxWorker.runConstLvlsIsEquiv at h
  dsimp only [ConIxWorker.toWmState, ConIxWorker.ofWmState] at h ⊢
  rcases hp : constLvlsIsEquiv _ h1 h2 with ⟨s, x⟩
  rw [hp] at h; cases h; exact ⟨s, rfl, rfl⟩

theorem runWmInstEnv_inv {w w1 : ConIxWorker} {envBase envLen : UInt32} {fuel : Nat}
    {e r : ExprId} (h : w.runWmInstEnv envBase envLen fuel e = ⟨w1, r⟩) :
    ∃ a1 : ConIxArena,
      (if (envLen == (0 : UInt32)) = true then (w.arena, e)
       else wmInstEnv w.wm envBase envLen w.curEpoch fuel w.arena 0 e) = (a1, r) ∧
      w1 = { w with arena := a1 } := by
  cases w
  unfold ConIxWorker.runWmInstEnv at h
  cases h0 : (beqU32 envLen (0 : UInt32)) with
  | true =>
    change (if beqU32 envLen 0 = true then _ else _) = _ at h
    rw [h0, ite_true_fs] at h
    cases h
    refine ⟨_, ?_, rfl⟩
    change (if beqU32 envLen 0 = true then _ else _) = _
    rw [h0, ite_true_fs]
  | false =>
    change (if beqU32 envLen 0 = true then _ else _) = _ at h
    rw [h0, ite_false_fs] at h
    dsimp only at h
    rcases hp : wmInstEnv _ envBase envLen _ fuel _ 0 e with ⟨a1, x⟩
    rw [hp] at h; cases h
    refine ⟨a1, ?_, rfl⟩
    change (if beqU32 envLen 0 = true then _ else _) = _
    rw [h0, ite_false_fs]

theorem runLvlIsEquiv_inv {w w1 : ConIxWorker} {u1 u2 : LevelId} {fuel : Nat}
    {r : Bool} (h : w.runLvlIsEquiv u1 u2 fuel = ⟨w1, r⟩) :
    ∃ st1 : WmState, lvlIsEquiv w.toWmState u1 u2 fuel = (st1, r) ∧
      w1 = w.ofWmState st1 := by
  cases w
  unfold ConIxWorker.runLvlIsEquiv at h
  dsimp only [ConIxWorker.toWmState, ConIxWorker.ofWmState] at h ⊢
  rcases hp : lvlIsEquiv _ u1 u2 fuel with ⟨s, x⟩
  rw [hp] at h; cases h; exact ⟨s, rfl, rfl⟩

private def UnfoldHeadPost (envAt : UInt32 → Env .anon) (w : ConIxWorker) (E : Expr .anon)
    (w' : ConIxWorker) (out : ExprId) : Prop :=
  WorkerPostBase envAt w w' ∧
  (out ≠ notFound32 → isSentinel32 out = false →
    ∃ Out : Expr .anon, ExprDenotes w'.arena out Out ∧
      FVarsSub Out E ∧ FVarsSelfOrdered Out ∧ ActiveExpr w'.fvars Out ∧
      ∀ lim : UInt32, w'.maxReadLim.toNat ≤ lim.toNat →
        KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars E) (renCanon w'.fvars Out))

theorem unfoldHeadOnce_sound {envAt : UInt32 → Env .anon} {w : ConIxWorker}
    {e : ExprId} {E : Expr .anon}
    (hw : WorkerInv envAt w) (hE : ExprDenotes w.arena e E) (hAct : ActiveExpr w.fvars E) :
    let (w', out) := unfoldHeadOnce w e
    WorkerPostBase envAt w w' ∧
    (out ≠ notFound32 → isSentinel32 out = false →
      ∃ Out : Expr .anon, ExprDenotes w'.arena out Out ∧
        FVarsSub Out E ∧ FVarsSelfOrdered Out ∧ ActiveExpr w'.fvars Out ∧
        ∀ lim : UInt32, w'.maxReadLim.toNat ≤ lim.toNat →
          KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars E) (renCanon w'.fvars Out)) := by
  rcases w with ⟨ar0, wm0, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩
  let w : ConIxWorker := ⟨ar0, wm0, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩
  change Prod2Post (UnfoldHeadPost envAt w E) (unfoldHeadOnce w e)
  dsimp only [w] at hw hE hAct ⊢
  rw [unfoldHeadOnce]
  let aBase := wm0.argSp
  have hu := unwindAppToStackLoop_spec ar0 1024 wm0 e hw.wmWF hE
  rcases hru : unwindAppToStackLoop ar0 1024 wm0 e with ⟨wm1, head, ok⟩
  rw [hru] at hu; dsimp only at hu ⊢
  obtain ⟨hwm1, haC1, heS1, heSp1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlB1, hlSp1, hlC1, hle1, haK1, hok1⟩ := hu
  have hwmReset : (wm1.setArgSp aBase).WellFormed :=
    WmArea.setArgSp_wf hwm1 (by rw [haC1]; exact hw.wmWF.1)
  have hfail0 : WorkerPostBase envAt w { w with wm := wm1.setArgSp aBase } :=
    ⟨ArenaExt.refl _, hw.withWm hwmReset, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
     rfl, haC1, haK1, hpSp1, hpC1,
     fun idx _ => by dsimp only [WmArea.setArgSp]; rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
     ⟨heSp1, heC1, fun idx _ => by unfold WmArea.envAt; dsimp only [WmArea.setArgSp]; rw [heS1]⟩⟩
  refine ite_elim_fs (P := Prod2Post (UnfoldHeadPost envAt w E)) (fun _ => ⟨hfail0, fun h => absurd rfl h⟩) (fun hcond => ?_)
  have ⟨hokT, hct⟩ : ok = true ∧ isConstTag (ar0.exprTag head) = true := by
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hcond
    exact ⟨by cases ok <;> simp at h1 ⊢, by cases h : isConstTag (ar0.exprTag head) <;> simp [h] at h2 ⊢⟩
  obtain ⟨hheadD, hargsD⟩ := hok1 hokT
  obtain ⟨us, hfnEq, _, _⟩ := hheadD.const_inv hct
  let st0 : WmState := ⟨ar0, wm1, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩
  have hst0Inv : WmFullStateInv envAt st0 := (hw.withWm hwm1).toWmState_inv
  have hdel := wmDelta_sound (instFuel := 1024) hst0Inv (hfnEq ▸ hheadD) hct
  change Prod2Post (UnfoldHeadPost envAt w E)
    (let p := wmDelta st0 head 1024
     unfoldHeadAfterDelta p.1 fv0 wcc0 wc0 inf0 iio0 deq0 dfc0 te0 aBase p.2)
  rcases hrd : wmDelta st0 head 1024 with ⟨st1, body⟩
  rw [hrd] at hdel; dsimp only [Prod.fst, Prod.snd] at hdel ⊢
  obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1,
          haS1, haSp1, haC1', hpSt1', hpFd1', hpMk1', hpSp1', hpC1', hdelOk⟩ := hdel
  dsimp only [st0] at hext1 hep1 htl1 htc1 hmr1 haS1 haSp1 haC1' hpSt1' hpFd1' hpMk1' hpSp1' hpC1'
  have hwmEnvD : WmEnvKept wm1 st1.wm := by
    have h := wmDelta_envKept_fs st0 head 1024 hwm1
    rw [hrd] at h; exact h
  rcases st1 with ⟨ar1, wmD, rwc1, dc1, ic1, ll1, ep1, tl1, tc1, mrl1⟩
  dsimp only at hext1 hst1 hep1 htl1 htc1 hmr1 haS1 haSp1 haC1' hpSt1' hpFd1' hpMk1' hpSp1' hpC1' hdelOk hwmEnvD
  subst ep1 tl1 tc1
  let st1 : WmState := ⟨ar1, wmD, rwc1, dc1, ic1, ll1, ep0, tl0, tc0, mrl1⟩
  let w1 := w.ofWmState st1
  have hw1Inv : WorkerInv envAt w1 := hw.ofWmState_inv hext1 hst1 rfl rfl rfl
  have hwmEnv01 : WmEnvKept w.wm wmD :=
    WmEnvKept.trans ⟨heSp1, heC1, fun idx _ => by unfold WmArea.envAt; rw [heS1]⟩ hwmEnvD
  rw [unfoldHeadAfterDelta]
  refine ite_elim_fs (P := Prod2Post (UnfoldHeadPost envAt w E)) (fun hbad => ?_) (fun hbad => ?_)
  · have hwm1R : (wmD.setArgSp aBase).WellFormed :=
      WmArea.setArgSp_wf hst1.wmWF (by rw [haC1', haC1]; exact hw.wmWF.1)
    refine ⟨⟨hext1, hw1Inv.withWm hwm1R, FVarSameActive.refl _, rfl, rfl, rfl, hmr1,
             rfl, haC1'.trans haC1,
             fun idx hidx => (by unfold WmArea.argAt; dsimp only [WmArea.setArgSp]; rw [haS1] : (wmD.setArgSp aBase).argAt idx = wm1.argAt idx).trans (haK1 idx hidx),
             hpSp1'.trans hpSp1, hpC1'.trans hpC1,
             fun idx _ => by dsimp only [WmArea.setArgSp]; rw [hpSt1', hpFd1', hpMk1', hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
             hwmEnv01⟩, fun hne hns => ?_⟩
    rcases (Bool.or_eq_true _ _).mp hbad with h1 | h2
    · exact absurd ((beqU32_eq_true _ _).mp h1) hne
    · exact absurd h2 (by rw [hns]; decide)
  · have ⟨_, hnsB⟩ := Bool.or_eq_false_iff.mp hbad
    obtain ⟨Body, hBodyD, hBodyOrd, hDelRed⟩ := hdelOk hnsB
    have hargs1 : ArgStackDenotes ar1 wmD w.wm.argSp wmD.argSp E.getAppArgs := by
      have h0 := (hargsD.mono hext1).agree (by rw [haSp1]; exact Nat.le_refl _) (fun idx _ => by unfold WmArea.argAt; rw [haS1])
      rwa [← haSp1] at h0
    have hrb := rebuildArgsLoop_spec aBase ep0 1024 ar1 wmD body
      hst1.arenaInv hst1.wmWF hBodyD hargs1
    rcases hrrb : rebuildArgsLoop aBase ep0 1024 ar1 wmD body with ⟨a1, wm2, rebuilt⟩
    rw [hrrb] at hrb; dsimp only [Prod.fst, Prod.snd] at hrb ⊢
    obtain ⟨hext2, hi2, hwm2, haS2, haSp2, haC2, heS2, heSp2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, _, _, _, hrbOk⟩ := hrb
    have hwmEnv02 : WmEnvKept w.wm wm2 := hwmEnv01.trans ⟨heSp2, heC2, fun idx _ => by unfold WmArea.envAt; rw [heS2]⟩
    refine ⟨⟨hext1.trans hext2, hw1Inv.withArenaWm hext2 hi2 hwm2, FVarSameActive.refl _,
             rfl, rfl, rfl, hmr1, haSp2, haC2.trans (haC1'.trans haC1),
             fun idx hidx => by
               have h1 : wm2.argAt idx = wmD.argAt idx := by unfold WmArea.argAt; rw [haS2]
               have h2 : wmD.argAt idx = wm1.argAt idx := by unfold WmArea.argAt; rw [haS1]
               exact h1.trans (h2.trans (haK1 idx hidx)),
             hpSp2.trans (hpSp1'.trans hpSp1), hpC2.trans (hpC1'.trans hpC1),
             fun idx _ => by dsimp only; rw [hpSt2, hpFd2, hpMk2, hpSt1', hpFd1', hpMk1', hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
             hwmEnv02⟩, fun _ hnsR => ?_⟩
    have hOutD := hrbOk hnsR
    have hRedRaw : ∀ lim : UInt32, w1.maxReadLim.toNat ≤ lim.toNat →
        KhmRedLE (envAt lim) w.fvars.nextFVarId.toNat E (Expr.mkAppN Body E.getAppArgs) := fun lim hlim => by
      have h0 := (hfnEq ▸ hDelRed lim w.fvars.nextFVarId.toNat hlim).mkAppN_fn E.getAppArgs
      rwa [mkAppN_getAppFn_getAppArgs E] at h0
    have hOutOrd : ∀ S : Nat → Prop, FVarsOrdered S E → FVarsOrdered S (Expr.mkAppN Body E.getAppArgs) := by
      intro S hEO
      have hEeq : E = Expr.mkAppN E.getAppFn E.getAppArgs := (mkAppN_getAppFn_getAppArgs E).symm
      rw [hEeq, fVarsOrdered_mkAppN_iff_fs] at hEO
      exact (fVarsOrdered_mkAppN_iff_fs _ _).mpr ⟨hBodyOrd S, hEO.2⟩
    have hOutAct : ActiveExpr w.fvars (Expr.mkAppN Body E.getAppArgs) := hOutOrd _ hAct
    have hEocc : FVarsOrdered (OccFVarExpr E) E :=
      fVarsOrdered_iff_in_and_self.mpr ⟨fun _ h => h, (fVarsOrdered_iff_in_and_self.mp hAct).2⟩
    have ⟨hOutSub, hOutSelf⟩ := fVarsSub_of_fVarsOrdered_in (hOutOrd _ hEocc)
    refine ⟨Expr.mkAppN Body E.getAppArgs, hOutD, hOutSub, hOutSelf, hOutAct, fun lim hlim => ?_⟩
    exact khmRedLE_to_canon (hw.envSim.storeClosed lim) hw.fvarValid hw.fvarChain
      hAct (hRedRaw lim hlim)

private theorem u32_env_slice_idx_top (base len : UInt32)
    (hsum : base.toNat + len.toNat < 2 ^ 32) (hpos : 1 ≤ len.toNat) :
    (base + len - (1 : UInt32) - UInt32.ofNat 0).toNat = base.toNat + len.toNat - 1 := by
  have h1 : (base + len).toNat = base.toNat + len.toNat := u32_add_toNat_fs hsum
  have h2 : (base + len - (1 : UInt32)).toNat = base.toNat + len.toNat - 1 := by
    rw [u32_sub_toNat_fs (by show (1 : UInt32).toNat ≤ _; rw [h1]; change 1 ≤ _; omega), h1]; rfl
  rw [u32_sub_toNat_fs (by simp), h2]; simp

private theorem u32_env_slice_idx_step (base len : UInt32) (k : Nat)
    (hsum : base.toNat + len.toNat < 2 ^ 32) (hk : k < len.toNat) :
    (base + len - (1 : UInt32) - UInt32.ofNat k).toNat = base.toNat + len.toNat - 1 - k := by
  have h1 : (base + len).toNat = base.toNat + len.toNat := u32_add_toNat_fs hsum
  have h2 : (base + len - (1 : UInt32)).toNat = base.toNat + len.toNat - 1 := by
    rw [u32_sub_toNat_fs (by show (1 : UInt32).toNat ≤ _; rw [h1]; change 1 ≤ _; omega), h1]; rfl
  have hk32 : (UInt32.ofNat k).toNat = k := u32_ofNat_toNat_fs (by omega)
  rw [u32_sub_toNat_fs (by rw [h2, hk32]; omega), h2, hk32]

theorem pushProjParamsLoop_spec (a : ConIxArena) (wm : WmArea) (argBase : UInt32)
    {targs : List (Expr .anon)} (hargsBv : ∀ x ∈ targs, x.bvarBound = 0) :
    ∀ (rem j : Nat) (wmc : WmArea) (acc : List (Expr .anon)),
      j + rem = targs.length →
      wmc.WellFormed →
      wmc.argStack = wm.argStack → wmc.argSp = wm.argSp → wmc.argCap = wm.argCap →
      ArgStackDenotes a wm argBase wm.argSp targs →
      WmEnvSliceDenotes a wmc (wmc.envSp - UInt32.ofNat j) (UInt32.ofNat j) acc →
      j ≤ wmc.envSp.toNat → acc = (targs.take j).reverse →
      let (wm', ok) := pushProjParamsLoop targs.length rem j wmc
      wm'.WellFormed ∧
      wm'.argStack = wmc.argStack ∧ wm'.argSp = wmc.argSp ∧ wm'.argCap = wmc.argCap ∧
      wm'.envCap = wmc.envCap ∧
      wm'.projStruct = wmc.projStruct ∧ wm'.projField = wmc.projField ∧ wm'.projArgMark = wmc.projArgMark ∧
      wm'.projSp = wmc.projSp ∧ wm'.projCap = wmc.projCap ∧
      wm'.lvlBuf = wmc.lvlBuf ∧ wm'.lvlSp = wmc.lvlSp ∧ wm'.lvlCap = wmc.lvlCap ∧
      (wmc.envSp - UInt32.ofNat j).toNat ≤ wm'.envSp.toNat ∧
      (∀ idx : UInt32, idx.toNat < (wmc.envSp - UInt32.ofNat j).toNat → wm'.envAt idx = wmc.envAt idx) ∧
      (ok = true →
        wm'.envSp.toNat = wmc.envSp.toNat + rem ∧
        WmEnvSliceDenotes a wm' (wmc.envSp - UInt32.ofNat j) (UInt32.ofNat targs.length) targs.reverse)
  | 0, j, wmc, acc, heq, hwm, _, _, _, _, hsl, hjLe, hacc => by
    unfold pushProjParamsLoop; dsimp only
    have hj : j = targs.length := by omega
    subst hj; rw [List.take_length] at hacc; subst hacc
    have hsub : (wmc.envSp - UInt32.ofNat targs.length).toNat = wmc.envSp.toNat - targs.length := by
      have hlt32 : targs.length < 2 ^ 32 := Nat.lt_of_le_of_lt hjLe wmc.envSp.toNat_lt
      rw [u32_sub_toNat_fs (by rw [u32_ofNat_toNat_fs hlt32]; exact hjLe), u32_ofNat_toNat_fs hlt32]
    exact ⟨hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           by rw [hsub]; exact Nat.sub_le _ _,
           fun _ _ => rfl, fun _ => ⟨by omega, hsl⟩⟩
  | rem + 1, j, wmc, acc, heq, hwm, haS, haSp, haC, hargs, hsl, hjLe, hacc => by
    unfold pushProjParamsLoop
    have hnf : Nat.ble targs.length j = false := by
      cases hb : Nat.ble targs.length j with
      | false => rfl | true => have := (nat_ble_eq_true _ _).mp hb; omega
    rw [hnf, ite_false_fs]
    have hbaseSub : (wmc.envSp - UInt32.ofNat j).toNat = wmc.envSp.toNat - j := by
      have hj32 : j < 2 ^ 32 := Nat.lt_of_le_of_lt hjLe wmc.envSp.toNat_lt
      rw [u32_sub_toNat_fs (by rw [u32_ofNat_toNat_fs hj32]; exact hjLe), u32_ofNat_toNat_fs hj32]
    have hp := WmArea.pushEnv_spec hwm (wmc.argAt (wmc.argSp - (1 : UInt32) - UInt32.ofNat j))
    dsimp only
    rcases hrp : wmc.pushEnv (wmc.argAt (wmc.argSp - (1 : UInt32) - UInt32.ofNat j)) with ⟨wm1, ok1⟩
    rw [hrp] at hp; dsimp only at hp ⊢
    obtain ⟨hwm1, haS1, haSp1, haC1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlB1, hlSp1, hlC1, hf1, ht1⟩ := hp
    cases ok1 with
    | false =>
      rw [Bool.not_false, ite_true_fs]
      rw [hf1 rfl]
      exact ⟨hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
             by dsimp only [Prod.fst]; omega, fun _ _ => rfl, fun h => Bool.noConfusion h⟩
    | true =>
      rw [Bool.not_true, ite_false_fs]
      obtain ⟨heSp1, htop1, hkeep1⟩ := ht1 rfl
      have hbaseEq : wm1.envSp - UInt32.ofNat (j + 1) = wmc.envSp - UInt32.ofNat j := by
        apply u32_eq_of_toNat_eq_fs
        have hj1_32 : j + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt (by omega) wm1.envSp.toNat_lt
        rw [u32_sub_toNat_fs (by rw [u32_ofNat_toNat_fs hj1_32]; omega), u32_ofNat_toNat_fs hj1_32, hbaseSub]
        omega
      have hjLt : j < targs.length := by omega
      have hargJ : ExprDenotes a (wmc.argAt (wmc.argSp - (1 : UInt32) - UInt32.ofNat j)) targs[j] := by
        have h1 : wmc.argAt (wmc.argSp - (1 : UInt32) - UInt32.ofNat j) =
            wm.argAt (wm.argSp - (1 : UInt32) - UInt32.ofNat j) := by
          unfold WmArea.argAt; rw [haS, haSp]
        rw [h1]; exact hargs.2.2.2 j hjLt
      have hj1_32 : j + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt (by omega) wm1.envSp.toNat_lt
      have hj32 : j < 2 ^ 32 := by omega
      have hsl1 : WmEnvSliceDenotes a wm1 (wm1.envSp - UInt32.ofNat (j + 1)) (UInt32.ofNat (j + 1))
          (targs[j] :: acc) := by
        rw [hbaseEq]
        refine ⟨by rw [List.length_cons, hsl.1, u32_ofNat_toNat_fs hj32, u32_ofNat_toNat_fs hj1_32],
                by rw [hbaseSub, u32_ofNat_toNat_fs hj1_32]; omega, fun k hk => ?_⟩
        rw [List.length_cons] at hk
        have hlt32 := wm1.envSp.toNat_lt
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero]
          have hidxEq : (wmc.envSp - UInt32.ofNat j) + UInt32.ofNat (j + 1) - (1 : UInt32) - UInt32.ofNat 0 = wmc.envSp := by
            apply u32_eq_of_toNat_eq_fs
            rw [u32_env_slice_idx_top _ _ (by rw [hbaseSub, u32_ofNat_toNat_fs hj1_32]; omega)
                  (by rw [u32_ofNat_toNat_fs hj1_32]; omega), hbaseSub, u32_ofNat_toNat_fs hj1_32]
            omega
          rw [hidxEq, htop1]
          exact ⟨hargJ, hargsBv _ (List.getElem_mem hjLt)⟩
        | succ k' =>
          simp only [List.getElem_cons_succ]
          have hk' : k' < acc.length := by omega
          have hlenA : acc.length = j := by rw [hsl.1, u32_ofNat_toNat_fs hj32]
          have hidxEq : (wmc.envSp - UInt32.ofNat j) + UInt32.ofNat (j + 1) - (1 : UInt32) - UInt32.ofNat (k' + 1) =
              (wmc.envSp - UInt32.ofNat j) + UInt32.ofNat j - (1 : UInt32) - UInt32.ofNat k' := by
            apply u32_eq_of_toNat_eq_fs
            rw [u32_env_slice_idx_step _ _ (k' + 1) (by rw [hbaseSub, u32_ofNat_toNat_fs hj1_32]; omega)
                  (by rw [u32_ofNat_toNat_fs hj1_32]; omega),
                u32_env_slice_idx_step _ _ k' (by rw [hbaseSub, u32_ofNat_toNat_fs hj32]; omega)
                  (by rw [u32_ofNat_toNat_fs hj32]; omega),
                hbaseSub, u32_ofNat_toNat_fs hj1_32, u32_ofNat_toNat_fs hj32]
            omega
          rw [hidxEq, hkeep1]
          · exact hsl.2.2 k' hk'
          · rw [u32_env_slice_idx_step _ _ k' (by rw [hbaseSub, u32_ofNat_toNat_fs hj32]; omega)
                  (by rw [u32_ofNat_toNat_fs hj32]; omega), hbaseSub, u32_ofNat_toNat_fs hj32]
            omega
      have hacc1 : targs[j] :: acc = (targs.take (j + 1)).reverse := by
        rw [List.take_succ_eq_append_getElem hjLt, List.reverse_append, List.reverse_singleton,
            List.singleton_append, hacc]
      have hih := pushProjParamsLoop_spec a wm argBase hargsBv rem (j + 1) wm1 (targs[j] :: acc)
        (by omega) hwm1 (haS1.trans haS) (haSp1.trans haSp) (haC1.trans haC) hargs hsl1 (by omega) hacc1
      rcases hr2 : pushProjParamsLoop targs.length rem (j + 1) wm1 with ⟨wm2, ok2⟩
      rw [hr2, hbaseEq] at hih; dsimp only at hih ⊢
      obtain ⟨hwm2, haS2, haSp2, haC2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hlB2, hlSp2, hlC2, hle2, hkeep2, hok2⟩ := hih
      refine ⟨hwm2, haS2.trans haS1, haSp2.trans haSp1, haC2.trans haC1, heC2.trans heC1,
              hpSt2.trans hpSt1, hpFd2.trans hpFd1, hpMk2.trans hpMk1, hpSp2.trans hpSp1, hpC2.trans hpC1,
              hlB2.trans hlB1, hlSp2.trans hlSp1, hlC2.trans hlC1, hle2,
              fun idx hidx => (hkeep2 idx hidx).trans (hkeep1 idx (by omega)),
              fun h2t => ⟨by have := (hok2 h2t).1; omega, (hok2 h2t).2⟩⟩

private def InferProjFinishPost (envAt : UInt32 → Env .anon) (w2 : ConIxWorker)
    (structCid fieldIdx : UInt32) (Sub Te : Expr .anon)
    (w' : ConIxWorker) (resTy : ExprId) : Prop :=
  WorkerPostBase envAt w2 w' ∧
  (isSentinel32 resTy = false →
    ∃ ResTy : Expr .anon, ExprDenotes w'.arena resTy ResTy ∧
      FVarsSub ResTy (.app Te Sub) ∧ FVarsSelfOrdered ResTy ∧ ActiveExpr w'.fvars ResTy ∧
      ∀ lim : UInt32, w'.maxReadLim.toNat ≤ lim.toNat →
        ∃ (us : List Level) (entry : ProjEntry .anon),
          (renCanon w'.fvars Te).getAppFn = .const (w2.arena.env.keyOfCid structCid) us ∧
          (envAt lim).findProj? (w2.arena.env.keyOfCid structCid) fieldIdx.toNat = some entry ∧
          (renCanon w'.fvars Te).getAppArgs.length = entry.numParams ∧
          us.length = entry.levelParams.length ∧
          FireSem entry us ∧
          LevelEquivExpr (entry.typeAt us (renCanon w'.fvars Te).getAppArgs (renCanon w'.fvars Sub))
            (renCanon w'.fvars ResTy))

private def WmEKFs (wm : WmArea) (p : WmState × ExprId) : Prop :=
  WmEnvKept wm p.1.wm

private theorem wmInstLevelsCached_envKept_fs (st : WmState) (hwm : st.wm.WellFormed)
    (cE rE : ExprId) (n f : Nat) :
    WmEnvKept st.wm (wmInstLevelsCached st cE rE n f).1.wm := by
  change WmEKFs st.wm (wmInstLevelsCached st cE rE n f)
  unfold wmInstLevelsCached
  refine ite_elim_fs (P := WmEKFs st.wm) (fun _ => .refl _) (fun _ => ?_)
  refine ite_elim_fs (P := WmEKFs st.wm) (fun _ => .refl _) (fun _ => ?_)
  dsimp (config := { zeta := true, iota := false }) only
  have hp := pushConstLvlsLoop_spec st.arena cE n n 0 st.wm (Nat.zero_add _) hwm
  rcases hrp : pushConstLvlsLoop st.arena cE n n 0 st.wm with ⟨wmP, okP⟩
  rw [hrp] at hp; dsimp only at hp
  have heP : WmEnvKept st.wm wmP :=
    ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, fun idx _ => by unfold WmArea.envAt; rw [hp.2.2.2.2.1]⟩
  cases okP with
  | false => exact heP
  | true =>
    dsimp only
    rw [ite_eq_right (show ¬ ((!true) = true) by decide)]
    rcases hri : exprInstLevels wmP st.wm.lvlSp (UInt32.ofNat n) st.curEpoch f st.arena rE with ⟨a1, res⟩
    dsimp only
    exact ite_elim_fs (P := WmEKFs st.wm) (fun _ => heP) (fun _ => heP)

private theorem inferProjAfterInst_sound {envAt : UInt32 → Env .anon}
    {w2 : ConIxWorker} {st2b : WmState} {wm1 : WmArea}
    {structCid fieldIdx sub numParams instBody : ExprId}
    {ti fInst : Nat} {Sub Te : Expr .anon} {us : List Level}
    {entry0 : ProjEntry .anon} {BodyRaw0 : Expr .anon} {gL0 : Level}
    (hw2 : WorkerInv envAt w2)
    (hext12 : ArenaExt w2.arena st2b.arena)
    (hst2b : WmFullStateInv envAt st2b)
    (hep2 : st2b.curEpoch = w2.curEpoch)
    (htl2 : st2b.taskLimit = w2.taskLimit)
    (htc2 : st2b.taskCaps = w2.taskCaps)
    (hmr2 : st2b.maxReadLim = w2.maxReadLim)
    (hSub : ExprDenotes w2.arena sub Sub)
    (hTeBv0 : Te.bvarBound = 0) (hSubBv0 : Sub.bvarBound = 0)
    (hActSub : ActiveExpr w2.fvars Sub) (hActTe : ActiveExpr w2.fvars Te)
    (hvis : w2.arena.env.consts.isVisibleAt structCid w2.taskLimit = true)
    (hlimRec : (w2.arena.env.consts.declLimitAt structCid + (1 : UInt32)).toNat ≤ w2.maxReadLim.toNat)
    (htiEq : ti = (w2.arena.env.consts.aux1At structCid).toNat)
    (htblNe0 : w2.arena.env.consts.aux1At structCid ≠ (0 : UInt32))
    (htblLt : (w2.arena.env.consts.aux1At structCid).toNat < w2.arena.env.projTbls.structCid.size)
    (hfLt : fieldIdx.toNat < ((w2.arena.env.projTbls.numFields.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat)
    (hfInst : fInst < 2 ^ 32)
    (hfnEq : Te.getAppFn = .const (w2.arena.env.keyOfCid structCid) us)
    (hnpEq : numParams = ((w2.arena.env.projTbls.numParams.getD ti (0 : UInt32)) ||| (0 : UInt32)))
    (hargsLen : Te.getAppArgs.length = numParams.toNat)
    (hnlEq : us.length = ((w2.arena.env.projTbls.numLvls.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat)
    (haS2b : st2b.wm.argStack = wm1.argStack)
    (haSp2b : st2b.wm.argSp = wm1.argSp)
    (haC2b : st2b.wm.argCap = wm1.argCap)
    (haC1 : wm1.argCap = w2.wm.argCap)
    (haK2b : ∀ idx : UInt32, idx.toNat < w2.wm.argSp.toNat → st2b.wm.argAt idx = w2.wm.argAt idx)
    (hpSp2b : st2b.wm.projSp = w2.wm.projSp)
    (hpC2b : st2b.wm.projCap = w2.wm.projCap)
    (hpAt2b : ∀ idx : Nat, idx < w2.wm.projSp.toNat →
      st2b.wm.projStruct.getD idx 0 = w2.wm.projStruct.getD idx 0 ∧
      st2b.wm.projField.getD idx 0 = w2.wm.projField.getD idx 0 ∧
      st2b.wm.projArgMark.getD idx 0 = w2.wm.projArgMark.getD idx 0)
    (heKept2b : WmEnvKept w2.wm st2b.wm)
    (hargsD : ArgStackDenotes st2b.arena wm1 w2.wm.argSp wm1.argSp Te.getAppArgs)
    (hfindP0 : (envAt w2.taskLimit).findProj? (w2.arena.env.keyOfCid structCid) fieldIdx.toNat = some entry0)
    (hgLD0 : LvlDenotes w2.arena ((w2.arena.env.projTbls.guards.getD (((w2.arena.env.projTbls.guardStart.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat + fieldIdx.toNat) (0 : UInt32)) ||| (0 : UInt32)) gL0)
    (hBodyDen0 : ∀ a, a.env = w2.arena.env → ArenaInv a → ExprDenotes a ((w2.arena.env.projTbls.bodies.getD (((w2.arena.env.projTbls.bodyStart.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat + fieldIdx.toNat) nullHandle) ||| (0 : UInt32)) BodyRaw0)
    (hBodyInst0 : ∀ ls, ls.length = ((w2.arena.env.projTbls.numLvls.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat → BodyRaw0.instantiateLevelParams (List.range ls.length) ls = entry0.body.instantiateLevelParams entry0.levelParams ls)
    (hFireOk : w2.arena.lvlIsAlwaysZero ((w2.arena.env.projTbls.structSort.getD ti (0 : UInt32)) ||| (0 : UInt32)) = true → ∀ φ, Level.eval φ (Level.subst (List.range us.length) us gL0) = 0)
    (hInstBOk : isSentinel32 instBody = false → ∃ InstBody : Expr .anon, ExprDenotes st2b.arena instBody InstBody ∧ LevelEquivExpr (BodyRaw0.instantiateLevelParams (List.range ((w2.arena.env.projTbls.numLvls.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat) us) InstBody) :
    Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te)
      (inferProjAfterInst st2b w2.fvars w2.whnfCoreC w2.whnfC w2.inferC w2.inferIOC w2.defeqC w2.defeqFailC w2.taskEpoch w2.wm.argSp numParams sub instBody fInst) := by
  rcases st2b with ⟨arB, wmB, rwcB, dcB, icB, llB, epB, tlB, tcB, mrlB⟩
  dsimp only at hext12 hst2b hep2 htl2 htc2 hmr2 haS2b haSp2b haC2b haK2b hpSp2b hpC2b hpAt2b heKept2b hargsD hInstBOk
  subst hep2 htl2 htc2
  have hFail : ∀ w' : ConIxWorker, WorkerPostBase envAt w2 w' →
      Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te) (w', fallbackSentinel32) :=
    fun w' hpb => ⟨hpb, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  let stB : WmState := ⟨arB, wmB, rwcB, dcB, icB, llB, w2.curEpoch, w2.taskLimit, w2.taskCaps, mrlB⟩
  let w2b : ConIxWorker := w2.ofWmState stB
  have hw2b : WorkerInv envAt w2b := hw2.ofWmState_inv hext12 hst2b rfl rfl rfl
  rw [inferProjAfterInst]
  have hwmBR : (wmB.setArgSp w2.wm.argSp).WellFormed :=
    WmArea.setArgSp_wf hw2b.wmWF (by change w2.wm.argSp.toNat ≤ wmB.argCap.toNat; rw [haC2b, haC1]; exact hw2.wmWF.1)
  have hpbB : WorkerPostBase envAt w2 { w2b with wm := wmB.setArgSp w2.wm.argSp } :=
    ⟨hext12, hw2b.withWm hwmBR, FVarSameActive.refl _,
     rfl, rfl, rfl, by change w2.maxReadLim.toNat ≤ mrlB.toNat; rw [hmr2]; exact Nat.le_refl _,
     rfl, haC2b.trans haC1,
     fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setArgSp]; exact haK2b idx hidx,
     hpSp2b, hpC2b, fun idx hidx => hpAt2b idx hidx, heKept2b⟩
  refine ite_elim_fs (P := Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te)) (fun _ => hFail _ hpbB) (fun hnsIB => ?_)
  let envBase := wmB.envSp
  let envLen := numParams + (1 : UInt32)
  obtain ⟨InstBody, hInstBodyD, hInstBodyLE⟩ := hInstBOk hnsIB
  have hpp := pushProjParamsLoop_spec arB wm1 w2.wm.argSp (bvarBound_getAppArgs_zero hTeBv0)
    numParams.toNat 0 wmB [] (by omega) hw2b.wmWF haS2b haSp2b haC2b hargsD
    ⟨rfl, by simp, fun _ hk => by simp at hk⟩ (Nat.zero_le _) rfl
  rw [hargsLen] at hpp
  rcases hrpp : pushProjParamsLoop numParams.toNat numParams.toNat 0 wmB with ⟨wm4, okP⟩
  rw [hrpp] at hpp; dsimp only [Prod.fst, Prod.snd] at hpp ⊢
  obtain ⟨hwm4, haS4, haSp4, haC4, heC4, hpSt4, hpFd4, hpMk4, hpSp4, hpC4, _, _, _, heLe4, heK4, hokP⟩ := hpp
  have hsubZero : wmB.envSp - UInt32.ofNat 0 = wmB.envSp := by simp
  rw [hsubZero] at heLe4 heK4 hokP
  have heSpBEq : wmB.envSp = w2.wm.envSp := heKept2b.1
  have heCBEq : wmB.envCap = w2.wm.envCap := heKept2b.2.1
  have heAtBEq : ∀ idx : UInt32, idx.toNat < w2.wm.envSp.toNat → wmB.envAt idx = w2.wm.envAt idx := heKept2b.2.2
  cases okP with
  | false =>
    rw [ite_false_fs]; dsimp only [Prod.fst, Prod.snd]; rw [Bool.not_false, ite_true_fs]
    have hwm4R : ((wm4.setEnvSp envBase).setArgSp w2.wm.argSp).WellFormed :=
      WmArea.setArgSp_wf (WmArea.setEnvSp_wf hwm4 (by rw [heC4, heCBEq]; change wmB.envSp.toNat ≤ w2.wm.envCap.toNat; rw [heSpBEq]; exact hw2.wmWF.2.2.1))
        (by dsimp only [WmArea.setEnvSp]; rw [haC4, haC2b, haC1]; exact hw2.wmWF.1)
    exact hFail _ (show WorkerPostBase envAt w2 { w2b with wm := (wm4.setEnvSp envBase).setArgSp w2.wm.argSp } from
      ⟨hext12, hw2b.withWm hwm4R, FVarSameActive.refl _,
      rfl, rfl, rfl, by change w2.maxReadLim.toNat ≤ mrlB.toNat; rw [hmr2]; exact Nat.le_refl _,
      rfl, haC4.trans (haC2b.trans haC1),
      fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setEnvSp, WmArea.setArgSp]; rw [haS4]; exact haK2b idx hidx,
      hpSp4.trans hpSp2b, hpC4.trans hpC2b,
      fun idx hidx => by dsimp only [WmArea.setEnvSp, WmArea.setArgSp]; rw [hpSt4, hpFd4, hpMk4]; exact hpAt2b idx hidx,
      ⟨heSpBEq, heC4.trans heCBEq, fun idx hidx => (heK4 idx (by rw [heSpBEq]; exact hidx)).trans (heAtBEq idx hidx)⟩⟩)
  | true =>
    rw [ite_true_fs]
    obtain ⟨heSp4, hSlice4⟩ := hokP rfl
    have hps := WmArea.pushEnv_spec hwm4 sub
    rcases hrps5 : wm4.pushEnv sub with ⟨wm5, okS⟩
    rw [hrps5] at hps; dsimp only [Prod.fst, Prod.snd] at hps ⊢
    obtain ⟨hwm5, haS5, haSp5, haC5, heC5, hpSt5, hpFd5, hpMk5, hpSp5, hpC5, _, _, _, hf5, ht5⟩ := hps
    cases okS with
    | false =>
      rw [Bool.not_false, ite_true_fs]
      have hwmEq : wm5 = wm4 := hf5 rfl
      subst hwmEq
      have hwm4R : ((wm5.setEnvSp envBase).setArgSp w2.wm.argSp).WellFormed :=
        WmArea.setArgSp_wf (WmArea.setEnvSp_wf hwm4 (by rw [heC4, heCBEq]; change wmB.envSp.toNat ≤ w2.wm.envCap.toNat; rw [heSpBEq]; exact hw2.wmWF.2.2.1))
          (by dsimp only [WmArea.setEnvSp]; rw [haC4, haC2b, haC1]; exact hw2.wmWF.1)
      exact hFail _ (show WorkerPostBase envAt w2 { w2b with wm := (wm5.setEnvSp envBase).setArgSp w2.wm.argSp } from
        ⟨hext12, hw2b.withWm hwm4R, FVarSameActive.refl _,
        rfl, rfl, rfl, by change w2.maxReadLim.toNat ≤ mrlB.toNat; rw [hmr2]; exact Nat.le_refl _,
        rfl, haC4.trans (haC2b.trans haC1),
        fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setEnvSp, WmArea.setArgSp]; rw [haS4]; exact haK2b idx hidx,
        hpSp4.trans hpSp2b, hpC4.trans hpC2b,
        fun idx hidx => by dsimp only [WmArea.setEnvSp, WmArea.setArgSp]; rw [hpSt4, hpFd4, hpMk4]; exact hpAt2b idx hidx,
        ⟨heSpBEq, heC4.trans heCBEq, fun idx hidx => (heK4 idx (by rw [heSpBEq]; exact hidx)).trans (heAtBEq idx hidx)⟩⟩)
    | true =>
      rw [Bool.not_true, ite_false_fs]
      obtain ⟨heSp5, htop5, hkeep5⟩ := ht5 rfl
      have hnpAdd : envLen.toNat = numParams.toNat + 1 :=
        u32_add_toNat_fs (by have := wm5.envSp.toNat_lt; show numParams.toNat + 1 < 2 ^ 32; omega)
      have heK5 : ∀ idx : UInt32, idx.toNat < wmB.envSp.toNat → wm5.envAt idx = wmB.envAt idx :=
        fun idx hidx => (hkeep5 idx (by omega)).trans (heK4 idx hidx)
      have hSlice5 : WmEnvSliceDenotes arB wm5 envBase envLen (Sub :: Te.getAppArgs.reverse) := by
        refine ⟨by rw [List.length_cons, List.length_reverse, hargsLen, hnpAdd], by dsimp only [envBase]; have := wm5.envSp.toNat_lt; omega, fun k hk => ?_⟩
        rw [List.length_cons] at hk
        have hlt32 := wm5.envSp.toNat_lt
        have hnp32 : numParams.toNat < 2 ^ 32 := numParams.toNat_lt
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero]
          have hidxEq : wmB.envSp + envLen - (1 : UInt32) - UInt32.ofNat 0 = wm4.envSp := by
            apply u32_eq_of_toNat_eq_fs
            rw [u32_env_slice_idx_top _ _ (by rw [hnpAdd]; omega) (by rw [hnpAdd]; omega), hnpAdd]
            omega
          rw [hidxEq, htop5]
          exact ⟨hSub.mono hext12, hSubBv0⟩
        | succ k' =>
          simp only [List.getElem_cons_succ]
          have hk' : k' < Te.getAppArgs.reverse.length := by omega
          have hlenR : Te.getAppArgs.reverse.length = numParams.toNat := by rw [List.length_reverse, hargsLen]
          have hidxEq : wmB.envSp + envLen - (1 : UInt32) - UInt32.ofNat (k' + 1) =
              wmB.envSp + UInt32.ofNat numParams.toNat - (1 : UInt32) - UInt32.ofNat k' := by
            apply u32_eq_of_toNat_eq_fs
            rw [u32_env_slice_idx_step _ _ (k' + 1) (by rw [hnpAdd]; omega) (by rw [hnpAdd]; omega),
                u32_env_slice_idx_step _ _ k' (by rw [u32_ofNat_toNat_fs hnp32]; omega) (by rw [u32_ofNat_toNat_fs hnp32]; omega),
                hnpAdd, u32_ofNat_toNat_fs hnp32]
            omega
          rw [hidxEq, hkeep5]
          · exact hSlice4.2.2 k' hk'
          · rw [u32_env_slice_idx_step _ _ k' (by rw [u32_ofNat_toNat_fs hnp32]; omega) (by rw [u32_ofNat_toNat_fs hnp32]; omega),
                u32_ofNat_toNat_fs hnp32]
            omega
      have hwm5R : ((wm5.setEnvSp envBase).setArgSp w2.wm.argSp).WellFormed :=
        WmArea.setArgSp_wf (WmArea.setEnvSp_wf hwm5 (by rw [heC5, heC4, heCBEq]; change wmB.envSp.toNat ≤ w2.wm.envCap.toNat; rw [heSpBEq]; exact hw2.wmWF.2.2.1))
          (by dsimp only [WmArea.setEnvSp]; rw [haC5, haC4, haC2b, haC1]; exact hw2.wmWF.1)
      have hEnvKept5 : WmEnvKept w2.wm ((wm5.setEnvSp envBase).setArgSp w2.wm.argSp) :=
        ⟨heSpBEq, heC5.trans (heC4.trans heCBEq),
         fun idx hidx => by
           have h1 : ((wm5.setEnvSp envBase).setArgSp w2.wm.argSp).envAt idx = wm5.envAt idx := rfl
           exact h1.trans ((heK5 idx (by rw [heSpBEq]; exact hidx)).trans (heAtBEq idx hidx))⟩
      have hpb5R : ∀ a' : ConIxArena, ArenaExt arB a' → ArenaInv a' →
          WorkerPostBase envAt w2 { w2b with arena := a', wm := (wm5.setEnvSp envBase).setArgSp w2.wm.argSp } :=
        fun a' hextA hiA =>
          ⟨hext12.trans hextA, hw2b.withArenaWm hextA hiA hwm5R, FVarSameActive.refl _,
           rfl, rfl, rfl, by change w2.maxReadLim.toNat ≤ mrlB.toNat; rw [hmr2]; exact Nat.le_refl _,
           rfl, haC5.trans (haC4.trans (haC2b.trans haC1)),
           fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setEnvSp, WmArea.setArgSp]; rw [haS5, haS4]; exact haK2b idx hidx,
           hpSp5.trans (hpSp4.trans hpSp2b), hpC5.trans (hpC4.trans hpC2b),
           fun idx hidx => by dsimp only [WmArea.setEnvSp, WmArea.setArgSp]; rw [hpSt5, hpFd5, hpMk5, hpSt4, hpFd4, hpMk4]; exact hpAt2b idx hidx,
           hEnvKept5⟩
      have hInstE := wmInstEnv_sound wm5 envBase envLen w2.curEpoch fInst arB (0 : UInt32) instBody
        hw2b.arenaInv hSlice5 hInstBodyD (by simpa using hfInst)
      rcases hrIE : wmInstEnv wm5 envBase envLen w2.curEpoch fInst arB (0 : UInt32) instBody with ⟨ar3, resTy⟩
      rw [hrIE] at hInstE; dsimp only [Prod.fst, Prod.snd] at hInstE ⊢
      obtain ⟨hext3, hi3, hResOk⟩ := hInstE
      refine ⟨hpb5R ar3 hext3 hi3, fun hnsR => ?_⟩
      have hResD := hResOk hnsR
      let vs := Sub :: Te.getAppArgs.reverse
      have hvsBv0 : ∀ v ∈ vs, v.bvarBound = 0 := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact hSubBv0
        · exact bvarBound_getAppArgs_zero hTeBv0 v (List.mem_reverse.mp hmem)
      have hvsOrd : ∀ v ∈ vs, FVarsOrdered (ActiveSet w2.fvars) v := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact hActSub
        · exact fVarsOrdered_getAppArgs hActTe v (List.mem_reverse.mp hmem)
      have hBodyClosed : (BodyRaw0.instantiateLevelParams (List.range us.length) us).hasFvar = false := by
        rw [hBodyInst0 us hnlEq]
        have hcl0 := (hw2.envSim.storeClosed w2.taskLimit).proj hfindP0
        have aux : ∀ (lps : List LevelParam) (ls : List Level) (e : Expr .anon),
            e.hasFvar = false → (e.instantiateLevelParams lps ls).hasFvar = false := by
          intro lps ls e; induction e with
          | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
          | fvar _ _ => intro h; exact Bool.noConfusion h
          | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
            intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
            simp [Expr.instantiateLevelParams, Expr.hasFvar, ih1 h.1, ih2 h.2]
          | letE _ _ _ _ ih1 ih2 ih3 =>
            intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
            simp [Expr.instantiateLevelParams, Expr.hasFvar, ih1 h.1.1, ih2 h.1.2, ih3 h.2]
          | proj _ _ _ ih => intro h; exact ih h
        exact aux _ _ _ hcl0
      have hInstBodyLE' : LevelEquivExpr (BodyRaw0.instantiateLevelParams (List.range us.length) us) InstBody := by
        rwa [hnlEq]
      have hInstBodyNoFV : FVarsOrdered (fun _ => False) InstBody :=
        (fVarsOrdered_levelEquiv hInstBodyLE').mp (fVarsOrdered_of_not_hasFvar _ hBodyClosed)
      have hInstBodyNL : NoLetE InstBody := by
        have haux : ∀ {x y : Expr .anon}, LevelEquivExpr x y → NoLetE y := by
          intro x y hle; induction hle with
          | bvar | sort _ | const _ | lit => trivial
          | fvar _ ih | proj _ ih => exact ih
          | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
        exact haux hInstBodyLE'
      have hResOrd : ActiveExpr w2.fvars (InstBody.instantiateList vs 0) :=
        fVarsOrdered_instantiateList hvsOrd 0 (fVarsOrdered_mono (fun _ h => False.elim h) hInstBodyNoFV)
      have hResInApp : FVarsOrdered (OccFVarExpr (.app Te Sub)) (InstBody.instantiateList vs 0) := by
        refine fVarsOrdered_instantiateList ?_ 0 (fVarsOrdered_mono (fun _ h => False.elim h) hInstBodyNoFV)
        intro v hv
        have hSelf : FVarsSelfOrdered v := (fVarsOrdered_iff_in_and_self.mp (hvsOrd v hv)).2
        refine fVarsOrdered_iff_in_and_self.mpr ⟨fun u hu => ?_, hSelf⟩
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact Or.inr hu
        · left
          have aux : ∀ (x : Expr .anon), ∀ a ∈ x.getAppArgs, OccFVarExpr a u → OccFVarExpr x u := by
            intro x; induction x with
            | app f a ih _ =>
              intro b hb hu'
              simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hb
              rcases hb with h1 | rfl
              · exact Or.inl (ih b h1 hu')
              · exact Or.inr hu'
            | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
              intro b hb _; simp [Expr.getAppArgs] at hb
          exact aux Te v (List.mem_reverse.mp hmem) hu
      have ⟨hResSub, hResSelf⟩ := fVarsSub_of_fVarsOrdered_in hResInApp
      refine ⟨InstBody.instantiateList vs 0, hResD, hResSub, hResSelf, hResOrd, fun lim hlim => ?_⟩
      have hvisLim := isVisibleAt_of_declLimit_succ_le hvis (Nat.le_trans hlimRec (by rw [hmr2] at hlim; exact hlim))
      have hptL := hw2.envSim.projTable hvisLim htblNe0 htblLt (htiEq ▸ hfLt)
      rw [← htiEq] at hptL
      obtain ⟨entry, BodyRaw, hfindP, _, hnp, _, _, hlp, hguard, _, hBodyDen, hBodyInst⟩ := hptL
      obtain ⟨gL, hgLD, hgSpec⟩ := hguard w2.arena rfl hw2.arenaInv
      obtain rfl := hgLD.det hgLD0
      obtain rfl := (hBodyDen w2.arena rfl hw2.arenaInv).det (hBodyDen0 w2.arena rfl hw2.arenaInv)
      have hZetaArgs : (zeta Te).getAppArgs = Te.getAppArgs.map zeta := by
        have aux : ∀ {x : Expr .anon} {k : Key .anon} {ls : List Level}, x.getAppFn = .const k ls →
            (zeta x).getAppArgs = x.getAppArgs.map zeta := by
          intro x; induction x with
          | app f a ih _ => intro k ls hf; simp [zeta, Expr.getAppArgs, ih hf]
          | const _ _ => intro _ _ _; rfl
          | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
            intro _ _ h; exact nomatch h
        exact aux hfnEq
      have hRcFn : (renCanon w2.fvars Te).getAppFn = .const (w2.arena.env.keyOfCid structCid) us := by
        unfold renCanon; rw [renFVarExpr_eq_renFV]; exact Expr.getAppFn_renFV_const (zeta_getAppFn_const Te hfnEq).1
      have hRcArgs : (renCanon w2.fvars Te).getAppArgs = Te.getAppArgs.map (renCanon w2.fvars) := by
        unfold renCanon; rw [renFVarExpr_eq_renFV, Expr.getAppArgs_renFV, hZetaArgs, List.map_map]
        apply List.map_congr_left; intro x _; exact (renFVarExpr_eq_renFV (canonDepth w2.fvars) (zeta x)).symm
      have hFireSem : FireSem entry us := by
        intro hss0 φ
        obtain ⟨haz, hgEq⟩ := hgSpec hss0
        rw [← hgEq us hnlEq φ]
        exact hFireOk haz φ
      refine ⟨us, entry, hRcFn, hfindP, by rw [hRcArgs, List.length_map, hargsLen, hnpEq, hnp],
              hnlEq.trans hlp.symm, hFireSem, ?_⟩
      unfold ProjEntry.typeAt
      rw [hRcArgs, ← hBodyInst us (by rw [hnlEq, ← hlp]),
          renCanon_instantiateList_closed w2.fvars hvsBv0 InstBody 0]
      have hInstBodyRC : renCanon w2.fvars InstBody = InstBody := by
        unfold renCanon; rw [zeta_of_noLetE hInstBodyNL, renFVarExpr_eq_renFV]
        conv => rhs; rw [← Expr.renFV_of_id (ρ := id) (fun _ => rfl) InstBody]
        exact renFV_congr_occ (fun v hv => False.elim (fVarsOrdered_to_fVarsIn hInstBodyNoFV v hv))
      rw [hInstBodyRC]
      have hListEq : vs.map (renCanon w2.fvars) = renCanon w2.fvars Sub :: (Te.getAppArgs.map (renCanon w2.fvars)).reverse := by
        simp only [vs, List.map_cons, List.map_reverse]
      rw [hListEq]
      have hReflList : LevelEquivExpr.LevelEquivExprList
          (renCanon w2.fvars Sub :: (Te.getAppArgs.map (renCanon w2.fvars)).reverse)
          (renCanon w2.fvars Sub :: (Te.getAppArgs.map (renCanon w2.fvars)).reverse) := by
        refine .cons (noLetE_levelEquiv_refl (renCanon_noLetE _ _)) ?_
        have aux : ∀ xs : List (Expr .anon), (∀ x ∈ xs, NoLetE x) → LevelEquivExpr.LevelEquivExprList xs xs := by
          intro xs; induction xs with
          | nil => intro _; exact .nil
          | cons x xs ih => intro h; exact .cons (noLetE_levelEquiv_refl (h x (List.Mem.head _))) (ih (fun y hy => h y (List.Mem.tail _ hy)))
        apply aux; intro x hx
        rcases List.mem_map.mp (List.mem_reverse.mp hx) with ⟨y, _, rfl⟩
        exact renCanon_noLetE _ _
      exact levelEquivExpr_instantiateList hReflList 0 hInstBodyLE'

private theorem inferProjGuardAndInst_sound {envAt : UInt32 → Env .anon}
    {w2 : ConIxWorker} {wm1 wm2 : WmArea}
    {structCid fieldIdx sub sHead numParams numLvls : ExprId}
    {ti fLvl fBody fInst : Nat} {Sub Te : Expr .anon} {us : List Level}
    (hw2 : WorkerInv envAt w2)
    (hwm1 : wm1.WellFormed) (hwm2 : wm2.WellFormed)
    (hSub : ExprDenotes w2.arena sub Sub)
    (hTeBv0 : Te.bvarBound = 0) (hSubBv0 : Sub.bvarBound = 0)
    (hActSub : ActiveExpr w2.fvars Sub) (hActTe : ActiveExpr w2.fvars Te)
    (hvis : w2.arena.env.consts.isVisibleAt structCid w2.taskLimit = true)
    (hlimRec : (w2.arena.env.consts.declLimitAt structCid + (1 : UInt32)).toNat ≤ w2.maxReadLim.toNat)
    (htiEq : ti = (w2.arena.env.consts.aux1At structCid).toNat)
    (htblNe0 : w2.arena.env.consts.aux1At structCid ≠ (0 : UInt32))
    (htblLt : (w2.arena.env.consts.aux1At structCid).toNat < w2.arena.env.projTbls.structCid.size)
    (hfLt : fieldIdx.toNat < ((w2.arena.env.projTbls.numFields.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat)
    (hfInst : fInst < 2 ^ 32)
    (hsHeadD : ExprDenotes w2.arena sHead (.const (w2.arena.env.keyOfCid structCid) us))
    (hfnEq : Te.getAppFn = .const (w2.arena.env.keyOfCid structCid) us)
    (hnpEq : numParams = ((w2.arena.env.projTbls.numParams.getD ti (0 : UInt32)) ||| (0 : UInt32)))
    (hnlDef : numLvls = ((w2.arena.env.projTbls.numLvls.getD ti (0 : UInt32)) ||| (0 : UInt32)))
    (hargsLen : Te.getAppArgs.length = numParams.toNat)
    (husLenEq : us.length = numLvls.toNat)
    (hargsD : ArgStackDenotes w2.arena wm1 w2.wm.argSp wm1.argSp Te.getAppArgs)
    (husSlice : WmLvlSliceDenotes w2.arena wm2 wm1.lvlSp numLvls us)
    (haS2 : wm2.argStack = wm1.argStack) (haSp2 : wm2.argSp = wm1.argSp) (haC2 : wm2.argCap = wm1.argCap)
    (haC1 : wm1.argCap = w2.wm.argCap)
    (haK1 : ∀ idx : UInt32, idx.toNat < w2.wm.argSp.toNat → wm1.argAt idx = w2.wm.argAt idx)
    (heS1 : wm1.envExprs = w2.wm.envExprs) (heSp1 : wm1.envSp = w2.wm.envSp) (heC1 : wm1.envCap = w2.wm.envCap)
    (heS2 : wm2.envExprs = wm1.envExprs) (heSp2 : wm2.envSp = wm1.envSp) (heC2 : wm2.envCap = wm1.envCap)
    (hpSt1 : wm1.projStruct = w2.wm.projStruct) (hpFd1 : wm1.projField = w2.wm.projField) (hpMk1 : wm1.projArgMark = w2.wm.projArgMark)
    (hpSp1 : wm1.projSp = w2.wm.projSp) (hpC1 : wm1.projCap = w2.wm.projCap)
    (hpSt2 : wm2.projStruct = wm1.projStruct) (hpFd2 : wm2.projField = wm1.projField) (hpMk2 : wm2.projArgMark = wm1.projArgMark)
    (hpSp2 : wm2.projSp = wm1.projSp) (hpC2 : wm2.projCap = wm1.projCap)
    (hlC2 : wm2.lvlCap = wm1.lvlCap) :
    Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te)
      (inferProjGuardAndInst w2.arena wm2 w2.fvars w2.whnfCoreC w2.whnfC w2.rawWhnfC w2.deltaC w2.instC
        w2.inferC w2.inferIOC w2.defeqC w2.defeqFailC w2.lvlLeqC
        w2.curEpoch w2.taskEpoch w2.taskLimit w2.taskCaps w2.maxReadLim
        w2.wm.argSp wm1.lvlSp numParams numLvls sHead fieldIdx sub ti fLvl fBody fInst) := by
  have hFail : ∀ w' : ConIxWorker, WorkerPostBase envAt w2 w' →
      Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te) (w', fallbackSentinel32) :=
    fun w' hpb => ⟨hpb, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  have hpt0 := hw2.envSim.projTable hvis htblNe0 htblLt (htiEq ▸ hfLt)
  rw [← htiEq] at hpt0
  obtain ⟨entry0, BodyRaw0, hfindP0, _, _, _, _, _, hguard0, hBodyNL0, hBodyDen0, hBodyInst0⟩ := hpt0
  obtain ⟨gL0, hgLD0, _⟩ := hguard0 w2.arena rfl hw2.arenaInv
  let pt := w2.arena.env.projTbls
  let structSort := (pt.structSort.getD ti (0 : UInt32)) ||| (0 : UInt32)
  let gIdx := ((pt.guardStart.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat + fieldIdx.toNat
  let gLvl := (pt.guards.getD gIdx (0 : UInt32)) ||| (0 : UInt32)
  let bIdx := ((pt.bodyStart.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat + fieldIdx.toNat
  let rawBody := (pt.bodies.getD bIdx nullHandle) ||| (0 : UInt32)
  rw [inferProjGuardAndInst]
  have hFireSpec : ∃ ar1 fireOk,
      (if (!w2.arena.lvlIsAlwaysZero structSort) = true then (w2.arena, true)
       else
         let pG := lvlInstFromBufGo wm2 wm1.lvlSp numLvls w2.curEpoch fLvl w2.arena gLvl
         if isSentinel32 pG.2 = true then (pG.1, false) else (pG.1, pG.1.lvlIsAlwaysZero pG.2)) = (ar1, fireOk) ∧
      ArenaExt w2.arena ar1 ∧ ArenaInv ar1 ∧
      (fireOk = true → w2.arena.lvlIsAlwaysZero structSort = true →
        ∀ φ, Level.eval φ (Level.subst (List.range us.length) us gL0) = 0) := by
    cases haz : w2.arena.lvlIsAlwaysZero structSort with
    | false =>
      exact ⟨w2.arena, true, by rw [Bool.not_false, ite_true_fs], ArenaExt.refl _, hw2.arenaInv, fun _ h => Bool.noConfusion h⟩
    | true =>
      have hli := lvlInstFromBufGo_sound wm2 wm1.lvlSp numLvls w2.curEpoch fLvl w2.arena gLvl
        hw2.arenaInv.lvlInv husSlice hgLD0
      have hliE := lvlInstFromBufGo_ext wm2 wm1.lvlSp numLvls w2.curEpoch fLvl w2.arena gLvl
        hw2.arenaInv.lvlInv husSlice hgLD0
      rcases hrG : lvlInstFromBufGo wm2 wm1.lvlSp numLvls w2.curEpoch fLvl w2.arena gLvl with ⟨aG, instG⟩
      rw [hrG] at hli hliE; dsimp only at hli hliE
      obtain ⟨hextG, hexprG, hlvlInvG⟩ := hliE
      have hiG : ArenaInv aG :=
        arenaInv_of_same_exprCount hw2.arenaInv hextG hlvlInvG (by rw [hexprG]; exact hw2.arenaInv.sizesOk)
          (congrArg ScratchExprSoA.exprCount hexprG)
      cases hsentG : isSentinel32 instG with
      | true =>
        refine ⟨aG, false, ?_, hextG, hiG, fun h => Bool.noConfusion h⟩
        rw [Bool.not_true, ite_false_fs]; dsimp only; rw [hsentG, ite_true_fs]
      | false =>
        obtain ⟨_, _, _, Lg, hLgD, hLgEq⟩ := hli hsentG
        refine ⟨aG, aG.lvlIsAlwaysZero instG, ?_, hextG, hiG, fun hOk _ φ => ?_⟩
        · rw [Bool.not_true, ite_false_fs]; dsimp only; rw [hsentG, ite_false_fs]
        · rw [← hLgEq φ]; exact (hlvlInvG.flagsSound hLgD).1 hOk φ
  obtain ⟨ar1, fireOk, hrF, hext1, hi1, hFireOk⟩ := hFireSpec
  dsimp only [pt, structSort, gIdx, gLvl] at hrF ⊢
  rw [hrF]; dsimp only
  have hwm2R : ((wm2.setLvlSp wm1.lvlSp).setArgSp w2.wm.argSp).WellFormed :=
    WmArea.setArgSp_wf (WmArea.setLvlSp_wf hwm2 (by rw [hlC2]; exact hwm1.2.2.2.2.2.2.2.2.1))
      (by dsimp only [WmArea.setLvlSp]; rw [haC2, haC1]; exact hw2.wmWF.1)
  have hpb1F : WorkerPostBase envAt w2
      { w2 with arena := ar1, wm := (wm2.setLvlSp wm1.lvlSp).setArgSp w2.wm.argSp } :=
    ⟨hext1, hw2.withArenaWm hext1 hi1 hwm2R, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
     rfl, haC2.trans haC1, fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setLvlSp, WmArea.setArgSp]; rw [haS2]; exact haK1 idx hidx,
     hpSp2.trans hpSp1, hpC2.trans hpC1,
     fun idx _ => by dsimp only [WmArea.setLvlSp, WmArea.setArgSp]; rw [hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
     ⟨heSp2.trans heSp1, heC2.trans heC1, fun idx _ => by unfold WmArea.envAt; dsimp only [WmArea.setLvlSp, WmArea.setArgSp]; rw [heS2, heS1]⟩⟩
  cases fireOk with
  | false =>
    rw [Bool.not_false, ite_true_fs]
    exact hFail _ hpb1F
  | true =>
    rw [Bool.not_true, ite_false_fs]
    have hRawBodyD : ExprDenotes ar1 rawBody BodyRaw0 := hBodyDen0 ar1 hext1.env_eq_get hi1
    let wm3 := wm2.setLvlSp wm1.lvlSp
    have hwm3WF : wm3.WellFormed :=
      WmArea.setLvlSp_wf hwm2 (by rw [hlC2]; exact hwm1.2.2.2.2.2.2.2.2.1)
    let w2a : ConIxWorker := { w2 with arena := ar1, wm := wm3 }
    have hw2a : WorkerInv envAt w2a := hw2.withArenaWm hext1 hi1 hwm3WF
    have hsHeadD1 : ExprDenotes w2a.arena sHead (.const (w2.arena.env.keyOfCid structCid) us) :=
      hsHeadD.mono hext1
    let st2a : WmState :=
      ⟨ar1, wm3, w2.rawWhnfC, w2.deltaC, w2.instC, w2.lvlLeqC, w2.curEpoch, w2.taskLimit, w2.taskCaps, w2.maxReadLim⟩
    have hst2aInv : WmFullStateInv envAt st2a := hw2a.toWmState_inv
    have hInstB := wmInstLevelsCached_sound (envAt := envAt) (instFuel := fBody)
      hst2aInv hsHeadD1 husLenEq hRawBodyD hBodyNL0
    have hInstBEnv : WmEnvKept wm3 (wmInstLevelsCached st2a sHead rawBody numLvls.toNat fBody).1.wm :=
      wmInstLevelsCached_envKept_fs st2a hwm3WF sHead rawBody numLvls.toNat fBody
    have hrIB_ex : ∃ st2b instBody, wmInstLevelsCached st2a sHead rawBody numLvls.toNat fBody = (st2b, instBody) :=
      ⟨_, _, rfl⟩
    obtain ⟨st2b, instBody, hrIB⟩ := hrIB_ex
    rw [hrIB] at hInstB hInstBEnv; dsimp only at hInstB hInstBEnv
    have hrIB' : wmInstLevelsCached
      ⟨ar1, wm2.setLvlSp wm1.lvlSp, w2.rawWhnfC, w2.deltaC, w2.instC, w2.lvlLeqC,
       w2.curEpoch, w2.taskLimit, w2.taskCaps, w2.maxReadLim⟩
      sHead ((w2.arena.env.projTbls.bodies.getD (((w2.arena.env.projTbls.bodyStart.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat + fieldIdx.toNat) nullHandle) ||| (0 : UInt32))
      numLvls.toNat fBody = (st2b, instBody) := hrIB
    rw [hrIB']; dsimp only [Prod.fst, Prod.snd]
    have hext2 := hInstB.1
    have hst2b := hInstB.2.1
    have hep2 := hInstB.2.2.1
    have htl2 := hInstB.2.2.2.1
    have htc2 := hInstB.2.2.2.2.1
    have hmr2 := hInstB.2.2.2.2.2.1
    have haS2b := hInstB.2.2.2.2.2.2.1
    have haSp2b := hInstB.2.2.2.2.2.2.2.1
    have haC2b := hInstB.2.2.2.2.2.2.2.2.1
    have hpSt2b := hInstB.2.2.2.2.2.2.2.2.2.1
    have hpFd2b := hInstB.2.2.2.2.2.2.2.2.2.2.1
    have hpMk2b := hInstB.2.2.2.2.2.2.2.2.2.2.2.1
    have hpSp2b := hInstB.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpC2b := hInstB.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hInstBOk := hInstB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hnlEq : us.length = ((w2.arena.env.projTbls.numLvls.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat := by
      rw [husLenEq, hnlDef]
    have hInstBOk' : isSentinel32 instBody = false →
        ∃ InstBody : Expr .anon, ExprDenotes st2b.arena instBody InstBody ∧
          LevelEquivExpr (BodyRaw0.instantiateLevelParams (List.range ((w2.arena.env.projTbls.numLvls.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat) us) InstBody := by
      intro hns
      obtain ⟨InstBody, hD, hLE⟩ := hInstBOk hns
      exact ⟨InstBody, hD, by rwa [hnlEq] at hLE⟩
    exact inferProjAfterInst_sound (w2 := w2) (st2b := st2b) (wm1 := wm1)
      hw2 (hext1.trans hext2) hst2b hep2 htl2 htc2 hmr2 hSub hTeBv0 hSubBv0 hActSub hActTe
      hvis hlimRec htiEq htblNe0 htblLt hfLt hfInst hfnEq hnpEq hargsLen hnlEq
      (haS2b.trans haS2) (haSp2b.trans haSp2) (haC2b.trans haC2) haC1
      (fun idx hidx => by unfold WmArea.argAt; rw [haS2b]; dsimp only [st2a, wm3, WmArea.setLvlSp]; rw [haS2]; exact haK1 idx hidx)
      (hpSp2b.trans (hpSp2.trans hpSp1)) (hpC2b.trans (hpC2.trans hpC1))
      (fun idx _ => by
        rw [hpSt2b, hpFd2b, hpMk2b]; dsimp only [st2a, wm3, WmArea.setLvlSp]
        rw [hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩)
      ⟨hInstBEnv.1.trans (heSp2.trans heSp1), hInstBEnv.2.1.trans (heC2.trans heC1),
       fun idx hidx => by
         have h1 : st2b.wm.envAt idx = wm3.envAt idx := hInstBEnv.2.2 idx (by change idx.toNat < wm2.envSp.toNat; rw [heSp2, heSp1]; exact hidx)
         have h2 : wm3.envAt idx = w2.wm.envAt idx := by unfold WmArea.envAt; dsimp only [wm3, WmArea.setLvlSp]; rw [heS2, heS1]
         exact h1.trans h2⟩
      (hargsD.mono (hext1.trans hext2))
      hfindP0 hgLD0 hBodyDen0 hBodyInst0 (hFireOk rfl) hInstBOk'

theorem inferProjFinish_sound {envAt : UInt32 → Env .anon} {w2 : ConIxWorker}
    {structCid fieldIdx sub te : ExprId} {ti fUnw fLvl fBody fInst : Nat}
    {Sub Te : Expr .anon}
    (hw2 : WorkerInv envAt w2) (hSub : ExprDenotes w2.arena sub Sub) (hTe : ExprDenotes w2.arena te Te)
    (hActSub : ActiveExpr w2.fvars Sub) (hActTe : ActiveExpr w2.fvars Te)
    (hvis : w2.arena.env.consts.isVisibleAt structCid w2.taskLimit = true)
    (hlimRec : (w2.arena.env.consts.declLimitAt structCid + (1 : UInt32)).toNat ≤ w2.maxReadLim.toNat)
    (htiEq : ti = (w2.arena.env.consts.aux1At structCid).toNat)
    (htblNe0 : w2.arena.env.consts.aux1At structCid ≠ (0 : UInt32))
    (htblLt : (w2.arena.env.consts.aux1At structCid).toNat < w2.arena.env.projTbls.structCid.size)
    (hfLt : fieldIdx.toNat < ((w2.arena.env.projTbls.numFields.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat)
    (hfInst : fInst < 2 ^ 32) :
    let (w', resTy) := inferProjFinish w2 structCid fieldIdx sub te ti fUnw fLvl fBody fInst
    WorkerPostBase envAt w2 w' ∧
    (isSentinel32 resTy = false →
      ∃ ResTy : Expr .anon, ExprDenotes w'.arena resTy ResTy ∧
        FVarsSub ResTy (.app Te Sub) ∧ FVarsSelfOrdered ResTy ∧ ActiveExpr w'.fvars ResTy ∧
        ∀ lim : UInt32, w'.maxReadLim.toNat ≤ lim.toNat →
          ∃ (us : List Level) (entry : ProjEntry .anon),
            (renCanon w'.fvars Te).getAppFn = .const (w2.arena.env.keyOfCid structCid) us ∧
            (envAt lim).findProj? (w2.arena.env.keyOfCid structCid) fieldIdx.toNat = some entry ∧
            (renCanon w'.fvars Te).getAppArgs.length = entry.numParams ∧
            us.length = entry.levelParams.length ∧
            FireSem entry us ∧
            LevelEquivExpr (entry.typeAt us (renCanon w'.fvars Te).getAppArgs (renCanon w'.fvars Sub))
              (renCanon w'.fvars ResTy)) := by
  rcases w2 with ⟨ar0, wm0, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩
  let w2 : ConIxWorker := ⟨ar0, wm0, fv0, wcc0, wc0, rwc0, dc0, ic0, inf0, iio0, deq0, dfc0, ll0, ep0, te0, tl0, tc0, mrl0⟩
  have hFail : ∀ w' : ConIxWorker, WorkerPostBase envAt w2 w' →
      Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te) (w', fallbackSentinel32) :=
    fun w' hpb => ⟨hpb, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  change Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te)
    (inferProjFinish w2 structCid fieldIdx sub te ti fUnw fLvl fBody fInst)
  dsimp only [w2] at hw2 hSub hTe hActSub hActTe hvis htblNe0 htblLt htiEq hfLt ⊢
  rw [inferProjFinish]
  refine ite_elim_fs (P := Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te))
    (fun _ => hFail w2 (WorkerPostBase.refl hw2)) (fun hclBoth => ?_)
  let pt := ar0.env.projTbls
  let argBase := wm0.argSp
  have ⟨hclTeN, hclSubN⟩ := Bool.or_eq_false_iff.mp hclBoth
  have hclTe : ar0.isClosedExact te = true := by cases h : ar0.isClosedExact te <;> simp [h] at hclTeN ⊢
  have hclSub : ar0.isClosedExact sub = true := by cases h : ar0.isClosedExact sub <;> simp [h] at hclSubN ⊢
  have hTeBv0 : Te.bvarBound = 0 := bvarBound_zero_of_isClosedExact hw2.arenaInv hTe hclTe
  have hSubBv0 : Sub.bvarBound = 0 := bvarBound_zero_of_isClosedExact hw2.arenaInv hSub hclSub
  have hu := unwindAppToStackLoop_spec ar0 fUnw wm0 te hw2.wmWF hTe
  rcases hru : unwindAppToStackLoop ar0 fUnw wm0 te with ⟨wm1, sHead, okU⟩
  rw [hru] at hu; dsimp only at hu ⊢
  obtain ⟨hwm1, haC1, heS1, heSp1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlB1, hlSp1, hlC1, hle1, haK1, hokU⟩ := hu
  have hwm1R : (wm1.setArgSp argBase).WellFormed := WmArea.setArgSp_wf hwm1 (by rw [haC1]; exact hw2.wmWF.1)
  have hpb1R : WorkerPostBase envAt w2 { w2 with wm := wm1.setArgSp argBase } :=
    ⟨ArenaExt.refl _, hw2.withWm hwm1R, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
     rfl, haC1, haK1, hpSp1, hpC1, fun idx _ => by dsimp only [WmArea.setArgSp]; rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
     ⟨heSp1, heC1, fun idx _ => by unfold WmArea.envAt; dsimp only [WmArea.setArgSp]; rw [heS1]⟩⟩
  refine ite_not_elim_fs (P := Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te)) (fun _ => hFail _ hpb1R) (fun hokUT => ?_)
  obtain ⟨hsHeadD, hargsD⟩ := hokU hokUT
  let numParams := (pt.numParams.getD ti (0 : UInt32)) ||| (0 : UInt32)
  let numLvls := (pt.numLvls.getD ti (0 : UInt32)) ||| (0 : UInt32)
  let arity := wm1.argSp - argBase
  let ht := ar0.exprTag sHead
  let lvlBase := wm1.lvlSp
  refine ite_elim_fs (P := Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te)) (fun _ => hFail _ hpb1R) (fun hheadCond => ?_)
  have ⟨hc123, hnlEqB⟩ := Bool.or_eq_false_iff.mp hheadCond
  have ⟨hc12, harEqB⟩ := Bool.or_eq_false_iff.mp hc123
  have ⟨hctN, hcidEqB⟩ := Bool.or_eq_false_iff.mp hc12
  have hct : isConstTag (ar0.exprTag sHead) = true := by
    cases h : isConstTag (ar0.exprTag sHead) with
    | true => rfl
    | false => rw [h] at hctN; exact Bool.noConfusion hctN
  have hcidEq : ar0.exprArg0 sHead = structCid := by
    cases h : (ar0.exprArg0 sHead == structCid) with
    | true => exact (beqU32_eq_true _ _).mp h
    | false =>
      have : (ar0.exprArg0 sHead != structCid) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) h
      rw [this] at hcidEqB; exact Bool.noConfusion hcidEqB
  have harEq : wm1.argSp - wm0.argSp = numParams := by
    cases h : (arity == numParams) with
    | true => exact (beqU32_eq_true _ _).mp h
    | false =>
      have : (arity != numParams) = true := by
        show (!beqU32 _ _) = true; exact congrArg (!·) h
      rw [this] at harEqB; exact Bool.noConfusion harEqB
  have hnlEq : ar0.exprConstLvlCount sHead = numLvls.toNat := by
    cases h : Nat.beq (ar0.exprConstLvlCount sHead) numLvls.toNat with
    | true => exact Nat.eq_of_beq_eq_true h
    | false => rw [h] at hnlEqB; exact Bool.noConfusion hnlEqB
  obtain ⟨us, hfnEq, hlenUs, husD⟩ := hsHeadD.const_inv hct
  rw [hcidEq] at hfnEq
  have hpl := pushConstLvlsLoop_spec ar0 sHead numLvls.toNat numLvls.toNat 0 wm1 (Nat.zero_add _) hwm1
  rcases hrpl : pushConstLvlsLoop ar0 sHead numLvls.toNat numLvls.toNat 0 wm1 with ⟨wm2, okL⟩
  rw [hrpl] at hpl; dsimp only at hpl ⊢
  obtain ⟨hwm2, haS2, haSp2, haC2, heS2, heSp2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hlC2, hlLe2, hlK2, hokL⟩ := hpl
  have hwm2R : ((wm2.setLvlSp lvlBase).setArgSp argBase).WellFormed :=
    WmArea.setArgSp_wf (WmArea.setLvlSp_wf hwm2 (by rw [hlC2]; exact hwm1.2.2.2.2.2.2.2.2.1))
      (by dsimp only [WmArea.setLvlSp]; rw [haC2, haC1]; exact hw2.wmWF.1)
  have hpb2R : WorkerPostBase envAt w2 { w2 with wm := (wm2.setLvlSp lvlBase).setArgSp argBase } :=
    ⟨ArenaExt.refl _, hw2.withWm hwm2R, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
     rfl, haC2.trans haC1, fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setLvlSp, WmArea.setArgSp]; rw [haS2]; exact haK1 idx hidx,
     hpSp2.trans hpSp1, hpC2.trans hpC1,
     fun idx _ => by dsimp only [WmArea.setLvlSp, WmArea.setArgSp]; rw [hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
     ⟨heSp2.trans heSp1, heC2.trans heC1, fun idx _ => by unfold WmArea.envAt; dsimp only [WmArea.setLvlSp, WmArea.setArgSp]; rw [heS2, heS1]⟩⟩
  refine ite_not_elim_fs (P := Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te)) (fun _ => hFail _ hpb2R) (fun hokLT => ?_)
  obtain ⟨hlSp2, hlAt2⟩ := hokL hokLT
  have husSlice : WmLvlSliceDenotes ar0 wm2 lvlBase numLvls us :=
    ⟨hlenUs.trans hnlEq, by have := wm2.lvlSp.toNat_lt; change wm1.lvlSp.toNat + numLvls.toNat < 2 ^ 32; omega, fun j hj => by
      have hj' : j < numLvls.toNat := by rw [← hnlEq, ← hlenUs]; exact hj
      change LvlDenotes ar0 (wm2.lvlAt (wm1.lvlSp + UInt32.ofNat j)) us[j]; rw [hlAt2 j hj', Nat.zero_add]; exact husD j hj⟩
  have hargsLen : Te.getAppArgs.length = numParams.toNat := by
    rw [hargsD.2.2.1, ← u32_sub_toNat_fs hle1, harEq]
  exact inferProjGuardAndInst_sound (w2 := w2) (wm1 := wm1) (wm2 := wm2)
    hw2 hwm1 hwm2 hSub hTeBv0 hSubBv0 hActSub hActTe hvis hlimRec htiEq htblNe0 htblLt hfLt hfInst
    (hfnEq ▸ hsHeadD) hfnEq rfl rfl hargsLen (hlenUs.trans hnlEq) hargsD husSlice
    haS2 haSp2 haC2 haC1 haK1 heS1 heSp1 heC1 heS2 heSp2 heC2
    hpSt1 hpFd1 hpMk1 hpSp1 hpC1 hpSt2 hpFd2 hpMk2 hpSp2 hpC2 hlC2

/-! ## Helpers for `DefEq.structEta` & `DefEq.structUnit` (`pushEtaProjsLoop_sound`, `instIndType_sound_fs`) -/

theorem pushEtaProjsLoop_sound (structCid : ConstId) (b : ExprId) (epoch : UInt32) {B : Expr .anon} :
    ∀ (rem : Nat) (a : ConIxArena) (wm : WmArea),
      rem < 2 ^ 32 → ArenaInv a → wm.WellFormed → ExprDenotes a b B →
      let (a1, wm1, ok) := pushEtaProjsLoop structCid b epoch rem a wm
      ArenaExt a a1 ∧ ArenaInv a1 ∧ wm1.WellFormed ∧
      wm1.argCap = wm.argCap ∧
      wm1.envExprs = wm.envExprs ∧ wm1.envSp = wm.envSp ∧ wm1.envCap = wm.envCap ∧
      wm1.projStruct = wm.projStruct ∧ wm1.projField = wm.projField ∧ wm1.projArgMark = wm.projArgMark ∧
      wm1.projSp = wm.projSp ∧ wm1.projCap = wm.projCap ∧
      wm1.lvlBuf = wm.lvlBuf ∧ wm1.lvlSp = wm.lvlSp ∧ wm1.lvlCap = wm.lvlCap ∧
      wm.argSp.toNat ≤ wm1.argSp.toNat ∧
      (∀ i : UInt32, i.toNat < wm.argSp.toNat → wm1.argAt i = wm.argAt i) ∧
      (ok = true →
        wm1.argSp.toNat = wm.argSp.toNat + rem ∧
        ∀ (j : Nat), j < rem →
          (wm.argSp + UInt32.ofNat (rem - 1 - j)).toNat < wm1.argSp.toNat ∧
          ExprDenotes a1 (wm1.argAt (wm.argSp + UInt32.ofNat (rem - 1 - j)))
            (.proj (a.env.keyOfCid structCid) j B))
  | 0, a, wm, _, hi, hwm, _ =>
    ⟨ArenaExt.refl a, hi, hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     Nat.le_refl _, fun _ _ => rfl, fun _ => ⟨by omega, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩
  | rem + 1, a, wm, hrem, hi, hwm, hB => by
    unfold pushEtaProjsLoop
    have hmp := mkProj_spec a structCid (UInt32.ofNat rem) b epoch hi hB
    rcases hrP : a.mkProj structCid (UInt32.ofNat rem) b epoch with ⟨a1, pj⟩
    rw [hrP] at hmp; dsimp only at hmp ⊢
    obtain ⟨hext1, hi1, hPjOk⟩ := hmp
    cases hns : isSentinel32 pj with
    | true =>
      rw [ite_true_fs]
      exact ⟨hext1, hi1, hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
             Nat.le_refl _, fun _ _ => rfl, fun h => Bool.noConfusion h⟩
    | false =>
      rw [ite_false_fs]
      have hPjD := hPjOk hns
      rw [u32_ofNat_toNat_fs (by omega)] at hPjD
      have hpa := WmArea.pushArg_spec hwm pj
      rcases hrA : wm.pushArg pj with ⟨wm1, okP⟩
      rw [hrA] at hpa; dsimp only at hpa ⊢
      obtain ⟨hwm1, haC1, heE1, heS1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlB1, hlS1, hlC1, hpaF, hpaT⟩ := hpa
      cases okP with
      | false =>
        rw [ite_eq_left (show (!false) = true by decide)]
        have hwmEq := hpaF rfl
        rw [hwmEq]
        exact ⟨hext1, hi1, hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               Nat.le_refl _, fun _ _ => rfl, fun h => Bool.noConfusion h⟩
      | true =>
        rw [ite_eq_right (show ¬ ((!true) = true) by decide)]
        obtain ⟨hsp1, htop1, hkept1⟩ := hpaT rfl
        have hrec := pushEtaProjsLoop_sound structCid b epoch rem a1 wm1 (by omega) hi1 hwm1 (hB.mono hext1)
        rcases hrR : pushEtaProjsLoop structCid b epoch rem a1 wm1 with ⟨a2, wm2, ok2⟩
        rw [hrR] at hrec; dsimp only at hrec ⊢
        obtain ⟨hext2, hi2, hwm2, haC2, heE2, heS2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hlB2, hlS2, hlC2,
                hle2, hkept2, hok2⟩ := hrec
        refine ⟨hext1.trans hext2, hi2, hwm2, haC2.trans haC1,
                heE2.trans heE1, heS2.trans heS1, heC2.trans heC1,
                hpSt2.trans hpSt1, hpFd2.trans hpFd1, hpMk2.trans hpMk1, hpSp2.trans hpSp1, hpC2.trans hpC1,
                hlB2.trans hlB1, hlS2.trans hlS1, hlC2.trans hlC1,
                by omega,
                fun i hiLt => (hkept2 i (by omega)).trans (hkept1 i hiLt),
                fun hok => ?_⟩
        obtain ⟨hsp2, hj2⟩ := hok2 hok
        refine ⟨by omega, fun j hj => ?_⟩
        have hSpBound : wm.argSp.toNat + (rem + 1) < 2 ^ 32 := by
          have := wm2.argSp.toNat_lt; omega
        by_cases hjEq : j = rem
        · rw [hjEq]
          have hsub0 : rem + 1 - 1 - rem = 0 := by omega
          have h0 : (UInt32.ofNat 0).toNat = 0 := rfl
          rw [hsub0, show wm.argSp + UInt32.ofNat 0 = wm.argSp from u32_eq_of_toNat_eq_fs (by
            rw [u32_add_toNat_fs (by omega)]; omega)]
          refine ⟨by omega, ?_⟩
          rw [hkept2 wm.argSp (by omega), htop1]
          exact hPjD.mono hext2
        · have hjLt : j < rem := by omega
          obtain ⟨hltJ, hdJ⟩ := hj2 j hjLt
          have hidxEq : wm1.argSp + UInt32.ofNat (rem - 1 - j) = wm.argSp + UInt32.ofNat (rem + 1 - 1 - j) :=
            u32_eq_of_toNat_eq_fs (by
              rw [u32_add_toNat_fs (by rw [u32_ofNat_toNat_fs (by omega)]; omega),
                  u32_add_toNat_fs (by rw [u32_ofNat_toNat_fs (by omega)]; omega),
                  u32_ofNat_toNat_fs (by omega), u32_ofNat_toNat_fs (by omega)]; omega)
          rw [← hidxEq]
          rw [hext1.env_eq_get] at hdJ
          exact ⟨hltJ, hdJ⟩

theorem instIndType_sound_fs {envAt : UInt32 → Env .anon}
    {w : ConIxWorker} {hT rawIndTy : ExprId} {nLvls : Nat}
    {T : Key .anon} {us' : List Level} {IndTyRaw : Expr .anon}
    (hw : WorkerInv envAt w)
    (hhT : ExprDenotes w.arena hT (.const T us'))
    (hUsLen : us'.length = nLvls)
    (hRawD : ExprDenotes w.arena rawIndTy IndTyRaw)
    (hRawNL : NoLetE IndTyRaw) :
    let res :=
      if (Nat.beq nLvls 0 || !w.arena.exprHasLP rawIndTy) = true then (w, rawIndTy)
      else
        let ⟨wI, tyI⟩ := w.runWmInstLevelsCached hT rawIndTy nLvls 1024
        (wI, tyI)
    WorkerPostBase envAt w res.1 ∧
    (isSentinel32 res.2 = false →
      ∃ InstTy : Expr .anon,
        ExprDenotes res.1.arena res.2 InstTy ∧
        NoLetE InstTy ∧
        LevelEquivExpr (IndTyRaw.instantiateLevelParams (List.range nLvls) us') InstTy) := by
  dsimp only
  cases hfast : (Nat.beq nLvls 0 || !w.arena.exprHasLP rawIndTy) with
  | true =>
    rw [ite_true_fs]
    refine ⟨WorkerPostBase.refl hw, fun _ => ⟨IndTyRaw, hRawD, hRawNL, ?_⟩⟩
    rcases Bool.or_eq_true_iff.mp hfast with h0 | hnlp
    · have hn0 : nLvls = 0 := Nat.eq_of_beq_eq_true h0
      have hus0 : us' = [] := List.eq_nil_of_length_eq_zero (hUsLen.trans hn0)
      subst hn0 hus0
      have hLvlNil : ∀ u : Level, Level.subst [] [] u = u := by
        intro u; induction u with
        | zero => rfl
        | succ _ ih => simp [Level.subst, ih]
        | max _ _ ih1 ih2 => simp [Level.subst, ih1, ih2]
        | imax _ _ ih1 ih2 => simp [Level.subst, ih1, ih2]
        | param _ => rfl
      have hMapNil : ∀ ls : List Level, ls.map (Level.subst [] []) = ls := by
        intro ls; induction ls with | nil => rfl | cons l ls ih => simp [hLvlNil, ih]
      have h0eq : ∀ (E : Expr .anon), NoLetE E → E.instantiateLevelParams [] [] = E := by
        intro E; induction E with
        | bvar _ | lit _ => intro _; rfl
        | fvar _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
        | sort u => intro _; simp [Expr.instantiateLevelParams, hLvlNil]
        | const n ls => intro _; simp [Expr.instantiateLevelParams, hMapNil]
        | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; simp [Expr.instantiateLevelParams, ih1 h1, ih2 h2]
        | lam _ _ mb ih1 ih2 | forallE _ _ mb ih1 ih2 =>
          intro ⟨h1, h2⟩
          have hpw : Level.substPW [] [] mb.pw = mb.pw := by
            rw [Ix.Kernel.PropWhen.eq_iff_holds]; intro φ; rw [Level.holds_substPW]; rfl
          simp [Expr.instantiateLevelParams, ih1 h1, ih2 h2, hpw]
        | letE _ _ _ _ => intro h; exact False.elim h
        | proj _ _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
      rw [show List.range 0 = [] from rfl, h0eq IndTyRaw hRawNL]
      exact noLetE_levelEquiv_refl hRawNL
    · have hlpF : w.arena.exprHasLP rawIndTy = false := by
        cases h : w.arena.exprHasLP rawIndTy <;> simp [h] at hnlp ⊢
      rw [← hUsLen]
      exact exprNoLP_inst_levelEquiv hRawNL ((hw.arenaInv.metaOk hRawD).noLP hlpF) us'
  | false =>
    rw [ite_false_fs]
    have hInst := wmInstLevelsCached_sound (envAt := envAt) (instFuel := 1024)
      hw.toWmState_inv hhT hUsLen hRawD hRawNL
    have hInstEnv := wmInstLevelsCached_envKept_fs w.toWmState hw.wmWF hT rawIndTy nLvls 1024
    rcases hrI : w.runWmInstLevelsCached hT rawIndTy nLvls 1024 with ⟨wI', tyI⟩
    obtain ⟨stI, hrSt, rfl⟩ := runWmInstLevelsCached_inv hrI
    rw [hrSt] at hInst hInstEnv; dsimp only at hInst hInstEnv ⊢
    obtain ⟨hextI, hstI, hepI, htlI, htcI, hmrI, haSI, haSpI, haCI,
            hpStI, hpFdI, hpMkI, hpSpI, hpCI, _, _, hInstOk⟩ := hInst
    have hwI : WorkerInv envAt (w.ofWmState stI) := hw.ofWmState_inv hextI hstI hepI htlI htcI
    have hpbI : WorkerPostBase envAt w (w.ofWmState stI) := by
      dsimp only [ConIxWorker.toWmState] at hepI htlI htcI hmrI haSI haSpI haCI hpStI hpFdI hpMkI hpSpI hpCI hInstEnv
      refine ⟨hextI, hwI, FVarSameActive.refl _, rfl, rfl, rfl, ?_, haSpI, haCI, ?_, hpSpI, hpCI, ?_, hInstEnv⟩
      · dsimp only [ConIxWorker.ofWmState]; rw [hmrI]; exact Nat.le_refl _
      · intro idx _; dsimp only [ConIxWorker.ofWmState, WmArea.argAt]
        change stI.wm.argStack.getD idx.toNat nullHandle ||| (0 : UInt32) =
          w.wm.argStack.getD idx.toNat nullHandle ||| (0 : UInt32)
        rw [haSI]
      · intro idx _; dsimp only [ConIxWorker.ofWmState]; rw [hpStI, hpFdI, hpMkI]; exact ⟨rfl, rfl, rfl⟩
    refine ⟨hpbI, fun hns => ?_⟩
    obtain ⟨InstTy, hInstD, hInstLE⟩ := hInstOk hns
    have hInstNL : NoLetE InstTy := by
      have aux : ∀ {e₁ e₂ : Expr .anon}, LevelEquivExpr e₁ e₂ → NoLetE e₂ := by
        intro e₁ e₂ h; induction h with
        | bvar | fvar _ | sort _ | const _ | lit => trivial
        | app _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
        | lam _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
        | forallE _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
        | proj _ ih => exact ih
      exact aux hInstLE
    rw [← hUsLen]
    exact ⟨InstTy, hInstD, hInstNL, hInstLE⟩

theorem levelEquivExpr_hasFvar_eq : ∀ {e₁ e₂ : Expr .anon},
    LevelEquivExpr e₁ e₂ → e₁.hasFvar = e₂.hasFvar
  | _, _, .bvar | _, _, .sort _ | _, _, .const _ | _, _, .lit => rfl
  | _, _, .fvar _ => rfl
  | _, _, .app hf ha => by simp [Expr.hasFvar, levelEquivExpr_hasFvar_eq hf, levelEquivExpr_hasFvar_eq ha]
  | _, _, .lam ht hb => by simp [Expr.hasFvar, levelEquivExpr_hasFvar_eq ht, levelEquivExpr_hasFvar_eq hb]
  | _, _, .forallE ht hb => by simp [Expr.hasFvar, levelEquivExpr_hasFvar_eq ht, levelEquivExpr_hasFvar_eq hb]
  | _, _, .proj h => by simp [Expr.hasFvar]; exact levelEquivExpr_hasFvar_eq h

theorem renCanon_of_noLetE_noFVar (fvs : ScopedFVarTable) {E : Expr .anon}
    (hnl : NoLetE E) (hnfv : E.hasFvar = false) :
    renCanon fvs E = E := by
  unfold renCanon; rw [zeta_of_noLetE hnl, renFVarExpr_eq_renFV]
  conv => rhs; rw [← Expr.renFV_of_id (ρ := id) (fun _ => rfl) E]
  exact renFV_congr_occ (fun v hv => False.elim (fVarsIn_of_not_hasFvar (fun _ => False) hnfv v hv))

theorem renCanon_getAppFn_const (fvs : ScopedFVarTable) {E : Expr .anon} {k : Key .anon} {us : List Level}
    (hfn : E.getAppFn = .const k us) :
    (renCanon fvs E).getAppFn = .const k us ∧
    (renCanon fvs E).getAppArgs = E.getAppArgs.map (renCanon fvs) := by
  have hZetaArgs : ∀ {x : Expr .anon}, x.getAppFn = .const k us → (zeta x).getAppArgs = x.getAppArgs.map zeta := by
    intro x; induction x with
    | app f a ih _ => intro hf; simp [zeta, Expr.getAppArgs, ih hf]
    | const _ _ => intro _; rfl
    | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      intro h; exact nomatch h
  refine ⟨?_, ?_⟩
  · unfold renCanon; rw [renFVarExpr_eq_renFV]; exact Expr.getAppFn_renFV_const (zeta_getAppFn_const E hfn).1
  · unfold renCanon; rw [renFVarExpr_eq_renFV, Expr.getAppArgs_renFV, hZetaArgs hfn, List.map_map]
    apply List.map_congr_left; intro x _; exact (renFVarExpr_eq_renFV (canonDepth fvs) (zeta x)).symm

theorem structEta_conclude_fs {ce : ConIxEnv} {envAt : UInt32 → Env .anon}
    (hsim : EnvSim ce envAt) {lim structCid ctorCid : UInt32} {d : Nat}
    {fvs : ScopedFVarTable} {X Y Tb Wtb InstTy : Expr .anon}
    {usX usT : List Level} {cnP cnF : UInt32}
    (hvisS : ce.consts.isVisibleAt structCid lim = true)
    (hvisC : ce.consts.isVisibleAt ctorCid lim = true)
    (hkS : cmetaKind (ce.consts.meta0At structCid) = ckindInd)
    (hkC : cmetaKind (ce.consts.meta0At ctorCid) = ckindCtor)
    (hEtaBit : (ce.consts.aux0At structCid &&& indCapEta) ≠ (0 : UInt32))
    (htbl0 : ce.consts.aux1At structCid ≠ (0 : UInt32))
    (htblLt : (ce.consts.aux1At structCid).toNat < ce.projTbls.structCid.size)
    (hptCtor : ((ce.projTbls.ctorCid.getD (ce.consts.aux1At structCid).toNat 0) ||| 0) = ctorCid)
    (hptP : ((ce.projTbls.numParams.getD (ce.consts.aux1At structCid).toNat 0) ||| 0) = cnP)
    (hptF : ((ce.projTbls.numFields.getD (ce.consts.aux1At structCid).toNat 0) ||| 0) = cnF)
    (hhiC : (hi16 (ce.consts.aux0At ctorCid)).toNat = cnP.toNat)
    (hloC : (lo16 (ce.consts.aux0At ctorCid)).toNat = cnF.toNat)
    (hFpos : 0 < cnF.toNat)
    (hFnX : X.getAppFn = .const (ce.keyOfCid ctorCid) usX)
    (hLenX : X.getAppArgs.length = cnP.toNat + cnF.toNat)
    (hFnW : Wtb.getAppFn = .const (ce.keyOfCid structCid) usT)
    (hLenW : Wtb.getAppArgs.length = cnP.toNat)
    (hUsTLen : usT.length = (cmetaNumLvls (ce.consts.meta0At structCid)).toNat)
    (hLvlsEq : ∀ φ, Level.EvalEqList φ usX usT)
    (hInfY : KhmInferLE_C (envAt lim) .io d (renCanon fvs Y) (renCanon fvs Tb))
    (hRedTb : KhmRedLE_C (envAt lim) d (renCanon fvs Tb) (renCanon fvs Wtb))
    {IndTyRaw : Expr .anon}
    (hIndEq : ∀ (cvT : ConstantVal .anon) (caps : Ix.Kernel.IndCaps .anon),
      (envAt lim).find? (ce.keyOfCid structCid) = some (.indInfo cvT caps) →
      IndTyRaw.instantiateLevelParams (List.range usT.length) usT =
        cvT.type.instantiateLevelParams cvT.levelParams usT)
    (hInstNL : NoLetE InstTy)
    (hInstLE : LevelEquivExpr (IndTyRaw.instantiateLevelParams (List.range usT.length) usT) InstTy)
    (hCerts : KhmCerts (envAt lim) d false (renCanon fvs InstTy) (Wtb.getAppArgs.map (renCanon fvs)))
    (hParams : KhmDefEqList (envAt lim) d ((X.getAppArgs.take cnP.toNat).map (renCanon fvs))
      (Wtb.getAppArgs.map (renCanon fvs)))
    (hFields : KhmDefEqList (envAt lim) d ((X.getAppArgs.drop cnP.toNat).map (renCanon fvs))
      (((List.range cnF.toNat).map fun j => Expr.proj (ce.keyOfCid structCid) j Y).map (renCanon fvs))) :
    KhmDefEq (envAt lim) d (renCanon fvs X) (renCanon fvs Y) := by
  have hnl := hsim.storeNoLetE lim
  have hsc := hsim.storeClosed lim
  obtain ⟨cvT, caps, cvc, IndTyRaw', hIndF, hLpsS, hEtaT, hEtaCtor, hEtaP, hEtaF, hResS, hResC,
          hCtorF, hLpsEq, _, _, _⟩ :=
    hsim.indEta hvisS hkS hEtaBit htbl0 htblLt
      (by rw [hptCtor]; exact hvisC) (by rw [hptCtor]; exact hkC)
      (by rw [hptCtor, hptP]; exact hhiC) (by rw [hptCtor, hptF]; exact hloC)
      (by rw [hptF]; exact hFpos)
  rw [hptCtor] at hEtaCtor hResC hCtorF
  rw [hptP] at hEtaP hCtorF
  rw [hptF] at hEtaF hCtorF
  have hTow : Ix.Kernel.towerSlotsAll (envAt lim) (ce.keyOfCid structCid) caps.etaFields = true := by
    rw [hEtaF, ← hptF]; exact hsim.towerSlotsAll_of_projTable hvisS htbl0 htblLt
  obtain ⟨Kb, hInfKb, hKbLE⟩ := hInfY
  obtain ⟨Wb0, hRedWb0, hWb0LE⟩ := hRedTb
  obtain ⟨Wb, hWbLE2, hRedWb⟩ := khmRed_levelEquiv hnl hRedWb0 hKbLE.symm
  have hWbLE : LevelEquivExpr Wb (renCanon fvs Wtb) := hWbLE2.symm.trans hWb0LE
  have ⟨hRcFnX, hRcArgsX⟩ := renCanon_getAppFn_const fvs hFnX
  have ⟨hRcFnW, hRcArgsW⟩ := renCanon_getAppFn_const fvs hFnW
  have hWbFn' := LevelEquivExpr.getAppFn hWbLE.symm
  rw [hRcFnW] at hWbFn'
  have hWbFnEx : ∀ G, Wb.getAppFn = G → LevelEquivExpr (.const (ce.keyOfCid structCid) usT) G →
      ∃ usW, Wb.getAppFn = .const (ce.keyOfCid structCid) usW ∧ LevelEquivList usT usW := by
    intro G hG hE; cases hE with | const hus => exact ⟨_, hG, hus⟩
  obtain ⟨usW, hWbFn, hUsWE⟩ := hWbFnEx _ rfl hWbFn'
  have hWbArgsE := LevelEquivExpr.getAppArgs hWbLE.symm
  rw [hRcArgsW] at hWbArgsE
  have hInstEq := hIndEq cvT caps hIndF
  rw [hInstEq] at hInstLE
  have hNoFV : (cvT.type.instantiateLevelParams cvT.levelParams usT).hasFvar = false :=
    hasFvar_instantiateLevelParams _ _ (hsc.type hIndF)
  have hInstNoFV : InstTy.hasFvar = false := by
    rw [← levelEquivExpr_hasFvar_eq hInstLE]; exact hNoFV
  rw [renCanon_of_noLetE_noFVar fvs hInstNL hInstNoFV] at hCerts
  have hTyLE : LevelEquivExpr InstTy (cvT.type.instantiateLevelParams cvT.levelParams usW) :=
    hInstLE.symm.trans (LevelEquivExpr.instantiateLevelParams_congr cvT.levelParams hUsWE
      (noLetE_levelEquiv_refl (hnl.type hIndF)))
  have hCertsW := khmCerts_levelEquiv hnl hCerts hTyLE hWbArgsE
  have hReflX : LevelEquivExpr.LevelEquivExprList ((X.getAppArgs.take cnP.toNat).map (renCanon fvs))
      ((X.getAppArgs.take cnP.toNat).map (renCanon fvs)) := by
    have aux : ∀ xs : List (Expr .anon), (∀ x ∈ xs, NoLetE x) → LevelEquivExpr.LevelEquivExprList xs xs := by
      intro xs; induction xs with
      | nil => intro _; exact .nil
      | cons x xs ih => intro h; exact .cons (noLetE_levelEquiv_refl (h x (List.Mem.head _))) (ih (fun y hy => h y (List.Mem.tail _ hy)))
    exact aux _ (fun z hz => by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact renCanon_noLetE _ _)
  have hParamsW := khmDefEqList_levelEquiv hnl hParams hReflX hWbArgsE
  have hFields' : KhmDefEqList (envAt lim) d ((renCanon fvs X).getAppArgs.drop caps.etaParams)
      ((List.range caps.etaFields).map fun j => .proj (ce.keyOfCid structCid) j (renCanon fvs Y)) := by
    rw [hEtaP, hEtaF, hRcArgsX, ← List.map_drop]
    have hMapP : (((List.range cnF.toNat).map fun j => Expr.proj (ce.keyOfCid structCid) j Y).map (renCanon fvs)) =
        ((List.range cnF.toNat).map fun j => Expr.proj (ce.keyOfCid structCid) j (renCanon fvs Y)) := by
      rw [List.map_map]; apply List.map_congr_left; intro j _; rfl
    rwa [← hMapP]
  have hParams' : KhmDefEqList (envAt lim) d ((renCanon fvs X).getAppArgs.take caps.etaParams) Wb.getAppArgs := by
    rw [hEtaP, hRcArgsX, ← List.map_take]; exact hParamsW
  exact .structEta hInfKb hRedWb hRcFnX hCtorF (by rw [hRcArgsX, List.length_map]; exact hLenX)
    hWbFn hIndF hEtaT hEtaCtor hResS hResC
    (by rw [← levelEquivExprList_length hWbArgsE, List.length_map, hLenW, hEtaP])
    ((levelEquivList_length hUsWE).symm.trans (hUsTLen.trans hLpsS.symm))
    hLpsEq hTow (levelEquivList_trans hLvlsEq hUsWE) hCertsW hParams' hFields'

theorem structUnit_conclude_fs {ce : ConIxEnv} {envAt : UInt32 → Env .anon}
    (hsim : EnvSim ce envAt) {lim structCid : UInt32} {d : Nat}
    {fvs : ScopedFVarTable} {A B Ta Wta Tb Wtb InstTy : Expr .anon}
    {usT : List Level} {uRes : Level}
    (hvisS : ce.consts.isVisibleAt structCid lim = true)
    (hneP : structCid ≠ cidPUnit)
    (hkS : cmetaKind (ce.consts.meta0At structCid) = ckindInd)
    (hUnBit : (ce.consts.aux0At structCid &&& indCapUnitLike) ≠ (0 : UInt32))
    (hFnW : Wta.getAppFn = .const (ce.keyOfCid structCid) usT)
    (hUsTLen : usT.length = (cmetaNumLvls (ce.consts.meta0At structCid)).toNat)
    (hInfA : KhmInferLE_C (envAt lim) .io d (renCanon fvs A) (renCanon fvs Ta))
    (hRedTa : KhmRedLE_C (envAt lim) d (renCanon fvs Ta) (renCanon fvs Wta))
    (hInfB : KhmInferLE_C (envAt lim) .io d (renCanon fvs B) (renCanon fvs Tb))
    (hRedTb : KhmRedLE_C (envAt lim) d (renCanon fvs Tb) (renCanon fvs Wtb))
    (hDEw : KhmDefEq (envAt lim) d (renCanon fvs Wta) (renCanon fvs Wtb))
    {IndTyRaw : Expr .anon}
    (hIndEq : ∀ (cvT : ConstantVal .anon) (caps : Ix.Kernel.IndCaps .anon),
      (envAt lim).find? (ce.keyOfCid structCid) = some (.indInfo cvT caps) →
      IndTyRaw.instantiateLevelParams (List.range usT.length) usT =
        cvT.type.instantiateLevelParams cvT.levelParams usT)
    (hInstNL : NoLetE InstTy)
    (hInstLE : LevelEquivExpr (IndTyRaw.instantiateLevelParams (List.range usT.length) usT) InstTy)
    (hPiRes : piResidual (zeta InstTy) (Wta.getAppArgs.map zeta) = some (.sort uRes))
    (hCerts : KhmCerts (envAt lim) d false (renCanon fvs InstTy) (Wta.getAppArgs.map (renCanon fvs))) :
    KhmDefEq (envAt lim) d (renCanon fvs A) (renCanon fvs B) := by
  have hnl := hsim.storeNoLetE lim
  have hsc := hsim.storeClosed lim
  obtain ⟨cvT, caps, _, hIndF, hLpsS, hUnT, hResS, hUnitArgsLen, _, _, _⟩ :=
    hsim.indUnitLike hvisS hneP hkS hUnBit
  obtain ⟨Ka, hInfKa, hKaLE⟩ := hInfA
  obtain ⟨Wa0, hRedWa0, hWa0LE⟩ := hRedTa
  obtain ⟨Wa, hWaLE2, hRedWa⟩ := khmRed_levelEquiv hnl hRedWa0 hKaLE.symm
  have hWaLE : LevelEquivExpr Wa (renCanon fvs Wta) := hWaLE2.symm.trans hWa0LE
  obtain ⟨Kb, hInfKb, hKbLE⟩ := hInfB
  obtain ⟨Wb0, hRedWb0, hWb0LE⟩ := hRedTb
  obtain ⟨Wb, hWbLE2, hRedWb⟩ := khmRed_levelEquiv hnl hRedWb0 hKbLE.symm
  have hWbLE : LevelEquivExpr Wb (renCanon fvs Wtb) := hWbLE2.symm.trans hWb0LE
  have ⟨hRcFnW, hRcArgsW⟩ := renCanon_getAppFn_const fvs hFnW
  have hWaFn' := LevelEquivExpr.getAppFn hWaLE.symm
  rw [hRcFnW] at hWaFn'
  have hWaFnEx : ∀ G, Wa.getAppFn = G → LevelEquivExpr (.const (ce.keyOfCid structCid) usT) G →
      ∃ usW, Wa.getAppFn = .const (ce.keyOfCid structCid) usW ∧ LevelEquivList usT usW := by
    intro G hG hE; cases hE with | const hus => exact ⟨_, hG, hus⟩
  obtain ⟨usW, hWaFn, hUsWE⟩ := hWaFnEx _ rfl hWaFn'
  have hWaArgsE := LevelEquivExpr.getAppArgs hWaLE.symm
  rw [hRcArgsW] at hWaArgsE
  have hInstEq := hIndEq cvT caps hIndF
  rw [hInstEq] at hInstLE
  have hNoFV : (cvT.type.instantiateLevelParams cvT.levelParams usT).hasFvar = false :=
    hasFvar_instantiateLevelParams _ _ (hsc.type hIndF)
  have hInstNoFV : InstTy.hasFvar = false := by
    rw [← levelEquivExpr_hasFvar_eq hInstLE]; exact hNoFV
  rw [renCanon_of_noLetE_noFVar fvs hInstNL hInstNoFV] at hCerts
  have hTyLE : LevelEquivExpr InstTy (cvT.type.instantiateLevelParams cvT.levelParams usW) :=
    hInstLE.symm.trans (LevelEquivExpr.instantiateLevelParams_congr cvT.levelParams hUsWE
      (noLetE_levelEquiv_refl (hnl.type hIndF)))
  have hCertsW := khmCerts_levelEquiv hnl hCerts hTyLE hWaArgsE
  have hDEwW := khmDefEq_levelEquiv hnl hDEw hWaLE.symm hWbLE.symm
  -- Prove `Wa.getAppArgs.length = caps.unitParams` via `levelEquiv_piResidual` + `hUnitArgsLen`!
  rw [zeta_of_noLetE hInstNL] at hPiRes
  have hReflZeta : LevelEquivExpr.LevelEquivExprList (Wta.getAppArgs.map zeta) (Wta.getAppArgs.map zeta) := by
    have aux : ∀ xs : List (Expr .anon), (∀ x ∈ xs, NoLetE x) → LevelEquivExpr.LevelEquivExprList xs xs := by
      intro xs; induction xs with
      | nil => intro _; exact .nil
      | cons x xs ih => intro h; exact .cons (noLetE_levelEquiv_refl (h x (List.Mem.head _))) (ih (fun y hy => h y (List.Mem.tail _ hy)))
    exact aux _ (fun z hz => by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact noLetE_zeta _)
  have hPiLE : ∀ {T₁ T₂ : Expr .anon} {as bs : List (Expr .anon)} {r₁ : Expr .anon},
      LevelEquivExpr T₁ T₂ → LevelEquivExpr.LevelEquivExprList as bs →
      piResidual T₁ as = some r₁ → ∃ r₂, piResidual T₂ bs = some r₂ ∧ LevelEquivExpr r₁ r₂ := by
    intro T₁ T₂ as bs r₁ hT hL
    induction hL generalizing T₁ T₂ r₁ with
    | nil =>
      intro hr; simp only [piResidual, Option.some.injEq] at hr; subst hr; exact ⟨_, rfl, hT⟩
    | cons ha _ ih =>
      intro hr
      cases hT with
      | forallE _ hb =>
        simp only [piResidual] at hr ⊢
        exact ih (LevelEquivExpr.instantiate1 hb ha 0) hr
      | bvar | fvar _ | sort _ | const _ | lit | app _ _ | lam _ _ | proj _ =>
        simp [piResidual] at hr
  obtain ⟨resSort, hPiOrig, hResSortLE⟩ := hPiLE hInstLE.symm hReflZeta hPiRes
  generalize hRS : resSort = RS at hPiOrig hResSortLE
  cases hResSortLE with
  | @sort _ uOrig _ =>
    have hLenZ := hUnitArgsLen usT (Wta.getAppArgs.map zeta) uOrig (hUsTLen.trans hLpsS.symm) hPiOrig
    rw [List.length_map] at hLenZ
    have hLenWa : Wa.getAppArgs.length = caps.unitParams := by
      rw [← levelEquivExprList_length hWaArgsE, List.length_map]; exact hLenZ
    exact .structUnit hInfKa hRedWa hWaFn hIndF hUnT hResS hLenWa
      ((levelEquivList_length hUsWE).symm.trans (hUsTLen.trans hLpsS.symm))
      hInfKb hRedWb hDEwW hCertsW


end Ix.ConIx.Verify
