module

public import IxCK.ConIx.Fast
public import IxCK.ConIx.Verify.EpochTable
public import IxCK.ConIx.Verify.BVarMask
public import IxCK.ConIx.Verify.NonProofMask
public import IxCK.ConIx.Verify.RenameFVar
public import IxCK.ConIx.Verify.MachineRed
public import IxCK.Kernel.Rules.Inversion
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
  strLitSupported natOpStored natOpResult natLitToConstructor rawNatLit?
  piResidual recFireComparands isProofFast isUnitLikeTy typeSortPW
  natName natZeroName natSuccName stringName punitName)
open Ix.Kernel.Rules (Grade FireSem Annot Infer Red DefEq Certs DefEqList)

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

private theorem u32_eq_of_toNat_eq_fs {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u32_sub_toNat_fs {a b : UInt32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt32.toNat_sub_of_le a b (UInt32.le_iff_toNat_le.mpr h)

private theorem u32_ofNat_toNat_fs {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem u32_add_toNat_fs {a b : UInt32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

private theorem ite_true_fs {α : Sort _} (t e : α) : (if true = true then t else e) = t := rfl
private theorem ite_false_fs {α : Sort _} (t e : α) : (if false = true then t else e) = e := rfl

private theorem u32Max_spec_fs (a b : UInt32) :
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

private theorem u32Max_le_fs {a b c : UInt32} (ha : a.toNat ≤ c.toNat) (hb : b.toNat ≤ c.toNat) :
    (u32Max a b).toNat ≤ c.toNat := by
  rcases (u32Max_spec_fs a b).2.2 with h | h <;> rw [h] <;> assumption

private theorem ite_elim_fs {α : Sort _} {P : α → Prop} {b : Bool} {t e : α}
    (ht : b = true → P t) (he : b = false → P e) : P (if b = true then t else e) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

private theorem ite_not_elim_fs {α : Sort _} {P : α → Prop} {b : Bool} {t e : α}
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

private theorem prod_casesOn_mk_fs {α β γ : Type _} (a : α) (b : β) (k : α → β → γ) :
    Prod.casesOn (motive := fun _ => γ) (a, b) k = k a b := rfl

private theorem prod_fst_mk_fs {α β : Type _} (a : α) (b : β) : (a, b).1 = a := rfl
private theorem prod_snd_mk_fs {α β : Type _} (a : α) (b : β) : (a, b).2 = b := rfl

private theorem isSentinel32_fallback_fs : isSentinel32 fallbackSentinel32 = true := by decide
private theorem isSentinel32_notFound_fs : isSentinel32 notFound32 = true := by decide

private theorem bvarBound_zero_of_exprMaskClosed {a : ConIxArena} (hi : ArenaInv a)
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
  | _, _, _, .natLit _, _, h | _, _, _, .natSucc _ _ _, _, h
  | _, _, _, .natPred _ _ _, _, h | _, _, _, .natOp _ _ _ _ _ _ _, _, h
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

theorem wmInst1_zeta_eq {fuel : Nat} {a : ConIxArena} {wm : WmArea} {body arg epoch : UInt32}
    {Body Arg : Expr .anon} (hi : ArenaInv a)
    (hbody : ExprDenotes a body Body) (harg : ExprDenotes a arg Arg)
    (hns : isSentinel32 (wmInst1 fuel a wm body arg epoch).2.2 = false) :
    zeta (Body.instantiate1 Arg 0) = (zeta Body).instantiate1 (zeta Arg) 0 := by
  unfold wmInst1 at hns
  cases hclB : exprMaskClosed a body with
  | true =>
    have hb0 : Body.bvarBound = 0 := bvarBound_zero_of_exprMaskClosed hi hbody hclB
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
      cases hclA : exprMaskClosed a arg with
      | false =>
        simp only [hclA, Bool.not_false, ↓reduceIte, isSentinel32_fallback_fs] at hns
        exact Bool.noConfusion hns
      | true =>
        exact zeta_instantiate1 (bvarBound_zero_of_exprMaskClosed hi harg hclA) Body 0

theorem wmInst1_zeta_let_eq {fuel : Nat} {a : ConIxArena} {wm : WmArea} {body arg epoch : UInt32}
    {Body Arg : Expr .anon} (hi : ArenaInv a)
    (hbody : ExprDenotes a body Body) (harg : ExprDenotes a arg Arg)
    (hns : isSentinel32 (wmInst1 fuel a wm body arg epoch).2.2 = false) :
    zeta (Body.instantiate1 Arg 0) = (zeta Body).instantiate1Lift (zeta Arg) 0 := by
  unfold wmInst1 at hns
  cases hclB : exprMaskClosed a body with
  | true =>
    have hb0 : Body.bvarBound = 0 := bvarBound_zero_of_exprMaskClosed hi hbody hclB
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
      cases hclA : exprMaskClosed a arg with
      | false =>
        simp only [hclA, Bool.not_false, ↓reduceIte, isSentinel32_fallback_fs] at hns
        exact Bool.noConfusion hns
      | true =>
        have ha0 : Arg.bvarBound = 0 := bvarBound_zero_of_exprMaskClosed hi harg hclA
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
  ⟨hw.arenaInv, hw.wmWF, hw.lvlCacheInv, hw.envSim.toEnvSim, hw.capsSound, hw.readLimLe⟩

theorem WorkerInv.ofWmState_inv {envAt : UInt32 → Env .anon} {w : ConIxWorker} {st : WmState}
    (hw : WorkerInv envAt w) (hext : ArenaExt w.arena st.arena)
    (hst : WmFullStateInv envAt st) (hep : st.curEpoch = w.curEpoch)
    (htl : st.taskLimit = w.taskLimit) (_htc : st.taskCaps = w.taskCaps) :
    WorkerInv envAt (w.ofWmState st) :=
  ⟨hw.epNe0, hst.arenaInv, hst.wmWF, hw.fvarValid, hw.fvarChain,
   hw.fvarEntries.mono hext,
   whnfCacheInv_mono hext hw.fvarValid hw.fvarValid (FVarTableExt.refl _) hw.whnfCoreInv,
   whnfCacheInv_mono hext hw.fvarValid hw.fvarValid (FVarTableExt.refl _) hw.whnfInv,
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
   inferCacheInv_mono hext hw.fvarValid hw.fvarValid (FVarTableExt.refl _) hw.inferInv,
   inferCacheInv_mono hext hw.fvarValid hw.fvarValid (FVarTableExt.refl _) hw.inferIOInv,
   defEqCacheInv_mono hext hw.fvarValid hw.fvarValid (FVarTableExt.refl _) hw.defeqInv,
   lvlLeqCacheInv_mono hext hw.lvlCacheInv,
   hext.env_eq_get ▸ hw.envSim, hext.env_eq_get ▸ hw.capsSound, hw.readLimLe⟩

theorem WorkerInv.withWm {envAt : UInt32 → Env .anon} {w : ConIxWorker} {wm' : WmArea}
    (hw : WorkerInv envAt w) (hwm' : wm'.WellFormed) :
    WorkerInv envAt { w with wm := wm' } :=
  ⟨hw.epNe0, hw.arenaInv, hwm', hw.fvarValid, hw.fvarChain, hw.fvarEntries,
   hw.whnfCoreInv, hw.whnfInv, hw.inferInv, hw.inferIOInv, hw.defeqInv,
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
   inferCacheInv_mono (ArenaExt.refl _) hw.fvarValid hsv' hext hw.inferInv,
   inferCacheInv_mono (ArenaExt.refl _) hw.fvarValid hsv' hext hw.inferIOInv,
   defEqCacheInv_mono (ArenaExt.refl _) hw.fvarValid hsv' hext hw.defeqInv,
   hw.lvlCacheInv, hw.envSim, hw.capsSound, hw.readLimLe⟩

theorem WorkerInv.withMaxReadLim {envAt : UInt32 → Env .anon} {w : ConIxWorker} {lim : UInt32}
    (hw : WorkerInv envAt w) (hle : lim.toNat ≤ w.taskLimit.toNat) :
    WorkerInv envAt { w with maxReadLim := lim } :=
  ⟨hw.epNe0, hw.arenaInv, hw.wmWF, hw.fvarValid, hw.fvarChain, hw.fvarEntries,
   hw.whnfCoreInv, hw.whnfInv, hw.inferInv, hw.inferIOInv, hw.defeqInv,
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
    hi.scrSlot0Zero, hi.scrSlot1Zero, hSz', hi.envWF, fun e he => ?_, fun {e0 _} hE => ?_⟩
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
           ⟨hm.mask, hm.bvb, hm.noFVar, hm.noLP, hm.proofFast⟩⟩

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
    refine ⟨⟨hw1.epNe0, hw1.arenaInv, hw1.wmWF, hw1.fvarValid, hw1.fvarChain, hw1.fvarEntries,
             hw1.whnfCoreInv, hw1.whnfInv, hw1.inferInv, hw1.inferIOInv, hw1.defeqInv,
             hw1.lvlCacheInv, hw1.envSim, henv1.symm ▸ hcs, Nat.zero_le _⟩,
            henv1, had1, rfl, rfl, rfl, fun e E hcond hE => ?_⟩
    rcases hcond with hns | ⟨h1, h2⟩
    · exact hden1 e E hns hE
    · rw [h1, h2] at hnr; exact Bool.noConfusion hnr
  | false =>
    rw [ite_false_fs]
    have hrad := resetActiveDepth_scopeValid hw.fvarValid
    have hextF : FVarTableExt w.fvars w.fvars.resetActiveDepth := ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl⟩
    refine ⟨⟨hw.epNe0, hw.arenaInv, WmArea.reset_wf hw.wmWF, hrad.1, hrad.2,
             ⟨hw.fvarEntries.activeCapLt, fun v h1 h2 => hw.fvarEntries.entries v h1 h2⟩,
             whnfCacheInv_mono (ArenaExt.refl _) hw.fvarValid hrad.1 hextF hw.whnfCoreInv,
             whnfCacheInv_mono (ArenaExt.refl _) hw.fvarValid hrad.1 hextF hw.whnfInv,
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

private theorem wmDelta_envKept_fs (st : WmState) (e : ExprId) (f : Nat) (hwm : st.wm.WellFormed) :
    WmEK_fs st.wm (wmDelta st e f) := by
  unfold wmDelta
  refine ite_elim_fs (P := WmEK_fs st.wm) (fun _ => WmEnvKept.refl _) (fun _ =>
    ite_elim_fs (P := WmEK_fs st.wm) (fun _ => WmEnvKept.refl _) (fun _ =>
    ite_elim_fs (P := WmEK_fs st.wm) (fun _ => WmEnvKept.refl _) (fun _ =>
    ite_elim_fs (P := WmEK_fs st.wm) (fun _ => WmEnvKept.refl _) (fun _ => ?_))))
  have hw1 : (st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 e) + (1 : UInt32))).wm = st.wm := by
    unfold WmState.noteReadLim; split <;> rfl
  refine ite_elim_fs (P := WmEK_fs st.wm) (fun _ => by unfold WmEK_fs; dsimp only; rw [hw1]; exact WmEnvKept.refl _) (fun _ => ?_)
  generalize hst1 : st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 e) + (1 : UInt32)) = st1
  rw [hst1] at hw1
  have hp := pushConstLvlsLoop_spec st1.arena e (st.arena.exprConstLvlCount e)
    (st.arena.exprConstLvlCount e) 0 st1.wm (Nat.zero_add _) (hw1 ▸ hwm)
  rcases hr : pushConstLvlsLoop st1.arena e (st.arena.exprConstLvlCount e)
    (st.arena.exprConstLvlCount e) 0 st1.wm with ⟨wm1, ok⟩
  rw [hr] at hp; dsimp only at hp ⊢
  obtain ⟨_, _, _, _, heS1, heSp1, heC1, _⟩ := hp
  have h1 : WmEnvKept st.wm wm1 :=
    ⟨heSp1.trans (congrArg WmArea.envSp hw1), heC1.trans (congrArg WmArea.envCap hw1),
     fun idx _ => by unfold WmArea.envAt; rw [heS1, hw1]⟩
  refine ite_elim_fs (P := WmEK_fs st.wm) (fun _ => h1) (fun _ => ?_)
  rcases hri : exprInstLevels wm1 st1.wm.lvlSp (UInt32.ofNat (st.arena.exprConstLvlCount e))
    st1.curEpoch f st1.arena (st.arena.env.consts.valAt (st.arena.exprArg0 e)) with ⟨a1, res⟩
  exact h1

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
  change Prod2Post (UnfoldHeadPost envAt w E) (unfoldHeadOnce w e)
  delta unfoldHeadOnce
  extract_lets aBase
  have hu := unwindAppToStackLoop_spec w.arena 1024 w.wm e hw.wmWF hE
  rcases hru : unwindAppToStackLoop w.arena 1024 w.wm e with ⟨wm1, head, ok⟩
  rw [hru] at hu; dsimp only at hu
  delta unfoldHeadOnce.match_5
  obtain ⟨hwm1, haC1, heS1, heSp1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlB1, hlSp1, hlC1, hle1, haK1, hok1⟩ := hu
  have hwmReset : (wm1.setArgSp aBase).WellFormed :=
    WmArea.setArgSp_wf hwm1 (by rw [haC1]; exact hw.wmWF.1)
  have hfail0 : WorkerPostBase envAt w { w with wm := wm1.setArgSp aBase } :=
    ⟨ArenaExt.refl _, hw.withWm hwmReset, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
     rfl, haC1, haK1, hpSp1, hpC1,
     fun idx _ => by dsimp only [WmArea.setArgSp]; rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
     ⟨heSp1, heC1, fun idx _ => by unfold WmArea.envAt; dsimp only [WmArea.setArgSp]; rw [heS1]⟩⟩
  refine ite_elim_fs (P := Prod2Post (UnfoldHeadPost envAt w E)) (fun _ => ⟨hfail0, fun h => absurd rfl h⟩) (fun hcond => ?_)
  extract_lets st0
  have ⟨hokT, hct⟩ : ok = true ∧ isConstTag (w.arena.exprTag head) = true := by
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hcond
    exact ⟨by cases ok <;> simp at h1 ⊢, by cases h : isConstTag (w.arena.exprTag head) <;> simp [h] at h2 ⊢⟩
  obtain ⟨hheadD, hargsD⟩ := hok1 hokT
  obtain ⟨us, hfnEq, _, _⟩ := hheadD.const_inv hct
  have hst0Inv : WmFullStateInv envAt st0 := (hw.withWm hwm1).toWmState_inv
  have hdel := wmDelta_sound (instFuel := 1024) hst0Inv (hfnEq ▸ hheadD) hct
  rcases hrd : wmDelta st0 head 1024 with ⟨st1, body⟩
  rw [hrd] at hdel; dsimp only [st0, ConIxWorker.toWmState] at hdel
  delta unfoldHeadOnce.match_3; rw [prod_casesOn_mk_fs]
  obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haS1, haSp1, haC1', hpSt1', hpFd1', hpMk1', hpSp1', hpC1', hdelOk⟩ := hdel
  have hwmEnvD : WmEnvKept wm1 st1.wm := by
    have h := wmDelta_envKept_fs st0 head 1024 hwm1
    rw [hrd] at h; exact h
  have hwmEnv01 : WmEnvKept w.wm st1.wm :=
    WmEnvKept.trans ⟨heSp1, heC1, fun idx _ => by unfold WmArea.envAt; rw [heS1]⟩ hwmEnvD
  have hw1Inv : WorkerInv envAt (w.ofWmState st1) :=
    hw.ofWmState_inv hext1 hst1 hep1 htl1 htc1
  refine ite_elim_fs (P := Prod2Post (UnfoldHeadPost envAt w E)) (fun hbad => ?_) (fun hbad => ?_)
  · have hwm1R : (st1.wm.setArgSp aBase).WellFormed :=
      WmArea.setArgSp_wf hst1.wmWF (by rw [haC1', haC1]; exact hw.wmWF.1)
    refine ⟨⟨hext1, hw1Inv.withWm hwm1R, FVarSameActive.refl _, rfl, rfl, rfl, hmr1,
             rfl, haC1'.trans haC1,
             fun idx hidx => (by unfold WmArea.argAt; dsimp only [WmArea.setArgSp]; rw [haS1] : (st1.wm.setArgSp aBase).argAt idx = wm1.argAt idx).trans (haK1 idx hidx),
             hpSp1'.trans hpSp1, hpC1'.trans hpC1,
             fun idx _ => by dsimp only [ConIxWorker.ofWmState, WmArea.setArgSp]; rw [hpSt1', hpFd1', hpMk1', hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
             hwmEnv01⟩, fun hne hns => ?_⟩
    rcases (Bool.or_eq_true _ _).mp hbad with h1 | h2
    · exact absurd ((beqU32_eq_true _ _).mp h1) hne
    · exact absurd h2 (by rw [hns]; decide)
  · have ⟨_, hnsB⟩ := Bool.or_eq_false_iff.mp hbad
    obtain ⟨Body, hBodyD, hBodyOrd, hDelRed⟩ := hdelOk hnsB
    have hargs1 : ArgStackDenotes st1.arena st1.wm w.wm.argSp st1.wm.argSp E.getAppArgs := by
      have h0 := (hargsD.mono hext1).agree (by rw [haSp1]; exact Nat.le_refl _) (fun idx _ => by unfold WmArea.argAt; rw [haS1])
      rwa [← haSp1] at h0
    have hrb := rebuildArgsLoop_spec aBase w.curEpoch 1024 st1.arena st1.wm body
      hst1.arenaInv hst1.wmWF hBodyD hargs1
    rcases hrrb : rebuildArgsLoop aBase (w.ofWmState st1).curEpoch 1024 (w.ofWmState st1).arena (w.ofWmState st1).wm body with ⟨a1, wm2, rebuilt⟩
    have hrrb' : rebuildArgsLoop aBase w.curEpoch 1024 st1.arena st1.wm body = (a1, wm2, rebuilt) := by
      simpa only [ConIxWorker.ofWmState] using hrrb
    rw [hrrb'] at hrb; dsimp only at hrb
    delta unfoldHeadOnce.match_1
    obtain ⟨hext2, hi2, hwm2, haS2, haSp2, haC2, heS2, heSp2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, _, _, _, hrbOk⟩ := hrb
    have hwmEnv02 : WmEnvKept w.wm wm2 := hwmEnv01.trans ⟨heSp2, heC2, fun idx _ => by unfold WmArea.envAt; rw [heS2]⟩
    refine ⟨⟨hext1.trans hext2, hw1Inv.withArenaWm hext2 hi2 hwm2, FVarSameActive.refl _,
             rfl, rfl, rfl, hmr1, haSp2, haC2.trans (haC1'.trans haC1),
             fun idx hidx => by
               have h1 : wm2.argAt idx = st1.wm.argAt idx := by unfold WmArea.argAt; rw [haS2]
               have h2 : st1.wm.argAt idx = wm1.argAt idx := by unfold WmArea.argAt; rw [haS1]
               exact h1.trans (h2.trans (haK1 idx hidx)),
             hpSp2.trans (hpSp1'.trans hpSp1), hpC2.trans (hpC1'.trans hpC1),
             fun idx _ => by dsimp only [ConIxWorker.ofWmState]; rw [hpSt2, hpFd2, hpMk2, hpSt1', hpFd1', hpMk1', hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
             hwmEnv02⟩, fun _ hnsR => ?_⟩
    have hOutD := hrbOk hnsR
    have hRedRaw : ∀ lim : UInt32, st1.maxReadLim.toNat ≤ lim.toNat →
        KhmRedLE (envAt lim) w.fvars.nextFVarId.toNat E (Expr.mkAppN Body E.getAppArgs) := fun lim hlim => by
      have h0 := (hDelRed lim w.fvars.nextFVarId.toNat hlim).mkAppN_fn E.getAppArgs
      rwa [← hfnEq, mkAppN_getAppFn_getAppArgs E] at h0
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
  have hFail : ∀ w' : ConIxWorker, WorkerPostBase envAt w2 w' →
      Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te) (w', fallbackSentinel32) :=
    fun w' hpb => ⟨hpb, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  change Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te)
    (inferProjFinish w2 structCid fieldIdx sub te ti fUnw fLvl fBody fInst)
  delta inferProjFinish
  refine ite_elim_fs (P := Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te))
    (fun _ => hFail w2 (WorkerPostBase.refl hw2)) (fun hclBoth => ?_)
  extract_lets pt argBase numParams numLvls structSort gIdx gLvl bIdx rawBody envLen
  have ⟨hclTeN, hclSubN⟩ := Bool.or_eq_false_iff.mp hclBoth
  have hclTe : exprMaskClosed w2.arena te = true := by cases h : exprMaskClosed w2.arena te <;> simp [h] at hclTeN ⊢
  have hclSub : exprMaskClosed w2.arena sub = true := by cases h : exprMaskClosed w2.arena sub <;> simp [h] at hclSubN ⊢
  have hTeBv0 : Te.bvarBound = 0 := bvarBound_zero_of_exprMaskClosed hw2.arenaInv hTe hclTe
  have hSubBv0 : Sub.bvarBound = 0 := bvarBound_zero_of_exprMaskClosed hw2.arenaInv hSub hclSub
  have hu := unwindAppToStackLoop_spec w2.arena fUnw w2.wm te hw2.wmWF hTe
  rcases hru : unwindAppToStackLoop w2.arena fUnw w2.wm te with ⟨wm1, sHead, okU⟩
  rw [hru] at hu; dsimp only at hu
  delta unfoldHeadOnce.match_5
  obtain ⟨hwm1, haC1, heS1, heSp1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlB1, hlSp1, hlC1, hle1, haK1, hokU⟩ := hu
  have hwm1R : (wm1.setArgSp argBase).WellFormed := WmArea.setArgSp_wf hwm1 (by rw [haC1]; exact hw2.wmWF.1)
  have hpb1R : WorkerPostBase envAt w2 { w2 with wm := wm1.setArgSp argBase } :=
    ⟨ArenaExt.refl _, hw2.withWm hwm1R, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
     rfl, haC1, haK1, hpSp1, hpC1, fun idx _ => by dsimp only [WmArea.setArgSp]; rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
     ⟨heSp1, heC1, fun idx _ => by unfold WmArea.envAt; dsimp only [WmArea.setArgSp]; rw [heS1]⟩⟩
  refine ite_not_elim_fs (P := Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te)) (fun _ => hFail _ hpb1R) (fun hokUT => ?_)
  obtain ⟨hsHeadD, hargsD⟩ := hokU hokUT
  extract_lets arity ht lvlBase
  refine ite_elim_fs (P := Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te)) (fun _ => hFail _ hpb1R) (fun hheadCond => ?_)
  have ⟨hc123, hnlEqB⟩ := Bool.or_eq_false_iff.mp hheadCond
  have ⟨hc12, harEqB⟩ := Bool.or_eq_false_iff.mp hc123
  have ⟨hctN, hcidEqB⟩ := Bool.or_eq_false_iff.mp hc12
  have hct : isConstTag (w2.arena.exprTag sHead) = true := by
    change isConstTag ht = true
    cases h : isConstTag ht <;> simp [h] at hctN ⊢
  have hcidEq : w2.arena.exprArg0 sHead = structCid := by
    cases h : (w2.arena.exprArg0 sHead == structCid) with
    | true => exact (beqU32_eq_true _ _).mp h
    | false =>
      have : (w2.arena.exprArg0 sHead != structCid) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) h
      rw [this] at hcidEqB; exact Bool.noConfusion hcidEqB
  have harEq : wm1.argSp - w2.wm.argSp = numParams := by
    cases h : (arity == numParams) with
    | true => exact (beqU32_eq_true _ _).mp h
    | false =>
      have : (arity != numParams) = true := by
        show (!beqU32 _ _) = true; exact congrArg (!·) h
      rw [this] at harEqB; exact Bool.noConfusion harEqB
  have hnlEq : w2.arena.exprConstLvlCount sHead = numLvls.toNat := by
    cases h : Nat.beq (w2.arena.exprConstLvlCount sHead) numLvls.toNat with
    | true => exact Nat.eq_of_beq_eq_true h
    | false => rw [h] at hnlEqB; exact Bool.noConfusion hnlEqB
  obtain ⟨us, hfnEq, hlenUs, husD⟩ := hsHeadD.const_inv hct
  rw [hcidEq] at hfnEq
  have hpl := pushConstLvlsLoop_spec w2.arena sHead numLvls.toNat numLvls.toNat 0 wm1 (Nat.zero_add _) hwm1
  rcases hrpl : pushConstLvlsLoop w2.arena sHead numLvls.toNat numLvls.toNat 0 wm1 with ⟨wm2, okL⟩
  rw [hrpl] at hpl; dsimp only at hpl
  delta pushProjParamsLoop.match_1; rw [prod_casesOn_mk_fs]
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
  have husSlice : WmLvlSliceDenotes w2.arena wm2 lvlBase numLvls us :=
    ⟨hlenUs.trans hnlEq, by have := wm2.lvlSp.toNat_lt; change wm1.lvlSp.toNat + numLvls.toNat < 2 ^ 32; omega, fun j hj => by
      have hj' : j < numLvls.toNat := by rw [← hnlEq, ← hlenUs]; exact hj
      change LvlDenotes w2.arena (wm2.lvlAt (wm1.lvlSp + UInt32.ofNat j)) us[j]; rw [hlAt2 j hj', Nat.zero_add]; exact husD j hj⟩
  -- Retrieve `ProjTable` spec at `w2.taskLimit` (we will also instantiate at arbitrary `lim`)
  have hpt0 := hw2.envSim.projTable hvis htblNe0 htblLt (htiEq ▸ hfLt)
  rw [← htiEq] at hpt0
  obtain ⟨entry0, BodyRaw0, hfindP0, _, hnp0, _, _, hlp0, hguard0, hBodyNL0, hBodyDen0, hBodyInst0⟩ := hpt0
  obtain ⟨gL0, hgLD0, hgSpec0⟩ := hguard0 w2.arena rfl hw2.arenaInv
  -- Guard check (`fireOk`)
  have hFireSpec : ∃ ar1 fireOk,
      (if (!w2.arena.lvlIsAlwaysZero structSort) = true then (w2.arena, true)
       else
         inferProjFinish.match_1 (fun _ => ConIxArena × Bool)
           (lvlInstFromBufGo wm2 lvlBase numLvls w2.curEpoch fLvl w2.arena gLvl)
           fun aG instG => if isSentinel32 instG = true then (aG, false) else (aG, aG.lvlIsAlwaysZero instG)) = (ar1, fireOk) ∧
      ArenaExt w2.arena ar1 ∧ ArenaInv ar1 ∧
      (fireOk = true → w2.arena.lvlIsAlwaysZero structSort = true →
        ∀ φ, Level.eval φ (Level.subst (List.range us.length) us gL0) = 0) := by
    cases haz : w2.arena.lvlIsAlwaysZero structSort with
    | false =>
      exact ⟨w2.arena, true, by rw [Bool.not_false, ite_true_fs], ArenaExt.refl _, hw2.arenaInv, fun _ h => Bool.noConfusion h⟩
    | true =>
      have hli := lvlInstFromBufGo_sound wm2 lvlBase numLvls w2.curEpoch fLvl w2.arena gLvl
        hw2.arenaInv.lvlInv husSlice hgLD0
      have hliE := lvlInstFromBufGo_ext wm2 lvlBase numLvls w2.curEpoch fLvl w2.arena gLvl
        hw2.arenaInv.lvlInv husSlice hgLD0
      rcases hrG : lvlInstFromBufGo wm2 lvlBase numLvls w2.curEpoch fLvl w2.arena gLvl with ⟨aG, instG⟩
      rw [hrG] at hli hliE; dsimp only at hli hliE
      obtain ⟨hextG, hexprG, hlvlInvG⟩ := hliE
      have hiG : ArenaInv aG :=
        arenaInv_of_same_exprCount hw2.arenaInv hextG hlvlInvG (by rw [hexprG]; exact hw2.arenaInv.sizesOk)
          (congrArg ScratchExprSoA.exprCount hexprG)
      cases hsentG : isSentinel32 instG with
      | true =>
        refine ⟨aG, false, ?_, hextG, hiG, fun h => Bool.noConfusion h⟩
        rw [Bool.not_true, ite_false_fs]; delta inferProjFinish.match_1; rw [prod_casesOn_mk_fs, hsentG, ite_true_fs]
      | false =>
        obtain ⟨_, _, _, Lg, hLgD, hLgEq⟩ := hli hsentG
        refine ⟨aG, aG.lvlIsAlwaysZero instG, ?_, hextG, hiG, fun hOk _ φ => ?_⟩
        · rw [Bool.not_true, ite_false_fs]; delta inferProjFinish.match_1; rw [prod_casesOn_mk_fs, hsentG, ite_false_fs]
        · rw [← hLgEq φ]; exact (hlvlInvG.flagsSound hLgD).1 hOk φ
  obtain ⟨ar1, fireOk, hrF, hext1, hi1, hFireOk⟩ := hFireSpec
  rw [hrF]; delta inferProjFinish.match_5; rw [prod_casesOn_mk_fs]
  have hpb1F : WorkerPostBase envAt w2
      { w2 with arena := ar1, wm := (wm2.setLvlSp lvlBase).setArgSp argBase } :=
    ⟨hext1, hw2.withArenaWm hext1 hi1 hwm2R, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
     rfl, haC2.trans haC1, fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setLvlSp, WmArea.setArgSp]; rw [haS2]; exact haK1 idx hidx,
     hpSp2.trans hpSp1, hpC2.trans hpC1,
     fun idx _ => by dsimp only [WmArea.setLvlSp, WmArea.setArgSp]; rw [hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
     ⟨heSp2.trans heSp1, heC2.trans heC1, fun idx _ => by unfold WmArea.envAt; dsimp only [WmArea.setLvlSp, WmArea.setArgSp]; rw [heS2, heS1]⟩⟩
  refine ite_not_elim_fs (P := Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te)) (fun _ => hFail _ hpb1F) (fun hFireT => ?_)
  have hRawBodyD : ExprDenotes ar1 rawBody BodyRaw0 := hBodyDen0 ar1 hext1.env_eq_get hi1
  have husSlice1 : WmLvlSliceDenotes ar1 wm2 lvlBase numLvls us :=
    ⟨husSlice.1, husSlice.2.1, fun j hj => (husSlice.2.2 j hj).mono hext1⟩
  have hInstB := exprInstLevels_sound wm2 lvlBase numLvls w2.curEpoch fBody ar1 rawBody
    hi1 husSlice1 hRawBodyD hBodyNL0
  rcases hrIB : exprInstLevels wm2 lvlBase numLvls w2.curEpoch fBody ar1 rawBody with ⟨ar2, instBody⟩
  rw [hrIB] at hInstB; dsimp only at hInstB
  delta inferProjFinish.match_3; rw [prod_casesOn_mk_fs]
  let wm3 := wm2.setLvlSp lvlBase
  obtain ⟨hext2, hi2, hInstBOk⟩ := hInstB
  have hwm3WF : wm3.WellFormed :=
    WmArea.setLvlSp_wf hwm2 (by rw [hlC2]; exact hwm1.2.2.2.2.2.2.2.2.1)
  have hpb2B : WorkerPostBase envAt w2
      { w2 with arena := ar2, wm := wm3.setArgSp argBase } :=
    ⟨hext1.trans hext2, hw2.withArenaWm (hext1.trans hext2) hi2 hwm2R, FVarSameActive.refl _,
     rfl, rfl, rfl, Nat.le_refl _, rfl, haC2.trans haC1,
     fun idx hidx => by unfold WmArea.argAt; dsimp only [wm3, WmArea.setLvlSp, WmArea.setArgSp]; rw [haS2]; exact haK1 idx hidx,
     hpSp2.trans hpSp1, hpC2.trans hpC1,
     fun idx _ => by dsimp only [wm3, WmArea.setLvlSp, WmArea.setArgSp]; rw [hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
     ⟨heSp2.trans heSp1, heC2.trans heC1, fun idx _ => by unfold WmArea.envAt; dsimp only [wm3, WmArea.setLvlSp, WmArea.setArgSp]; rw [heS2, heS1]⟩⟩
  refine ite_elim_fs (P := Prod2Post (InferProjFinishPost envAt w2 structCid fieldIdx Sub Te)) (fun _ => hFail _ hpb2B) (fun hnsIB => ?_)
  extract_lets envBase
  obtain ⟨InstBody, hInstBodyD, hInstBodyLE⟩ := hInstBOk hnsIB
  -- Push `numParams` params + `sub` onto `wm3.envExprs`
  have hargsLen : Te.getAppArgs.length = numParams.toNat := by
    rw [hargsD.2.2.1, ← u32_sub_toNat_fs hle1, harEq]
  have hpp := pushProjParamsLoop_spec ar2 wm1 w2.wm.argSp (bvarBound_getAppArgs_zero hTeBv0)
    numParams.toNat 0 wm3 [] (by omega) hwm3WF haS2 haSp2 haC2 (hargsD.mono (hext1.trans hext2))
    ⟨rfl, by simp, fun _ hk => by simp at hk⟩ (Nat.zero_le _) rfl
  rw [hargsLen] at hpp
  rcases hrpp : pushProjParamsLoop numParams.toNat numParams.toNat 0 wm3 with ⟨wm4, okP⟩
  rw [hrpp] at hpp; dsimp only [wm3, WmArea.setLvlSp] at hpp
  rw [prod_casesOn_mk_fs]
  obtain ⟨hwm4, haS4, haSp4, haC4, heC4, hpSt4, hpFd4, hpMk4, hpSp4, hpC4, _, _, _, heLe4, heK4, hokP⟩ := hpp
  have hsubZero : wm2.envSp - UInt32.ofNat 0 = wm2.envSp := by simp
  rw [hsubZero] at heLe4 heK4 hokP
  have henvBaseEq : envBase = wm2.envSp := rfl
  cases okP with
  | false =>
    rw [ite_false_fs, prod_casesOn_mk_fs, Bool.not_false, ite_true_fs]
    have hwm4R : ((wm4.setEnvSp envBase).setArgSp argBase).WellFormed :=
      WmArea.setArgSp_wf (WmArea.setEnvSp_wf hwm4 (by rw [heC4, heC2, heC1]; change wm2.envSp.toNat ≤ w2.wm.envCap.toNat; rw [heSp2, heSp1]; exact hw2.wmWF.2.2.1))
        (by dsimp only [WmArea.setEnvSp]; rw [haC4, haC2, haC1]; exact hw2.wmWF.1)
    exact hFail _ ⟨hext1.trans hext2, hw2.withArenaWm (hext1.trans hext2) hi2 hwm4R, FVarSameActive.refl _,
      rfl, rfl, rfl, Nat.le_refl _, rfl, haC4.trans (haC2.trans haC1),
      fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setEnvSp, WmArea.setArgSp]; rw [haS4, haS2]; exact haK1 idx hidx,
      hpSp4.trans (hpSp2.trans hpSp1), hpC4.trans (hpC2.trans hpC1),
      fun idx _ => by dsimp only [WmArea.setEnvSp, WmArea.setArgSp]; rw [hpSt4, hpFd4, hpMk4, hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
      ⟨by change wm2.envSp = w2.wm.envSp; exact heSp2.trans heSp1, heC4.trans (heC2.trans heC1),
       fun idx hidx => by
         have h2 : wm4.envAt idx = wm2.envAt idx := heK4 idx (by rw [heSp2, heSp1]; exact hidx)
         have h3 : wm2.envAt idx = w2.wm.envAt idx := by unfold WmArea.envAt; rw [heS2, heS1]
         exact h2.trans h3⟩⟩
  | true =>
    rw [ite_true_fs]
    obtain ⟨heSp4, hSlice4⟩ := hokP rfl
    have hps := WmArea.pushEnv_spec hwm4 sub
    rcases hrps5 : wm4.pushEnv sub with ⟨wm5, okS⟩
    rw [hrps5] at hps; dsimp only at hps
    rw [prod_casesOn_mk_fs]
    obtain ⟨hwm5, haS5, haSp5, haC5, heC5, hpSt5, hpFd5, hpMk5, hpSp5, hpC5, _, _, _, hf5, ht5⟩ := hps
    cases okS with
    | false =>
      rw [Bool.not_false, ite_true_fs]
      have hwmEq : wm5 = wm4 := hf5 rfl
      subst hwmEq
      have hwm4R : ((wm5.setEnvSp envBase).setArgSp argBase).WellFormed :=
        WmArea.setArgSp_wf (WmArea.setEnvSp_wf hwm4 (by rw [heC4, heC2, heC1]; change wm2.envSp.toNat ≤ w2.wm.envCap.toNat; rw [heSp2, heSp1]; exact hw2.wmWF.2.2.1))
          (by dsimp only [WmArea.setEnvSp]; rw [haC4, haC2, haC1]; exact hw2.wmWF.1)
      exact hFail _ ⟨hext1.trans hext2, hw2.withArenaWm (hext1.trans hext2) hi2 hwm4R, FVarSameActive.refl _,
        rfl, rfl, rfl, Nat.le_refl _, rfl, haC4.trans (haC2.trans haC1),
        fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setEnvSp, WmArea.setArgSp]; rw [haS4, haS2]; exact haK1 idx hidx,
        hpSp4.trans (hpSp2.trans hpSp1), hpC4.trans (hpC2.trans hpC1),
        fun idx _ => by dsimp only [WmArea.setEnvSp, WmArea.setArgSp]; rw [hpSt4, hpFd4, hpMk4, hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
        ⟨by change wm2.envSp = w2.wm.envSp; exact heSp2.trans heSp1, heC4.trans (heC2.trans heC1),
         fun idx hidx => by
           have h2 : wm5.envAt idx = wm2.envAt idx := heK4 idx (by rw [heSp2, heSp1]; exact hidx)
           have h3 : wm2.envAt idx = w2.wm.envAt idx := by unfold WmArea.envAt; rw [heS2, heS1]
           exact h2.trans h3⟩⟩
    | true =>
      rw [Bool.not_true, ite_false_fs]
      obtain ⟨heSp5, htop5, hkeep5⟩ := ht5 rfl
      have hnpAdd : envLen.toNat = numParams.toNat + 1 :=
        u32_add_toNat_fs (by have := wm5.envSp.toNat_lt; show numParams.toNat + 1 < 2 ^ 32; omega)
      have heK5 : ∀ idx : UInt32, idx.toNat < wm2.envSp.toNat → wm5.envAt idx = wm2.envAt idx :=
        fun idx hidx => (hkeep5 idx (by omega)).trans (heK4 idx hidx)
      have hSlice5 : WmEnvSliceDenotes ar2 wm5 envBase envLen (Sub :: Te.getAppArgs.reverse) := by
        rw [henvBaseEq]
        refine ⟨by rw [List.length_cons, List.length_reverse, hargsLen, hnpAdd], by have := wm5.envSp.toNat_lt; omega, fun k hk => ?_⟩
        rw [List.length_cons] at hk
        have hlt32 := wm5.envSp.toNat_lt
        have hnp32 : numParams.toNat < 2 ^ 32 := numParams.toNat_lt
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero]
          have hidxEq : wm2.envSp + envLen - (1 : UInt32) - UInt32.ofNat 0 = wm4.envSp := by
            apply u32_eq_of_toNat_eq_fs
            rw [u32_env_slice_idx_top _ _ (by rw [hnpAdd]; omega) (by rw [hnpAdd]; omega), hnpAdd]
            omega
          rw [hidxEq, htop5]
          exact ⟨hSub.mono (hext1.trans hext2), hSubBv0⟩
        | succ k' =>
          simp only [List.getElem_cons_succ]
          have hk' : k' < Te.getAppArgs.reverse.length := by omega
          have hlenR : Te.getAppArgs.reverse.length = numParams.toNat := by rw [List.length_reverse, hargsLen]
          have hidxEq : wm2.envSp + envLen - (1 : UInt32) - UInt32.ofNat (k' + 1) =
              wm2.envSp + UInt32.ofNat numParams.toNat - (1 : UInt32) - UInt32.ofNat k' := by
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
      have hwm5R : ((wm5.setEnvSp envBase).setArgSp argBase).WellFormed :=
        WmArea.setArgSp_wf (WmArea.setEnvSp_wf hwm5 (by rw [heC5, heC4, heC2, heC1]; change wm2.envSp.toNat ≤ w2.wm.envCap.toNat; rw [heSp2, heSp1]; exact hw2.wmWF.2.2.1))
          (by dsimp only [WmArea.setEnvSp]; rw [haC5, haC4, haC2, haC1]; exact hw2.wmWF.1)
      have hEnvKept5 : WmEnvKept w2.wm ((wm5.setEnvSp envBase).setArgSp argBase) :=
        ⟨by change wm2.envSp = w2.wm.envSp; exact heSp2.trans heSp1,
         heC5.trans (heC4.trans (heC2.trans heC1)),
         fun idx hidx => by
           have h1 : ((wm5.setEnvSp envBase).setArgSp argBase).envAt idx = wm5.envAt idx := rfl
           have h2 : wm5.envAt idx = wm2.envAt idx := heK5 idx (by rw [heSp2, heSp1]; exact hidx)
           have h3 : wm2.envAt idx = w2.wm.envAt idx := by unfold WmArea.envAt; rw [heS2, heS1]
           exact h1.trans (h2.trans h3)⟩
      have hpb5R : ∀ a' : ConIxArena, ArenaExt w2.arena a' → ArenaInv a' →
          WorkerPostBase envAt w2 { w2 with arena := a', wm := (wm5.setEnvSp envBase).setArgSp argBase } :=
        fun a' hextA hiA =>
          ⟨hextA, hw2.withArenaWm hextA hiA hwm5R, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
           rfl, haC5.trans (haC4.trans (haC2.trans haC1)),
           fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setEnvSp, WmArea.setArgSp]; rw [haS5, haS4, haS2]; exact haK1 idx hidx,
           hpSp5.trans (hpSp4.trans (hpSp2.trans hpSp1)), hpC5.trans (hpC4.trans (hpC2.trans hpC1)),
           fun idx _ => by dsimp only [WmArea.setEnvSp, WmArea.setArgSp]; rw [hpSt5, hpFd5, hpMk5, hpSt4, hpFd4, hpMk4, hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
           hEnvKept5⟩
      have hInstE := wmInstEnv_sound wm5 envBase envLen w2.curEpoch fInst ar2 (0 : UInt32) instBody
        hi2 hSlice5 hInstBodyD (by simpa using hfInst)
      rcases hrIE : wmInstEnv wm5 envBase envLen w2.curEpoch fInst ar2 (0 : UInt32) instBody with ⟨ar3, resTy⟩
      rw [hrIE] at hInstE; dsimp only at hInstE
      obtain ⟨hext3, hi3, hResOk⟩ := hInstE
      refine ⟨hpb5R ar3 ((hext1.trans hext2).trans hext3) hi3, fun hnsR => ?_⟩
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
        rw [hBodyInst0 us (by rw [hlenUs, hnlEq, ← hlp0])]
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
      have hInstBodyNoFV : FVarsOrdered (fun _ => False) InstBody :=
        (fVarsOrdered_levelEquiv hInstBodyLE).mp (fVarsOrdered_of_not_hasFvar _ hBodyClosed)
      have hInstBodyNL : NoLetE InstBody := by
        have haux : ∀ {x y : Expr .anon}, LevelEquivExpr x y → NoLetE y := by
          intro x y hle; induction hle with
          | bvar | sort _ | const _ | lit => trivial
          | fvar _ ih | proj _ ih => exact ih
          | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
        exact haux hInstBodyLE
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
      have hvisLim := isVisibleAt_of_declLimit_succ_le hvis (Nat.le_trans hlimRec hlim)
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
        rw [← hgEq us (hlenUs.trans hnlEq) φ]
        exact hFireOk hFireT haz φ
      refine ⟨us, entry, hRcFn, hfindP, by rw [hRcArgs, List.length_map, hargsLen, hnp],
              by rw [hlenUs, hnlEq, hlp], hFireSem, ?_⟩
      unfold ProjEntry.typeAt
      rw [hRcArgs, ← hBodyInst us (by rw [hlenUs, hnlEq, ← hlp]),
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
      exact levelEquivExpr_instantiateList hReflList 0 hInstBodyLE

/-! ## 5. 17-Way Mutual Soundness of `ConIx.Fast` (`whnfKhm`, `inferKhm`, `defEqKhm`, …) -/

/-! ### 5.1 `Nat.brecOn` Equation Splitting, `invCanonShift`, Postconditions, & `FastMutualIH` -/

private theorem pprod_fst_mk_fs {α β : Sort _} (a : α) (b : β) : (PProd.mk a b).1 = a := rfl
private theorem pprod_snd_mk_fs {α β : Sort _} (a : α) (b : β) : (PProd.mk a b).2 = b := rfl
private theorem nat_casesOn_zero_fs {motive : Nat → Sort _} (z : motive 0) (s : ∀ n, motive (n + 1)) :
    Nat.casesOn (motive := motive) 0 z s = z := rfl

private theorem brec_zero_gen_fs {motive : Nat → Sort _}
    (F : (n : Nat) → Nat.below (motive := motive) n → motive n) :
    @Nat.brecOn motive 0 F = F 0 PUnit.unit := rfl

private theorem brec_succ_gen_fs {motive : Nat → Sort _}
    (F : (n : Nat) → Nat.below (motive := motive) n → motive n) (n : Nat) :
    ∃ rest,
      @Nat.brecOn motive (n + 1) F =
        F (n + 1) ⟨@Nat.brecOn motive n F, rest⟩ :=
  ⟨_, rfl⟩

private theorem pprod4_inj_fs {T1 T2 T3 T4 R : Sort _}
    {a1 b1 : T1} {a2 b2 : T2} {a3 b3 : T3} {a4 b4 : T4} {r1 r2 : R}
    (h : (⟨a1, ⟨a2, ⟨a3, ⟨a4, r1⟩⟩⟩⟩ : PProd T1 (PProd T2 (PProd T3 (PProd T4 R)))) =
         ⟨b1, ⟨b2, ⟨b3, ⟨b4, r2⟩⟩⟩⟩) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ r1 = r2 := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem pprod4_eta_fs {T1 T2 T3 T4 R : Sort _}
    (p : PProd T1 (PProd T2 (PProd T3 (PProd T4 R))))
    {r' : R} (hr : p.2.2.2.2 = r') :
    p = ⟨p.1, ⟨p.2.1, ⟨p.2.2.1, ⟨p.2.2.2.1, r'⟩⟩⟩⟩ := by
  rcases p with ⟨a1, a2, a3, a4, r⟩
  cases hr
  rfl

private abbrev FastBrecM : Nat → Type := fun _ =>
  PProd (Bool → ConIxWorker → ExprId → ConIxWorker × ExprId)
  (PProd (Bool → ConIxWorker → ExprId → UInt32 → UInt32 → ConIxWorker × ExprId)
  (PProd (ConIxWorker → UInt32 → UInt32 → Nat → Nat → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (Bool → ConIxWorker → ExprId → ConIxWorker × ExprId)
  (PProd (Bool → ConIxWorker → ExprId → ConIxWorker × ExprId)
  (PProd (Bool → ConIxWorker → ExprId → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ConIxWorker × ExprId)
  (PProd (ConIxWorker → ExprId → ConIxWorker × LevelId)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ConIxWorker × Bool)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → UInt32 → UInt32 → UInt32 → UInt32 → Nat → Nat → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × ExprId × ExprId × Bool)
   (ConIxWorker → ExprId → UInt32 → UInt32 → UInt32 → ExprId → ConIxWorker × UInt32))))))))))))))))

private noncomputable abbrev fastBrecF :
    (n : Nat) → Nat.below (motive := FastBrecM) n → FastBrecM n := fun n x =>
  ⟨whnfKhm._f n x, ⟨whnfResumeLoop._f n x, ⟨checkArgSlicesDefEq._f n x,
    ⟨defEqKhm._f n x, ⟨defEqCoreKhm._f n x, ⟨defEqStuckKhm._f n x,
    ⟨tryFunEtaKhm._f n x, ⟨inferKhm._f n x, ⟨inferCoreKhm._f n x,
    ⟨inferSpineWalkKhm._f n x, ⟨ensureSortKhm._f n x, ⟨tryProofIrrelOrUnitKhm._f n x,
    ⟨isProofSlowKhm._f n x, ⟨trySameConstSpineKhm._f n x,
    ⟨defEqConstSpineMaskedLoop._f n x, ⟨defEqLazyDeltaKhm._f n x,
    checkTelescopeCertsKhm._f n x⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem fastBrecTuple_eq (fuel : Nat) :
    @Nat.brecOn FastBrecM fuel fastBrecF =
      ⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
        ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
        ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
        ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
        ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
        ⟨defEqConstSpineMaskedLoop fuel, ⟨defEqLazyDeltaKhm fuel,
        fun w ty ab ac k lo => checkTelescopeCertsKhm fuel w ty ab ac k lo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ := by
  have h := pprod4_eta_fs (@Nat.brecOn FastBrecM fuel fastBrecF)
    (pprod4_eta_fs _ (pprod4_eta_fs _ (pprod4_eta_fs _ rfl)))
  delta whnfKhm whnfResumeLoop checkArgSlicesDefEq defEqKhm defEqCoreKhm defEqStuckKhm
        tryFunEtaKhm inferKhm inferCoreKhm inferSpineWalkKhm ensureSortKhm
        tryProofIrrelOrUnitKhm isProofSlowKhm trySameConstSpineKhm
        defEqConstSpineMaskedLoop defEqLazyDeltaKhm checkTelescopeCertsKhm
  exact h

private theorem unfold_brec_step_fs {M : Nat → Type} {R : Type} {P : R → Prop}
    (f : (m : Nat) → Nat.below (motive := M) m → R)
    {fuel : Nat} {b : Nat.below (motive := M) (fuel + 1)}
    (h : ∀ (m : Nat) (bm : Nat.below (motive := M) m),
      m = fuel + 1 → HEq bm b → P (f m bm)) :
    P (f (fuel + 1) b) :=
  h (fuel + 1) b rfl HEq.rfl

private theorem whnfKhm_match3_elim_fs {M : Nat → Type} {R : Type} {P : R → Prop}
    (m : Nat) {b : Nat.below (motive := M) m}
    {z : Unit → Nat.below (motive := M) 0 → R}
    {s : ∀ k, Nat.below (motive := M) k.succ → R}
    (h : ∀ n (b' : Nat.below (motive := M) (n + 1)), m = n + 1 → HEq b' b → P (s n b'))
    (hz : m ≠ 0) :
    P (whnfKhm.match_3 (fun k => Nat.below (motive := M) k → R) m z s b) := by
  cases m with
  | zero => exact absurd rfl hz
  | succ n => exact h n b rfl HEq.rfl

private theorem fastBrec_all_zero :
    (whnfKhm 0 = whnfKhm._f 0 PUnit.unit) ∧
    (whnfResumeLoop 0 = whnfResumeLoop._f 0 PUnit.unit) ∧
    (checkArgSlicesDefEq 0 = checkArgSlicesDefEq._f 0 PUnit.unit) ∧
    (defEqKhm 0 = defEqKhm._f 0 PUnit.unit) ∧
    (defEqCoreKhm 0 = defEqCoreKhm._f 0 PUnit.unit) ∧
    (defEqStuckKhm 0 = defEqStuckKhm._f 0 PUnit.unit) ∧
    (tryFunEtaKhm 0 = tryFunEtaKhm._f 0 PUnit.unit) ∧
    (inferKhm 0 = inferKhm._f 0 PUnit.unit) ∧
    (inferCoreKhm 0 = inferCoreKhm._f 0 PUnit.unit) ∧
    (inferSpineWalkKhm 0 = inferSpineWalkKhm._f 0 PUnit.unit) ∧
    (ensureSortKhm 0 = ensureSortKhm._f 0 PUnit.unit) ∧
    (tryProofIrrelOrUnitKhm 0 = tryProofIrrelOrUnitKhm._f 0 PUnit.unit) ∧
    (isProofSlowKhm 0 = isProofSlowKhm._f 0 PUnit.unit) ∧
    (trySameConstSpineKhm 0 = trySameConstSpineKhm._f 0 PUnit.unit) ∧
    (defEqConstSpineMaskedLoop 0 = defEqConstSpineMaskedLoop._f 0 PUnit.unit) ∧
    (defEqLazyDeltaKhm 0 = defEqLazyDeltaKhm._f 0 PUnit.unit) ∧
    ((fun w ty ab ac k lo => checkTelescopeCertsKhm 0 w ty ab ac k lo) =
      checkTelescopeCertsKhm._f 0 PUnit.unit) := by
  have h1 := brec_zero_gen_fs (motive := FastBrecM) fastBrecF
  rw [fastBrecTuple_eq 0] at h1
  have h1' := pprod4_inj_fs h1
  have h2' := pprod4_inj_fs h1'.2.2.2.2
  have h3' := pprod4_inj_fs h2'.2.2.2.2
  have h4' := pprod4_inj_fs h3'.2.2.2.2
  exact ⟨h1'.1, h1'.2.1, h1'.2.2.1, h1'.2.2.2.1,
         h2'.1, h2'.2.1, h2'.2.2.1, h2'.2.2.2.1,
         h3'.1, h3'.2.1, h3'.2.2.1, h3'.2.2.2.1,
         h4'.1, h4'.2.1, h4'.2.2.1, h4'.2.2.2.1, h4'.2.2.2.2⟩

private theorem fastBrec_all_eqs (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecM) fuel,
      let prev : Nat.below (motive := FastBrecM) (fuel + 1) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, ⟨defEqLazyDeltaKhm fuel,
          fun w ty ab ac k lo => checkTelescopeCertsKhm fuel w ty ab ac k lo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      (whnfKhm (fuel + 1) = whnfKhm._f (fuel + 1) prev) ∧
      (whnfResumeLoop (fuel + 1) = whnfResumeLoop._f (fuel + 1) prev) ∧
      (checkArgSlicesDefEq (fuel + 1) = checkArgSlicesDefEq._f (fuel + 1) prev) ∧
      (defEqKhm (fuel + 1) = defEqKhm._f (fuel + 1) prev) ∧
      (defEqCoreKhm (fuel + 1) = defEqCoreKhm._f (fuel + 1) prev) ∧
      (defEqStuckKhm (fuel + 1) = defEqStuckKhm._f (fuel + 1) prev) ∧
      (tryFunEtaKhm (fuel + 1) = tryFunEtaKhm._f (fuel + 1) prev) ∧
      (inferKhm (fuel + 1) = inferKhm._f (fuel + 1) prev) ∧
      (inferCoreKhm (fuel + 1) = inferCoreKhm._f (fuel + 1) prev) ∧
      (inferSpineWalkKhm (fuel + 1) = inferSpineWalkKhm._f (fuel + 1) prev) ∧
      (ensureSortKhm (fuel + 1) = ensureSortKhm._f (fuel + 1) prev) ∧
      (tryProofIrrelOrUnitKhm (fuel + 1) = tryProofIrrelOrUnitKhm._f (fuel + 1) prev) ∧
      (isProofSlowKhm (fuel + 1) = isProofSlowKhm._f (fuel + 1) prev) ∧
      (trySameConstSpineKhm (fuel + 1) = trySameConstSpineKhm._f (fuel + 1) prev) ∧
      (defEqConstSpineMaskedLoop (fuel + 1) = defEqConstSpineMaskedLoop._f (fuel + 1) prev) ∧
      (defEqLazyDeltaKhm (fuel + 1) = defEqLazyDeltaKhm._f (fuel + 1) prev) ∧
      ((fun w ty ab ac k lo => checkTelescopeCertsKhm (fuel + 1) w ty ab ac k lo) =
        checkTelescopeCertsKhm._f (fuel + 1) prev) := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_fs (motive := FastBrecM) fastBrecF fuel
  rw [fastBrecTuple_eq (fuel + 1), fastBrecTuple_eq fuel] at h1
  have h1' := pprod4_inj_fs h1
  have h2' := pprod4_inj_fs h1'.2.2.2.2
  have h3' := pprod4_inj_fs h2'.2.2.2.2
  have h4' := pprod4_inj_fs h3'.2.2.2.2
  exact ⟨rest, h1'.1, h1'.2.1, h1'.2.2.1, h1'.2.2.2.1,
               h2'.1, h2'.2.1, h2'.2.2.1, h2'.2.2.2.1,
               h3'.1, h3'.2.1, h3'.2.2.1, h3'.2.2.2.1,
               h4'.1, h4'.2.1, h4'.2.2.1, h4'.2.2.2.1, h4'.2.2.2.2⟩

/-- Inverse canonical shift mapping canonical depths `[0, activeDepth)` back to raw `fvarId`s `< nextFVarId`. -/
private def invCanonShift (t : ScopedFVarTable) (k : Nat) : Nat :=
  if k < t.activeDepth.toNat then (t.activeStack[k]!).toNat
  else (k - t.activeDepth.toNat) + t.nextFVarId.toNat

private theorem invCanonShift_partialShift {t : ScopedFVarTable} {ep : UInt32}
    (hsv : t.ScopeValid ep) :
    PartialShift (· < t.activeDepth.toNat) (invCanonShift t) t.activeDepth.toNat t.nextFVarId.toNat where
  domLt := fun _ hk => hk
  below := fun k hk => by
    unfold invCanonShift; simp only [hk, ↓reduceIte]
    exact (hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2
  above := fun k hk => by
    unfold invCanonShift; simp only [show ¬ (k < t.activeDepth.toNat) by omega, ↓reduceIte]

private theorem renFV_comp_fs (ρ₁ ρ₂ : Nat → Nat) :
    ∀ e : Expr .anon, (e.renFV ρ₂).renFV ρ₁ = e.renFV (fun i => ρ₁ (ρ₂ i))
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ ty => by simp only [Expr.renFV, renFV_comp_fs ρ₁ ρ₂ ty]
  | .app f a => by simp only [Expr.renFV, renFV_comp_fs ρ₁ ρ₂ f, renFV_comp_fs ρ₁ ρ₂ a]
  | .lam ty b _ => by simp only [Expr.renFV, renFV_comp_fs ρ₁ ρ₂ ty, renFV_comp_fs ρ₁ ρ₂ b]
  | .forallE ty b _ => by simp only [Expr.renFV, renFV_comp_fs ρ₁ ρ₂ ty, renFV_comp_fs ρ₁ ρ₂ b]
  | .letE ty v b _ => by
    simp only [Expr.renFV, renFV_comp_fs ρ₁ ρ₂ ty, renFV_comp_fs ρ₁ ρ₂ v, renFV_comp_fs ρ₁ ρ₂ b]
  | .proj _ _ s => by simp only [Expr.renFV, renFV_comp_fs ρ₁ ρ₂ s]

private theorem renFV_invCanonShift_renCanon {t : ScopedFVarTable} {ep : UInt32}
    (hsv : t.ScopeValid ep) (hac : ActiveChainExact t) {E : Expr .anon} (hE : ActiveExpr t E) :
    (renCanon t E).renFV (invCanonShift t) = zeta E := by
  unfold renCanon; rw [renFVarExpr_eq_renFV, renFV_comp_fs]
  conv => rhs; rw [← Expr.renFV_of_id (ρ := id) (fun _ => rfl) (zeta E)]
  refine renFV_congr_occ (fun v hv => ?_)
  rcases fVarsOrdered_to_fVarsIn (fVarsOrdered_zeta hE) v hv with ⟨m, hm, rfl⟩
  dsimp only [id, invCanonShift]
  rw [canonDepth_active hsv hac m hm]
  simp only [hm, ↓reduceIte]

private theorem khmInfer_from_canon {env : Env .anon} (hsc : StoreClosed env)
    {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) (hac : ActiveChainExact t)
    {g : Grade} {E T : Expr .anon} (hE : ActiveExpr t E)
    (hInf : KhmInfer env g t.activeDepth.toNat (renCanon t E) T) :
    KhmInfer env g t.nextFVarId.toNat (zeta E) (T.renFV (invCanonShift t)) := by
  have h1 := khmInfer_renFV_shift (EnvExt.refl _) hsc hInf (invCanonShift_partialShift hsv)
    (activeExpr_renCanon_ordered hsv hac hE)
  rwa [renFV_invCanonShift_renCanon hsv hac hE] at h1

private theorem khmDefEq_from_canon {env : Env .anon} (hsc : StoreClosed env)
    {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) (hac : ActiveChainExact t)
    {A B : Expr .anon} (hA : ActiveExpr t A) (hB : ActiveExpr t B)
    (hDE : KhmDefEq env t.activeDepth.toNat (renCanon t A) (renCanon t B)) :
    KhmDefEq env t.nextFVarId.toNat (zeta A) (zeta B) := by
  have h1 := khmDefEq_renFV_shift (EnvExt.refl _) hsc hDE (invCanonShift_partialShift hsv)
    (activeExpr_renCanon_ordered hsv hac hA) (activeExpr_renCanon_ordered hsv hac hB)
  rwa [renFV_invCanonShift_renCanon hsv hac hA, renFV_invCanonShift_renCanon hsv hac hB] at h1

private theorem khmDefEq_from_canon_left {env : Env .anon} (hsc : StoreClosed env)
    {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) (hac : ActiveChainExact t)
    {T B : Expr .anon} (hT : FVarsOrdered (· < t.activeDepth.toNat) T) (hB : ActiveExpr t B)
    (hDE : KhmDefEq env t.activeDepth.toNat T (renCanon t B)) :
    KhmDefEq env t.nextFVarId.toNat (T.renFV (invCanonShift t)) (zeta B) := by
  have h1 := khmDefEq_renFV_shift (EnvExt.refl _) hsc hDE (invCanonShift_partialShift hsv)
    hT (activeExpr_renCanon_ordered hsv hac hB)
  rwa [renFV_invCanonShift_renCanon hsv hac hB] at h1

private theorem khmCerts_from_canon {env : Env .anon} (hsc : StoreClosed env)
    {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) (hac : ActiveChainExact t)
    {lic : Bool} {Ty : Expr .anon} {args : List (Expr .anon)}
    (hTy : ActiveExpr t Ty) (hArgs : ∀ a ∈ args, ActiveExpr t a)
    (hC : KhmCerts env t.activeDepth.toNat lic (renCanon t Ty) (args.map (renCanon t))) :
    KhmCerts env t.nextFVarId.toNat lic (zeta Ty) (args.map zeta) := by
  have h1 := khmCerts_renFV_shift (EnvExt.refl _) hsc hC (invCanonShift_partialShift hsv)
    (activeExpr_renCanon_ordered hsv hac hTy)
    (fun a ha => by rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩; exact activeExpr_renCanon_ordered hsv hac (hArgs x hx))
  rw [renFV_invCanonShift_renCanon hsv hac hTy, List.map_map] at h1
  have hmap : args.map (Expr.renFV (invCanonShift t) ∘ renCanon t) = args.map zeta :=
    List.map_congr_left (fun a ha => renFV_invCanonShift_renCanon hsv hac (hArgs a ha))
  rwa [hmap] at h1

private theorem khmDefEqList_from_canon {env : Env .anon} (hsc : StoreClosed env)
    {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) (hac : ActiveChainExact t)
    {as bs : List (Expr .anon)}
    (has : ∀ a ∈ as, ActiveExpr t a) (hbs : ∀ b ∈ bs, ActiveExpr t b)
    (hL : KhmDefEqList env t.activeDepth.toNat (as.map (renCanon t)) (bs.map (renCanon t))) :
    KhmDefEqList env t.nextFVarId.toNat (as.map zeta) (bs.map zeta) := by
  have h1 := khmDefEqList_renFV_shift (EnvExt.refl _) hsc hL (invCanonShift_partialShift hsv)
    (fun a ha => by rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩; exact activeExpr_renCanon_ordered hsv hac (has x hx))
    (fun b hb => by rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩; exact activeExpr_renCanon_ordered hsv hac (hbs x hx))
  rw [List.map_map, List.map_map] at h1
  have hma : as.map (Expr.renFV (invCanonShift t) ∘ renCanon t) = as.map zeta :=
    List.map_congr_left (fun a ha => renFV_invCanonShift_renCanon hsv hac (has a ha))
  have hmb : bs.map (Expr.renFV (invCanonShift t) ∘ renCanon t) = bs.map zeta :=
    List.map_congr_left (fun b hb => renFV_invCanonShift_renCanon hsv hac (hbs b hb))
  rwa [hma, hmb] at h1

private theorem WorkerPostBase.activeExpr_iff {envAt : UInt32 → Env .anon} {w w' : ConIxWorker}
    (h : WorkerPostBase envAt w w') (E : Expr .anon) :
    ActiveExpr w'.fvars E ↔ ActiveExpr w.fvars E :=
  h.fvarSame.activeExpr_iff E

private theorem WorkerPostBase.renCanon_eq {envAt : UInt32 → Env .anon} {w w' : ConIxWorker}
    (hw : WorkerInv envAt w) (h : WorkerPostBase envAt w w') {E : Expr .anon}
    (hE : ActiveExpr w.fvars E) :
    renCanon w'.fvars E = renCanon w.fvars E :=
  renCanon_sameActive hw.fvarValid (h.epEq ▸ h.inv'.fvarValid) h.fvarSame hE

private theorem WorkerPostBase.activeDepth_eq {envAt : UInt32 → Env .anon} {w w' : ConIxWorker}
    (h : WorkerPostBase envAt w w') : w'.fvars.activeDepth = w.fvars.activeDepth :=
  h.fvarSame.activeDepth_eq

private theorem WorkerInv.ofWmLvlState_post {envAt : UInt32 → Env .anon} {w : ConIxWorker} {st : WmState}
    (hw : WorkerInv envAt w) (hext : ArenaExt w.arena st.arena)
    (hexpr : st.arena.scratchExprs = w.arena.scratchExprs)
    (hwm : st.wm = w.wm) (hep : st.curEpoch = w.curEpoch)
    (htl : st.taskLimit = w.taskLimit) (htc : st.taskCaps = w.taskCaps)
    (hmr : st.maxReadLim = w.maxReadLim) (hlvl : WmLvlStateInv st) :
    WorkerPostBase envAt w (w.ofWmState st) := by
  have hi' := arenaInv_of_same_exprCount hw.arenaInv hext hlvl.1
    (by rw [hexpr]; exact hw.arenaInv.sizesOk) (by rw [hexpr])
  have hst' : WmFullStateInv envAt st :=
    ⟨hi', hwm ▸ hw.wmWF, hlvl.2, hext.env_eq_get ▸ hw.envSim.toEnvSim,
     htl ▸ htc ▸ hext.env_eq_get ▸ hw.capsSound, hmr ▸ htl ▸ hw.readLimLe⟩
  refine ⟨hext, hw.ofWmState_inv hext hst' hep htl htc, FVarSameActive.refl _, rfl, rfl, rfl,
          by dsimp only [ConIxWorker.ofWmState]; rw [hmr]; exact Nat.le_refl _,
          by dsimp only [ConIxWorker.ofWmState]; rw [hwm],
          by dsimp only [ConIxWorker.ofWmState]; rw [hwm],
          fun _ _ => by dsimp only [ConIxWorker.ofWmState]; rw [hwm],
          by dsimp only [ConIxWorker.ofWmState]; rw [hwm],
          by dsimp only [ConIxWorker.ofWmState]; rw [hwm],
          fun _ _ => by dsimp only [ConIxWorker.ofWmState]; rw [hwm]; exact ⟨rfl, rfl, rfl⟩,
          by dsimp only [ConIxWorker.ofWmState]; rw [hwm]; exact WmEnvKept.refl _⟩

private theorem WorkerInv.toWmLvlState_inv {envAt : UInt32 → Env .anon} {w : ConIxWorker}
    (hw : WorkerInv envAt w) : WmLvlStateInv w.toWmState :=
  ⟨hw.arenaInv.lvlInv, hw.lvlCacheInv⟩

/-- Postcondition of `whnfKhm`. -/
private def WhnfKhmPost (envAt : UInt32 → Env .anon) (w : ConIxWorker) (E : Expr .anon)
    (res : ConIxWorker × ExprId) : Prop :=
  let (w', out) := res
  WorkerPostBase envAt w w' ∧
  (isSentinel32 out = false →
    ∃ Out : Expr .anon,
      ExprDenotes w'.arena out Out ∧
      FVarsSub Out E ∧ FVarsSelfOrdered Out ∧ ActiveExpr w'.fvars Out ∧
      ∀ (lim caps : UInt32),
        w'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars E) (renCanon w'.fvars Out))

/-- Postcondition of `whnfResumeLoop`. -/
private def WhnfResumePost (envAt : UInt32 → Env .anon) (w : ConIxWorker)
    (rootArgBase projBase : UInt32) (Target : Expr .anon)
    (res : ConIxWorker × ExprId) : Prop :=
  let (w', out) := res
  ArenaExt w.arena w'.arena ∧
  WorkerInv envAt w' ∧
  FVarSameActive w.fvars w'.fvars ∧
  w'.curEpoch = w.curEpoch ∧ w'.taskLimit = w.taskLimit ∧ w'.taskCaps = w.taskCaps ∧
  w.maxReadLim.toNat ≤ w'.maxReadLim.toNat ∧
  w'.wm.argCap = w.wm.argCap ∧
  w'.wm.projCap = w.wm.projCap ∧
  (∀ idx : UInt32, idx.toNat < rootArgBase.toNat → w'.wm.argAt idx = w.wm.argAt idx) ∧
  (∀ idx : Nat, idx < projBase.toNat →
    w'.wm.projStruct.getD idx 0 = w.wm.projStruct.getD idx 0 ∧
    w'.wm.projField.getD idx 0 = w.wm.projField.getD idx 0 ∧
    w'.wm.projArgMark.getD idx 0 = w.wm.projArgMark.getD idx 0) ∧
  WmEnvKept w.wm w'.wm ∧
  (isSentinel32 out = false →
    w'.wm.argSp = rootArgBase ∧ w'.wm.projSp = projBase ∧
    ∃ Out : Expr .anon,
      ExprDenotes w'.arena out Out ∧
      FVarsSub Out Target ∧ FVarsSelfOrdered Out ∧ ActiveExpr w'.fvars Out ∧
      ∀ (lim caps : UInt32),
        w'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars Target) (renCanon w'.fvars Out))

/-- Postcondition of `checkArgSlicesDefEq` and `defEqConstSpineMaskedLoop`. -/
private def DefEqSlicePost (envAt : UInt32 → Env .anon) (w : ConIxWorker)
    (xs ys : List (Expr .anon)) (i : Nat) (res : ConIxWorker × UInt32) : Prop :=
  let (w', ok) := res
  WorkerPostBase envAt w w' ∧
  (ok = acceptVerdict32 →
    ∀ (lim caps : UInt32),
      w'.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w.taskCaps caps = true →
      CapsSound w.arena.env envAt lim caps →
      KhmDefEqList (envAt lim) w'.fvars.activeDepth.toNat
        ((xs.drop i).map (renCanon w'.fvars))
        ((ys.drop i).map (renCanon w'.fvars)))

/-- Shared postcondition of `defEqKhm`, `defEqCoreKhm`, `defEqStuckKhm`, `tryFunEtaKhm`,
`tryProofIrrelOrUnitKhm`, and `trySameConstSpineKhm`. -/
private def DefEqKhmPost (envAt : UInt32 → Env .anon) (w : ConIxWorker) (A B : Expr .anon)
    (res : ConIxWorker × UInt32) : Prop :=
  let (w', ok) := res
  WorkerPostBase envAt w w' ∧
  (ok = acceptVerdict32 →
    ∀ (lim caps : UInt32),
      w'.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w.taskCaps caps = true →
      CapsSound w.arena.env envAt lim caps →
      KhmDefEq (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars A) (renCanon w'.fvars B))

/-- Shared postcondition of `inferKhm` and `inferCoreKhm`. -/
private def InferKhmPost (envAt : UInt32 → Env .anon) (isIO : Bool) (w : ConIxWorker) (E : Expr .anon)
    (res : ConIxWorker × ExprId) : Prop :=
  let (w', tyOut) := res
  WorkerPostBase envAt w w' ∧
  (isSentinel32 tyOut = false →
    ∃ T : Expr .anon,
      ExprDenotes w'.arena tyOut T ∧
      FVarsSub T E ∧ FVarsSelfOrdered T ∧ ActiveExpr w'.fvars T ∧
      ∀ (lim caps : UInt32),
        w'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmInferLE_C (envAt lim) (if isIO then .io else .full) w'.fvars.activeDepth.toNat
          (renCanon w'.fvars E) (renCanon w'.fvars T))

/-- Postcondition of `inferSpineWalkKhm` (restores `envSp := envBase` and `argSp := argBase`). -/
private def InferSpinePost (envAt : UInt32 → Env .anon) (isIO : Bool) (w : ConIxWorker)
    (argBase envBase : UInt32) (Target : Expr .anon)
    (res : ConIxWorker × ExprId) : Prop :=
  let (w', tyOut) := res
  ArenaExt w.arena w'.arena ∧
  WorkerInv envAt w' ∧
  FVarSameActive w.fvars w'.fvars ∧
  w'.curEpoch = w.curEpoch ∧ w'.taskLimit = w.taskLimit ∧ w'.taskCaps = w.taskCaps ∧
  w.maxReadLim.toNat ≤ w'.maxReadLim.toNat ∧
  w'.wm.argSp = argBase ∧ w'.wm.argCap = w.wm.argCap ∧
  (∀ idx : UInt32, idx.toNat < argBase.toNat → w'.wm.argAt idx = w.wm.argAt idx) ∧
  w'.wm.projSp = w.wm.projSp ∧ w'.wm.projCap = w.wm.projCap ∧
  (∀ idx : Nat, idx < w.wm.projSp.toNat →
    w'.wm.projStruct.getD idx 0 = w.wm.projStruct.getD idx 0 ∧
    w'.wm.projField.getD idx 0 = w.wm.projField.getD idx 0 ∧
    w'.wm.projArgMark.getD idx 0 = w.wm.projArgMark.getD idx 0) ∧
  w'.wm.envSp = envBase ∧ w'.wm.envCap = w.wm.envCap ∧
  (∀ idx : UInt32, idx.toNat < envBase.toNat → w'.wm.envAt idx = w.wm.envAt idx) ∧
  (isSentinel32 tyOut = false →
    ∃ T : Expr .anon,
      ExprDenotes w'.arena tyOut T ∧
      FVarsSub T Target ∧ FVarsSelfOrdered T ∧ ActiveExpr w'.fvars T ∧
      ∀ (lim caps : UInt32),
        w'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmInferLE_C (envAt lim) (if isIO then .io else .full) w'.fvars.activeDepth.toNat
          (renCanon w'.fvars Target) (renCanon w'.fvars T))

/-- Postcondition of `ensureSortKhm`. -/
private def EnsureSortPost (envAt : UInt32 → Env .anon) (w : ConIxWorker) (Ty : Expr .anon)
    (res : ConIxWorker × LevelId) : Prop :=
  let (w', uLvl) := res
  WorkerPostBase envAt w w' ∧
  (isSentinel32 uLvl = false →
    ∃ U : Level,
      LvlDenotes w'.arena uLvl U ∧
      ∀ (lim caps : UInt32),
        w'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars Ty) (.sort U))

/-- Postcondition of `isProofSlowKhm`. -/
private def IsProofSlowPost (envAt : UInt32 → Env .anon) (w : ConIxWorker) (E : Expr .anon)
    (res : ConIxWorker × Bool) : Prop :=
  let (w', ok) := res
  WorkerPostBase envAt w w' ∧
  (ok = true →
    ∀ (lim caps : UInt32),
      w'.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w.taskCaps caps = true →
      CapsSound w.arena.env envAt lim caps →
      ∃ Ta Tta : Expr .anon, ∃ U : Level,
        KhmInfer (envAt lim) .io w'.fvars.activeDepth.toNat (renCanon w'.fvars E) Ta ∧
        KhmInfer (envAt lim) .io w'.fvars.activeDepth.toNat Ta Tta ∧
        KhmRed (envAt lim) w'.fvars.activeDepth.toNat Tta (.sort U) ∧
        (∀ φ, Level.eval φ U = 0))

/-- Postcondition of `defEqLazyDeltaKhm`. -/
private def DefEqLazyDeltaPost (envAt : UInt32 → Env .anon) (w : ConIxWorker) (A B : Expr .anon)
    (res : ConIxWorker × ExprId × ExprId × Bool) : Prop :=
  let (w', a', b', matched) := res
  WorkerPostBase envAt w w' ∧
  ∃ A' B' : Expr .anon,
    ExprDenotes w'.arena a' A' ∧ ExprDenotes w'.arena b' B' ∧
    FVarsSub A' A ∧ FVarsSelfOrdered A' ∧ ActiveExpr w'.fvars A' ∧
    FVarsSub B' B ∧ FVarsSelfOrdered B' ∧ ActiveExpr w'.fvars B' ∧
    (∀ (lim caps : UInt32),
      w'.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w.taskCaps caps = true →
      CapsSound w.arena.env envAt lim caps →
      KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars A) (renCanon w'.fvars A') ∧
      KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars B) (renCanon w'.fvars B')) ∧
    (matched = true →
      ∀ (lim caps : UInt32),
        w'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmDefEq (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars A) (renCanon w'.fvars B))

/-- Postcondition of `checkTelescopeCertsKhm`. -/
private def CheckTelescopeCertsPost (envAt : UInt32 → Env .anon) (w : ConIxWorker)
    (Ty : Expr .anon) (args : List (Expr .anon)) (k : UInt32) (res : ConIxWorker × UInt32) : Prop :=
  let (w', ok) := res
  WorkerPostBase envAt w w' ∧
  (ok = acceptVerdict32 →
    ∀ (lim caps : UInt32),
      w'.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w.taskCaps caps = true →
      CapsSound w.arena.env envAt lim caps →
      KhmCerts (envAt lim) w'.fvars.activeDepth.toNat true
        (renCanon w'.fvars Ty) ((args.drop k.toNat).map (renCanon w'.fvars)))

/-- Slot denotation invariant for `checkTelescopeCertsKhm` over indices `j ∈ [k, argCount)`. -/
private structure CertSlotsDenote (a : ConIxArena) (wm : WmArea) (fvs : ScopedFVarTable)
    (argBase argCount k lastOverride : UInt32) (args : List (Expr .anon)) : Prop where
  lenEq : args.length = argCount.toNat
  kLe   : k.toNat ≤ argCount.toNat
  slots : ∀ (j : Nat) (hj : j < argCount.toNat), k.toNat ≤ j →
    ActiveExpr fvs (args[j]'(lenEq.symm ▸ hj)) ∧
    ((lastOverride != nullHandle && UInt32.ofNat j + (1 : UInt32) == argCount) = true →
      ExprDenotes a lastOverride (args[j]'(lenEq.symm ▸ hj))) ∧
    ((lastOverride != nullHandle && UInt32.ofNat j + (1 : UInt32) == argCount) = false →
      (argBase + argCount - (1 : UInt32) - UInt32.ofNat j).toNat < wm.argSp.toNat ∧
      ExprDenotes a (wm.argAt (argBase + argCount - (1 : UInt32) - UInt32.ofNat j)) (args[j]'(lenEq.symm ▸ hj)))

/-- Slot denotation invariant for `checkArgSlicesDefEq` and `defEqConstSpineMaskedLoop`. -/
private structure PairSlotsDenote (a : ConIxArena) (wm : WmArea) (fvs : ScopedFVarTable)
    (top1 top2 : UInt32) (count i : Nat) (xs ys : List (Expr .anon)) : Prop where
  lenX  : xs.length = count
  lenY  : ys.length = count
  iLe   : i ≤ count
  slots : ∀ (j : Nat) (hj : j < count), i ≤ j →
    (top1 - UInt32.ofNat j).toNat < wm.argSp.toNat ∧
    (top2 - UInt32.ofNat j).toNat < wm.argSp.toNat ∧
    ExprDenotes a (wm.argAt (top1 - UInt32.ofNat j)) (xs[j]'(lenX.symm ▸ hj)) ∧
    ActiveExpr fvs (xs[j]'(lenX.symm ▸ hj)) ∧
    ExprDenotes a (wm.argAt (top2 - UInt32.ofNat j)) (ys[j]'(lenY.symm ▸ hj)) ∧
    ActiveExpr fvs (ys[j]'(lenY.symm ▸ hj))

/-- 17-way mutual soundness inductive hypothesis at recursion fuel `fuel`. -/
private structure FastMutualIH (envAt : UInt32 → Env .anon) (fuel : Nat) : Prop where
  hWhnf : ∀ (doDelta : Bool) (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
    WhnfKhmPost envAt w E (whnfKhm fuel doDelta w e)
  hWhnfRes : ∀ (doDelta : Bool) (w : ConIxWorker) (cur : ExprId)
      (argBase projBase rootArgBase : UInt32)
      (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena cur Cur →
    ArgStackDenotes w.arena w.wm argBase w.wm.argSp args →
    ProjStackDenotes w.arena w.wm projBase rootArgBase w.wm.projSp argBase ctx →
    ActiveExpr w.fvars (ctx (Expr.mkAppN Cur args)) →
    WhnfResumePost envAt w rootArgBase projBase (ctx (Expr.mkAppN Cur args))
      (whnfResumeLoop fuel doDelta w cur argBase projBase)
  hSlices : ∀ (w : ConIxWorker) (top1 top2 : UInt32) (count i : Nat)
      (xs ys : List (Expr .anon)),
    WorkerInv envAt w → PairSlotsDenote w.arena w.wm w.fvars top1 top2 count i xs ys →
    DefEqSlicePost envAt w xs ys i (checkArgSlicesDefEq fuel w top1 top2 count i)
  hDefEq : ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
    ActiveExpr w.fvars A → ActiveExpr w.fvars B →
    DefEqKhmPost envAt w A B (defEqKhm fuel w a b)
  hDefEqCore : ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
    ActiveExpr w.fvars A → ActiveExpr w.fvars B →
    DefEqKhmPost envAt w A B (defEqCoreKhm fuel w a b)
  hDefEqStuck : ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
    ActiveExpr w.fvars A → ActiveExpr w.fvars B →
    DefEqKhmPost envAt w A B (defEqStuckKhm fuel w a b)
  hFunEta : ∀ (w : ConIxWorker) (lamId other : ExprId)
      (Ty1 Body1 B : Expr .anon) (mb1 : BinderMeta),
    WorkerInv envAt w →
    ExprDenotes w.arena lamId (.lam Ty1 Body1 mb1) →
    ExprDenotes w.arena other B →
    ActiveExpr w.fvars (.lam Ty1 Body1 mb1) → ActiveExpr w.fvars B →
    DefEqKhmPost envAt w (.lam Ty1 Body1 mb1) B (tryFunEtaKhm fuel w lamId other)
  hInfer : ∀ (isIO : Bool) (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
    InferKhmPost envAt isIO w E (inferKhm fuel isIO w e)
  hInferCore : ∀ (isIO : Bool) (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
    InferKhmPost envAt isIO w E (inferCoreKhm fuel isIO w e)
  hInferSpine : ∀ (isIO : Bool) (w : ConIxWorker) (curTy : ExprId)
      (argBase argCount k envBase envLen : UInt32)
      (CurTy CurHead : Expr .anon) (args envVals : List (Expr .anon)),
    WorkerInv envAt w →
    ExprDenotes w.arena curTy CurTy →
    WmEnvSliceDenotes w.arena w.wm envBase envLen envVals →
    w.wm.envSp.toNat = envBase.toNat + envLen.toNat →
    ArgStackDenotes w.arena w.wm argBase w.wm.argSp args →
    w.wm.argSp.toNat = argBase.toNat + argCount.toNat →
    k.toNat ≤ argCount.toNat →
    ActiveExpr w.fvars CurHead →
    ActiveExpr w.fvars CurTy →
    (∀ v ∈ envVals, ActiveExpr w.fvars v) →
    (∀ a ∈ args.drop k.toNat, ActiveExpr w.fvars a) →
    FVarsSub CurTy CurHead →
    (∀ v ∈ envVals, FVarsSub v CurHead) →
    (∀ (lim caps : UInt32),
      w.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w.taskCaps caps = true →
      CapsSound w.arena.env envAt lim caps →
      KhmInferLE_C (envAt lim) (if isIO then .io else .full) w.fvars.activeDepth.toNat
        (renCanon w.fvars CurHead) (renCanon w.fvars (CurTy.instantiateList envVals 0))) →
    InferSpinePost envAt isIO w argBase envBase (Expr.mkAppN CurHead (args.drop k.toNat))
      (inferSpineWalkKhm fuel isIO w curTy argBase argCount k envBase envLen)
  hEnsureSort : ∀ (w : ConIxWorker) (ty : ExprId) (Ty : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena ty Ty → ActiveExpr w.fvars Ty →
    EnsureSortPost envAt w Ty (ensureSortKhm fuel w ty)
  hProofOrUnit : ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
    ActiveExpr w.fvars A → ActiveExpr w.fvars B →
    DefEqKhmPost envAt w A B (tryProofIrrelOrUnitKhm fuel w a b)
  hIsProofSlow : ∀ (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
    IsProofSlowPost envAt w E (isProofSlowKhm fuel w e)
  hSameConst : ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
    ActiveExpr w.fvars A → ActiveExpr w.fvars B →
    DefEqKhmPost envAt w A B (trySameConstSpineKhm fuel w a b)
  hMaskedLoop : ∀ (w : ConIxWorker) (top1 top2 npLo npHi : UInt32) (arity j : Nat)
      (xs ys : List (Expr .anon)),
    WorkerInv envAt w → PairSlotsDenote w.arena w.wm w.fvars top1 top2 arity j xs ys →
    DefEqSlicePost envAt w xs ys j (defEqConstSpineMaskedLoop fuel w top1 top2 npLo npHi arity j)
  hLazyDelta : ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
    ActiveExpr w.fvars A → ActiveExpr w.fvars B →
    DefEqLazyDeltaPost envAt w A B (defEqLazyDeltaKhm fuel w a b)
  hCerts : ∀ (w : ConIxWorker) (ty : ExprId) (argBase argCount k lastOverride : UInt32)
      (Ty : Expr .anon) (args : List (Expr .anon)),
    WorkerInv envAt w → ExprDenotes w.arena ty Ty → ActiveExpr w.fvars Ty →
    CertSlotsDenote w.arena w.wm w.fvars argBase argCount k lastOverride args →
    CheckTelescopeCertsPost envAt w Ty args k
      (checkTelescopeCertsKhm fuel w ty argBase argCount k lastOverride)

private theorem acceptVerdict_ne_fallback_fs : fallbackVerdict32 ≠ acceptVerdict32 := by decide

private theorem fastMutual_zero (envAt : UInt32 → Env .anon) : FastMutualIH envAt 0 := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17⟩ := fastBrec_all_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro dd w e E hw _ _; rw [z1]; delta whnfKhm._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  · intro dd w cur ab pb rAB Cur args ctx hw _ hargs hproj _
    rw [z2]; delta whnfResumeLoop._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    have hpb := hproj.bounds
    have hwmR : ((w.wm.setArgSp ab).setProjSp pb).WellFormed :=
      WmArea.setProjSp_wf (WmArea.setArgSp_wf hw.wmWF (Nat.le_trans hpb.2.2.2 hw.wmWF.1))
        (by dsimp only [WmArea.setArgSp]; exact Nat.le_trans (Nat.le_trans hpb.1 hpb.2.1) hw.wmWF.2.2.2.2.1)
    exact ⟨ArenaExt.refl _, hw.withWm hwmR, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
           rfl, rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _,
           fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  · intro w t1 t2 cnt i xs ys hw _; rw [z3]; delta checkArgSlicesDefEq._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro w a b A B hw _ _ _ _; rw [z4]; delta defEqKhm._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro w a b A B hw _ _ _ _; rw [z5]; delta defEqCoreKhm._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro w a b A B hw _ _ _ _; rw [z6]; delta defEqStuckKhm._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro w l o T1 B1 B mb1 hw _ _ _ _; rw [z7]; delta tryFunEtaKhm._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro io w e E hw _ _; rw [z8]; delta inferKhm._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  · intro io w e E hw _ _; rw [z9]; delta inferCoreKhm._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  · intro io w curTy ab ac k eb el CurTy CurHead args envVals hw _ hEnv hEnvSp hArgs hArgSp _ _ _ _ _ _ _ _
    rw [z10]; delta inferSpineWalkKhm._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    have hwmR : ((w.wm.setEnvSp eb).setArgSp ab).WellFormed :=
      WmArea.setArgSp_wf (WmArea.setEnvSp_wf hw.wmWF (by have := hw.wmWF.2.2.1; omega))
        (by dsimp only [WmArea.setEnvSp]; have := hw.wmWF.1; omega)
    exact ⟨ArenaExt.refl _, hw.withWm hwmR, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
           rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ _ => rfl,
           fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  · intro w ty Ty hw _ _; rw [z11]; delta ensureSortKhm._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  · intro w a b A B hw _ _ _ _; rw [z12]; delta tryProofIrrelOrUnitKhm._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro w e E hw _ _; rw [z13]; delta isProofSlowKhm._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => Bool.noConfusion h⟩
  · intro w a b A B hw _ _ _ _; rw [z14]; delta trySameConstSpineKhm._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro w t1 t2 nL nH ar j xs ys hw _; rw [z15]; delta defEqConstSpineMaskedLoop._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro w a b A B hw hA hB hActA hActB; rw [z16]; delta defEqLazyDeltaKhm._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, A, B, hA, hB, fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActA).2, hActA,
           fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActB).2, hActB,
           fun _ _ _ _ _ => ⟨khmRedLE_C_refl (renCanon_noLetE _ _), khmRedLE_C_refl (renCanon_noLetE _ _)⟩,
           fun h => Bool.noConfusion h⟩
  · intro w ty ab ac k lo Ty args hw _ _ _
    have h17 := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun z17 w) ty) ab) ac) k) lo
    rw [h17]; delta checkTelescopeCertsKhm._f whnfKhm.match_3; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩

/-! ### 5.2 Batch B1 Step Proofs (`ensureSortKhm`, `isProofSlowKhm`, `checkArgSlicesDefEq`,
`defEqConstSpineMaskedLoop`, `trySameConstSpineKhm`, `tryProofIrrelOrUnitKhm`, `checkTelescopeCertsKhm`) -/

private theorem PairSlotsDenote.mono {envAt : UInt32 → Env .anon} {w w' : ConIxWorker}
    {top1 top2 : UInt32} {count i : Nat} {xs ys : List (Expr .anon)}
    (hpb : WorkerPostBase envAt w w')
    (hs : PairSlotsDenote w.arena w.wm w.fvars top1 top2 count i xs ys) :
    PairSlotsDenote w'.arena w'.wm w'.fvars top1 top2 count i xs ys := by
  refine ⟨hs.lenX, hs.lenY, hs.iLe, fun j hj hij => ?_⟩
  obtain ⟨h1, h2, hd1, ha1, hd2, ha2⟩ := hs.slots j hj hij
  exact ⟨by rw [hpb.argSpEq]; exact h1, by rw [hpb.argSpEq]; exact h2,
         by rw [hpb.argKept _ h1]; exact hd1.mono hpb.arenaExt, (hpb.activeExpr_iff _).mpr ha1,
         by rw [hpb.argKept _ h2]; exact hd2.mono hpb.arenaExt, (hpb.activeExpr_iff _).mpr ha2⟩

private theorem CertSlotsDenote.mono {envAt : UInt32 → Env .anon} {w w' : ConIxWorker}
    {argBase argCount k lastOverride : UInt32} {args : List (Expr .anon)}
    (hpb : WorkerPostBase envAt w w')
    (hs : CertSlotsDenote w.arena w.wm w.fvars argBase argCount k lastOverride args) :
    CertSlotsDenote w'.arena w'.wm w'.fvars argBase argCount k lastOverride args := by
  refine ⟨hs.lenEq, hs.kLe, fun j hj hkj => ?_⟩
  obtain ⟨hact, hovr, hstk⟩ := hs.slots j hj hkj
  refine ⟨(hpb.activeExpr_iff _).mpr hact, fun ht => (hovr ht).mono hpb.arenaExt, fun hf => ?_⟩
  obtain ⟨hlt, hd⟩ := hstk hf
  exact ⟨by rw [hpb.argSpEq]; exact hlt, by rw [hpb.argKept _ hlt]; exact hd.mono hpb.arenaExt⟩

private theorem ensureSortKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (ty : ExprId) (Ty : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena ty Ty → ActiveExpr w.fvars Ty →
      EnsureSortPost envAt w Ty (ensureSortKhm (fuel + 1) w ty) := by
  intro w ty Ty hw hTy hAct
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, _, hEq, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  have hApp := congrFun (congrFun hEq w) ty
  rw [hApp]
  delta ensureSortKhm._f
  conv => arg 4; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  refine ite_elim_fs (P := EnsureSortPost envAt w Ty) (fun hSort => ?_) (fun _ => ?_)
  · have htEq : w.arena.exprTag ty = etagSort := (beqU32_eq_true _ _).mp hSort
    cases hTy with
    | sort _ _ harg0 hL =>
      rw [harg0]
      refine ⟨WorkerPostBase.refl hw, fun _ => ⟨_, hL, fun _ _ _ _ _ => ?_⟩⟩
      exact khmRedLE_C_refl (renCanon_noLetE _ _)
    | bvar _ ht _ | fvar _ ht _ _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)
  · have hW := ih.hWhnf true w ty Ty hw hTy hAct
    rcases hrW : whnfKhm fuel true w ty with ⟨w1, wTy⟩
    rw [hrW] at hW
    delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb1, hWOk⟩ := hW
    refine ite_elim_fs (P := EnsureSortPost envAt w Ty)
      (fun _ => ⟨hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
      (fun hns => ?_)
    obtain ⟨Out, hOutD, _, _, hActOut, hRed⟩ := hWOk hns
    refine ite_elim_fs (P := EnsureSortPost envAt w Ty) (fun hSort => ?_)
      (fun _ => ⟨hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
    have htEq : w1.arena.exprTag wTy = etagSort := (beqU32_eq_true _ _).mp hSort
    cases hOutD with
    | sort _ _ harg0 hL =>
      rw [harg0]
      exact ⟨hpb1, fun _ => ⟨_, hL, fun lim caps hlim hcomp hcs => hRed lim caps hlim hcomp hcs⟩⟩
    | bvar _ ht _ | fvar _ ht _ _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)

private theorem isProofSlowKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
      IsProofSlowPost envAt w E (isProofSlowKhm (fuel + 1) w e) := by
  intro w e E hw hE hAct
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, _, _, _, hEq, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun hEq w) e]
  delta isProofSlowKhm._f
  conv => arg 4; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  have hI1 := ih.hInfer true w e E hw hE hAct
  rcases hr1 : inferKhm fuel true w e with ⟨w1, te⟩
  rw [hr1] at hI1
  delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb1, hI1Ok⟩ := hI1
  refine ite_elim_fs (P := IsProofSlowPost envAt w E)
    (fun _ => ⟨hpb1, fun h => Bool.noConfusion h⟩) (fun hns1 => ?_)
  obtain ⟨Te, hTeD, _, _, hActTe, hInf1⟩ := hI1Ok hns1
  have hI2 := ih.hInfer true w1 te Te hpb1.inv' hTeD hActTe
  rcases hr2 : inferKhm fuel true w1 te with ⟨w2, tte⟩
  rw [hr2] at hI2
  rw [prod_casesOn_mk_fs]
  obtain ⟨hpb2, hI2Ok⟩ := hI2
  refine ite_elim_fs (P := IsProofSlowPost envAt w E)
    (fun _ => ⟨hpb1.trans hpb2, fun h => Bool.noConfusion h⟩) (fun hns2 => ?_)
  obtain ⟨Tte, hTteD, _, _, hActTte, hInf2⟩ := hI2Ok hns2
  have hS := ih.hEnsureSort w2 tte Tte hpb2.inv' hTteD hActTte
  rcases hr3 : ensureSortKhm fuel w2 tte with ⟨w3, uLvl⟩
  rw [hr3] at hS
  delta inferCoreKhm.match_1; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb3, hSOk⟩ := hS
  have hpb12 := hpb1.trans hpb2
  have hpb13 := hpb12.trans hpb3
  refine ite_elim_fs (P := IsProofSlowPost envAt w E)
    (fun _ => ⟨hpb13, fun h => Bool.noConfusion h⟩) (fun hns3 => ?_)
  obtain ⟨U, hUD, hRedS⟩ := hSOk hns3
  refine ⟨hpb13, fun haz lim caps hlim hcomp hcs => ?_⟩
  have hU0 : ∀ φ, Level.eval φ U = 0 := (hpb3.inv'.arenaInv.lvlInv.flagsSound hUD).1 haz
  have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim
  have hlim1 : w1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
  obtain ⟨Ta, hInfA, hTaLE⟩ := hInf1 lim caps hlim1 hcomp hcs
  obtain ⟨Tta0, hInfT0, hTtaLE⟩ := hInf2 lim caps hlim2 (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
  obtain ⟨S0, hRedS0, hSLE⟩ := hRedS lim caps hlim (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)
  have hdEq31 : w3.fvars.activeDepth = w1.fvars.activeDepth := (hpb2.trans hpb3).activeDepth_eq
  have hdEq32 : w3.fvars.activeDepth = w2.fvars.activeDepth := hpb3.activeDepth_eq
  have hrcE : renCanon w3.fvars E = renCanon w1.fvars E :=
    (hpb2.trans hpb3).renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff E).mpr hAct)
  have hrcTe : renCanon w2.fvars Te = renCanon w1.fvars Te := hpb2.renCanon_eq hpb1.inv' hActTe
  have hrcTte : renCanon w3.fvars Tte = renCanon w2.fvars Tte := hpb3.renCanon_eq hpb2.inv' hActTte
  rw [hrcTe] at hInfT0
  rw [hrcTte] at hRedS0
  obtain ⟨Tta, hTtaLE2, hInfT⟩ := khmInfer_levelEquiv (hw.envSim.storeNoLetE lim) hInfT0 hTaLE.symm
  obtain ⟨S1, hSLE2, hRedS1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedS0 (hTtaLE.symm.trans hTtaLE2)
  have hSLE3 : LevelEquivExpr S1 (.sort U) := hSLE2.symm.trans hSLE
  cases hSLE3 with
  | sort hU' =>
    rw [hdEq31, hrcE]
    refine ⟨Ta, Tta, _, hInfA, ?_, ?_, fun φ => by rw [hU' φ, hU0 φ]⟩
    · rw [hpb2.activeDepth_eq] at hInfT; exact hInfT
    · rw [hdEq31] at hRedS1; exact hRedS1

private theorem checkArgSlicesDefEq_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (top1 top2 : UInt32) (count i : Nat)
      (xs ys : List (Expr .anon)),
      WorkerInv envAt w → PairSlotsDenote w.arena w.wm w.fvars top1 top2 count i xs ys →
      DefEqSlicePost envAt w xs ys i (checkArgSlicesDefEq (fuel + 1) w top1 top2 count i) := by
  intro w top1 top2 count i xs ys hw hSlots
  have hlenX := hSlots.lenX
  have hlenY := hSlots.lenY
  obtain ⟨rest, _, _, hEq, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun (congrFun (congrFun hEq w) top1) top2) count) i]
  delta checkArgSlicesDefEq._f
  conv => arg 6; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  refine ite_elim_fs (P := DefEqSlicePost envAt w xs ys i) (fun hle => ?_) (fun hlt => ?_)
  · have hci : count ≤ i := Nat.le_of_ble_eq_true hle
    refine ⟨WorkerPostBase.refl hw, fun _ _ _ _ _ _ => ?_⟩
    rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
    exact .nil
  · have hilt : i < count := by
      cases Nat.lt_or_ge i count with
      | inl h => exact h
      | inr h => rw [Nat.ble_eq_true_of_le h] at hlt; exact Bool.noConfusion hlt
    extract_lets a1 a2
    obtain ⟨hlt1, hlt2, hd1, ha1, hd2, ha2⟩ := hSlots.slots i hilt (Nat.le_refl _)
    have hDE := ih.hDefEq w a1 a2 (xs[i]'(by omega)) (ys[i]'(by omega)) hw hd1 hd2 ha1 ha2
    rcases hr1 : defEqKhm fuel w a1 a2 with ⟨w1, ok⟩
    rw [hr1] at hDE
    delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb1, hDEOk⟩ := hDE
    refine ite_elim_fs (P := DefEqSlicePost envAt w xs ys i)
      (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hok => ?_)
    have hokEq : ok = acceptVerdict32 := by
      cases hb : (ok == acceptVerdict32) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (ok != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at hok; exact Bool.noConfusion hok
    have hSlots1 : PairSlotsDenote w1.arena w1.wm w1.fvars top1 top2 count (i + 1) xs ys := by
      have hm := hSlots.mono hpb1
      exact ⟨hm.lenX, hm.lenY, by omega, fun j hj hij => hm.slots j hj (by omega)⟩
    have hRec := ih.hSlices w1 top1 top2 count (i + 1) xs ys hpb1.inv' hSlots1
    rcases hr2 : checkArgSlicesDefEq fuel w1 top1 top2 count (i + 1) with ⟨w2, ok2⟩
    rw [hr2] at hRec
    obtain ⟨hpb2, hRecOk⟩ := hRec
    refine ⟨hpb1.trans hpb2, fun hacc2 lim caps hlim hcomp hcs => ?_⟩
    have hdropX : xs.drop i = (xs[i]'(by omega)) :: xs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    have hdropY : ys.drop i = (ys[i]'(by omega)) :: ys.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    rw [hdropX, hdropY, List.map_cons, List.map_cons]
    have h1 := hDEOk hokEq lim caps (Nat.le_trans hpb2.mrLe hlim) hcomp hcs
    have h2 := hRecOk hacc2 lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
    rw [hpb2.activeDepth_eq,
        hpb2.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff _).mpr ha1),
        hpb2.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff _).mpr ha2)]
    exact .cons h1 (by rwa [← hpb2.activeDepth_eq])

private theorem defEqConstSpineMaskedLoop_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (top1 top2 npLo npHi : UInt32) (arity j : Nat)
      (xs ys : List (Expr .anon)),
      WorkerInv envAt w → PairSlotsDenote w.arena w.wm w.fvars top1 top2 arity j xs ys →
      DefEqSlicePost envAt w xs ys j
        (defEqConstSpineMaskedLoop (fuel + 1) w top1 top2 npLo npHi arity j) := by
  intro w top1 top2 npLo npHi arity j xs ys hw hSlots
  have hlenX := hSlots.lenX
  have hlenY := hSlots.lenY
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hEq w) top1) top2) npLo) npHi) arity) j]
  delta defEqConstSpineMaskedLoop._f
  conv => arg 6; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  refine ite_elim_fs (P := DefEqSlicePost envAt w xs ys j) (fun hle => ?_) (fun hlt => ?_)
  · have haj : arity ≤ j := Nat.le_of_ble_eq_true hle
    refine ⟨WorkerPostBase.refl hw, fun _ _ _ _ _ _ => ?_⟩
    rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
    exact .nil
  · have hjlt : j < arity := by
      cases Nat.lt_or_ge j arity with
      | inl h => exact h
      | inr h => rw [Nat.ble_eq_true_of_le h] at hlt; exact Bool.noConfusion hlt
    extract_lets aj bj
    obtain ⟨hlt1, hlt2, hd1, ha1, hd2, ha2⟩ := hSlots.slots j hjlt (Nat.le_refl _)
    have hdropX : xs.drop j = (xs[j]'(by omega)) :: xs.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
    have hdropY : ys.drop j = (ys[j]'(by omega)) :: ys.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
    refine ite_elim_fs (P := DefEqSlicePost envAt w xs ys j) (fun _ => ?_) (fun _ => ?_)
    · -- Compare slot (`1`-bit)
      have hDE := ih.hDefEq w aj bj (xs[j]'(by omega)) (ys[j]'(by omega)) hw hd1 hd2 ha1 ha2
      rcases hr1 : defEqKhm fuel w aj bj with ⟨w1, ok⟩
      rw [hr1] at hDE
      delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
      obtain ⟨hpb1, hDEOk⟩ := hDE
      refine ite_elim_fs (P := DefEqSlicePost envAt w xs ys j)
        (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hok => ?_)
      have hokEq : ok = acceptVerdict32 := by
        cases hb : (ok == acceptVerdict32) with
        | true => exact (beqU32_eq_true _ _).mp hb
        | false =>
          have : (ok != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
          rw [this] at hok; exact Bool.noConfusion hok
      have hSlots1 : PairSlotsDenote w1.arena w1.wm w1.fvars top1 top2 arity (j + 1) xs ys := by
        have hm := hSlots.mono hpb1
        exact ⟨hm.lenX, hm.lenY, by omega, fun k hk hjk => hm.slots k hk (by omega)⟩
      have hRec := ih.hMaskedLoop w1 top1 top2 npLo npHi arity (j + 1) xs ys hpb1.inv' hSlots1
      rcases hr2 : defEqConstSpineMaskedLoop fuel w1 top1 top2 npLo npHi arity (j + 1) with ⟨w2, ok2⟩
      rw [hr2] at hRec
      obtain ⟨hpb2, hRecOk⟩ := hRec
      refine ⟨hpb1.trans hpb2, fun hacc2 lim caps hlim hcomp hcs => ?_⟩
      rw [hdropX, hdropY, List.map_cons, List.map_cons]
      have h1 := hDEOk hokEq lim caps (Nat.le_trans hpb2.mrLe hlim) hcomp hcs
      have h2 := hRecOk hacc2 lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
      rw [hpb2.activeDepth_eq,
          hpb2.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff _).mpr ha1),
          hpb2.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff _).mpr ha2)]
      exact .cons h1 (by rwa [← hpb2.activeDepth_eq])
    · -- Proof slot (`0`-bit): `proofFast` or `isProofSlowKhm`
      have hPF1 := checkProofFastVisible_sound hw hd1
      rcases hrPF1 : checkProofFastVisible w aj with ⟨wF1, pf1⟩
      rw [hrPF1] at hPF1
      delta inferCoreKhm.match_5; rw [prod_casesOn_mk_fs]
      obtain ⟨hpbF1, haF1, hwmF1, hfvF1, hpf1Ok⟩ := hPF1
      have hPairF2 : ∃ wF2 pf2,
          (if pf1 = true then checkProofFastVisible wF1 bj else (wF1, false)) = (wF2, pf2) ∧
          WorkerPostBase envAt wF1 wF2 ∧ wF2.arena = wF1.arena ∧ wF2.wm = wF1.wm ∧ wF2.fvars = wF1.fvars ∧
          (pf2 = true → pf1 = true ∧ ∀ lim : UInt32, wF2.maxReadLim.toNat ≤ lim.toNat →
            isProofFast (envAt lim).find? (renCanon wF1.fvars (ys[j]'(by omega))) = true) := by
        cases pf1 with
        | false =>
          refine ⟨wF1, false, rfl, WorkerPostBase.refl hpbF1.inv', rfl, rfl, rfl, fun h => Bool.noConfusion h⟩
        | true =>
          have hPF2 := checkProofFastVisible_sound hpbF1.inv' (hd2.mono hpbF1.arenaExt)
          rcases hrPF2 : checkProofFastVisible wF1 bj with ⟨wF2, pf2⟩
          rw [hrPF2] at hPF2
          obtain ⟨hpbF2, haF2, hwmF2, hfvF2, hpf2Ok⟩ := hPF2
          exact ⟨wF2, pf2, rfl, hpbF2, haF2, hwmF2, hfvF2, fun ht => ⟨rfl, hpf2Ok ht⟩⟩
      obtain ⟨wF2, pf2, hrPF2, hpbF2, haF2, hwmF2, hfvF2, hpf2Ok⟩ := hPairF2
      rw [hrPF2, prod_casesOn_mk_fs]
      have hpbF12 := hpbF1.trans hpbF2
      refine ite_elim_fs (P := DefEqSlicePost envAt w xs ys j) (fun hpf2T => ?_) (fun _ => ?_)
      · obtain ⟨hpf1T, hpfB⟩ := hpf2Ok hpf2T
        have hSlotsF : PairSlotsDenote wF2.arena wF2.wm wF2.fvars top1 top2 arity (j + 1) xs ys := by
          have hm := hSlots.mono hpbF12
          exact ⟨hm.lenX, hm.lenY, by omega, fun k hk hjk => hm.slots k hk (by omega)⟩
        have hRec := ih.hMaskedLoop wF2 top1 top2 npLo npHi arity (j + 1) xs ys hpbF12.inv' hSlotsF
        rcases hrR : defEqConstSpineMaskedLoop fuel wF2 top1 top2 npLo npHi arity (j + 1) with ⟨w3, ok3⟩
        rw [hrR] at hRec
        obtain ⟨hpb3, hRecOk⟩ := hRec
        refine ⟨hpbF12.trans hpb3, fun hacc3 lim caps hlim hcomp hcs => ?_⟩
        rw [hdropX, hdropY, List.map_cons, List.map_cons]
        have hPA := hpf1Ok hpf1T lim (Nat.le_trans hpbF2.mrLe (Nat.le_trans hpb3.mrLe hlim))
        have hPB := hpfB lim (Nat.le_trans hpb3.mrLe hlim)
        have h2 := hRecOk hacc3 lim caps hlim (hpbF12.tcEq ▸ hcomp) (hpbF12.arenaExt.env_eq_get ▸ hcs)
        rw [(hpbF12.trans hpb3).renCanon_eq hw ha1,
            (hpbF12.trans hpb3).renCanon_eq hw ha2]
        rw [hfvF1] at hPB
        exact .cons (.proofFast hPA hPB) h2
      · have hPS1 := ih.hIsProofSlow wF2 aj (xs[j]'(by omega)) hpbF12.inv'
          (by rw [haF2, haF1]; exact hd1) ((hpbF12.activeExpr_iff _).mpr ha1)
        rcases hrPS1 : isProofSlowKhm fuel wF2 aj with ⟨w1, p1⟩
        rw [hrPS1] at hPS1
        rw [prod_fst_mk_fs, prod_snd_mk_fs]
        obtain ⟨hpb1, hPS1Ok⟩ := hPS1
        refine ite_not_elim_fs (P := DefEqSlicePost envAt w xs ys j)
          (fun _ => ⟨hpbF12.trans hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hp1T => ?_)
        have hpbF1 := hpbF12.trans hpb1
        have hPS2 := ih.hIsProofSlow w1 bj (ys[j]'(by omega)) hpb1.inv'
          (hd2.mono hpbF1.arenaExt) ((hpbF1.activeExpr_iff _).mpr ha2)
        rcases hrPS2 : isProofSlowKhm fuel w1 bj with ⟨w2, p2⟩
        rw [hrPS2] at hPS2
        rw [prod_casesOn_mk_fs]
        obtain ⟨hpb2, hPS2Ok⟩ := hPS2
        have hpbF2' := hpbF1.trans hpb2
        refine ite_not_elim_fs (P := DefEqSlicePost envAt w xs ys j)
          (fun _ => ⟨hpbF2', fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hp2T => ?_)
        have hSlots2 : PairSlotsDenote w2.arena w2.wm w2.fvars top1 top2 arity (j + 1) xs ys := by
          have hm := hSlots.mono hpbF2'
          exact ⟨hm.lenX, hm.lenY, by omega, fun k hk hjk => hm.slots k hk (by omega)⟩
        have hRec := ih.hMaskedLoop w2 top1 top2 npLo npHi arity (j + 1) xs ys hpbF2'.inv' hSlots2
        rcases hrR : defEqConstSpineMaskedLoop fuel w2 top1 top2 npLo npHi arity (j + 1) with ⟨w3, ok3⟩
        rw [hrR] at hRec
        obtain ⟨hpb3, hRecOk⟩ := hRec
        refine ⟨hpbF2'.trans hpb3, fun hacc3 lim caps hlim hcomp hcs => ?_⟩
        rw [hdropX, hdropY, List.map_cons, List.map_cons]
        obtain ⟨Ta, Tta, U, hIa, hITa, hRa, hU0⟩ :=
          hPS1Ok hp1T lim caps (Nat.le_trans hpb2.mrLe (Nat.le_trans hpb3.mrLe hlim))
            (hpbF12.tcEq ▸ hcomp) (hpbF12.arenaExt.env_eq_get ▸ hcs)
        obtain ⟨Tb, Ttb, V, hIb, hITb, hRb, hV0⟩ :=
          hPS2Ok hp2T lim caps (Nat.le_trans hpb3.mrLe hlim)
            (hpbF1.tcEq ▸ hcomp) (hpbF1.arenaExt.env_eq_get ▸ hcs)
        have h2 := hRecOk hacc3 lim caps hlim (hpbF2'.tcEq ▸ hcomp) (hpbF2'.arenaExt.env_eq_get ▸ hcs)
        have hd32 : w3.fvars.activeDepth = w2.fvars.activeDepth := hpb3.activeDepth_eq
        have hd31 : w3.fvars.activeDepth = w1.fvars.activeDepth := (hpb2.trans hpb3).activeDepth_eq
        rw [hd31,
            (hpb2.trans hpb3).renCanon_eq hpb1.inv' ((hpbF1.activeExpr_iff _).mpr ha1),
            hpb3.renCanon_eq hpb2.inv' ((hpbF2'.activeExpr_iff _).mpr ha2)]
        rw [hpb2.activeDepth_eq] at hIb hITb hRb
        exact .cons (.proofIrrel hIa hITa hRa hU0 hIb hITb hRb hV0) (by rwa [← hd31])

private theorem trySameConstSpineKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
      ActiveExpr w.fvars A → ActiveExpr w.fvars B →
      DefEqKhmPost envAt w A B (trySameConstSpineKhm (fuel + 1) w a b) := by
  intro w a b A B hw hA hB hActA hActB
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq w) a) b]
  delta trySameConstSpineKhm._f
  conv => arg 5; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  extract_lets base1
  have hu1 := unwindAppToStackLoop_spec w.arena 1024 w.wm a hw.wmWF hA
  rcases hru1 : unwindAppToStackLoop w.arena 1024 w.wm a with ⟨wm1, h1, ok1⟩
  rw [hru1] at hu1
  delta unfoldHeadOnce.match_5
  obtain ⟨hwm1, haC1, heE1, heS1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, haLe1, haK1, hok1⟩ := hu1
  have hwmR1 : (wm1.setArgSp base1).WellFormed :=
    WmArea.setArgSp_wf hwm1 (by rw [haC1]; exact hw.wmWF.1)
  have hFail1 : DefEqKhmPost envAt w A B ({ w with wm := wm1.setArgSp base1 }, fallbackVerdict32) :=
    ⟨⟨ArenaExt.refl _, hw.withWm hwmR1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
      rfl, haC1, fun idx hidx => haK1 idx hidx, hpSp1, hpC1,
      fun _ _ => by dsimp only [WmArea.setArgSp]; rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
      ⟨heS1, heC1, fun _ _ => by unfold WmArea.envAt; dsimp only [WmArea.setArgSp]; rw [heE1]⟩⟩,
     fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun _ => hFail1) (fun hchk1 => ?_)
  have ⟨hok1F, hct1F⟩ := Bool.or_eq_false_iff.mp hchk1
  have hok1T : ok1 = true := by cases ok1 with | true => rfl | false => exact Bool.noConfusion hok1F
  have hct1T : isConstTag (w.arena.exprTag h1) = true := by
    cases hb : isConstTag (w.arena.exprTag h1) with | true => rfl | false => rw [hb] at hct1F; exact Bool.noConfusion hct1F
  obtain ⟨hh1D, hArgs1D⟩ := hok1 hok1T
  extract_lets ar1 base2 cid1 top1
  have hu2 := unwindAppToStackLoop_spec w.arena 1024 wm1 b hwm1 hB
  rcases hru2 : unwindAppToStackLoop w.arena 1024 wm1 b with ⟨wm2, h2, ok2⟩
  rw [hru2] at hu2
  obtain ⟨hwm2, haC2, heE2, heS2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, _, _, _, haLe2, haK2, hok2⟩ := hu2
  have hwmR2 : (wm2.setArgSp base1).WellFormed :=
    WmArea.setArgSp_wf hwm2 (by rw [haC2, haC1]; exact hw.wmWF.1)
  have hFail2 : DefEqKhmPost envAt w A B ({ w with wm := wm2.setArgSp base1 }, fallbackVerdict32) :=
    ⟨⟨ArenaExt.refl _, hw.withWm hwmR2, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
      rfl, haC2.trans haC1,
      fun idx hidx => (haK2 idx (Nat.lt_of_lt_of_le hidx haLe1)).trans (haK1 idx hidx),
      hpSp2.trans hpSp1, hpC2.trans hpC1,
      fun _ _ => by dsimp only [WmArea.setArgSp]; rw [hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
      ⟨heS2.trans heS1, heC2.trans heC1, fun _ _ => by unfold WmArea.envAt; dsimp only [WmArea.setArgSp]; rw [heE2, heE1]⟩⟩,
     fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun _ => hFail2) (fun hchk2 => ?_)
  have ⟨hok2F, hct2F⟩ := Bool.or_eq_false_iff.mp hchk2
  have hok2T : ok2 = true := by cases ok2 with | true => rfl | false => exact Bool.noConfusion hok2F
  have hct2T : isConstTag (w.arena.exprTag h2) = true := by
    cases hb : isConstTag (w.arena.exprTag h2) with | true => rfl | false => rw [hb] at hct2F; exact Bool.noConfusion hct2F
  obtain ⟨hh2D, hArgs2D⟩ := hok2 hok2T
  extract_lets ar2 cid2 st0 top2
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun _ => hFail2) (fun hchk3 => ?_)
  have ⟨hcidF, harF⟩ := Bool.or_eq_false_iff.mp hchk3
  have hcidEq : cid1 = cid2 := by
    cases hb : (cid1 == cid2) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (cid1 != cid2) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hcidF; exact Bool.noConfusion hcidF
  have harEq : ar1 = ar2 := by
    cases hb : (ar1 == ar2) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (ar1 != ar2) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at harF; exact Bool.noConfusion harF
  obtain ⟨us1, hFn1Eq, _, _⟩ := hh1D.const_inv hct1T
  obtain ⟨us2, hFn2Eq, _, _⟩ := hh2D.const_inv hct2T
  let wWm2 := { w with wm := wm2 }
  have hwWm2 : WorkerInv envAt wWm2 := hw.withWm hwm2
  have hcl := constLvlsIsEquiv_sound st0 h1 h2 hwWm2.toWmLvlState_inv
    (hFn1Eq ▸ hh1D) (hFn2Eq ▸ hh2D) hct1T hct2T
  rcases hrCL : constLvlsIsEquiv st0 h1 h2 with ⟨st1, lvlsOk⟩
  rw [hrCL] at hcl
  delta trySameConstSpineKhm.match_1; rw [prod_casesOn_mk_fs]
  obtain ⟨hext1, hexpr1, hwmS1, hep1, htl1, htc1, hmr1, hlvl1, hlvlsOk⟩ := hcl
  let w1 := w.ofWmState st1
  extract_lets cs npLo npHi w2
  have hpbW1 : WorkerPostBase envAt wWm2 w1 := by
    have h := hwWm2.ofWmLvlState_post hext1 hexpr1 hwmS1 hep1 htl1 htc1 hmr1 hlvl1
    simpa only [w1, wWm2, ConIxWorker.ofWmState] using h
  have hPostBaseW : ∀ (wX : ConIxWorker), WorkerPostBase envAt w1 wX →
      WorkerPostBase envAt w { wX with wm := wX.wm.setArgSp base1 } := by
    intro wX hpbX
    have hpbAll := hpbW1.trans hpbX
    have hwmXR : (wX.wm.setArgSp base1).WellFormed :=
      WmArea.setArgSp_wf hpbX.inv'.wmWF (by rw [hpbAll.argCapEq]; change base1.toNat ≤ wm2.argCap.toNat; rw [haC2, haC1]; exact hw.wmWF.1)
    exact ⟨hpbAll.arenaExt, hpbX.inv'.withWm hwmXR, hpbAll.fvarSame, hpbAll.epEq, hpbAll.tlEq, hpbAll.tcEq,
           hpbAll.mrLe, rfl, hpbAll.argCapEq.trans (haC2.trans haC1),
           fun idx hidx => by
             change wX.wm.argAt idx = w.wm.argAt idx
             rw [hpbAll.argKept idx (by change idx.toNat < wm2.argSp.toNat; omega)]
             exact (haK2 idx (Nat.lt_of_lt_of_le hidx haLe1)).trans (haK1 idx hidx),
           hpbAll.projSpEq.trans (hpSp2.trans hpSp1), hpbAll.projCapEq.trans (hpC2.trans hpC1),
           fun idx hidx => by
             have ⟨p1, p2, p3⟩ := hpbAll.projKept idx (by change idx < wm2.projSp.toNat; rw [hpSp2, hpSp1]; exact hidx)
             dsimp only [WmArea.setArgSp]; rw [p1, p2, p3]; change _ ∧ _ ∧ _
             rw [hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
           ⟨hpbAll.envKept.1.trans (heS2.trans heS1), hpbAll.envKept.2.1.trans (heC2.trans heC1),
            fun idx hidx => by
              have h1 := hpbAll.envKept.2.2 idx (by change idx.toNat < wm2.envSp.toNat; rw [heS2, heS1]; exact hidx)
              exact h1.trans (by unfold WmArea.envAt; rw [heE2, heE1])⟩⟩
  refine ite_not_elim_fs (P := DefEqKhmPost envAt w A B)
    (fun _ => ⟨hPostBaseW w1 (WorkerPostBase.refl hpbW1.inv'), fun h => absurd h acceptVerdict_ne_fallback_fs⟩)
    (fun hlvlsT => ?_)
  have hLvlsEq : LevelEquivList us1 us2 := hlvlsOk hlvlsT
  have hpbW12 : WorkerPostBase envAt w1 w2 := by
    dsimp only [w2]
    cases hvis : cs.isVisibleAt cid1 w1.taskLimit with
    | false => rw [ite_false_fs]; exact WorkerPostBase.refl hpbW1.inv'
    | true =>
      rw [ite_true_fs]
      exact (noteReadLim_workerInv hpbW1.inv' (declLimit_succ_le_of_visible hvis).2).1
  have hArgs1W2 : ArgStackDenotes w2.arena w2.wm base1 base2 A.getAppArgs := by
    have h1 := (hArgs1D.mono (hpbW1.arenaExt.trans hpbW12.arenaExt)).agree
      (by rw [hpbW12.argSpEq, hpbW1.argSpEq]; exact haLe2)
      (fun idx hidx => by
        rw [hpbW12.argKept idx (by rw [hpbW1.argSpEq]; exact Nat.lt_of_lt_of_le hidx haLe2),
            hpbW1.argKept idx (Nat.lt_of_lt_of_le hidx haLe2)]
        exact haK2 idx hidx)
    exact h1
  have hArgs2W2 : ArgStackDenotes w2.arena w2.wm base2 w2.wm.argSp B.getAppArgs := by
    have hspEq : w2.wm.argSp = wm2.argSp := hpbW12.argSpEq.trans hpbW1.argSpEq
    rw [hspEq]
    exact (hArgs2D.mono (hpbW1.arenaExt.trans hpbW12.arenaExt)).agree
      (by rw [hspEq]; exact Nat.le_refl _)
      (fun idx hidx => by
        rw [hpbW12.argKept idx (by rw [hpbW1.argSpEq]; exact hidx),
            hpbW1.argKept idx hidx])
  have har1Nat : ar1.toNat = A.getAppArgs.length := by
    have h1 := hArgs1D.2.2.1; dsimp only [ar1]; rw [u32_sub_toNat_fs haLe1]; omega
  have har2Nat : ar2.toNat = B.getAppArgs.length := by
    have h1 := hArgs2D.2.2.1; dsimp only [ar2]; rw [u32_sub_toNat_fs haLe2]; omega
  have hTop1Eq : top1 = base2 - (1 : UInt32) := by
    have hlt32 := wm1.argSp.toNat_lt
    have hba : base1 + ar1 = base2 := u32_eq_of_toNat_eq_fs (by
      dsimp only [base1, ar1, base2]
      rw [u32_add_toNat_fs (by rw [u32_sub_toNat_fs haLe1]; omega), u32_sub_toNat_fs haLe1]; omega)
    dsimp only [top1]; rw [hba]
  have hTop2Eq : top2 = w2.wm.argSp - (1 : UInt32) := by
    have hspEq : w2.wm.argSp = wm2.argSp := hpbW12.argSpEq.trans hpbW1.argSpEq
    have h1 : base2 + ar2 = wm2.argSp := u32_eq_of_toNat_eq_fs (by
      have hlt32 := wm2.argSp.toNat_lt
      dsimp only [ar2, base2]
      rw [u32_add_toNat_fs (by rw [u32_sub_toNat_fs haLe2]; omega), u32_sub_toNat_fs haLe2]; omega)
    dsimp only [top2]; rw [h1, hspEq]
  have hAeq : A = Expr.mkAppN (.const (w.arena.env.keyOfCid cid1) us1) A.getAppArgs := by
    rw [← hFn1Eq]; exact (mkAppN_getAppFn_getAppArgs A).symm
  have hBeq : B = Expr.mkAppN (.const (w.arena.env.keyOfCid cid1) us2) B.getAppArgs := by
    rw [hcidEq, ← hFn2Eq]; exact (mkAppN_getAppFn_getAppArgs B).symm
  have hActAArgs : ∀ x ∈ A.getAppArgs, ActiveExpr w.fvars x :=
    fun x hx => fVarsOrdered_getAppArgs hActA x hx
  have hActBArgs : ∀ x ∈ B.getAppArgs, ActiveExpr w.fvars x :=
    fun x hx => fVarsOrdered_getAppArgs hActB x hx
  have hLenAB : A.getAppArgs.length = B.getAppArgs.length := by rw [← har1Nat, harEq, har2Nat]
  have hSlots : PairSlotsDenote w2.arena w2.wm w2.fvars top1 top2 ar1.toNat 0 A.getAppArgs B.getAppArgs := by
    refine ⟨har1Nat.symm, by rw [← har2Nat, harEq], Nat.zero_le _, fun j hj _ => ?_⟩
    have h1 := hArgs1W2.2.2.2 j (by omega)
    have h2 := hArgs2W2.2.2.2 j (by omega)
    have h1n : (1 : UInt32).toNat = 1 := rfl
    have hlt1 : (top1 - UInt32.ofNat j).toNat < w2.wm.argSp.toNat := by
      rw [hTop1Eq]
      have hb2Le : base2.toNat ≤ w2.wm.argSp.toNat := by rw [hpbW12.argSpEq, hpbW1.argSpEq]; exact haLe2
      have h1' := hArgs1W2.1; have hlen1 := hArgs1W2.2.2.1
      have hlt32 := base2.toNat_lt
      have hs1 : (base2 - (1 : UInt32)).toNat = base2.toNat - 1 := u32_sub_toNat_fs (by omega)
      rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega),
          hs1, u32_ofNat_toNat_fs (by omega)]
      omega
    have hlt2 : (top2 - UInt32.ofNat j).toNat < w2.wm.argSp.toNat := by
      rw [hTop2Eq]
      have h1' := hArgs2W2.1; have hlen2 := hArgs2W2.2.2.1
      have hlt32 := w2.wm.argSp.toNat_lt
      have hs1 : (w2.wm.argSp - (1 : UInt32)).toNat = w2.wm.argSp.toNat - 1 := u32_sub_toNat_fs (by omega)
      rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega),
          hs1, u32_ofNat_toNat_fs (by omega)]
      omega
    exact ⟨hlt1, hlt2, by rw [hTop1Eq]; exact h1,
           ((hpbW1.trans hpbW12).activeExpr_iff _).mpr (hActAArgs _ (List.getElem_mem (by omega))),
           by rw [hTop2Eq]; exact h2,
           ((hpbW1.trans hpbW12).activeExpr_iff _).mpr (hActBArgs _ (List.getElem_mem (by omega)))⟩
  have hML := ih.hMaskedLoop w2 top1 top2 npLo npHi ar1.toNat 0 A.getAppArgs B.getAppArgs hpbW12.inv' hSlots
  rcases hrML : defEqConstSpineMaskedLoop fuel w2 top1 top2 npLo npHi ar1.toNat 0 with ⟨w3, okSpine⟩
  rw [hrML] at hML
  delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb3, hMLOk⟩ := hML
  refine ⟨hPostBaseW w3 (hpbW12.trans hpb3), fun hacc lim caps hlim hcomp hcs => ?_⟩
  have hList := hMLOk hacc lim caps hlim ((hpbW1.trans hpbW12).tcEq ▸ hcomp)
    ((hpbW1.trans hpbW12).arenaExt.env_eq_get ▸ hcs)
  rw [List.drop_zero, List.drop_zero] at hList
  have hrcA : renCanon w3.fvars A =
      Expr.mkAppN (.const (w.arena.env.keyOfCid cid1) us1) (A.getAppArgs.map (renCanon w3.fvars)) := by
    conv => lhs; rw [hAeq]
    unfold renCanon; rw [zeta_mkAppN, renFVarExpr_eq_renFV, Expr.renFV_mkAppN, List.map_map]
    congr 1; apply List.map_congr_left; intro x _; exact (renFVarExpr_eq_renFV _ (zeta x)).symm
  have hrcB : renCanon w3.fvars B =
      Expr.mkAppN (.const (w.arena.env.keyOfCid cid1) us2) (B.getAppArgs.map (renCanon w3.fvars)) := by
    conv => lhs; rw [hBeq]
    unfold renCanon; rw [zeta_mkAppN, renFVarExpr_eq_renFV, Expr.renFV_mkAppN, List.map_map]
    congr 1; apply List.map_congr_left; intro x _; exact (renFVarExpr_eq_renFV _ (zeta x)).symm
  change KhmDefEq (envAt lim) w3.fvars.activeDepth.toNat (renCanon w3.fvars A) (renCanon w3.fvars B)
  rw [hrcA, hrcB]
  exact khmDefEq_mkAppN (.const hLvlsEq) hList

private theorem tryProofIrrelOrUnitKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
      ActiveExpr w.fvars A → ActiveExpr w.fvars B →
      DefEqKhmPost envAt w A B (tryProofIrrelOrUnitKhm (fuel + 1) w a b) := by
  intro w a b A B hw hA hB hActA hActB
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, _, _, hEq, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq w) a) b]
  delta tryProofIrrelOrUnitKhm._f
  conv => arg 5; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  have hPA := ih.hIsProofSlow w a A hw hA hActA
  rcases hrPA : isProofSlowKhm fuel w a with ⟨w1, pA⟩
  rw [hrPA] at hPA
  delta inferCoreKhm.match_5; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb1, hPAOk⟩ := hPA
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hpAT => ?_) (fun _ => ?_)
  · have hPB := ih.hIsProofSlow w1 b B hpb1.inv' (hB.mono hpb1.arenaExt) ((hpb1.activeExpr_iff B).mpr hActB)
    rcases hrPB : isProofSlowKhm fuel w1 b with ⟨w2, pB⟩
    rw [hrPB] at hPB
    rw [prod_casesOn_mk_fs]
    obtain ⟨hpb2, hPBOk⟩ := hPB
    refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hpBT => ?_)
      (fun _ => ⟨hpb1.trans hpb2, fun h => absurd h acceptVerdict_ne_fallback_fs⟩)
    refine ⟨hpb1.trans hpb2, fun _ lim caps hlim hcomp hcs => ?_⟩
    obtain ⟨Ta, Tta, U, hIa, hITa, hRa, hU0⟩ := hPAOk hpAT lim caps (Nat.le_trans hpb2.mrLe hlim) hcomp hcs
    obtain ⟨Tb, Ttb, V, hIb, hITb, hRb, hV0⟩ := hPBOk hpBT lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
    rw [hpb2.activeDepth_eq, hpb2.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff A).mpr hActA)]
    rw [hpb2.activeDepth_eq] at hIb hITb hRb
    exact .proofIrrel hIa hITa hRa hU0 hIb hITb hRb hV0
  · refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hpu => ?_)
      (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩)
    have ⟨hcapPU, hvisPU⟩ := (Bool.and_eq_true _ _).mp hpu
    have hIA := ih.hInfer true w1 a A hpb1.inv' (hA.mono hpb1.arenaExt) ((hpb1.activeExpr_iff A).mpr hActA)
    rcases hrIA : inferKhm fuel true w1 a with ⟨w2, ta⟩
    rw [hrIA] at hIA
    delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb2, hIAOk⟩ := hIA
    have hpb12 := hpb1.trans hpb2
    refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
      (fun _ => ⟨hpb12, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hns2 => ?_)
    obtain ⟨Ta, hTaD, _, _, hActTa, hInfA⟩ := hIAOk hns2
    have hWA := ih.hWhnf true w2 ta Ta hpb2.inv' hTaD hActTa
    rcases hrWA : whnfKhm fuel true w2 ta with ⟨w3, wta⟩
    rw [hrWA] at hWA
    rw [prod_casesOn_mk_fs]
    obtain ⟨hpb3, hWAOk⟩ := hWA
    have hpb13 := hpb12.trans hpb3
    refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
      (fun _ => ⟨hpb13, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hchk3 => ?_)
    have ⟨hc31, hc33⟩ := Bool.or_eq_false_iff.mp hchk3
    have ⟨hns3, hct3F⟩ := Bool.or_eq_false_iff.mp hc31
    have hct3T : isConstTag (w3.arena.exprTag wta) = true := by
      cases hb : isConstTag (w3.arena.exprTag wta) with | true => rfl | false => rw [hb] at hct3F; exact Bool.noConfusion hct3F
    have hcid3 : w3.arena.exprArg0 wta = cidPUnit := by
      cases hb : (w3.arena.exprArg0 wta == cidPUnit) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (w3.arena.exprArg0 wta != cidPUnit) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at hc33; exact Bool.noConfusion hc33
    obtain ⟨Wta, hWtaD, _, _, _, hRedA⟩ := hWAOk hns3
    obtain ⟨usA, hWtaEq, _, _⟩ := hWtaD.const_inv hct3T
    have hIB := ih.hInfer true w3 b B hpb3.inv' (hB.mono hpb13.arenaExt) ((hpb13.activeExpr_iff B).mpr hActB)
    rcases hrIB : inferKhm fuel true w3 b with ⟨w4, tb⟩
    rw [hrIB] at hIB
    rw [prod_casesOn_mk_fs]
    obtain ⟨hpb4, hIBOk⟩ := hIB
    have hpb14 := hpb13.trans hpb4
    refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
      (fun _ => ⟨hpb14, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hns4 => ?_)
    obtain ⟨Tb, hTbD, _, _, hActTb, hInfB⟩ := hIBOk hns4
    have hWB := ih.hWhnf true w4 tb Tb hpb4.inv' hTbD hActTb
    rcases hrWB : whnfKhm fuel true w4 tb with ⟨w5, wtb⟩
    rw [hrWB] at hWB
    rw [prod_casesOn_mk_fs]
    obtain ⟨hpb5, hWBOk⟩ := hWB
    have hpb15 := hpb14.trans hpb5
    refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
      (fun _ => ⟨hpb15, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hchk5 => ?_)
    have ⟨hc51, hc53⟩ := Bool.or_eq_false_iff.mp hchk5
    have ⟨hns5, hct5F⟩ := Bool.or_eq_false_iff.mp hc51
    have hct5T : isConstTag (w5.arena.exprTag wtb) = true := by
      cases hb : isConstTag (w5.arena.exprTag wtb) with | true => rfl | false => rw [hb] at hct5F; exact Bool.noConfusion hct5F
    have hcid5 : w5.arena.exprArg0 wtb = cidPUnit := by
      cases hb : (w5.arena.exprArg0 wtb == cidPUnit) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (w5.arena.exprArg0 wtb != cidPUnit) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at hc53; exact Bool.noConfusion hc53
    obtain ⟨Wtb, hWtbD, _, _, _, hRedB⟩ := hWBOk hns5
    obtain ⟨usB, hWtbEq, _, _⟩ := hWtbD.const_inv hct5T
    extract_lets w6
    have hvis5 : w5.arena.env.consts.isVisibleAt cidPUnit w5.taskLimit = true := by
      rw [hpb15.tlEq, ← hpb1.tlEq, hpb15.arenaExt.env_eq_get, ← hpb1.arenaExt.env_eq_get]; exact hvisPU
    obtain ⟨hpb6, _, _, _, _⟩ := noteReadLim_workerInv hpb5.inv' (declLimit_succ_le_of_visible hvis5).2
    have hpb16 := hpb15.trans hpb6
    refine ⟨hpb16, fun _ lim caps hlim hcomp hcs => ?_⟩
    have hlim5 : w5.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb6.mrLe hlim
    have hlim4 : w4.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb5.mrLe hlim5
    have hlim3 : w3.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb4.mrLe hlim4
    have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim3
    obtain ⟨Ka, hInfKa, hKaLE⟩ := hInfA lim caps hlim2 (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
    obtain ⟨Wa0, hRedWa0, hWaLE⟩ := hRedA lim caps hlim3 (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)
    obtain ⟨Kb, hInfKb, hKbLE⟩ := hInfB lim caps hlim4 (hpb13.tcEq ▸ hcomp) (hpb13.arenaExt.env_eq_get ▸ hcs)
    obtain ⟨Wb0, hRedWb0, hWbLE⟩ := hRedB lim caps hlim5 (hpb14.tcEq ▸ hcomp) (hpb14.arenaExt.env_eq_get ▸ hcs)
    rw [hpb3.renCanon_eq hpb2.inv' hActTa] at hRedWa0
    rw [hpb5.renCanon_eq hpb4.inv' hActTb] at hRedWb0
    obtain ⟨Wa, hWaLE2, hRedWa⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedWa0 hKaLE.symm
    obtain ⟨Wb, hWbLE2, hRedWb⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedWb0 hKbLE.symm
    have hWtaRC : renCanon w3.fvars Wta = .const punitName usA := by
      rw [hWtaEq, hcid3, hpb13.arenaExt.env_eq_get,
          hw.envSim.pinnedRoles cidPUnit .punit (by decide)]; rfl
    have hWtbRC : renCanon w5.fvars Wtb = .const punitName usB := by
      rw [hWtbEq, hcid5, hpb15.arenaExt.env_eq_get,
          hw.envSim.pinnedRoles cidPUnit .punit (by decide)]; rfl
    rw [hWtaRC] at hWaLE
    rw [hWtbRC] at hWbLE
    have hWaC := hWaLE2.symm.trans hWaLE
    have hWbC := hWbLE2.symm.trans hWbLE
    cases hWaC with
    | @const _ usA' _ _ =>
      cases hWbC with
      | @const _ usB' _ _ =>
        have hcapPU' : capsHasPUnit caps = true :=
          capsCompatible_hasPUnit (hpb1.tcEq ▸ hcomp) hcapPU
        have huA : isUnitLikeTy (envAt lim) (.const punitName usA') = true := hcs.punit hcapPU' usA'
        have huB : isUnitLikeTy (envAt lim) (.const punitName usB') = true := hcs.punit hcapPU' usB'
        have hpb26 := (hpb3.trans hpb4).trans (hpb5.trans hpb6)
        have hpb46 := hpb5.trans hpb6
        rw [hpb26.activeDepth_eq,
            hpb26.renCanon_eq hpb2.inv' ((hpb12.activeExpr_iff A).mpr hActA),
            hpb46.renCanon_eq hpb4.inv' ((hpb14.activeExpr_iff B).mpr hActB)]
        rw [hpb3.activeDepth_eq] at hRedWa
        rw [(hpb3.trans hpb4).activeDepth_eq] at hInfKb
        rw [((hpb3.trans hpb4).trans hpb5).activeDepth_eq] at hRedWb
        exact .unitLike hInfKa hRedWa huA hInfKb hRedWb huB

private theorem checkTelescopeCertsKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (ty : ExprId) (argBase argCount k lastOverride : UInt32)
      (Ty : Expr .anon) (args : List (Expr .anon)),
      WorkerInv envAt w → ExprDenotes w.arena ty Ty → ActiveExpr w.fvars Ty →
      CertSlotsDenote w.arena w.wm w.fvars argBase argCount k lastOverride args →
      CheckTelescopeCertsPost envAt w Ty args k
        (checkTelescopeCertsKhm (fuel + 1) w ty argBase argCount k lastOverride) := by
  intro w ty argBase argCount k lastOverride Ty args hw hTy hActTy hSlots
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hEq w) ty) argBase) argCount) k) lastOverride]
  delta checkTelescopeCertsKhm._f
  conv => arg 6; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  refine ite_elim_fs (P := CheckTelescopeCertsPost envAt w Ty args k) (fun hle => ?_) (fun hlt => ?_)
  · have hack : argCount.toNat ≤ k.toNat := (u32Le_eq_true _ _).mp hle
    refine ⟨WorkerPostBase.refl hw, fun _ _ _ _ _ _ => ?_⟩
    rw [List.drop_of_length_le (by have := hSlots.lenEq; omega)]
    exact .nil
  · have hklt : k.toNat < argCount.toNat := by
      cases Nat.lt_or_ge k.toNat argCount.toNat with
      | inl h => exact h
      | inr h => rw [(u32Le_eq_true _ _).mpr h] at hlt; exact Bool.noConfusion hlt
    refine ite_elim_fs (P := CheckTelescopeCertsPost envAt w Ty args k)
      (fun _ => ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun htag => ?_)
    have htEq : w.arena.exprTag ty = etagForallE := by
      cases hb : (w.arena.exprTag ty == etagForallE) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (w.arena.exprTag ty != etagForallE) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at htag; exact Bool.noConfusion htag
    cases hTy with
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)
    | @forallE _ _ _ Dom Body _ _ ha0 ha1 hDomD hBodyD =>
      let mb : BinderMeta := { pw := decodePwCode8 (w.arena.exprPwCode ty) }
      extract_lets dom body arg pw
      obtain ⟨hActArg, hOvrD, hStkD⟩ := hSlots.slots k.toNat hklt (Nat.le_refl _)
      have hDomD' : ExprDenotes w.arena dom Dom := by dsimp only [dom]; rw [ha0]; exact hDomD
      have hBodyD' : ExprDenotes w.arena body Body := by dsimp only [body]; rw [ha1]; exact hBodyD
      have hArgD : ExprDenotes w.arena arg (args[k.toNat]'(by have := hSlots.lenEq; omega)) := by
        dsimp only [arg]
        have hkEq : UInt32.ofNat k.toNat = k := u32_eq_of_toNat_eq_fs (u32_ofNat_toNat_fs k.toNat_lt)
        cases hb : (lastOverride != nullHandle && k + (1 : UInt32) == argCount) with
        | true => rw [ite_true_fs]; exact hOvrD (by rwa [hkEq])
        | false =>
          rw [ite_false_fs]
          have ⟨_, hd⟩ := hStkD (by rwa [hkEq])
          rwa [hkEq] at hd
      have hActDom : ActiveExpr w.fvars Dom := hActTy.1
      have hActBody : ActiveExpr w.fvars Body := hActTy.2
      have hdropA : args.drop k.toNat = (args[k.toNat]'(by have := hSlots.lenEq; omega)) :: args.drop (k.toNat + 1) :=
        List.drop_eq_getElem_cons (by have := hSlots.lenEq; omega)
      have hkAdd : (k + (1 : UInt32)).toNat = k.toNat + 1 :=
        u32_add_toNat_fs (by have := argCount.toNat_lt; show k.toNat + 1 < 2 ^ 32; omega)
      have hRCForall : ∀ (t : ScopedFVarTable),
          renCanon t (.forallE Dom Body mb) = .forallE (renCanon t Dom) (renCanon t Body) mb := fun _ => rfl
      refine ite_elim_fs (P := CheckTelescopeCertsPost envAt w (.forallE Dom Body mb) args k)
        (fun hpwNev => ?_) (fun _ => ?_)
      · -- `.never` slot: `KhmCerts.skip`
        have hpwNevEq : pw = pwCodeNever := (beqU32_eq_true _ _).mp hpwNev
        have hmbNev : mb.pw.isNever = true := by
          dsimp only [mb]; dsimp only [pw] at hpwNevEq; rw [hpwNevEq]; decide
        have hi1 := wmInst1_sound 1024 w.arena w.wm body arg w.curEpoch hw.arenaInv hw.wmWF hBodyD' hArgD (by decide)
        rcases hri1 : wmInst1 1024 w.arena w.wm body arg w.curEpoch with ⟨a1, wm1, nextTy⟩
        rw [hri1] at hi1
        delta unfoldHeadOnce.match_1
        obtain ⟨hext1, hi1A, hwm1, haS1, haSp1, haC1, heSp1, heC1, heK1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, hNextOk⟩ := hi1
        have hpb1 : WorkerPostBase envAt w { w with arena := a1, wm := wm1 } :=
          ⟨hext1, hw.withArenaWm hext1 hi1A hwm1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
           haSp1, haC1, fun _ _ => by unfold WmArea.argAt; rw [haS1], hpSp1, hpC1,
           fun _ _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩, ⟨heSp1, heC1, heK1⟩⟩
        refine ite_elim_fs (P := CheckTelescopeCertsPost envAt w (.forallE Dom Body mb) args k)
          (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hns1 => ?_)
        have hNextD := hNextOk hns1
        have hZeta1 : zeta (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) =
            (zeta Body).instantiate1 (zeta (args[k.toNat]'(by have := hSlots.lenEq; omega))) 0 :=
          wmInst1_zeta_eq hw.arenaInv hBodyD' hArgD (by rw [hri1]; exact hns1)
        have hActNext : ActiveExpr w.fvars (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) :=
          fVarsOrdered_instantiate1 hActArg 0 hActBody
        have hSlots1 : CertSlotsDenote a1 wm1 w.fvars argBase argCount (k + (1 : UInt32)) lastOverride args := by
          have hm := hSlots.mono hpb1
          exact ⟨hm.lenEq, by rw [hkAdd]; omega, fun j hj hkj => hm.slots j hj (by rw [hkAdd] at hkj; omega)⟩
        have hRec := ih.hCerts { w with arena := a1, wm := wm1 } nextTy argBase argCount (k + (1 : UInt32)) lastOverride
          (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) args hpb1.inv' hNextD hActNext hSlots1
        rcases hrR : checkTelescopeCertsKhm fuel { w with arena := a1, wm := wm1 } nextTy argBase argCount (k + (1 : UInt32)) lastOverride with ⟨w2, ok2⟩
        rw [hrR] at hRec
        obtain ⟨hpb2, hRecOk⟩ := hRec
        refine ⟨hpb1.trans hpb2, fun hacc lim caps hlim hcomp hcs => ?_⟩
        have hC := hRecOk hacc lim caps hlim hcomp (hext1.env_eq_get ▸ hcs)
        rw [hdropA, List.map_cons, hRCForall]
        refine .skip rfl hmbNev ?_
        have hInstRC : (renCanon w2.fvars Body).instantiate1 (renCanon w2.fvars (args[k.toNat]'(by have := hSlots.lenEq; omega))) 0 =
            renCanon w2.fvars (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) := by
          unfold renCanon; rw [hZeta1, renFVarExpr_eq_renFV, renFVarExpr_eq_renFV, renFVarExpr_eq_renFV,
            Expr.renFV_instantiate1]
        rw [hInstRC, ← hkAdd]
        exact hC
      · -- Certified slot: `inferKhm true arg`, `defEqKhm ta dom`, `wmInst1`, recurse!
        have hI := ih.hInfer true w arg (args[k.toNat]'(by have := hSlots.lenEq; omega)) hw hArgD hActArg
        rcases hrI : inferKhm fuel true w arg with ⟨w1, ta⟩
        rw [hrI] at hI
        delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
        obtain ⟨hpb1, hIOk⟩ := hI
        refine ite_elim_fs (P := CheckTelescopeCertsPost envAt w (.forallE Dom Body mb) args k)
          (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hns1 => ?_)
        obtain ⟨Ta, hTaD, _, _, hActTa, hInfA⟩ := hIOk hns1
        have hDE := ih.hDefEq w1 ta dom Ta Dom hpb1.inv' hTaD (hDomD'.mono hpb1.arenaExt) hActTa
          ((hpb1.activeExpr_iff Dom).mpr hActDom)
        rcases hrDE : defEqKhm fuel w1 ta dom with ⟨w2, okEq⟩
        rw [hrDE] at hDE
        delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
        obtain ⟨hpb2, hDEOk⟩ := hDE
        have hpb12 := hpb1.trans hpb2
        refine ite_elim_fs (P := CheckTelescopeCertsPost envAt w (.forallE Dom Body mb) args k)
          (fun _ => ⟨hpb12, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hokEq => ?_)
        have hokEqT : okEq = acceptVerdict32 := by
          cases hb : (okEq == acceptVerdict32) with
          | true => exact (beqU32_eq_true _ _).mp hb
          | false =>
            have : (okEq != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
            rw [this] at hokEq; exact Bool.noConfusion hokEq
        have hi2 := wmInst1_sound 1024 w2.arena w2.wm body arg w2.curEpoch hpb2.inv'.arenaInv hpb2.inv'.wmWF
          (hBodyD'.mono hpb12.arenaExt) (hArgD.mono hpb12.arenaExt) (by decide)
        rcases hri2 : wmInst1 1024 w2.arena w2.wm body arg w2.curEpoch with ⟨a1, wm1, nextTy⟩
        rw [hri2] at hi2
        obtain ⟨hext3, hi3A, hwm3, haS3, haSp3, haC3, heSp3, heC3, heK3, hpSt3, hpFd3, hpMk3, hpSp3, hpC3, _, _, _, hNextOk⟩ := hi2
        have hpb3 : WorkerPostBase envAt w2 { w2 with arena := a1, wm := wm1 } :=
          ⟨hext3, hpb2.inv'.withArenaWm hext3 hi3A hwm3, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
           haSp3, haC3, fun _ _ => by unfold WmArea.argAt; rw [haS3], hpSp3, hpC3,
           fun _ _ => by rw [hpSt3, hpFd3, hpMk3]; exact ⟨rfl, rfl, rfl⟩, ⟨heSp3, heC3, heK3⟩⟩
        have hpb13 := hpb12.trans hpb3
        refine ite_elim_fs (P := CheckTelescopeCertsPost envAt w (.forallE Dom Body mb) args k)
          (fun _ => ⟨hpb13, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hns2 => ?_)
        have hNextD := hNextOk hns2
        have hZeta2 : zeta (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) =
            (zeta Body).instantiate1 (zeta (args[k.toNat]'(by have := hSlots.lenEq; omega))) 0 :=
          wmInst1_zeta_eq hpb2.inv'.arenaInv (hBodyD'.mono hpb12.arenaExt) (hArgD.mono hpb12.arenaExt)
            (by rw [hri2]; exact hns2)
        have hActNext : ActiveExpr w2.fvars (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) :=
          fVarsOrdered_instantiate1 ((hpb12.activeExpr_iff _).mpr hActArg) 0 ((hpb12.activeExpr_iff _).mpr hActBody)
        have hSlots3 : CertSlotsDenote a1 wm1 w2.fvars argBase argCount (k + (1 : UInt32)) lastOverride args := by
          have hm := hSlots.mono hpb13
          exact ⟨hm.lenEq, by rw [hkAdd]; omega, fun j hj hkj => hm.slots j hj (by rw [hkAdd] at hkj; omega)⟩
        have hRec := ih.hCerts { w2 with arena := a1, wm := wm1 } nextTy argBase argCount (k + (1 : UInt32)) lastOverride
          (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) args hpb3.inv' hNextD hActNext hSlots3
        rcases hrR : checkTelescopeCertsKhm fuel { w2 with arena := a1, wm := wm1 } nextTy argBase argCount (k + (1 : UInt32)) lastOverride with ⟨w3, ok3⟩
        rw [hrR] at hRec
        obtain ⟨hpb4, hRecOk⟩ := hRec
        have hpb14 := hpb13.trans hpb4
        refine ⟨hpb14, fun hacc lim caps hlim hcomp hcs => ?_⟩
        have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb4.mrLe hlim
        have hlim1 : w1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
        obtain ⟨Ka, hInfKa, hKaLE⟩ := hInfA lim caps hlim1 hcomp hcs
        have hDE2 := hDEOk hokEqT lim caps hlim2 (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
        have hC := hRecOk hacc lim caps hlim (hpb13.tcEq ▸ hcomp) (hpb13.arenaExt.env_eq_get ▸ hcs)
        have hpb34 := hpb3.trans hpb4
        have hpb24 := hpb2.trans hpb34
        rw [hdropA, List.map_cons, hRCForall,
            hpb24.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff _).mpr hActArg),
            hpb34.renCanon_eq hpb2.inv' ((hpb12.activeExpr_iff Dom).mpr hActDom)]
        rw [hpb2.renCanon_eq hpb1.inv' hActTa] at hDE2
        have hDEKa : KhmDefEq (envAt lim) w2.fvars.activeDepth.toNat Ka (renCanon w2.fvars Dom) :=
          khmDefEq_levelEquiv (hw.envSim.storeNoLetE lim) hDE2 hKaLE.symm
            (noLetE_levelEquiv_refl (renCanon_noLetE _ _))
        rw [hpb34.activeDepth_eq]
        rw [← hpb2.activeDepth_eq] at hInfKa
        have hInstRC : (renCanon w3.fvars Body).instantiate1
              (renCanon w1.fvars (args[k.toNat]'(by have := hSlots.lenEq; omega))) 0 =
            renCanon w3.fvars (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) := by
          rw [← hpb24.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff _).mpr hActArg)]
          unfold renCanon; rw [hZeta2, renFVarExpr_eq_renFV, renFVarExpr_eq_renFV, renFVarExpr_eq_renFV,
            Expr.renFV_instantiate1]
        refine .cert hInfKa hDEKa ?_
        rw [hInstRC, ← hkAdd, ← hpb34.activeDepth_eq]
        exact hC

/-! ### 5.3 Batch B2 Step Proofs (`whnfKhm`, `whnfResumeLoop`, `defEqKhm`, `tryFunEtaKhm`, `defEqLazyDeltaKhm`) -/

private theorem whnfResumeLoop_match3_elim_fs {R : Sort _} {P : R → Prop}
    {fD : ExprId → R} {fF : Unit → R} {fB : ExprId → ExprId → ExprId → UInt32 → UInt32 → R}
    {fP : ExprId → UInt32 → UInt32 → ExprId → UInt32 → UInt32 → R}
    {fI : ExprId → ExprId → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ExprId → ExprId → Bool → Bool → UInt32 → UInt32 → R}
    (s : WmStepRes)
    (hD : ∀ out, s = .done out → P (fD out))
    (hF : s = .fallback → P (fF ()))
    (hB : ∀ ty body arg ab pb, s = .needBeta ty body arg ab pb → P (fB ty body arg ab pb))
    (hP : ∀ ctorTy cBase cCount fVal oAB oPB, s = .needProjCert ctorTy cBase cCount fVal oAB oPB → P (fP ctorTy cBase cCount fVal oAB oPB))
    (hI : ∀ recTy ctorTy recArgBase majorIdx rulePrefix majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB,
      s = .needIotaCert recTy ctorTy recArgBase majorIdx rulePrefix majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB →
      P (fI recTy ctorTy recArgBase majorIdx rulePrefix majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB)) :
    P (whnfResumeLoop.match_3 (fun _ => R) s fD fF fB fP fI) := by
  cases s with
  | done out => exact hD out rfl
  | fallback => exact hF rfl
  | needBeta ty body arg ab pb => exact hB ty body arg ab pb rfl
  | needProjCert ctorTy cBase cCount fVal oAB oPB => exact hP ctorTy cBase cCount fVal oAB oPB rfl
  | needIotaCert a b c d e f g h i j k l m n => exact hI a b c d e f g h i j k l m n rfl

private theorem whnfKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (doDelta : Bool) (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
      WhnfKhmPost envAt w E (whnfKhm (fuel + 1) doDelta w e) := by
  intro doDelta w e E hw hE hAct
  obtain ⟨rest, hEq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq doDelta) w) e]
  delta whnfKhm._f
  conv => arg 4; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  have hSelfPost : WhnfKhmPost envAt w E (w, e) :=
    ⟨WorkerPostBase.refl hw, fun _ =>
      ⟨E, hE, fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hAct).2, hAct,
       fun _ _ _ _ _ => khmRedLE_C_refl (renCanon_noLetE _ _)⟩⟩
  have hFallPost : WhnfKhmPost envAt w E (w, fallbackSentinel32) :=
    ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  refine ite_elim_fs (P := WhnfKhmPost envAt w E) (fun _ => hFallPost) (fun _ => ?_)
  extract_lets t hit savedLim aBase pBase w0
  refine ite_elim_fs (P := WhnfKhmPost envAt w E) (fun _ => hSelfPost) (fun _ => ?_)
  refine ite_elim_fs (P := WhnfKhmPost envAt w E) (fun _ => hFallPost) (fun _ => ?_)
  refine ite_elim_fs (P := WhnfKhmPost envAt w E) (fun _ => hSelfPost) (fun _ => ?_)
  refine ite_elim_fs (P := WhnfKhmPost envAt w E) (fun hHitT => ?_) (fun _ => ?_)
  · -- Cache hit on `whnfC` or `whnfCoreC`
    have hHitSpec : hit.reqLim.toNat ≤ w.taskLimit.toNat ∧
        ∃ cp, capsCompatible cp w.taskCaps = true ∧
          WhnfCacheEntry envAt w.arena w.fvars e hit.val hit.reqLim cp := by
      dsimp only [hit] at hHitT ⊢
      cases doDelta with
      | true => rw [ite_true_fs] at hHitT ⊢; exact EpochMap32.getHit_sound hw.whnfInv e w.taskLimit w.taskCaps hHitT
      | false => rw [ite_false_fs] at hHitT ⊢; exact EpochMap32.getHit_sound hw.whnfCoreInv e w.taskLimit w.taskCaps hHitT
    obtain ⟨hReqLe, cp, hcpComp, hnsV, E0, Out, hE0, hOutD, _, hSub, hSelf, hRedE⟩ := hHitSpec
    obtain rfl := hE0.det hE
    obtain ⟨hpbN, haN, _, hfvN, hReqRec⟩ := noteReadLim_workerInv hw hReqLe
    refine ⟨hpbN, fun _ => ?_⟩
    rw [haN, hfvN]
    refine ⟨Out, hOutD, hSub, hSelf, fVarsOrdered_of_sub hAct hSub hSelf, fun lim caps hlim hcomp hcs => ?_⟩
    exact hRedE lim caps w.fvars.activeDepth.toNat (Nat.le_trans hReqRec hlim)
      (capsCompatible_trans hcpComp hcomp) hcs (activeExpr_renCanon_ordered hw.fvarValid hw.fvarChain hAct)
  · -- Cache miss: run `whnfResumeLoop` on `w0` with `maxReadLim := 0`
    have hw0 : WorkerInv envAt w0 := hw.withMaxReadLim (Nat.zero_le _)
    have hRes := ih.hWhnfRes doDelta w0 e aBase pBase aBase E [] id hw0 hE
      (ArgStackDenotes.nil (Nat.le_refl _)) (ProjStackDenotes.nil (Nat.le_refl _) (Nat.le_refl _)) hAct
    rcases hrRes : whnfResumeLoop fuel doDelta w0 e aBase pBase with ⟨w1, out⟩
    rw [hrRes] at hRes
    delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hext1, hw1, hfv1, hep1, htl1, htc1, _, haC1, hpC1, haK1, hpK1, hEnv1, hOk1⟩ := hRes
    have hMaxLe : (u32Max savedLim w1.maxReadLim).toNat ≤ w1.taskLimit.toNat :=
      u32Max_le_fs (htl1.symm ▸ hw.readLimLe) hw1.readLimLe
    refine ite_elim_fs (P := WhnfKhmPost envAt w E) (fun hSens => ?_) (fun hNs => ?_)
    · have hwmR : ((w1.wm.setArgSp aBase).setProjSp pBase).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hw1.wmWF (by rw [haC1]; exact hw.wmWF.1))
          (by dsimp only [WmArea.setArgSp]; rw [hpC1]; exact hw.wmWF.2.2.2.2.1)
      have hwF : WorkerInv envAt { w1 with wm := (w1.wm.setArgSp aBase).setProjSp pBase, maxReadLim := u32Max savedLim w1.maxReadLim } :=
        (hw1.withWm hwmR).withMaxReadLim hMaxLe
      exact ⟨⟨hext1, hwF, hfv1, hep1, htl1, htc1, (u32Max_spec_fs savedLim w1.maxReadLim).1,
              rfl, haC1, haK1, rfl, hpC1, hpK1, hEnv1⟩,
             fun h => by rw [hSens] at h; exact Bool.noConfusion h⟩
    · obtain ⟨haSp1, hpSp1, Out, hOutD, hSub, hSelf, hActOut, hRed1⟩ := hOk1 hNs
      extract_lets subReq w2
      have hCacheEntry : WhnfCacheEntry envAt w1.arena w1.fvars e out subReq w1.taskCaps := by
        refine ⟨hNs, E, Out, hE.mono hext1, hOutD, activeExpr_in_session hw1.fvarValid ((hfv1.activeExpr_iff E).mpr hAct),
                hSub, hSelf, fun lim c d hlim hcomp hcs hOrdD => ?_⟩
        have hRed0 := hRed1 lim c hlim (htc1 ▸ hcomp) (hext1.env_eq_get ▸ hcs)
        have hOrdA : FVarsOrdered (· < w1.fvars.activeDepth.toNat) (renCanon w1.fvars E) :=
          activeExpr_renCanon_ordered hw1.fvarValid hw1.fvarChain ((hfv1.activeExpr_iff E).mpr hAct)
        exact khmRedLE_C_lower_lift (EnvExt.refl _) (hw.envSim.storeClosed lim)
          (Nat.min_le_right d _) (Nat.min_le_left d _) (fVarsOrdered_min hOrdD hOrdA) hRed0
      have hw2Inv : WorkerInv envAt w2 := by
        dsimp only [w2]
        cases doDelta with
        | true =>
          rw [ite_true_fs]
          exact ⟨hw1.epNe0, hw1.arenaInv, hw1.wmWF, hw1.fvarValid, hw1.fvarChain, hw1.fvarEntries,
                 hw1.whnfCoreInv, EpochMap32.insert_inv hw1.whnfInv hCacheEntry,
                 hw1.inferInv, hw1.inferIOInv, hw1.defeqInv, hw1.lvlCacheInv,
                 hw1.envSim, hw1.capsSound, hMaxLe⟩
        | false =>
          rw [ite_false_fs]
          exact ⟨hw1.epNe0, hw1.arenaInv, hw1.wmWF, hw1.fvarValid, hw1.fvarChain, hw1.fvarEntries,
                 EpochMap32.insert_inv hw1.whnfCoreInv hCacheEntry, hw1.whnfInv,
                 hw1.inferInv, hw1.inferIOInv, hw1.defeqInv, hw1.lvlCacheInv,
                 hw1.envSim, hw1.capsSound, hMaxLe⟩
      have hw2Fields : w2.arena = w1.arena ∧ w2.wm = w1.wm ∧ w2.fvars = w1.fvars ∧
          w2.curEpoch = w1.curEpoch ∧ w2.taskLimit = w1.taskLimit ∧ w2.taskCaps = w1.taskCaps ∧
          w2.maxReadLim = u32Max savedLim subReq := by
        dsimp only [w2]
        cases doDelta with
        | true => rw [ite_true_fs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | false => rw [ite_false_fs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨ha2, hwm2, hfv2, hep2, htl2, htc2, hmr2⟩ := hw2Fields
      refine ⟨⟨ha2 ▸ hext1, hw2Inv, hfv2 ▸ hfv1, hep2.trans hep1, htl2.trans htl1, htc2.trans htc1,
               by rw [hmr2]; exact (u32Max_spec_fs savedLim subReq).1,
               by rw [hwm2]; exact haSp1, by rw [hwm2]; exact haC1,
               fun idx hidx => by rw [hwm2]; exact haK1 idx hidx,
               by rw [hwm2]; exact hpSp1, by rw [hwm2]; exact hpC1,
               fun idx hidx => by rw [hwm2]; exact hpK1 idx hidx,
               by rw [hwm2]; exact hEnv1⟩,
              fun _ => ?_⟩
      rw [ha2, hfv2]
      refine ⟨Out, hOutD, hSub, hSelf, hActOut, fun lim caps hlim hcomp hcs => ?_⟩
      rw [hmr2] at hlim
      exact hRed1 lim caps (Nat.le_trans (u32Max_spec_fs savedLim subReq).2.1 hlim) hcomp hcs

private theorem WhnfResumePost.prepend_step' {envAt : UInt32 → Env .anon}
    {w wMid : ConIxWorker} {rootArgBase projBase : UInt32} {Target Mid : Expr .anon}
    {res : ConIxWorker × ExprId}
    (hw : WorkerInv envAt w) (hwMid : WorkerInv envAt wMid) (hActT : ActiveExpr w.fvars Target)
    (hext : ArenaExt w.arena wMid.arena) (hfv : FVarSameActive w.fvars wMid.fvars)
    (hep : wMid.curEpoch = w.curEpoch) (htl : wMid.taskLimit = w.taskLimit) (htc : wMid.taskCaps = w.taskCaps)
    (hmr : w.maxReadLim.toNat ≤ wMid.maxReadLim.toNat)
    (haC : wMid.wm.argCap = w.wm.argCap) (hpC : wMid.wm.projCap = w.wm.projCap)
    (haK : ∀ idx : UInt32, idx.toNat < rootArgBase.toNat → wMid.wm.argAt idx = w.wm.argAt idx)
    (hpK : ∀ idx : Nat, idx < projBase.toNat →
      wMid.wm.projStruct.getD idx 0 = w.wm.projStruct.getD idx 0 ∧
      wMid.wm.projField.getD idx 0 = w.wm.projField.getD idx 0 ∧
      wMid.wm.projArgMark.getD idx 0 = w.wm.projArgMark.getD idx 0)
    (hEnv : WmEnvKept w.wm wMid.wm)
    (hSubMid : FVarsSub Mid Target)
    (hActMid : ActiveExpr wMid.fvars Mid)
    (hStep : ∀ (lim caps : UInt32),
      wMid.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w.taskCaps caps = true →
      CapsSound w.arena.env envAt lim caps →
      KhmRedLE_C (envAt lim) wMid.fvars.activeDepth.toNat (renCanon wMid.fvars Target) (renCanon wMid.fvars Mid))
    (hPost : WhnfResumePost envAt wMid rootArgBase projBase Mid res) :
    WhnfResumePost envAt w rootArgBase projBase Target res := by
  rcases res with ⟨w', out⟩
  obtain ⟨hext', hw', hfv', hep', htl', htc', hmr', haC', hpC', haK', hpK', hEnv', hOk'⟩ := hPost
  refine ⟨hext.trans hext', hw', hfv.trans hfv', hep'.trans hep, htl'.trans htl, htc'.trans htc,
          Nat.le_trans hmr hmr', haC'.trans haC, hpC'.trans hpC,
          fun idx hidx => (haK' idx hidx).trans (haK idx hidx),
          fun idx hidx =>
            ⟨(hpK' idx hidx).1.trans (hpK idx hidx).1,
             (hpK' idx hidx).2.1.trans (hpK idx hidx).2.1,
             (hpK' idx hidx).2.2.trans (hpK idx hidx).2.2⟩,
          hEnv.trans hEnv', fun hns => ?_⟩
  obtain ⟨haSp', hpSp', Out, hOutD, hSub', hSelf', hAct', hRed'⟩ := hOk' hns
  refine ⟨haSp', hpSp', Out, hOutD, fVarsSub_trans hSub' hSubMid, hSelf', hAct', fun lim caps hlim hcomp hcs => ?_⟩
  have h1 := hStep lim caps (Nat.le_trans hmr' hlim) hcomp hcs
  have h2 := hRed' lim caps hlim (htc ▸ hcomp) (hext.env_eq_get ▸ hcs)
  have hrcT : renCanon w'.fvars Target = renCanon wMid.fvars Target :=
    renCanon_sameActive hwMid.fvarValid (hep' ▸ hw'.fvarValid) hfv' ((hfv.activeExpr_iff Target).mpr hActT)
  have hrcM : renCanon w'.fvars Mid = renCanon wMid.fvars Mid :=
    renCanon_sameActive hwMid.fvarValid (hep' ▸ hw'.fvarValid) hfv' hActMid
  rw [hfv'.activeDepth_eq, hrcT]
  rw [hfv'.activeDepth_eq, hrcM] at h2
  exact khmRedLE_C_trans (hw.envSim.storeNoLetE lim) h1 h2

private theorem whnfResumeLoop_needIotaCert {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel)
    {doDelta : Bool} {w : ConIxWorker} {projBase rootArgBase : UInt32}
    {Target : Expr .anon} {st1 : WmState}
    {recTy ctorTy : ExprId} {recArgBase majorIdx : UInt32} (_rulePrefix : UInt32)
    {majArgBase ctorParams nfields : UInt32}
    {majPrep rhsApp : ExprId} {needParamsEq needIdxEq : Bool} {oAB oPB : UInt32}
    (hw : WorkerInv envAt w) (hActT : ActiveExpr w.fvars Target)
    (hext1 : ArenaExt w.arena st1.arena) (hst1 : WmFullStateInv envAt st1)
    (hep1 : st1.curEpoch = w.curEpoch) (htl1 : st1.taskLimit = w.taskLimit) (htc1 : st1.taskCaps = w.taskCaps)
    (hmr1 : w.maxReadLim.toNat ≤ st1.maxReadLim.toNat)
    (haC1 : st1.wm.argCap = w.wm.argCap) (hpC1 : st1.wm.projCap = w.wm.projCap)
    (haK1 : ∀ idx : UInt32, idx.toNat < rootArgBase.toNat → st1.wm.argAt idx = w.wm.argAt idx)
    (hpK1 : ∀ idx : Nat, idx < projBase.toNat →
      st1.wm.projStruct.getD idx 0 = w.wm.projStruct.getD idx 0 ∧
      st1.wm.projField.getD idx 0 = w.wm.projField.getD idx 0 ∧
      st1.wm.projArgMark.getD idx 0 = w.wm.projArgMark.getD idx 0)
    (hEnvRun : WmEnvKept w.wm st1.wm)
    (hsr1 :
      oPB = projBase ∧ rootArgBase.toNat ≤ oAB.toNat ∧ oAB.toNat ≤ recArgBase.toNat ∧
      recArgBase + (majorIdx + 1) = majArgBase ∧
      recArgBase.toNat + (majorIdx.toNat + 1) = majArgBase.toNat ∧
      ctorParams.toNat ≤ _rulePrefix.toNat ∧ _rulePrefix.toNat ≤ majorIdx.toNat ∧
      ctorParams.toNat + nfields.toNat < 2 ^ 32 ∧
      st1.wm.argSp.toNat = majArgBase.toNat + (ctorParams.toNat + nfields.toNat) ∧
      projBase.toNat ≤ st1.wm.projSp.toNat ∧
      ∃ (RecTy CtorTy MajPrep RhsApp : Expr .anon)
        (remRecArgs headRecArgs majArgs : List (Expr .anon)) (curCtx : Expr .anon → Expr .anon),
        ExprDenotes st1.arena recTy RecTy ∧
        ExprDenotes st1.arena ctorTy CtorTy ∧
        ExprDenotes st1.arena majPrep MajPrep ∧
        ExprDenotes st1.arena rhsApp RhsApp ∧
        headRecArgs.length = majorIdx.toNat + 1 ∧
        ArgStackDenotes st1.arena st1.wm oAB recArgBase remRecArgs ∧
        ArgStackDenotes st1.arena st1.wm recArgBase majArgBase headRecArgs ∧
        ArgStackDenotes st1.arena st1.wm majArgBase st1.wm.argSp majArgs ∧
        ProjStackDenotes st1.arena st1.wm projBase rootArgBase st1.wm.projSp oAB curCtx ∧
        (∀ S : Nat → Prop, FVarsOrdered S Target →
          FVarsOrdered S RecTy ∧ FVarsOrdered S CtorTy ∧ FVarsOrdered S MajPrep ∧
          (∀ a ∈ headRecArgs, FVarsOrdered S a) ∧ (∀ a ∈ majArgs, FVarsOrdered S a) ∧
          FVarsOrdered S (curCtx (Expr.mkAppN RhsApp remRecArgs))) ∧
        (needIdxEq = false →
          ∀ (lim caps : UInt32) (d : Nat),
            st1.maxReadLim.toNat ≤ lim.toNat →
            capsCompatible w.taskCaps caps = true →
            CapsSound w.arena.env envAt lim caps →
            KhmCerts (envAt lim) d true (zeta CtorTy) (majArgs.map zeta) →
            (needParamsEq = true →
              KhmDefEqList (envAt lim) d
                ((headRecArgs.take ctorParams.toNat).map zeta)
                ((majArgs.take ctorParams.toNat).map zeta)) →
            KhmCerts (envAt lim) d true (zeta RecTy)
              ((headRecArgs.take majorIdx.toNat ++ [MajPrep]).map zeta) →
            KhmRedLE (envAt lim) d Target (curCtx (Expr.mkAppN RhsApp remRecArgs)))) :
    let w1 := w.ofWmState st1
    WhnfResumePost envAt w rootArgBase projBase Target
      (if needIdxEq = true then
        ({ w1 with wm := (w1.wm.setArgSp oAB).setProjSp oPB }, fallbackSentinel32)
      else
        let recArgCount := majorIdx + 1
        let majArgCount := ctorParams + nfields
        whnfResumeLoop.match_1 (fun _ => ConIxWorker × ExprId)
          (checkTelescopeCertsKhm fuel w1 ctorTy majArgBase majArgCount 0 nullHandle) fun w2 okC =>
          if (okC != acceptVerdict32) = true then
            ({ w2 with wm := (w2.wm.setArgSp oAB).setProjSp oPB }, fallbackSentinel32)
          else
            whnfResumeLoop.match_1 (fun _ => ConIxWorker × ExprId)
              (if (!needParamsEq) = true then (w2, acceptVerdict32)
               else checkArgSlicesDefEq fuel w2 (majArgBase - 1) (majArgBase + majArgCount - 1) ctorParams.toNat 0)
              fun w3 okP =>
              if (okP != acceptVerdict32) = true then
                ({ w3 with wm := (w3.wm.setArgSp oAB).setProjSp oPB }, fallbackSentinel32)
              else
                whnfResumeLoop.match_1 (fun _ => ConIxWorker × ExprId)
                  (checkTelescopeCertsKhm fuel w3 recTy recArgBase recArgCount 0 majPrep) fun w4 okR =>
                  if (okR != acceptVerdict32) = true then
                    ({ w4 with wm := (w4.wm.setArgSp oAB).setProjSp oPB }, fallbackSentinel32)
                  else
                    let wmDone := w4.wm.setArgSp recArgBase
                    whnfResumeLoop fuel doDelta { w4 with wm := wmDone } rhsApp oAB oPB) := by
  intro w1
  have hw1 : WorkerInv envAt w1 := hw.ofWmState_inv hext1 hst1 hep1 htl1 htc1
  have hActT_occ : FVarsOrdered (OccFVarExpr Target) Target :=
    fVarsOrdered_iff_in_and_self.mpr ⟨fun _ h => h, (fVarsOrdered_iff_in_and_self.mp hActT).2⟩
  obtain ⟨hoPBEq, hoLo, hoLeRec, hrecAdd, hrecAddNat, hcpLeRP, hrpLeMI, hcpnf32, hspI, hpbLe,
          RecTy, CtorTy, MajPrep, RhsApp, remRecArgs, headRecArgs, majArgs, curCtx,
          hRecD, hCtorD, hMajD, hAppD, hHeadLen, hRemD, hHeadD, hMajArgsD, hProj1, hfvI, hIotaRed⟩ := hsr1
  subst oPB
  have hFailIota : ∀ (wX : ConIxWorker), WorkerPostBase envAt w1 wX →
      WhnfResumePost envAt w rootArgBase projBase Target
        ({ wX with wm := (wX.wm.setArgSp oAB).setProjSp projBase }, fallbackSentinel32) := by
    intro wX hpbX
    have hwmR : ((wX.wm.setArgSp oAB).setProjSp projBase).WellFormed :=
      WmArea.setProjSp_wf (WmArea.setArgSp_wf hpbX.inv'.wmWF (by rw [hpbX.argCapEq]; exact Nat.le_trans (by omega : oAB.toNat ≤ st1.wm.argSp.toNat) hst1.wmWF.1))
        (by dsimp only [WmArea.setArgSp]; rw [hpbX.projCapEq]; exact Nat.le_trans hpbLe hst1.wmWF.2.2.2.2.1)
    exact ⟨hext1.trans hpbX.arenaExt, hpbX.inv'.withWm hwmR, hpbX.fvarSame,
           hpbX.epEq, hpbX.tlEq, hpbX.tcEq, Nat.le_trans hmr1 hpbX.mrLe,
           hpbX.argCapEq.trans haC1, hpbX.projCapEq.trans hpC1,
           fun idx hidx => (hpbX.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx),
           fun idx hidx => by
             have ⟨q1, q2, q3⟩ := hpbX.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
             exact ⟨q1.trans (hpK1 idx hidx).1, q2.trans (hpK1 idx hidx).2.1, q3.trans (hpK1 idx hidx).2.2⟩,
           hEnvRun.trans hpbX.envKept,
           fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target)
    (fun _ => hFailIota w1 (WorkerPostBase.refl hw1)) (fun hniF => ?_)
  have ⟨hActRec, hActCtor, hActMaj, hActHead, hActMajArgs, hActMid⟩ :=
    hfvI (ActiveSet w.fvars) hActT
  have ⟨_, _, _, _, _, hOccMid⟩ :=
    hfvI (OccFVarExpr Target) hActT_occ
  have hSubMid : FVarsSub (curCtx (Expr.mkAppN RhsApp remRecArgs)) Target :=
    (fVarsSub_of_fVarsOrdered_in hOccMid).1
  extract_lets recArgCount majArgCount
  have hracNat : recArgCount.toNat = majorIdx.toNat + 1 :=
    u32_add_toNat_fs (by have := st1.wm.argSp.toNat_lt; show majorIdx.toNat + 1 < 2 ^ 32; omega)
  have hmacNat : majArgCount.toNat = ctorParams.toNat + nfields.toNat := u32_add_toNat_fs hcpnf32
  have hMajLen : majArgs.length = majArgCount.toNat := by have := hMajArgsD.2.2.1; omega
  have hSlotsC : CertSlotsDenote w1.arena w1.wm w1.fvars majArgBase majArgCount (0 : UInt32) nullHandle majArgs := by
    refine ⟨hMajLen, Nat.zero_le _, fun j hj _ => ?_⟩
    refine ⟨hActMajArgs _ (List.getElem_mem (hMajLen.symm ▸ hj)),
            fun h => by simp [nullHandle] at h, fun _ => ?_⟩
    have h1n : (1 : UInt32).toNat = 1 := rfl
    have hlt32 := st1.wm.argSp.toNat_lt
    have hadd : majArgBase + majArgCount = st1.wm.argSp :=
      u32_eq_of_toNat_eq_fs (by rw [u32_add_toNat_fs (by omega), hmacNat, hspI])
    have hidxLt : (majArgBase + majArgCount - (1 : UInt32) - UInt32.ofNat j).toNat < w1.wm.argSp.toNat := by
      rw [hadd]
      have hs1 : (st1.wm.argSp - (1 : UInt32)).toNat = st1.wm.argSp.toNat - 1 := u32_sub_toNat_fs (by omega)
      change _ < st1.wm.argSp.toNat
      rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega)]
      omega
    exact ⟨hidxLt, by rw [hadd]; exact hMajArgsD.2.2.2 j (hMajLen.symm ▸ hj)⟩
  have hCertC := ih.hCerts w1 ctorTy majArgBase majArgCount (0 : UInt32) nullHandle CtorTy majArgs
    hw1 hCtorD hActCtor hSlotsC
  rcases hrCC : checkTelescopeCertsKhm fuel w1 ctorTy majArgBase majArgCount (0 : UInt32) nullHandle with ⟨w2, okC⟩
  rw [hrCC] at hCertC
  delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb2, hCertCOk⟩ := hCertC
  refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target)
    (fun _ => hFailIota w2 hpb2) (fun hokC => ?_)
  have hokCT : okC = acceptVerdict32 := by
    cases hb : (okC == acceptVerdict32) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (okC != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hokC; exact Bool.noConfusion hokC
  have hPairP : ∃ w3 okP,
      (if (!needParamsEq) = true then (w2, acceptVerdict32)
       else checkArgSlicesDefEq fuel w2 (majArgBase - (1 : UInt32)) (majArgBase + majArgCount - (1 : UInt32)) ctorParams.toNat 0) = (w3, okP) ∧
      WorkerPostBase envAt w2 w3 ∧
      (okP = acceptVerdict32 → needParamsEq = true →
        ∀ (lim caps : UInt32), w3.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w2.taskCaps caps = true → CapsSound w2.arena.env envAt lim caps →
          KhmDefEqList (envAt lim) w3.fvars.activeDepth.toNat
            ((headRecArgs.take ctorParams.toNat).map (renCanon w3.fvars))
            ((majArgs.take ctorParams.toNat).map (renCanon w3.fvars))) := by
    cases needParamsEq with
    | false =>
      exact ⟨w2, acceptVerdict32, rfl, WorkerPostBase.refl hpb2.inv', fun _ h => Bool.noConfusion h⟩
    | true =>
      rw [Bool.not_true, ite_false_fs]
      have hSlotsPar : PairSlotsDenote w2.arena w2.wm w2.fvars
          (majArgBase - (1 : UInt32)) (majArgBase + majArgCount - (1 : UInt32)) ctorParams.toNat 0
          (headRecArgs.take ctorParams.toNat) (majArgs.take ctorParams.toNat) := by
        have hLen1 : (headRecArgs.take ctorParams.toNat).length = ctorParams.toNat := by
          rw [List.length_take, Nat.min_eq_left (by omega)]
        have hLen2 : (majArgs.take ctorParams.toNat).length = ctorParams.toNat := by
          rw [List.length_take, Nat.min_eq_left (by omega)]
        refine ⟨hLen1, hLen2, Nat.zero_le _, fun j hj _ => ?_⟩
        have h1n : (1 : UInt32).toNat = 1 := rfl
        have hlt32 := st1.wm.argSp.toNat_lt
        have hadd : majArgBase + majArgCount = st1.wm.argSp :=
          u32_eq_of_toNat_eq_fs (by rw [u32_add_toNat_fs (by omega), hmacNat, hspI])
        have hlt1 : (majArgBase - (1 : UInt32) - UInt32.ofNat j).toNat < w2.wm.argSp.toNat := by
          rw [hpb2.argSpEq]; change _ < st1.wm.argSp.toNat
          have hs1 : (majArgBase - (1 : UInt32)).toNat = majArgBase.toNat - 1 := u32_sub_toNat_fs (by omega)
          rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega)]
          omega
        have hlt2 : (majArgBase + majArgCount - (1 : UInt32) - UInt32.ofNat j).toNat < w2.wm.argSp.toNat := by
          rw [hadd, hpb2.argSpEq]; change _ < st1.wm.argSp.toNat
          have hs1 : (st1.wm.argSp - (1 : UInt32)).toNat = st1.wm.argSp.toNat - 1 := u32_sub_toNat_fs (by omega)
          rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega)]
          omega
        have hd1 := (hHeadD.2.2.2 j (by omega)).mono hpb2.arenaExt
        have hd2 := (hMajArgsD.2.2.2 j (by omega)).mono hpb2.arenaExt
        have hk1 := hpb2.argKept (majArgBase - (1 : UInt32) - UInt32.ofNat j) (by rw [← hpb2.argSpEq]; exact hlt1)
        have hk2 := hpb2.argKept (majArgBase + majArgCount - (1 : UInt32) - UInt32.ofNat j) (by rw [← hpb2.argSpEq]; exact hlt2)
        simp only [List.getElem_take]
        exact ⟨hlt1, hlt2, by rw [hk1]; exact hd1,
               (hpb2.activeExpr_iff _).mpr (hActHead _ (List.getElem_mem (by omega))),
               by rw [hk2, hadd]; exact hd2,
               (hpb2.activeExpr_iff _).mpr (hActMajArgs _ (List.getElem_mem (by omega)))⟩
      have hSl := ih.hSlices w2 (majArgBase - (1 : UInt32)) (majArgBase + majArgCount - (1 : UInt32))
        ctorParams.toNat 0 (headRecArgs.take ctorParams.toNat) (majArgs.take ctorParams.toNat) hpb2.inv' hSlotsPar
      rcases hrP : checkArgSlicesDefEq fuel w2 (majArgBase - (1 : UInt32)) (majArgBase + majArgCount - (1 : UInt32)) ctorParams.toNat 0 with ⟨w3, okP⟩
      rw [hrP] at hSl
      obtain ⟨hpb3, hSlOk⟩ := hSl
      exact ⟨w3, okP, rfl, hpb3, fun hacc _ lim caps hlim hcomp hcs => by
        simpa only [List.drop_zero] using hSlOk hacc lim caps hlim hcomp hcs⟩
  obtain ⟨w3, okP, hrP, hpb3, hParOk⟩ := hPairP
  rw [hrP, prod_casesOn_mk_fs]
  have hpb23 := hpb2.trans hpb3
  refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target)
    (fun _ => hFailIota w3 hpb23) (fun hokP => ?_)
  have hokPT : okP = acceptVerdict32 := by
    cases hb : (okP == acceptVerdict32) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (okP != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hokP; exact Bool.noConfusion hokP
  let recCertArgs := headRecArgs.take majorIdx.toNat ++ [MajPrep]
  have hSlotsR : CertSlotsDenote w3.arena w3.wm w3.fvars recArgBase recArgCount (0 : UInt32) majPrep recCertArgs := by
    have hLenR : recCertArgs.length = recArgCount.toNat := by
      dsimp only [recCertArgs]; rw [List.length_append, List.length_take, List.length_singleton, Nat.min_eq_left (by omega), hracNat]
    refine ⟨hLenR, Nat.zero_le _, fun j hj _ => ?_⟩
    have hjLt : j < majorIdx.toNat + 1 := by omega
    have h1n : (1 : UInt32).toNat = 1 := rfl
    have hlt32 := st1.wm.argSp.toNat_lt
    have hLastCond : (UInt32.ofNat j + (1 : UInt32) == recArgCount) = true ↔ j = majorIdx.toNat := by
      show beqU32 (UInt32.ofNat j + (1 : UInt32)) recArgCount = true ↔ j = majorIdx.toNat
      rw [beqU32_eq_true]
      constructor
      · intro heq
        have h1 := congrArg UInt32.toNat heq
        rw [u32_add_toNat_fs (by rw [u32_ofNat_toNat_fs (by omega)]; omega),
            u32_ofNat_toNat_fs (by omega), hracNat] at h1
        omega
      · intro heq; subst heq
        apply u32_eq_of_toNat_eq_fs
        rw [u32_add_toNat_fs (by rw [u32_ofNat_toNat_fs (by omega)]; omega),
            u32_ofNat_toNat_fs (by omega), hracNat]; rfl
    have hActSlot : ActiveExpr w3.fvars (recCertArgs[j]'(hLenR.symm ▸ hj)) := by
      dsimp only [recCertArgs]
      by_cases hjm : j < majorIdx.toNat
      · rw [List.getElem_append_left (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact hjm), List.getElem_take]
        exact (hpb23.activeExpr_iff _).mpr (hActHead _ (List.getElem_mem (by omega)))
      · have hjEq : j = majorIdx.toNat := by omega
        subst hjEq
        rw [List.getElem_append_right (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact Nat.le_refl _)]
        simp only [List.length_take, Nat.min_eq_left (by omega : majorIdx.toNat ≤ headRecArgs.length),
                   Nat.sub_self, List.getElem_cons_zero]
        exact (hpb23.activeExpr_iff _).mpr hActMaj
    refine ⟨hActSlot, fun ht => ?_, fun hf => ?_⟩
    · have ⟨_, hlast⟩ := (Bool.and_eq_true _ _).mp ht
      have hjEq : j = majorIdx.toNat := hLastCond.mp hlast
      subst hjEq
      dsimp only [recCertArgs]
      rw [List.getElem_append_right (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact Nat.le_refl _)]
      simp only [List.length_take, Nat.min_eq_left (by omega : majorIdx.toNat ≤ headRecArgs.length),
                 Nat.sub_self, List.getElem_cons_zero]
      exact hMajD.mono hpb23.arenaExt
    · have hneNull : (majPrep != nullHandle) = true := (bneU32_eq_true _ _).mpr hMajD.ne_null
      have hnotLast : j ≠ majorIdx.toNat := fun heq => by
        have : (majPrep != nullHandle && UInt32.ofNat j + (1 : UInt32) == recArgCount) = true :=
          (Bool.and_eq_true _ _).mpr ⟨hneNull, hLastCond.mpr heq⟩
        rw [this] at hf; exact Bool.noConfusion hf
      have hjm : j < majorIdx.toNat := by omega
      have hidxLt : (recArgBase + recArgCount - (1 : UInt32) - UInt32.ofNat j).toNat < w3.wm.argSp.toNat := by
        rw [show recArgBase + recArgCount = majArgBase from hrecAdd, hpb23.argSpEq]
        change _ < st1.wm.argSp.toNat
        have hs1 : (majArgBase - (1 : UInt32)).toNat = majArgBase.toNat - 1 := u32_sub_toNat_fs (by omega)
        rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega)]
        omega
      refine ⟨hidxLt, ?_⟩
      dsimp only [recCertArgs]
      rw [List.getElem_append_left (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact hjm), List.getElem_take,
          hpb23.argKept _ (by rw [← hpb23.argSpEq]; exact hidxLt), show recArgBase + recArgCount = majArgBase from hrecAdd]
      exact (hHeadD.2.2.2 j (by omega)).mono hpb23.arenaExt
  have hCertR := ih.hCerts w3 recTy recArgBase recArgCount (0 : UInt32) majPrep RecTy recCertArgs
    hpb3.inv' (hRecD.mono hpb23.arenaExt) ((hpb23.activeExpr_iff RecTy).mpr hActRec) hSlotsR
  rcases hrCR : checkTelescopeCertsKhm fuel w3 recTy recArgBase recArgCount (0 : UInt32) majPrep with ⟨w4, okR⟩
  rw [hrCR] at hCertR
  rw [prod_casesOn_mk_fs]
  obtain ⟨hpb4, hCertROk⟩ := hCertR
  have hpb24 := hpb23.trans hpb4
  refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target)
    (fun _ => hFailIota w4 hpb24) (fun hokR => ?_)
  have hokRT : okR = acceptVerdict32 := by
    cases hb : (okR == acceptVerdict32) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (okR != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hokR; exact Bool.noConfusion hokR
  extract_lets wmDone
  have hwmDoneWF : wmDone.WellFormed :=
    WmArea.setArgSp_wf hpb4.inv'.wmWF (by rw [hpb24.argCapEq]; exact Nat.le_trans (by omega : recArgBase.toNat ≤ st1.wm.argSp.toNat) hst1.wmWF.1)
  let wMid := { w4 with wm := wmDone }
  have hwMid : WorkerInv envAt wMid := hpb4.inv'.withWm hwmDoneWF
  have hRemMid : ArgStackDenotes w4.arena wmDone oAB wmDone.argSp remRecArgs :=
    (hRemD.mono hpb24.arenaExt).agree (Nat.le_refl _)
      (fun idx hidx => hpb24.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega))
  have hProjMid : ProjStackDenotes w4.arena wmDone projBase rootArgBase wmDone.projSp oAB curCtx := by
    change ProjStackDenotes w4.arena wmDone projBase rootArgBase w4.wm.projSp oAB curCtx
    rw [hpb24.projSpEq]
    exact (hProj1.mono hpb24.arenaExt).agree
      (by change st1.wm.projSp.toNat ≤ w4.wm.projSp.toNat; rw [hpb24.projSpEq]; exact Nat.le_refl _) hoLeRec
      (fun idx hidx => hpb24.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega))
      (fun idx hidx => hpb24.projKept idx hidx)
  have hRec := ih.hWhnfRes doDelta wMid rhsApp oAB projBase rootArgBase RhsApp remRecArgs curCtx
    hwMid (hAppD.mono hpb24.arenaExt) hRemMid hProjMid ((hpb24.activeExpr_iff _).mpr hActMid)
  refine WhnfResumePost.prepend_step' hw hwMid hActT (hext1.trans hpb24.arenaExt) hpb24.fvarSame
    hpb24.epEq hpb24.tlEq hpb24.tcEq (Nat.le_trans hmr1 hpb24.mrLe)
    (hpb24.argCapEq.trans haC1) (hpb24.projCapEq.trans hpC1)
    (fun idx hidx => (hpb24.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx))
    (fun idx hidx => by
      have ⟨q1, q2, q3⟩ := hpb24.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
      exact ⟨q1.trans (hpK1 idx hidx).1, q2.trans (hpK1 idx hidx).2.1, q3.trans (hpK1 idx hidx).2.2⟩)
    (hEnvRun.trans hpb24.envKept) hSubMid ((hpb24.activeExpr_iff _).mpr hActMid)
    (fun lim caps hlim hcomp hcs => ?_) hRec
  have hlim3 : w3.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb4.mrLe hlim
  have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim3
  have hlim1 : st1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
  have hCC := hCertCOk hokCT lim caps hlim2 hcomp (hext1.env_eq_get ▸ hcs)
  rw [show (0 : UInt32).toNat = 0 from rfl, List.drop_zero] at hCC
  have hpb34 := hpb3.trans hpb4
  have hCC4 : KhmCerts (envAt lim) w4.fvars.activeDepth.toNat true (renCanon w4.fvars CtorTy) (majArgs.map (renCanon w4.fvars)) := by
    rw [hpb34.activeDepth_eq, hpb34.renCanon_eq hpb2.inv' ((hpb2.activeExpr_iff CtorTy).mpr hActCtor)]
    have hmap : majArgs.map (renCanon w4.fvars) = majArgs.map (renCanon w2.fvars) :=
      List.map_congr_left (fun a ha => hpb34.renCanon_eq hpb2.inv' ((hpb2.activeExpr_iff a).mpr (hActMajArgs a ha)))
    rw [hmap]; exact hCC
  have hCCRaw := khmCerts_from_canon (hw.envSim.storeClosed lim) hpb4.inv'.fvarValid hpb4.inv'.fvarChain
    ((hpb24.activeExpr_iff CtorTy).mpr hActCtor)
    (fun a ha => (hpb24.activeExpr_iff a).mpr (hActMajArgs a ha)) hCC4
  have hCR := hCertROk hokRT lim caps hlim (hpb23.tcEq ▸ hcomp) ((hext1.trans hpb23.arenaExt).env_eq_get ▸ hcs)
  rw [show (0 : UInt32).toNat = 0 from rfl, List.drop_zero] at hCR
  have hActRecCert : ∀ a ∈ recCertArgs, ActiveExpr w4.fvars a := by
    intro a ha; dsimp only [recCertArgs] at ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact (hpb24.activeExpr_iff a).mpr (hActHead a (List.mem_of_mem_take h1))
    · rw [List.mem_singleton] at h2; subst a; exact (hpb24.activeExpr_iff MajPrep).mpr hActMaj
  have hCRRaw := khmCerts_from_canon (hw.envSim.storeClosed lim) hpb4.inv'.fvarValid hpb4.inv'.fvarChain
    ((hpb24.activeExpr_iff RecTy).mpr hActRec) hActRecCert hCR
  have hParRaw : needParamsEq = true →
      KhmDefEqList (envAt lim) w4.fvars.nextFVarId.toNat
        ((headRecArgs.take ctorParams.toNat).map zeta) ((majArgs.take ctorParams.toNat).map zeta) := by
    intro hnpT
    have hP3 := hParOk hokPT hnpT lim caps hlim3 (hpb2.tcEq ▸ hcomp) ((hext1.trans hpb2.arenaExt).env_eq_get ▸ hcs)
    have hP4 : KhmDefEqList (envAt lim) w4.fvars.activeDepth.toNat
        ((headRecArgs.take ctorParams.toNat).map (renCanon w4.fvars))
        ((majArgs.take ctorParams.toNat).map (renCanon w4.fvars)) := by
      rw [hpb4.activeDepth_eq]
      have hm1 : (headRecArgs.take ctorParams.toNat).map (renCanon w4.fvars) =
          (headRecArgs.take ctorParams.toNat).map (renCanon w3.fvars) :=
        List.map_congr_left (fun a ha => hpb4.renCanon_eq hpb3.inv' ((hpb23.activeExpr_iff a).mpr (hActHead a (List.mem_of_mem_take ha))))
      have hm2 : (majArgs.take ctorParams.toNat).map (renCanon w4.fvars) =
          (majArgs.take ctorParams.toNat).map (renCanon w3.fvars) :=
        List.map_congr_left (fun a ha => hpb4.renCanon_eq hpb3.inv' ((hpb23.activeExpr_iff a).mpr (hActMajArgs a (List.mem_of_mem_take ha))))
      rw [hm1, hm2]; exact hP3
    exact khmDefEqList_from_canon (hw.envSim.storeClosed lim) hpb4.inv'.fvarValid hpb4.inv'.fvarChain
      (fun a ha => (hpb24.activeExpr_iff a).mpr (hActHead a (List.mem_of_mem_take ha)))
      (fun a ha => (hpb24.activeExpr_iff a).mpr (hActMajArgs a (List.mem_of_mem_take ha))) hP4
  have hRedRaw := hIotaRed hniF lim caps w4.fvars.nextFVarId.toNat hlim1 hcomp hcs hCCRaw hParRaw hCRRaw
  exact khmRedLE_to_canon (hw.envSim.storeClosed lim) hpb4.inv'.fvarValid hpb4.inv'.fvarChain
    ((hpb24.activeExpr_iff Target).mpr hActT) hRedRaw

private theorem whnfResumeLoop_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (doDelta : Bool) (w : ConIxWorker) (cur : ExprId)
      (argBase projBase rootArgBase : UInt32)
      (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena cur Cur →
      ArgStackDenotes w.arena w.wm argBase w.wm.argSp args →
      ProjStackDenotes w.arena w.wm projBase rootArgBase w.wm.projSp argBase ctx →
      ActiveExpr w.fvars (ctx (Expr.mkAppN Cur args)) →
      WhnfResumePost envAt w rootArgBase projBase (ctx (Expr.mkAppN Cur args))
        (whnfResumeLoop (fuel + 1) doDelta w cur argBase projBase) := by
  intro doDelta w cur argBase projBase rootArgBase Cur args ctx hw hcur hargs hproj hActT
  obtain ⟨rest, _, hEq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun (congrFun (congrFun hEq doDelta) w) cur) argBase) projBase]
  refine unfold_brec_step_fs (M := FastBrecM)
    (P := WhnfResumePost envAt w rootArgBase projBase (ctx (Expr.mkAppN Cur args)))
    (fun m bm => whnfResumeLoop._f m bm doDelta w cur argBase projBase) (fun m bm hm hbm => ?_)
  delta whnfResumeLoop._f
  refine whnfKhm_match3_elim_fs (M := FastBrecM)
    (P := WhnfResumePost envAt w rootArgBase projBase (ctx (Expr.mkAppN Cur args)))
    m (fun n b' hm' hb' => ?_) (hm ▸ Nat.succ_ne_zero fuel)
  cases hm; cases hm'; cases hbm; cases hb'
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  let Target := ctx (Expr.mkAppN Cur args)
  extract_lets st0
  have hRun := wmRunLoop_sound (fuel := fuel) (doDelta := doDelta) (allowZeta := false)
    hw.toWmState_inv hcur hargs hproj
  have hEnvRun := wmRunLoop_preserves_env fuel doDelta false st0 cur argBase projBase
  rcases hrRun : wmRunLoop fuel doDelta false st0 cur argBase projBase with ⟨st1, stepRes⟩
  rw [hrRun] at hRun hEnvRun
  delta whnfResumeLoop.match_5; rw [prod_casesOn_mk_fs]
  obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, haK1, hpK1, hsr1⟩ := hRun
  let w1 := w.ofWmState st1
  have hw1 : WorkerInv envAt w1 := hw.ofWmState_inv hext1 hst1 hep1 htl1 htc1
  have hActT_occ : FVarsOrdered (OccFVarExpr Target) Target :=
    fVarsOrdered_iff_in_and_self.mpr ⟨fun _ h => h, (fVarsOrdered_iff_in_and_self.mp hActT).2⟩
  refine whnfResumeLoop_match3_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target) stepRes
    ?_ ?_ ?_ ?_ ?_
  · intro out hs; subst hs
    obtain ⟨haSp1, hpSp1, Out, hOutD, hOutOrd, hRed1⟩ := hsr1
    refine ⟨hext1, hw1, FVarSameActive.refl _, rfl, rfl, rfl, hmr1, haC1, hpC1, haK1, hpK1, hEnvRun,
            fun _ => ?_⟩
    have hOutAct : ActiveExpr w.fvars Out := hOutOrd _ hActT
    have ⟨hOutSub, hOutSelf⟩ := fVarsSub_of_fVarsOrdered_in (hOutOrd _ hActT_occ)
    refine ⟨haSp1, hpSp1, Out, hOutD, hOutSub, hOutSelf, hOutAct, fun lim caps hlim hcomp hcs => ?_⟩
    exact khmRedLE_to_canon (hw.envSim.storeClosed lim) hw.fvarValid hw.fvarChain hActT
      (hRed1 lim caps w.fvars.nextFVarId.toNat hlim hcomp hcs)
  · intro hs; subst hs
    have hpb := hproj.bounds
    have hwmR : ((w1.wm.setArgSp argBase).setProjSp projBase).WellFormed :=
      WmArea.setProjSp_wf (WmArea.setArgSp_wf hw1.wmWF (by change argBase.toNat ≤ st1.wm.argCap.toNat; rw [haC1]; exact Nat.le_trans hpb.2.2.2 hw.wmWF.1))
        (by dsimp only [WmArea.setArgSp]; change projBase.toNat ≤ st1.wm.projCap.toNat; rw [hpC1]; exact Nat.le_trans (Nat.le_trans hpb.1 hpb.2.1) hw.wmWF.2.2.2.2.1)
    exact ⟨hext1, hw1.withWm hwmR, FVarSameActive.refl _, rfl, rfl, rfl, hmr1, haC1, hpC1, haK1, hpK1, hEnvRun,
           fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  · intro ty body arg ab pb hs; subst hs
    obtain ⟨hpbEq, habLo, habLe, hpbLe, Dom, Body, Arg, remArgs, curCtx,
            hDomD, hBodyD, hArgD, hRemD, hProj1, hfvB, hBetaRed⟩ := hsr1
    subst pb
    have ⟨hActDom, hActBody, hActArg, hActWrap⟩ := hfvB (ActiveSet w.fvars) hActT
    have ⟨_, hOccBody, hOccArg, hOccWrap⟩ := hfvB (OccFVarExpr Target) hActT_occ
    have hI := ih.hInfer true (w.ofWmState st1) arg Arg hw1 hArgD hActArg
    rcases hrI : inferKhm fuel true (w.ofWmState st1) arg with ⟨w2, ta⟩
    rw [hrI] at hI
    delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb2, hIOk⟩ := hI
    have hFailBeta : ∀ (wX : ConIxWorker) (aX : ConIxArena) (wmX : WmArea),
        WorkerPostBase envAt w1 wX → ArenaExt wX.arena aX → ArenaInv aX → wmX.WellFormed →
        wmX.argCap = wX.wm.argCap → wmX.projCap = wX.wm.projCap →
        (∀ idx : UInt32, idx.toNat < rootArgBase.toNat → wmX.argAt idx = wX.wm.argAt idx) →
        (∀ idx : Nat, idx < projBase.toNat →
          wmX.projStruct.getD idx 0 = wX.wm.projStruct.getD idx 0 ∧
          wmX.projField.getD idx 0 = wX.wm.projField.getD idx 0 ∧
          wmX.projArgMark.getD idx 0 = wX.wm.projArgMark.getD idx 0) →
        WmEnvKept wX.wm wmX →
        WhnfResumePost envAt w rootArgBase projBase Target
          ({ wX with arena := aX, wm := (wmX.setArgSp ab).setProjSp projBase }, fallbackSentinel32) := by
      intro wX aX wmX hpbX hextX hiX hwmX haCX hpCX haKX hpKX hEnvX
      have hwmR : ((wmX.setArgSp ab).setProjSp projBase).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hwmX (by rw [haCX, hpbX.argCapEq]; exact Nat.le_trans habLe hst1.wmWF.1))
          (by dsimp only [WmArea.setArgSp]; rw [hpCX, hpbX.projCapEq]; exact Nat.le_trans hpbLe hst1.wmWF.2.2.2.2.1)
      exact ⟨(hext1.trans hpbX.arenaExt).trans hextX, (hpbX.inv'.withArenaWm hextX hiX hwmR), hpbX.fvarSame,
             hpbX.epEq, hpbX.tlEq, hpbX.tcEq, Nat.le_trans hmr1 hpbX.mrLe,
             (haCX.trans hpbX.argCapEq).trans haC1, (hpCX.trans hpbX.projCapEq).trans hpC1,
             fun idx hidx => by
               change wmX.argAt idx = w.wm.argAt idx
               rw [haKX idx hidx, hpbX.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)]
               exact haK1 idx hidx,
             fun idx hidx => by
               dsimp only [WmArea.setArgSp, WmArea.setProjSp]
               have ⟨p1, p2, p3⟩ := hpKX idx hidx
               have ⟨q1, q2, q3⟩ := hpbX.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
               exact ⟨p1.trans (q1.trans (hpK1 idx hidx).1),
                      p2.trans (q2.trans (hpK1 idx hidx).2.1),
                      p3.trans (q3.trans (hpK1 idx hidx).2.2)⟩,
             (hEnvRun.trans hpbX.envKept).trans hEnvX,
             fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
    refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target)
      (fun _ => hFailBeta w2 w2.arena w2.wm hpb2 (ArenaExt.refl _) hpb2.inv'.arenaInv hpb2.inv'.wmWF
        rfl rfl (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl⟩) (WmEnvKept.refl _)) (fun hns2 => ?_)
    obtain ⟨Ta, hTaD, _, _, hActTa, hInfA⟩ := hIOk hns2
    have hDE := ih.hDefEq w2 ta ty Ta Dom hpb2.inv' hTaD (hDomD.mono hpb2.arenaExt) hActTa
      ((hpb2.activeExpr_iff Dom).mpr hActDom)
    rcases hrDE : defEqKhm fuel w2 ta ty with ⟨w3, okEq⟩
    rw [hrDE] at hDE
    delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb3, hDEOk⟩ := hDE
    have hpb23 := hpb2.trans hpb3
    refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target)
      (fun _ => hFailBeta w3 w3.arena w3.wm hpb23 (ArenaExt.refl _) hpb3.inv'.arenaInv hpb3.inv'.wmWF
        rfl rfl (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl⟩) (WmEnvKept.refl _)) (fun hokEq => ?_)
    have hokEqT : okEq = acceptVerdict32 := by
      cases hb : (okEq == acceptVerdict32) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (okEq != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at hokEq; exact Bool.noConfusion hokEq
    have hi1 := wmInst1_sound 1024 w3.arena w3.wm body arg w3.curEpoch hpb3.inv'.arenaInv hpb3.inv'.wmWF
      (hBodyD.mono hpb23.arenaExt) (hArgD.mono hpb23.arenaExt) (by decide)
    rcases hri1 : wmInst1 1024 w3.arena w3.wm body arg w3.curEpoch with ⟨a1, wm1, red⟩
    rw [hri1] at hi1
    delta unfoldHeadOnce.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hextI, hiA1, hwm1, haS1, haSp1, haC1', heSp1, heC1, heK1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1', _, _, _, hRedOk⟩ := hi1
    refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target)
      (fun _ => hFailBeta w3 a1 wm1 hpb23 hextI hiA1 hwm1 haC1' hpC1'
        (fun _ _ => by unfold WmArea.argAt; rw [haS1])
        (fun _ _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩) ⟨heSp1, heC1, heK1⟩)
      (fun hnsR => ?_)
    have hRedD := hRedOk hnsR
    have hZetaB : zeta (Body.instantiate1 Arg 0) = (zeta Body).instantiate1 (zeta Arg) 0 :=
      wmInst1_zeta_eq hpb3.inv'.arenaInv (hBodyD.mono hpb23.arenaExt) (hArgD.mono hpb23.arenaExt)
        (by rw [hri1]; exact hnsR)
    let Mid := curCtx (Expr.mkAppN (Body.instantiate1 Arg 0) remArgs)
    have hActMid : ActiveExpr w.fvars Mid :=
      hActWrap (Body.instantiate1 Arg 0) (fVarsOrdered_instantiate1 hActArg 0 hActBody)
    have hOccMid : FVarsOrdered (OccFVarExpr Target) Mid :=
      hOccWrap (Body.instantiate1 Arg 0) (fVarsOrdered_instantiate1 hOccArg 0 hOccBody)
    have hSubMid : FVarsSub Mid Target := (fVarsSub_of_fVarsOrdered_in hOccMid).1
    let wMid := { w3 with arena := a1, wm := wm1 }
    have hwMid : WorkerInv envAt wMid := hpb3.inv'.withArenaWm hextI hiA1 hwm1
    have hRemMid : ArgStackDenotes a1 wm1 ab wm1.argSp remArgs := by
      rw [haSp1, hpb23.argSpEq]
      exact (hRemD.mono (hpb23.arenaExt.trans hextI)).agree (by rw [haSp1, hpb23.argSpEq]; exact Nat.le_refl _)
        (fun idx hidx => by unfold WmArea.argAt; rw [haS1]; exact hpb23.argKept idx hidx)
    have hProjMid : ProjStackDenotes a1 wm1 projBase rootArgBase wm1.projSp ab curCtx := by
      rw [hpSp1, hpb23.projSpEq]
      exact (hProj1.mono (hpb23.arenaExt.trans hextI)).agree
        (by rw [hpSp1, hpb23.projSpEq]; exact Nat.le_refl _)
        (by rw [haSp1, hpb23.argSpEq]; exact habLe)
        (fun idx hidx => by unfold WmArea.argAt; rw [haS1]; exact hpb23.argKept idx (Nat.lt_of_lt_of_le hidx habLe))
        (fun idx hidx => by rw [hpSt1, hpFd1, hpMk1]; exact hpb23.projKept idx hidx)
    have hRec := ih.hWhnfRes doDelta wMid red ab projBase rootArgBase (Body.instantiate1 Arg 0) remArgs curCtx
      hwMid hRedD hRemMid hProjMid ((hpb23.activeExpr_iff Mid).mpr hActMid)
    refine WhnfResumePost.prepend_step' hw hwMid hActT ((hext1.trans hpb23.arenaExt).trans hextI) hpb23.fvarSame
      hpb23.epEq hpb23.tlEq hpb23.tcEq (Nat.le_trans hmr1 hpb23.mrLe)
      ((haC1'.trans hpb23.argCapEq).trans haC1) ((hpC1'.trans hpb23.projCapEq).trans hpC1)
      (fun idx hidx => by
        change wm1.argAt idx = w.wm.argAt idx
        unfold WmArea.argAt; rw [haS1]
        exact (hpb23.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx))
      (fun idx hidx => by
        change wm1.projStruct.getD idx 0 = _ ∧ _ ∧ _
        rw [hpSt1, hpFd1, hpMk1]
        have ⟨q1, q2, q3⟩ := hpb23.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
        exact ⟨q1.trans (hpK1 idx hidx).1, q2.trans (hpK1 idx hidx).2.1, q3.trans (hpK1 idx hidx).2.2⟩)
      ((hEnvRun.trans hpb23.envKept).trans ⟨heSp1, heC1, heK1⟩)
      hSubMid ((hpb23.activeExpr_iff Mid).mpr hActMid) (fun lim caps hlim hcomp hcs => ?_) hRec
    have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim
    have hlim1 : st1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
    obtain ⟨Ka, hInfKa, hKaLE⟩ := hInfA lim caps hlim2 hcomp (hext1.env_eq_get ▸ hcs)
    have hDE3 := hDEOk hokEqT lim caps hlim (hpb2.tcEq ▸ hcomp) ((hext1.trans hpb2.arenaExt).env_eq_get ▸ hcs)
    rw [hpb3.renCanon_eq hpb2.inv' hActTa] at hDE3
    have hDEKa : KhmDefEq (envAt lim) w3.fvars.activeDepth.toNat Ka (renCanon w3.fvars Dom) :=
      khmDefEq_levelEquiv (hw.envSim.storeNoLetE lim) hDE3 hKaLE.symm (noLetE_levelEquiv_refl (renCanon_noLetE _ _))
    have hInfKa3 : KhmInfer (envAt lim) .io w3.fvars.activeDepth.toNat (renCanon w3.fvars Arg) Ka := by
      rw [hpb3.activeDepth_eq, hpb3.renCanon_eq hpb2.inv' ((hpb2.activeExpr_iff Arg).mpr hActArg)]
      exact hInfKa
    have hKaOrd : FVarsOrdered (· < w3.fvars.activeDepth.toNat) Ka :=
      khmInfer_fVarsOrdered (hw.envSim.storeClosed lim) hInfKa3 (fun _ h => h)
        (activeExpr_renCanon_ordered hpb3.inv'.fvarValid hpb3.inv'.fvarChain ((hpb23.activeExpr_iff Arg).mpr hActArg))
    have hInfRaw := khmInfer_from_canon (hw.envSim.storeClosed lim) hpb3.inv'.fvarValid hpb3.inv'.fvarChain
      ((hpb23.activeExpr_iff Arg).mpr hActArg) hInfKa3
    have hDERaw := khmDefEq_from_canon_left (hw.envSim.storeClosed lim) hpb3.inv'.fvarValid hpb3.inv'.fvarChain
      hKaOrd ((hpb23.activeExpr_iff Dom).mpr hActDom) hDEKa
    have hRedRaw := hBetaRed lim caps w3.fvars.nextFVarId.toNat (Ka.renFV (invCanonShift w3.fvars))
      hlim1 hcomp hcs hInfRaw hDERaw hZetaB
    exact khmRedLE_to_canon (hw.envSim.storeClosed lim) hpb3.inv'.fvarValid hpb3.inv'.fvarChain
      ((hpb23.activeExpr_iff Target).mpr hActT) hRedRaw
  · intro ctorTy cBase cCount fVal oAB oPB hs; subst hs
    obtain ⟨hoPBEq, hoLo, hoLeC, hspC, hpbLe, CtorTy, FVal, cArgs, outerArgs, curCtx,
            hCtorD, hFValD, hcArgsD, hOuterArgsD, hProj1, hfvP, hProjRed⟩ := hsr1
    subst oPB
    have ⟨hActCtor, hActCArgs, hActMid⟩ := hfvP (ActiveSet w.fvars) hActT
    have ⟨_, _, hOccMid⟩ := hfvP (OccFVarExpr Target) hActT_occ
    have hSubMid : FVarsSub (curCtx (Expr.mkAppN FVal outerArgs)) Target :=
      (fVarsSub_of_fVarsOrdered_in hOccMid).1
    have hSlotsP : CertSlotsDenote w1.arena w1.wm w1.fvars cBase cCount (0 : UInt32) nullHandle cArgs := by
      have hcLen : cArgs.length = cCount.toNat := by have := hcArgsD.2.2.1; omega
      refine ⟨hcLen, Nat.zero_le _, fun j hj _ => ?_⟩
      refine ⟨hActCArgs _ (List.getElem_mem (hcLen.symm ▸ hj)),
              fun h => by simp [nullHandle] at h, fun _ => ?_⟩
      have h1n : (1 : UInt32).toNat = 1 := rfl
      have hlt32 := st1.wm.argSp.toNat_lt
      have hidxEq : cBase + cCount - (1 : UInt32) - UInt32.ofNat j = st1.wm.argSp - (1 : UInt32) - UInt32.ofNat j := by
        have hadd : cBase + cCount = st1.wm.argSp := u32_eq_of_toNat_eq_fs (by rw [u32_add_toNat_fs (by omega), hspC])
        rw [hadd]
      have hidxLt : (cBase + cCount - (1 : UInt32) - UInt32.ofNat j).toNat < w1.wm.argSp.toNat := by
        rw [hidxEq]
        have hs1 : (st1.wm.argSp - (1 : UInt32)).toNat = st1.wm.argSp.toNat - 1 := u32_sub_toNat_fs (by omega)
        change _ < st1.wm.argSp.toNat
        rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega)]
        omega
      exact ⟨hidxLt, by rw [hidxEq]; exact hcArgsD.2.2.2 j (hcLen.symm ▸ hj)⟩
    have hCerts := ih.hCerts (w.ofWmState st1) ctorTy cBase cCount (0 : UInt32) nullHandle CtorTy cArgs hw1 hCtorD hActCtor hSlotsP
    rcases hrC : checkTelescopeCertsKhm fuel (w.ofWmState st1) ctorTy cBase cCount (0 : UInt32) nullHandle with ⟨w2, okCerts⟩
    rw [hrC] at hCerts
    delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb2, hCertsOk⟩ := hCerts
    let wmPop := w2.wm.setArgSp cBase
    have hwmPopWF : wmPop.WellFormed :=
      WmArea.setArgSp_wf hpb2.inv'.wmWF (by rw [hpb2.argCapEq]; exact Nat.le_trans (by omega : cBase.toNat ≤ st1.wm.argSp.toNat) hst1.wmWF.1)
    refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target) (fun _ => ?_) (fun hokC => ?_)
    · have hwmR : ((wmPop.setArgSp oAB).setProjSp projBase).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hwmPopWF (by change oAB.toNat ≤ w2.wm.argCap.toNat; rw [hpb2.argCapEq]; exact Nat.le_trans (by omega : oAB.toNat ≤ st1.wm.argSp.toNat) hst1.wmWF.1))
          (by dsimp only [WmArea.setArgSp]; change projBase.toNat ≤ w2.wm.projCap.toNat; rw [hpb2.projCapEq]; exact Nat.le_trans hpbLe hst1.wmWF.2.2.2.2.1)
      exact ⟨hext1.trans hpb2.arenaExt, hpb2.inv'.withWm hwmR, hpb2.fvarSame,
             hpb2.epEq, hpb2.tlEq, hpb2.tcEq, Nat.le_trans hmr1 hpb2.mrLe,
             hpb2.argCapEq.trans haC1, hpb2.projCapEq.trans hpC1,
             fun idx hidx => by
               change w2.wm.argAt idx = w.wm.argAt idx
               exact (hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx),
             fun idx hidx => by
               have ⟨q1, q2, q3⟩ := hpb2.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
               exact ⟨q1.trans (hpK1 idx hidx).1, q2.trans (hpK1 idx hidx).2.1, q3.trans (hpK1 idx hidx).2.2⟩,
             hEnvRun.trans hpb2.envKept,
             fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
    · have hokCT : okCerts = acceptVerdict32 := by
        cases hb : (okCerts == acceptVerdict32) with
        | true => exact (beqU32_eq_true _ _).mp hb
        | false =>
          have : (okCerts != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
          rw [this] at hokC; exact Bool.noConfusion hokC
      let wMid := { w2 with wm := wmPop }
      have hwMid : WorkerInv envAt wMid := hpb2.inv'.withWm hwmPopWF
      have hOuterMid : ArgStackDenotes w2.arena wmPop oAB wmPop.argSp outerArgs :=
        (hOuterArgsD.mono hpb2.arenaExt).agree (Nat.le_refl _)
          (fun idx hidx => hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega))
      have hProjMid : ProjStackDenotes w2.arena wmPop projBase rootArgBase wmPop.projSp oAB curCtx := by
        change ProjStackDenotes w2.arena wmPop projBase rootArgBase w2.wm.projSp oAB curCtx
        rw [hpb2.projSpEq]
        exact (hProj1.mono hpb2.arenaExt).agree
          (by change st1.wm.projSp.toNat ≤ w2.wm.projSp.toNat; rw [hpb2.projSpEq]; exact Nat.le_refl _) hoLeC
          (fun idx hidx => hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega))
          (fun idx hidx => hpb2.projKept idx hidx)
      have hRec := ih.hWhnfRes doDelta wMid fVal oAB projBase rootArgBase FVal outerArgs curCtx
        hwMid (hFValD.mono hpb2.arenaExt) hOuterMid hProjMid ((hpb2.activeExpr_iff _).mpr hActMid)
      refine WhnfResumePost.prepend_step' hw hwMid hActT (hext1.trans hpb2.arenaExt) hpb2.fvarSame
        hpb2.epEq hpb2.tlEq hpb2.tcEq (Nat.le_trans hmr1 hpb2.mrLe)
        (hpb2.argCapEq.trans haC1) (hpb2.projCapEq.trans hpC1)
        (fun idx hidx => (hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx))
        (fun idx hidx => by
          have ⟨q1, q2, q3⟩ := hpb2.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
          exact ⟨q1.trans (hpK1 idx hidx).1, q2.trans (hpK1 idx hidx).2.1, q3.trans (hpK1 idx hidx).2.2⟩)
        (hEnvRun.trans hpb2.envKept) hSubMid ((hpb2.activeExpr_iff _).mpr hActMid)
        (fun lim caps hlim hcomp hcs => ?_) hRec
      have hC2 := hCertsOk hokCT lim caps hlim hcomp (hext1.env_eq_get ▸ hcs)
      rw [show (0 : UInt32).toNat = 0 from rfl, List.drop_zero] at hC2
      have hCRaw := khmCerts_from_canon (hw.envSim.storeClosed lim) hpb2.inv'.fvarValid hpb2.inv'.fvarChain
        ((hpb2.activeExpr_iff CtorTy).mpr hActCtor)
        (fun a ha => (hpb2.activeExpr_iff a).mpr (hActCArgs a ha)) hC2
      have hRedRaw := hProjRed lim caps w2.fvars.nextFVarId.toNat (Nat.le_trans hpb2.mrLe hlim) hcomp hcs hCRaw
      exact khmRedLE_to_canon (hw.envSim.storeClosed lim) hpb2.inv'.fvarValid hpb2.inv'.fvarChain
        ((hpb2.activeExpr_iff Target).mpr hActT) hRedRaw
  · intro recTy ctorTy recArgBase majorIdx _rulePrefix
      majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB hs; subst hs
    exact whnfResumeLoop_needIotaCert ih _rulePrefix hw hActT hext1 hst1 hep1 htl1 htc1 hmr1 haC1 hpC1 haK1 hpK1 hEnvRun hsr1

private theorem defEqKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
      ActiveExpr w.fvars A → ActiveExpr w.fvars B →
      DefEqKhmPost envAt w A B (defEqKhm (fuel + 1) w a b) := by
  intro w a b A B hw hA hB hActA hActB
  obtain ⟨rest, _, _, _, hEq, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq w) a) b]
  delta defEqKhm._f
  conv => arg 5; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
    (fun _ => ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun _ => ?_)
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hab => ?_) (fun _ => ?_)
  · obtain rfl := (beqU32_eq_true _ _).mp hab
    obtain rfl := hA.det hB
    exact ⟨WorkerPostBase.refl hw, fun _ _ _ _ _ _ => .refl⟩
  · have hPF1 := checkProofFastVisible_sound hw hA
    rcases hrPF1 : checkProofFastVisible w a with ⟨wF1, pf1⟩
    rw [hrPF1] at hPF1
    delta inferCoreKhm.match_5; rw [prod_casesOn_mk_fs]
    obtain ⟨hpbF1, haF1, hwmF1, hfvF1, hpf1Ok⟩ := hPF1
    have hPairF2 : ∃ wF2 pf2,
        (if pf1 = true then checkProofFastVisible wF1 b else (wF1, false)) = (wF2, pf2) ∧
        WorkerPostBase envAt wF1 wF2 ∧ wF2.arena = wF1.arena ∧ wF2.wm = wF1.wm ∧ wF2.fvars = wF1.fvars ∧
        (pf2 = true → pf1 = true ∧ ∀ lim : UInt32, wF2.maxReadLim.toNat ≤ lim.toNat →
          isProofFast (envAt lim).find? (renCanon wF1.fvars B) = true) := by
      cases pf1 with
      | false => exact ⟨wF1, false, rfl, WorkerPostBase.refl hpbF1.inv', rfl, rfl, rfl, fun h => Bool.noConfusion h⟩
      | true =>
        have hPF2 := checkProofFastVisible_sound hpbF1.inv' (hB.mono hpbF1.arenaExt)
        rcases hrPF2 : checkProofFastVisible wF1 b with ⟨wF2, pf2⟩
        rw [hrPF2] at hPF2
        obtain ⟨hpbF2, haF2, hwmF2, hfvF2, hpf2Ok⟩ := hPF2
        exact ⟨wF2, pf2, rfl, hpbF2, haF2, hwmF2, hfvF2, fun ht => ⟨rfl, hpf2Ok ht⟩⟩
    obtain ⟨wF2, pf2, hrPF2, hpbF2, haF2, hwmF2, hfvF2, hpf2Ok⟩ := hPairF2
    rw [hrPF2, prod_fst_mk_fs, prod_snd_mk_fs]
    have hpbF12 := hpbF1.trans hpbF2
    extract_lets key hit savedLim w0
    refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hpf2T => ?_) (fun _ => ?_)
    · obtain ⟨hpf1T, hpfB⟩ := hpf2Ok hpf2T
      refine ⟨hpbF12, fun _ lim caps hlim _ _ => ?_⟩
      rw [hfvF2, hfvF1]
      exact .proofFast (hpf1Ok hpf1T lim (Nat.le_trans hpbF2.mrLe hlim)) (hfvF1 ▸ hpfB lim hlim)
    · refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hHitT => ?_) (fun _ => ?_)
      · have ⟨hIsHit, hValAcc⟩ := (Bool.and_eq_true _ _).mp hHitT
        have hValEq : hit.val = acceptVerdict32 := (beqU32_eq_true _ _).mp hValAcc
        have ⟨hReqLe, cp, hcpComp, hEntry⟩ :=
          EpochMap64.getHit_sound hpbF12.inv'.defeqInv key wF2.taskLimit wF2.taskCaps hIsHit
        obtain ⟨x, y, X, Y, hKeyEq, hXD, hYD, _, _, hDe⟩ := hEntry hValEq
        have hKeyMask : key &&& keyMask63 = key := packDefEqKey_and_keyMask63 a b
        rw [hKeyMask] at hKeyEq
        have hCases := packDefEqKey_cases a b
        have hAF2 : ExprDenotes wF2.arena a A := hA.mono hpbF12.arenaExt
        have hBF2 : ExprDenotes wF2.arena b B := hB.mono hpbF12.arenaExt
        have hActAF2 : ActiveExpr wF2.fvars A := (hpbF12.activeExpr_iff A).mpr hActA
        have hActBF2 : ActiveExpr wF2.fvars B := (hpbF12.activeExpr_iff B).mpr hActB
        obtain ⟨hpbN, _, _, hfvN, hReqRec⟩ := noteReadLim_workerInv hpbF12.inv' hReqLe
        refine ⟨hpbF12.trans hpbN, fun _ lim caps hlim hcomp hcs => ?_⟩
        rw [hfvN]
        have hlimR : hit.reqLim.toNat ≤ lim.toNat := Nat.le_trans hReqRec hlim
        have hcpC : capsCompatible cp caps = true := capsCompatible_trans hcpComp (hpbF12.tcEq ▸ hcomp)
        have hcsF2 : CapsSound wF2.arena.env envAt lim caps := hpbF12.arenaExt.env_eq_get ▸ hcs
        rcases hCases with hAB | hBA
        · have hPP : packPair30 a b = packPair30 x y := hAB.symm.trans hKeyEq
          obtain ⟨rfl, rfl⟩ := packPair30_denotes_eq hpbF12.inv'.arenaInv hAF2 hBF2 hXD hYD hPP
          exact hDe lim caps wF2.fvars.activeDepth.toNat hlimR hcpC hcsF2
            (activeExpr_renCanon_ordered hpbF12.inv'.fvarValid hpbF12.inv'.fvarChain hActAF2)
            (activeExpr_renCanon_ordered hpbF12.inv'.fvarValid hpbF12.inv'.fvarChain hActBF2)
        · have hPP : packPair30 b a = packPair30 x y := hBA.symm.trans hKeyEq
          obtain ⟨rfl, rfl⟩ := packPair30_denotes_eq hpbF12.inv'.arenaInv hBF2 hAF2 hXD hYD hPP
          exact .symm (hDe lim caps wF2.fvars.activeDepth.toNat hlimR hcpC hcsF2
            (activeExpr_renCanon_ordered hpbF12.inv'.fvarValid hpbF12.inv'.fvarChain hActBF2)
            (activeExpr_renCanon_ordered hpbF12.inv'.fvarValid hpbF12.inv'.fvarChain hActAF2))
      · have hw0 : WorkerInv envAt w0 := hpbF12.inv'.withMaxReadLim (Nat.zero_le _)
        have hCore := ih.hDefEqCore w0 a b A B hw0 (hA.mono hpbF12.arenaExt) (hB.mono hpbF12.arenaExt)
          ((hpbF12.activeExpr_iff A).mpr hActA) ((hpbF12.activeExpr_iff B).mpr hActB)
        rcases hrCore : defEqCoreKhm fuel w0 a b with ⟨w1, verdict⟩
        rw [hrCore] at hCore
        delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
        obtain ⟨hpb1, hCoreOk⟩ := hCore
        have hMaxLe : (u32Max savedLim w1.maxReadLim).toNat ≤ w1.taskLimit.toNat :=
          u32Max_le_fs (hpb1.tlEq.symm ▸ hpbF12.inv'.readLimLe) hpb1.inv'.readLimLe
        refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hAcc => ?_) (fun _ => ?_)
        · have hAccEq : verdict = acceptVerdict32 := (beqU32_eq_true _ _).mp hAcc
          extract_lets subReq w2
          have hEntry : DefEqCacheEntry envAt w1.arena w1.fvars (key &&& keyMask63) acceptVerdict32 subReq w1.taskCaps := by
            intro _
            rw [packDefEqKey_and_keyMask63 a b]
            have hActA1 : ActiveExpr w1.fvars A := (hpb1.activeExpr_iff A).mpr ((hpbF12.activeExpr_iff A).mpr hActA)
            have hActB1 : ActiveExpr w1.fvars B := (hpb1.activeExpr_iff B).mpr ((hpbF12.activeExpr_iff B).mpr hActB)
            have hOrdA1 := activeExpr_renCanon_ordered hpb1.inv'.fvarValid hpb1.inv'.fvarChain hActA1
            have hOrdB1 := activeExpr_renCanon_ordered hpb1.inv'.fvarValid hpb1.inv'.fvarChain hActB1
            rcases packDefEqKey_cases a b with hAB | hBA
            · refine ⟨a, b, A, B, hAB, hA.mono (hpbF12.arenaExt.trans hpb1.arenaExt),
                      hB.mono (hpbF12.arenaExt.trans hpb1.arenaExt),
                      activeExpr_in_session hpb1.inv'.fvarValid hActA1,
                      activeExpr_in_session hpb1.inv'.fvarValid hActB1,
                      fun lim c d hlim hcomp hcs hOrdAD hOrdBD => ?_⟩
              have hDE1 := hCoreOk hAccEq lim c hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
              exact khmDefEq_lower_lift (EnvExt.refl _) (hw.envSim.storeClosed lim)
                (Nat.min_le_right d _) (Nat.min_le_left d _)
                (fVarsOrdered_min hOrdAD hOrdA1) (fVarsOrdered_min hOrdBD hOrdB1) hDE1
            · refine ⟨b, a, B, A, hBA, hB.mono (hpbF12.arenaExt.trans hpb1.arenaExt),
                      hA.mono (hpbF12.arenaExt.trans hpb1.arenaExt),
                      activeExpr_in_session hpb1.inv'.fvarValid hActB1,
                      activeExpr_in_session hpb1.inv'.fvarValid hActA1,
                      fun lim c d hlim hcomp hcs hOrdBD hOrdAD => ?_⟩
              have hDE1 := hCoreOk hAccEq lim c hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
              exact .symm (khmDefEq_lower_lift (EnvExt.refl _) (hw.envSim.storeClosed lim)
                (Nat.min_le_right d _) (Nat.min_le_left d _)
                (fVarsOrdered_min hOrdAD hOrdA1) (fVarsOrdered_min hOrdBD hOrdB1) hDE1)
          have hw2Inv : WorkerInv envAt w2 :=
            ⟨hpb1.inv'.epNe0, hpb1.inv'.arenaInv, hpb1.inv'.wmWF, hpb1.inv'.fvarValid, hpb1.inv'.fvarChain,
             hpb1.inv'.fvarEntries, hpb1.inv'.whnfCoreInv, hpb1.inv'.whnfInv, hpb1.inv'.inferInv,
             hpb1.inv'.inferIOInv, EpochMap64.insert_inv hpb1.inv'.defeqInv hEntry,
             hpb1.inv'.lvlCacheInv, hpb1.inv'.envSim, hpb1.inv'.capsSound, hMaxLe⟩
          have hpb02 : WorkerPostBase envAt wF2 w2 :=
            ⟨hpb1.arenaExt, hw2Inv, hpb1.fvarSame, hpb1.epEq, hpb1.tlEq, hpb1.tcEq,
             (u32Max_spec_fs savedLim subReq).1, hpb1.argSpEq, hpb1.argCapEq, hpb1.argKept,
             hpb1.projSpEq, hpb1.projCapEq, hpb1.projKept, hpb1.envKept⟩
          refine ⟨hpbF12.trans hpb02, fun _ lim caps hlim hcomp hcs => ?_⟩
          exact hCoreOk hAccEq lim caps (Nat.le_trans (u32Max_spec_fs savedLim subReq).2.1 hlim)
            (hpbF12.tcEq ▸ hcomp) (hpbF12.arenaExt.env_eq_get ▸ hcs)
        · have hwF : WorkerInv envAt { w1 with maxReadLim := u32Max savedLim w1.maxReadLim } :=
            hpb1.inv'.withMaxReadLim hMaxLe
          have hpb0F : WorkerPostBase envAt wF2 { w1 with maxReadLim := u32Max savedLim w1.maxReadLim } :=
            ⟨hpb1.arenaExt, hwF, hpb1.fvarSame, hpb1.epEq, hpb1.tlEq, hpb1.tcEq,
             (u32Max_spec_fs savedLim w1.maxReadLim).1, hpb1.argSpEq, hpb1.argCapEq, hpb1.argKept,
             hpb1.projSpEq, hpb1.projCapEq, hpb1.projKept, hpb1.envKept⟩
          exact ⟨hpbF12.trans hpb0F, fun h => absurd h acceptVerdict_ne_fallback_fs⟩

private theorem tryFunEtaKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (lamId other : ExprId)
      (Ty1 Body1 B : Expr .anon) (mb1 : BinderMeta),
      WorkerInv envAt w →
      ExprDenotes w.arena lamId (.lam Ty1 Body1 mb1) →
      ExprDenotes w.arena other B →
      ActiveExpr w.fvars (.lam Ty1 Body1 mb1) → ActiveExpr w.fvars B →
      DefEqKhmPost envAt w (.lam Ty1 Body1 mb1) B (tryFunEtaKhm (fuel + 1) w lamId other) := by
  intro w lamId other Ty1 Body1 B mb1 hw hLam hB hActLam hActB
  obtain ⟨rest, _, _, _, _, _, _, hEq, _, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq w) lamId) other]
  delta tryFunEtaKhm._f
  conv => arg 5; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  cases hLam with
  | @lam _ _ _ _ _ _ _ ha0 ha1 hTy1D hBody1D =>
    extract_lets ty1 body1 pw1
    have hTy1D' : ExprDenotes w.arena ty1 Ty1 := by dsimp only [ty1]; rw [ha0]; exact hTy1D
    have hBody1D' : ExprDenotes w.arena body1 Body1 := by dsimp only [body1]; rw [ha1]; exact hBody1D
    have hActTy1 : ActiveExpr w.fvars Ty1 := hActLam.1
    have hActBody1 : ActiveExpr w.fvars Body1 := hActLam.2
    have hIB := ih.hInfer true w other B hw hB hActB
    rcases hrIB : inferKhm fuel true w other with ⟨w1, tb⟩
    rw [hrIB] at hIB
    delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb1, hIBOk⟩ := hIB
    refine ite_elim_fs (P := DefEqKhmPost envAt w (.lam Ty1 Body1 { pw := decodePwCode8 (w.arena.exprPwCode lamId) }) B)
      (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hns1 => ?_)
    obtain ⟨Tb, hTbD, _, _, hActTb, hInfB⟩ := hIBOk hns1
    have hWT := ih.hWhnf true w1 tb Tb hpb1.inv' hTbD hActTb
    rcases hrWT : whnfKhm fuel true w1 tb with ⟨w2, wtb⟩
    rw [hrWT] at hWT
    rw [prod_casesOn_mk_fs]
    obtain ⟨hpb2, hWTOk⟩ := hWT
    have hpb12 := hpb1.trans hpb2
    refine ite_elim_fs (P := DefEqKhmPost envAt w (.lam Ty1 Body1 { pw := decodePwCode8 (w.arena.exprPwCode lamId) }) B)
      (fun _ => ⟨hpb12, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hchk2 => ?_)
    have ⟨hns2, hneF⟩ := Bool.or_eq_false_iff.mp hchk2
    have htagF : w2.arena.exprTag wtb = etagForallE := by
      cases hb : (w2.arena.exprTag wtb == etagForallE) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (w2.arena.exprTag wtb != etagForallE) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at hneF; exact Bool.noConfusion hneF
    obtain ⟨Wtb, hWtbD, _, _, hActWtb, hRedWtb⟩ := hWTOk hns2
    cases hWtbD with
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htagF] at ht; exact absurd ht (by decide)
    | @forallE _ _ _ Ty2 Cod2 _ _ ha20 _ hTy2D _ =>
      extract_lets ty2 pw2
      have hTy2D' : ExprDenotes w2.arena ty2 Ty2 := by dsimp only [ty2]; rw [ha20]; exact hTy2D
      refine ite_elim_fs (P := DefEqKhmPost envAt w (.lam Ty1 Body1 { pw := decodePwCode8 (w.arena.exprPwCode lamId) }) B)
        (fun _ => ⟨hpb12, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hpwChk => ?_)
      have ⟨_, hpwNe⟩ := Bool.or_eq_false_iff.mp hpwChk
      have hpwEq : pw1 = pw2 := by
        cases hb : (pw1 == pw2) with
        | true => exact (beqU32_eq_true _ _).mp hb
        | false =>
          have : (pw1 != pw2) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
          rw [this] at hpwNe; exact Bool.noConfusion hpwNe
      have hDEdom := ih.hDefEq w2 ty2 ty1 Ty2 Ty1 hpb2.inv' hTy2D' (hTy1D'.mono hpb12.arenaExt)
        hActWtb.1 ((hpb12.activeExpr_iff Ty1).mpr hActTy1)
      rcases hrDom : defEqKhm fuel w2 ty2 ty1 with ⟨w3, okDom⟩
      rw [hrDom] at hDEdom
      delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
      obtain ⟨hpb3, hDEdomOk⟩ := hDEdom
      have hpb13 := hpb12.trans hpb3
      refine ite_elim_fs (P := DefEqKhmPost envAt w (.lam Ty1 Body1 { pw := decodePwCode8 (w.arena.exprPwCode lamId) }) B)
        (fun _ => ⟨hpb13, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hokDom => ?_)
      have hokDomT : okDom = acceptVerdict32 := by
        cases hb : (okDom == acceptVerdict32) with
        | true => exact (beqU32_eq_true _ _).mp hb
        | false =>
          have : (okDom != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
          rw [this] at hokDom; exact Bool.noConfusion hokDom
      have hOpen := openBinder_spec (isPrf := false) hpb3.inv'.arenaInv hpb3.inv'.fvarValid
        hpb3.inv'.fvarChain hpb3.inv'.fvarEntries (hTy1D'.mono hpb13.arenaExt) (fun h => Bool.noConfusion h)
      rcases hrOp : w3.fvars.openBinder w3.arena ty1 w3.curEpoch false with ⟨fv1, openRes⟩
      rw [hrOp] at hOpen
      delta inferCoreKhm.match_3; rw [prod_casesOn_mk_fs]
      obtain ⟨hextOp, hiOp, hfvExtOp, hsvOp, hacOp, hentOp, hFailOp, hOkOp⟩ := hOpen
      refine ite_elim_fs (P := DefEqKhmPost envAt w (.lam Ty1 Body1 { pw := decodePwCode8 (w.arena.exprPwCode lamId) }) B)
        (fun hSensOp => ?_) (fun hnsOp => ?_)
      · have hfvEq := hFailOp hSensOp
        have hpbOp : WorkerPostBase envAt w3 { w3 with arena := openRes.arena, fvars := fv1 } :=
          ⟨hextOp, (hpb3.inv'.withArena hextOp hiOp).withFVars hfvExtOp hsvOp hacOp hentOp,
           hfvEq ▸ FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
           rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
        exact ⟨hpb13.trans hpbOp, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
      · obtain ⟨hadOp, hstkOldOp, hstkTopOp, _, _, hltOp, hcdOp, hfvExprD, hsaClose⟩ := hOkOp hnsOp
        have hiB1 := wmInst1_sound 1024 openRes.arena w3.wm body1 openRes.fvarExpr w3.curEpoch
          hiOp hpb3.inv'.wmWF ((hBody1D'.mono hpb13.arenaExt).mono hextOp) hfvExprD (by decide)
        rcases hriB1 : wmInst1 1024 openRes.arena w3.wm body1 openRes.fvarExpr w3.curEpoch with ⟨ar1, wm1, b1Open⟩
        rw [hriB1] at hiB1
        delta unfoldHeadOnce.match_1; rw [prod_casesOn_mk_fs, prod_casesOn_mk_fs]
        obtain ⟨hextB1, hiA1, hwm1, haS1, haSp1, haC1, heSp1, heC1, heK1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, hB1Ok⟩ := hiB1
        have hPairApp : ∃ ar2 appOther,
            (if isSentinel32 b1Open = true then (ar1, fallbackSentinel32) else ar1.mkApp other openRes.fvarExpr w3.curEpoch) = (ar2, appOther) ∧
            ArenaExt ar1 ar2 ∧ ArenaInv ar2 ∧
            (isSentinel32 appOther = false → isSentinel32 b1Open = false ∧
              ExprDenotes ar2 appOther (.app B (.fvar openRes.fvarId.toNat Ty1))) := by
          cases hsb : isSentinel32 b1Open with
          | true => exact ⟨ar1, fallbackSentinel32, rfl, ArenaExt.refl _, hiA1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
          | false =>
            rw [ite_false_fs]
            have hmk := mkApp_spec ar1 other openRes.fvarExpr w3.curEpoch hiA1
              ((hB.mono hpb13.arenaExt).mono (hextOp.trans hextB1)) (hfvExprD.mono hextB1)
            rcases hrmk : ar1.mkApp other openRes.fvarExpr w3.curEpoch with ⟨ar2, appOther⟩
            rw [hrmk] at hmk
            obtain ⟨hext2, hi2, hAppOk⟩ := hmk
            exact ⟨ar2, appOther, rfl, hext2, hi2, fun hns => ⟨rfl, hAppOk hns⟩⟩
        obtain ⟨ar2, appOther, hrApp, hextA2, hiA2, hAppOk⟩ := hPairApp
        rw [hrApp, prod_fst_mk_fs, prod_snd_mk_fs]
        have hext32 : ArenaExt w3.arena ar2 := (hextOp.trans hextB1).trans hextA2
        have ⟨hsvCl, hacCl, hentCl, hfvCl⟩ := closeBinder_spec hsvOp hacOp (hentOp.mono (hextB1.trans hextA2))
        refine ite_elim_fs (P := DefEqKhmPost envAt w (.lam Ty1 Body1 { pw := decodePwCode8 (w.arena.exprPwCode lamId) }) B)
          (fun _ => ?_) (fun hnsApp => ?_)
        · have hwFail : WorkerInv envAt { w3 with arena := ar2, wm := wm1, fvars := fv1.closeBinder } :=
            (hpb3.inv'.withArenaWm hext32 hiA2 hwm1).withFVars (hfvExtOp.trans hfvCl) hsvCl hacCl hentCl
          exact ⟨hpb13.trans ⟨hext32, hwFail, hsaClose, rfl, rfl, rfl, Nat.le_refl _,
                   haSp1, haC1, fun _ _ => by unfold WmArea.argAt; rw [haS1], hpSp1, hpC1,
                   fun _ _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩, ⟨heSp1, heC1, heK1⟩⟩,
                 fun h => absurd h acceptVerdict_ne_fallback_fs⟩
        · obtain ⟨hnsB1, hAppD⟩ := hAppOk hnsApp
          have hB1D := (hB1Ok hnsB1).mono hextA2
          let wOp := { w3 with arena := ar2, wm := wm1, fvars := fv1 }
          have hwOp : WorkerInv envAt wOp :=
            (hpb3.inv'.withArenaWm hext32 hiA2 hwm1).withFVars hfvExtOp hsvOp hacOp (hentOp.mono (hextB1.trans hextA2))
          have hZetaB1 : zeta (Body1.instantiate1 (.fvar openRes.fvarId.toNat Ty1) 0) =
              (zeta Body1).instantiate1 (.fvar openRes.fvarId.toNat (zeta Ty1)) 0 :=
            wmInst1_zeta_eq hiOp ((hBody1D'.mono hpb13.arenaExt).mono hextOp) hfvExprD (by rw [hriB1]; exact hnsB1)
          have ⟨hActB1Op, hRCB1Op⟩ := renCanon_open_binder hpb3.inv'.fvarValid hsvOp hpb3.inv'.fvarChain hacOp
            hfvExtOp hadOp hstkOldOp hstkTopOp hltOp hcdOp
            ((hpb13.activeExpr_iff Ty1).mpr hActTy1) ((hpb13.activeExpr_iff Body1).mpr hActBody1)
          have hActSub : ∀ u, ActiveSet w3.fvars u → ActiveSet fv1 u := by
            rintro u ⟨m, hm, rfl⟩; exact ⟨m, by omega, by rw [hstkOldOp m hm]⟩
          have hActFv : ActiveExpr fv1 (.fvar openRes.fvarId.toNat Ty1) :=
            ⟨⟨w3.fvars.activeDepth.toNat, by omega, by rw [hstkTopOp]⟩,
             fVarsOrdered_mono (fun u hu => ⟨hActSub u hu, hltOp u hu⟩) ((hpb13.activeExpr_iff Ty1).mpr hActTy1)⟩
          have hActAppOp : ActiveExpr fv1 (.app B (.fvar openRes.fvarId.toNat Ty1)) :=
            ⟨fVarsOrdered_mono hActSub ((hpb13.activeExpr_iff B).mpr hActB), hActFv⟩
          have hDEbody := ih.hDefEq wOp b1Open appOther
            (Body1.instantiate1 (.fvar openRes.fvarId.toNat Ty1) 0) (.app B (.fvar openRes.fvarId.toNat Ty1))
            hwOp hB1D hAppD hActB1Op hActAppOp
          rcases hrBody : defEqKhm fuel wOp b1Open appOther with ⟨w4, okBody⟩
          rw [hrBody] at hDEbody
          rw [prod_fst_mk_fs, prod_snd_mk_fs]
          obtain ⟨hpb4, hDEbodyOk⟩ := hDEbody
          have ⟨hsvCl4, hacCl4, hentCl4, hfvCl4⟩ := closeBinder_spec hpb4.inv'.fvarValid hpb4.inv'.fvarChain hpb4.inv'.fvarEntries
          have hsaClose4 : FVarSameActive w3.fvars w4.fvars.closeBinder := by
            have h1 : FVarSameActive fv1.closeBinder w4.fvars.closeBinder := by
              obtain ⟨hext4, had4, hstk4⟩ := hpb4.fvarSame
              unfold ScopedFVarTable.closeBinder
              have hne1 : (fv1.activeDepth == (0 : UInt32)) = false := by
                cases hb : (fv1.activeDepth == (0 : UInt32)) with
                | false => rfl
                | true =>
                  have h0 : (0 : UInt32).toNat = 0 := rfl
                  have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb); omega
              have hne4 : (w4.fvars.activeDepth == (0 : UInt32)) = false := by rw [had4]; exact hne1
              rw [hne1, hne4, ite_false_fs, ite_false_fs]
              refine ⟨⟨hext4.maxFVars_eq, hext4.activeCap_eq, hext4.nextFVar_le, hext4.parent_agree⟩,
                      by dsimp only; rw [had4], fun m hm => ?_⟩
              have h1n : (1 : UInt32).toNat = 1 := rfl
              have hsub : (fv1.activeDepth - (1 : UInt32)).toNat = w3.fvars.activeDepth.toNat := by
                rw [u32_sub_toNat_fs (by show 1 ≤ fv1.activeDepth.toNat; omega), hadOp]; omega
              have hm' : m < wOp.fvars.activeDepth.toNat := by
                change m < (fv1.activeDepth - (1 : UInt32)).toNat at hm
                change m < fv1.activeDepth.toNat; omega
              exact hstk4 m hm'
            exact hsaClose.trans h1
          have hpb34 : WorkerPostBase envAt w3 { w4 with fvars := w4.fvars.closeBinder } :=
            ⟨hext32.trans hpb4.arenaExt, hpb4.inv'.withFVars hfvCl4 hsvCl4 hacCl4 hentCl4, hsaClose4,
             hpb4.epEq, hpb4.tlEq, hpb4.tcEq, hpb4.mrLe,
             hpb4.argSpEq.trans haSp1, hpb4.argCapEq.trans haC1,
             fun idx hidx => (hpb4.argKept idx (by change idx.toNat < wm1.argSp.toNat; rw [haSp1]; exact hidx)).trans
               (by unfold WmArea.argAt; rw [haS1]),
             hpb4.projSpEq.trans hpSp1, hpb4.projCapEq.trans hpC1,
             fun idx hidx => by
               have ⟨p1, p2, p3⟩ := hpb4.projKept idx (by change idx < wm1.projSp.toNat; rw [hpSp1]; exact hidx)
               rw [p1, p2, p3]; change wm1.projStruct.getD idx 0 = _ ∧ _ ∧ _
               rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
             WmEnvKept.trans ⟨heSp1, heC1, heK1⟩ hpb4.envKept⟩
          refine ⟨hpb13.trans hpb34, fun haccBody lim caps hlim hcomp hcs => ?_⟩
          have hlim3 : w3.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb4.mrLe hlim
          have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim3
          have hlim1 : w1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
          obtain ⟨Kb, hInfKb, hKbLE⟩ := hInfB lim caps hlim1 hcomp hcs
          obtain ⟨W0, hRedW0, hW0LE⟩ := hRedWtb lim caps hlim2 (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
          have hDEdom3 := hDEdomOk hokDomT lim caps hlim3 (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)
          have hDEbod4 := hDEbodyOk haccBody lim caps hlim (hpb13.tcEq ▸ hcomp) ((hpb13.arenaExt.trans hext32).env_eq_get ▸ hcs)
          rw [hpb2.renCanon_eq hpb1.inv' hActTb] at hRedW0
          obtain ⟨W1, hW1LE2, hRedW1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedW0 hKbLE.symm
          have hW1F : LevelEquivExpr W1 (.forallE (renCanon w2.fvars Ty2) (renCanon w2.fvars Cod2) { pw := decodePwCode8 (w2.arena.exprPwCode wtb) }) :=
            hW1LE2.symm.trans hW0LE
          cases hW1F with
          | @forallE Ty2' Cod2' _ _ _ hTy2LE _ =>
            rw [hpb3.renCanon_eq hpb2.inv' hActWtb.1] at hDEdom3
            have hDEdom' : KhmDefEq (envAt lim) w3.fvars.activeDepth.toNat Ty2' (renCanon w3.fvars Ty1) :=
              khmDefEq_levelEquiv (hw.envSim.storeNoLetE lim) hDEdom3 hTy2LE.symm (noLetE_levelEquiv_refl (renCanon_noLetE _ _))
            have hrcB4 : renCanon w4.fvars (.app B (.fvar openRes.fvarId.toNat Ty1)) =
                .app (renCanon w3.fvars B) (.fvar w3.fvars.activeDepth.toNat (renCanon w3.fvars Ty1)) := by
              rw [hpb4.renCanon_eq hwOp hActAppOp]
              have hrcB3 : renCanon fv1 B = renCanon w3.fvars B :=
                renCanon_ext hpb3.inv'.fvarValid hsvOp hfvExtOp (activeExpr_in_session hpb3.inv'.fvarValid ((hpb13.activeExpr_iff B).mpr hActB))
              have hrcT3 : renCanon fv1 Ty1 = renCanon w3.fvars Ty1 :=
                renCanon_ext hpb3.inv'.fvarValid hsvOp hfvExtOp (activeExpr_in_session hpb3.inv'.fvarValid ((hpb13.activeExpr_iff Ty1).mpr hActTy1))
              show Expr.app (renCanon fv1 B) (.fvar (canonDepth fv1 openRes.fvarId.toNat) (renCanon fv1 Ty1)) = _
              rw [hrcB3, hrcT3, hcdOp]
            have hrcBod4 : renCanon w4.fvars (Body1.instantiate1 (.fvar openRes.fvarId.toNat Ty1) 0) =
                (renCanon w3.fvars Body1).instantiate1 (.fvar w3.fvars.activeDepth.toNat (renCanon w3.fvars Ty1)) 0 := by
              rw [hpb4.renCanon_eq hwOp hActB1Op]; exact hRCB1Op hZetaB1
            rw [hpb4.activeDepth_eq, hadOp, hrcBod4, hrcB4] at hDEbod4
            have hpwMeta : ({ pw := decodePwCode8 (w.arena.exprPwCode lamId) } : BinderMeta).pw =
                ({ pw := decodePwCode8 (w2.arena.exprPwCode wtb) } : BinderMeta).pw := by
              dsimp only [pw1, pw2] at hpwEq; simp only [hpwEq]
            have hdCl : w4.fvars.closeBinder.activeDepth = w3.fvars.activeDepth := hsaClose4.activeDepth_eq
            have hrcLam : renCanon w4.fvars.closeBinder (.lam Ty1 Body1 { pw := decodePwCode8 (w.arena.exprPwCode lamId) }) =
                .lam (renCanon w3.fvars Ty1) (renCanon w3.fvars Body1) { pw := decodePwCode8 (w.arena.exprPwCode lamId) } :=
              renCanon_sameActive hpb3.inv'.fvarValid (hpb4.epEq ▸ hsvCl4) hsaClose4 ((hpb13.activeExpr_iff _).mpr hActLam)
            have hrcBCl : renCanon w4.fvars.closeBinder B = renCanon w3.fvars B :=
              renCanon_sameActive hpb3.inv'.fvarValid (hpb4.epEq ▸ hsvCl4) hsaClose4 ((hpb13.activeExpr_iff B).mpr hActB)
            change KhmDefEq (envAt lim) w4.fvars.closeBinder.activeDepth.toNat
              (renCanon w4.fvars.closeBinder _) (renCanon w4.fvars.closeBinder B)
            rw [hdCl, hrcLam, hrcBCl]
            have hInfKb3 : KhmInfer (envAt lim) .io w3.fvars.activeDepth.toNat (renCanon w3.fvars B) Kb := by
              rw [(hpb2.trans hpb3).activeDepth_eq, (hpb2.trans hpb3).renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff B).mpr hActB)]
              exact hInfKb
            have hRedW13 : KhmRed (envAt lim) w3.fvars.activeDepth.toNat Kb
                (.forallE Ty2' Cod2' { pw := decodePwCode8 (w2.arena.exprPwCode wtb) }) := by
              rw [hpb3.activeDepth_eq]; exact hRedW1
            exact .eta hInfKb3 hRedW13 hDEdom' hDEbod4 hpwMeta

private theorem defEqLazyDeltaKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
      ActiveExpr w.fvars A → ActiveExpr w.fvars B →
      DefEqLazyDeltaPost envAt w A B (defEqLazyDeltaKhm (fuel + 1) w a b) := by
  intro w a b A B hw hA hB hActA hActB
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq w) a) b]
  delta defEqLazyDeltaKhm._f
  conv => arg 5; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  have hStopPost : ∀ wX : ConIxWorker, WorkerPostBase envAt w wX →
      DefEqLazyDeltaPost envAt w A B (wX, a, b, false) := fun wX hpbX =>
    ⟨hpbX, A, B, hA.mono hpbX.arenaExt, hB.mono hpbX.arenaExt,
     fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActA).2, (hpbX.activeExpr_iff A).mpr hActA,
     fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActB).2, (hpbX.activeExpr_iff B).mpr hActB,
     fun _ _ _ _ _ => ⟨khmRedLE_C_refl (renCanon_noLetE _ _), khmRedLE_C_refl (renCanon_noLetE _ _)⟩,
     fun h => Bool.noConfusion h⟩
  refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun hab => ?_) (fun _ => ?_)
  · obtain rfl := (beqU32_eq_true _ _).mp hab
    obtain rfl := hA.det hB
    exact ⟨WorkerPostBase.refl hw, A, A, hA, hA,
           fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActA).2, hActA,
           fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActA).2, hActA,
           fun _ _ _ _ _ => ⟨khmRedLE_C_refl (renCanon_noLetE _ _), khmRedLE_C_refl (renCanon_noLetE _ _)⟩,
           fun _ _ _ _ _ _ => .refl⟩
  · extract_lets cmp
    refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun _ => ?_) (fun _ => ?_)
    · -- Unfold left (`cmp == 1`)
      have hU := unfoldHeadOnce_sound hw hA hActA
      rcases hrU : unfoldHeadOnce w a with ⟨w1, a'⟩
      rw [hrU] at hU
      delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
      obtain ⟨hpb1, hUOk⟩ := hU
      refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun _ => hStopPost w1 hpb1) (fun hchk1 => ?_)
      have ⟨hneNF, hns1⟩ := Bool.or_eq_false_iff.mp hchk1
      have hneNF' : a' ≠ notFound32 := fun h => by
        subst h; exact Bool.noConfusion ((by decide : (notFound32 == notFound32) = true).symm.trans hneNF)
      obtain ⟨A', hA'D, hSub1, hSelf1, hAct1, hRed1⟩ := hUOk hneNF' hns1
      have hW := ih.hWhnf false w1 a' A' hpb1.inv' hA'D hAct1
      rcases hrW : whnfKhm fuel false w1 a' with ⟨w2, aW⟩
      rw [hrW] at hW
      rw [prod_casesOn_mk_fs]
      obtain ⟨hpb2, hWOk⟩ := hW
      have hpb12 := hpb1.trans hpb2
      refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun _ => hStopPost w2 hpb12) (fun hns2 => ?_)
      obtain ⟨AW, hAWD, hSub2, hSelf2, hAct2, hRed2⟩ := hWOk hns2
      have hRec := ih.hLazyDelta w2 aW b AW B hpb2.inv' hAWD (hB.mono hpb12.arenaExt) hAct2 ((hpb12.activeExpr_iff B).mpr hActB)
      rcases hrRec : defEqLazyDeltaKhm fuel w2 aW b with ⟨w3, a3, b3, m3⟩
      rw [hrRec] at hRec
      obtain ⟨hpb3, A3, B3, hA3D, hB3D, hSubA3, hSelfA3, hActA3, hSubB3, hSelfB3, hActB3, hReds3, hM3⟩ := hRec
      have hpb13 := hpb12.trans hpb3
      have hpb23 := hpb2.trans hpb3
      have hRedA_all : ∀ lim caps, w3.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
          KhmRedLE_C (envAt lim) w3.fvars.activeDepth.toNat (renCanon w3.fvars A) (renCanon w3.fvars AW) := by
        intro lim caps hlim hcomp hcs
        have h1 := hRed1 lim (Nat.le_trans (Nat.le_trans hpb2.mrLe hpb3.mrLe) hlim)
        have h2 := hRed2 lim caps (Nat.le_trans hpb3.mrLe hlim) (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
        rw [hpb23.activeDepth_eq, hpb23.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff A).mpr hActA),
            hpb3.renCanon_eq hpb2.inv' hAct2]
        rw [hpb2.activeDepth_eq, hpb2.renCanon_eq hpb1.inv' hAct1] at h2
        exact khmRedLE_C_trans (hw.envSim.storeNoLetE lim) h1 h2
      refine ⟨hpb13, A3, B3, hA3D, hB3D, fVarsSub_trans hSubA3 (fVarsSub_trans hSub2 hSub1), hSelfA3, hActA3,
              hSubB3, hSelfB3, hActB3, fun lim caps hlim hcomp hcs => ?_, fun hm lim caps hlim hcomp hcs => ?_⟩
      · have ⟨hRA3, hRB3⟩ := hReds3 lim caps hlim (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)
        exact ⟨khmRedLE_C_trans (hw.envSim.storeNoLetE lim) (hRedA_all lim caps hlim hcomp hcs) hRA3, hRB3⟩
      · have hDE3 := hM3 hm lim caps hlim (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)
        exact khmRedLE_C_defEq_left (hw.envSim.storeNoLetE lim) (hRedA_all lim caps hlim hcomp hcs) hDE3 (renCanon_noLetE _ _)
    · refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun _ => ?_) (fun _ => ?_)
      · -- Unfold right (`cmp == 2`)
        have hU := unfoldHeadOnce_sound hw hB hActB
        rcases hrU : unfoldHeadOnce w b with ⟨w1, b'⟩
        rw [hrU] at hU
        delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
        obtain ⟨hpb1, hUOk⟩ := hU
        refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun _ => hStopPost w1 hpb1) (fun hchk1 => ?_)
        have ⟨hneNF, hns1⟩ := Bool.or_eq_false_iff.mp hchk1
        have hneNF' : b' ≠ notFound32 := fun h => by
          subst h; exact Bool.noConfusion ((by decide : (notFound32 == notFound32) = true).symm.trans hneNF)
        obtain ⟨B', hB'D, hSub1, hSelf1, hAct1, hRed1⟩ := hUOk hneNF' hns1
        have hW := ih.hWhnf false w1 b' B' hpb1.inv' hB'D hAct1
        rcases hrW : whnfKhm fuel false w1 b' with ⟨w2, bW⟩
        rw [hrW] at hW
        rw [prod_casesOn_mk_fs]
        obtain ⟨hpb2, hWOk⟩ := hW
        have hpb12 := hpb1.trans hpb2
        refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun _ => hStopPost w2 hpb12) (fun hns2 => ?_)
        obtain ⟨BW, hBWD, hSub2, hSelf2, hAct2, hRed2⟩ := hWOk hns2
        have hRec := ih.hLazyDelta w2 a bW A BW hpb2.inv' (hA.mono hpb12.arenaExt) hBWD ((hpb12.activeExpr_iff A).mpr hActA) hAct2
        rcases hrRec : defEqLazyDeltaKhm fuel w2 a bW with ⟨w3, a3, b3, m3⟩
        rw [hrRec] at hRec
        obtain ⟨hpb3, A3, B3, hA3D, hB3D, hSubA3, hSelfA3, hActA3, hSubB3, hSelfB3, hActB3, hReds3, hM3⟩ := hRec
        have hpb13 := hpb12.trans hpb3
        have hpb23 := hpb2.trans hpb3
        have hRedB_all : ∀ lim caps, w3.maxReadLim.toNat ≤ lim.toNat →
            capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
            KhmRedLE_C (envAt lim) w3.fvars.activeDepth.toNat (renCanon w3.fvars B) (renCanon w3.fvars BW) := by
          intro lim caps hlim hcomp hcs
          have h1 := hRed1 lim (Nat.le_trans (Nat.le_trans hpb2.mrLe hpb3.mrLe) hlim)
          have h2 := hRed2 lim caps (Nat.le_trans hpb3.mrLe hlim) (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
          rw [hpb23.activeDepth_eq, hpb23.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff B).mpr hActB),
              hpb3.renCanon_eq hpb2.inv' hAct2]
          rw [hpb2.activeDepth_eq, hpb2.renCanon_eq hpb1.inv' hAct1] at h2
          exact khmRedLE_C_trans (hw.envSim.storeNoLetE lim) h1 h2
        refine ⟨hpb13, A3, B3, hA3D, hB3D, hSubA3, hSelfA3, hActA3,
                fVarsSub_trans hSubB3 (fVarsSub_trans hSub2 hSub1), hSelfB3, hActB3,
                fun lim caps hlim hcomp hcs => ?_, fun hm lim caps hlim hcomp hcs => ?_⟩
        · have ⟨hRA3, hRB3⟩ := hReds3 lim caps hlim (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)
          exact ⟨hRA3, khmRedLE_C_trans (hw.envSim.storeNoLetE lim) (hRedB_all lim caps hlim hcomp hcs) hRB3⟩
        · have hDE3 := hM3 hm lim caps hlim (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)
          exact khmRedLE_C_defEq_right (hw.envSim.storeNoLetE lim) (hRedB_all lim caps hlim hcomp hcs) hDE3 (renCanon_noLetE _ _)
      · -- Equal eagerness
        refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun _ => ?_) (fun _ => hStopPost w (WorkerPostBase.refl hw))
        rcases hrg1 : getAppHeadLoop w.arena 256 a 0 with ⟨h1, n1⟩
        delta cmpHeadHint.match_3; rw [prod_casesOn_mk_fs]
        rcases hrg2 : getAppHeadLoop w.arena 256 b 0 with ⟨h2, n2⟩
        rw [prod_fst_mk_fs]
        have hUnfoldBoth : ∀ (wStart : ConIxWorker), WorkerPostBase envAt w wStart →
            DefEqLazyDeltaPost envAt w A B
              (whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × ExprId × Bool) (unfoldHeadOnce wStart a) fun w1 a' =>
                whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × ExprId × Bool) (unfoldHeadOnce w1 b) fun w2 b' =>
                  if (a' == notFound32 || b' == notFound32 || isSentinel32 a' || isSentinel32 b') = true then
                    (w2, a, b, false)
                  else
                    whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × ExprId × Bool) (whnfKhm fuel false w2 a') fun w3 aW =>
                      whnfResumeLoop.match_1 (fun _ => ConIxWorker × ExprId × ExprId × Bool)
                        (if isSentinel32 aW = true then (w3, fallbackSentinel32) else whnfKhm fuel false w3 b') fun w4 bW =>
                        if isSentinel32 bW = true then (w4, a, b, false)
                        else defEqLazyDeltaKhm fuel w4 aW bW) := by
          intro wStart hpbS
          have hUa := unfoldHeadOnce_sound hpbS.inv' (hA.mono hpbS.arenaExt) ((hpbS.activeExpr_iff A).mpr hActA)
          rcases hrUa : unfoldHeadOnce wStart a with ⟨w1, a'⟩
          rw [hrUa] at hUa
          delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
          obtain ⟨hpb1, hUaOk⟩ := hUa
          have hpbS1 := hpbS.trans hpb1
          have hUb := unfoldHeadOnce_sound hpb1.inv' (hB.mono hpbS1.arenaExt) ((hpbS1.activeExpr_iff B).mpr hActB)
          rcases hrUb : unfoldHeadOnce w1 b with ⟨w2, b'⟩
          rw [hrUb] at hUb
          rw [prod_fst_mk_fs, prod_snd_mk_fs]
          obtain ⟨hpb2, hUbOk⟩ := hUb
          have hpbS2 := hpbS1.trans hpb2
          refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun _ => hStopPost w2 hpbS2) (fun hchk => ?_)
          have ⟨hc123, hnsB'⟩ := Bool.or_eq_false_iff.mp hchk
          have ⟨hc12, hnsA'⟩ := Bool.or_eq_false_iff.mp hc123
          have ⟨hneA, hneB⟩ := Bool.or_eq_false_iff.mp hc12
          have hneA' : a' ≠ notFound32 := fun h => by
            subst h; exact Bool.noConfusion ((by decide : (notFound32 == notFound32) = true).symm.trans hneA)
          have hneB' : b' ≠ notFound32 := fun h => by
            subst h; exact Bool.noConfusion ((by decide : (notFound32 == notFound32) = true).symm.trans hneB)
          obtain ⟨A', hA'D, hSubA1, hSelfA1, hActA1, hRedA1⟩ := hUaOk hneA' hnsA'
          obtain ⟨B', hB'D, hSubB1, hSelfB1, hActB1, hRedB1⟩ := hUbOk hneB' hnsB'
          have hWa := ih.hWhnf false w2 a' A' hpb2.inv' (hA'D.mono hpb2.arenaExt) ((hpb2.activeExpr_iff A').mpr hActA1)
          rcases hrWa : whnfKhm fuel false w2 a' with ⟨w3, aW⟩
          rw [hrWa] at hWa
          rw [prod_casesOn_mk_fs]
          obtain ⟨hpb3, hWaOk⟩ := hWa
          have hpbS3 := hpbS2.trans hpb3
          have hPairWb : ∃ w4 bW,
              (if isSentinel32 aW = true then (w3, fallbackSentinel32) else whnfKhm fuel false w3 b') = (w4, bW) ∧
              WorkerPostBase envAt w3 w4 ∧
              (isSentinel32 bW = false → isSentinel32 aW = false ∧
                ∃ BW, ExprDenotes w4.arena bW BW ∧ FVarsSub BW B' ∧
                  FVarsSelfOrdered BW ∧ ActiveExpr w4.fvars BW ∧
                  ∀ lim caps, w4.maxReadLim.toNat ≤ lim.toNat →
                    capsCompatible w3.taskCaps caps = true → CapsSound w3.arena.env envAt lim caps →
                    KhmRedLE_C (envAt lim) w4.fvars.activeDepth.toNat (renCanon w4.fvars B') (renCanon w4.fvars BW)) := by
            cases hsaW : isSentinel32 aW with
            | true => exact ⟨w3, fallbackSentinel32, rfl, WorkerPostBase.refl hpb3.inv', fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
            | false =>
              rw [ite_false_fs]
              have hWb := ih.hWhnf false w3 b' B' hpb3.inv' (hB'D.mono hpb3.arenaExt) ((hpb3.activeExpr_iff B').mpr hActB1)
              rcases hrWb : whnfKhm fuel false w3 b' with ⟨w4, bW⟩
              rw [hrWb] at hWb
              obtain ⟨hpb4, hWbOk⟩ := hWb
              exact ⟨w4, bW, rfl, hpb4, fun hns => ⟨rfl, hWbOk hns⟩⟩
          obtain ⟨w4, bW, hrWb, hpb4, hWbOk⟩ := hPairWb
          rw [hrWb, prod_fst_mk_fs, prod_snd_mk_fs]
          have hpbS4 := hpbS3.trans hpb4
          refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun _ => hStopPost w4 hpbS4) (fun hnsBW => ?_)
          obtain ⟨hnsAW, BW, hBWD, hSubB2, hSelfB2, hActB2, hRedB2⟩ := hWbOk hnsBW
          obtain ⟨AW, hAWD, hSubA2, hSelfA2, hActA2, hRedA2⟩ := hWaOk hnsAW
          have hRec := ih.hLazyDelta w4 aW bW AW BW hpb4.inv' (hAWD.mono hpb4.arenaExt) hBWD
            ((hpb4.activeExpr_iff AW).mpr hActA2) hActB2
          rcases hrRec : defEqLazyDeltaKhm fuel w4 aW bW with ⟨w5, a5, b5, m5⟩
          rw [hrRec] at hRec
          obtain ⟨hpb5, A5, B5, hA5D, hB5D, hSubA5, hSelfA5, hActA5, hSubB5, hSelfB5, hActB5, hReds5, hM5⟩ := hRec
          have hpbS5 := hpbS4.trans hpb5
          have hRedA_all : ∀ lim caps, w5.maxReadLim.toNat ≤ lim.toNat →
              capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
              KhmRedLE_C (envAt lim) w5.fvars.activeDepth.toNat (renCanon w5.fvars A) (renCanon w5.fvars AW) := by
            intro lim caps hlim hcomp hcs
            have h1 := hRedA1 lim (Nat.le_trans hpb2.mrLe (Nat.le_trans hpb3.mrLe (Nat.le_trans hpb4.mrLe hpb5.mrLe) |> fun h => Nat.le_trans h hlim))
            have h2 := hRedA2 lim caps (Nat.le_trans (Nat.le_trans hpb4.mrLe hpb5.mrLe) hlim)
              (hpbS2.tcEq ▸ hcomp) (hpbS2.arenaExt.env_eq_get ▸ hcs)
            have hpb15 := (hpb2.trans hpb3).trans (hpb4.trans hpb5)
            have hpb35 := hpb4.trans hpb5
            rw [hpb15.activeDepth_eq, hpb15.renCanon_eq hpb1.inv' ((hpbS1.activeExpr_iff A).mpr hActA),
                hpb35.renCanon_eq hpb3.inv' hActA2]
            rw [(hpb2.trans hpb3).activeDepth_eq, (hpb2.trans hpb3).renCanon_eq hpb1.inv' hActA1] at h2
            exact khmRedLE_C_trans (hw.envSim.storeNoLetE lim) h1 h2
          have hRedB_all : ∀ lim caps, w5.maxReadLim.toNat ≤ lim.toNat →
              capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
              KhmRedLE_C (envAt lim) w5.fvars.activeDepth.toNat (renCanon w5.fvars B) (renCanon w5.fvars BW) := by
            intro lim caps hlim hcomp hcs
            have h1 := hRedB1 lim (Nat.le_trans hpb3.mrLe (Nat.le_trans hpb4.mrLe (Nat.le_trans hpb5.mrLe hlim)))
            have h2 := hRedB2 lim caps (Nat.le_trans hpb5.mrLe hlim)
              (hpbS3.tcEq ▸ hcomp) (hpbS3.arenaExt.env_eq_get ▸ hcs)
            have hpb25 := (hpb3.trans hpb4).trans hpb5
            rw [hpb25.activeDepth_eq, hpb25.renCanon_eq hpb2.inv' ((hpbS2.activeExpr_iff B).mpr hActB),
                hpb5.renCanon_eq hpb4.inv' hActB2]
            rw [(hpb3.trans hpb4).activeDepth_eq, (hpb3.trans hpb4).renCanon_eq hpb2.inv' hActB1] at h2
            exact khmRedLE_C_trans (hw.envSim.storeNoLetE lim) h1 h2
          refine ⟨hpbS5, A5, B5, hA5D, hB5D, fVarsSub_trans hSubA5 (fVarsSub_trans hSubA2 hSubA1), hSelfA5, hActA5,
                  fVarsSub_trans hSubB5 (fVarsSub_trans hSubB2 hSubB1), hSelfB5, hActB5,
                  fun lim caps hlim hcomp hcs => ?_, fun hm lim caps hlim hcomp hcs => ?_⟩
          · have ⟨hRA5, hRB5⟩ := hReds5 lim caps hlim (hpbS4.tcEq ▸ hcomp) (hpbS4.arenaExt.env_eq_get ▸ hcs)
            exact ⟨khmRedLE_C_trans (hw.envSim.storeNoLetE lim) (hRedA_all lim caps hlim hcomp hcs) hRA5,
                   khmRedLE_C_trans (hw.envSim.storeNoLetE lim) (hRedB_all lim caps hlim hcomp hcs) hRB5⟩
          · have hDE5 := hM5 hm lim caps hlim (hpbS4.tcEq ▸ hcomp) (hpbS4.arenaExt.env_eq_get ▸ hcs)
            exact khmRedLE_C_defEq_left (hw.envSim.storeNoLetE lim) (hRedA_all lim caps hlim hcomp hcs)
              (khmRedLE_C_defEq_right (hw.envSim.storeNoLetE lim) (hRedB_all lim caps hlim hcomp hcs) hDE5 (renCanon_noLetE _ _))
              (renCanon_noLetE _ _)
        refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun _ => ?_) (fun _ => hUnfoldBoth w (WorkerPostBase.refl hw))
        have hSame := ih.hSameConst w a b A B hw hA hB hActA hActB
        rcases hrS : trySameConstSpineKhm fuel w a b with ⟨wTry, okSame⟩
        rw [hrS] at hSame
        delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
        obtain ⟨hpbTry, hSameOk⟩ := hSame
        refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun hAcc => ?_) (fun _ => hUnfoldBoth wTry hpbTry)
        have hAccEq : okSame = acceptVerdict32 := (beqU32_eq_true _ _).mp hAcc
        exact ⟨hpbTry, A, B, hA.mono hpbTry.arenaExt, hB.mono hpbTry.arenaExt,
               fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActA).2, (hpbTry.activeExpr_iff A).mpr hActA,
               fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActB).2, (hpbTry.activeExpr_iff B).mpr hActB,
               fun _ _ _ _ _ => ⟨khmRedLE_C_refl (renCanon_noLetE _ _), khmRedLE_C_refl (renCanon_noLetE _ _)⟩,
               fun _ lim caps hlim hcomp hcs => hSameOk hAccEq lim caps hlim hcomp hcs⟩

/-! ### 5.4 Batch B3 Step Proofs (`defEqCoreKhm`, `defEqStuckKhm`, `inferKhm`, `inferSpineWalkKhm`, `inferCoreKhm`, `fastMutual_sound`) -/

private theorem defEqCoreKhm_binder {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel)
    {w : ConIxWorker} {a b dom1 dom2 : ExprId}
    {Dom1 Body1 Dom2 Body2 : Expr .anon} {mb1 mb2 : BinderMeta} (isLam : Bool)
    (hw : WorkerInv envAt w)
    (hALive : LiveExprHandle w.arena a) (hBLive : LiveExprHandle w.arena b)
    (hD1 : ExprDenotes w.arena dom1 Dom1)
    (hB1 : ExprDenotes w.arena (w.arena.exprArg1 a) Body1)
    (hD2 : ExprDenotes w.arena dom2 Dom2)
    (hB2 : ExprDenotes w.arena (w.arena.exprArg1 b) Body2)
    (hm1 : mb1 = { pw := decodePwCode8 (w.arena.exprPwCode a) })
    (hm2 : mb2 = { pw := decodePwCode8 (w.arena.exprPwCode b) })
    (hActA : ActiveExpr w.fvars (if isLam then .lam Dom1 Body1 mb1 else .forallE Dom1 Body1 mb1))
    (hActB : ActiveExpr w.fvars (if isLam then .lam Dom2 Body2 mb2 else .forallE Dom2 Body2 mb2)) :
    DefEqKhmPost envAt w
      (if isLam then .lam Dom1 Body1 mb1 else .forallE Dom1 Body1 mb1)
      (if isLam then .lam Dom2 Body2 mb2 else .forallE Dom2 Body2 mb2)
      (if (!pwCodeValid (w.arena.exprPwCode a) || w.arena.exprPwCode a != w.arena.exprPwCode b) = true then
        (w, fallbackVerdict32)
       else
        whnfResumeLoop.match_1 (fun _ => ConIxWorker × UInt32) (defEqKhm fuel w dom1 dom2) fun w1 okDom =>
          if (okDom != acceptVerdict32) = true then (w1, fallbackVerdict32)
          else
            inferCoreKhm.match_3 (fun _ => ConIxWorker × UInt32)
              (w1.fvars.openBinder w1.arena dom2 w1.curEpoch) fun fv1 openRes =>
              if isSentinel32 openRes.fvarExpr = true then
                ({ w1 with arena := openRes.arena, fvars := fv1 }, fallbackVerdict32)
              else
                unfoldHeadOnce.match_1 (fun _ => ConIxWorker × UInt32)
                  (wmInst1 1024 openRes.arena w1.wm (w1.arena.exprArg1 a) openRes.fvarExpr w1.curEpoch)
                  fun ar1 wm1 b1 =>
                  defEqCoreKhm.match_1 (fun _ => ConIxWorker × UInt32)
                    (if isSentinel32 b1 = true then (ar1, wm1, fallbackSentinel32)
                     else wmInst1 1024 ar1 wm1 (w1.arena.exprArg1 b) openRes.fvarExpr w1.curEpoch)
                    fun ar2 wm2 b2 =>
                    if isSentinel32 b2 = true then
                      ({ w1 with arena := ar2, wm := wm2, fvars := fv1.closeBinder }, fallbackVerdict32)
                    else
                      whnfResumeLoop.match_1 (fun _ => ConIxWorker × UInt32)
                        (defEqKhm fuel { w1 with arena := ar2, wm := wm2, fvars := fv1 } b1 b2)
                        fun w2 okBody => ({ w2 with fvars := w2.fvars.closeBinder }, okBody)) := by
  let A := if isLam then Expr.lam Dom1 Body1 mb1 else .forallE Dom1 Body1 mb1
  let B := if isLam then Expr.lam Dom2 Body2 mb2 else .forallE Dom2 Body2 mb2
  have hAct1 : ActiveExpr w.fvars Dom1 ∧ ActiveExpr w.fvars Body1 := by
    cases isLam <;> exact hActA
  have hAct2 : ActiveExpr w.fvars Dom2 ∧ ActiveExpr w.fvars Body2 := by
    cases isLam <;> exact hActB
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
    (fun _ => ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hpwChk => ?_)
  have ⟨_, hpwNe⟩ := Bool.or_eq_false_iff.mp hpwChk
  have hpwEq : w.arena.exprPwCode a = w.arena.exprPwCode b := by
    cases hb : (w.arena.exprPwCode a == w.arena.exprPwCode b) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (w.arena.exprPwCode a != w.arena.exprPwCode b) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hpwNe; exact Bool.noConfusion hpwNe
  have hDom := ih.hDefEq w dom1 dom2 Dom1 Dom2 hw hD1 hD2 hAct1.1 hAct2.1
  rcases hrDom : defEqKhm fuel w dom1 dom2 with ⟨w1, okDom⟩
  rw [hrDom] at hDom
  delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb1, hDomOk⟩ := hDom
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
    (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hokD => ?_)
  have hokDT : okDom = acceptVerdict32 := by
    cases hb : (okDom == acceptVerdict32) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (okDom != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hokD; exact Bool.noConfusion hokD
  have hOpen := openBinder_spec (isPrf := false) hpb1.inv'.arenaInv hpb1.inv'.fvarValid
    hpb1.inv'.fvarChain hpb1.inv'.fvarEntries (hD2.mono hpb1.arenaExt) (fun h => Bool.noConfusion h)
  rcases hrOp : w1.fvars.openBinder w1.arena dom2 w1.curEpoch false with ⟨fv1, openRes⟩
  rw [hrOp] at hOpen
  delta inferCoreKhm.match_3; rw [prod_casesOn_mk_fs]
  obtain ⟨hextOp, hiOp, hfvExtOp, hsvOp, hacOp, hentOp, hFailOp, hOkOp⟩ := hOpen
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hSensOp => ?_) (fun hnsOp => ?_)
  · have hfvEq := hFailOp hSensOp
    have hpbOp : WorkerPostBase envAt w1 { w1 with arena := openRes.arena, fvars := fv1 } :=
      ⟨hextOp, (hpb1.inv'.withArena hextOp hiOp).withFVars hfvExtOp hsvOp hacOp hentOp,
       hfvEq ▸ FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
       rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
    exact ⟨hpb1.trans hpbOp, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · obtain ⟨hadOp, hstkOldOp, hstkTopOp, _, _, hltOp, hcdOp, hfvExprD, hsaClose⟩ := hOkOp hnsOp
    have ha1Eq : w1.arena.exprArg1 a = w.arena.exprArg1 a := hpb1.arenaExt.exprArg1_eq hALive
    have hb1Eq : w1.arena.exprArg1 b = w.arena.exprArg1 b := hpb1.arenaExt.exprArg1_eq hBLive
    have hB1Op : ExprDenotes openRes.arena (w1.arena.exprArg1 a) Body1 := by
      rw [ha1Eq]; exact (hB1.mono hpb1.arenaExt).mono hextOp
    have hB2Op : ExprDenotes openRes.arena (w1.arena.exprArg1 b) Body2 := by
      rw [hb1Eq]; exact (hB2.mono hpb1.arenaExt).mono hextOp
    have hi1 := wmInst1_sound 1024 openRes.arena w1.wm (w1.arena.exprArg1 a) openRes.fvarExpr w1.curEpoch
      hiOp hpb1.inv'.wmWF hB1Op hfvExprD (by decide)
    rcases hri1 : wmInst1 1024 openRes.arena w1.wm (w1.arena.exprArg1 a) openRes.fvarExpr w1.curEpoch with ⟨ar1, wm1, b1⟩
    rw [hri1] at hi1
    delta unfoldHeadOnce.match_1; rw [prod_casesOn_mk_fs, prod_casesOn_mk_fs]
    obtain ⟨hext1, hiA1, hwm1, haS1, haSp1, haC1, heSp1, heC1, heK1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, hb1Ok⟩ := hi1
    have hPair2 : ∃ ar2 wm2 b2,
        (if isSentinel32 b1 = true then (ar1, wm1, fallbackSentinel32)
         else wmInst1 1024 ar1 wm1 (w1.arena.exprArg1 b) openRes.fvarExpr w1.curEpoch) = (ar2, wm2, b2) ∧
        ArenaExt ar1 ar2 ∧ ArenaInv ar2 ∧ wm2.WellFormed ∧
        wm2.argStack = wm1.argStack ∧ wm2.argSp = wm1.argSp ∧ wm2.argCap = wm1.argCap ∧
        WmEnvKept wm1 wm2 ∧
        wm2.projStruct = wm1.projStruct ∧ wm2.projField = wm1.projField ∧ wm2.projArgMark = wm1.projArgMark ∧
        wm2.projSp = wm1.projSp ∧ wm2.projCap = wm1.projCap ∧
        (isSentinel32 b2 = false → isSentinel32 b1 = false ∧
          ExprDenotes ar2 b2 (Body2.instantiate1 (.fvar openRes.fvarId.toNat Dom2) 0) ∧
          zeta (Body2.instantiate1 (.fvar openRes.fvarId.toNat Dom2) 0) =
            (zeta Body2).instantiate1 (.fvar openRes.fvarId.toNat (zeta Dom2)) 0) := by
      cases hsb1 : isSentinel32 b1 with
      | true =>
        exact ⟨ar1, wm1, fallbackSentinel32, rfl, ArenaExt.refl _, hiA1, hwm1, rfl, rfl, rfl,
               WmEnvKept.refl _, rfl, rfl, rfl, rfl, rfl,
               fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
      | false =>
        rw [ite_false_fs]
        have hi2 := wmInst1_sound 1024 ar1 wm1 (w1.arena.exprArg1 b) openRes.fvarExpr w1.curEpoch
          hiA1 hwm1 (hB2Op.mono hext1) (hfvExprD.mono hext1) (by decide)
        rcases hri2 : wmInst1 1024 ar1 wm1 (w1.arena.exprArg1 b) openRes.fvarExpr w1.curEpoch with ⟨ar2, wm2, b2⟩
        rw [hri2] at hi2
        obtain ⟨hext2, hiA2, hwm2, haS2, haSp2, haC2, heSp2, heC2, heK2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, _, _, _, hb2Ok⟩ := hi2
        exact ⟨ar2, wm2, b2, rfl, hext2, hiA2, hwm2, haS2, haSp2, haC2, ⟨heSp2, heC2, heK2⟩,
               hpSt2, hpFd2, hpMk2, hpSp2, hpC2, fun hns2 =>
               ⟨rfl, hb2Ok hns2, wmInst1_zeta_eq hiA1 (hB2Op.mono hext1) (hfvExprD.mono hext1) (by rw [hri2]; exact hns2)⟩⟩
    obtain ⟨ar2, wm2, b2, hr2, hext2, hiA2, hwm2, haS2, haSp2, haC2, hEnv2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hb2Ok⟩ := hPair2
    rw [hr2, prod_fst_mk_fs, prod_snd_mk_fs, prod_fst_mk_fs, prod_snd_mk_fs]
    have hext12 : ArenaExt w1.arena ar2 := (hextOp.trans hext1).trans hext2
    have hEnv12 : WmEnvKept w1.wm wm2 := WmEnvKept.trans ⟨heSp1, heC1, heK1⟩ hEnv2
    have ⟨hsvCl, hacCl, hentCl, hfvCl⟩ := closeBinder_spec hsvOp hacOp (hentOp.mono (hext1.trans hext2))
    refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun _ => ?_) (fun hns2 => ?_)
    · have hwFail : WorkerInv envAt { w1 with arena := ar2, wm := wm2, fvars := fv1.closeBinder } :=
        (hpb1.inv'.withArenaWm hext12 hiA2 hwm2).withFVars (hfvExtOp.trans hfvCl) hsvCl hacCl hentCl
      exact ⟨hpb1.trans ⟨hext12, hwFail, hsaClose, rfl, rfl, rfl, Nat.le_refl _,
               haSp2.trans haSp1, haC2.trans haC1,
               fun _ _ => by unfold WmArea.argAt; rw [haS2, haS1],
               hpSp2.trans hpSp1, hpC2.trans hpC1,
               fun _ _ => by rw [hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
               hEnv12⟩,
             fun h => absurd h acceptVerdict_ne_fallback_fs⟩
    · obtain ⟨hns1, hB2D, hZeta2⟩ := hb2Ok hns2
      have hB1D := (hb1Ok hns1).mono hext2
      have hZeta1 : zeta (Body1.instantiate1 (.fvar openRes.fvarId.toNat Dom2) 0) =
          (zeta Body1).instantiate1 (.fvar openRes.fvarId.toNat (zeta Dom2)) 0 :=
        wmInst1_zeta_eq hiOp hB1Op hfvExprD (by rw [hri1]; exact hns1)
      have ⟨hActB1Op, hRCB1Op⟩ := renCanon_open_binder hpb1.inv'.fvarValid hsvOp hpb1.inv'.fvarChain hacOp
        hfvExtOp hadOp hstkOldOp hstkTopOp hltOp hcdOp
        ((hpb1.activeExpr_iff Dom2).mpr hAct2.1) ((hpb1.activeExpr_iff Body1).mpr hAct1.2)
      have ⟨hActB2Op, hRCB2Op⟩ := renCanon_open_binder hpb1.inv'.fvarValid hsvOp hpb1.inv'.fvarChain hacOp
        hfvExtOp hadOp hstkOldOp hstkTopOp hltOp hcdOp
        ((hpb1.activeExpr_iff Dom2).mpr hAct2.1) ((hpb1.activeExpr_iff Body2).mpr hAct2.2)
      let wOp := { w1 with arena := ar2, wm := wm2, fvars := fv1 }
      have hwOp : WorkerInv envAt wOp :=
        (hpb1.inv'.withArenaWm hext12 hiA2 hwm2).withFVars hfvExtOp hsvOp hacOp (hentOp.mono (hext1.trans hext2))
      have hBody := ih.hDefEq wOp b1 b2
        (Body1.instantiate1 (.fvar openRes.fvarId.toNat Dom2) 0)
        (Body2.instantiate1 (.fvar openRes.fvarId.toNat Dom2) 0)
        hwOp hB1D hB2D hActB1Op hActB2Op
      rcases hrBody : defEqKhm fuel wOp b1 b2 with ⟨w2, okBody⟩
      rw [hrBody] at hBody
      rw [prod_fst_mk_fs, prod_snd_mk_fs]
      obtain ⟨hpb2, hBodyOk⟩ := hBody
      have ⟨hsvCl2, hacCl2, hentCl2, hfvCl2⟩ := closeBinder_spec hpb2.inv'.fvarValid hpb2.inv'.fvarChain hpb2.inv'.fvarEntries
      have hsaClose2 : FVarSameActive w1.fvars w2.fvars.closeBinder := by
        have h1 : FVarSameActive fv1.closeBinder w2.fvars.closeBinder := by
          obtain ⟨hextF, hadF, hstkF⟩ := hpb2.fvarSame
          unfold ScopedFVarTable.closeBinder
          have hne1 : (fv1.activeDepth == (0 : UInt32)) = false := by
            cases hb : (fv1.activeDepth == (0 : UInt32)) with
            | false => rfl
            | true =>
              have h0 : (0 : UInt32).toNat = 0 := rfl
              have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb); omega
          have hne2 : (w2.fvars.activeDepth == (0 : UInt32)) = false := by rw [hadF]; exact hne1
          rw [hne1, hne2, ite_false_fs, ite_false_fs]
          refine ⟨⟨hextF.maxFVars_eq, hextF.activeCap_eq, hextF.nextFVar_le, hextF.parent_agree⟩,
                  by dsimp only; rw [hadF], fun m hm => ?_⟩
          have h1n : (1 : UInt32).toNat = 1 := rfl
          have hsub : (fv1.activeDepth - (1 : UInt32)).toNat = w1.fvars.activeDepth.toNat := by
            rw [u32_sub_toNat_fs (by show 1 ≤ fv1.activeDepth.toNat; omega), hadOp]; omega
          have hm' : m < wOp.fvars.activeDepth.toNat := by
            change m < (fv1.activeDepth - (1 : UInt32)).toNat at hm
            change m < fv1.activeDepth.toNat; omega
          exact hstkF m hm'
        exact hsaClose.trans h1
      have hpb12 : WorkerPostBase envAt w1 { w2 with fvars := w2.fvars.closeBinder } :=
        ⟨hext12.trans hpb2.arenaExt, hpb2.inv'.withFVars hfvCl2 hsvCl2 hacCl2 hentCl2, hsaClose2,
         hpb2.epEq, hpb2.tlEq, hpb2.tcEq, hpb2.mrLe,
         hpb2.argSpEq.trans (haSp2.trans haSp1), hpb2.argCapEq.trans (haC2.trans haC1),
         fun idx hidx => (hpb2.argKept idx (by change idx.toNat < wm2.argSp.toNat; rw [haSp2, haSp1]; exact hidx)).trans
           (by unfold WmArea.argAt; rw [haS2, haS1]),
         hpb2.projSpEq.trans (hpSp2.trans hpSp1), hpb2.projCapEq.trans (hpC2.trans hpC1),
         fun idx hidx => by
           have ⟨p1, p2, p3⟩ := hpb2.projKept idx (by change idx < wm2.projSp.toNat; rw [hpSp2, hpSp1]; exact hidx)
           rw [p1, p2, p3]; change wm2.projStruct.getD idx 0 = _ ∧ _ ∧ _
           rw [hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
         hEnv12.trans hpb2.envKept⟩
      refine ⟨hpb1.trans hpb12, fun hacc lim caps hlim hcomp hcs => ?_⟩
      have hDEdom := hDomOk hokDT lim caps (Nat.le_trans hpb2.mrLe hlim) hcomp hcs
      have hDEbod := hBodyOk hacc lim caps hlim (hpb1.tcEq ▸ hcomp) ((hpb1.arenaExt.trans hext12).env_eq_get ▸ hcs)
      rw [hpb2.activeDepth_eq, hadOp, hpb2.renCanon_eq hwOp hActB1Op, hpb2.renCanon_eq hwOp hActB2Op,
          hRCB1Op hZeta1, hRCB2Op hZeta2] at hDEbod
      have hdCl : w2.fvars.closeBinder.activeDepth = w1.fvars.activeDepth := hsaClose2.activeDepth_eq
      have hrcA : renCanon w2.fvars.closeBinder A = renCanon w1.fvars A :=
        renCanon_sameActive hpb1.inv'.fvarValid (hpb2.epEq ▸ hsvCl2) hsaClose2 ((hpb1.activeExpr_iff A).mpr hActA)
      have hrcB : renCanon w2.fvars.closeBinder B = renCanon w1.fvars B :=
        renCanon_sameActive hpb1.inv'.fvarValid (hpb2.epEq ▸ hsvCl2) hsaClose2 ((hpb1.activeExpr_iff B).mpr hActB)
      change KhmDefEq (envAt lim) w2.fvars.closeBinder.activeDepth.toNat
        (renCanon w2.fvars.closeBinder A) (renCanon w2.fvars.closeBinder B)
      rw [hdCl, hrcA, hrcB]
      have hpwMeta : mb1.pw = mb2.pw := by rw [hm1, hm2, hpwEq]
      cases isLam with
      | false => exact .forallE hDEdom hDEbod hpwMeta
      | true => exact .lam hDEdom hDEbod hpwMeta

private theorem defEqCoreKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
      ActiveExpr w.fvars A → ActiveExpr w.fvars B →
      DefEqKhmPost envAt w A B (defEqCoreKhm (fuel + 1) w a b) := by
  intro w a b A B hw hA hB hActA hActB
  obtain ⟨rest, _, _, _, _, hEq, _, _, _, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq w) a) b]
  refine unfold_brec_step_fs (M := FastBrecM) (P := DefEqKhmPost envAt w A B)
    (fun m bm => defEqCoreKhm._f m bm w a b) (fun m bm hm hbm => ?_)
  delta defEqCoreKhm._f
  refine whnfKhm_match3_elim_fs (M := FastBrecM) (P := DefEqKhmPost envAt w A B)
    m (fun n b' hm' hb' => ?_) (hm ▸ Nat.succ_ne_zero fuel)
  cases hm; cases hm'; cases hbm; cases hb'
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  extract_lets ta tb dom1 dom2
  -- 1. Sort / Sort
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hSS => ?_) (fun _ => ?_)
  · have ⟨hSa, hSb⟩ := (Bool.and_eq_true _ _).mp hSS
    have hta : w.arena.exprTag a = etagSort := (beqU32_eq_true _ _).mp hSa
    have htb : w.arena.exprTag b = etagSort := (beqU32_eq_true _ _).mp hSb
    cases hA with
    | sort _ _ ha0 huA =>
      cases hB with
      | sort _ _ hb0 huB =>
        have hlv := lvlIsEquiv_sound w.toWmState (w.arena.exprArg0 a) (w.arena.exprArg0 b) 64
          hw.toWmLvlState_inv (ha0 ▸ huA) (hb0 ▸ huB)
        rcases hrlv : lvlIsEquiv w.toWmState (w.arena.exprArg0 a) (w.arena.exprArg0 b) 64 with ⟨st1, ok⟩
        rw [hrlv] at hlv
        delta trySameConstSpineKhm.match_1; rw [prod_casesOn_mk_fs]
        obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hlvl1, hlvOk⟩ := hlv
        have hpb1 := hw.ofWmLvlState_post hext1 hexpr1 hwm1 hep1 htl1 htc1 hmr1 hlvl1
        refine ⟨hpb1, fun hacc lim caps _ _ _ => ?_⟩
        cases ok with
        | false => rw [ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
        | true => exact .sort (hlvOk rfl)
      | bvar _ ht _ | fvar _ ht _ _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
      | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
    | bvar _ ht _ | fvar _ ht _ _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
    | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 2. FVar / FVar with equal fvarId
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hFF => ?_) (fun _ => ?_)
  · have ⟨hF12, hEqId⟩ := (Bool.and_eq_true _ _).mp hFF
    have ⟨hFa, hFb⟩ := (Bool.and_eq_true _ _).mp hF12
    have hta : w.arena.exprTag a = etagFVar := (beqU32_eq_true _ _).mp hFa
    have htb : w.arena.exprTag b = etagFVar := (beqU32_eq_true _ _).mp hFb
    have hId : w.arena.exprArg0 a = w.arena.exprArg0 b := (beqU32_eq_true _ _).mp hEqId
    cases hA with
    | fvar _ _ ha0 _ _ =>
      cases hB with
      | fvar _ _ hb0 _ _ =>
        have hfid : _ = _ := ha0.symm.trans (hId.trans hb0)
        subst hfid
        exact ⟨WorkerPostBase.refl hw, fun _ _ _ _ _ _ => .fvar⟩
      | bvar _ ht _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
      | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
    | bvar _ ht _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
    | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 3. NatLit / NatLit
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hNN => ?_) (fun _ => ?_)
  · have ⟨hNa, hNb⟩ := (Bool.and_eq_true _ _).mp hNN
    have hAeq := hA.nat_inv hNa
    have hBeq := hB.nat_inv hNb
    refine ⟨WorkerPostBase.refl hw, fun hacc _ _ _ _ _ => ?_⟩
    cases hbq : (w.arena.exprNatVal a).beq (w.arena.exprNatVal b) with
    | false => rw [hbq, ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
    | true =>
      have hEqN := Nat.eq_of_beq_eq_true hbq
      rw [hAeq, hBeq, hEqN]; exact .refl
  -- 4. StrLit / StrLit
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun _ => ?_) (fun _ => ?_)
  · refine ⟨WorkerPostBase.refl hw, fun hacc _ _ _ _ _ => ?_⟩
    cases hsq : w.arena.strLitEq a b with
    | false => rw [hsq, ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
    | true =>
      obtain rfl := strLitEq_sound w.arena a b hA hB hsq
      exact .refl
  -- 5. ForallE/ForallE or Lam/Lam
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hBind => ?_) (fun _ => ?_)
  · rcases (Bool.or_eq_true _ _).mp hBind with hForall | hLam
    · have ⟨hFa, hFb⟩ := (Bool.and_eq_true _ _).mp hForall
      have hta : w.arena.exprTag a = etagForallE := (beqU32_eq_true _ _).mp hFa
      have htb : w.arena.exprTag b = etagForallE := (beqU32_eq_true _ _).mp hFb
      have hALive := hA.live; have hBLive := hB.live
      cases hA with
      | @forallE _ _ _ D1 B1 _ _ ha0 ha1 hD1 hB1 =>
        cases hB with
        | @forallE _ _ _ D2 B2 _ _ hb0 hb1 hD2 hB2 =>
          exact defEqCoreKhm_binder (dom1 := dom1) (dom2 := dom2) ih false hw hALive hBLive
            (by dsimp only [dom1]; rw [ha0]; exact hD1) (ha1 ▸ hB1)
            (by dsimp only [dom2]; rw [hb0]; exact hD2) (hb1 ▸ hB2) rfl rfl hActA hActB
        | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
        | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
        | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
        | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
      | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
    · have ⟨hLa, hLb⟩ := (Bool.and_eq_true _ _).mp hLam
      have hta : w.arena.exprTag a = etagLam := (beqU32_eq_true _ _).mp hLa
      have htb : w.arena.exprTag b = etagLam := (beqU32_eq_true _ _).mp hLb
      have hALive := hA.live; have hBLive := hB.live
      cases hA with
      | @lam _ _ _ D1 B1 _ _ ha0 ha1 hD1 hB1 =>
        cases hB with
        | @lam _ _ _ D2 B2 _ _ hb0 hb1 hD2 hB2 =>
          exact defEqCoreKhm_binder (dom1 := dom1) (dom2 := dom2) ih true hw hALive hBLive
            (by dsimp only [dom1]; rw [ha0]; exact hD1) (ha1 ▸ hB1)
            (by dsimp only [dom2]; rw [hb0]; exact hD2) (hb1 ▸ hB2) rfl rfl hActA hActB
        | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
        | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | forallE _ ht _ _ _ _
        | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
        | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | forallE _ ht _ _ _ _
      | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 6. WHNF core both -> fast proof-irrel -> lazy delta -> fast proof-irrel -> stuck
  have hWa := ih.hWhnf false w a A hw hA hActA
  rcases hrWa : whnfKhm fuel false w a with ⟨w1, a1⟩
  rw [hrWa] at hWa
  delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb1, hWaOk⟩ := hWa
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
    (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hns1 => ?_)
  obtain ⟨A1, hA1D, _, _, hActA1, hRedA1⟩ := hWaOk hns1
  have hWb := ih.hWhnf false w1 b B hpb1.inv' (hB.mono hpb1.arenaExt) ((hpb1.activeExpr_iff B).mpr hActB)
  rcases hrWb : whnfKhm fuel false w1 b with ⟨w2, b1⟩
  rw [hrWb] at hWb
  rw [prod_casesOn_mk_fs]
  obtain ⟨hpb2, hWbOk⟩ := hWb
  have hpb12 := hpb1.trans hpb2
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
    (fun _ => ⟨hpb12, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hns2 => ?_)
  obtain ⟨B1, hB1D, _, _, hActB1, hRedB1⟩ := hWbOk hns2
  have hA1D2 : ExprDenotes w2.arena a1 A1 := hA1D.mono hpb2.arenaExt
  have hActA12 : ActiveExpr w2.fvars A1 := (hpb2.activeExpr_iff A1).mpr hActA1
  have hLift12 : ∀ (wX : ConIxWorker) (hpbX : WorkerPostBase envAt w2 wX),
      (∀ lim caps, wX.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w2.taskCaps caps = true → CapsSound w2.arena.env envAt lim caps →
        KhmDefEq (envAt lim) wX.fvars.activeDepth.toNat (renCanon wX.fvars A1) (renCanon wX.fvars B1)) →
      ∀ lim caps, wX.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
        KhmDefEq (envAt lim) wX.fvars.activeDepth.toNat (renCanon wX.fvars A) (renCanon wX.fvars B) := by
    intro wX hpbX hDE1 lim caps hlim hcomp hcs
    have hDE := hDE1 lim caps hlim (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)
    have hRA := hRedA1 lim caps (Nat.le_trans (Nat.le_trans hpb2.mrLe hpbX.mrLe) hlim) hcomp hcs
    have hRB := hRedB1 lim caps (Nat.le_trans hpbX.mrLe hlim) (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
    have hpb2X := hpb2.trans hpbX
    rw [hpb2X.activeDepth_eq, hpb2X.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff A).mpr hActA),
        hpbX.renCanon_eq hpb2.inv' ((hpb12.activeExpr_iff B).mpr hActB)]
    rw [hpb2X.renCanon_eq hpb1.inv' hActA1, hpbX.renCanon_eq hpb2.inv' hActB1] at hDE
    have hDE' : KhmDefEq (envAt lim) w1.fvars.activeDepth.toNat (renCanon w1.fvars A1) (renCanon w2.fvars B1) := by
      rw [← hpb2X.activeDepth_eq]; exact hDE
    have hRB' : KhmRedLE_C (envAt lim) w1.fvars.activeDepth.toNat (renCanon w2.fvars B) (renCanon w2.fvars B1) := by
      rw [← hpb2.activeDepth_eq]; exact hRB
    exact khmRedLE_C_defEq_left (hw.envSim.storeNoLetE lim) hRA
      (khmRedLE_C_defEq_right (hw.envSim.storeNoLetE lim) hRB' hDE' (renCanon_noLetE _ _))
      (renCanon_noLetE _ _)
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun heq1 => ?_) (fun _ => ?_)
  · obtain rfl := (beqU32_eq_true _ _).mp heq1
    obtain rfl := hA1D2.det hB1D
    exact ⟨hpb12, fun _ => hLift12 w2 (WorkerPostBase.refl hpb2.inv') (fun _ _ _ _ _ => .refl)⟩
  · have hPF1a := checkProofFastVisible_sound hpb2.inv' hA1D2
    rcases hrPF1a : checkProofFastVisible w2 a1 with ⟨w2a, pf1a⟩
    rw [hrPF1a] at hPF1a
    delta inferCoreKhm.match_5; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb2a, ha2a, _, hfv2a, hpf1aOk⟩ := hPF1a
    have hPair1b : ∃ w2b pf1b,
        (if pf1a = true then checkProofFastVisible w2a b1 else (w2a, false)) = (w2b, pf1b) ∧
        WorkerPostBase envAt w2a w2b ∧ w2b.fvars = w2a.fvars ∧
        (pf1b = true → pf1a = true ∧ ∀ lim, w2b.maxReadLim.toNat ≤ lim.toNat →
          isProofFast (envAt lim).find? (renCanon w2b.fvars B1) = true) := by
      cases pf1a with
      | false => exact ⟨w2a, false, rfl, WorkerPostBase.refl hpb2a.inv', rfl, fun h => Bool.noConfusion h⟩
      | true =>
        rw [ite_true_fs]
        have hPF1b := checkProofFastVisible_sound hpb2a.inv' (ha2a ▸ hB1D)
        rcases hrPF1b : checkProofFastVisible w2a b1 with ⟨w2b, pf1b⟩
        rw [hrPF1b] at hPF1b
        obtain ⟨hpb2b, _, _, hfv2b, hpf1bOk⟩ := hPF1b
        exact ⟨w2b, pf1b, rfl, hpb2b, hfv2b, fun ht => ⟨rfl, hfv2b ▸ hpf1bOk ht⟩⟩
    obtain ⟨w2b, pf1b, hrPF1b, hpb2b, hfv2b, hpf1bOk⟩ := hPair1b
    rw [hrPF1b, prod_fst_mk_fs, prod_snd_mk_fs]
    have hpb2ab := hpb2a.trans hpb2b
    refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hpf1T => ?_) (fun _ => ?_)
    · obtain ⟨hpf1aT, hpf1B⟩ := hpf1bOk hpf1T
      refine ⟨hpb12.trans hpb2ab, fun _ => hLift12 w2b hpb2ab (fun lim _ hlim _ _ => ?_)⟩
      rw [hfv2b, hfv2a]
      exact .proofFast (hpf1aOk hpf1aT lim (Nat.le_trans hpb2b.mrLe hlim)) (hfv2a ▸ hfv2b ▸ hpf1B lim hlim)
    · have hLazy := ih.hLazyDelta w2b a1 b1 A1 B1 hpb2b.inv'
        (hA1D2.mono hpb2ab.arenaExt) (hB1D.mono hpb2ab.arenaExt)
        ((hpb2ab.activeExpr_iff A1).mpr hActA12) ((hpb2ab.activeExpr_iff B1).mpr hActB1)
      rcases hrLazy : defEqLazyDeltaKhm fuel w2b a1 b1 with ⟨w3, a2, b2, matched⟩
      rw [hrLazy] at hLazy
      delta defEqCoreKhm.match_3; rw [prod_casesOn_mk_fs, prod_casesOn_mk_fs]
      obtain ⟨hpb3, A2, B2, hA2D, hB2D, _, _, hActA2, _, _, hActB2, hReds3, hM3⟩ := hLazy
      have hpb23 := hpb2ab.trans hpb3
      have hLift23 : ∀ (wX : ConIxWorker) (hpbX : WorkerPostBase envAt w3 wX),
          (∀ lim caps, wX.maxReadLim.toNat ≤ lim.toNat →
            capsCompatible w3.taskCaps caps = true → CapsSound w3.arena.env envAt lim caps →
            KhmDefEq (envAt lim) wX.fvars.activeDepth.toNat (renCanon wX.fvars A2) (renCanon wX.fvars B2)) →
          ∀ lim caps, wX.maxReadLim.toNat ≤ lim.toNat →
            capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
            KhmDefEq (envAt lim) wX.fvars.activeDepth.toNat (renCanon wX.fvars A) (renCanon wX.fvars B) := by
        intro wX hpbX hDE2
        refine hLift12 wX (hpb23.trans hpbX) (fun lim caps hlim hcomp hcs => ?_)
        have hDE := hDE2 lim caps hlim (hpb23.tcEq ▸ hcomp) (hpb23.arenaExt.env_eq_get ▸ hcs)
        have ⟨hRA2, hRB2⟩ := hReds3 lim caps (Nat.le_trans hpbX.mrLe hlim) (hpb2ab.tcEq ▸ hcomp) (hpb2ab.arenaExt.env_eq_get ▸ hcs)
        rw [hpbX.activeDepth_eq, hpbX.renCanon_eq hpb3.inv' ((hpb23.activeExpr_iff A1).mpr hActA12),
            hpbX.renCanon_eq hpb3.inv' ((hpb23.activeExpr_iff B1).mpr hActB1)]
        rw [hpbX.activeDepth_eq, hpbX.renCanon_eq hpb3.inv' hActA2, hpbX.renCanon_eq hpb3.inv' hActB2] at hDE
        exact khmRedLE_C_defEq_left (hw.envSim.storeNoLetE lim) hRA2
          (khmRedLE_C_defEq_right (hw.envSim.storeNoLetE lim) hRB2 hDE (renCanon_noLetE _ _))
          (renCanon_noLetE _ _)
      refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hmb => ?_) (fun _ => ?_)
      · rcases (Bool.or_eq_true _ _).mp hmb with hmT | heq2
        · refine ⟨hpb12.trans hpb23, fun _ => hLift12 w3 hpb23 (fun lim caps hlim hcomp hcs => ?_)⟩
          exact hM3 hmT lim caps hlim (hpb2ab.tcEq ▸ hcomp) (hpb2ab.arenaExt.env_eq_get ▸ hcs)
        · obtain rfl := (beqU32_eq_true _ _).mp heq2
          obtain rfl := hA2D.det hB2D
          exact ⟨hpb12.trans hpb23, fun _ => hLift23 w3 (WorkerPostBase.refl hpb3.inv') (fun _ _ _ _ _ => .refl)⟩
      · have hPF2a := checkProofFastVisible_sound hpb3.inv' hA2D
        rcases hrPF2a : checkProofFastVisible w3 a2 with ⟨w3a, pf2a⟩
        rw [hrPF2a] at hPF2a
        rw [prod_fst_mk_fs, prod_snd_mk_fs]
        obtain ⟨hpb3a, ha3a, _, hfv3a, hpf2aOk⟩ := hPF2a
        have hPair2b : ∃ w3b pf2b,
            (if pf2a = true then checkProofFastVisible w3a b2 else (w3a, false)) = (w3b, pf2b) ∧
            WorkerPostBase envAt w3a w3b ∧ w3b.fvars = w3a.fvars ∧
            (pf2b = true → pf2a = true ∧ ∀ lim, w3b.maxReadLim.toNat ≤ lim.toNat →
              isProofFast (envAt lim).find? (renCanon w3b.fvars B2) = true) := by
          cases pf2a with
          | false => exact ⟨w3a, false, rfl, WorkerPostBase.refl hpb3a.inv', rfl, fun h => Bool.noConfusion h⟩
          | true =>
            rw [ite_true_fs]
            have hPF2b := checkProofFastVisible_sound hpb3a.inv' (ha3a ▸ hB2D)
            rcases hrPF2b : checkProofFastVisible w3a b2 with ⟨w3b, pf2b⟩
            rw [hrPF2b] at hPF2b
            obtain ⟨hpb3b, _, _, hfv3b, hpf2bOk⟩ := hPF2b
            exact ⟨w3b, pf2b, rfl, hpb3b, hfv3b, fun ht => ⟨rfl, hfv3b ▸ hpf2bOk ht⟩⟩
        obtain ⟨w3b, pf2b, hrPF2b, hpb3b, hfv3b, hpf2bOk⟩ := hPair2b
        rw [hrPF2b, prod_fst_mk_fs, prod_snd_mk_fs]
        have hpb3ab := hpb3a.trans hpb3b
        refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hpf2T => ?_) (fun _ => ?_)
        · obtain ⟨hpf2aT, hpf2B⟩ := hpf2bOk hpf2T
          refine ⟨(hpb12.trans hpb23).trans hpb3ab, fun _ => hLift23 w3b hpb3ab (fun lim _ hlim _ _ => ?_)⟩
          rw [hfv3b, hfv3a]
          exact .proofFast (hpf2aOk hpf2aT lim (Nat.le_trans hpb3b.mrLe hlim)) (hfv3a ▸ hfv3b ▸ hpf2B lim hlim)
        · have hStuck := ih.hDefEqStuck w3b a2 b2 A2 B2 hpb3b.inv'
            (hA2D.mono hpb3ab.arenaExt) (hB2D.mono hpb3ab.arenaExt)
            ((hpb3ab.activeExpr_iff A2).mpr hActA2) ((hpb3ab.activeExpr_iff B2).mpr hActB2)
          rcases hrStuck : defEqStuckKhm fuel w3b a2 b2 with ⟨w4, verdict⟩
          rw [hrStuck] at hStuck
          obtain ⟨hpb4, hStuckOk⟩ := hStuck
          refine ⟨((hpb12.trans hpb23).trans hpb3ab).trans hpb4, fun hacc => hLift23 w4 (hpb3ab.trans hpb4) (fun lim caps hlim hcomp hcs => ?_)⟩
          exact hStuckOk hacc lim caps hlim (hpb3ab.tcEq ▸ hcomp) (hpb3ab.arenaExt.env_eq_get ▸ hcs)

private theorem defEqStuckKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
      ActiveExpr w.fvars A → ActiveExpr w.fvars B →
      DefEqKhmPost envAt w A B (defEqStuckKhm (fuel + 1) w a b) := by
  intro w a b A B hw hA hB hActA hActB
  obtain ⟨rest, _, _, _, _, _, hEq, _, _, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq w) a) b]
  refine unfold_brec_step_fs (M := FastBrecM) (P := DefEqKhmPost envAt w A B)
    (fun m bm => defEqStuckKhm._f m bm w a b) (fun m bm hm hbm => ?_)
  delta defEqStuckKhm._f
  refine whnfKhm_match3_elim_fs (M := FastBrecM) (P := DefEqKhmPost envAt w A B)
    m (fun n b' hm' hb' => ?_) (hm ▸ Nat.succ_ne_zero fuel)
  cases hm; cases hm'; cases hbm; cases hb'
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  extract_lets ta tb na nb
  -- 1. Sort / Sort
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hSS => ?_) (fun _ => ?_)
  · have ⟨hSa, hSb⟩ := (Bool.and_eq_true _ _).mp hSS
    have hta : w.arena.exprTag a = etagSort := (beqU32_eq_true _ _).mp hSa
    have htb : w.arena.exprTag b = etagSort := (beqU32_eq_true _ _).mp hSb
    cases hA with
    | sort _ _ ha0 huA =>
      cases hB with
      | sort _ _ hb0 huB =>
        have hlv := lvlIsEquiv_sound w.toWmState (w.arena.exprArg0 a) (w.arena.exprArg0 b) 64
          hw.toWmLvlState_inv (ha0 ▸ huA) (hb0 ▸ huB)
        rcases hrlv : lvlIsEquiv w.toWmState (w.arena.exprArg0 a) (w.arena.exprArg0 b) 64 with ⟨st1, ok⟩
        rw [hrlv] at hlv
        delta trySameConstSpineKhm.match_1; rw [prod_casesOn_mk_fs]
        obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hlvl1, hlvOk⟩ := hlv
        have hpb1 := hw.ofWmLvlState_post hext1 hexpr1 hwm1 hep1 htl1 htc1 hmr1 hlvl1
        refine ⟨hpb1, fun hacc _ _ _ _ _ => ?_⟩
        cases ok with
        | false => rw [ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
        | true => exact .sort (hlvOk rfl)
      | bvar _ ht _ | fvar _ ht _ _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
      | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
    | bvar _ ht _ | fvar _ ht _ _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
    | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 2. FVar / FVar
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hFF => ?_) (fun _ => ?_)
  · have ⟨hF12, hEqId⟩ := (Bool.and_eq_true _ _).mp hFF
    have ⟨hFa, hFb⟩ := (Bool.and_eq_true _ _).mp hF12
    have hta : w.arena.exprTag a = etagFVar := (beqU32_eq_true _ _).mp hFa
    have htb : w.arena.exprTag b = etagFVar := (beqU32_eq_true _ _).mp hFb
    have hId : w.arena.exprArg0 a = w.arena.exprArg0 b := (beqU32_eq_true _ _).mp hEqId
    cases hA with
    | fvar _ _ ha0 _ _ =>
      cases hB with
      | fvar _ _ hb0 _ _ =>
        have hfid : _ = _ := ha0.symm.trans (hId.trans hb0)
        subst hfid
        exact ⟨WorkerPostBase.refl hw, fun _ _ _ _ _ _ => .fvar⟩
      | bvar _ ht _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
      | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
    | bvar _ ht _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
    | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 3. Const / Const
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hCC => ?_) (fun _ => ?_)
  · have ⟨hCa, hCb⟩ := (Bool.and_eq_true _ _).mp hCC
    obtain ⟨us1, hAeq, _, _⟩ := hA.const_inv hCa
    obtain ⟨us2, hBeq, _, _⟩ := hB.const_inv hCb
    refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
      (fun _ => ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hcidF => ?_)
    have hcidEq : w.arena.exprArg0 a = w.arena.exprArg0 b := by
      cases hb : (w.arena.exprArg0 a == w.arena.exprArg0 b) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (w.arena.exprArg0 a != w.arena.exprArg0 b) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at hcidF; exact Bool.noConfusion hcidF
    have hcl := constLvlsIsEquiv_sound w.toWmState a b hw.toWmLvlState_inv
      (hAeq ▸ hA) (hBeq ▸ hB) hCa hCb
    rcases hrCL : constLvlsIsEquiv w.toWmState a b with ⟨st1, ok⟩
    rw [hrCL] at hcl
    delta trySameConstSpineKhm.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hlvl1, hclOk⟩ := hcl
    have hpb1 := hw.ofWmLvlState_post hext1 hexpr1 hwm1 hep1 htl1 htc1 hmr1 hlvl1
    refine ⟨hpb1, fun hacc _ _ _ _ _ => ?_⟩
    cases ok with
    | false => rw [ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
    | true =>
      rw [hAeq, hBeq, hcidEq]
      exact .const (hclOk rfl)
  -- 4. ForallE/ForallE or Lam/Lam -> defEqCoreKhm
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun _ => ih.hDefEqCore w a b A B hw hA hB hActA hActB) (fun _ => ?_)
  -- 5. NatLit / NatLit
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hNN => ?_) (fun _ => ?_)
  · have ⟨hNa, hNb⟩ := (Bool.and_eq_true _ _).mp hNN
    have hAeq := hA.nat_inv hNa; have hBeq := hB.nat_inv hNb
    refine ⟨WorkerPostBase.refl hw, fun hacc _ _ _ _ _ => ?_⟩
    cases hbq : (w.arena.exprNatVal a).beq (w.arena.exprNatVal b) with
    | false => rw [hbq, ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
    | true => rw [hAeq, hBeq, Nat.eq_of_beq_eq_true hbq]; exact .refl
  -- 6. StrLit / StrLit
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun _ => ?_) (fun _ => ?_)
  · refine ⟨WorkerPostBase.refl hw, fun hacc _ _ _ _ _ => ?_⟩
    cases hsq : w.arena.strLitEq a b with
    | false => rw [hsq, ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
    | true => obtain rfl := strLitEq_sound w.arena a b hA hB hsq; exact .refl
  -- 7. NatLit 0 vs Nat.zero
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hNZ => ?_) (fun _ => ?_)
  · have ⟨hNZ12, hcidZ⟩ := (Bool.and_eq_true _ _).mp hNZ
    have ⟨hNa, hC0b⟩ := (Bool.and_eq_true _ _).mp hNZ12
    have hAeq := hA.nat_inv hNa
    have htb : w.arena.exprTag b = etagConst0 := (beqU32_eq_true _ _).mp hC0b
    have hZcid : w.arena.exprArg0 b = cidNatZero := (beqU32_eq_true _ _).mp hcidZ
    have hBeq : B = .const natZeroName [] := by
      cases hB with
      | const0 _ _ hb0 => rw [← hb0, hZcid]; exact congrArg (Expr.const · []) (hw.envSim.pinnedRoles cidNatZero .natZero rfl)
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
      | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
    refine ⟨WorkerPostBase.refl hw, fun hacc _ _ _ _ _ => ?_⟩
    cases hbq : (w.arena.exprNatVal a).beq 0 with
    | false => rw [hbq, ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
    | true => rw [hAeq, hBeq, Nat.eq_of_beq_eq_true hbq]; exact .natZero
  -- 8. Nat.zero vs NatLit 0
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hZN => ?_) (fun _ => ?_)
  · have ⟨hZN12, hcidZ⟩ := (Bool.and_eq_true _ _).mp hZN
    have ⟨hNb, hC0a⟩ := (Bool.and_eq_true _ _).mp hZN12
    have hBeq := hB.nat_inv hNb
    have hta : w.arena.exprTag a = etagConst0 := (beqU32_eq_true _ _).mp hC0a
    have hZcid : w.arena.exprArg0 a = cidNatZero := (beqU32_eq_true _ _).mp hcidZ
    have hAeq : A = .const natZeroName [] := by
      cases hA with
      | const0 _ _ ha0 => rw [← ha0, hZcid]; exact congrArg (Expr.const · []) (hw.envSim.pinnedRoles cidNatZero .natZero rfl)
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
      | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
    refine ⟨WorkerPostBase.refl hw, fun hacc _ _ _ _ _ => ?_⟩
    cases hbq : (w.arena.exprNatVal b).beq 0 with
    | false => rw [hbq, ite_false_fs] at hacc; exact absurd hacc acceptVerdict_ne_fallback_fs
    | true => rw [hAeq, hBeq, Nat.eq_of_beq_eq_true hbq]; exact .symm .natZero
  -- 9. NatLit (k+1) vs Nat.succ x
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hNS => ?_) (fun _ => ?_)
  · have ⟨hNS123, hcidS⟩ := (Bool.and_eq_true _ _).mp hNS
    have ⟨hNS12, hC0bf⟩ := (Bool.and_eq_true _ _).mp hNS123
    have ⟨hNa, hAppB⟩ := (Bool.and_eq_true _ _).mp hNS12
    have hAeq := hA.nat_inv hNa
    have htb : w.arena.exprTag b = etagApp := (beqU32_eq_true _ _).mp hAppB
    have htbf : w.arena.exprTag (w.arena.exprArg0 b) = etagConst0 := (beqU32_eq_true _ _).mp hC0bf
    have hScid : w.arena.exprArg0 (w.arena.exprArg0 b) = cidNatSucc := (beqU32_eq_true _ _).mp hcidS
    cases hB with
    | @app _ _ _ Fb Xb _ _ hb0 hb1 hBf hBx =>
      have hBfeq : Fb = Expr.const natSuccName [] := by
        cases hBf with
        | const0 _ _ hbf0 =>
          rw [← hbf0, ← hb0, hScid]; exact congrArg (Expr.const · []) (hw.envSim.pinnedRoles cidNatSucc .natSucc rfl)
        | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
        | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
        | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
        | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [← hb0, htbf] at ht; exact absurd ht (by decide)
      refine ite_elim_fs (P := DefEqKhmPost envAt w A _)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hn0 => ?_)
      have hnpos : na ≠ 0 := fun h => by
        rw [h] at hn0; exact Bool.noConfusion ((by decide : Nat.beq 0 0 = true).symm.trans hn0)
      have hmk := mkNatLit_spec w.arena (na - 1) w.curEpoch hw.arenaInv
      rcases hrmk : w.arena.mkNatLit (na - 1) w.curEpoch with ⟨ar1, litPrev⟩
      rw [hrmk] at hmk
      delta inferProjFinish.match_3; rw [prod_casesOn_mk_fs]
      obtain ⟨hext1, hi1, hLitOk⟩ := hmk
      have hpb1 : WorkerPostBase envAt w { w with arena := ar1 } :=
        ⟨hext1, hw.withArena hext1 hi1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
         rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
      refine ite_elim_fs (P := DefEqKhmPost envAt w A _)
        (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hnsL => ?_)
      have hLitD := hLitOk hnsL
      have hDE := ih.hDefEq { w with arena := ar1 } litPrev (w.arena.exprArg1 b) (.lit (.natVal (na - 1))) _
        (hw.withArena hext1 hi1) hLitD ((hb1 ▸ hBx).mono hext1) trivial hActB.2
      rcases hrDE : defEqKhm fuel { w with arena := ar1 } litPrev (w.arena.exprArg1 b) with ⟨w2, ok⟩
      rw [hrDE] at hDE
      obtain ⟨hpb2, hDEOk⟩ := hDE
      refine ⟨hpb1.trans hpb2, fun hacc lim caps hlim hcomp hcs => ?_⟩
      have h1 := hDEOk hacc lim caps hlim hcomp (hext1.env_eq_get ▸ hcs)
      rw [hAeq, hBfeq]
      show KhmDefEq (envAt lim) w2.fvars.activeDepth.toNat (.lit (.natVal na)) (.app (.const natSuccName []) (renCanon w2.fvars _))
      rw [show na = (na - 1) + 1 by omega]
      exact .natSucc h1
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
  -- 10. Nat.succ x vs NatLit (k+1)
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hSN => ?_) (fun _ => ?_)
  · have ⟨hSN123, hcidS⟩ := (Bool.and_eq_true _ _).mp hSN
    have ⟨hSN12, hC0af⟩ := (Bool.and_eq_true _ _).mp hSN123
    have ⟨hNb, hAppA⟩ := (Bool.and_eq_true _ _).mp hSN12
    have hBeq := hB.nat_inv hNb
    have hta : w.arena.exprTag a = etagApp := (beqU32_eq_true _ _).mp hAppA
    have htaf : w.arena.exprTag (w.arena.exprArg0 a) = etagConst0 := (beqU32_eq_true _ _).mp hC0af
    have hScid : w.arena.exprArg0 (w.arena.exprArg0 a) = cidNatSucc := (beqU32_eq_true _ _).mp hcidS
    cases hA with
    | @app _ _ _ Fa Xa _ _ ha0 ha1 hAf hAx =>
      have hAfeq : Fa = Expr.const natSuccName [] := by
        cases hAf with
        | const0 _ _ haf0 =>
          rw [← haf0, ← ha0, hScid]; exact congrArg (Expr.const · []) (hw.envSim.pinnedRoles cidNatSucc .natSucc rfl)
        | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
        | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
        | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
        | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [← ha0, htaf] at ht; exact absurd ht (by decide)
      refine ite_elim_fs (P := DefEqKhmPost envAt w _ B)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hn0 => ?_)
      have hnpos : nb ≠ 0 := fun h => by
        rw [h] at hn0; exact Bool.noConfusion ((by decide : Nat.beq 0 0 = true).symm.trans hn0)
      have hmk := mkNatLit_spec w.arena (nb - 1) w.curEpoch hw.arenaInv
      rcases hrmk : w.arena.mkNatLit (nb - 1) w.curEpoch with ⟨ar1, litPrev⟩
      rw [hrmk] at hmk
      delta inferProjFinish.match_3; rw [prod_casesOn_mk_fs]
      obtain ⟨hext1, hi1, hLitOk⟩ := hmk
      have hpb1 : WorkerPostBase envAt w { w with arena := ar1 } :=
        ⟨hext1, hw.withArena hext1 hi1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
         rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
      refine ite_elim_fs (P := DefEqKhmPost envAt w _ B)
        (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hnsL => ?_)
      have hLitD := hLitOk hnsL
      have hDE := ih.hDefEq { w with arena := ar1 } (w.arena.exprArg1 a) litPrev _ (.lit (.natVal (nb - 1)))
        (hw.withArena hext1 hi1) ((ha1 ▸ hAx).mono hext1) hLitD hActA.2 trivial
      rcases hrDE : defEqKhm fuel { w with arena := ar1 } (w.arena.exprArg1 a) litPrev with ⟨w2, ok⟩
      rw [hrDE] at hDE
      obtain ⟨hpb2, hDEOk⟩ := hDE
      refine ⟨hpb1.trans hpb2, fun hacc lim caps hlim hcomp hcs => ?_⟩
      have h1 := hDEOk hacc lim caps hlim hcomp (hext1.env_eq_get ▸ hcs)
      rw [hBeq, hAfeq]
      show KhmDefEq (envAt lim) w2.fvars.activeDepth.toNat (.app (.const natSuccName []) (renCanon w2.fvars _)) (.lit (.natVal nb))
      rw [show nb = (nb - 1) + 1 by omega]
      exact .symm (.natSucc (.symm h1))
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 11. App / App
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hAA => ?_) (fun _ => ?_)
  · have ⟨hAa, hAb⟩ := (Bool.and_eq_true _ _).mp hAA
    have hta : w.arena.exprTag a = etagApp := (beqU32_eq_true _ _).mp hAa
    have htb : w.arena.exprTag b = etagApp := (beqU32_eq_true _ _).mp hAb
    have hA0 := hA; have hB0 := hB
    cases hA with
    | @app _ _ _ Fa Xa _ _ ha0 ha1 hFa hXa =>
      cases hB with
      | @app _ _ _ Fb Xb _ _ hb0 hb1 hFb hXb =>
        have hSC := ih.hSameConst w a b (.app Fa Xa) (.app Fb Xb) hw hA0 hB0 hActA hActB
        rcases hrSC : trySameConstSpineKhm fuel w a b with ⟨w1, okConst⟩
        rw [hrSC] at hSC
        delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
        obtain ⟨hpb1, hSCOk⟩ := hSC
        refine ite_elim_fs (P := DefEqKhmPost envAt w (.app Fa Xa) (.app Fb Xb))
          (fun hAcc => ⟨hpb1, fun _ => hSCOk ((beqU32_eq_true _ _).mp hAcc)⟩) (fun _ => ?_)
        have hFa1 : ExprDenotes w1.arena (w1.arena.exprArg0 a) Fa := by
          rw [hpb1.arenaExt.exprArg0_eq hA0.live, ha0]; exact hFa.mono hpb1.arenaExt
        have hFb1 : ExprDenotes w1.arena (w1.arena.exprArg0 b) Fb := by
          rw [hpb1.arenaExt.exprArg0_eq hB0.live, hb0]; exact hFb.mono hpb1.arenaExt
        have hFn := ih.hDefEq w1 (w1.arena.exprArg0 a) (w1.arena.exprArg0 b) Fa Fb hpb1.inv' hFa1 hFb1
          ((hpb1.activeExpr_iff Fa).mpr hActA.1) ((hpb1.activeExpr_iff Fb).mpr hActB.1)
        rcases hrFn : defEqKhm fuel w1 (w1.arena.exprArg0 a) (w1.arena.exprArg0 b) with ⟨w2, okFn⟩
        rw [hrFn] at hFn
        rw [prod_casesOn_mk_fs]
        obtain ⟨hpb2, hFnOk⟩ := hFn
        have hpb12 := hpb1.trans hpb2
        refine ite_elim_fs (P := DefEqKhmPost envAt w (.app Fa Xa) (.app Fb Xb)) (fun hFnAcc => ?_) (fun _ => ?_)
        · have hFnAccT : okFn = acceptVerdict32 := (beqU32_eq_true _ _).mp hFnAcc
          have hXa2 : ExprDenotes w2.arena (w2.arena.exprArg1 a) Xa := by
            rw [hpb12.arenaExt.exprArg1_eq hA0.live, ha1]; exact hXa.mono hpb12.arenaExt
          have hXb2 : ExprDenotes w2.arena (w2.arena.exprArg1 b) Xb := by
            rw [hpb12.arenaExt.exprArg1_eq hB0.live, hb1]; exact hXb.mono hpb12.arenaExt
          have hArg := ih.hDefEq w2 (w2.arena.exprArg1 a) (w2.arena.exprArg1 b) Xa Xb hpb2.inv' hXa2 hXb2
            ((hpb12.activeExpr_iff Xa).mpr hActA.2) ((hpb12.activeExpr_iff Xb).mpr hActB.2)
          rcases hrArg : defEqKhm fuel w2 (w2.arena.exprArg1 a) (w2.arena.exprArg1 b) with ⟨w3, okArg⟩
          rw [hrArg] at hArg
          rw [prod_casesOn_mk_fs]
          obtain ⟨hpb3, hArgOk⟩ := hArg
          have hpb13 := hpb12.trans hpb3
          refine ite_elim_fs (P := DefEqKhmPost envAt w (.app Fa Xa) (.app Fb Xb)) (fun hArgAcc => ?_) (fun _ => ?_)
          · have hArgAccT : okArg = acceptVerdict32 := (beqU32_eq_true _ _).mp hArgAcc
            refine ⟨hpb13, fun _ lim caps hlim hcomp hcs => ?_⟩
            have h1 := hFnOk hFnAccT lim caps (Nat.le_trans hpb3.mrLe hlim) (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
            have h2 := hArgOk hArgAccT lim caps hlim (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)
            show KhmDefEq (envAt lim) w3.fvars.activeDepth.toNat
              (.app (renCanon w3.fvars Fa) (renCanon w3.fvars Xa))
              (.app (renCanon w3.fvars Fb) (renCanon w3.fvars Xb))
            rw [hpb3.activeDepth_eq, hpb3.renCanon_eq hpb2.inv' ((hpb12.activeExpr_iff Fa).mpr hActA.1),
                hpb3.renCanon_eq hpb2.inv' ((hpb12.activeExpr_iff Fb).mpr hActB.1)]
            rw [hpb3.activeDepth_eq] at h2
            exact .app h1 h2
          · have hPU := ih.hProofOrUnit w3 a b (.app Fa Xa) (.app Fb Xb) hpb3.inv'
              (hA0.mono hpb13.arenaExt) (hB0.mono hpb13.arenaExt)
              ((hpb13.activeExpr_iff _).mpr hActA) ((hpb13.activeExpr_iff _).mpr hActB)
            rcases hrPU : tryProofIrrelOrUnitKhm fuel w3 a b with ⟨w4, okPU⟩
            rw [hrPU] at hPU
            obtain ⟨hpb4, hPUOk⟩ := hPU
            exact ⟨hpb13.trans hpb4, fun hacc lim caps hlim hcomp hcs =>
              hPUOk hacc lim caps hlim (hpb13.tcEq ▸ hcomp) (hpb13.arenaExt.env_eq_get ▸ hcs)⟩
        · have hPU := ih.hProofOrUnit w2 a b (.app Fa Xa) (.app Fb Xb) hpb2.inv'
            (hA0.mono hpb12.arenaExt) (hB0.mono hpb12.arenaExt)
            ((hpb12.activeExpr_iff _).mpr hActA) ((hpb12.activeExpr_iff _).mpr hActB)
          rcases hrPU : tryProofIrrelOrUnitKhm fuel w2 a b with ⟨w3, okPU⟩
          rw [hrPU] at hPU
          obtain ⟨hpb3, hPUOk⟩ := hPU
          exact ⟨hpb12.trans hpb3, fun hacc lim caps hlim hcomp hcs =>
            hPUOk hacc lim caps hlim (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)⟩
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
      | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 12. Proj / Proj
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hPP => ?_) (fun _ => ?_)
  · have ⟨hPP123, hFld⟩ := (Bool.and_eq_true _ _).mp hPP
    have ⟨hPP12, hStr⟩ := (Bool.and_eq_true _ _).mp hPP123
    have ⟨hPa, hPb⟩ := (Bool.and_eq_true _ _).mp hPP12
    have hta : w.arena.exprTag a = etagProj := (beqU32_eq_true _ _).mp hPa
    have htb : w.arena.exprTag b = etagProj := (beqU32_eq_true _ _).mp hPb
    have hStrEq : w.arena.exprArg0 a = w.arena.exprArg0 b := (beqU32_eq_true _ _).mp hStr
    have hFldEq : w.arena.extra0At (w.arena.exprArg1 a) = w.arena.extra0At (w.arena.exprArg1 b) := (beqU32_eq_true _ _).mp hFld
    have hA0 := hA; have hB0 := hB
    cases hA with
    | @proj _ _ _ _ _ Sa _ _ ha0 ha1 _ hex0a hex1a hSa =>
      cases hB with
      | @proj _ _ _ _ _ Sb _ _ hb0 hb1 _ hex0b hex1b hSb =>
        have hSub := ih.hDefEq w (w.arena.extra1At (w.arena.exprArg1 a)) (w.arena.extra1At (w.arena.exprArg1 b)) Sa Sb
          hw (by rw [ha1, hex1a]; exact hSa) (by rw [hb1, hex1b]; exact hSb) hActA hActB
        rcases hrSub : defEqKhm fuel w (w.arena.extra1At (w.arena.exprArg1 a)) (w.arena.extra1At (w.arena.exprArg1 b)) with ⟨w1, okSub⟩
        rw [hrSub] at hSub
        delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
        obtain ⟨hpb1, hSubOk⟩ := hSub
        refine ite_elim_fs (P := DefEqKhmPost envAt w _ _) (fun hAcc => ?_) (fun _ => ?_)
        · have hAccT : okSub = acceptVerdict32 := (beqU32_eq_true _ _).mp hAcc
          refine ⟨hpb1, fun _ lim caps hlim hcomp hcs => ?_⟩
          have h1 := hSubOk hAccT lim caps hlim hcomp hcs
          have hsc : _ = _ := ha0.symm.trans (hStrEq.trans hb0)
          have hfi : _ = _ := hex0a.symm.trans ((congrArg w.arena.extra0At ha1.symm).trans (hFldEq.trans ((congrArg w.arena.extra0At hb1).trans hex0b)))
          subst hsc; subst hfi
          exact .proj h1
        · have hPU := ih.hProofOrUnit w1 a b _ _ hpb1.inv' (hA0.mono hpb1.arenaExt) (hB0.mono hpb1.arenaExt)
            ((hpb1.activeExpr_iff _).mpr hActA) ((hpb1.activeExpr_iff _).mpr hActB)
          rcases hrPU : tryProofIrrelOrUnitKhm fuel w1 a b with ⟨w2, okPU⟩
          rw [hrPU] at hPU
          obtain ⟨hpb2, hPUOk⟩ := hPU
          exact ⟨hpb1.trans hpb2, fun hacc lim caps hlim hcomp hcs =>
            hPUOk hacc lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)⟩
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
      | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 13. Eta left (`ta == etagLam`)
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hLa => ?_) (fun _ => ?_)
  · have hta : w.arena.exprTag a = etagLam := (beqU32_eq_true _ _).mp hLa
    have hA0 := hA
    cases hA with
    | @lam _ _ _ Ty1 Body1 _ _ _ _ _ _ =>
      have hEta := ih.hFunEta w a b Ty1 Body1 B _ hw hA0 hB hActA hActB
      rcases hrEta : tryFunEtaKhm fuel w a b with ⟨w1, okEta⟩
      rw [hrEta] at hEta
      delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
      obtain ⟨hpb1, hEtaOk⟩ := hEta
      refine ite_elim_fs (P := DefEqKhmPost envAt w _ B)
        (fun hAcc => ⟨hpb1, fun _ => hEtaOk ((beqU32_eq_true _ _).mp hAcc)⟩) (fun _ => ?_)
      have hPU := ih.hProofOrUnit w1 a b _ B hpb1.inv' (hA0.mono hpb1.arenaExt) (hB.mono hpb1.arenaExt)
        ((hpb1.activeExpr_iff _).mpr hActA) ((hpb1.activeExpr_iff B).mpr hActB)
      rcases hrPU : tryProofIrrelOrUnitKhm fuel w1 a b with ⟨w2, okPU⟩
      rw [hrPU] at hPU
      obtain ⟨hpb2, hPUOk⟩ := hPU
      exact ⟨hpb1.trans hpb2, fun hacc lim caps hlim hcomp hcs =>
        hPUOk hacc lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)⟩
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [hta] at ht; exact absurd ht (by decide)
  -- 14. Eta right (`tb == etagLam`)
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hLb => ?_) (fun _ => ?_)
  · have htb : w.arena.exprTag b = etagLam := (beqU32_eq_true _ _).mp hLb
    have hB0 := hB
    cases hB with
    | @lam _ _ _ Ty2 Body2 _ _ _ _ _ _ =>
      have hEta := ih.hFunEta w b a Ty2 Body2 A _ hw hB0 hA hActB hActA
      rcases hrEta : tryFunEtaKhm fuel w b a with ⟨w1, okEta⟩
      rw [hrEta] at hEta
      delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
      obtain ⟨hpb1, hEtaOk⟩ := hEta
      refine ite_elim_fs (P := DefEqKhmPost envAt w A _)
        (fun hAcc => ⟨hpb1, fun _ lim caps hlim hcomp hcs => .symm (hEtaOk ((beqU32_eq_true _ _).mp hAcc) lim caps hlim hcomp hcs)⟩)
        (fun _ => ?_)
      have hPU := ih.hProofOrUnit w1 a b A _ hpb1.inv' (hA.mono hpb1.arenaExt) (hB0.mono hpb1.arenaExt)
        ((hpb1.activeExpr_iff A).mpr hActA) ((hpb1.activeExpr_iff _).mpr hActB)
      rcases hrPU : tryProofIrrelOrUnitKhm fuel w1 a b with ⟨w2, okPU⟩
      rw [hrPU] at hPU
      obtain ⟨hpb2, hPUOk⟩ := hPU
      exact ⟨hpb1.trans hpb2, fun hacc lim caps hlim hcomp hcs =>
        hPUOk hacc lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)⟩
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htb] at ht; exact absurd ht (by decide)
  -- 15. Final fallback: proof irrelevance / unit-like
  exact ih.hProofOrUnit w a b A B hw hA hB hActA hActB

private theorem inferKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (isIO : Bool) (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
      InferKhmPost envAt isIO w E (inferKhm (fuel + 1) isIO w e) := by
  intro isIO w e E hw hE hAct
  obtain ⟨rest, _, _, _, _, _, _, _, hEq, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq isIO) w) e]
  refine unfold_brec_step_fs (M := FastBrecM) (P := InferKhmPost envAt isIO w E)
    (fun m bm => inferKhm._f m bm isIO w e) (fun m bm hm hbm => ?_)
  delta inferKhm._f
  refine whnfKhm_match3_elim_fs (M := FastBrecM) (P := InferKhmPost envAt isIO w E)
    m (fun n b' hm' hb' => ?_) (hm ▸ Nat.succ_ne_zero fuel)
  cases hm; cases hm'; cases hbm; cases hb'
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
    (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
    (fun _ => ?_)
  extract_lets hit savedLim w0
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hHitT => ?_) (fun _ => ?_)
  · have hHitSpec : hit.reqLim.toNat ≤ w.taskLimit.toNat ∧
        ∃ cp, capsCompatible cp w.taskCaps = true ∧
          InferCacheEntry envAt (if isIO then .io else .full) w.arena w.fvars e hit.val hit.reqLim cp := by
      dsimp only [hit] at hHitT ⊢
      cases isIO with
      | true => rw [ite_true_fs] at hHitT ⊢; exact EpochMap32.getHit_sound hw.inferIOInv e w.taskLimit w.taskCaps hHitT
      | false => rw [ite_false_fs] at hHitT ⊢; exact EpochMap32.getHit_sound hw.inferInv e w.taskLimit w.taskCaps hHitT
    obtain ⟨hReqLe, cp, hcpComp, _, E0, T, hE0, hTD, _, hSub, hSelf, hInfE⟩ := hHitSpec
    obtain rfl := hE0.det hE
    obtain ⟨hpbN, haN, _, hfvN, hReqRec⟩ := noteReadLim_workerInv hw hReqLe
    refine ⟨hpbN, fun _ => ?_⟩
    rw [haN, hfvN]
    refine ⟨T, hTD, hSub, hSelf, fVarsOrdered_of_sub hAct hSub hSelf, fun lim caps hlim hcomp hcs => ?_⟩
    exact hInfE lim caps w.fvars.activeDepth.toNat (Nat.le_trans hReqRec hlim)
      (capsCompatible_trans hcpComp hcomp) hcs (activeExpr_renCanon_ordered hw.fvarValid hw.fvarChain hAct)
  · have hw0 : WorkerInv envAt w0 := hw.withMaxReadLim (Nat.zero_le _)
    have hCore := ih.hInferCore isIO w0 e E hw0 hE hAct
    rcases hrCore : inferCoreKhm fuel isIO w0 e with ⟨w1, tyOut⟩
    rw [hrCore] at hCore
    delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb1, hCoreOk⟩ := hCore
    have hMaxLe : (u32Max savedLim w1.maxReadLim).toNat ≤ w1.taskLimit.toNat :=
      u32Max_le_fs (hpb1.tlEq.symm ▸ hw.readLimLe) hpb1.inv'.readLimLe
    refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hSens => ?_) (fun hNs => ?_)
    · have hwF : WorkerInv envAt { w1 with maxReadLim := u32Max savedLim w1.maxReadLim } :=
        hpb1.inv'.withMaxReadLim hMaxLe
      exact ⟨⟨hpb1.arenaExt, hwF, hpb1.fvarSame, hpb1.epEq, hpb1.tlEq, hpb1.tcEq,
              (u32Max_spec_fs savedLim w1.maxReadLim).1,
              hpb1.argSpEq, hpb1.argCapEq, hpb1.argKept,
              hpb1.projSpEq, hpb1.projCapEq, hpb1.projKept, hpb1.envKept⟩,
             fun h => by rw [hSens] at h; exact Bool.noConfusion h⟩
    · obtain ⟨T, hTD, hSub, hSelf, hActT, hInf1⟩ := hCoreOk hNs
      extract_lets subReq w2
      have hCacheEntry : InferCacheEntry envAt (if isIO then .io else .full) w1.arena w1.fvars e tyOut subReq w1.taskCaps := by
        refine ⟨hNs, E, T, hE.mono hpb1.arenaExt, hTD, activeExpr_in_session hpb1.inv'.fvarValid ((hpb1.activeExpr_iff E).mpr hAct),
                hSub, hSelf, fun lim c d hlim hcomp hcs hOrdD => ?_⟩
        have hInf0 := hInf1 lim c hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
        have hOrdA : FVarsOrdered (· < w1.fvars.activeDepth.toNat) (renCanon w1.fvars E) :=
          activeExpr_renCanon_ordered hpb1.inv'.fvarValid hpb1.inv'.fvarChain ((hpb1.activeExpr_iff E).mpr hAct)
        exact khmInferLE_C_lower_lift (EnvExt.refl _) (hw.envSim.storeClosed lim)
          (Nat.min_le_right d _) (Nat.min_le_left d _) (fVarsOrdered_min hOrdD hOrdA) hInf0
      have hw2Inv : WorkerInv envAt w2 := by
        dsimp only [w2]
        cases isIO with
        | true =>
          rw [ite_true_fs]
          exact ⟨hpb1.inv'.epNe0, hpb1.inv'.arenaInv, hpb1.inv'.wmWF, hpb1.inv'.fvarValid, hpb1.inv'.fvarChain,
                 hpb1.inv'.fvarEntries, hpb1.inv'.whnfCoreInv, hpb1.inv'.whnfInv, hpb1.inv'.inferInv,
                 EpochMap32.insert_inv hpb1.inv'.inferIOInv hCacheEntry, hpb1.inv'.defeqInv, hpb1.inv'.lvlCacheInv,
                 hpb1.inv'.envSim, hpb1.inv'.capsSound, hMaxLe⟩
        | false =>
          rw [ite_false_fs]
          exact ⟨hpb1.inv'.epNe0, hpb1.inv'.arenaInv, hpb1.inv'.wmWF, hpb1.inv'.fvarValid, hpb1.inv'.fvarChain,
                 hpb1.inv'.fvarEntries, hpb1.inv'.whnfCoreInv, hpb1.inv'.whnfInv,
                 EpochMap32.insert_inv hpb1.inv'.inferInv hCacheEntry, hpb1.inv'.inferIOInv, hpb1.inv'.defeqInv,
                 hpb1.inv'.lvlCacheInv, hpb1.inv'.envSim, hpb1.inv'.capsSound, hMaxLe⟩
      have hw2Fields : w2.arena = w1.arena ∧ w2.wm = w1.wm ∧ w2.fvars = w1.fvars ∧
          w2.curEpoch = w1.curEpoch ∧ w2.taskLimit = w1.taskLimit ∧ w2.taskCaps = w1.taskCaps ∧
          w2.maxReadLim = u32Max savedLim subReq := by
        dsimp only [w2]
        cases isIO with
        | true => rw [ite_true_fs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | false => rw [ite_false_fs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨ha2, hwm2, hfv2, hep2, htl2, htc2, hmr2⟩ := hw2Fields
      refine ⟨⟨ha2 ▸ hpb1.arenaExt, hw2Inv, hfv2 ▸ hpb1.fvarSame, hep2.trans hpb1.epEq,
               htl2.trans hpb1.tlEq, htc2.trans hpb1.tcEq,
               by rw [hmr2]; exact (u32Max_spec_fs savedLim subReq).1,
               by rw [hwm2]; exact hpb1.argSpEq, by rw [hwm2]; exact hpb1.argCapEq,
               fun idx hidx => by rw [hwm2]; exact hpb1.argKept idx hidx,
               by rw [hwm2]; exact hpb1.projSpEq, by rw [hwm2]; exact hpb1.projCapEq,
               fun idx hidx => by rw [hwm2]; exact hpb1.projKept idx hidx,
               by rw [hwm2]; exact hpb1.envKept⟩,
              fun _ => ?_⟩
      rw [ha2, hfv2]
      refine ⟨T, hTD, hSub, hSelf, hActT, fun lim caps hlim hcomp hcs => ?_⟩
      rw [hmr2] at hlim
      exact hInf1 lim caps (Nat.le_trans (u32Max_spec_fs savedLim subReq).2.1 hlim) hcomp hcs

private theorem fVarsOrdered_instantiateList_closed {S : Nat → Prop} :
    ∀ {vs : List (Expr .anon)},
      (∀ v ∈ vs, v.bvarBound = 0 ∧ FVarsOrdered S v) →
      ∀ (e : Expr .anon) (k : Nat),
        FVarsOrdered S e → FVarsOrdered S (e.instantiateList vs k)
  | [], _, e, k, he => by rw [instantiateList_nil_fs]; exact he
  | a :: vs, hvs, e, k, he => by
    have ⟨haBv, haOrd⟩ := hvs a (List.Mem.head _)
    have hrest : ∀ v ∈ vs, v.bvarBound = 0 ∧ FVarsOrdered S v :=
      fun v hv => hvs v (List.Mem.tail _ hv)
    rw [instantiateList_cons_closed haBv (fun v hv => (hrest v hv).1) e k]
    exact fVarsOrdered_instantiate1 haOrd k (fVarsOrdered_instantiateList_closed hrest e (k + 1) he)

private theorem fVarsSub_instantiateList_closed {Target : Expr .anon}
    {vs : List (Expr .anon)} {e : Expr .anon} (k : Nat)
    (heSub : FVarsSub e Target) (heSelf : FVarsSelfOrdered e)
    (hvs : ∀ v ∈ vs, v.bvarBound = 0 ∧ FVarsSub v Target ∧ FVarsSelfOrdered v) :
    FVarsSub (e.instantiateList vs k) Target ∧
    FVarsSelfOrdered (e.instantiateList vs k) := by
  have hOrd := fVarsOrdered_instantiateList_closed (S := OccFVarExpr Target)
    (fun v hv => ⟨(hvs v hv).1, fVarsOrdered_iff_in_and_self.mpr ⟨(hvs v hv).2.1, (hvs v hv).2.2⟩⟩)
    e k (fVarsOrdered_iff_in_and_self.mpr ⟨heSub, heSelf⟩)
  exact fVarsOrdered_iff_in_and_self.mp hOrd

private theorem hasFvar_instantiateLevelParams_fs (ps : List LevelParam) (ls : List Level) :
    ∀ e : Expr .anon, (e.instantiateLevelParams ps ls).hasFvar = e.hasFvar
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ _ => rfl
  | .app f x => by
    simp only [Expr.instantiateLevelParams, Expr.hasFvar,
               hasFvar_instantiateLevelParams_fs ps ls f, hasFvar_instantiateLevelParams_fs ps ls x]
  | .lam t b _ | .forallE t b _ => by
    simp only [Expr.instantiateLevelParams, Expr.hasFvar,
               hasFvar_instantiateLevelParams_fs ps ls t, hasFvar_instantiateLevelParams_fs ps ls b]
  | .letE t v b _ => by
    simp only [Expr.instantiateLevelParams, Expr.hasFvar,
               hasFvar_instantiateLevelParams_fs ps ls t, hasFvar_instantiateLevelParams_fs ps ls v,
               hasFvar_instantiateLevelParams_fs ps ls b]
  | .proj _ _ s => by
    simp only [Expr.instantiateLevelParams, Expr.hasFvar, hasFvar_instantiateLevelParams_fs ps ls s]

private theorem levelEquivExpr_noLetE_right_fs {e₁ e₂ : Expr .anon} (h : LevelEquivExpr e₁ e₂) :
    NoLetE e₂ := by
  induction h with
  | bvar | sort _ | const _ | lit => trivial
  | fvar _ ih | proj _ ih => exact ih
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => exact ⟨ih1, ih2⟩

private theorem levelEquivExpr_noLetE_left_fs {e₁ e₂ : Expr .anon} (h : LevelEquivExpr e₁ e₂) :
    NoLetE e₁ := by
  induction h with
  | bvar | sort _ | const _ | lit => trivial
  | fvar _ ih | proj _ ih => exact ih
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => exact ⟨ih1, ih2⟩

private theorem noFVar_ordered_fs {S : Nat → Prop} {e : Expr .anon} (h : e.hasFvar = false) :
    FVarsOrdered S e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => trivial
  | fvar _ _ => exact Bool.noConfusion h
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp h
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
    exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj _ _ _ ih => exact ih h

private theorem noFVar_renFV_eq_self_fs (ρ : Nat → Nat) {e : Expr .anon} (h : e.hasFvar = false) :
    e.renFV ρ = e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | fvar _ _ => exact Bool.noConfusion h
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
    simp only [Expr.renFV, ih1 h1, ih2 h2]
  | letE _ _ _ _ ih1 ih2 ih3 =>
    have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp h
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
    simp only [Expr.renFV, ih1 h1, ih2 h2, ih3 h3]
  | proj _ _ _ ih => simp only [Expr.renFV, ih h]

private theorem levelEquivExpr_hasFvar_fs {e₁ e₂ : Expr .anon} (h : LevelEquivExpr e₁ e₂) :
    e₁.hasFvar = e₂.hasFvar := by
  induction h with
  | bvar | fvar _ | sort _ | const _ | lit => rfl
  | proj _ ih => exact ih
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => simp only [Expr.hasFvar, ih1, ih2]

private theorem occFVarExpr_instantiate1_mp {v : Expr .anon} {u : Nat} {e : Expr .anon} {k : Nat}
    (h : OccFVarExpr (e.instantiate1 v k) u) : OccFVarExpr e u ∨ OccFVarExpr v u := by
  induction e generalizing k with
  | bvar i =>
    unfold Expr.instantiate1 at h
    split at h
    · exact Or.inr h
    · split at h <;> exact False.elim h
  | fvar _ _ => exact Or.inl h
  | sort _ | const _ _ | lit _ => exact False.elim h
  | app _ _ ih1 ih2 =>
    rcases h with hf | hx
    · exact (ih1 hf).imp Or.inl id
    · exact (ih2 hx).imp Or.inr id
  | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    rcases h with ht | hb
    · exact (ih1 ht).imp Or.inl id
    · exact (ih2 hb).imp Or.inr id
  | letE _ _ _ _ ih1 ih2 ih3 =>
    rcases h with ht | hw | hb
    · exact (ih1 ht).imp Or.inl id
    · exact (ih2 hw).imp (fun h => Or.inr (Or.inl h)) id
    · exact (ih3 hb).imp (fun h => Or.inr (Or.inr h)) id
  | proj _ _ _ ih => exact ih h

private theorem arenaInv_of_lvl_only {a a' : ConIxArena} (hi : ArenaInv a)
    (hext : ArenaExt a a') (hexpr : a'.scratchExprs = a.scratchExprs) (hlvl : ArenaLvlInv a') :
    ArenaInv a' :=
  arenaInv_of_same_exprCount hi hext hlvl (hexpr ▸ hi.sizesOk) (by rw [hexpr])

private theorem fireSem_levelEquiv {entry : ProjEntry .anon} {us₁ us₂ : List Level}
    (h : LevelEquivList us₁ us₂) (hf : FireSem entry us₁) : FireSem entry us₂ := by
  intro hss φ
  rw [Level.eval_subst, ← show Level.substFn φ entry.levelParams us₁ = Level.substFn φ entry.levelParams us₂ from
        funext (Level.substFn_of_evalEqList entry.levelParams (h φ)), ← Level.eval_subst]
  exact hf hss φ

private theorem projTypeAt_levelEquiv (entry : ProjEntry .anon) (hnl : NoLetE entry.body)
    {us₁ us₂ : List Level} {as₁ as₂ : List (Expr .anon)} {p₁ p₂ : Expr .anon}
    (hus : LevelEquivList us₁ us₂) (has : LevelEquivExpr.LevelEquivExprList as₁ as₂)
    (hp : LevelEquivExpr p₁ p₂) :
    LevelEquivExpr (entry.typeAt us₁ as₁ p₁) (entry.typeAt us₂ as₂ p₂) :=
  levelEquivExpr_instantiateList (.cons hp (levelEquivExprList_reverse has)) 0
    (LevelEquivExpr.instantiateLevelParams_congr entry.levelParams hus (noLetE_levelEquiv_refl hnl))

private theorem mkAppN_cons_fs (f a : Expr .anon) (rest : List (Expr .anon)) :
    Expr.mkAppN f (a :: rest) = Expr.mkAppN (.app f a) rest := rfl

private theorem inferSpineWalkKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (isIO : Bool) (w : ConIxWorker) (curTy : ExprId)
      (argBase argCount k envBase envLen : UInt32)
      (CurTy CurHead : Expr .anon) (args envVals : List (Expr .anon)),
      WorkerInv envAt w →
      ExprDenotes w.arena curTy CurTy →
      WmEnvSliceDenotes w.arena w.wm envBase envLen envVals →
      w.wm.envSp.toNat = envBase.toNat + envLen.toNat →
      ArgStackDenotes w.arena w.wm argBase w.wm.argSp args →
      w.wm.argSp.toNat = argBase.toNat + argCount.toNat →
      k.toNat ≤ argCount.toNat →
      ActiveExpr w.fvars CurHead →
      ActiveExpr w.fvars CurTy →
      (∀ v ∈ envVals, ActiveExpr w.fvars v) →
      (∀ a ∈ args.drop k.toNat, ActiveExpr w.fvars a) →
      FVarsSub CurTy CurHead →
      (∀ v ∈ envVals, FVarsSub v CurHead) →
      (∀ (lim caps : UInt32),
        w.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmInferLE_C (envAt lim) (if isIO then .io else .full) w.fvars.activeDepth.toNat
          (renCanon w.fvars CurHead) (renCanon w.fvars (CurTy.instantiateList envVals 0))) →
      InferSpinePost envAt isIO w argBase envBase (Expr.mkAppN CurHead (args.drop k.toNat))
        (inferSpineWalkKhm (fuel + 1) isIO w curTy argBase argCount k envBase envLen) := by
  intro isIO w curTy argBase argCount k envBase envLen CurTy CurHead args envVals
    hw hCurTy hEnv hEnvSp hArgs hArgSp hkLe hActHead hActCurTy hActEnv hActArgs hSubCurTy hSubEnv hInfHead
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, hEq, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hEq isIO) w) curTy) argBase) argCount) k) envBase) envLen]
  refine unfold_brec_step_fs (M := FastBrecM)
    (P := InferSpinePost envAt isIO w argBase envBase (Expr.mkAppN CurHead (args.drop k.toNat)))
    (fun m bm => inferSpineWalkKhm._f m bm isIO w curTy argBase argCount k envBase envLen)
    (fun m bm hm hbm => ?_)
  delta inferSpineWalkKhm._f
  refine whnfKhm_match3_elim_fs (M := FastBrecM)
    (P := InferSpinePost envAt isIO w argBase envBase (Expr.mkAppN CurHead (args.drop k.toNat)))
    m (fun n b' hm' hb' => ?_) (hm ▸ Nat.succ_ne_zero fuel)
  cases hm; cases hm'; cases hbm; cases hb'
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  let Target := Expr.mkAppN CurHead (args.drop k.toNat)
  have hArgsLen : args.length = argCount.toNat := by have := hArgs.2.2.1; omega
  have hEnvBv0 : ∀ v ∈ envVals, v.bvarBound = 0 := by
    intro v hv
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
    exact (hEnv.2.2 idx hidx).2
  have hFailAt : ∀ (wX : ConIxWorker) (aX : ConIxArena) (wmX : WmArea),
      ArenaExt w.arena wX.arena → WorkerInv envAt wX → FVarSameActive w.fvars wX.fvars →
      wX.curEpoch = w.curEpoch → wX.taskLimit = w.taskLimit → wX.taskCaps = w.taskCaps →
      w.maxReadLim.toNat ≤ wX.maxReadLim.toNat →
      ArenaExt wX.arena aX → ArenaInv aX → wmX.WellFormed →
      wmX.argCap = w.wm.argCap →
      (∀ idx : UInt32, idx.toNat < argBase.toNat → wmX.argAt idx = w.wm.argAt idx) →
      wmX.projSp = w.wm.projSp → wmX.projCap = w.wm.projCap →
      (∀ idx : Nat, idx < w.wm.projSp.toNat →
        wmX.projStruct.getD idx 0 = w.wm.projStruct.getD idx 0 ∧
        wmX.projField.getD idx 0 = w.wm.projField.getD idx 0 ∧
        wmX.projArgMark.getD idx 0 = w.wm.projArgMark.getD idx 0) →
      wmX.envCap = w.wm.envCap →
      (∀ idx : UInt32, idx.toNat < envBase.toNat → wmX.envAt idx = w.wm.envAt idx) →
      InferSpinePost envAt isIO w argBase envBase Target
        ({ wX with arena := aX, wm := (wmX.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32) := by
    intro wX aX wmX hextW hwX hfvW hepW htlW htcW hmrW hextA hiA hwmX haC haK hpSp hpC hpK heC heK
    have hwmR : ((wmX.setEnvSp envBase).setArgSp argBase).WellFormed :=
      WmArea.setArgSp_wf (WmArea.setEnvSp_wf hwmX (by rw [heC]; exact Nat.le_trans (by omega : envBase.toNat ≤ w.wm.envSp.toNat) hw.wmWF.2.2.1))
        (by dsimp only [WmArea.setEnvSp]; rw [haC]; exact Nat.le_trans (by omega : argBase.toNat ≤ w.wm.argSp.toNat) hw.wmWF.1)
    exact ⟨hextW.trans hextA, hwX.withArenaWm hextA hiA hwmR, hfvW, hepW, htlW, htcW, hmrW,
           rfl, haC, haK, hpSp, hpC, hpK, rfl, heC, heK,
           fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  -- Base case: `argCount ≤ k`
  refine ite_elim_fs (P := InferSpinePost envAt isIO w argBase envBase Target) (fun hle => ?_) (fun hlt => ?_)
  · have hkGe : argCount.toNat ≤ k.toNat := (u32Le_eq_true _ _).mp hle
    have hDropNil : args.drop k.toNat = [] := List.drop_of_length_le (by omega)
    have hTargetEq : Target = CurHead := by dsimp only [Target]; rw [hDropNil]; rfl
    have hPairBase : ∃ a1 resTy,
        (if (envLen == (0 : UInt32)) = true then (w.arena, curTy)
         else wmInstEnv w.wm envBase envLen w.curEpoch 1024 w.arena 0 curTy) = (a1, resTy) ∧
        ArenaExt w.arena a1 ∧ ArenaInv a1 ∧
        (isSentinel32 resTy = false → ExprDenotes a1 resTy (CurTy.instantiateList envVals 0)) := by
      cases h0 : (envLen == (0 : UInt32)) with
      | true =>
        rw [ite_true_fs]
        have hlen0 : envVals.length = 0 := by rw [hEnv.1]; exact congrArg UInt32.toNat ((beqU32_eq_true _ _).mp h0)
        have hnil : envVals = [] := List.eq_nil_of_length_eq_zero hlen0
        exact ⟨w.arena, curTy, rfl, ArenaExt.refl _, hw.arenaInv, fun _ => by rw [hnil, instantiateList_nil_fs]; exact hCurTy⟩
      | false =>
        rw [ite_false_fs]
        have hiE := wmInstEnv_sound w.wm envBase envLen w.curEpoch 1024 w.arena 0 curTy hw.arenaInv hEnv hCurTy (by decide)
        rcases hriE : wmInstEnv w.wm envBase envLen w.curEpoch 1024 w.arena 0 curTy with ⟨a1, resTy⟩
        rw [hriE] at hiE
        exact ⟨a1, resTy, rfl, hiE⟩
    obtain ⟨a1, resTy, hrB, hext1, hi1, hResOk⟩ := hPairBase
    rw [hrB]; delta inferProjFinish.match_3; rw [prod_casesOn_mk_fs]
    have hwmR : ((w.wm.setEnvSp envBase).setArgSp argBase).WellFormed :=
      WmArea.setArgSp_wf (WmArea.setEnvSp_wf hw.wmWF (Nat.le_trans (by omega : envBase.toNat ≤ w.wm.envSp.toNat) hw.wmWF.2.2.1))
        (by dsimp only [WmArea.setEnvSp]; exact Nat.le_trans (by omega : argBase.toNat ≤ w.wm.argSp.toNat) hw.wmWF.1)
    refine ⟨hext1, hw.withArenaWm hext1 hi1 hwmR, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
            rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ _ => rfl, fun hns => ?_⟩
    have hResD := hResOk hns
    have ⟨hSubR, hSelfR⟩ := fVarsSub_instantiateList_closed (Target := CurHead) 0 hSubCurTy
      (fVarsOrdered_iff_in_and_self.mp hActCurTy).2
      (fun v hv => ⟨hEnvBv0 v hv, hSubEnv v hv, (fVarsOrdered_iff_in_and_self.mp (hActEnv v hv)).2⟩)
    have hActR : ActiveExpr w.fvars (CurTy.instantiateList envVals 0) :=
      fVarsOrdered_instantiateList_closed (fun v hv => ⟨hEnvBv0 v hv, hActEnv v hv⟩) CurTy 0 hActCurTy
    refine ⟨CurTy.instantiateList envVals 0, hResD, hTargetEq ▸ hSubR, hSelfR, hActR, fun lim caps hlim hcomp hcs => ?_⟩
    rw [hTargetEq]
    exact hInfHead lim caps hlim hcomp hcs
  -- Step case: `k < argCount`
  · have hkLt : k.toNat < argCount.toNat := by
      cases Nat.lt_or_ge k.toNat argCount.toNat with
      | inl h => exact h
      | inr h => rw [(u32Le_eq_true _ _).mpr h] at hlt; exact Bool.noConfusion hlt
    have hPairPi : ∃ w1 piTy curEnvLen,
        (if (w.arena.exprTag curTy == etagForallE) = true then (w, curTy, envLen)
         else
          inferProjFinish.match_3 (fun _ => ConIxWorker × ExprId × UInt32)
            (if (envLen == (0 : UInt32)) = true then (w.arena, curTy)
             else wmInstEnv w.wm envBase envLen w.curEpoch 1024 w.arena 0 curTy)
            fun aMat matTy =>
              let wMat := { w with arena := aMat, wm := w.wm.setEnvSp envBase }
              if isSentinel32 matTy = true then (wMat, fallbackSentinel32, 0)
              else
                whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × UInt32) (whnfKhm fuel true wMat matTy)
                  fun wW wh => (wW, wh, 0)) = (w1, piTy, curEnvLen) ∧
        ArenaExt w.arena w1.arena ∧ WorkerInv envAt w1 ∧ FVarSameActive w.fvars w1.fvars ∧
        w1.curEpoch = w.curEpoch ∧ w1.taskLimit = w.taskLimit ∧ w1.taskCaps = w.taskCaps ∧
        w.maxReadLim.toNat ≤ w1.maxReadLim.toNat ∧
        w1.wm.argSp = w.wm.argSp ∧ w1.wm.argCap = w.wm.argCap ∧
        (∀ idx : UInt32, idx.toNat < w.wm.argSp.toNat → w1.wm.argAt idx = w.wm.argAt idx) ∧
        w1.wm.projSp = w.wm.projSp ∧ w1.wm.projCap = w.wm.projCap ∧
        (∀ idx : Nat, idx < w.wm.projSp.toNat →
          w1.wm.projStruct.getD idx 0 = w.wm.projStruct.getD idx 0 ∧
          w1.wm.projField.getD idx 0 = w.wm.projField.getD idx 0 ∧
          w1.wm.projArgMark.getD idx 0 = w.wm.projArgMark.getD idx 0) ∧
        w1.wm.envSp.toNat = envBase.toNat + curEnvLen.toNat ∧
        w1.wm.envCap = w.wm.envCap ∧
        (∀ idx : UInt32, idx.toNat < envBase.toNat → w1.wm.envAt idx = w.wm.envAt idx) ∧
        (isSentinel32 piTy = false →
          ∃ (PiTy : Expr .anon) (envVals1 : List (Expr .anon)),
            ExprDenotes w1.arena piTy PiTy ∧
            WmEnvSliceDenotes w1.arena w1.wm envBase curEnvLen envVals1 ∧
            ActiveExpr w1.fvars PiTy ∧ (∀ v ∈ envVals1, ActiveExpr w1.fvars v) ∧
            FVarsSub PiTy CurHead ∧ (∀ v ∈ envVals1, FVarsSub v CurHead) ∧
            ∀ (lim caps : UInt32), w1.maxReadLim.toNat ≤ lim.toNat →
              capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
              KhmInferLE_C (envAt lim) (if isIO then .io else .full) w1.fvars.activeDepth.toNat
                (renCanon w1.fvars CurHead) (renCanon w1.fvars (PiTy.instantiateList envVals1 0)) ∨
              ∃ T0 : Expr .anon,
                KhmInferLE_C (envAt lim) (if isIO then .io else .full) w1.fvars.activeDepth.toNat
                  (renCanon w1.fvars CurHead) T0 ∧
                KhmRedLE_C (envAt lim) w1.fvars.activeDepth.toNat T0 (renCanon w1.fvars (PiTy.instantiateList envVals1 0))) := by
      cases htagF : (w.arena.exprTag curTy == etagForallE) with
      | true =>
        rw [ite_true_fs]
        exact ⟨w, curTy, envLen, rfl, ArenaExt.refl _, hw, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
               rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
               hEnvSp, rfl, fun _ _ => rfl, fun _ =>
               ⟨CurTy, envVals, hCurTy, hEnv, hActCurTy, hActEnv, hSubCurTy, hSubEnv,
                fun lim caps hlim hcomp hcs => Or.inl (hInfHead lim caps hlim hcomp hcs)⟩⟩
      | false =>
        rw [ite_false_fs]
        have hPairMat : ∃ aMat matTy,
            (if (envLen == (0 : UInt32)) = true then (w.arena, curTy)
             else wmInstEnv w.wm envBase envLen w.curEpoch 1024 w.arena 0 curTy) = (aMat, matTy) ∧
            ArenaExt w.arena aMat ∧ ArenaInv aMat ∧
            (isSentinel32 matTy = false → ExprDenotes aMat matTy (CurTy.instantiateList envVals 0)) := by
          cases h0 : (envLen == (0 : UInt32)) with
          | true =>
            rw [ite_true_fs]
            have hlen0 : envVals.length = 0 := by rw [hEnv.1]; exact congrArg UInt32.toNat ((beqU32_eq_true _ _).mp h0)
            have hnil : envVals = [] := List.eq_nil_of_length_eq_zero hlen0
            exact ⟨w.arena, curTy, rfl, ArenaExt.refl _, hw.arenaInv, fun _ => by rw [hnil, instantiateList_nil_fs]; exact hCurTy⟩
          | false =>
            rw [ite_false_fs]
            have hiE := wmInstEnv_sound w.wm envBase envLen w.curEpoch 1024 w.arena 0 curTy hw.arenaInv hEnv hCurTy (by decide)
            rcases hriE : wmInstEnv w.wm envBase envLen w.curEpoch 1024 w.arena 0 curTy with ⟨aMat, matTy⟩
            rw [hriE] at hiE
            exact ⟨aMat, matTy, rfl, hiE⟩
        obtain ⟨aMat, matTy, hrM, hextM, hiM, hMatOk⟩ := hPairMat
        rw [hrM]; delta inferProjFinish.match_3; rw [prod_casesOn_mk_fs]
        have hwmM : (w.wm.setEnvSp envBase).WellFormed :=
          WmArea.setEnvSp_wf hw.wmWF (Nat.le_trans (by omega : envBase.toNat ≤ w.wm.envSp.toNat) hw.wmWF.2.2.1)
        let wMat := { w with arena := aMat, wm := w.wm.setEnvSp envBase }
        have hwMat : WorkerInv envAt wMat := hw.withArenaWm hextM hiM hwmM
        cases hsm : isSentinel32 matTy with
        | true =>
          rw [ite_true_fs]
          exact ⟨wMat, fallbackSentinel32, 0, rfl, hextM, hwMat, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
                 rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
                 by change envBase.toNat = envBase.toNat + (0 : UInt32).toNat; simp, rfl, fun _ _ => rfl,
                 fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
        | false =>
          rw [ite_false_fs]
          have hMatD := hMatOk hsm
          have hActMat : ActiveExpr wMat.fvars (CurTy.instantiateList envVals 0) :=
            fVarsOrdered_instantiateList_closed (fun v hv => ⟨hEnvBv0 v hv, hActEnv v hv⟩) CurTy 0 hActCurTy
          have ⟨hSubMat, _⟩ := fVarsSub_instantiateList_closed (Target := CurHead) 0 hSubCurTy
            (fVarsOrdered_iff_in_and_self.mp hActCurTy).2
            (fun v hv => ⟨hEnvBv0 v hv, hSubEnv v hv, (fVarsOrdered_iff_in_and_self.mp (hActEnv v hv)).2⟩)
          have hW := ih.hWhnf true wMat matTy (CurTy.instantiateList envVals 0) hwMat hMatD hActMat
          rcases hrW : whnfKhm fuel true wMat matTy with ⟨wW, wh⟩
          rw [hrW] at hW
          delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
          obtain ⟨hpbW, hWOk⟩ := hW
          refine ⟨wW, wh, 0, rfl, hextM.trans hpbW.arenaExt, hpbW.inv', hpbW.fvarSame,
                  hpbW.epEq, hpbW.tlEq, hpbW.tcEq, hpbW.mrLe,
                  hpbW.argSpEq, hpbW.argCapEq, hpbW.argKept,
                  hpbW.projSpEq, hpbW.projCapEq, hpbW.projKept,
                  by rw [hpbW.envKept.1]; change envBase.toNat = envBase.toNat + (0 : UInt32).toNat; simp,
                  hpbW.envKept.2.1, fun idx hidx => hpbW.envKept.2.2 idx hidx, fun hnsW => ?_⟩
          obtain ⟨Wh, hWhD, hSubWh, _, hActWh, hRedWh⟩ := hWOk hnsW
          refine ⟨Wh, [], hWhD, ⟨rfl, by rw [hpbW.envKept.1]; change envBase.toNat + (0 : UInt32).toNat ≤ envBase.toNat; simp,
                                 fun _ hi => by simp at hi⟩,
                  hActWh, (fun _ h => nomatch h), fVarsSub_trans hSubWh hSubMat, (fun _ h => nomatch h),
                  fun lim caps hlim hcomp hcs => Or.inr ⟨renCanon wW.fvars (CurTy.instantiateList envVals 0), ?_, ?_⟩⟩
          · rw [hpbW.activeDepth_eq, hpbW.renCanon_eq hwMat hActHead, hpbW.renCanon_eq hwMat hActMat]
            exact hInfHead lim caps (Nat.le_trans hpbW.mrLe hlim) hcomp hcs
          · rw [instantiateList_nil_fs]
            exact hRedWh lim caps hlim hcomp (hextM.env_eq_get ▸ hcs)
    obtain ⟨w1, piTy, curEnvLen, hrPi, hext1, hw1, hfv1, hep1, htl1, htc1, hmr1,
            haSp1, haC1, haK1, hpSp1, hpC1, hpK1, heSp1, heC1, heK1, hPiOk⟩ := hPairPi
    rw [hrPi]; delta inferSpineWalkKhm.match_3; rw [prod_casesOn_mk_fs]
    refine ite_elim_fs (P := InferSpinePost envAt isIO w argBase envBase Target)
      (fun _ => hFailAt w1 w1.arena w1.wm hext1 hw1 hfv1 hep1 htl1 htc1 hmr1 (ArenaExt.refl _) hw1.arenaInv hw1.wmWF
        haC1 (fun idx hidx => haK1 idx (by omega)) hpSp1 hpC1 hpK1 heC1 heK1)
      (fun hchkPi => ?_)
    have ⟨hnsPi, hneF⟩ := Bool.or_eq_false_iff.mp hchkPi
    have htagPi : w1.arena.exprTag piTy = etagForallE := by
      cases hb : (w1.arena.exprTag piTy == etagForallE) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (w1.arena.exprTag piTy != etagForallE) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at hneF; exact Bool.noConfusion hneF
    obtain ⟨PiTy, envVals1, hPiD, hEnv1, hActPi, hActEnv1, hSubPi, hSubEnv1, hInfPi⟩ := hPiOk hnsPi
    have hEnv1Bv0 : ∀ v ∈ envVals1, v.bvarBound = 0 := by
      intro v hv; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv; exact (hEnv1.2.2 idx hidx).2
    cases hPiD with
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htagPi] at ht; exact absurd ht (by decide)
    | @forallE _ _ _ DomRaw CodBody _ _ ha0 ha1 hDomRawD hCodBodyD =>
      extract_lets domRaw codBody pw arg
      have hDomRawD' : ExprDenotes w1.arena domRaw DomRaw := by dsimp only [domRaw]; rw [ha0]; exact hDomRawD
      have hCodBodyD' : ExprDenotes w1.arena codBody CodBody := by dsimp only [codBody]; rw [ha1]; exact hCodBodyD
      let Arg := args[k.toNat]'(by omega)
      have hDropCons : args.drop k.toNat = Arg :: args.drop (k.toNat + 1) := by
        simpa only [Arg] using List.drop_eq_getElem_cons (by omega : k.toNat < args.length)
      have hActArg : ActiveExpr w1.fvars Arg :=
        (hfv1.activeExpr_iff Arg).mpr (hActArgs Arg (by rw [hDropCons]; exact List.Mem.head _))
      have hArgD : ExprDenotes w1.arena arg Arg := by
        dsimp only [arg]
        have hlt32 := w.wm.argSp.toNat_lt
        have h1n : (1 : UInt32).toNat = 1 := rfl
        have hadd : argBase + argCount = w.wm.argSp :=
          u32_eq_of_toNat_eq_fs (by rw [u32_add_toNat_fs (by omega), hArgSp])
        have hidxLt : (argBase + argCount - (1 : UInt32) - k).toNat < w.wm.argSp.toNat := by
          rw [hadd]
          have hs1 : (w.wm.argSp - (1 : UInt32)).toNat = w.wm.argSp.toNat - 1 := u32_sub_toNat_fs (by omega)
          rw [u32_sub_toNat_fs (by omega), hs1]; omega
        rw [haK1 _ hidxLt, hadd]
        have hEqK : k = UInt32.ofNat k.toNat := u32_eq_of_toNat_eq_fs (by rw [u32_ofNat_toNat_fs (by omega)])
        rw [hEqK]
        exact (hArgs.2.2.2 k.toNat (by omega)).mono hext1
      refine ite_elim_fs (P := InferSpinePost envAt isIO w argBase envBase Target)
        (fun _ => hFailAt w1 w1.arena w1.wm hext1 hw1 hfv1 hep1 htl1 htc1 hmr1 (ArenaExt.refl _) hw1.arenaInv hw1.wmWF
          haC1 (fun idx hidx => haK1 idx (by omega)) hpSp1 hpC1 hpK1 heC1 heK1)
        (fun hclArgN => ?_)
      have hclArg : exprMaskClosed w1.arena arg = true := by
        cases h : exprMaskClosed w1.arena arg <;> simp [h] at hclArgN ⊢
      have hArgBv0 : Arg.bvarBound = 0 := bvarBound_zero_of_exprMaskClosed hw1.arenaInv hArgD hclArg
      have hPairArg : ∃ w2 okArg,
          (if (isIO && pw == pwCodeNever) = true then (w1, acceptVerdict32)
           else
            inferSpineWalkKhm.match_1 (fun _ => ConIxWorker × UInt32)
              (if (curEnvLen == (0 : UInt32) || exprMaskClosed w1.arena domRaw) = true then (w1.arena, domRaw)
               else wmInstEnv w1.wm envBase curEnvLen w1.curEpoch 1024 w1.arena 0 domRaw)
              fun aDom domMat =>
                let wDom := { w1 with arena := aDom }
                if isSentinel32 domMat = true then (wDom, fallbackVerdict32)
                else
                  whnfKhm.match_1 (fun _ => ConIxWorker × UInt32) (inferKhm fuel isIO wDom arg) fun wA ta =>
                    if isSentinel32 ta = true then (wA, fallbackVerdict32)
                    else defEqKhm fuel wA ta domMat) = (w2, okArg) ∧
          WorkerPostBase envAt w1 w2 ∧
          (okArg = acceptVerdict32 →
            (isIO = true ∧ (decodePwCode8 (w1.arena.exprPwCode piTy)).isNever = true) ∨
            ∀ (lim caps : UInt32), w2.maxReadLim.toNat ≤ lim.toNat →
              capsCompatible w1.taskCaps caps = true → CapsSound w1.arena.env envAt lim caps →
              ∃ Ta : Expr .anon,
                KhmInfer (envAt lim) (if isIO then .io else .full) w2.fvars.activeDepth.toNat
                  (renCanon w2.fvars Arg) Ta ∧
                KhmDefEq (envAt lim) w2.fvars.activeDepth.toNat Ta
                  (renCanon w2.fvars (DomRaw.instantiateList envVals1 0))) := by
        cases hskip : (isIO && pw == pwCodeNever) with
        | true =>
          rw [ite_true_fs]
          have ⟨hioT, hpwN⟩ := (Bool.and_eq_true _ _).mp hskip
          have hpwEq : pw = pwCodeNever := (beqU32_eq_true _ _).mp hpwN
          exact ⟨w1, acceptVerdict32, rfl, WorkerPostBase.refl hw1, fun _ =>
            Or.inl ⟨hioT, by dsimp only [pw] at hpwEq; rw [hpwEq]; rfl⟩⟩
        | false =>
          rw [ite_false_fs]
          have hPairDom : ∃ aDom domMat,
              (if (curEnvLen == (0 : UInt32) || exprMaskClosed w1.arena domRaw) = true then (w1.arena, domRaw)
               else wmInstEnv w1.wm envBase curEnvLen w1.curEpoch 1024 w1.arena 0 domRaw) = (aDom, domMat) ∧
              ArenaExt w1.arena aDom ∧ ArenaInv aDom ∧
              (isSentinel32 domMat = false → ExprDenotes aDom domMat (DomRaw.instantiateList envVals1 0)) := by
            cases hsd : (curEnvLen == (0 : UInt32) || exprMaskClosed w1.arena domRaw) with
            | true =>
              rw [ite_true_fs]
              refine ⟨w1.arena, domRaw, rfl, ArenaExt.refl _, hw1.arenaInv, fun _ => ?_⟩
              rcases (Bool.or_eq_true _ _).mp hsd with h0 | hclD
              · have hlen0 : envVals1.length = 0 := by rw [hEnv1.1]; exact congrArg UInt32.toNat ((beqU32_eq_true _ _).mp h0)
                rw [List.eq_nil_of_length_eq_zero hlen0, instantiateList_nil_fs]; exact hDomRawD'
              · rw [maskIsClosed_instantiateList_eq_self (hw1.arenaInv.metaOk hDomRawD').mask hclD]; exact hDomRawD'
            | false =>
              rw [ite_false_fs]
              have hiD := wmInstEnv_sound w1.wm envBase curEnvLen w1.curEpoch 1024 w1.arena 0 domRaw hw1.arenaInv hEnv1 hDomRawD' (by decide)
              rcases hriD : wmInstEnv w1.wm envBase curEnvLen w1.curEpoch 1024 w1.arena 0 domRaw with ⟨aDom, domMat⟩
              rw [hriD] at hiD
              exact ⟨aDom, domMat, rfl, hiD⟩
          obtain ⟨aDom, domMat, hrDom, hextD, hiD, hDomOk⟩ := hPairDom
          rw [hrDom]; delta inferSpineWalkKhm.match_1; rw [prod_casesOn_mk_fs]
          let wDom := { w1 with arena := aDom }
          have hpbD : WorkerPostBase envAt w1 wDom :=
            ⟨hextD, hw1.withArena hextD hiD, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
             rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
          cases hsdm : isSentinel32 domMat with
          | true =>
            rw [ite_true_fs]
            exact ⟨wDom, fallbackVerdict32, rfl, hpbD, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
          | false =>
            rw [ite_false_fs]
            have hDomMatD := hDomOk hsdm
            have hActDomMat : ActiveExpr w1.fvars (DomRaw.instantiateList envVals1 0) :=
              fVarsOrdered_instantiateList_closed (fun v hv => ⟨hEnv1Bv0 v hv, hActEnv1 v hv⟩) DomRaw 0 hActPi.1
            have hIA := ih.hInfer isIO wDom arg Arg (hw1.withArena hextD hiD) (hArgD.mono hextD) hActArg
            rcases hrIA : inferKhm fuel isIO wDom arg with ⟨wA, ta⟩
            rw [hrIA] at hIA
            delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
            obtain ⟨hpbA, hIAOk⟩ := hIA
            cases hsta : isSentinel32 ta with
            | true =>
              rw [ite_true_fs]
              exact ⟨wA, fallbackVerdict32, rfl, hpbD.trans hpbA, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
            | false =>
              rw [ite_false_fs]
              obtain ⟨Ta, hTaD, _, _, hActTa, hInfA⟩ := hIAOk hsta
              have hDE := ih.hDefEq wA ta domMat Ta (DomRaw.instantiateList envVals1 0) hpbA.inv'
                hTaD (hDomMatD.mono hpbA.arenaExt) hActTa ((hpbA.activeExpr_iff _).mpr hActDomMat)
              rcases hrDE : defEqKhm fuel wA ta domMat with ⟨w2, okArg⟩
              rw [hrDE] at hDE
              obtain ⟨hpb2, hDEOk⟩ := hDE
              refine ⟨w2, okArg, rfl, (hpbD.trans hpbA).trans hpb2, fun hacc => Or.inr (fun lim caps hlim hcomp hcs => ?_)⟩
              obtain ⟨Ka, hInfKa, hKaLE⟩ := hInfA lim caps (Nat.le_trans hpb2.mrLe hlim) hcomp (hextD.env_eq_get ▸ hcs)
              have hDE2 := hDEOk hacc lim caps hlim (hpbA.tcEq ▸ hcomp) ((hextD.trans hpbA.arenaExt).env_eq_get ▸ hcs)
              rw [hpb2.renCanon_eq hpbA.inv' hActTa] at hDE2
              refine ⟨Ka, ?_, khmDefEq_levelEquiv (hw.envSim.storeNoLetE lim) hDE2 hKaLE.symm (noLetE_levelEquiv_refl (renCanon_noLetE _ _))⟩
              rw [hpb2.activeDepth_eq, hpb2.renCanon_eq hpbA.inv' ((hpbA.activeExpr_iff Arg).mpr hActArg)]
              exact hInfKa
      obtain ⟨w2, okArg, hrArg, hpb2, hArgOk⟩ := hPairArg
      rw [hrArg]; delta whnfResumeLoop.match_1; rw [prod_casesOn_mk_fs]
      have hFailW2 : ∀ (wmX : WmArea), wmX.WellFormed → wmX.argCap = w2.wm.argCap →
          (∀ idx : UInt32, idx.toNat < argBase.toNat → wmX.argAt idx = w2.wm.argAt idx) →
          wmX.projSp = w2.wm.projSp → wmX.projCap = w2.wm.projCap →
          (∀ idx : Nat, idx < w2.wm.projSp.toNat →
            wmX.projStruct.getD idx 0 = w2.wm.projStruct.getD idx 0 ∧
            wmX.projField.getD idx 0 = w2.wm.projField.getD idx 0 ∧
            wmX.projArgMark.getD idx 0 = w2.wm.projArgMark.getD idx 0) →
          wmX.envCap = w2.wm.envCap →
          (∀ idx : UInt32, idx.toNat < envBase.toNat → wmX.envAt idx = w2.wm.envAt idx) →
          InferSpinePost envAt isIO w argBase envBase Target
            ({ w2 with wm := (wmX.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32) := by
        intro wmX hwmX haCX haKX hpSpX hpCX hpKX heCX heKX
        exact hFailAt w2 w2.arena wmX (hext1.trans hpb2.arenaExt) hpb2.inv' (hfv1.trans hpb2.fvarSame)
          (hpb2.epEq.trans hep1) (hpb2.tlEq.trans htl1) (hpb2.tcEq.trans htc1) (Nat.le_trans hmr1 hpb2.mrLe)
          (ArenaExt.refl _) hpb2.inv'.arenaInv hwmX (haCX.trans (hpb2.argCapEq.trans haC1))
          (fun idx hidx => (haKX idx hidx).trans ((hpb2.argKept idx (by rw [haSp1]; omega)).trans (haK1 idx (by omega))))
          (hpSpX.trans (hpb2.projSpEq.trans hpSp1)) (hpCX.trans (hpb2.projCapEq.trans hpC1))
          (fun idx hidx => by
            have ⟨p1, p2, p3⟩ := hpKX idx (by rw [hpb2.projSpEq, hpSp1]; exact hidx)
            have ⟨q1, q2, q3⟩ := hpb2.projKept idx (by rw [hpSp1]; exact hidx)
            exact ⟨p1.trans (q1.trans (hpK1 idx hidx).1),
                   p2.trans (q2.trans (hpK1 idx hidx).2.1),
                   p3.trans (q3.trans (hpK1 idx hidx).2.2)⟩)
          (heCX.trans (hpb2.envKept.2.1.trans heC1))
          (fun idx hidx => (heKX idx hidx).trans ((hpb2.envKept.2.2 idx (by omega)).trans (heK1 idx hidx)))
      refine ite_elim_fs (P := InferSpinePost envAt isIO w argBase envBase Target)
        (fun _ => hFailW2 w2.wm hpb2.inv'.wmWF rfl (fun _ _ => rfl) rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) rfl (fun _ _ => rfl))
        (fun hokArg => ?_)
      have hokArgT : okArg = acceptVerdict32 := by
        cases hb : (okArg == acceptVerdict32) with
        | true => exact (beqU32_eq_true _ _).mp hb
        | false =>
          have : (okArg != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
          rw [this] at hokArg; exact Bool.noConfusion hokArg
      have hkAdd : (k + (1 : UInt32)).toNat = k.toNat + 1 :=
        u32_add_toNat_fs (by have := argCount.toNat_lt; show k.toNat + 1 < 2 ^ 32; omega)
      have hTargetApp : Target = Expr.mkAppN (.app CurHead Arg) (args.drop (k + (1 : UInt32)).toNat) := by
        dsimp only [Target]; rw [hDropCons, hkAdd]; rfl
      have hInfApp : ∀ (lim caps : UInt32), w2.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w2.taskCaps caps = true → CapsSound w2.arena.env envAt lim caps →
          KhmInferLE_C (envAt lim) (if isIO then .io else .full) w2.fvars.activeDepth.toNat
            (renCanon w2.fvars (.app CurHead Arg))
            (renCanon w2.fvars (CodBody.instantiateList (Arg :: envVals1) 0)) := by
        intro lim caps hlim hcomp hcs
        have hcompW : capsCompatible w.taskCaps caps = true := (hpb2.tcEq.trans htc1) ▸ hcomp
        have hcsW : CapsSound w.arena.env envAt lim caps := (hext1.trans hpb2.arenaExt).env_eq_get ▸ hcs
        have hInstRC : renCanon w2.fvars (Expr.forallE DomRaw CodBody { pw := decodePwCode8 (w1.arena.exprPwCode piTy) } |>.instantiateList envVals1 0) =
            .forallE (renCanon w2.fvars (DomRaw.instantiateList envVals1 0))
              ((renCanon w2.fvars CodBody).instantiateList (envVals1.map (renCanon w2.fvars)) 1)
              { pw := decodePwCode8 (w1.arena.exprPwCode piTy) } := by
          rw [renCanon_instantiateList_closed w2.fvars hEnv1Bv0 _ 0, renCanon_instantiateList_closed w2.fvars hEnv1Bv0 _ 0]
          simp only [renCanon, zeta, renFVarExpr_eq_renFV, Expr.renFV, Expr.instantiateList]
        have hCodRC : renCanon w2.fvars (CodBody.instantiateList (Arg :: envVals1) 0) =
            (((renCanon w2.fvars CodBody).instantiateList (envVals1.map (renCanon w2.fvars)) 1).instantiate1 (renCanon w2.fvars Arg) 0) := by
          rw [renCanon_instantiateList_closed w2.fvars (fun v hv => by
                rcases List.mem_cons.mp hv with rfl | h; exact hArgBv0; exact hEnv1Bv0 v h) CodBody 0]
          have hArgRCBv0 : (renCanon w2.fvars Arg).bvarBound = 0 := by
            unfold renCanon; rw [renFVarExpr_eq_renFV]
            have hbv : ∀ x : Expr .anon, (x.renFV (canonDepth w2.fvars)).bvarBound = x.bvarBound := by
              intro x; induction x with
              | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => rfl
              | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 => simp [Expr.renFV, Expr.bvarBound, ih1, ih2]
              | letE _ _ _ _ ih1 ih2 ih3 => simp [Expr.renFV, Expr.bvarBound, ih1, ih2, ih3]
              | proj _ _ _ ih => simp [Expr.renFV, Expr.bvarBound, ih]
            rw [hbv]; exact Nat.le_zero.mp (Nat.le_trans (bvarBound_zeta Arg) (by omega))
          have hEnvRCBv0 : ∀ v ∈ envVals1.map (renCanon w2.fvars), v.bvarBound = 0 := by
            intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
            unfold renCanon; rw [renFVarExpr_eq_renFV]
            have hbv : ∀ x : Expr .anon, (x.renFV (canonDepth w2.fvars)).bvarBound = x.bvarBound := by
              intro x; induction x with
              | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => rfl
              | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 => simp [Expr.renFV, Expr.bvarBound, ih1, ih2]
              | letE _ _ _ _ ih1 ih2 ih3 => simp [Expr.renFV, Expr.bvarBound, ih1, ih2, ih3]
              | proj _ _ _ ih => simp [Expr.renFV, Expr.bvarBound, ih]
            rw [hbv]; exact Nat.le_zero.mp (Nat.le_trans (bvarBound_zeta u) (by rw [hEnv1Bv0 u hu]; exact Nat.le_refl 0))
          rw [List.map_cons, instantiateList_cons_closed hArgRCBv0 hEnvRCBv0]
        have hPiInf2 : ∃ Tf Dom' Cod',
            KhmInfer (envAt lim) (if isIO then .io else .full) w2.fvars.activeDepth.toNat (renCanon w2.fvars CurHead) Tf ∧
            KhmRed (envAt lim) w2.fvars.activeDepth.toNat Tf (.forallE Dom' Cod' { pw := decodePwCode8 (w1.arena.exprPwCode piTy) }) ∧
            LevelEquivExpr Dom' (renCanon w2.fvars (DomRaw.instantiateList envVals1 0)) ∧
            LevelEquivExpr Cod' ((renCanon w2.fvars CodBody).instantiateList (envVals1.map (renCanon w2.fvars)) 1) := by
          have hActInst : ActiveExpr w1.fvars ((Expr.forallE DomRaw CodBody { pw := decodePwCode8 (w1.arena.exprPwCode piTy) }).instantiateList envVals1 0) :=
            fVarsOrdered_instantiateList_closed (fun v hv => ⟨hEnv1Bv0 v hv, hActEnv1 v hv⟩) _ 0 hActPi
          rcases hInfPi lim caps (Nat.le_trans hpb2.mrLe hlim) hcompW hcsW with hInfDirect | ⟨T0, hInfT0, hRedT0⟩
          · obtain ⟨Tf, hTfInf, hTfLE⟩ := hInfDirect
            rw [← hpb2.activeDepth_eq, ← hpb2.renCanon_eq hw1 ((hfv1.activeExpr_iff CurHead).mpr hActHead)] at hTfInf
            rw [← hpb2.renCanon_eq hw1 hActInst, hInstRC] at hTfLE
            cases hTfLE with
            | @forallE Dom' Cod' _ _ _ hDomLE hCodLE =>
              exact ⟨.forallE Dom' Cod' _, Dom', Cod', hTfInf, .refl, hDomLE, hCodLE⟩
          · obtain ⟨Tf, hTfInf, hTfLE⟩ := hInfT0
            obtain ⟨W0, hRedW0, hW0LE⟩ := hRedT0
            obtain ⟨W1, hW1LE2, hRedW1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedW0 hTfLE.symm
            have hW1F := hW1LE2.symm.trans hW0LE
            rw [← hpb2.activeDepth_eq, ← hpb2.renCanon_eq hw1 ((hfv1.activeExpr_iff CurHead).mpr hActHead)] at hTfInf
            rw [← hpb2.activeDepth_eq] at hRedW1
            rw [← hpb2.renCanon_eq hw1 hActInst, hInstRC] at hW1F
            cases hW1F with
            | @forallE Dom' Cod' _ _ _ hDomLE hCodLE =>
              exact ⟨Tf, Dom', Cod', hTfInf, hRedW1, hDomLE, hCodLE⟩
        obtain ⟨Tf, Dom', Cod', hTfInf, hTfRed, hDomLE, hCodLE⟩ := hPiInf2
        rw [hCodRC]
        have hSubLE : LevelEquivExpr (Cod'.instantiate1 (renCanon w2.fvars Arg) 0)
            (((renCanon w2.fvars CodBody).instantiateList (envVals1.map (renCanon w2.fvars)) 1).instantiate1 (renCanon w2.fvars Arg) 0) :=
          LevelEquivExpr.instantiate1 hCodLE (noLetE_levelEquiv_refl (renCanon_noLetE _ _)) 0
        rcases hArgOk hokArgT with ⟨hioT, hpwNev⟩ | hArgCheck
        · subst hioT
          exact ⟨Cod'.instantiate1 (renCanon w2.fvars Arg) 0, .appSkip hTfInf hTfRed hpwNev, hSubLE⟩
        · obtain ⟨Ta, hInfTa, hDETa⟩ := hArgCheck lim caps hlim (hpb2.tcEq ▸ hcomp) (hpb2.arenaExt.env_eq_get ▸ hcs)
          have hTaNL : NoLetE Ta :=
            levelEquivExpr_noLetE_left_fs (khmInfer_levelEquiv (hw.envSim.storeNoLetE lim) hInfTa
              (noLetE_levelEquiv_refl (renCanon_noLetE _ _))).choose_spec.1
          have hDETa' : KhmDefEq (envAt lim) w2.fvars.activeDepth.toNat Ta Dom' :=
            khmDefEq_levelEquiv (hw.envSim.storeNoLetE lim) hDETa (noLetE_levelEquiv_refl hTaNL) hDomLE.symm
          exact ⟨Cod'.instantiate1 (renCanon w2.fvars Arg) 0, .app hTfInf hTfRed hInfTa hDETa', hSubLE⟩
      have hSubCod : FVarsSub CodBody (.app CurHead Arg) :=
        fun v hv => Or.inl (hSubPi v (Or.inr hv))
      have hArgs2 : ArgStackDenotes w2.arena w2.wm argBase w2.wm.argSp args := by
        rw [hpb2.argSpEq, haSp1]
        exact (hArgs.mono (hext1.trans hpb2.arenaExt)).agree (by rw [hpb2.argSpEq, haSp1]; exact Nat.le_refl _)
          (fun idx hidx => (hpb2.argKept idx (by rw [haSp1]; exact hidx)).trans (haK1 idx hidx))
      have hLiftRec : ∀ {wNext : ConIxWorker} {res : ConIxWorker × ExprId}
          (hext2N : ArenaExt w2.arena wNext.arena) (hfv2N : FVarSameActive w2.fvars wNext.fvars)
          (hep2N : wNext.curEpoch = w2.curEpoch) (htl2N : wNext.taskLimit = w2.taskLimit)
          (htc2N : wNext.taskCaps = w2.taskCaps) (hmr2N : w2.maxReadLim.toNat ≤ wNext.maxReadLim.toNat)
          (haC2N : wNext.wm.argCap = w2.wm.argCap)
          (haK2N : ∀ idx : UInt32, idx.toNat < argBase.toNat → wNext.wm.argAt idx = w2.wm.argAt idx)
          (hpSp2N : wNext.wm.projSp = w2.wm.projSp) (hpC2N : wNext.wm.projCap = w2.wm.projCap)
          (hpK2N : ∀ idx : Nat, idx < w2.wm.projSp.toNat →
            wNext.wm.projStruct.getD idx 0 = w2.wm.projStruct.getD idx 0 ∧
            wNext.wm.projField.getD idx 0 = w2.wm.projField.getD idx 0 ∧
            wNext.wm.projArgMark.getD idx 0 = w2.wm.projArgMark.getD idx 0)
          (heC2N : wNext.wm.envCap = w2.wm.envCap)
          (heK2N : ∀ idx : UInt32, idx.toNat < envBase.toNat → wNext.wm.envAt idx = w2.wm.envAt idx),
          InferSpinePost envAt isIO wNext argBase envBase (Expr.mkAppN (.app CurHead Arg) (args.drop (k + (1 : UInt32)).toNat)) res →
          InferSpinePost envAt isIO w argBase envBase Target res := by
        intro wNext res hext2N hfv2N hep2N htl2N htc2N hmr2N haC2N haK2N hpSp2N hpC2N hpK2N heC2N heK2N hPost
        rcases res with ⟨w', tyOut⟩
        obtain ⟨hext', hw', hfv', hep', htl', htc', hmr', haSp', haC', haK', hpSp', hpC', hpK', heSp', heC', heK', hOk'⟩ := hPost
        refine ⟨(hext1.trans hpb2.arenaExt).trans (hext2N.trans hext'), hw',
                (hfv1.trans hpb2.fvarSame).trans (hfv2N.trans hfv'),
                hep'.trans (hep2N.trans (hpb2.epEq.trans hep1)),
                htl'.trans (htl2N.trans (hpb2.tlEq.trans htl1)),
                htc'.trans (htc2N.trans (hpb2.tcEq.trans htc1)),
                Nat.le_trans hmr1 (Nat.le_trans hpb2.mrLe (Nat.le_trans hmr2N hmr')),
                haSp', haC'.trans (haC2N.trans (hpb2.argCapEq.trans haC1)),
                fun idx hidx => (haK' idx hidx).trans ((haK2N idx hidx).trans ((hpb2.argKept idx (by rw [haSp1]; omega)).trans (haK1 idx (by omega)))),
                hpSp'.trans (hpSp2N.trans (hpb2.projSpEq.trans hpSp1)),
                hpC'.trans (hpC2N.trans (hpb2.projCapEq.trans hpC1)),
                fun idx hidx => by
                  have ⟨r1, r2, r3⟩ := hpK' idx (by rw [hpSp2N, hpb2.projSpEq, hpSp1]; exact hidx)
                  have ⟨p1, p2, p3⟩ := hpK2N idx (by rw [hpb2.projSpEq, hpSp1]; exact hidx)
                  have ⟨q1, q2, q3⟩ := hpb2.projKept idx (by rw [hpSp1]; exact hidx)
                  exact ⟨r1.trans (p1.trans (q1.trans (hpK1 idx hidx).1)),
                         r2.trans (p2.trans (q2.trans (hpK1 idx hidx).2.1)),
                         r3.trans (p3.trans (q3.trans (hpK1 idx hidx).2.2))⟩,
                heSp', heC'.trans (heC2N.trans (hpb2.envKept.2.1.trans heC1)),
                fun idx hidx => (heK' idx hidx).trans ((heK2N idx hidx).trans ((hpb2.envKept.2.2 idx (by omega)).trans (heK1 idx hidx))),
                fun hns => ?_⟩
        obtain ⟨T, hTD, hSubT, hSelfT, hActT, hInfT⟩ := hOk' hns
        rw [hTargetApp]
        exact ⟨T, hTD, hSubT, hSelfT, hActT, fun lim caps hlim hcomp hcs =>
          hInfT lim caps hlim ((htc2N.trans (hpb2.tcEq.trans htc1)) ▸ hcomp)
            (((hext1.trans hpb2.arenaExt).trans hext2N).env_eq_get ▸ hcs)⟩
      -- Branch A: `curEnvLen == 0 && exprMaskClosed w2.arena codBody`
      refine ite_elim_fs (P := InferSpinePost envAt isIO w argBase envBase Target) (fun hSkipEnv => ?_) (fun _ => ?_)
      · have ⟨hLen0, hClCod⟩ := (Bool.and_eq_true _ _).mp hSkipEnv
        have hce0 : curEnvLen.toNat = 0 := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hLen0)
        have hEnvNil : envVals1 = [] := List.eq_nil_of_length_eq_zero (by rw [hEnv1.1, hce0])
        have hCodClosed : CodBody.instantiateList (Arg :: envVals1) 0 = CodBody :=
          maskIsClosed_instantiateList_eq_self (hpb2.inv'.arenaInv.metaOk (hCodBodyD'.mono hpb2.arenaExt)).mask hClCod (Arg :: envVals1) 0
        have hRec := ih.hInferSpine isIO w2 codBody argBase argCount (k + (1 : UInt32)) envBase 0
          CodBody (.app CurHead Arg) args [] hpb2.inv' (hCodBodyD'.mono hpb2.arenaExt)
          ⟨rfl, by rw [hpb2.envKept.1, heSp1, hce0]; simp, fun _ hi => by simp at hi⟩
          (by rw [hpb2.envKept.1, heSp1, hce0]; simp)
          hArgs2 (by rw [hpb2.argSpEq, haSp1, hArgSp]) (by omega)
          ⟨((hfv1.trans hpb2.fvarSame).activeExpr_iff CurHead).mpr hActHead, (hpb2.activeExpr_iff Arg).mpr hActArg⟩
          ((hpb2.activeExpr_iff CodBody).mpr hActPi.2) (fun _ h => nomatch h)
          (fun a ha => ((hfv1.trans hpb2.fvarSame).activeExpr_iff a).mpr (hActArgs a (by rw [hDropCons]; exact List.Mem.tail _ (by rwa [← hkAdd]))))
          hSubCod (fun _ h => nomatch h)
          (fun lim caps hlim hcomp hcs => by
            rw [instantiateList_nil_fs, ← hCodClosed]
            exact hInfApp lim caps hlim hcomp hcs)
        exact hLiftRec (ArenaExt.refl _) (FVarSameActive.refl _) rfl rfl rfl (Nat.le_refl _)
          rfl (fun _ _ => rfl) rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) rfl (fun _ _ => rfl) hRec
      -- Branch B: `pushEnv arg`
      · have hpE := WmArea.pushEnv_spec hpb2.inv'.wmWF arg
        rcases hrPE : w2.wm.pushEnv arg with ⟨wmPush, okP⟩
        rw [hrPE] at hpE
        delta pushProjParamsLoop.match_1; rw [prod_casesOn_mk_fs]
        obtain ⟨hwmP, haSP, haSpP, haCP, heCP, hpStP, hpFdP, hpMkP, hpSpP, hpCP, _, _, _, hPushFail, hPushOk⟩ := hpE
        refine ite_elim_fs (P := InferSpinePost envAt isIO w argBase envBase Target)
          (fun _ => hFailW2 wmPush hwmP haCP (fun _ _ => by unfold WmArea.argAt; rw [haSP])
            hpSpP hpCP (fun _ _ => by rw [hpStP, hpFdP, hpMkP]; exact ⟨rfl, rfl, rfl⟩) heCP
            (fun idx hidx => by
              cases okP with
              | false => rw [hPushFail rfl]
              | true => exact (hPushOk rfl).2.2 idx (by rw [hpb2.envKept.1]; omega)))
          (fun hokPF => ?_)
        have hokPT : okP = true := by cases okP with | true => rfl | false => exact Bool.noConfusion hokPF
        obtain ⟨heSpPush, hAtTop, hAtOld⟩ := hPushOk hokPT
        have heSp2 : w2.wm.envSp.toNat = envBase.toNat + curEnvLen.toNat := by
          rw [hpb2.envKept.1, heSp1]
        have hceAdd : (curEnvLen + (1 : UInt32)).toNat = curEnvLen.toNat + 1 :=
          u32_add_toNat_fs (by have := wmPush.envSp.toNat_lt; show curEnvLen.toNat + 1 < 2 ^ 32; omega)
        have hEnvPush : WmEnvSliceDenotes w2.arena wmPush envBase (curEnvLen + (1 : UInt32)) (Arg :: envVals1) := by
          refine ⟨by rw [List.length_cons, hEnv1.1, hceAdd], by rw [heSpPush, heSp2, hceAdd]; omega, fun idx hidx => ?_⟩
          have h1n : (1 : UInt32).toNat = 1 := rfl
          have hlt32 := wmPush.envSp.toNat_lt
          have htopEq : envBase + (curEnvLen + (1 : UInt32)) - (1 : UInt32) = w2.wm.envSp := by
            apply u32_eq_of_toNat_eq_fs
            rw [u32_sub_toNat_fs (by rw [u32_add_toNat_fs (by rw [hceAdd]; omega), hceAdd]; omega),
                u32_add_toNat_fs (by rw [hceAdd]; omega), hceAdd, heSp2]; omega
          cases idx with
          | zero =>
            simp only [List.getElem_cons_zero, htopEq]
            have hsub0 : w2.wm.envSp - UInt32.ofNat 0 = w2.wm.envSp := u32_eq_of_toNat_eq_fs (by rw [u32_sub_toNat_fs (by simp)]; simp)
            rw [hsub0, hAtTop]
            exact ⟨hArgD.mono hpb2.arenaExt, hArgBv0⟩
          | succ j =>
            simp only [List.getElem_cons_succ]
            have hjLt : j < envVals1.length := by simp at hidx; omega
            have hidxEq : envBase + (curEnvLen + (1 : UInt32)) - (1 : UInt32) - UInt32.ofNat (j + 1) =
                envBase + curEnvLen - (1 : UInt32) - UInt32.ofNat j := by
              have hjEnv : j < curEnvLen.toNat := by rw [← hEnv1.1]; exact hjLt
              apply u32_eq_of_toNat_eq_fs
              rw [htopEq, u32_sub_toNat_fs (by rw [u32_ofNat_toNat_fs (by omega), heSp2]; omega),
                  u32_ofNat_toNat_fs (by omega), heSp2]
              have hs1 : (envBase + curEnvLen - (1 : UInt32)).toNat = envBase.toNat + curEnvLen.toNat - 1 := by
                rw [u32_sub_toNat_fs (by rw [u32_add_toNat_fs (by omega)]; omega), u32_add_toNat_fs (by omega)]; omega
              rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega)]
              omega
            rw [hidxEq]
            have hSlotLt : (envBase + curEnvLen - (1 : UInt32) - UInt32.ofNat j).toNat < w2.wm.envSp.toNat := by
              have hjEnv : j < curEnvLen.toNat := by rw [← hEnv1.1]; exact hjLt
              have hs1 : (envBase + curEnvLen - (1 : UInt32)).toNat = envBase.toNat + curEnvLen.toNat - 1 := by
                rw [u32_sub_toNat_fs (by rw [u32_add_toNat_fs (by omega)]; omega), u32_add_toNat_fs (by omega)]; omega
              rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega),
                  heSp2]; omega
            rw [hAtOld _ hSlotLt, hpb2.envKept.2.2 _ (by rw [← hpb2.envKept.1]; exact hSlotLt)]
            exact ⟨(hEnv1.2.2 j hjLt).1.mono hpb2.arenaExt, (hEnv1.2.2 j hjLt).2⟩
        let wPush := { w2 with wm := wmPush }
        have hArgsP : ArgStackDenotes w2.arena wmPush argBase wmPush.argSp args := by
          rw [haSpP]
          exact hArgs2.agree (by rw [haSpP]; exact Nat.le_refl _) (fun _ _ => by unfold WmArea.argAt; rw [haSP])
        have hRec := ih.hInferSpine isIO wPush codBody argBase argCount (k + (1 : UInt32)) envBase (curEnvLen + (1 : UInt32))
          CodBody (.app CurHead Arg) args (Arg :: envVals1) (hpb2.inv'.withWm hwmP)
          (hCodBodyD'.mono hpb2.arenaExt) hEnvPush
          (by rw [heSpPush, heSp2, hceAdd]; omega)
          hArgsP (by rw [haSpP, hpb2.argSpEq, haSp1, hArgSp]) (by omega)
          ⟨((hfv1.trans hpb2.fvarSame).activeExpr_iff CurHead).mpr hActHead, (hpb2.activeExpr_iff Arg).mpr hActArg⟩
          ((hpb2.activeExpr_iff CodBody).mpr hActPi.2)
          (fun v hv => by
            rcases List.mem_cons.mp hv with rfl | h
            · exact (hpb2.activeExpr_iff Arg).mpr hActArg
            · exact (hpb2.activeExpr_iff v).mpr (hActEnv1 v h))
          (fun a ha => ((hfv1.trans hpb2.fvarSame).activeExpr_iff a).mpr (hActArgs a (by rw [hDropCons]; exact List.Mem.tail _ (by rwa [← hkAdd]))))
          hSubCod
          (fun v hv => by
            rcases List.mem_cons.mp hv with rfl | h
            · exact fun u hu => Or.inr hu
            · exact fun u hu => Or.inl (hSubEnv1 v h u hu))
          hInfApp
        exact hLiftRec (wNext := wPush) (ArenaExt.refl _) (FVarSameActive.refl _) rfl rfl rfl (Nat.le_refl _)
          haCP (fun _ _ => by unfold WmArea.argAt; change wmPush.argStack.getD _ _ ||| 0 = _; rw [haSP])
          hpSpP hpCP (fun _ _ => by change wmPush.projStruct.getD _ _ = _ ∧ _ ∧ _; rw [hpStP, hpFdP, hpMkP]; exact ⟨rfl, rfl, rfl⟩)
          heCP (fun idx hidx => hAtOld idx (by rw [heSp2]; omega)) hRec

private theorem inferCoreKhm_forallE {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel)
    {isIO : Bool} {w : ConIxWorker} {e a0 a1 pw : ExprId} {Dom Body : Expr .anon}
    (hw : WorkerInv envAt w)
    (hDomD : ExprDenotes w.arena a0 Dom) (hBodyD : ExprDenotes w.arena a1 Body)
    (hpwEq : pw = w.arena.exprPwCode e)
    (hAct : ActiveExpr w.fvars (.forallE Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) })) :
    InferKhmPost envAt isIO w (.forallE Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) })
      (if (!pwCodeValid pw) = true then (w, fallbackSentinel32)
       else
        whnfKhm.match_1 (fun _ => ConIxWorker × ExprId) (inferKhm fuel isIO w a0) fun w1 st =>
          if isSentinel32 st = true then (w1, fallbackSentinel32)
          else
            inferCoreKhm.match_1 (fun _ => ConIxWorker × ExprId) (ensureSortKhm fuel w1 st) fun w2 uLvl =>
              if isSentinel32 uLvl = true then (w2, fallbackSentinel32)
              else
                let domIsProp := isTypeSortPropArena w2.arena a0
                inferCoreKhm.match_3 (fun _ => ConIxWorker × ExprId)
                  (w2.fvars.openBinder w2.arena a0 w2.curEpoch domIsProp) fun fv1 openRes =>
                  if isSentinel32 openRes.fvarExpr = true then
                    ({ w2 with arena := openRes.arena, fvars := fv1 }, fallbackSentinel32)
                  else
                    unfoldHeadOnce.match_1 (fun _ => ConIxWorker × ExprId)
                      (wmInst1 1024 openRes.arena w2.wm a1 openRes.fvarExpr w2.curEpoch) fun ar2 wm2 bodyOpen =>
                      if isSentinel32 bodyOpen = true then
                        ({ w2 with arena := ar2, wm := wm2, fvars := fv1.closeBinder }, fallbackSentinel32)
                      else
                        whnfKhm.match_1 (fun _ => ConIxWorker × ExprId)
                          (inferKhm fuel isIO { w2 with arena := ar2, wm := wm2, fvars := fv1 } bodyOpen)
                          fun w3 sb =>
                          if isSentinel32 sb = true then
                            ({ w3 with fvars := w3.fvars.closeBinder }, fallbackSentinel32)
                          else
                            inferCoreKhm.match_1 (fun _ => ConIxWorker × ExprId) (ensureSortKhm fuel w3 sb) fun w4 vLvl =>
                              let w5 := { w4 with fvars := w4.fvars.closeBinder }
                              if isSentinel32 vLvl = true then (w5, fallbackSentinel32)
                              else
                                let expectedPw := w5.arena.lvlZeronessPwCode vLvl
                                if (pw != expectedPw) = true then (w5, fallbackSentinel32)
                                else
                                  inferProjFinish.match_1 (fun _ => ConIxWorker × ExprId)
                                    (w5.arena.mkLvlIMax uLvl vLvl w5.curEpoch) fun ar3 im =>
                                    if isSentinel32 im = true then
                                      ({ w5 with arena := ar3 }, fallbackSentinel32)
                                    else
                                      inferProjFinish.match_3 (fun _ => ConIxWorker × ExprId)
                                        (ar3.mkSort im w5.curEpoch) fun ar4 res =>
                                        ({ w5 with arena := ar4 }, res)) := by
  let E := Expr.forallE Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) }
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
    (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
    (fun hpwNF => ?_)
  have hpwVal : pwCodeValid pw = true := by cases h : pwCodeValid pw <;> simp [h] at hpwNF ⊢
  have hID := ih.hInfer isIO w a0 Dom hw hDomD hAct.1
  rcases hrID : inferKhm fuel isIO w a0 with ⟨w1, st⟩
  rw [hrID] at hID
  delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb1, hIDOk⟩ := hID
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
    (fun _ => ⟨hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hns1 => ?_)
  obtain ⟨St, hStD, _, _, hActSt, hInfDom⟩ := hIDOk hns1
  have hES := ih.hEnsureSort w1 st St hpb1.inv' hStD hActSt
  rcases hrES : ensureSortKhm fuel w1 st with ⟨w2, uLvl⟩
  rw [hrES] at hES
  delta inferCoreKhm.match_1; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb2, hESOk⟩ := hES
  have hpb12 := hpb1.trans hpb2
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
    (fun _ => ⟨hpb12, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hns2 => ?_)
  obtain ⟨ULvl, hULvlD, hRedU⟩ := hESOk hns2
  extract_lets domIsProp
  have hDomD2 : ExprDenotes w2.arena a0 Dom := hDomD.mono hpb12.arenaExt
  have hOpen := openBinder_spec (isPrf := domIsProp) hpb2.inv'.arenaInv hpb2.inv'.fvarValid
    hpb2.inv'.fvarChain hpb2.inv'.fvarEntries hDomD2
    (fun h => isTypeSortPropArena_denotes_spec hDomD2 h)
  rcases hrOp : w2.fvars.openBinder w2.arena a0 w2.curEpoch domIsProp with ⟨fv1, openRes⟩
  rw [hrOp] at hOpen
  delta inferCoreKhm.match_3; rw [prod_casesOn_mk_fs]
  obtain ⟨hextOp, hiOp, hfvExtOp, hsvOp, hacOp, hentOp, hFailOp, hOkOp⟩ := hOpen
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hSensOp => ?_) (fun hnsOp => ?_)
  · have hfvEq := hFailOp hSensOp
    have hpbOp : WorkerPostBase envAt w2 { w2 with arena := openRes.arena, fvars := fv1 } :=
      ⟨hextOp, (hpb2.inv'.withArena hextOp hiOp).withFVars hfvExtOp hsvOp hacOp hentOp,
       hfvEq ▸ FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
       rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
    exact ⟨hpb12.trans hpbOp, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  · obtain ⟨hadOp, hstkOldOp, hstkTopOp, _, _, hltOp, hcdOp, hfvExprD, hsaClose⟩ := hOkOp hnsOp
    have hiB := wmInst1_sound 1024 openRes.arena w2.wm a1 openRes.fvarExpr w2.curEpoch
      hiOp hpb2.inv'.wmWF ((hBodyD.mono hpb12.arenaExt).mono hextOp) hfvExprD (by decide)
    rcases hriB : wmInst1 1024 openRes.arena w2.wm a1 openRes.fvarExpr w2.curEpoch with ⟨ar2, wm2, bodyOpen⟩
    rw [hriB] at hiB
    delta unfoldHeadOnce.match_1; rw [prod_casesOn_mk_fs, prod_casesOn_mk_fs]
    obtain ⟨hextB, hiA2, hwm2, haS2, haSp2, haC2, heSp2, heC2, heK2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, _, _, _, hBOk⟩ := hiB
    have hext2Op : ArenaExt w2.arena ar2 := hextOp.trans hextB
    have ⟨hsvCl, hacCl, hentCl, hfvCl⟩ := closeBinder_spec hsvOp hacOp (hentOp.mono hextB)
    refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun _ => ?_) (fun hnsB => ?_)
    · have hwFail : WorkerInv envAt { w2 with arena := ar2, wm := wm2, fvars := fv1.closeBinder } :=
        (hpb2.inv'.withArenaWm hext2Op hiA2 hwm2).withFVars (hfvExtOp.trans hfvCl) hsvCl hacCl hentCl
      exact ⟨hpb12.trans ⟨hext2Op, hwFail, hsaClose, rfl, rfl, rfl, Nat.le_refl _,
               haSp2, haC2, fun _ _ => by unfold WmArea.argAt; rw [haS2],
               hpSp2, hpC2, fun _ _ => by rw [hpSt2, hpFd2, hpMk2]; exact ⟨rfl, rfl, rfl⟩,
               ⟨heSp2, heC2, heK2⟩⟩,
             fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
    · have hBodyOpD := hBOk hnsB
      have hZetaB : zeta (Body.instantiate1 (.fvar openRes.fvarId.toNat Dom) 0) =
          (zeta Body).instantiate1 (.fvar openRes.fvarId.toNat (zeta Dom)) 0 :=
        wmInst1_zeta_eq hiOp ((hBodyD.mono hpb12.arenaExt).mono hextOp) hfvExprD (by rw [hriB]; exact hnsB)
      have ⟨hActBOp, hRCBOp⟩ := renCanon_open_binder hpb2.inv'.fvarValid hsvOp hpb2.inv'.fvarChain hacOp
        hfvExtOp hadOp hstkOldOp hstkTopOp hltOp hcdOp
        ((hpb12.activeExpr_iff Dom).mpr hAct.1) ((hpb12.activeExpr_iff Body).mpr hAct.2)
      let wOp := { w2 with arena := ar2, wm := wm2, fvars := fv1 }
      have hwOp : WorkerInv envAt wOp :=
        (hpb2.inv'.withArenaWm hext2Op hiA2 hwm2).withFVars hfvExtOp hsvOp hacOp (hentOp.mono hextB)
      have hIB := ih.hInfer isIO wOp bodyOpen (Body.instantiate1 (.fvar openRes.fvarId.toNat Dom) 0) hwOp hBodyOpD hActBOp
      rcases hrIB : inferKhm fuel isIO wOp bodyOpen with ⟨w3, sb⟩
      rw [hrIB] at hIB
      rw [prod_casesOn_mk_fs]
      obtain ⟨hpb3, hIBOk⟩ := hIB
      have hClosePost : ∀ (wX : ConIxWorker), WorkerPostBase envAt wOp wX →
          WorkerPostBase envAt w2 { wX with fvars := wX.fvars.closeBinder } := by
        intro wX hpbX
        have ⟨hsvCX, hacCX, hentCX, hfvCX⟩ := closeBinder_spec hpbX.inv'.fvarValid hpbX.inv'.fvarChain hpbX.inv'.fvarEntries
        have hsaCX : FVarSameActive w2.fvars wX.fvars.closeBinder := by
          have h1 : FVarSameActive fv1.closeBinder wX.fvars.closeBinder := by
            obtain ⟨hextF, hadF, hstkF⟩ := hpbX.fvarSame
            unfold ScopedFVarTable.closeBinder
            have hne1 : (fv1.activeDepth == (0 : UInt32)) = false := by
              cases hb : (fv1.activeDepth == (0 : UInt32)) with
              | false => rfl
              | true =>
                have h0 : (0 : UInt32).toNat = 0 := rfl
                have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb); omega
            have hneX : (wX.fvars.activeDepth == (0 : UInt32)) = false := by rw [hadF]; exact hne1
            rw [hne1, hneX, ite_false_fs, ite_false_fs]
            refine ⟨⟨hextF.maxFVars_eq, hextF.activeCap_eq, hextF.nextFVar_le, hextF.parent_agree⟩,
                    by dsimp only; rw [hadF], fun m hm => ?_⟩
            have h1n : (1 : UInt32).toNat = 1 := rfl
            have hsub : (fv1.activeDepth - (1 : UInt32)).toNat = w2.fvars.activeDepth.toNat := by
              rw [u32_sub_toNat_fs (by show 1 ≤ fv1.activeDepth.toNat; omega), hadOp]; omega
            have hm' : m < wOp.fvars.activeDepth.toNat := by
              change m < (fv1.activeDepth - (1 : UInt32)).toNat at hm
              change m < fv1.activeDepth.toNat; omega
            exact hstkF m hm'
          exact hsaClose.trans h1
        exact ⟨hext2Op.trans hpbX.arenaExt, hpbX.inv'.withFVars hfvCX hsvCX hacCX hentCX, hsaCX,
               hpbX.epEq, hpbX.tlEq, hpbX.tcEq, hpbX.mrLe,
               hpbX.argSpEq.trans haSp2, hpbX.argCapEq.trans haC2,
               fun idx hidx => (hpbX.argKept idx (by change idx.toNat < wm2.argSp.toNat; rw [haSp2]; exact hidx)).trans
                 (by unfold WmArea.argAt; rw [haS2]),
               hpbX.projSpEq.trans hpSp2, hpbX.projCapEq.trans hpC2,
               fun idx hidx => by
                 have ⟨p1, p2, p3⟩ := hpbX.projKept idx (by change idx < wm2.projSp.toNat; rw [hpSp2]; exact hidx)
                 rw [p1, p2, p3]; change wm2.projStruct.getD idx 0 = _ ∧ _ ∧ _
                 rw [hpSt2, hpFd2, hpMk2]; exact ⟨rfl, rfl, rfl⟩,
               WmEnvKept.trans ⟨heSp2, heC2, heK2⟩ hpbX.envKept⟩
      refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
        (fun _ => ⟨hpb12.trans (hClosePost w3 hpb3), fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
        (fun hns3 => ?_)
      obtain ⟨Sb, hSbD, _, _, hActSb, hInfBod⟩ := hIBOk hns3
      have hESB := ih.hEnsureSort w3 sb Sb hpb3.inv' hSbD hActSb
      rcases hrESB : ensureSortKhm fuel w3 sb with ⟨w4, vLvl⟩
      rw [hrESB] at hESB
      rw [prod_fst_mk_fs, prod_snd_mk_fs]
      obtain ⟨hpb4, hESBOk⟩ := hESB
      have hpb34 := hpb3.trans hpb4
      let w5 := { w4 with fvars := w4.fvars.closeBinder }
      have hpb25 : WorkerPostBase envAt w2 w5 := hClosePost w4 hpb34
      have hpb15 := hpb12.trans hpb25
      refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
        (fun _ => ⟨hpb15, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
        (fun hns4 => ?_)
      obtain ⟨VLvl, hVLvlD, hRedV⟩ := hESBOk hns4
      refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
        (fun _ => ⟨hpb15, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
        (fun hpwNe => ?_)
      have hpwMatch : pw = w5.arena.lvlZeronessPwCode vLvl := by
        cases hb : (pw == w5.arena.lvlZeronessPwCode vLvl) with
        | true => exact (beqU32_eq_true _ _).mp hb
        | false =>
          have : (pw != w5.arena.lvlZeronessPwCode vLvl) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
          rw [this] at hpwNe; exact Bool.noConfusion hpwNe
      have hULvlD5 : LvlDenotes w5.arena uLvl ULvl := hULvlD.mono hpb25.arenaExt
      have hIMExt := mkLvlIMax_ext w5.arena uLvl vLvl w5.curEpoch hpb25.inv'.arenaInv.lvlInv hULvlD5 hVLvlD
      have hIMSp := mkLvlIMax_spec w5.arena uLvl vLvl w5.curEpoch hpb25.inv'.arenaInv.lvlInv hULvlD5 hVLvlD
      rcases hrIM : w5.arena.mkLvlIMax uLvl vLvl w5.curEpoch with ⟨ar3, im⟩
      rw [hrIM] at hIMExt hIMSp
      delta inferProjFinish.match_1; rw [prod_casesOn_mk_fs]
      obtain ⟨hextIM, hexprIM, hiLvl3⟩ := hIMExt
      have hiA3 : ArenaInv ar3 := arenaInv_of_lvl_only hpb25.inv'.arenaInv hextIM hexprIM hiLvl3
      have hpb53 : WorkerPostBase envAt w5 { w5 with arena := ar3 } :=
        ⟨hextIM, hpb25.inv'.withArena hextIM hiA3, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
         rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
      refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
        (fun _ => ⟨hpb15.trans hpb53, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
        (fun hnsIM => ?_)
      obtain ⟨_, _, _, Lr, hLrD, hLrEq⟩ := hIMSp hnsIM
      have hMkS := mkSort_spec ar3 im w5.curEpoch hiA3 hLrD
      rcases hrMkS : ar3.mkSort im w5.curEpoch with ⟨ar4, res⟩
      rw [hrMkS] at hMkS
      delta inferProjFinish.match_3; rw [prod_casesOn_mk_fs]
      obtain ⟨hextS, hiA4, hSortOk⟩ := hMkS
      have hpb54 : WorkerPostBase envAt w5 { w5 with arena := ar4 } :=
        ⟨hextIM.trans hextS, hpb25.inv'.withArena (hextIM.trans hextS) hiA4, FVarSameActive.refl _,
         rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
      refine ⟨hpb15.trans hpb54, fun hnsRes => ?_⟩
      refine ⟨.sort Lr, hSortOk hnsRes, (fun _ h => nomatch h), trivial, trivial, fun lim caps hlim hcomp hcs => ?_⟩
      have hlim4 : w4.maxReadLim.toNat ≤ lim.toNat := hlim
      have hlim3 : w3.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb4.mrLe hlim4
      have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim3
      have hlim1 : w1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
      obtain ⟨S0, hInfS0, hS0LE⟩ := hInfDom lim caps hlim1 hcomp hcs
      have hRedU0 := hRedU lim caps hlim2 (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
      obtain ⟨U1, hRedU1, hU1Eq⟩ := khmRedLE_C_sort_inv hRedU0
      rw [hpb2.renCanon_eq hpb1.inv' hActSt] at hRedU1
      obtain ⟨S1, hS1LE, hRedS1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedU1 hS0LE.symm
      cases hS1LE with
      | @sort _ U2 hU1Eq2 =>
        have hUEqAll : LevelEquiv U2 ULvl := fun φ => (hU1Eq2 φ).symm.trans (hU1Eq φ)
        obtain ⟨Bs0, hInfBs0, hBs0LE⟩ := hInfBod lim caps hlim3 (hpb12.tcEq ▸ hcomp) ((hpb12.arenaExt.trans hext2Op).env_eq_get ▸ hcs)
        have hRedV0 := hRedV lim caps hlim4 ((hpb12.tcEq ▸ hpb3.tcEq) ▸ hcomp) (((hpb12.arenaExt.trans hext2Op).trans hpb3.arenaExt).env_eq_get ▸ hcs)
        obtain ⟨V1, hRedV1, hV1Eq⟩ := khmRedLE_C_sort_inv hRedV0
        rw [hpb4.renCanon_eq hpb3.inv' hActSb] at hRedV1
        obtain ⟨Bs1, hBs1LE, hRedBs1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedV1 hBs0LE.symm
        cases hBs1LE with
        | @sort _ V2 hV1Eq2 =>
          have hVEqAll : LevelEquiv V2 VLvl := fun φ => (hV1Eq2 φ).symm.trans (hV1Eq φ)
          have hpwSound : decodePwCode8 (w.arena.exprPwCode e) = Level.zeronessOf VLvl := by
            rw [← hpwEq, hpwMatch]
            exact lvlZeronessPwCode_sound w5.arena hpb25.inv'.arenaInv.lvlInv vLvl hVLvlD (hpwMatch ▸ hpwVal)
          have hpwV : Level.zeronessOf V2 = decodePwCode8 (w.arena.exprPwCode e) := by
            rw [hpwSound]; exact levelEquiv_zeronessOf hVEqAll
          have hd5 : w5.fvars.activeDepth = w2.fvars.activeDepth := hpb25.activeDepth_eq
          have hd3 : w3.fvars.activeDepth.toNat = w2.fvars.activeDepth.toNat + 1 := by rw [hpb3.activeDepth_eq]; exact hadOp
          have hrcE : renCanon w5.fvars E = .forallE (renCanon w2.fvars Dom) (renCanon w2.fvars Body) { pw := decodePwCode8 (w.arena.exprPwCode e) } :=
            hpb25.renCanon_eq hpb2.inv' ((hpb12.activeExpr_iff E).mpr hAct)
          have hInfDom2 : KhmInfer (envAt lim) (if isIO then .io else .full) w2.fvars.activeDepth.toNat (renCanon w2.fvars Dom) S0 := by
            rw [hpb2.activeDepth_eq, hpb2.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff Dom).mpr hAct.1)]; exact hInfS0
          have hInfBod2 : KhmInfer (envAt lim) (if isIO then .io else .full) (w2.fvars.activeDepth.toNat + 1)
              ((renCanon w2.fvars Body).instantiate1 (.fvar w2.fvars.activeDepth.toNat (renCanon w2.fvars Dom)) 0) Bs0 := by
            rw [← hd3, ← hRCBOp hZetaB, ← hpb3.renCanon_eq hwOp hActBOp]; exact hInfBs0
          have hRedBs2 : KhmRed (envAt lim) (w2.fvars.activeDepth.toNat + 1) Bs0 (.sort V2) := by
            rw [← hd3, ← hpb4.activeDepth_eq]; exact hRedBs1
          change KhmInferLE_C (envAt lim) (if isIO then .io else .full) w5.fvars.activeDepth.toNat (renCanon w5.fvars E) (.sort Lr)
          rw [hd5, hrcE]
          refine ⟨.sort (.imax U2 V2), .forallE hInfDom2 hRedS1 hInfBod2 hRedBs2 hpwV, .sort (fun φ => ?_)⟩
          rw [hLrEq φ]; simp only [Level.eval, hUEqAll φ, hVEqAll φ]

private theorem inferCoreKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (isIO : Bool) (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
      InferKhmPost envAt isIO w E (inferCoreKhm (fuel + 1) isIO w e) := by
  intro isIO w e E hw hE hAct
  obtain ⟨rest, _, _, _, _, _, _, _, _, hEq, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq isIO) w) e]
  refine unfold_brec_step_fs (M := FastBrecM) (P := InferKhmPost envAt isIO w E)
    (fun m bm => inferCoreKhm._f m bm isIO w e) (fun m bm hm hbm => ?_)
  delta inferCoreKhm._f
  refine whnfKhm_match3_elim_fs (M := FastBrecM) (P := InferKhmPost envAt isIO w E)
    m (fun n b' hm' hb' => ?_) (hm ▸ Nat.succ_ne_zero fuel)
  cases hm; cases hm'; cases hbm; cases hb'
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  extract_lets t a0 a1 cs m0 nLvls rawTy w1c lBase w1n w1s pwF val body argBase structCid tblIdx pt ti numFields w0p
  -- 1. Sort
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hS => ?_) (fun _ => ?_)
  · have ht : w.arena.exprTag e = etagSort := (beqU32_eq_true _ _).mp hS
    cases hE with
    | @sort _ _ U _ _ ha0 hu =>
      have hu' : LvlDenotes w.arena a0 U := by dsimp only [a0]; rw [ha0]; exact hu
      have hExt := mkLvlSucc_ext w.arena a0 w.curEpoch hw.arenaInv.lvlInv hu'
      have hSp := mkLvlSucc_spec w.arena a0 w.curEpoch hw.arenaInv.lvlInv hu'
      rcases hrSu : w.arena.mkLvlSucc a0 w.curEpoch with ⟨ar1, su⟩
      rw [hrSu] at hExt hSp
      delta inferProjFinish.match_1; rw [prod_casesOn_mk_fs]
      obtain ⟨hext1, hexpr1, hiLvl1⟩ := hExt
      have hiA1 : ArenaInv ar1 := arenaInv_of_lvl_only hw.arenaInv hext1 hexpr1 hiLvl1
      have hpb1 : WorkerPostBase envAt w { w with arena := ar1 } :=
        ⟨hext1, hw.withArena hext1 hiA1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
         rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun _ => ⟨hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hnsSu => ?_)
      obtain ⟨_, _, _, hSuD⟩ := hSp hnsSu
      have hMkS := mkSort_spec ar1 su w.curEpoch hiA1 hSuD
      rcases hrS : ar1.mkSort su w.curEpoch with ⟨ar2, res⟩
      rw [hrS] at hMkS
      delta inferProjFinish.match_3; rw [prod_casesOn_mk_fs]
      obtain ⟨hext2, hiA2, hSortOk⟩ := hMkS
      have hpb2 : WorkerPostBase envAt w { w with arena := ar2 } :=
        ⟨hext1.trans hext2, hw.withArena (hext1.trans hext2) hiA2, FVarSameActive.refl _,
         rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
      refine ⟨hpb2, fun hnsRes => ⟨.sort (.succ U), hSortOk hnsRes, (fun _ h => nomatch h), trivial, trivial,
        fun lim _ _ _ _ => ⟨.sort (.succ U), .sort, noLetE_levelEquiv_refl trivial⟩⟩⟩
    | bvar _ ht' _ | fvar _ ht' _ _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _
    | forallE _ ht' _ _ _ _ | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
    | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  -- 2. FVar
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hF => ?_) (fun _ => ?_)
  · have ht : w.arena.exprTag e = etagFVar := (beqU32_eq_true _ _).mp hF
    cases hE with
    | @fvar _ fid domId Dom _ _ ha0 ha1 hDomD =>
      refine ite_elim_fs (P := InferKhmPost envAt isIO w (.fvar fid.toNat Dom)) (fun hActF => ?_)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
      have ⟨hIsAct, _⟩ := (Bool.and_eq_true _ _).mp hActF
      have hDepthLt : w.fvars.activeDepth.toNat < 2 ^ 16 :=
        Nat.lt_of_le_of_lt hw.fvarValid.2.2.2.2.2.2.2.2.2.2.2.1 hw.fvarEntries.activeCapLt
      have ⟨m, hmLt, hmEq⟩ := (isActive_iff hw.fvarValid hDepthLt a0).mp hIsAct
      have hActFid : ActiveSet w.fvars fid.toNat := ⟨m, hmLt, by dsimp only [a0] at hmEq; rw [ha0] at hmEq; exact congrArg UInt32.toNat hmEq⟩
      have hCdLt := canonDepth_lt_activeDepth hw.fvarValid hw.fvarChain hActFid
      have hActDom : ActiveExpr w.fvars Dom := fVarsOrdered_mono (fun _ h => h.1) hAct.2
      refine ⟨WorkerPostBase.refl hw, fun _ => ⟨Dom, by dsimp only [a1]; rw [ha1]; exact hDomD,
        fun _ h => Or.inr h, (fVarsOrdered_iff_in_and_self.mp hActDom).2, hActDom,
        fun lim _ _ _ _ => ⟨renCanon w.fvars Dom, .fvar hCdLt, noLetE_levelEquiv_refl (renCanon_noLetE _ _)⟩⟩⟩
    | bvar _ ht' _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _
    | forallE _ ht' _ _ _ _ | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
    | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  -- 3. Const
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hC => ?_) (fun _ => ?_)
  · obtain ⟨us, hEeq, hUsLen, hUsD⟩ := hE.const_inv hC
    refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
      (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hvisNF => ?_)
    have hvis : cs.isVisibleAt a0 w.taskLimit = true := by cases h : cs.isVisibleAt a0 w.taskLimit <;> simp [h] at hvisNF ⊢
    refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
      (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hchkC => ?_)
    have ⟨hrawNF, hlenNF⟩ := Bool.or_eq_false_iff.mp hchkC
    have hrawNe : rawTy ≠ nullHandle := fun h => by
      have : (rawTy == nullHandle) = true := (beqU32_eq_true _ _).mpr h
      rw [this] at hrawNF; exact Bool.noConfusion hrawNF
    have hlenEq : nLvls = (cmetaNumLvls m0).toNat := by
      cases hb : nLvls.beq (cmetaNumLvls m0).toNat with
      | true => exact Nat.eq_of_beq_eq_true hb
      | false => rw [hb] at hlenNF; exact Bool.noConfusion hlenNF
    have hLimLe := (declLimit_succ_le_of_visible hvis).2
    obtain ⟨hpbN, haN, hwmN, hfvN, hLimRec⟩ := noteReadLim_workerInv hw hLimLe
    have hConstAt : ∀ lim : UInt32, (cs.declLimitAt a0 + (1 : UInt32)).toNat ≤ lim.toNat →
        ∃ (ci : ConstantInfo .anon) (TyRaw : Expr .anon),
          (envAt lim).find? (w.arena.env.keyOfCid a0) = some ci ∧
          ci.isTowerEntry = false ∧
          us.length = ci.toConstantVal.levelParams.length ∧
          NoLetE TyRaw ∧
          ExprDenotes w.arena rawTy TyRaw ∧
          TyRaw.hasFvar = false ∧
          TyRaw.instantiateLevelParams (List.range us.length) us =
            ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us := by
      intro lim hlim
      have hvisL : cs.isVisibleAt a0 lim = true := isVisibleAt_of_declLimit_succ_le hvis hlim
      obtain ⟨ci, TyRaw, hfind, hnt, hplen, hnl, hden, hinst⟩ := hw.envSim.constInfo hvisL hrawNe
      have hUsP : us.length = ci.toConstantVal.levelParams.length := by rw [hplen, ← hlenEq]; exact hUsLen
      have hTyClosed : TyRaw.hasFvar = false := by
        have h1 := hasFvar_instantiateLevelParams_fs (List.range us.length) us TyRaw
        have h2 := hasFvar_instantiateLevelParams_fs ci.toConstantVal.levelParams us ci.toConstantVal.type
        rw [← h1, hinst us hUsP, h2, (hw.envSim.storeClosed lim).type hfind]
      exact ⟨ci, TyRaw, hfind, hnt, hUsP, hnl, hden w.arena rfl hw.arenaInv, hTyClosed, hinst us hUsP⟩
    obtain ⟨ciT, TyRaw, _, _, _, hTyNL, hTyRawD, hTyClosed, _⟩ := hConstAt w.taskLimit hLimLe
    -- Skip level instantiation if `nLvls == 0 || !exprHasLP rawTy`
    refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hSkip => ?_) (fun _ => ?_)
    · refine ⟨hpbN, fun _ => ?_⟩
      rw [haN, hfvN]
      have hTyZ : zeta TyRaw = TyRaw := zeta_of_noLetE hTyNL
      have hTyRC : ∀ t', renCanon t' TyRaw = TyRaw := fun t' => by
        unfold renCanon; rw [hTyZ, renFVarExpr_eq_renFV, noFVar_renFV_eq_self_fs _ hTyClosed]
      refine ⟨TyRaw, hTyRawD, (fVarsSub_of_fVarsOrdered_in (noFVar_ordered_fs hTyClosed)).1,
              (fVarsOrdered_iff_in_and_self.mp (noFVar_ordered_fs (S := fun _ => True) hTyClosed)).2,
              noFVar_ordered_fs hTyClosed, fun lim caps hlim _ _ => ?_⟩
      obtain ⟨ci, TyRaw', hfind, hnt, hUsP, hnl', hden', _, hinst'⟩ := hConstAt lim (Nat.le_trans hLimRec hlim)
      obtain rfl := hTyRawD.det hden'
      rw [hEeq, hTyRC]; show KhmInferLE_C (envAt lim) _ _ (.const _ us) TyRaw
      refine ⟨ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us, .const hfind hnt hUsP, ?_⟩
      rw [← hinst']
      rcases (Bool.or_eq_true _ _).mp hSkip with hn0 | hnlp
      · have hUs0 : us = [] := List.eq_nil_of_length_eq_zero (by rw [hUsLen]; exact Nat.eq_of_beq_eq_true hn0)
        subst hUs0
        have h0eq : TyRaw.instantiateLevelParams (List.range 0) [] = TyRaw := by
          have hsub0 : ∀ u : Level, Level.subst [] [] u = u := by
            intro u; induction u with
            | zero => rfl | succ _ ih => simp [Level.subst, ih]
            | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => simp [Level.subst, ih1, ih2] | param _ => rfl
          have hmap0 : ∀ ls : List Level, ls.map (Level.subst [] []) = ls := by
            intro ls; induction ls with | nil => rfl | cons l ls ih => simp [hsub0 l, ih]
          have aux : ∀ x : Expr .anon, NoLetE x → x.instantiateLevelParams [] [] = x := by
            intro x; induction x with
            | bvar _ | lit _ => intro _; rfl
            | fvar _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
            | sort u => intro _; simp [Expr.instantiateLevelParams, hsub0 u]
            | const _ ls => intro _; simp [Expr.instantiateLevelParams, hmap0 ls]
            | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; simp [Expr.instantiateLevelParams, ih1 h1, ih2 h2]
            | lam _ _ mb ih1 ih2 | forallE _ _ mb ih1 ih2 =>
              intro ⟨h1, h2⟩
              have hpw : Level.substPW [] [] mb.pw = mb.pw := by
                rw [PropWhen.eq_iff_holds]; intro φ; rw [Level.holds_substPW]; rfl
              simp [Expr.instantiateLevelParams, ih1 h1, ih2 h2, hpw]
            | letE _ _ _ _ => intro h; exact False.elim h
            | proj _ _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
          exact aux TyRaw hTyNL
        rw [List.length_nil, h0eq]; exact noLetE_levelEquiv_refl hTyNL
      · have hlpF : w.arena.exprHasLP rawTy = false := by
          rw [haN] at hnlp; cases h : w.arena.exprHasLP rawTy <;> simp [h] at hnlp ⊢
        exact exprNoLP_inst_levelEquiv hTyNL ((hw.arenaInv.metaOk hTyRawD).noLP hlpF) us
    -- Instantiate level params via `pushConstLvlsLoop` + `exprInstLevels`
    · have hpL := pushConstLvlsLoop_spec w1c.arena e nLvls nLvls 0 w1c.wm (Nat.zero_add _) hpbN.inv'.wmWF
      rcases hrPL : pushConstLvlsLoop w1c.arena e nLvls nLvls 0 w1c.wm with ⟨wm1, okL⟩
      rw [hrPL] at hpL
      delta pushProjParamsLoop.match_1; rw [prod_casesOn_mk_fs]
      obtain ⟨hwm1, haS1, haSp1, haC1, heE1, heSp1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlC1, hlLe1, _, hPLOk⟩ := hpL
      have hwm1R : (wm1.setLvlSp lBase).WellFormed :=
        WmArea.setLvlSp_wf hwm1 (by rw [hlC1]; exact hpbN.inv'.wmWF.2.2.2.2.2.2.2.2.1)
      have hpbLvl : ∀ (aX : ConIxArena), ArenaExt w1c.arena aX → ArenaInv aX →
          WorkerPostBase envAt w { w1c with arena := aX, wm := wm1.setLvlSp lBase } := by
        intro aX hextX hiX
        exact hpbN.trans ⟨hextX, (hpbN.inv'.withArenaWm hextX hiX hwm1R), FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
          haSp1, haC1, fun _ _ => by unfold WmArea.argAt; dsimp only [WmArea.setLvlSp]; rw [haS1],
          hpSp1, hpC1, fun _ _ => by dsimp only [WmArea.setLvlSp]; rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
          ⟨heSp1, heC1, fun _ _ => by unfold WmArea.envAt; dsimp only [WmArea.setLvlSp]; rw [heE1]⟩⟩
      refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
        (fun _ => ⟨hpbLvl w1c.arena (ArenaExt.refl _) hpbN.inv'.arenaInv,
                   fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hokLF => ?_)
      have hokLT : okL = true := by cases okL with | true => rfl | false => exact Bool.noConfusion hokLF
      obtain ⟨hlSp1, hlAt1⟩ := hPLOk hokLT
      have hLvlSlice : WmLvlSliceDenotes w1c.arena wm1 lBase (UInt32.ofNat nLvls) us := by
        have hlt32 := wm1.lvlSp.toNat_lt
        have hlSp1' : wm1.lvlSp.toNat = lBase.toNat + nLvls := hlSp1
        have hnl32 : nLvls < 2 ^ 32 := by omega
        have hUsLen' : us.length = nLvls := hUsLen
        refine ⟨by rw [hUsLen', u32_ofNat_toNat_fs hnl32], by rw [u32_ofNat_toNat_fs hnl32]; omega, fun i hi => ?_⟩
        rw [hlAt1 i (by rw [← hUsLen']; exact hi), Nat.zero_add, haN]
        exact hUsD i hi
      have hInst := exprInstLevels_sound wm1 lBase (UInt32.ofNat nLvls) w1c.curEpoch 1024 w1c.arena rawTy
        hpbN.inv'.arenaInv hLvlSlice (by rw [haN]; exact hTyRawD) hTyNL
      rcases hrInst : exprInstLevels wm1 lBase (UInt32.ofNat nLvls) w1c.curEpoch 1024 w1c.arena rawTy with ⟨ar1, instTy⟩
      rw [hrInst] at hInst
      delta inferProjFinish.match_3; rw [prod_casesOn_mk_fs]
      obtain ⟨hextI, hiI, hInstOk⟩ := hInst
      refine ⟨hpbLvl ar1 hextI hiI, fun hnsI => ?_⟩
      obtain ⟨E', hE'D, hE'LE⟩ := hInstOk hnsI
      have hE'NL : NoLetE E' := levelEquivExpr_noLetE_right_fs hE'LE
      have hE'Z : zeta E' = E' := zeta_of_noLetE hE'NL
      have hE'Closed : E'.hasFvar = false := by
        rw [← levelEquivExpr_hasFvar_fs hE'LE, hasFvar_instantiateLevelParams_fs, hTyClosed]
      have hE'RC : ∀ t', renCanon t' E' = E' := fun t' => by
        unfold renCanon; rw [hE'Z, renFVarExpr_eq_renFV, noFVar_renFV_eq_self_fs _ hE'Closed]
      refine ⟨E', hE'D, (fVarsSub_of_fVarsOrdered_in (noFVar_ordered_fs hE'Closed)).1,
              (fVarsOrdered_iff_in_and_self.mp (noFVar_ordered_fs (S := fun _ => True) hE'Closed)).2,
              noFVar_ordered_fs hE'Closed, fun lim caps hlim _ _ => ?_⟩
      obtain ⟨ci, TyRaw', hfind, hnt, hUsP, _, hden', _, hinst'⟩ := hConstAt lim (Nat.le_trans hLimRec hlim)
      obtain rfl := hTyRawD.det hden'
      rw [hEeq, hE'RC]; show KhmInferLE_C (envAt lim) _ _ (.const _ us) E'
      refine ⟨ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us, .const hfind hnt hUsP, ?_⟩
      rw [← hinst']; exact hE'LE
  -- 4. NatLit
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hN => ?_) (fun _ => ?_)
  · have hEeq := hE.nat_inv hN
    refine ite_elim_fs (P := InferKhmPost envAt isIO w E)
      (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hchkN => ?_)
    have ⟨hcNF, hvNF⟩ := Bool.or_eq_false_iff.mp hchkN
    have hcNat : capsHasNat w.taskCaps = true := by cases h : capsHasNat w.taskCaps <;> simp [h] at hcNF ⊢
    have hvNat : w.arena.env.consts.isVisibleAt cidNat w.taskLimit = true := by
      cases h : w.arena.env.consts.isVisibleAt cidNat w.taskLimit <;> simp [h] at hvNF ⊢
    obtain ⟨hpbN, haN, _, _, _⟩ := noteReadLim_workerInv hw (declLimit_succ_le_of_visible hvNat).2
    have hmk := mkConst0_spec w1n.arena cidNat w1n.curEpoch hpbN.inv'.arenaInv
    rcases hrmk : w1n.arena.mkConst0 cidNat w1n.curEpoch with ⟨ar1, natTy⟩
    rw [hrmk] at hmk
    delta inferProjFinish.match_3; rw [prod_casesOn_mk_fs]
    obtain ⟨hext1, hi1, hNatOk⟩ := hmk
    refine ⟨hpbN.trans ⟨hext1, hpbN.inv'.withArena hext1 hi1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
              rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩, fun hnsN => ?_⟩
    have hNatD : ExprDenotes ar1 natTy (.const natName []) := by
      have h := hNatOk hnsN
      rw [haN, hw.envSim.pinnedRoles cidNat .nat rfl] at h; exact h
    refine ⟨.const natName [], hNatD, (fun _ h => nomatch h), trivial, trivial, fun lim caps _ hcomp hcs => ?_⟩
    rw [hEeq]
    exact ⟨.const natName [], .natLit (hcs.natLit (capsCompatible_hasNat hcomp hcNat)).1, noLetE_levelEquiv_refl trivial⟩
  -- 5. StrLit
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hStr => ?_) (fun _ => ?_)
  · have ht : w.arena.exprTag e = etagStrLit := (beqU32_eq_true _ _).mp hStr
    cases hE with
    | strLit _ _ _ _ _ =>
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hchkS => ?_)
      have ⟨hcSF, hvSF⟩ := Bool.or_eq_false_iff.mp hchkS
      have hcStr : capsHasStr w.taskCaps = true := by cases h : capsHasStr w.taskCaps <;> simp [h] at hcSF ⊢
      have hvStr : w.arena.env.consts.isVisibleAt cidString w.taskLimit = true := by
        cases h : w.arena.env.consts.isVisibleAt cidString w.taskLimit <;> simp [h] at hvSF ⊢
      obtain ⟨hpbN, haN, _, _, _⟩ := noteReadLim_workerInv hw (declLimit_succ_le_of_visible hvStr).2
      have hmk := mkConst0_spec w1s.arena cidString w1s.curEpoch hpbN.inv'.arenaInv
      rcases hrmk : w1s.arena.mkConst0 cidString w1s.curEpoch with ⟨ar1, strTy⟩
      rw [hrmk] at hmk
      delta inferProjFinish.match_3; rw [prod_casesOn_mk_fs]
      obtain ⟨hext1, hi1, hStrOk⟩ := hmk
      refine ⟨hpbN.trans ⟨hext1, hpbN.inv'.withArena hext1 hi1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
                rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩, fun hnsS => ?_⟩
      have hStrD : ExprDenotes ar1 strTy (.const stringName []) := by
        have h := hStrOk hnsS
        rw [haN, hw.envSim.pinnedRoles cidString .string rfl] at h; exact h
      exact ⟨.const stringName [], hStrD, (fun _ h => nomatch h), trivial, trivial, fun lim caps _ hcomp hcs =>
        ⟨.const stringName [], .strLit (hcs.strLit (capsCompatible_hasStr hcomp hcStr)), noLetE_levelEquiv_refl trivial⟩⟩
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _
    | forallE _ ht' _ _ _ _ | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  -- 6. ForallE
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hForall => ?_) (fun _ => ?_)
  · have ht : w.arena.exprTag e = etagForallE := (beqU32_eq_true _ _).mp hForall
    cases hE with
    | @forallE _ _ _ Dom Body _ _ ha0 ha1 hDomD hBodyD =>
      exact @inferCoreKhm_forallE envAt fuel ih isIO w e a0 a1 pwF Dom Body hw
        (by dsimp only [a0]; rw [ha0]; exact hDomD)
        (by dsimp only [a1]; rw [ha1]; exact hBodyD) rfl hAct
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
    | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  -- 7. Lam
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hLam => ?_) (fun _ => ?_)
  · have ht : w.arena.exprTag e = etagLam := (beqU32_eq_true _ _).mp hLam
    cases hE with
    | @lam _ _ _ Dom Body _ _ ha0 ha1 hDomD hBodyD =>
      have hDomD' : ExprDenotes w.arena a0 Dom := by dsimp only [a0]; rw [ha0]; exact hDomD
      have hBodyD' : ExprDenotes w.arena a1 Body := by dsimp only [a1]; rw [ha1]; exact hBodyD
      have hpwEq : pwF = w.arena.exprPwCode e := rfl
      let ELam := Expr.lam Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) }
      refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
        (fun hpwNF => ?_)
      have hpwVal : pwCodeValid pwF = true := by cases h : pwCodeValid pwF <;> simp [h] at hpwNF ⊢
      have hpwLt : pwF.toNat < 256 := by
        unfold pwCodeValid at hpwVal
        have hlt := (u32Lt_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hpwVal).2
        have h251 : (251 : UInt32).toNat = 251 := by decide
        omega
      have hPairDom : ∃ w1 domOk domIsProp,
          (if isIO = true then (w, true, false)
           else
            whnfKhm.match_1 (fun _ => ConIxWorker × Bool × Bool) (inferKhm fuel false w a0) fun wD st =>
              if isSentinel32 st = true then (wD, false, false)
              else
                inferCoreKhm.match_1 (fun _ => ConIxWorker × Bool × Bool) (ensureSortKhm fuel wD st) fun wS uLvl =>
                  if isSentinel32 uLvl = true then (wS, false, false)
                  else (wS, true, isTypeSortPropArena wS.arena a0)) = (w1, domOk, domIsProp) ∧
          WorkerPostBase envAt w w1 ∧
          (domOk = true → domIsProp = true → TypeSortPropSpec w1.arena.env Dom) ∧
          (domOk = true → isIO = false →
            ∀ (lim caps : UInt32), w1.maxReadLim.toNat ≤ lim.toNat →
              capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
              ∃ (S : Expr .anon) (U : Level),
                KhmInfer (envAt lim) .full w1.fvars.activeDepth.toNat (renCanon w1.fvars Dom) S ∧
                KhmRed (envAt lim) w1.fvars.activeDepth.toNat S (.sort U)) := by
        cases isIO with
        | true =>
          rw [ite_true_fs]
          exact ⟨w, true, false, rfl, WorkerPostBase.refl hw, fun _ h => Bool.noConfusion h, fun _ h => Bool.noConfusion h⟩
        | false =>
          rw [ite_false_fs]
          have hID := ih.hInfer false w a0 Dom hw hDomD' hAct.1
          rcases hrID : inferKhm fuel false w a0 with ⟨wD, st⟩
          rw [hrID] at hID
          delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
          obtain ⟨hpbD, hIDOk⟩ := hID
          cases hst : isSentinel32 st with
          | true =>
            rw [ite_true_fs]
            exact ⟨wD, false, false, rfl, hpbD, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
          | false =>
            rw [ite_false_fs]
            obtain ⟨St, hStD, _, _, hActSt, hInfD⟩ := hIDOk hst
            have hES := ih.hEnsureSort wD st St hpbD.inv' hStD hActSt
            rcases hrES : ensureSortKhm fuel wD st with ⟨wS, uLvl⟩
            rw [hrES] at hES
            delta inferCoreKhm.match_1; rw [prod_casesOn_mk_fs]
            obtain ⟨hpbS, hESOk⟩ := hES
            have hpbDS := hpbD.trans hpbS
            cases hu : isSentinel32 uLvl with
            | true =>
              rw [ite_true_fs]
              exact ⟨wS, false, false, rfl, hpbDS, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
            | false =>
              rw [ite_false_fs]
              obtain ⟨ULvl, _, hRedU⟩ := hESOk hu
              refine ⟨wS, true, isTypeSortPropArena wS.arena a0, rfl, hpbDS,
                      fun _ hp => isTypeSortPropArena_denotes_spec (hDomD'.mono hpbDS.arenaExt) hp,
                      fun _ _ lim caps hlim hcomp hcs => ?_⟩
              obtain ⟨S0, hInfS0, hS0LE⟩ := hInfD lim caps (Nat.le_trans hpbS.mrLe hlim) hcomp hcs
              have hRedU0 := hRedU lim caps hlim (hpbD.tcEq ▸ hcomp) (hpbD.arenaExt.env_eq_get ▸ hcs)
              obtain ⟨U1, hRedU1, _⟩ := khmRedLE_C_sort_inv hRedU0
              rw [hpbS.renCanon_eq hpbD.inv' hActSt] at hRedU1
              obtain ⟨S1, hS1LE, hRedS1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedU1 hS0LE.symm
              cases hS1LE with
              | sort _ =>
                refine ⟨S0, _, ?_, hRedS1⟩
                rw [hpbS.activeDepth_eq, hpbS.renCanon_eq hpbD.inv' ((hpbD.activeExpr_iff Dom).mpr hAct.1)]
                exact hInfS0
      obtain ⟨w1, domOk, domIsProp, hrDom, hpb1, hPrfSpec, hDomInf⟩ := hPairDom
      rw [hrDom]; delta inferCoreKhm.match_7; rw [prod_casesOn_mk_fs]
      refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam)
        (fun _ => ⟨hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hdomNF => ?_)
      have hdomOkT : domOk = true := by cases domOk with | true => rfl | false => exact Bool.noConfusion hdomNF
      have hDomD1 : ExprDenotes w1.arena a0 Dom := hDomD'.mono hpb1.arenaExt
      have hOpen := openBinder_spec (isPrf := domIsProp) hpb1.inv'.arenaInv hpb1.inv'.fvarValid
        hpb1.inv'.fvarChain hpb1.inv'.fvarEntries hDomD1 (hPrfSpec hdomOkT)
      rcases hrOp : w1.fvars.openBinder w1.arena a0 w1.curEpoch domIsProp with ⟨fv1, openRes⟩
      rw [hrOp] at hOpen
      delta inferCoreKhm.match_3; rw [prod_casesOn_mk_fs]
      obtain ⟨hextOp, hiOp, hfvExtOp, hsvOp, hacOp, hentOp, hFailOp, hOkOp⟩ := hOpen
      refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam) (fun hSensOp => ?_) (fun hnsOp => ?_)
      · have hfvEq := hFailOp hSensOp
        have hpbOp : WorkerPostBase envAt w1 { w1 with arena := openRes.arena, fvars := fv1 } :=
          ⟨hextOp, (hpb1.inv'.withArena hextOp hiOp).withFVars hfvExtOp hsvOp hacOp hentOp,
           hfvEq ▸ FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
           rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
        exact ⟨hpb1.trans hpbOp, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
      · obtain ⟨hadOp, hstkOldOp, hstkTopOp, _, _, hltOp, hcdOp, hfvExprD, hsaClose⟩ := hOkOp hnsOp
        have hiB := wmInst1_sound 1024 openRes.arena w1.wm a1 openRes.fvarExpr w1.curEpoch
          hiOp hpb1.inv'.wmWF ((hBodyD'.mono hpb1.arenaExt).mono hextOp) hfvExprD (by decide)
        rcases hriB : wmInst1 1024 openRes.arena w1.wm a1 openRes.fvarExpr w1.curEpoch with ⟨ar2, wm2, bodyOpen⟩
        rw [hriB] at hiB
        delta unfoldHeadOnce.match_1; rw [prod_casesOn_mk_fs]
        obtain ⟨hextB, hiA2, hwm2, haS2, haSp2, haC2, heSp2, heC2, heK2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, _, _, _, hBOk⟩ := hiB
        have hext1Op : ArenaExt w1.arena ar2 := hextOp.trans hextB
        have ⟨hsvCl, hacCl, hentCl, hfvCl⟩ := closeBinder_spec hsvOp hacOp (hentOp.mono hextB)
        refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam) (fun _ => ?_) (fun hnsB => ?_)
        · have hwFail : WorkerInv envAt { w1 with arena := ar2, wm := wm2, fvars := fv1.closeBinder } :=
            (hpb1.inv'.withArenaWm hext1Op hiA2 hwm2).withFVars (hfvExtOp.trans hfvCl) hsvCl hacCl hentCl
          exact ⟨hpb1.trans ⟨hext1Op, hwFail, hsaClose, rfl, rfl, rfl, Nat.le_refl _,
                   haSp2, haC2, fun _ _ => by unfold WmArea.argAt; rw [haS2],
                   hpSp2, hpC2, fun _ _ => by rw [hpSt2, hpFd2, hpMk2]; exact ⟨rfl, rfl, rfl⟩,
                   ⟨heSp2, heC2, heK2⟩⟩,
                 fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
        · have hBodyOpD := hBOk hnsB
          have hZetaB : zeta (Body.instantiate1 (.fvar openRes.fvarId.toNat Dom) 0) =
              (zeta Body).instantiate1 (.fvar openRes.fvarId.toNat (zeta Dom)) 0 :=
            wmInst1_zeta_eq hiOp ((hBodyD'.mono hpb1.arenaExt).mono hextOp) hfvExprD (by rw [hriB]; exact hnsB)
          have ⟨hActBOp, hRCBOp⟩ := renCanon_open_binder hpb1.inv'.fvarValid hsvOp hpb1.inv'.fvarChain hacOp
            hfvExtOp hadOp hstkOldOp hstkTopOp hltOp hcdOp
            ((hpb1.activeExpr_iff Dom).mpr hAct.1) ((hpb1.activeExpr_iff Body).mpr hAct.2)
          let wOp := { w1 with arena := ar2, wm := wm2, fvars := fv1 }
          have hwOp : WorkerInv envAt wOp :=
            (hpb1.inv'.withArenaWm hext1Op hiA2 hwm2).withFVars hfvExtOp hsvOp hacOp (hentOp.mono hextB)
          have hIB := ih.hInfer isIO wOp bodyOpen (Body.instantiate1 (.fvar openRes.fvarId.toNat Dom) 0) hwOp hBodyOpD hActBOp
          rcases hrIB : inferKhm fuel isIO wOp bodyOpen with ⟨w2, bt⟩
          rw [hrIB] at hIB
          conv => arg 5; whnf
          obtain ⟨hpb2, hIBOk⟩ := hIB
          have hClosePost : ∀ (wX : ConIxWorker), WorkerPostBase envAt wOp wX →
              WorkerPostBase envAt w1 { wX with fvars := wX.fvars.closeBinder } ∧
              FVarTableExt fv1 wX.fvars.closeBinder := by
            intro wX hpbX
            have ⟨hsvCX, hacCX, hentCX, hfvCX⟩ := closeBinder_spec hpbX.inv'.fvarValid hpbX.inv'.fvarChain hpbX.inv'.fvarEntries
            have hsaCX : FVarSameActive w1.fvars wX.fvars.closeBinder := by
              have h1 : FVarSameActive fv1.closeBinder wX.fvars.closeBinder := by
                obtain ⟨hextF, hadF, hstkF⟩ := hpbX.fvarSame
                unfold ScopedFVarTable.closeBinder
                have hne1 : (fv1.activeDepth == (0 : UInt32)) = false := by
                  cases hb : (fv1.activeDepth == (0 : UInt32)) with
                  | false => rfl
                  | true =>
                    have h0 : (0 : UInt32).toNat = 0 := rfl
                    have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb); omega
                have hneX : (wX.fvars.activeDepth == (0 : UInt32)) = false := by rw [hadF]; exact hne1
                rw [hne1, hneX, ite_false_fs, ite_false_fs]
                refine ⟨⟨hextF.maxFVars_eq, hextF.activeCap_eq, hextF.nextFVar_le, hextF.parent_agree⟩,
                        by dsimp only; rw [hadF], fun m hm => ?_⟩
                have h1n : (1 : UInt32).toNat = 1 := rfl
                have hsub : (fv1.activeDepth - (1 : UInt32)).toNat = w1.fvars.activeDepth.toNat := by
                  rw [u32_sub_toNat_fs (by show 1 ≤ fv1.activeDepth.toNat; omega), hadOp]; omega
                have hm' : m < wOp.fvars.activeDepth.toNat := by
                  change m < (fv1.activeDepth - (1 : UInt32)).toNat at hm
                  change m < fv1.activeDepth.toNat; omega
                exact hstkF m hm'
              exact hsaClose.trans h1
            exact ⟨⟨hext1Op.trans hpbX.arenaExt, hpbX.inv'.withFVars hfvCX hsvCX hacCX hentCX, hsaCX,
                    hpbX.epEq, hpbX.tlEq, hpbX.tcEq, hpbX.mrLe,
                    hpbX.argSpEq.trans haSp2, hpbX.argCapEq.trans haC2,
                    fun idx hidx => (hpbX.argKept idx (by change idx.toNat < wm2.argSp.toNat; rw [haSp2]; exact hidx)).trans
                      (by unfold WmArea.argAt; rw [haS2]),
                    hpbX.projSpEq.trans hpSp2, hpbX.projCapEq.trans hpC2,
                    fun idx hidx => by
                      have ⟨p1, p2, p3⟩ := hpbX.projKept idx (by change idx < wm2.projSp.toNat; rw [hpSp2]; exact hidx)
                      rw [p1, p2, p3]; change wm2.projStruct.getD idx 0 = _ ∧ _ ∧ _
                      rw [hpSt2, hpFd2, hpMk2]; exact ⟨rfl, rfl, rfl⟩,
                    WmEnvKept.trans ⟨heSp2, heC2, heK2⟩ hpbX.envKept⟩,
                   hpbX.fvarSame.1.trans hfvCX⟩
          refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam)
            (fun _ => ⟨hpb1.trans (hClosePost w2 hpb2).1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
            (fun hns2 => ?_)
          obtain ⟨Bt, hBtD, hSubBt, hSelfBt, hActBt, hInfBod⟩ := hIBOk hns2
          have hLamFinish : ∀ (w3 : ConIxWorker) (ar3 ar4 : ConIxArena) (btAbs piRes : ExprId),
              WorkerPostBase envAt w2 w3 →
              ArenaExt w3.arena ar3 → ArenaInv ar3 →
              ArenaExt ar3 ar4 → ArenaInv ar4 →
              (isSentinel32 piRes = false →
                ExprDenotes ar4 piRes (.forallE Dom (Bt.abstract1 openRes.fvarId.toNat 0) { pw := decodePwCode8 pwF })) →
              ((∃ pwI, (renCanon w1.fvars Body).lamPw = some pwI ∧ decodePwCode8 (w.arena.exprPwCode e) = pwI) ∨
               ∀ (lim caps : UInt32), w3.maxReadLim.toNat ≤ lim.toNat →
                 capsCompatible w2.taskCaps caps = true → CapsSound w2.arena.env envAt lim caps →
                 ∃ (Btt : Expr .anon) (VLvl : Level),
                   KhmInferLE_C (envAt lim) .io w3.fvars.activeDepth.toNat (renCanon w3.fvars Bt) Btt ∧
                   KhmRedLE_C (envAt lim) w3.fvars.activeDepth.toNat Btt (.sort VLvl) ∧
                   Level.zeronessOf VLvl = decodePwCode8 (w.arena.exprPwCode e)) →
              InferKhmPost envAt isIO w ELam ({ { w3 with fvars := w3.fvars.closeBinder } with arena := ar4 }, piRes) := by
            intro w3 ar3 ar4 btAbs piRes hpb3 hextA3 _ hextA4 hiA4 hPiResOk hPwCase
            let w4 : ConIxWorker := { w3 with fvars := w3.fvars.closeBinder }
            have ⟨hpb14, hfvExtOp4⟩ := hClosePost w3 (hpb2.trans hpb3)
            have hpbAll4 := hpb1.trans hpb14
            have hpb44 : WorkerPostBase envAt w4 { w4 with arena := ar4 } :=
              ⟨hextA3.trans hextA4, hpb14.inv'.withArena (hextA3.trans hextA4) hiA4, FVarSameActive.refl _,
               rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
            refine ⟨hpbAll4.trans hpb44, fun hnsPi => ?_⟩
            have hPiD4 : ExprDenotes ar4 piRes (.forallE Dom (Bt.abstract1 openRes.fvarId.toNat 0) { pw := decodePwCode8 (w.arena.exprPwCode e) }) := by
              rw [← hpwEq]; exact hPiResOk hnsPi
            have hActBtOp : ActiveExpr fv1 Bt := (hpb2.activeExpr_iff Bt).mp hActBt
            have ⟨hActAbs, hRCAbs⟩ := renCanon_abstract_top hpb1.inv'.fvarValid hsvOp (hpb14.epEq ▸ hpb14.inv'.fvarValid)
              hpb1.inv'.fvarChain hacOp hfvExtOp hpb14.fvarSame hfvExtOp4 hadOp hstkOldOp hstkTopOp hltOp hcdOp hActBtOp
            have hSubAbs : FVarsSub (Bt.abstract1 openRes.fvarId.toNat 0) (.lam Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) }) := by
              intro v hv
              have hBtOrdOcc : FVarsOrdered (fun u => OccFVarExpr (.lam Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) }) u ∨ u = openRes.fvarId.toNat) Bt := by
                refine fVarsOrdered_iff_in_and_self.mpr ⟨fun u hu => ?_, (fVarsOrdered_iff_in_and_self.mp hActBtOp).2⟩
                rcases occFVarExpr_instantiate1_mp (hSubBt u hu) with hB | hFv
                · exact Or.inl (Or.inr hB)
                · rcases hFv with rfl | hD
                  · exact Or.inr rfl
                  · exact Or.inl (Or.inl hD)
              have hLtOcc : ∀ u, OccFVarExpr (.lam Dom Body { pw := decodePwCode8 (w.arena.exprPwCode e) }) u → u < openRes.fvarId.toNat :=
                fun u hu => hltOp u (fVarsOrdered_to_fVarsIn ((hpb1.activeExpr_iff ELam).mpr hAct) u hu)
              exact fVarsOrdered_to_fVarsIn (fVarsOrdered_abstract1_top hLtOcc 0 hBtOrdOcc) v hv
            have hSubRes : FVarsSub (.forallE Dom (Bt.abstract1 openRes.fvarId.toNat 0) { pw := decodePwCode8 (w.arena.exprPwCode e) }) ELam := by
              intro v hv; rcases hv with h1 | h2
              · exact Or.inl h1
              · exact hSubAbs v h2
            have hActRes : ActiveExpr w4.fvars (.forallE Dom (Bt.abstract1 openRes.fvarId.toNat 0) { pw := decodePwCode8 (w.arena.exprPwCode e) }) :=
              ⟨(hpbAll4.activeExpr_iff Dom).mpr hAct.1, hActAbs⟩
            refine ⟨_, hPiD4, hSubRes, (fVarsOrdered_iff_in_and_self.mp hActRes).2, hActRes, fun lim caps hlim hcomp hcs => ?_⟩
            have hlim3 : w3.maxReadLim.toNat ≤ lim.toNat := hlim
            have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim3
            have hlim1 : w1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
            have hd4 : w4.fvars.activeDepth = w1.fvars.activeDepth := hpb14.activeDepth_eq
            have hd2 : w2.fvars.activeDepth.toNat = w1.fvars.activeDepth.toNat + 1 := by rw [hpb2.activeDepth_eq]; exact hadOp
            have hrcE4 : renCanon w4.fvars ELam = .lam (renCanon w1.fvars Dom) (renCanon w1.fvars Body) { pw := decodePwCode8 (w.arena.exprPwCode e) } :=
              hpb14.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff ELam).mpr hAct)
            have hrcRes4 : renCanon w4.fvars (.forallE Dom (Bt.abstract1 openRes.fvarId.toNat 0) { pw := decodePwCode8 (w.arena.exprPwCode e) }) =
                .forallE (renCanon w1.fvars Dom) ((renCanon w2.fvars Bt).abstract1 w1.fvars.activeDepth.toNat 0) { pw := decodePwCode8 (w.arena.exprPwCode e) } := by
              show Expr.forallE (renCanon w4.fvars Dom) (renCanon w4.fvars (Bt.abstract1 openRes.fvarId.toNat 0)) _ = _
              rw [hpb14.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff Dom).mpr hAct.1), hRCAbs, hpb2.renCanon_eq hwOp hActBtOp]
            obtain ⟨BtK, hInfBtK, hBtKLE⟩ := hInfBod lim caps hlim2 (hpb1.tcEq ▸ hcomp) ((hpb1.arenaExt.trans hext1Op).env_eq_get ▸ hcs)
            have hInfBtK1 : KhmInfer (envAt lim) (if isIO then .io else .full) (w1.fvars.activeDepth.toNat + 1)
                ((renCanon w1.fvars Body).instantiate1 (.fvar w1.fvars.activeDepth.toNat (renCanon w1.fvars Dom)) 0) BtK := by
              rw [← hd2, ← hRCBOp hZetaB, ← hpb2.renCanon_eq hwOp hActBOp]; exact hInfBtK
            have hDomFull : (if isIO then Grade.io else .full) = .full →
                ∃ (S : Expr .anon) (U : Level),
                  KhmInfer (envAt lim) .full w1.fvars.activeDepth.toNat (renCanon w1.fvars Dom) S ∧
                  KhmRed (envAt lim) w1.fvars.activeDepth.toNat S (.sort U) := by
              intro hgf
              have hioF : isIO = false := by cases isIO with | false => rfl | true => exact Grade.noConfusion hgf
              exact hDomInf hdomOkT hioF lim caps hlim1 hcomp hcs
            have hDomChosen : ∃ (S : Expr .anon) (U : Level),
                ((if isIO then Grade.io else .full) = .full → KhmInfer (envAt lim) .full w1.fvars.activeDepth.toNat (renCanon w1.fvars Dom) S) ∧
                ((if isIO then Grade.io else .full) = .full → KhmRed (envAt lim) w1.fvars.activeDepth.toNat S (.sort U)) := by
              cases isIO with
              | true => exact ⟨.sort .zero, .zero, fun h => Grade.noConfusion h, fun h => Grade.noConfusion h⟩
              | false =>
                obtain ⟨S, U, h1, h2⟩ := hDomFull rfl
                exact ⟨S, U, fun _ => h1, fun _ => h2⟩
            obtain ⟨SDom, UDom, hSDom, hUDom⟩ := hDomChosen
            change KhmInferLE_C (envAt lim) (if isIO then .io else .full) w4.fvars.activeDepth.toNat (renCanon w4.fvars ELam) (renCanon w4.fvars _)
            rw [hd4, hrcE4, hrcRes4]
            have hAbsLE : LevelEquivExpr (BtK.abstract1 w1.fvars.activeDepth.toNat 0)
                ((renCanon w2.fvars Bt).abstract1 w1.fvars.activeDepth.toNat 0) :=
              LevelEquivExpr.abstract1 w1.fvars.activeDepth.toNat hBtKLE 0
            refine ⟨.forallE (renCanon w1.fvars Dom) (BtK.abstract1 w1.fvars.activeDepth.toNat 0) { pw := decodePwCode8 (w.arena.exprPwCode e) },
                    ?_, .forallE (noLetE_levelEquiv_refl (renCanon_noLetE _ _)) hAbsLE⟩
            rcases hPwCase with ⟨pwI, hlpw, hpwEqI⟩ | hSortCheck
            · refine .lam (btt := .sort .zero) (v := .zero) hSDom hUDom hInfBtK1
                (fun pw' h' => by rw [hlpw, Option.some.injEq] at h'; rw [← h', hpwEqI])
                (fun h => by rw [hlpw] at h; exact absurd h (by simp))
                (fun h => by rw [hlpw] at h; exact absurd h (by simp))
                (fun h => by rw [hlpw] at h; exact absurd h (by simp))
            · obtain ⟨Btt, VLvl, hInfBtt, hRedV, hZeroV⟩ := hSortCheck lim caps hlim3
                ((hpb1.tcEq ▸ hpb2.tcEq) ▸ hcomp) (((hpb1.arenaExt.trans hext1Op).trans hpb2.arenaExt).env_eq_get ▸ hcs)
              obtain ⟨BttK, hInfBttK, hBttKLE⟩ := hInfBtt
              obtain ⟨VK, hRedVK, hVKLE⟩ := khmRedLE_C_sort_inv hRedV
              obtain ⟨Btt1, hBtt1LE, hRedBtt1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedVK hBttKLE.symm
              cases hBtt1LE with
              | @sort _ V2 hVKLE2 =>
                have hVEqAll : LevelEquiv V2 VLvl := fun φ => (hVKLE2 φ).symm.trans (hVKLE φ)
                have hInfBttK' : KhmInfer (envAt lim) .io (w1.fvars.activeDepth.toNat + 1) (renCanon w2.fvars Bt) BttK := by
                  rw [← hd2, ← hpb3.activeDepth_eq, ← hpb3.renCanon_eq hpb2.inv' hActBt]; exact hInfBttK
                obtain ⟨BttK', hBttK'LE, hInfBtKBtt⟩ := khmInfer_levelEquiv (hw.envSim.storeNoLetE lim) hInfBttK' hBtKLE.symm
                have hRedBtt1' : KhmRed (envAt lim) (w1.fvars.activeDepth.toNat + 1) BttK (.sort V2) := by
                  rw [← hd2, ← hpb3.activeDepth_eq]; exact hRedBtt1
                obtain ⟨Btt2, hBtt2LE, hRedBtt2⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedBtt1' hBttK'LE
                cases hBtt2LE with
                | @sort _ V3 hVKLE3 =>
                  have hVEqFin : LevelEquiv V3 VLvl := fun φ => ((hVKLE3 φ).symm.trans (hVKLE2 φ).symm).trans (hVKLE φ)
                  have hZeroFin : Level.zeronessOf V3 = decodePwCode8 (w.arena.exprPwCode e) := by
                    rw [← hZeroV]; exact levelEquiv_zeronessOf hVEqFin
                  refine .lam hSDom hUDom hInfBtK1 (fun pwI hlpw => ?_) (fun _ => hInfBtKBtt) (fun _ => hRedBtt2) (fun _ => hZeroFin)
                  have hRedV' : KhmRedLE_C (envAt lim) (w1.fvars.activeDepth.toNat + 1) Btt (.sort VLvl) := by
                    rw [← hd2, ← hpb3.activeDepth_eq]; exact hRedV
                  have hpwI := khmInfer_lam_pw_of_sort
                    ⟨BtK, hInfBtK1, hBtKLE⟩
                    ⟨BttK, hInfBttK', hBttKLE⟩
                    hRedV' hlpw
                  rw [← hZeroV, hpwI]
          -- Split outer `match (if ...) with | (w3, pwOk) => ...` once, then split `heq`!
          split
          rename_i w3 pwOk heq
          split at heq
          · rename_i htagL
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            have ⟨hpb14, _⟩ := hClosePost w2 hpb2
            have hpbAll4 := hpb1.trans hpb14
            refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam)
              (fun _ => ⟨hpbAll4, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
              (fun hpwOkNF => ?_)
            change (!beqU32 pwF (w2.arena.exprPwCode bodyOpen)) = false at hpwOkNF
            have hpwOkT : beqU32 pwF (w2.arena.exprPwCode bodyOpen) = true := by
              cases h : beqU32 pwF (w2.arena.exprPwCode bodyOpen) <;> simp [h] at hpwOkNF ⊢
            change beqU32 (w2.arena.exprTag bodyOpen) etagLam = true at htagL
            have htL : w2.arena.exprTag bodyOpen = etagLam := (beqU32_eq_true _ _).mp htagL
            have hpwB : pwF = w2.arena.exprPwCode bodyOpen := (beqU32_eq_true _ _).mp hpwOkT
            have hPwChain : ∃ pwI, (renCanon w1.fvars Body).lamPw = some pwI ∧ decodePwCode8 (w.arena.exprPwCode e) = pwI := by
              have hBodyOpD2 := hBodyOpD.mono hpb2.arenaExt
              generalize hBOEq : Body.instantiate1 (.fvar openRes.fvarId.toNat Dom) 0 = BO at hBodyOpD2
              cases hBodyOpD2 with
              | @lam _ _ _ _ _ _ _ _ _ _ _ =>
                have hLamBody : ∃ tyB bB, Body = .lam tyB bB { pw := decodePwCode8 (w2.arena.exprPwCode bodyOpen) } := by
                  cases Body with
                  | lam tyB bB mbB =>
                    simp only [Expr.instantiate1, Expr.lam.injEq] at hBOEq
                    exact ⟨tyB, bB, by rw [hBOEq.2.2]⟩
                  | bvar idx =>
                    unfold Expr.instantiate1 at hBOEq
                    split at hBOEq
                    · simp at hBOEq
                    · split at hBOEq <;> simp at hBOEq
                  | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
                    simp [Expr.instantiate1] at hBOEq
                obtain ⟨tyB, bB, hBEq⟩ := hLamBody
                refine ⟨decodePwCode8 (w2.arena.exprPwCode bodyOpen), ?_, by rw [← hpwEq, hpwB]⟩
                rw [hBEq]; rfl
              | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
              | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
              | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
              | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ => rw [htL] at ht'; exact absurd ht' (by decide)
            have hAbs := wmAbstract1_sound openRes.fvarId
              ({ w2 with fvars := w2.fvars.closeBinder }).curEpoch 1024
              ({ w2 with fvars := w2.fvars.closeBinder }).arena 0 bt
              hpb14.inv'.arenaInv hBtD (by decide)
            obtain ⟨ar3, btAbs, hrAbs⟩ : ∃ ar3 btAbs,
                wmAbstract1 openRes.fvarId
                  ({ w2 with fvars := w2.fvars.closeBinder }).curEpoch 1024
                  ({ w2 with fvars := w2.fvars.closeBinder }).arena 0 bt = (ar3, btAbs) := ⟨_, _, rfl⟩
            rw [hrAbs] at hAbs ⊢
            conv => arg 5; whnf
            obtain ⟨hextA3, hiA3, hAbsOk⟩ := hAbs
            have hpb43 : WorkerPostBase envAt { w2 with fvars := w2.fvars.closeBinder }
                { ({ w2 with fvars := w2.fvars.closeBinder }) with arena := ar3 } :=
              ⟨hextA3, hpb14.inv'.withArena hextA3 hiA3, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
               rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
            refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam)
              (fun _ => ⟨hpbAll4.trans hpb43, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
              (fun hnsAbs => ?_)
            have hBtAbsD := hAbsOk hnsAbs
            have hMkF := mkForallE_spec ar3 a0 btAbs pwF
              ({ w2 with fvars := w2.fvars.closeBinder }).curEpoch hiA3
              ((hDomD1.mono hpb14.arenaExt).mono hextA3) hBtAbsD hpwLt
            obtain ⟨ar4, piRes, hrMkF⟩ : ∃ ar4 piRes,
                ar3.mkForallE a0 btAbs pwF
                  ({ w2 with fvars := w2.fvars.closeBinder }).curEpoch = (ar4, piRes) := ⟨_, _, rfl⟩
            rw [hrMkF] at hMkF ⊢
            conv => arg 5; whnf
            obtain ⟨hextA4, hiA4, hPiResOk⟩ := hMkF
            exact hLamFinish w2 ar3 ar4 btAbs piRes (WorkerPostBase.refl hpb2.inv') hextA3 hiA3 hextA4 hiA4 hPiResOk (Or.inl hPwChain)
          · rename_i _
            have hIT := ih.hInfer true w2 bt Bt hpb2.inv' hBtD hActBt
            rcases hrIT : inferKhm fuel true w2 bt with ⟨wT, btt⟩
            rw [hrIT] at hIT heq
            delta whnfKhm.match_1 at heq; rw [prod_casesOn_mk_fs] at heq
            obtain ⟨hpbT, hITOk⟩ := hIT
            split at heq
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              rw [show (!false) = true from rfl, ite_true_fs]
              exact ⟨hpb1.trans (hClosePost wT (hpb2.trans hpbT)).1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
            · rename_i hsbttNF
              have hsbtt : isSentinel32 btt = false := by cases h : isSentinel32 btt <;> simp [h] at hsbttNF ⊢
              obtain ⟨Btt, hBttD, _, _, hActBtt, hInfBt⟩ := hITOk hsbtt
              have hESV := ih.hEnsureSort wT btt Btt hpbT.inv' hBttD hActBtt
              rcases hrESV : ensureSortKhm fuel wT btt with ⟨wV, vLvl⟩
              rw [hrESV] at hESV heq
              delta inferCoreKhm.match_1 at heq; rw [prod_casesOn_mk_fs] at heq
              obtain ⟨hpbV, hESVOk⟩ := hESV
              have hpbTV := hpbT.trans hpbV
              split at heq
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                rw [show (!false) = true from rfl, ite_true_fs]
                exact ⟨hpb1.trans (hClosePost wV (hpb2.trans hpbTV)).1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
              · rename_i hsvNF
                have hsv : isSentinel32 vLvl = false := by cases h : isSentinel32 vLvl <;> simp [h] at hsvNF ⊢
                obtain ⟨VLvl, hVLvlD, hRedV⟩ := hESVOk hsv
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                have ⟨hpb14, _⟩ := hClosePost wV (hpb2.trans hpbTV)
                have hpbAll4 := hpb1.trans hpb14
                refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam)
                  (fun _ => ⟨hpbAll4, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
                  (fun hpwOkNF => ?_)
                change (!beqU32 pwF (wV.arena.lvlZeronessPwCode vLvl)) = false at hpwOkNF
                have hpwOkT : beqU32 pwF (wV.arena.lvlZeronessPwCode vLvl) = true := by
                  cases h : beqU32 pwF (wV.arena.lvlZeronessPwCode vLvl) <;> simp [h] at hpwOkNF ⊢
                have hpwMatch : pwF = wV.arena.lvlZeronessPwCode vLvl := (beqU32_eq_true _ _).mp hpwOkT
                have hAbs := wmAbstract1_sound openRes.fvarId
                  ({ wV with fvars := wV.fvars.closeBinder }).curEpoch 1024
                  ({ wV with fvars := wV.fvars.closeBinder }).arena 0 bt
                  hpb14.inv'.arenaInv (hBtD.mono hpbTV.arenaExt) (by decide)
                obtain ⟨ar3, btAbs, hrAbs⟩ : ∃ ar3 btAbs,
                    wmAbstract1 openRes.fvarId
                      ({ wV with fvars := wV.fvars.closeBinder }).curEpoch 1024
                      ({ wV with fvars := wV.fvars.closeBinder }).arena 0 bt = (ar3, btAbs) := ⟨_, _, rfl⟩
                rw [hrAbs] at hAbs ⊢
                conv => arg 5; whnf
                obtain ⟨hextA3, hiA3, hAbsOk⟩ := hAbs
                have hpb43 : WorkerPostBase envAt { wV with fvars := wV.fvars.closeBinder }
                    { ({ wV with fvars := wV.fvars.closeBinder }) with arena := ar3 } :=
                  ⟨hextA3, hpb14.inv'.withArena hextA3 hiA3, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
                   rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
                refine ite_elim_fs (P := InferKhmPost envAt isIO w ELam)
                  (fun _ => ⟨hpbAll4.trans hpb43, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
                  (fun hnsAbs => ?_)
                have hBtAbsD := hAbsOk hnsAbs
                have hMkF := mkForallE_spec ar3 a0 btAbs pwF
                  ({ wV with fvars := wV.fvars.closeBinder }).curEpoch hiA3
                  ((hDomD1.mono hpb14.arenaExt).mono hextA3) hBtAbsD hpwLt
                obtain ⟨ar4, piRes, hrMkF⟩ : ∃ ar4 piRes,
                    ar3.mkForallE a0 btAbs pwF
                      ({ wV with fvars := wV.fvars.closeBinder }).curEpoch = (ar4, piRes) := ⟨_, _, rfl⟩
                rw [hrMkF] at hMkF ⊢
                conv => arg 5; whnf
                obtain ⟨hextA4, hiA4, hPiResOk⟩ := hMkF
                refine hLamFinish wV ar3 ar4 btAbs piRes hpbTV hextA3 hiA3 hextA4 hiA4 hPiResOk (Or.inr fun lim caps hlim hcomp hcs => ?_)
                refine ⟨renCanon wV.fvars Btt, VLvl, ?_, hRedV lim caps hlim (hpbT.tcEq ▸ hcomp) (hpbT.arenaExt.env_eq_get ▸ hcs), ?_⟩
                · rw [hpbV.activeDepth_eq, hpbV.renCanon_eq hpbT.inv' ((hpbT.activeExpr_iff Bt).mpr hActBt),
                      hpbV.renCanon_eq hpbT.inv' hActBtt]
                  exact hInfBt lim caps (Nat.le_trans hpbV.mrLe hlim) hcomp hcs
                · rw [← hpwEq, hpwMatch]
                  exact (lvlZeronessPwCode_sound wV.arena hpbV.inv'.arenaInv.lvlInv vLvl hVLvlD (hpwMatch ▸ hpwVal)).symm
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
    | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  -- 8. LetE
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hLet => ?_) (fun _ => ?_)
  · have ht : w.arena.exprTag e = etagLetE := (beqU32_eq_true _ _).mp hLet
    cases hE with
    | @letE _ _ _ _ _ Ty Val Body _ _ ha0 ha1 _ hex0 hex1 hTyD hValD hBodyD =>
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hioF => ?_)
      subst hioF
      have hTyD' : ExprDenotes w.arena a0 Ty := by dsimp only [a0]; rw [ha0]; exact hTyD
      have hValD' : ExprDenotes w.arena val Val := by dsimp only [val, a1]; rw [ha1, hex0]; exact hValD
      have hBodyD' : ExprDenotes w.arena body Body := by dsimp only [body, a1]; rw [ha1, hex1]; exact hBodyD
      have hITy := ih.hInfer false w a0 Ty hw hTyD' hAct.1
      rcases hrITy : inferKhm fuel false w a0 with ⟨w1, st⟩
      rw [hrITy] at hITy
      conv => arg 5; whnf
      obtain ⟨hpb1, hITyOk⟩ := hITy
      refine ite_elim_fs (P := InferKhmPost envAt false w _)
        (fun _ => ⟨hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hns1 => ?_)
      obtain ⟨St, hStD, _, _, hActSt, _⟩ := hITyOk hns1
      have hES := ih.hEnsureSort w1 st St hpb1.inv' hStD hActSt
      rcases hrES : ensureSortKhm fuel w1 st with ⟨w2, uLvl⟩
      rw [hrES] at hES
      conv => arg 5; whnf
      obtain ⟨hpb2, _⟩ := hES
      have hpb12 := hpb1.trans hpb2
      refine ite_elim_fs (P := InferKhmPost envAt false w _)
        (fun _ => ⟨hpb12, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun _ => ?_)
      have hIVal := ih.hInfer false w2 val Val hpb2.inv' (hValD'.mono hpb12.arenaExt) ((hpb12.activeExpr_iff Val).mpr hAct.2.1)
      rcases hrIVal : inferKhm fuel false w2 val with ⟨w3, tv⟩
      rw [hrIVal] at hIVal
      conv => arg 5; whnf
      obtain ⟨hpb3, hIValOk⟩ := hIVal
      have hpb13 := hpb12.trans hpb3
      refine ite_elim_fs (P := InferKhmPost envAt false w _)
        (fun _ => ⟨hpb13, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hns3 => ?_)
      obtain ⟨Tv, hTvD, _, _, hActTv, _⟩ := hIValOk hns3
      have hDE := ih.hDefEq w3 tv a0 Tv Ty hpb3.inv' hTvD (hTyD'.mono hpb13.arenaExt) hActTv
        ((hpb13.activeExpr_iff Ty).mpr hAct.1)
      rcases hrDE : defEqKhm fuel w3 tv a0 with ⟨w4, okVal⟩
      rw [hrDE] at hDE
      conv => arg 5; whnf
      obtain ⟨hpb4, _⟩ := hDE
      have hpb14 := hpb13.trans hpb4
      refine ite_elim_fs (P := InferKhmPost envAt false w _)
        (fun _ => ⟨hpb14, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun _ => ?_)
      have hi1 := wmInst1_sound 1024 w4.arena w4.wm body val w4.curEpoch hpb4.inv'.arenaInv hpb4.inv'.wmWF
        (hBodyD'.mono hpb14.arenaExt) (hValD'.mono hpb14.arenaExt) (by decide)
      rcases hri1 : wmInst1 1024 w4.arena w4.wm body val w4.curEpoch with ⟨ar1, wm1, bodySub⟩
      rw [hri1] at hi1
      conv => arg 5; whnf
      obtain ⟨hextI, hiA1, hwm1, haS1, haSp1, haC1, heSp1, heC1, heK1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, hSubOk⟩ := hi1
      let wSub := { w4 with arena := ar1, wm := wm1 }
      have hpb4Sub : WorkerPostBase envAt w4 wSub :=
        ⟨hextI, hpb4.inv'.withArenaWm hextI hiA1 hwm1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
         haSp1, haC1, fun _ _ => by unfold WmArea.argAt; rw [haS1], hpSp1, hpC1,
         fun _ _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩, ⟨heSp1, heC1, heK1⟩⟩
      have hpb1Sub := hpb14.trans hpb4Sub
      refine ite_elim_fs (P := InferKhmPost envAt false w _)
        (fun _ => ⟨hpb1Sub, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hnsSub => ?_)
      have hBodySubD := hSubOk hnsSub
      have hZetaSub : zeta (Body.instantiate1 Val 0) = (zeta Body).instantiate1Lift (zeta Val) 0 :=
        wmInst1_zeta_let_eq hpb4.inv'.arenaInv (hBodyD'.mono hpb14.arenaExt) (hValD'.mono hpb14.arenaExt)
          (by rw [hri1]; exact hnsSub)
      have hActBodySub : ActiveExpr wSub.fvars (Body.instantiate1 Val 0) :=
        fVarsOrdered_instantiate1 ((hpb14.activeExpr_iff Val).mpr hAct.2.1) 0 ((hpb14.activeExpr_iff Body).mpr hAct.2.2)
      have hIBod := ih.hInfer false wSub bodySub (Body.instantiate1 Val 0) hpb4Sub.inv' hBodySubD hActBodySub
      rcases hrIBod : inferKhm fuel false wSub bodySub with ⟨w5, resTy⟩
      rw [hrIBod] at hIBod
      obtain ⟨hpb5, hIBodOk⟩ := hIBod
      refine ⟨hpb1Sub.trans hpb5, fun hns5 => ?_⟩
      obtain ⟨T, hTD, hSubT, hSelfT, hActT, hInfT⟩ := hIBodOk hns5
      have hSubLet : FVarsSub T (.letE Ty Val Body { nonDep := false }) := fun v hv => by
        rcases occFVarExpr_instantiate1_mp (hSubT v hv) with hB | hV
        · exact Or.inr (Or.inr hB)
        · exact Or.inr (Or.inl hV)
      refine ⟨T, hTD, hSubLet, hSelfT, hActT, fun lim caps hlim hcomp hcs => ?_⟩
      have hrcEq : renCanon w5.fvars (.letE Ty Val Body { nonDep := false }) =
          renCanon w5.fvars (Body.instantiate1 Val 0) := by
        unfold renCanon
        rw [show zeta (.letE Ty Val Body { nonDep := false }) = (zeta Body).instantiate1Lift (zeta Val) 0 from rfl, hZetaSub]
      rw [hrcEq]
      exact hInfT lim caps hlim (hpb1Sub.tcEq ▸ hcomp) (hpb1Sub.arenaExt.env_eq_get ▸ hcs)
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  -- 9. App
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hApp => ?_) (fun _ => ?_)
  · have hu := unwindAppToStackLoop_spec w.arena 1024 w.wm e hw.wmWF hE
    rcases hru : unwindAppToStackLoop w.arena 1024 w.wm e with ⟨wm1, head, okUnw⟩
    rw [hru] at hu
    conv => arg 5; whnf
    obtain ⟨hwm1, haC1, heE1, heS1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, haLe1, haK1, hok1⟩ := hu
    have hwmR1 : (wm1.setArgSp argBase).WellFormed := WmArea.setArgSp_wf hwm1 (by rw [haC1]; exact hw.wmWF.1)
    have hFail1 : InferKhmPost envAt isIO w E ({ w with wm := wm1.setArgSp argBase }, fallbackSentinel32) :=
      ⟨⟨ArenaExt.refl _, hw.withWm hwmR1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
        rfl, haC1, haK1, hpSp1, hpC1,
        fun _ _ => by dsimp only [WmArea.setArgSp]; rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
        ⟨heS1, heC1, fun _ _ => by unfold WmArea.envAt; dsimp only [WmArea.setArgSp]; rw [heE1]⟩⟩,
       fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
    refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun _ => hFail1) (fun hokNF => ?_)
    have hokT : okUnw = true := by cases okUnw with | true => rfl | false => exact Bool.noConfusion hokNF
    obtain ⟨hHeadD, hArgsD⟩ := hok1 hokT
    have hEUnw : E = Expr.mkAppN E.getAppFn E.getAppArgs := (mkAppN_getAppFn_getAppArgs E).symm
    have hActUnw : ActiveExpr w.fvars E.getAppFn ∧ ∀ a ∈ E.getAppArgs, ActiveExpr w.fvars a := by
      have h := hAct; rw [hEUnw] at h
      exact (fVarsOrdered_mkAppN_iff_fs _ _).mp h
    have hArgSp1 : wm1.argSp.toNat = argBase.toNat + (wm1.argSp - argBase).toNat := by
      have haLe1' : argBase.toNat ≤ wm1.argSp.toNat := haLe1
      rw [u32_sub_toNat_fs haLe1']; omega
    let wWm1 := { w with wm := wm1 }
    have hIH := ih.hInfer isIO wWm1 head E.getAppFn (hw.withWm hwm1) hHeadD hActUnw.1
    rcases hrIH : inferKhm fuel isIO wWm1 head with ⟨w1, headTy⟩
    rw [hrIH] at hIH
    conv => arg 5; whnf
    obtain ⟨hpb1, hIHOk⟩ := hIH
    refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun _ => ?_) (fun hns1 => ?_)
    · have hwmR2 : (w1.wm.setArgSp argBase).WellFormed :=
        WmArea.setArgSp_wf hpb1.inv'.wmWF (by rw [hpb1.argCapEq, haC1]; exact hw.wmWF.1)
      exact ⟨⟨hpb1.arenaExt, hpb1.inv'.withWm hwmR2, hpb1.fvarSame, hpb1.epEq, hpb1.tlEq, hpb1.tcEq, hpb1.mrLe,
              rfl, hpb1.argCapEq.trans haC1,
              fun idx hidx => (hpb1.argKept idx (Nat.lt_of_lt_of_le hidx haLe1)).trans (haK1 idx hidx),
              hpb1.projSpEq.trans hpSp1, hpb1.projCapEq.trans hpC1,
              fun idx hidx => by
                have ⟨p1, p2, p3⟩ := hpb1.projKept idx (by change idx < wm1.projSp.toNat; rw [hpSp1]; exact hidx)
                dsimp only [WmArea.setArgSp]; rw [p1, p2, p3]; change _ ∧ _ ∧ _
                rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
              ⟨hpb1.envKept.1.trans heS1, hpb1.envKept.2.1.trans heC1,
               fun idx hidx => (hpb1.envKept.2.2 idx (by change idx.toNat < wm1.envSp.toNat; rw [heS1]; exact hidx)).trans
                 (by unfold WmArea.envAt; rw [heE1])⟩⟩,
             fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
    · obtain ⟨HeadTy, hHeadTyD, hSubHT, _, hActHT, hInfHead⟩ := hIHOk hns1
      have hArgs1 : ArgStackDenotes w1.arena w1.wm argBase w1.wm.argSp E.getAppArgs := by
        rw [hpb1.argSpEq]
        exact (hArgsD.mono hpb1.arenaExt).agree (by rw [hpb1.argSpEq]; exact Nat.le_refl _) hpb1.argKept
      have hSp := ih.hInferSpine isIO w1 headTy argBase (wm1.argSp - argBase) 0 w1.wm.envSp 0
        HeadTy E.getAppFn E.getAppArgs [] hpb1.inv' hHeadTyD
        ⟨rfl, by simp, fun _ hi => by simp at hi⟩ (by simp)
        hArgs1 (by rw [hpb1.argSpEq]; exact hArgSp1) (Nat.zero_le _)
        ((hpb1.activeExpr_iff _).mpr hActUnw.1) hActHT (fun _ h => nomatch h)
        (fun a ha => (hpb1.activeExpr_iff a).mpr (hActUnw.2 a (by simpa only [show (0 : UInt32).toNat = 0 from rfl, List.drop_zero] using ha)))
        hSubHT (fun _ h => nomatch h)
        (fun lim caps hlim hcomp hcs => by
          rw [instantiateList_nil_fs]
          exact hInfHead lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs))
      rcases hrSp : inferSpineWalkKhm fuel isIO w1 headTy argBase (wm1.argSp - argBase) 0 w1.wm.envSp 0 with ⟨w2, resTy⟩
      rw [hrSp] at hSp
      obtain ⟨hext2, hw2, hfv2, hep2, htl2, htc2, hmr2, haSp2, haC2, haK2, hpSp2, hpC2, hpK2, heSp2, heC2, heK2, hOk2⟩ := hSp
      refine ⟨⟨hpb1.arenaExt.trans hext2, hw2, hpb1.fvarSame.trans hfv2, hep2.trans hpb1.epEq,
               htl2.trans hpb1.tlEq, htc2.trans hpb1.tcEq, Nat.le_trans hpb1.mrLe hmr2,
               haSp2, haC2.trans (hpb1.argCapEq.trans haC1),
               fun idx hidx => (haK2 idx hidx).trans ((hpb1.argKept idx (Nat.lt_of_lt_of_le hidx haLe1)).trans (haK1 idx hidx)),
               hpSp2.trans (hpb1.projSpEq.trans hpSp1), hpC2.trans (hpb1.projCapEq.trans hpC1),
               fun idx hidx => by
                 have ⟨r1, r2, r3⟩ := hpK2 idx (by rw [hpb1.projSpEq, hpSp1]; exact hidx)
                 have ⟨p1, p2, p3⟩ := hpb1.projKept idx (by rw [hpSp1]; exact hidx)
                 exact ⟨r1.trans (p1.trans (by rw [hpSt1])), r2.trans (p2.trans (by rw [hpFd1])), r3.trans (p3.trans (by rw [hpMk1]))⟩,
               ⟨heSp2.trans (hpb1.envKept.1.trans heS1), heC2.trans (hpb1.envKept.2.1.trans heC1),
                fun idx hidx => (heK2 idx (by rw [hpb1.envKept.1, heS1]; exact hidx)).trans
                  ((hpb1.envKept.2.2 idx (by rw [heS1]; exact hidx)).trans (by unfold WmArea.envAt; rw [heE1]))⟩⟩,
              fun hns2 => ?_⟩
      obtain ⟨T, hTD, hSubT, hSelfT, hActT, hInfT⟩ := hOk2 hns2
      rw [show (0 : UInt32).toNat = 0 from rfl, List.drop_zero, ← hEUnw] at hSubT hInfT
      exact ⟨T, hTD, hSubT, hSelfT, hActT, fun lim caps hlim hcomp hcs =>
        hInfT lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)⟩
  -- 10. Proj
  refine ite_elim_fs (P := InferKhmPost envAt isIO w E) (fun hProj => ?_)
    (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
  · have ht : w.arena.exprTag e = etagProj := (beqU32_eq_true _ _).mp hProj
    cases hE with
    | @proj _ scid _ fidx _ Sub _ _ ha0 ha1 _ hex0 hex1 hSubD =>
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hvisNF => ?_)
      have hvis : cs.isVisibleAt structCid w.taskLimit = true := by cases h : cs.isVisibleAt structCid w.taskLimit <;> simp [h] at hvisNF ⊢
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun htblChk => ?_)
      have ⟨htblNe0F, htblLtF⟩ := Bool.or_eq_false_iff.mp htblChk
      have htblNe0 : tblIdx ≠ (0 : UInt32) := fun h => by
        have h' : beqU32 tblIdx 0 = false := htblNe0F
        rw [(beqU32_eq_true _ _).mpr h] at h'; exact Bool.noConfusion h'
      have htblLt : tblIdx.toNat < w.arena.env.projTbls.structCid.size := by
        cases h : tblIdx.toNat.blt w.arena.env.projTbls.structCid.size with
        | true => exact (nat_blt_eq_true _ _).mp h
        | false => rw [h] at htblLtF; exact Bool.noConfusion htblLtF
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hfLtF => ?_)
      have hfLt : val.toNat < numFields.toNat := by
        cases h : u32Lt val numFields with
        | true => exact (u32Lt_eq_true _ _).mp h
        | false => rw [h] at hfLtF; exact Bool.noConfusion hfLtF
      obtain ⟨hpb0, ha0N, _, hfv0N, hLimRec0⟩ := noteReadLim_workerInv hw (declLimit_succ_le_of_visible hvis).2
      have hSubD0 : ExprDenotes w0p.arena body Sub := by rw [ha0N]; dsimp only [body, a1]; rw [ha1, hex1]; exact hSubD
      have hIS := ih.hInfer isIO w0p body Sub hpb0.inv' hSubD0 (hfv0N ▸ hAct)
      rcases hrIS : inferKhm fuel isIO w0p body with ⟨w1, tSub⟩
      rw [hrIS] at hIS
      conv => arg 5; whnf
      obtain ⟨hpb1, hISOk⟩ := hIS
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun _ => ⟨hpb0.trans hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hns1 => ?_)
      obtain ⟨TSub, hTSubD, hSubTSub, _, hActTSub, hInfSub⟩ := hISOk hns1
      have hWT := ih.hWhnf true w1 tSub TSub hpb1.inv' hTSubD hActTSub
      rcases hrWT : whnfKhm fuel true w1 tSub with ⟨w2, te⟩
      rw [hrWT] at hWT
      conv => arg 5; whnf
      obtain ⟨hpb2, hWTOk⟩ := hWT
      have hpb02 := (hpb0.trans hpb1).trans hpb2
      refine ite_elim_fs (P := InferKhmPost envAt isIO w _)
        (fun _ => ⟨hpb02, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hns2 => ?_)
      obtain ⟨Te, hTeD, hSubTe, _, hActTe, hRedTe⟩ := hWTOk hns2
      have hFin := inferProjFinish_sound (ti := ti) (fUnw := 1024) (fLvl := 64) (fBody := 512) (fInst := 1024)
        hpb2.inv' (hSubD0.mono (hpb1.arenaExt.trans hpb2.arenaExt)) hTeD
        ((hpb02.activeExpr_iff Sub).mpr hAct) hActTe
        (by rw [hpb02.arenaExt.env_eq_get, hpb02.tlEq]; exact hvis)
        (by rw [hpb02.arenaExt.env_eq_get]; exact Nat.le_trans hLimRec0 (Nat.le_trans hpb1.mrLe hpb2.mrLe))
        (by rw [hpb02.arenaExt.env_eq_get])
        (by rw [hpb02.arenaExt.env_eq_get]; exact htblNe0)
        (by rw [hpb02.arenaExt.env_eq_get]; exact htblLt)
        (by rw [hpb02.arenaExt.env_eq_get]; exact hfLt)
        (by decide)
      rcases hrFin : inferProjFinish w2 structCid val body te ti 1024 64 512 1024 with ⟨w3, resTy⟩
      rw [hrFin] at hFin
      obtain ⟨hpb3, hFinOk⟩ := hFin
      refine ⟨hpb02.trans hpb3, fun hns3 => ?_⟩
      obtain ⟨ResTy, hResD, hSubRes, hSelfRes, hActRes, hProjSpec⟩ := hFinOk hns3
      have hSubRes' : FVarsSub ResTy Sub := fun v hv => by
        rcases hSubRes v hv with h1 | h2
        · exact hSubTSub v (hSubTe v h1)
        · exact h2
      refine ⟨ResTy, hResD, hSubRes', hSelfRes, hActRes, fun lim caps hlim hcomp hcs => ?_⟩
      obtain ⟨us, entry, hFnEq, hFindP, hArgsLen, hUsLen, hFire, hTypeLE⟩ := hProjSpec lim hlim
      have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim
      have hlim1 : w1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
      obtain ⟨Ts0, hInfTs0, hTs0LE⟩ := hInfSub lim caps hlim1 (hpb0.tcEq ▸ hcomp) (ha0N ▸ hcs)
      obtain ⟨Te0, hRedTe0, hTe0LE⟩ := hRedTe lim caps hlim2 ((hpb0.trans hpb1).tcEq ▸ hcomp) ((hpb0.arenaExt.trans hpb1.arenaExt).env_eq_get ▸ hcs)
      rw [hpb2.renCanon_eq hpb1.inv' hActTSub] at hRedTe0
      obtain ⟨Te1, hTe1LE2, hRedTe1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedTe0 hTs0LE.symm
      have hTe1LE : LevelEquivExpr Te1 (renCanon w3.fvars Te) := by
        rw [hpb3.renCanon_eq hpb2.inv' hActTe]; exact hTe1LE2.symm.trans hTe0LE
      have hFn1 : ∃ us1, Te1.getAppFn = .const (w2.arena.env.keyOfCid structCid) us1 ∧ LevelEquivList us1 us := by
        have hgf := LevelEquivExpr.getAppFn hTe1LE
        rw [hFnEq] at hgf
        generalize hfeq : Te1.getAppFn = fn1 at hgf
        cases hgf with
        | const hEqL => exact ⟨_, rfl, hEqL⟩
      obtain ⟨us1, hFnEq1, hUs1LE⟩ := hFn1
      have hArgs1LE := LevelEquivExpr.getAppArgs hTe1LE
      have hArgs1Len : Te1.getAppArgs.length = entry.numParams := by
        rw [← hArgsLen]; exact levelEquivExprList_length hArgs1LE
      have hUs1Len : us1.length = entry.levelParams.length := by
        rw [← hUsLen]; exact levelEquivList_length hUs1LE
      have hFire1 : FireSem entry us1 := fireSem_levelEquiv (levelEquivList_symm hUs1LE) hFire
      have hTypeLE1 : LevelEquivExpr (entry.typeAt us1 Te1.getAppArgs (renCanon w3.fvars Sub)) (renCanon w3.fvars ResTy) :=
        (projTypeAt_levelEquiv entry ((hw.envSim.storeNoLetE lim).proj hFindP) hUs1LE hArgs1LE (noLetE_levelEquiv_refl (renCanon_noLetE _ _))).trans hTypeLE
      have hscEq : w2.arena.env.keyOfCid structCid = w.arena.env.keyOfCid scid := by
        rw [hpb02.arenaExt.env_eq_get]; dsimp only [structCid, a0]; rw [ha0]
      have hfiEq : val.toNat = fidx.toNat := by dsimp only [val, a1]; rw [ha1, hex0]
      rw [hscEq] at hFnEq1 hFindP
      rw [hfiEq] at hFindP
      have hInfTs3 : KhmInfer (envAt lim) (if isIO then .io else .full) w3.fvars.activeDepth.toNat (renCanon w3.fvars Sub) Ts0 := by
        rw [(hpb2.trans hpb3).activeDepth_eq, (hpb2.trans hpb3).renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff Sub).mpr (hfv0N ▸ hAct))]
        exact hInfTs0
      have hRedTe3 : KhmRed (envAt lim) w3.fvars.activeDepth.toNat Ts0 Te1 := by
        rw [hpb3.activeDepth_eq]; exact hRedTe1
      exact ⟨entry.typeAt us1 Te1.getAppArgs (renCanon w3.fvars Sub),
             .proj hInfTs3 hRedTe3 hFnEq1 hFindP hArgs1Len hUs1Len hFire1, hTypeLE1⟩
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
    | strLit _ ht' _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)

/-- **Master 17-Way Mutual Soundness Theorem for `ConIx-KHM` (`FastMutualIH`):**
Every fast-path recursion fuel `fuel` satisfies all 17 soundness postconditions simultaneously. -/
private theorem fastMutual_sound (envAt : UInt32 → Env .anon) :
    ∀ fuel : Nat, FastMutualIH envAt fuel
  | 0 => fastMutual_zero envAt
  | fuel + 1 =>
    let ih := fastMutual_sound envAt fuel
    { hWhnf        := whnfKhm_step ih
      hWhnfRes     := whnfResumeLoop_step ih
      hSlices      := checkArgSlicesDefEq_step ih
      hDefEq       := defEqKhm_step ih
      hDefEqCore   := defEqCoreKhm_step ih
      hDefEqStuck  := defEqStuckKhm_step ih
      hFunEta      := tryFunEtaKhm_step ih
      hInfer       := inferKhm_step ih
      hInferCore   := inferCoreKhm_step ih
      hInferSpine  := inferSpineWalkKhm_step ih
      hEnsureSort  := ensureSortKhm_step ih
      hProofOrUnit := tryProofIrrelOrUnitKhm_step ih
      hIsProofSlow := isProofSlowKhm_step ih
      hSameConst   := trySameConstSpineKhm_step ih
      hMaskedLoop  := defEqConstSpineMaskedLoop_step ih
      hLazyDelta   := defEqLazyDeltaKhm_step ih
      hCerts       := checkTelescopeCertsKhm_step ih }

/-! ## 6. Public Fast-Path Soundness Exports (`whnfKhm_sound`, `inferKhm_sound`,
`ensureSortKhm_sound`, `defEqKhm_sound`, `checkTypeFast_accept_sound`, `conIxFast_accept_sound`) -/

private theorem renFVarExpr_of_fVarsOrdered_false (σ : Nat → Nat) {e : Expr .anon}
    (h : FVarsOrdered (fun _ => False) e) : renFVarExpr σ e = e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | fvar _ _ => exact False.elim h.1
  | app _ _ ih1 ih2 =>
    simp only [renFVarExpr, ih1 h.1, ih2 h.2]
  | lam _ _ _ ih1 ih2 =>
    simp only [renFVarExpr, ih1 h.1, ih2 h.2]
  | forallE _ _ _ ih1 ih2 =>
    simp only [renFVarExpr, ih1 h.1, ih2 h.2]
  | letE _ _ _ _ ih1 ih2 ih3 =>
    simp only [renFVarExpr, ih1 h.1, ih2 h.2.1, ih3 h.2.2]
  | proj _ _ _ ih =>
    simp only [renFVarExpr, ih h]

private theorem renCanon_of_not_hasFvar (t : ScopedFVarTable) {e : Expr .anon}
    (h : e.hasFvar = false) : renCanon t e = zeta e :=
  renFVarExpr_of_fVarsOrdered_false (canonDepth t)
    (fVarsOrdered_zeta (fVarsOrdered_of_not_hasFvar _ h))

private theorem wscoped0_of_not_hasFvar {e : Expr .anon} (h : e.hasFvar = false) :
    Expr.WScoped 0 e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => simp only [Expr.WScoped]
  | fvar _ _ => simp [Expr.hasFvar] at h
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.WScoped]
    exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.WScoped]
    exact ⟨ih1 h.1.1, ih2 h.1.2, ih3 h.2⟩
  | proj _ _ _ ih =>
    simp only [Expr.WScoped]
    exact ih h

/-- Public soundness of `whnfKhm`: preserves `WorkerInv`, active depth, and `maxReadLim ≤ taskLimit`,
and on non-sentinel output yields `KhmRedLE_C` (hence `Ix.Kernel.Rules.Red` up to level equivalence). -/
theorem whnfKhm_sound {envAt : UInt32 → Env .anon} {fuel : Nat} {doDelta : Bool}
    {w : ConIxWorker} {e : ExprId} {E : Expr .anon}
    (hw : WorkerInv envAt w) (hE : ExprDenotes w.arena e E) (hAct : ActiveExpr w.fvars E) :
    let (w', r) := whnfKhm fuel doDelta w e
    WorkerInv envAt w' ∧
    w'.fvars.activeDepth = w.fvars.activeDepth ∧
    w'.maxReadLim.toNat ≤ w.taskLimit.toNat ∧
    (isSentinel32 r = false →
      ∃ Out, ExprDenotes w'.arena r Out ∧ ActiveExpr w'.fvars Out ∧
        ∀ (lim caps : UInt32),
          w'.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w.taskCaps caps = true →
          CapsSound w.arena.env envAt lim caps →
          KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat
            (renCanon w'.fvars E) (renCanon w'.fvars Out)) := by
  have h := (fastMutual_sound envAt fuel).hWhnf doDelta w e E hw hE hAct
  rcases hr : whnfKhm fuel doDelta w e with ⟨w', r⟩
  rw [hr] at h
  obtain ⟨hpb, hOk⟩ := h
  refine ⟨hpb.inv', hpb.activeDepth_eq, hpb.tlEq ▸ hpb.inv'.readLimLe, fun hns => ?_⟩
  obtain ⟨Out, hOutD, _, _, hActOut, hRed⟩ := hOk hns
  exact ⟨Out, hOutD, hActOut, hRed⟩

/-- Public soundness of `inferKhm`: preserves `WorkerInv`, active depth, and `maxReadLim ≤ taskLimit`,
and on non-sentinel output yields `KhmInferLE_C` (hence `Ix.Kernel.Rules.Infer` up to level equivalence). -/
theorem inferKhm_sound {envAt : UInt32 → Env .anon} {fuel : Nat} {isIO : Bool}
    {w : ConIxWorker} {e : ExprId} {E : Expr .anon}
    (hw : WorkerInv envAt w) (hE : ExprDenotes w.arena e E) (hAct : ActiveExpr w.fvars E) :
    let (w', t) := inferKhm fuel isIO w e
    WorkerInv envAt w' ∧
    w'.fvars.activeDepth = w.fvars.activeDepth ∧
    w'.maxReadLim.toNat ≤ w.taskLimit.toNat ∧
    (isSentinel32 t = false →
      ∃ T, ExprDenotes w'.arena t T ∧ ActiveExpr w'.fvars T ∧
        ∀ (lim caps : UInt32),
          w'.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w.taskCaps caps = true →
          CapsSound w.arena.env envAt lim caps →
          KhmInferLE_C (envAt lim) (if isIO then .io else .full) w'.fvars.activeDepth.toNat
            (renCanon w'.fvars E) (renCanon w'.fvars T)) := by
  have h := (fastMutual_sound envAt fuel).hInfer isIO w e E hw hE hAct
  rcases hr : inferKhm fuel isIO w e with ⟨w', t⟩
  rw [hr] at h
  obtain ⟨hpb, hOk⟩ := h
  refine ⟨hpb.inv', hpb.activeDepth_eq, hpb.tlEq ▸ hpb.inv'.readLimLe, fun hns => ?_⟩
  obtain ⟨T, hTD, _, _, hActT, hInf⟩ := hOk hns
  exact ⟨T, hTD, hActT, hInf⟩

/-- Public soundness of `ensureSortKhm`: preserves `WorkerInv`, active depth, and
`maxReadLim ≤ taskLimit`, and on non-sentinel output yields `KhmRedLE_C ... (.sort U)`. -/
theorem ensureSortKhm_sound {envAt : UInt32 → Env .anon} {fuel : Nat}
    {w : ConIxWorker} {ty : ExprId} {Ty : Expr .anon}
    (hw : WorkerInv envAt w) (hTy : ExprDenotes w.arena ty Ty) (hAct : ActiveExpr w.fvars Ty) :
    let (w', uLvl) := ensureSortKhm fuel w ty
    WorkerInv envAt w' ∧
    w'.fvars.activeDepth = w.fvars.activeDepth ∧
    w'.maxReadLim.toNat ≤ w.taskLimit.toNat ∧
    (isSentinel32 uLvl = false →
      ∃ U, LvlDenotes w'.arena uLvl U ∧
        ∀ (lim caps : UInt32),
          w'.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w.taskCaps caps = true →
          CapsSound w.arena.env envAt lim caps →
          KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat
            (renCanon w'.fvars Ty) (.sort U)) := by
  have h := (fastMutual_sound envAt fuel).hEnsureSort w ty Ty hw hTy hAct
  rcases hr : ensureSortKhm fuel w ty with ⟨w', uLvl⟩
  rw [hr] at h
  obtain ⟨hpb, hOk⟩ := h
  exact ⟨hpb.inv', hpb.activeDepth_eq, hpb.tlEq ▸ hpb.inv'.readLimLe, hOk⟩

/-- Public soundness of `defEqKhm`: preserves `WorkerInv`, active depth, and
`maxReadLim ≤ taskLimit`, and on `ACCEPT` (`1`) yields `KhmDefEq` (hence `Ix.Kernel.Rules.DefEq`). -/
theorem defEqKhm_sound {envAt : UInt32 → Env .anon} {fuel : Nat}
    {w : ConIxWorker} {a b : ExprId} {A B : Expr .anon}
    (hw : WorkerInv envAt w) (hA : ExprDenotes w.arena a A) (hB : ExprDenotes w.arena b B)
    (hActA : ActiveExpr w.fvars A) (hActB : ActiveExpr w.fvars B) :
    let (w', ok) := defEqKhm fuel w a b
    WorkerInv envAt w' ∧
    w'.fvars.activeDepth = w.fvars.activeDepth ∧
    w'.maxReadLim.toNat ≤ w.taskLimit.toNat ∧
    (FastAcceptOutcome ok →
      ∀ (lim caps : UInt32),
        w'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmDefEq (envAt lim) w'.fvars.activeDepth.toNat
          (renCanon w'.fvars A) (renCanon w'.fvars B)) := by
  have h := (fastMutual_sound envAt fuel).hDefEq w a b A B hw hA hB hActA hActB
  rcases hr : defEqKhm fuel w a b with ⟨w', ok⟩
  rw [hr] at h
  obtain ⟨hpb, hOk⟩ := h
  exact ⟨hpb.inv', hpb.activeDepth_eq, hpb.tlEq ▸ hpb.inv'.readLimLe, hOk⟩

/-- **Accept-Only Soundness of `checkTypeFast`:**
Whenever `checkTypeFast w declLimit capsSnap tyId fuel` returns `1` (`acceptVerdict32`)
on a well-formed `ConIxWorker`, the decoded type `Ty` is closed and `fvar`-free,
satisfies `Ix.Kernel.Rules.Annot 0 Ty (zeta Ty)`, and there exist `stype` and `u` such that
`Ix.Kernel.Rules.Infer (envAt declLimit) .full 0 (zeta Ty) stype` and
`Ix.Kernel.Rules.Red (envAt declLimit) 0 stype (.sort u)`! -/
theorem checkTypeFast_accept_sound {envAt : UInt32 → Env .anon}
    {w : ConIxWorker} {declLimit capsSnap : UInt32} {tyId : ExprId} {fuel : Nat}
    {Ty : Expr .anon}
    (hw : WorkerInv envAt w)
    (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
    (hTy : ExprDenotes w.arena tyId Ty)
    (hLive : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hAcc : FastAcceptOutcome (checkTypeFast w declLimit capsSnap tyId fuel).2) :
    WorkerInv envAt (checkTypeFast w declLimit capsSnap tyId fuel).1 ∧
    Ty.looseBVarsBounded 0 = true ∧
    Ty.hasFvar = false ∧
    Annot 0 Ty (zeta Ty) ∧
    ∃ (stype : Expr .anon) (u : Level),
      Infer (envAt declLimit) .full 0 (zeta Ty) stype ∧
      Red (envAt declLimit) 0 stype (.sort u) := by
  have hbt := beginTask_workerInv hw hcs
  obtain ⟨hw0, henv0, had0, htl0, htc0, _, hden0⟩ := hbt
  have hTy0 : ExprDenotes (w.beginTask declLimit capsSnap).arena tyId Ty := hden0 tyId Ty hLive hTy
  unfold checkTypeFast at hAcc ⊢
  dsimp only at hAcc ⊢
  generalize hw0Eq : w.beginTask declLimit capsSnap = w0 at hw0 henv0 had0 htl0 htc0 hTy0 hAcc ⊢
  cases hguard : (!isValidHandle32 tyId || !exprMaskClosed w0.arena tyId || w0.arena.exprHasFVar tyId) with
  | true =>
    simp only [hguard, ↓reduceIte] at hAcc
    exact absurd hAcc acceptVerdict_ne_fallback_fs
  | false =>
    simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
    have ⟨hguard1, hfvF⟩ := Bool.or_eq_false_iff.mp hguard
    have ⟨_, hclNeg⟩ := Bool.or_eq_false_iff.mp hguard1
    have hcl : exprMaskClosed w0.arena tyId = true := by
      cases h : exprMaskClosed w0.arena tyId <;> simp [h] at hclNeg ⊢
    have hTyBnd : Ty.looseBVarsBounded 0 = true :=
      maskIsClosed_looseBVarsBounded (hw0.arenaInv.metaOk hTy0).mask hcl
    have hTyNoFV : Ty.hasFvar = false := (hw0.arenaInv.metaOk hTy0).noFVar hfvF
    have hAnnTy : Annot 0 Ty (zeta Ty) := annot_zeta_closed (wscoped0_of_not_hasFvar hTyNoFV) hTyBnd
    have hActTy : ActiveExpr w0.fvars Ty := fVarsOrdered_of_not_hasFvar _ hTyNoFV
    have hInf := (fastMutual_sound envAt fuel).hInfer false w0 tyId Ty hw0 hTy0 hActTy
    rcases hrI : inferKhm fuel false w0 tyId with ⟨w1, st⟩
    rw [hrI] at hInf hAcc
    dsimp only at hAcc ⊢
    obtain ⟨hpb1, hInfOk⟩ := hInf
    cases hns1 : isSentinel32 st with
    | true =>
      simp only [hns1, ↓reduceIte] at hAcc
      exact absurd hAcc acceptVerdict_ne_fallback_fs
    | false =>
      simp only [hns1, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
      obtain ⟨St, hStD, _, _, hActSt, hInfSt⟩ := hInfOk hns1
      have hES := (fastMutual_sound envAt fuel).hEnsureSort w1 st St hpb1.inv' hStD hActSt
      rcases hrES : ensureSortKhm fuel w1 st with ⟨w2, uLvl⟩
      rw [hrES] at hES hAcc
      dsimp only at hAcc ⊢
      obtain ⟨hpb2, hESOk⟩ := hES
      cases hns2 : isSentinel32 uLvl with
      | true =>
        simp only [hns2, ↓reduceIte] at hAcc
        exact absurd hAcc acceptVerdict_ne_fallback_fs
      | false =>
        simp only [hns2, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
        obtain ⟨U, _, hRedU⟩ := hESOk hns2
        have hlim2 : w2.maxReadLim.toNat ≤ declLimit.toNat := by
          have h := hpb2.inv'.readLimLe
          rw [hpb2.tlEq, hpb1.tlEq, htl0] at h; exact h
        have hlim1 : w1.maxReadLim.toNat ≤ declLimit.toNat := Nat.le_trans hpb2.mrLe hlim2
        have hcomp0 : capsCompatible w0.taskCaps capsSnap = true := by
          rw [htc0]; exact capsCompatible_refl capsSnap
        have hcs0 : CapsSound w0.arena.env envAt declLimit capsSnap := by
          rw [henv0]; exact hcs
        obtain ⟨St0, hInfSt0, hSt0LE⟩ := hInfSt declLimit capsSnap hlim1 hcomp0 hcs0
        have hd1 : w1.fvars.activeDepth.toNat = 0 := by rw [hpb1.activeDepth_eq, had0]; rfl
        have hd2 : w2.fvars.activeDepth.toNat = 0 := by rw [hpb2.activeDepth_eq, hd1]
        rw [hd1, renCanon_of_not_hasFvar _ hTyNoFV] at hInfSt0
        have hRedU' := hRedU declLimit capsSnap hlim2
          (hpb1.tcEq ▸ hcomp0) (hpb1.arenaExt.env_eq_get ▸ hcs0)
        obtain ⟨U0, hRedU0, _⟩ := khmRedLE_C_sort_inv hRedU'
        rw [hd2, hpb2.renCanon_eq hpb1.inv' hActSt] at hRedU0
        obtain ⟨S1, hS1LE, hRedS1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE declLimit) hRedU0 hSt0LE.symm
        cases hS1LE with
        | @sort _ U1 _ =>
          exact ⟨hpb2.inv', hTyBnd, hTyNoFV, hAnnTy, St0, U1, hInfSt0.toRules, hRedS1.toRules⟩

/-- **Master Accept-Only Soundness Theorem for `ConIx-KHM` (`conIxFast_accept_sound`):**
Whenever `checkValTaskFast w declLimit capsSnap isThm tyId valId fuel` returns `1`
(`acceptVerdict32`) on a well-formed `ConIxWorker`, BOTH `Ty` and `Val` are closed, `fvar`-free,
annotated to `zeta Ty` / `zeta Val`, `zeta Ty` infers a type reducing to `Sort u`
(with `∀ φ, Level.eval φ u = 0` whenever `isThm = true`!), and `zeta Val` infers a type
`vtype` satisfying `Ix.Kernel.Rules.DefEq (envAt declLimit) 0 vtype (zeta Ty)`! -/
theorem conIxFast_accept_sound {envAt : UInt32 → Env .anon}
    {w : ConIxWorker} {declLimit capsSnap : UInt32} {isThm : Bool}
    {tyId valId : ExprId} {fuel : Nat}
    {Ty Val : Expr .anon}
    (hw : WorkerInv envAt w)
    (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
    (hTy : ExprDenotes w.arena tyId Ty)
    (hVal : ExprDenotes w.arena valId Val)
    (hLiveTy : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hLiveVal : isScratchHandle valId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hAcc : FastAcceptOutcome (checkValTaskFast w declLimit capsSnap isThm tyId valId fuel).2) :
    WorkerInv envAt (checkValTaskFast w declLimit capsSnap isThm tyId valId fuel).1 ∧
    Ty.looseBVarsBounded 0 = true ∧
    Ty.hasFvar = false ∧
    Val.looseBVarsBounded 0 = true ∧
    Val.hasFvar = false ∧
    Annot 0 Ty (zeta Ty) ∧
    Annot 0 Val (zeta Val) ∧
    (∃ (stype : Expr .anon) (u : Level),
      Infer (envAt declLimit) .full 0 (zeta Ty) stype ∧
      Red (envAt declLimit) 0 stype (.sort u) ∧
      (isThm = true → ∀ φ : LevelParam → Nat, Level.eval φ u = 0)) ∧
    (∃ (vtype : Expr .anon),
      Infer (envAt declLimit) .full 0 (zeta Val) vtype ∧
      DefEq (envAt declLimit) 0 vtype (zeta Ty)) := by
  have hbt := beginTask_workerInv hw hcs
  obtain ⟨hw0, henv0, had0, htl0, htc0, _, hden0⟩ := hbt
  have hTy0 : ExprDenotes (w.beginTask declLimit capsSnap).arena tyId Ty := hden0 tyId Ty hLiveTy hTy
  have hVal0 : ExprDenotes (w.beginTask declLimit capsSnap).arena valId Val := hden0 valId Val hLiveVal hVal
  unfold checkValTaskFast at hAcc ⊢
  dsimp only at hAcc ⊢
  generalize hw0Eq : w.beginTask declLimit capsSnap = w0 at hw0 henv0 had0 htl0 htc0 hTy0 hVal0 hAcc ⊢
  cases hguard : (!isValidHandle32 tyId || !isValidHandle32 valId ||
      !exprMaskClosed w0.arena tyId || w0.arena.exprHasFVar tyId ||
      !exprMaskClosed w0.arena valId || w0.arena.exprHasFVar valId) with
  | true =>
    simp only [hguard, ↓reduceIte] at hAcc
    exact absurd hAcc acceptVerdict_ne_fallback_fs
  | false =>
    simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
    have ⟨hg5, hfvValF⟩ := Bool.or_eq_false_iff.mp hguard
    have ⟨hg4, hclValNeg⟩ := Bool.or_eq_false_iff.mp hg5
    have ⟨hg3, hfvTyF⟩ := Bool.or_eq_false_iff.mp hg4
    have ⟨_, hclTyNeg⟩ := Bool.or_eq_false_iff.mp hg3
    have hclTy : exprMaskClosed w0.arena tyId = true := by
      cases h : exprMaskClosed w0.arena tyId <;> simp [h] at hclTyNeg ⊢
    have hclVal : exprMaskClosed w0.arena valId = true := by
      cases h : exprMaskClosed w0.arena valId <;> simp [h] at hclValNeg ⊢
    have hTyBnd : Ty.looseBVarsBounded 0 = true :=
      maskIsClosed_looseBVarsBounded (hw0.arenaInv.metaOk hTy0).mask hclTy
    have hValBnd : Val.looseBVarsBounded 0 = true :=
      maskIsClosed_looseBVarsBounded (hw0.arenaInv.metaOk hVal0).mask hclVal
    have hTyNoFV : Ty.hasFvar = false := (hw0.arenaInv.metaOk hTy0).noFVar hfvTyF
    have hValNoFV : Val.hasFvar = false := (hw0.arenaInv.metaOk hVal0).noFVar hfvValF
    have hAnnTy : Annot 0 Ty (zeta Ty) := annot_zeta_closed (wscoped0_of_not_hasFvar hTyNoFV) hTyBnd
    have hAnnVal : Annot 0 Val (zeta Val) := annot_zeta_closed (wscoped0_of_not_hasFvar hValNoFV) hValBnd
    have hActTy0 : ActiveExpr w0.fvars Ty := fVarsOrdered_of_not_hasFvar _ hTyNoFV
    have hInfTy := (fastMutual_sound envAt fuel).hInfer false w0 tyId Ty hw0 hTy0 hActTy0
    rcases hrITy : inferKhm fuel false w0 tyId with ⟨w1, st⟩
    rw [hrITy] at hInfTy hAcc
    dsimp only at hAcc ⊢
    obtain ⟨hpb1, hInfTyOk⟩ := hInfTy
    cases hns1 : isSentinel32 st with
    | true =>
      simp only [hns1, ↓reduceIte] at hAcc
      exact absurd hAcc acceptVerdict_ne_fallback_fs
    | false =>
      simp only [hns1, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
      obtain ⟨St, hStD, _, _, hActSt, hInfSt⟩ := hInfTyOk hns1
      have hES := (fastMutual_sound envAt fuel).hEnsureSort w1 st St hpb1.inv' hStD hActSt
      rcases hrES : ensureSortKhm fuel w1 st with ⟨w2, uLvl⟩
      rw [hrES] at hES hAcc
      dsimp only at hAcc ⊢
      obtain ⟨hpb2, hESOk⟩ := hES
      cases hns2 : isSentinel32 uLvl with
      | true =>
        simp only [hns2, ↓reduceIte] at hAcc
        exact absurd hAcc acceptVerdict_ne_fallback_fs
      | false =>
        simp only [hns2, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
        obtain ⟨U, hUD, hRedU⟩ := hESOk hns2
        cases hthm : (isThm && !w2.arena.lvlIsAlwaysZero uLvl) with
        | true =>
          simp only [hthm, ↓reduceIte] at hAcc
          exact absurd hAcc acceptVerdict_ne_fallback_fs
        | false =>
          simp only [hthm, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
          have hThmZero : isThm = true → ∀ φ : LevelParam → Nat, Level.eval φ U = 0 := by
            intro ht
            have haz : w2.arena.lvlIsAlwaysZero uLvl = true := by
              rw [ht, Bool.true_and] at hthm
              cases h : w2.arena.lvlIsAlwaysZero uLvl <;> simp [h] at hthm ⊢
            exact (hpb2.inv'.arenaInv.lvlInv.flagsSound hUD).1 haz
          have hpb12 := hpb1.trans hpb2
          have hVal2 : ExprDenotes w2.arena valId Val := hVal0.mono hpb12.arenaExt
          have hActVal2 : ActiveExpr w2.fvars Val := fVarsOrdered_of_not_hasFvar _ hValNoFV
          have hInfVal := (fastMutual_sound envAt fuel).hInfer false w2 valId Val hpb2.inv' hVal2 hActVal2
          rcases hrIVal : inferKhm fuel false w2 valId with ⟨w3, tv⟩
          rw [hrIVal] at hInfVal hAcc
          dsimp only at hAcc ⊢
          obtain ⟨hpb3, hInfValOk⟩ := hInfVal
          cases hns3 : isSentinel32 tv with
          | true =>
            simp only [hns3, ↓reduceIte] at hAcc
            exact absurd hAcc acceptVerdict_ne_fallback_fs
          | false =>
            simp only [hns3, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
            obtain ⟨Tv, hTvD, _, _, hActTv, hInfTv⟩ := hInfValOk hns3
            have hpb13 := hpb12.trans hpb3
            have hTy3 : ExprDenotes w3.arena tyId Ty := hTy0.mono hpb13.arenaExt
            have hActTy3 : ActiveExpr w3.fvars Ty := fVarsOrdered_of_not_hasFvar _ hTyNoFV
            have hDE := (fastMutual_sound envAt fuel).hDefEq w3 tv tyId Tv Ty hpb3.inv' hTvD hTy3 hActTv hActTy3
            rcases hrDE : defEqKhm fuel w3 tv tyId with ⟨w4, ok⟩
            rw [hrDE] at hDE hAcc
            dsimp only at hAcc ⊢
            obtain ⟨hpb4, hDEOk⟩ := hDE
            have hpb14 := hpb13.trans hpb4
            have hlim4 : w4.maxReadLim.toNat ≤ declLimit.toNat := by
              have h := hpb4.inv'.readLimLe
              rw [hpb14.tlEq, htl0] at h; exact h
            have hlim3 : w3.maxReadLim.toNat ≤ declLimit.toNat := Nat.le_trans hpb4.mrLe hlim4
            have hlim2 : w2.maxReadLim.toNat ≤ declLimit.toNat := Nat.le_trans hpb3.mrLe hlim3
            have hlim1 : w1.maxReadLim.toNat ≤ declLimit.toNat := Nat.le_trans hpb2.mrLe hlim2
            have hcomp0 : capsCompatible w0.taskCaps capsSnap = true := by
              rw [htc0]; exact capsCompatible_refl capsSnap
            have hcs0 : CapsSound w0.arena.env envAt declLimit capsSnap := by
              rw [henv0]; exact hcs
            have hd1 : w1.fvars.activeDepth.toNat = 0 := by rw [hpb1.activeDepth_eq, had0]; rfl
            have hd2 : w2.fvars.activeDepth.toNat = 0 := by rw [hpb2.activeDepth_eq, hd1]
            have hd3 : w3.fvars.activeDepth.toNat = 0 := by rw [hpb3.activeDepth_eq, hd2]
            have hd4 : w4.fvars.activeDepth.toNat = 0 := by rw [hpb4.activeDepth_eq, hd3]
            -- Type inference + sort reduction + Prop check when `isThm = true`
            obtain ⟨St0, hInfSt0, hSt0LE⟩ := hInfSt declLimit capsSnap hlim1 hcomp0 hcs0
            rw [hd1, renCanon_of_not_hasFvar _ hTyNoFV] at hInfSt0
            have hRedU' := hRedU declLimit capsSnap hlim2
              (hpb1.tcEq ▸ hcomp0) (hpb1.arenaExt.env_eq_get ▸ hcs0)
            obtain ⟨U0, hRedU0, hU0LE⟩ := khmRedLE_C_sort_inv hRedU'
            rw [hd2, hpb2.renCanon_eq hpb1.inv' hActSt] at hRedU0
            obtain ⟨S1, hS1LE, hRedS1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE declLimit) hRedU0 hSt0LE.symm
            -- Value inference + definitional equality `vtype ≡ zeta Ty`
            obtain ⟨Tv0, hInfTv0, hTv0LE⟩ := hInfTv declLimit capsSnap hlim3
              (hpb12.tcEq ▸ hcomp0) (hpb12.arenaExt.env_eq_get ▸ hcs0)
            rw [hd3, renCanon_of_not_hasFvar _ hValNoFV] at hInfTv0
            have hDE4 := hDEOk hAcc declLimit capsSnap hlim4
              (hpb13.tcEq ▸ hcomp0) (hpb13.arenaExt.env_eq_get ▸ hcs0)
            rw [hd4, renCanon_of_not_hasFvar _ hTyNoFV, hpb4.renCanon_eq hpb3.inv' hActTv] at hDE4
            have hDEFin := khmDefEq_levelEquiv (hw.envSim.storeNoLetE declLimit) hDE4 hTv0LE.symm
              (noLetE_levelEquiv_refl (noLetE_zeta Ty))
            cases hS1LE with
            | @sort _ U1 hU01 =>
              refine ⟨hpb4.inv', hTyBnd, hTyNoFV, hValBnd, hValNoFV, hAnnTy, hAnnVal,
                      ⟨St0, U1, hInfSt0.toRules, hRedS1.toRules, fun ht φ => ?_⟩,
                      ⟨Tv0, hInfTv0.toRules, hDEFin.toRules⟩⟩
              rw [← hU01 φ, hU0LE φ, hThmZero ht φ]

end Ix.ConIx.Verify

