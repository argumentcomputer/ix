module

public import IxCK.ConIx.Verify.MachineRedArena
import all IxCK.Kernel.Verify.Level
import all IxCK.Kernel.PropWhen

public section

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Env Expr Key Level LevelParam Literal BinderMeta ConstantInfo ConstantVal
  RecRule ProjEntry PropWhen EnvExt StoreClosed unfoldDefinition natLitSupported
  strLitSupported natOpStored natOpResult natLitToConstructor rawNatLit?
  piResidual recFireComparands isProofFast isUnitLikeTy natName natZeroName natSuccName
  natPredName natAddName natSubName natMulName natPowName natDivName natModName natGcdName
  natLandName natLorName natXorName natShiftLeftName natShiftRightName natBeqName natBleName
  stringName boolFalseName boolTrueName punitName)
open Ix.Kernel.Rules (Grade FireSem natBinOpNames)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## 6. Capture-Avoiding `zeta` + `annot_zeta`, `exprInstLevels`, `wmInstEnv`/`wmInst1`, `wmAbstract1`, & Spine Helpers -/

/-- Structural capture-avoiding `letE` elimination (`zeta`) on `Expr .anon`. -/
@[expose] def zeta : Expr .anon → Expr .anon
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i (zeta ty)
  | .sort u => .sort u
  | .const n us => .const n us
  | .lit l => .lit l
  | .app f a => .app (zeta f) (zeta a)
  | .lam ty b mb => .lam (zeta ty) (zeta b) mb
  | .forallE ty b mb => .forallE (zeta ty) (zeta b) mb
  | .letE _ v b _ => (zeta b).instantiate1Lift (zeta v) 0
  | .proj sn i e => .proj sn i (zeta e)

private theorem noLetE_liftLooseBVars (amount : Nat) :
    ∀ (e : Expr .anon) (c : Nat), NoLetE e → NoLetE (Expr.liftLooseBVars amount c e)
  | .bvar _, _, _ => by unfold Expr.liftLooseBVars; split <;> trivial
  | .fvar _ _, _, h => h
  | .sort _, _, _ => trivial
  | .const _ _, _, _ => trivial
  | .lit _, _, _ => trivial
  | .app f a, c, ⟨hf, ha⟩ => ⟨noLetE_liftLooseBVars amount f c hf, noLetE_liftLooseBVars amount a c ha⟩
  | .lam t b _, c, ⟨ht, hb⟩ => ⟨noLetE_liftLooseBVars amount t c ht, noLetE_liftLooseBVars amount b (c + 1) hb⟩
  | .forallE t b _, c, ⟨ht, hb⟩ => ⟨noLetE_liftLooseBVars amount t c ht, noLetE_liftLooseBVars amount b (c + 1) hb⟩
  | .letE _ _ _ _, _, h => False.elim h
  | .proj _ _ e, c, he => noLetE_liftLooseBVars amount e c he

private theorem noLetE_instantiate1Lift :
    ∀ (e v : Expr .anon) (d : Nat), NoLetE e → NoLetE v → NoLetE (e.instantiate1Lift v d)
  | .bvar i, v, d, _, hv => by
    unfold Expr.instantiate1Lift
    split
    · exact noLetE_liftLooseBVars d v 0 hv
    · split <;> trivial
  | .fvar _ _, _, _, h, _ => h
  | .sort _, _, _, _, _ => trivial
  | .const _ _, _, _, _, _ => trivial
  | .lit _, _, _, _, _ => trivial
  | .app f a, v, d, ⟨hf, ha⟩, hv =>
    ⟨noLetE_instantiate1Lift f v d hf hv, noLetE_instantiate1Lift a v d ha hv⟩
  | .lam t b _, v, d, ⟨ht, hb⟩, hv =>
    ⟨noLetE_instantiate1Lift t v d ht hv, noLetE_instantiate1Lift b v (d + 1) hb hv⟩
  | .forallE t b _, v, d, ⟨ht, hb⟩, hv =>
    ⟨noLetE_instantiate1Lift t v d ht hv, noLetE_instantiate1Lift b v (d + 1) hb hv⟩
  | .letE _ _ _ _, _, _, h, _ => False.elim h
  | .proj _ _ e, v, d, he, hv => noLetE_instantiate1Lift e v d he hv

theorem noLetE_zeta : ∀ e : Expr .anon, NoLetE (zeta e)
  | .bvar _ | .sort _ | .const _ _ | .lit _ => trivial
  | .fvar _ ty => noLetE_zeta ty
  | .app f a => ⟨noLetE_zeta f, noLetE_zeta a⟩
  | .lam ty b _ => ⟨noLetE_zeta ty, noLetE_zeta b⟩
  | .forallE ty b _ => ⟨noLetE_zeta ty, noLetE_zeta b⟩
  | .letE _ v b _ => noLetE_instantiate1Lift (zeta b) (zeta v) 0 (noLetE_zeta b) (noLetE_zeta v)
  | .proj _ _ e => noLetE_zeta e

theorem zeta_of_noLetE : ∀ {e : Expr .anon}, NoLetE e → zeta e = e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar _ ty, h => congrArg (Expr.fvar _) (zeta_of_noLetE h)
  | .app f a, ⟨hf, ha⟩ => by simp [zeta, zeta_of_noLetE hf, zeta_of_noLetE ha]
  | .lam ty b _, ⟨ht, hb⟩ => by simp [zeta, zeta_of_noLetE ht, zeta_of_noLetE hb]
  | .forallE ty b _, ⟨ht, hb⟩ => by simp [zeta, zeta_of_noLetE ht, zeta_of_noLetE hb]
  | .letE _ _ _ _, h => False.elim h
  | .proj _ _ e, he => congrArg (Expr.proj _ _) (zeta_of_noLetE (e := e) he)

theorem zeta_idemp (e : Expr .anon) : zeta (zeta e) = zeta e :=
  zeta_of_noLetE (noLetE_zeta e)

private theorem bvarBound_liftLooseBVars (amount : Nat) :
    ∀ (e : Expr .anon) (c : Nat),
      (Expr.liftLooseBVars amount c e).bvarBound ≤ max e.bvarBound c + amount
  | .bvar i, c => by
    by_cases h : i ≥ c <;> simp [Expr.liftLooseBVars, Expr.bvarBound, h] <;> omega
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by simp [Expr.liftLooseBVars, Expr.bvarBound]
  | .app f a, c => by
    have hf := bvarBound_liftLooseBVars amount f c
    have ha := bvarBound_liftLooseBVars amount a c
    simp only [Expr.liftLooseBVars, Expr.bvarBound] at hf ha ⊢; omega
  | .lam t b _, c => by
    have ht := bvarBound_liftLooseBVars amount t c
    have hb := bvarBound_liftLooseBVars amount b (c + 1)
    simp only [Expr.liftLooseBVars, Expr.bvarBound] at ht hb ⊢; omega
  | .forallE t b _, c => by
    have ht := bvarBound_liftLooseBVars amount t c
    have hb := bvarBound_liftLooseBVars amount b (c + 1)
    simp only [Expr.liftLooseBVars, Expr.bvarBound] at ht hb ⊢; omega
  | .letE t v b _, c => by
    have ht := bvarBound_liftLooseBVars amount t c
    have hv := bvarBound_liftLooseBVars amount v c
    have hb := bvarBound_liftLooseBVars amount b (c + 1)
    simp only [Expr.liftLooseBVars, Expr.bvarBound] at ht hv hb ⊢; omega
  | .proj _ _ e, c => bvarBound_liftLooseBVars amount e c

private theorem bvarBound_instantiate1Lift :
    ∀ (e v : Expr .anon) (d : Nat),
      (e.instantiate1Lift v d).bvarBound ≤ max (e.bvarBound - 1) (v.bvarBound + d)
  | .bvar i, v, d => by
    rw [Expr.instantiate1Lift]
    by_cases hid : i = d
    · simp only [hid, ↓reduceIte]
      have h := bvarBound_liftLooseBVars d v 0
      simp only [Expr.bvarBound] at h ⊢; omega
    · simp only [hid, ↓reduceIte]
      by_cases hgt : i > d
      · simp only [hgt, ↓reduceIte, Expr.bvarBound]; omega
      · simp only [hgt, ↓reduceIte, Expr.bvarBound]; omega
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => by
    simp [Expr.instantiate1Lift, Expr.bvarBound]
  | .app f a, v, d => by
    have hf := bvarBound_instantiate1Lift f v d
    have ha := bvarBound_instantiate1Lift a v d
    simp only [Expr.instantiate1Lift, Expr.bvarBound] at hf ha ⊢; omega
  | .lam t b _, v, d => by
    have ht := bvarBound_instantiate1Lift t v d
    have hb := bvarBound_instantiate1Lift b v (d + 1)
    simp only [Expr.instantiate1Lift, Expr.bvarBound] at ht hb ⊢; omega
  | .forallE t b _, v, d => by
    have ht := bvarBound_instantiate1Lift t v d
    have hb := bvarBound_instantiate1Lift b v (d + 1)
    simp only [Expr.instantiate1Lift, Expr.bvarBound] at ht hb ⊢; omega
  | .letE t v' b _, v, d => by
    have ht := bvarBound_instantiate1Lift t v d
    have hv := bvarBound_instantiate1Lift v' v d
    have hb := bvarBound_instantiate1Lift b v (d + 1)
    simp only [Expr.instantiate1Lift, Expr.bvarBound] at ht hv hb ⊢; omega
  | .proj _ _ e, v, d => bvarBound_instantiate1Lift e v d

theorem bvarBound_zeta : ∀ e : Expr .anon, (zeta e).bvarBound ≤ e.bvarBound
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => Nat.le_refl _
  | .app f a => by
    have hf := bvarBound_zeta f; have ha := bvarBound_zeta a
    simp only [zeta, Expr.bvarBound]; omega
  | .lam t b _ => by
    have ht := bvarBound_zeta t; have hb := bvarBound_zeta b
    simp only [zeta, Expr.bvarBound]; omega
  | .forallE t b _ => by
    have ht := bvarBound_zeta t; have hb := bvarBound_zeta b
    simp only [zeta, Expr.bvarBound]; omega
  | .letE _ v b _ => by
    have hv := bvarBound_zeta v; have hb := bvarBound_zeta b
    have h := bvarBound_instantiate1Lift (zeta b) (zeta v) 0
    simp only [zeta, Expr.bvarBound]; omega
  | .proj _ _ e => bvarBound_zeta e

theorem looseBVarsBounded_iff_bvarBound_le : ∀ (e : Expr .anon) (k : Nat),
    e.looseBVarsBounded k = true ↔ e.bvarBound ≤ k
  | .bvar i, k => by simp [Expr.looseBVarsBounded, Expr.bvarBound]; omega
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by
    simp [Expr.looseBVarsBounded, Expr.bvarBound]
  | .app f a, k => by
    simp [Expr.looseBVarsBounded, Expr.bvarBound, Nat.max_le, looseBVarsBounded_iff_bvarBound_le f k,
          looseBVarsBounded_iff_bvarBound_le a k]
  | .lam t b _, k => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, Expr.bvarBound, Nat.max_le,
               looseBVarsBounded_iff_bvarBound_le t k, looseBVarsBounded_iff_bvarBound_le b (k + 1)]
    omega
  | .forallE t b _, k => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, Expr.bvarBound, Nat.max_le,
               looseBVarsBounded_iff_bvarBound_le t k, looseBVarsBounded_iff_bvarBound_le b (k + 1)]
    omega
  | .letE t v b _, k => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, Expr.bvarBound, Nat.max_le,
               looseBVarsBounded_iff_bvarBound_le t k, looseBVarsBounded_iff_bvarBound_le v k,
               looseBVarsBounded_iff_bvarBound_le b (k + 1)]
    omega
  | .proj _ _ e, k => looseBVarsBounded_iff_bvarBound_le e k

theorem looseBVarsBounded_zeta {e : Expr .anon} {k : Nat} (h : e.looseBVarsBounded k = true) :
    (zeta e).looseBVarsBounded k = true :=
  (looseBVarsBounded_iff_bvarBound_le _ k).mpr
    (Nat.le_trans (bvarBound_zeta e) ((looseBVarsBounded_iff_bvarBound_le e k).mp h))

theorem instantiate1Lift_eq_instantiate1 {v : Expr .anon} (hv : v.bvarBound = 0) :
    ∀ (e : Expr .anon) (d : Nat), e.instantiate1Lift v d = e.instantiate1 v d
  | .bvar i, d => by
    unfold Expr.instantiate1Lift Expr.instantiate1
    by_cases hid : i = d
    · simp only [hid, ↓reduceIte]
      exact Expr.liftLooseBVars_of_bvarBound_le v d 0 (by omega)
    · simp only [hid, ↓reduceIte]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, d => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1Lift_eq_instantiate1 hv f d, instantiate1Lift_eq_instantiate1 hv a d]
  | .lam t b _, d => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1Lift_eq_instantiate1 hv t d, instantiate1Lift_eq_instantiate1 hv b (d + 1)]
  | .forallE t b _, d => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1Lift_eq_instantiate1 hv t d, instantiate1Lift_eq_instantiate1 hv b (d + 1)]
  | .letE t v' b _, d => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1Lift_eq_instantiate1 hv t d, instantiate1Lift_eq_instantiate1 hv v' d,
          instantiate1Lift_eq_instantiate1 hv b (d + 1)]
  | .proj _ _ e, d => by
    simp [Expr.instantiate1Lift, Expr.instantiate1, instantiate1Lift_eq_instantiate1 hv e d]

private theorem instantiate1_liftLooseBVars_closed {v : Expr .anon} (hv : v.bvarBound = 0) :
    ∀ (e : Expr .anon) (a c k : Nat),
      (Expr.liftLooseBVars a c e).instantiate1 v (k + a) =
        if c ≤ k then Expr.liftLooseBVars a c (e.instantiate1 v k)
        else (Expr.liftLooseBVars a c e).instantiate1 v (k + a)
  | .bvar i, a, c, k => by
    by_cases hck : c ≤ k
    · simp only [hck, ↓reduceIte]
      by_cases hic : i ≥ c
      · by_cases hik : i = k
        · subst hik
          simp only [Expr.liftLooseBVars, Expr.instantiate1, hic, ↓reduceIte]
          exact (Expr.liftLooseBVars_of_bvarBound_le v a c (by omega)).symm
        · have hne : ¬ (i + a = k + a) := by omega
          by_cases hgt : i > k
          · have hgt' : i + a > k + a := by omega
            simp only [Expr.liftLooseBVars, Expr.instantiate1, hic, hik, hne, hgt, hgt', ↓reduceIte,
                       show i - 1 ≥ c by omega, show i + a - 1 = i - 1 + a by omega]
          · have hng' : ¬ (i + a > k + a) := by omega
            simp only [Expr.liftLooseBVars, Expr.instantiate1, hic, hik, hne, hgt, hng', ↓reduceIte]
      · have h1 : ¬ (i = k + a) := by omega
        have h2 : ¬ (i > k + a) := by omega
        have h3 : ¬ (i = k) := by omega
        have h4 : ¬ (i > k) := by omega
        simp only [Expr.liftLooseBVars, Expr.instantiate1, hic, h1, h2, h3, h4, ↓reduceIte]
    · simp only [hck, ↓reduceIte]
  | .fvar _ _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => by
    split <;> rfl
  | .app f x, a, c, k => by
    by_cases hck : c ≤ k
    · have hf := instantiate1_liftLooseBVars_closed hv f a c k
      have hx := instantiate1_liftLooseBVars_closed hv x a c k
      simp only [hck, ↓reduceIte] at hf hx ⊢
      simp [Expr.liftLooseBVars, Expr.instantiate1, hf, hx]
    · simp only [hck, ↓reduceIte]
  | .lam t b _, a, c, k => by
    by_cases hck : c ≤ k
    · have ht := instantiate1_liftLooseBVars_closed hv t a c k
      have hb := instantiate1_liftLooseBVars_closed hv b a (c + 1) (k + 1)
      simp only [hck, show c + 1 ≤ k + 1 by omega, ↓reduceIte] at ht hb ⊢
      simp only [Expr.liftLooseBVars, Expr.instantiate1, ht, show k + a + 1 = k + 1 + a by omega, hb]
    · simp only [hck, ↓reduceIte]
  | .forallE t b _, a, c, k => by
    by_cases hck : c ≤ k
    · have ht := instantiate1_liftLooseBVars_closed hv t a c k
      have hb := instantiate1_liftLooseBVars_closed hv b a (c + 1) (k + 1)
      simp only [hck, show c + 1 ≤ k + 1 by omega, ↓reduceIte] at ht hb ⊢
      simp only [Expr.liftLooseBVars, Expr.instantiate1, ht, show k + a + 1 = k + 1 + a by omega, hb]
    · simp only [hck, ↓reduceIte]
  | .letE t v' b _, a, c, k => by
    by_cases hck : c ≤ k
    · have ht := instantiate1_liftLooseBVars_closed hv t a c k
      have hv' := instantiate1_liftLooseBVars_closed hv v' a c k
      have hb := instantiate1_liftLooseBVars_closed hv b a (c + 1) (k + 1)
      simp only [hck, show c + 1 ≤ k + 1 by omega, ↓reduceIte] at ht hv' hb ⊢
      simp only [Expr.liftLooseBVars, Expr.instantiate1, ht, hv', show k + a + 1 = k + 1 + a by omega, hb]
    · simp only [hck, ↓reduceIte]
  | .proj _ _ e, a, c, k => by
    by_cases hck : c ≤ k
    · have he := instantiate1_liftLooseBVars_closed hv e a c k
      simp only [hck, ↓reduceIte] at he ⊢
      simp [Expr.liftLooseBVars, Expr.instantiate1, he]
    · simp only [hck, ↓reduceIte]

private theorem instantiate1_instantiate1Lift_comm {v : Expr .anon} (hv : v.bvarBound = 0) :
    ∀ (b w : Expr .anon) (d k : Nat), d ≤ k →
      (b.instantiate1Lift w d).instantiate1 v k =
        (b.instantiate1 v (k + 1)).instantiate1Lift (w.instantiate1 v (k - d)) d
  | .bvar i, w, d, k, hdk => by
    by_cases hid : i = d
    · subst hid
      have hne : ¬ (i = k + 1) := by omega
      have hng : ¬ (i > k + 1) := by omega
      simp only [Expr.instantiate1Lift, Expr.instantiate1, hne, hng, ↓reduceIte]
      have h := instantiate1_liftLooseBVars_closed hv w i 0 (k - i)
      simp only [Nat.zero_le, ↓reduceIte, show k - i + i = k by omega] at h
      exact h
    · by_cases hgt : i > d
      · by_cases hik : i = k + 1
        · subst hik
          have heq : k + 1 - 1 = k := by omega
          simp only [Expr.instantiate1Lift, Expr.instantiate1, hid, hgt, heq, ↓reduceIte]
          exact (Expr.instantiate1Lift_of_bvarBound_le v (w.instantiate1 v (k - d)) d (by omega)).symm
        · by_cases hgtk : i > k + 1
          · simp only [Expr.instantiate1Lift, Expr.instantiate1, hid, hgt, hik, hgtk, ↓reduceIte,
              show ¬ (i - 1 = k) by omega, show i - 1 > k by omega,
              show ¬ (i - 1 = d) by omega, show i - 1 > d by omega]
          · simp only [Expr.instantiate1Lift, Expr.instantiate1, hid, hgt, hik, hgtk, ↓reduceIte,
              show ¬ (i - 1 = k) by omega, show ¬ (i - 1 > k) by omega]
      · have hne1 : ¬ (i = k + 1) := by omega
        have hng1 : ¬ (i > k + 1) := by omega
        have hne2 : ¬ (i = k) := by omega
        have hng2 : ¬ (i > k) := by omega
        simp only [Expr.instantiate1Lift, Expr.instantiate1, hid, hgt, hne1, hng1, hne2, hng2, ↓reduceIte]
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, w, d, k, hdk => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1_instantiate1Lift_comm hv f w d k hdk,
          instantiate1_instantiate1Lift_comm hv a w d k hdk]
  | .lam t b _, w, d, k, hdk => by
    have hb := instantiate1_instantiate1Lift_comm hv b w (d + 1) (k + 1) (by omega)
    rw [show k + 1 - (d + 1) = k - d by omega] at hb
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1_instantiate1Lift_comm hv t w d k hdk, hb]
  | .forallE t b _, w, d, k, hdk => by
    have hb := instantiate1_instantiate1Lift_comm hv b w (d + 1) (k + 1) (by omega)
    rw [show k + 1 - (d + 1) = k - d by omega] at hb
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1_instantiate1Lift_comm hv t w d k hdk, hb]
  | .letE t v' b _, w, d, k, hdk => by
    have hb := instantiate1_instantiate1Lift_comm hv b w (d + 1) (k + 1) (by omega)
    rw [show k + 1 - (d + 1) = k - d by omega] at hb
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1_instantiate1Lift_comm hv t w d k hdk,
          instantiate1_instantiate1Lift_comm hv v' w d k hdk, hb]
  | .proj _ _ e, w, d, k, hdk => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1_instantiate1Lift_comm hv e w d k hdk]

theorem zeta_instantiate1 {v : Expr .anon} (hv : v.bvarBound = 0) :
    ∀ (e : Expr .anon) (k : Nat),
      zeta (e.instantiate1 v k) = (zeta e).instantiate1 (zeta v) k
  | .bvar i, k => by
    by_cases h1 : i = k
    · simp [Expr.instantiate1, zeta, h1]
    · by_cases h2 : i > k <;> simp [Expr.instantiate1, zeta, h1, h2]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, k => by
    simp [zeta, Expr.instantiate1, zeta_instantiate1 hv f k, zeta_instantiate1 hv a k]
  | .lam t b _, k => by
    simp [zeta, Expr.instantiate1, zeta_instantiate1 hv t k, zeta_instantiate1 hv b (k + 1)]
  | .forallE t b _, k => by
    simp [zeta, Expr.instantiate1, zeta_instantiate1 hv t k, zeta_instantiate1 hv b (k + 1)]
  | .letE _ v' b _, k => by
    have hvz : (zeta v).bvarBound = 0 := Nat.eq_zero_of_le_zero (hv ▸ bvarBound_zeta v)
    simp only [zeta, Expr.instantiate1, zeta_instantiate1 hv v' k, zeta_instantiate1 hv b (k + 1)]
    have hcomm := instantiate1_instantiate1Lift_comm hvz (zeta b) (zeta v') 0 k (Nat.zero_le _)
    simp only [Nat.sub_zero] at hcomm
    exact hcomm.symm
  | .proj _ _ e, k => by
    simp [zeta, Expr.instantiate1, zeta_instantiate1 hv e k]

private theorem abstract1_liftLooseBVars (d : Nat) :
    ∀ (e : Expr .anon) (a c k : Nat), c ≤ k →
      (Expr.liftLooseBVars a c e).abstract1 d (k + a) =
        Expr.liftLooseBVars a c (e.abstract1 d k)
  | .bvar i, a, c, k, _ => by
    by_cases h : i ≥ c <;> simp [Expr.liftLooseBVars, Expr.abstract1, h]
  | .fvar idx ty, a, c, k, hck => by
    by_cases h : idx = d
    · simp only [Expr.liftLooseBVars, Expr.abstract1, h, ↓reduceIte, show k ≥ c by omega]
    · simp only [Expr.liftLooseBVars, Expr.abstract1, h, ↓reduceIte]
  | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f x, a, c, k, hck => by
    simp [Expr.liftLooseBVars, Expr.abstract1,
          abstract1_liftLooseBVars d f a c k hck, abstract1_liftLooseBVars d x a c k hck]
  | .lam t b _, a, c, k, hck => by
    simp only [Expr.liftLooseBVars, Expr.abstract1, abstract1_liftLooseBVars d t a c k hck,
               show k + a + 1 = k + 1 + a by omega, abstract1_liftLooseBVars d b a (c + 1) (k + 1) (by omega)]
  | .forallE t b _, a, c, k, hck => by
    simp only [Expr.liftLooseBVars, Expr.abstract1, abstract1_liftLooseBVars d t a c k hck,
               show k + a + 1 = k + 1 + a by omega, abstract1_liftLooseBVars d b a (c + 1) (k + 1) (by omega)]
  | .letE t v b _, a, c, k, hck => by
    simp only [Expr.liftLooseBVars, Expr.abstract1, abstract1_liftLooseBVars d t a c k hck,
               abstract1_liftLooseBVars d v a c k hck,
               show k + a + 1 = k + 1 + a by omega, abstract1_liftLooseBVars d b a (c + 1) (k + 1) (by omega)]
  | .proj _ _ e, a, c, k, hck => by
    simp [Expr.liftLooseBVars, Expr.abstract1, abstract1_liftLooseBVars d e a c k hck]

private theorem abstract1_instantiate1Lift (x : Nat) :
    ∀ (b w : Expr .anon) (d k : Nat), d ≤ k →
      (b.instantiate1Lift w d).abstract1 x k =
        (b.abstract1 x (k + 1)).instantiate1Lift (w.abstract1 x (k - d)) d
  | .bvar i, w, d, k, hdk => by
    by_cases hid : i = d
    · subst hid
      simp only [Expr.instantiate1Lift, Expr.abstract1, ↓reduceIte]
      have h := abstract1_liftLooseBVars x w i 0 (k - i) (Nat.zero_le _)
      simp only [show k - i + i = k by omega] at h
      exact h
    · by_cases hgt : i > d
      · simp only [Expr.instantiate1Lift, Expr.abstract1, hid, hgt, ↓reduceIte]
      · simp only [Expr.instantiate1Lift, Expr.abstract1, hid, hgt, ↓reduceIte]
  | .fvar idx ty, w, d, k, hdk => by
    by_cases h : idx = x
    · simp only [Expr.instantiate1Lift, Expr.abstract1, h, ↓reduceIte, show ¬ (k + 1 = d) by omega,
                 show k + 1 > d by omega, show k + 1 - 1 = k by omega]
    · simp only [Expr.instantiate1Lift, Expr.abstract1, h, ↓reduceIte]
  | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, w, d, k, hdk => by
    simp [Expr.instantiate1Lift, Expr.abstract1,
          abstract1_instantiate1Lift x f w d k hdk, abstract1_instantiate1Lift x a w d k hdk]
  | .lam t b _, w, d, k, hdk => by
    have hb := abstract1_instantiate1Lift x b w (d + 1) (k + 1) (by omega)
    rw [show k + 1 - (d + 1) = k - d by omega] at hb
    simp [Expr.instantiate1Lift, Expr.abstract1, abstract1_instantiate1Lift x t w d k hdk, hb]
  | .forallE t b _, w, d, k, hdk => by
    have hb := abstract1_instantiate1Lift x b w (d + 1) (k + 1) (by omega)
    rw [show k + 1 - (d + 1) = k - d by omega] at hb
    simp [Expr.instantiate1Lift, Expr.abstract1, abstract1_instantiate1Lift x t w d k hdk, hb]
  | .letE t v b _, w, d, k, hdk => by
    have hb := abstract1_instantiate1Lift x b w (d + 1) (k + 1) (by omega)
    rw [show k + 1 - (d + 1) = k - d by omega] at hb
    simp [Expr.instantiate1Lift, Expr.abstract1,
          abstract1_instantiate1Lift x t w d k hdk, abstract1_instantiate1Lift x v w d k hdk, hb]
  | .proj _ _ e, w, d, k, hdk => by
    simp [Expr.instantiate1Lift, Expr.abstract1, abstract1_instantiate1Lift x e w d k hdk]

theorem zeta_abstract1 (d : Nat) :
    ∀ (e : Expr .anon) (k : Nat), zeta (e.abstract1 d k) = (zeta e).abstract1 d k
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar idx ty, k => by
    by_cases h : idx = d <;> simp [Expr.abstract1, zeta, h]
  | .app f a, k => by simp [zeta, Expr.abstract1, zeta_abstract1 d f k, zeta_abstract1 d a k]
  | .lam t b _, k => by simp [zeta, Expr.abstract1, zeta_abstract1 d t k, zeta_abstract1 d b (k + 1)]
  | .forallE t b _, k => by simp [zeta, Expr.abstract1, zeta_abstract1 d t k, zeta_abstract1 d b (k + 1)]
  | .letE _ v b _, k => by
    simp only [zeta, Expr.abstract1, zeta_abstract1 d v k, zeta_abstract1 d b (k + 1)]
    have h := abstract1_instantiate1Lift d (zeta b) (zeta v) 0 k (Nat.zero_le _)
    simp only [Nat.sub_zero] at h; exact h.symm
  | .proj _ _ e, k => by simp [zeta, Expr.abstract1, zeta_abstract1 d e k]

private theorem wscoped_liftLooseBVars (d amount : Nat) :
    ∀ (e : Expr .anon) (c : Nat), Expr.WScoped d e → Expr.WScoped d (Expr.liftLooseBVars amount c e)
  | .bvar i, c, _ => by by_cases h : i ≥ c <;> simp [Expr.liftLooseBVars, Expr.WScoped, h]
  | .fvar _ _, _, h => h
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => by simp [Expr.liftLooseBVars, Expr.WScoped]
  | .app f a, c, h => by
    simp only [Expr.liftLooseBVars, Expr.WScoped] at h ⊢
    exact ⟨wscoped_liftLooseBVars d amount f c h.1, wscoped_liftLooseBVars d amount a c h.2⟩
  | .lam t b _, c, h => by
    simp only [Expr.liftLooseBVars, Expr.WScoped] at h ⊢
    exact ⟨wscoped_liftLooseBVars d amount t c h.1, wscoped_liftLooseBVars d amount b (c + 1) h.2⟩
  | .forallE t b _, c, h => by
    simp only [Expr.liftLooseBVars, Expr.WScoped] at h ⊢
    exact ⟨wscoped_liftLooseBVars d amount t c h.1, wscoped_liftLooseBVars d amount b (c + 1) h.2⟩
  | .letE t v b _, c, h => by
    simp only [Expr.liftLooseBVars, Expr.WScoped] at h ⊢
    exact ⟨wscoped_liftLooseBVars d amount t c h.1, wscoped_liftLooseBVars d amount v c h.2.1,
           wscoped_liftLooseBVars d amount b (c + 1) h.2.2⟩
  | .proj _ _ e, c, he => by
    simp only [Expr.liftLooseBVars, Expr.WScoped] at he ⊢
    exact wscoped_liftLooseBVars d amount e c he

private theorem wscoped_instantiate1Lift (d : Nat) :
    ∀ (e v : Expr .anon) (k : Nat), Expr.WScoped d e → Expr.WScoped d v →
      Expr.WScoped d (e.instantiate1Lift v k)
  | .bvar i, v, k, _, hv => by
    by_cases h1 : i = k
    · simp only [Expr.instantiate1Lift, h1, ↓reduceIte]
      exact wscoped_liftLooseBVars d k v 0 hv
    · by_cases h2 : i > k <;> simp [Expr.instantiate1Lift, Expr.WScoped, h1, h2]
  | .fvar _ _, _, _, h, _ => h
  | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => by
    simp [Expr.instantiate1Lift, Expr.WScoped]
  | .app f a, v, k, h, hv => by
    simp only [Expr.instantiate1Lift, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1Lift d f v k h.1 hv, wscoped_instantiate1Lift d a v k h.2 hv⟩
  | .lam t b _, v, k, h, hv => by
    simp only [Expr.instantiate1Lift, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1Lift d t v k h.1 hv, wscoped_instantiate1Lift d b v (k + 1) h.2 hv⟩
  | .forallE t b _, v, k, h, hv => by
    simp only [Expr.instantiate1Lift, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1Lift d t v k h.1 hv, wscoped_instantiate1Lift d b v (k + 1) h.2 hv⟩
  | .letE t v' b _, v, k, h, hv => by
    simp only [Expr.instantiate1Lift, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1Lift d t v k h.1 hv, wscoped_instantiate1Lift d v' v k h.2.1 hv,
           wscoped_instantiate1Lift d b v (k + 1) h.2.2 hv⟩
  | .proj _ _ e, v, k, he, hv => by
    simp only [Expr.instantiate1Lift, Expr.WScoped] at he ⊢
    exact wscoped_instantiate1Lift d e v k he hv

theorem wscoped_zeta {d : Nat} : ∀ {e : Expr .anon}, Expr.WScoped d e → Expr.WScoped d (zeta e)
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by simp [zeta, Expr.WScoped]
  | .fvar _ ty, h => by
    simp only [zeta, Expr.WScoped] at h ⊢; exact ⟨h.1, wscoped_zeta (e := ty) h.2⟩
  | .app f a, h => by
    simp only [zeta, Expr.WScoped] at h ⊢; exact ⟨wscoped_zeta (e := f) h.1, wscoped_zeta (e := a) h.2⟩
  | .lam t b _, h => by
    simp only [zeta, Expr.WScoped] at h ⊢; exact ⟨wscoped_zeta (e := t) h.1, wscoped_zeta (e := b) h.2⟩
  | .forallE t b _, h => by
    simp only [zeta, Expr.WScoped] at h ⊢; exact ⟨wscoped_zeta (e := t) h.1, wscoped_zeta (e := b) h.2⟩
  | .letE _ v b _, h => by
    simp only [zeta, Expr.WScoped] at h ⊢
    exact wscoped_instantiate1Lift d _ _ 0 (wscoped_zeta (e := b) h.2.2) (wscoped_zeta (e := v) h.2.1)
  | .proj _ _ e, he => by
    simp only [zeta, Expr.WScoped] at he ⊢; exact wscoped_zeta (e := e) he

private theorem abstract1_instantiate1_fresh {d : Nat} {ty : Expr .anon} :
    ∀ (e : Expr .anon) (k : Nat), Expr.WScoped d e → e.looseBVarsBounded (k + 1) = true →
      (e.instantiate1 (.fvar d ty) k).abstract1 d k = e
  | .bvar i, k, _, hbd => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hbd
    by_cases hik : i = k
    · subst hik; simp [Expr.instantiate1, Expr.abstract1]
    · have hng : ¬ (i > k) := by omega
      simp [Expr.instantiate1, Expr.abstract1, hik, hng]
  | .fvar idx _, k, hws, _ => by
    simp only [Expr.WScoped] at hws
    simp [Expr.instantiate1, Expr.abstract1, show idx ≠ d by omega]
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, k, hws, hbd => by
    simp only [Expr.WScoped, Expr.looseBVarsBounded, Bool.and_eq_true] at hws hbd
    simp [Expr.instantiate1, Expr.abstract1,
          abstract1_instantiate1_fresh f k hws.1 hbd.1, abstract1_instantiate1_fresh a k hws.2 hbd.2]
  | .lam t b _, k, hws, hbd => by
    simp only [Expr.WScoped, Expr.looseBVarsBounded, Bool.and_eq_true] at hws hbd
    simp [Expr.instantiate1, Expr.abstract1,
          abstract1_instantiate1_fresh t k hws.1 hbd.1, abstract1_instantiate1_fresh b (k + 1) hws.2 hbd.2]
  | .forallE t b _, k, hws, hbd => by
    simp only [Expr.WScoped, Expr.looseBVarsBounded, Bool.and_eq_true] at hws hbd
    simp [Expr.instantiate1, Expr.abstract1,
          abstract1_instantiate1_fresh t k hws.1 hbd.1, abstract1_instantiate1_fresh b (k + 1) hws.2 hbd.2]
  | .letE t v b _, k, hws, hbd => by
    simp only [Expr.WScoped, Expr.looseBVarsBounded, Bool.and_eq_true] at hws hbd
    simp [Expr.instantiate1, Expr.abstract1,
          abstract1_instantiate1_fresh t k hws.1 hbd.1.1,
          abstract1_instantiate1_fresh v k hws.2.1 hbd.1.2,
          abstract1_instantiate1_fresh b (k + 1) hws.2.2 hbd.2]
  | .proj _ _ e, k, hws, hbd => by
    simp only [Expr.WScoped, Expr.looseBVarsBounded] at hws hbd
    simp [Expr.instantiate1, Expr.abstract1, abstract1_instantiate1_fresh e k hws hbd]

private def letCount : Expr .anon → Nat
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => 0
  | .app f a => letCount f + letCount a
  | .lam ty b _ | .forallE ty b _ => letCount ty + letCount b
  | .letE ty v b _ => letCount ty + letCount v + letCount b + 1
  | .proj _ _ e => letCount e

private theorem letCount_eq_zero_of_noLetE : ∀ {e : Expr .anon}, NoLetE e → letCount e = 0
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, ⟨hf, ha⟩ => by simp [letCount, letCount_eq_zero_of_noLetE (e := f) hf, letCount_eq_zero_of_noLetE (e := a) ha]
  | .lam t b _, ⟨ht, hb⟩ => by simp [letCount, letCount_eq_zero_of_noLetE (e := t) ht, letCount_eq_zero_of_noLetE (e := b) hb]
  | .forallE t b _, ⟨ht, hb⟩ => by simp [letCount, letCount_eq_zero_of_noLetE (e := t) ht, letCount_eq_zero_of_noLetE (e := b) hb]
  | .letE _ _ _ _, h => False.elim h
  | .proj _ _ e, he => letCount_eq_zero_of_noLetE (e := e) he

private theorem letCount_instantiate1_noLetE {v : Expr .anon} (hv : NoLetE v) :
    ∀ (e : Expr .anon) (k : Nat), letCount (e.instantiate1 v k) = letCount e
  | .bvar i, k => by
    by_cases h1 : i = k
    · simp only [Expr.instantiate1, h1, ↓reduceIte]; exact letCount_eq_zero_of_noLetE hv
    · by_cases h2 : i > k <;> simp [Expr.instantiate1, letCount, h1, h2]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, k => by
    simp [Expr.instantiate1, letCount,
          letCount_instantiate1_noLetE hv f k, letCount_instantiate1_noLetE hv a k]
  | .lam t b _, k => by
    simp [Expr.instantiate1, letCount,
          letCount_instantiate1_noLetE hv t k, letCount_instantiate1_noLetE hv b (k + 1)]
  | .forallE t b _, k => by
    simp [Expr.instantiate1, letCount,
          letCount_instantiate1_noLetE hv t k, letCount_instantiate1_noLetE hv b (k + 1)]
  | .letE t v' b _, k => by
    simp [Expr.instantiate1, letCount,
          letCount_instantiate1_noLetE hv t k, letCount_instantiate1_noLetE hv v' k,
          letCount_instantiate1_noLetE hv b (k + 1)]
  | .proj _ _ e, k => letCount_instantiate1_noLetE hv e k

private theorem wscoped_mono {d d' : Nat} (hle : d ≤ d') :
    ∀ {e : Expr .anon}, Expr.WScoped d e → Expr.WScoped d' e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by simp [Expr.WScoped]
  | .fvar _ ty, h => by
    simp only [Expr.WScoped] at h ⊢; exact ⟨by omega, h.2⟩
  | .app f a, h => by
    simp only [Expr.WScoped] at h ⊢; exact ⟨wscoped_mono hle (e := f) h.1, wscoped_mono hle (e := a) h.2⟩
  | .lam t b _, h => by
    simp only [Expr.WScoped] at h ⊢; exact ⟨wscoped_mono hle (e := t) h.1, wscoped_mono hle (e := b) h.2⟩
  | .forallE t b _, h => by
    simp only [Expr.WScoped] at h ⊢; exact ⟨wscoped_mono hle (e := t) h.1, wscoped_mono hle (e := b) h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.WScoped] at h ⊢
    exact ⟨wscoped_mono hle (e := t) h.1, wscoped_mono hle (e := v) h.2.1, wscoped_mono hle (e := b) h.2.2⟩
  | .proj _ _ e, h => by
    simp only [Expr.WScoped] at h ⊢; exact wscoped_mono hle (e := e) h

private theorem wscoped_instantiate1_gen {d : Nat} {v : Expr .anon} (hv : Expr.WScoped d v) :
    ∀ {e : Expr .anon} (k : Nat), Expr.WScoped d e → Expr.WScoped d (e.instantiate1 v k)
  | .bvar i, k, _ => by
    by_cases h1 : i = k
    · simp only [Expr.instantiate1, h1, ↓reduceIte]; exact hv
    · by_cases h2 : i > k <;> simp [Expr.instantiate1, Expr.WScoped, h1, h2]
  | .fvar _ _, _, h => h
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => by simp [Expr.instantiate1, Expr.WScoped]
  | .app f a, k, h => by
    simp only [Expr.instantiate1, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1_gen hv k (e := f) h.1, wscoped_instantiate1_gen hv k (e := a) h.2⟩
  | .lam t b _, k, h => by
    simp only [Expr.instantiate1, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1_gen hv k (e := t) h.1, wscoped_instantiate1_gen hv (k + 1) (e := b) h.2⟩
  | .forallE t b _, k, h => by
    simp only [Expr.instantiate1, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1_gen hv k (e := t) h.1, wscoped_instantiate1_gen hv (k + 1) (e := b) h.2⟩
  | .letE t v' b _, k, h => by
    simp only [Expr.instantiate1, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1_gen hv k (e := t) h.1, wscoped_instantiate1_gen hv k (e := v') h.2.1,
           wscoped_instantiate1_gen hv (k + 1) (e := b) h.2.2⟩
  | .proj _ _ e, k, h => by
    simp only [Expr.instantiate1, Expr.WScoped] at h ⊢
    exact wscoped_instantiate1_gen hv k (e := e) h

private theorem looseBVarsBounded_instantiate1_closed {v : Expr .anon} (hv : v.bvarBound = 0) :
    ∀ {e : Expr .anon} (k : Nat), e.looseBVarsBounded (k + 1) = true →
      (e.instantiate1 v k).looseBVarsBounded k = true := by
  intro e k hb
  rw [looseBVarsBounded_iff_bvarBound_le] at hb ⊢
  rw [← instantiate1Lift_eq_instantiate1 hv e k]
  have h := bvarBound_instantiate1Lift e v k
  omega

private def FvarTysNoLetE : Expr .anon → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar _ ty => NoLetE ty
  | .app f a => FvarTysNoLetE f ∧ FvarTysNoLetE a
  | .lam ty b _ | .forallE ty b _ => FvarTysNoLetE ty ∧ FvarTysNoLetE b
  | .letE ty v b _ => FvarTysNoLetE ty ∧ FvarTysNoLetE v ∧ FvarTysNoLetE b
  | .proj _ _ e => FvarTysNoLetE e

private theorem fvarTysNoLetE_of_noLetE : ∀ {e : Expr .anon}, NoLetE e → FvarTysNoLetE e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ _, h => h
  | .app f a, ⟨h1, h2⟩ => ⟨fvarTysNoLetE_of_noLetE (e := f) h1, fvarTysNoLetE_of_noLetE (e := a) h2⟩
  | .lam t b _, ⟨h1, h2⟩ => ⟨fvarTysNoLetE_of_noLetE (e := t) h1, fvarTysNoLetE_of_noLetE (e := b) h2⟩
  | .forallE t b _, ⟨h1, h2⟩ => ⟨fvarTysNoLetE_of_noLetE (e := t) h1, fvarTysNoLetE_of_noLetE (e := b) h2⟩
  | .letE _ _ _ _, h => False.elim h
  | .proj _ _ e, h => fvarTysNoLetE_of_noLetE (e := e) h

private theorem fvarTysNoLetE_of_wscoped0 : ∀ {e : Expr .anon}, Expr.WScoped 0 e → FvarTysNoLetE e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ _, h => by simp only [Expr.WScoped] at h; exact absurd h.1 (Nat.not_lt_zero _)
  | .app f a, h => by
    simp only [Expr.WScoped] at h
    exact ⟨fvarTysNoLetE_of_wscoped0 (e := f) h.1, fvarTysNoLetE_of_wscoped0 (e := a) h.2⟩
  | .lam t b _, h => by
    simp only [Expr.WScoped] at h
    exact ⟨fvarTysNoLetE_of_wscoped0 (e := t) h.1, fvarTysNoLetE_of_wscoped0 (e := b) h.2⟩
  | .forallE t b _, h => by
    simp only [Expr.WScoped] at h
    exact ⟨fvarTysNoLetE_of_wscoped0 (e := t) h.1, fvarTysNoLetE_of_wscoped0 (e := b) h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.WScoped] at h
    exact ⟨fvarTysNoLetE_of_wscoped0 (e := t) h.1, fvarTysNoLetE_of_wscoped0 (e := v) h.2.1,
           fvarTysNoLetE_of_wscoped0 (e := b) h.2.2⟩
  | .proj _ _ e, h => by simp only [Expr.WScoped] at h; exact fvarTysNoLetE_of_wscoped0 (e := e) h

private theorem fvarTysNoLetE_instantiate1 {v : Expr .anon} (hv : FvarTysNoLetE v) :
    ∀ {e : Expr .anon} (k : Nat), FvarTysNoLetE e → FvarTysNoLetE (e.instantiate1 v k)
  | .bvar i, k, _ => by
    by_cases h1 : i = k
    · simp only [Expr.instantiate1, h1, ↓reduceIte]; exact hv
    · by_cases h2 : i > k <;> simp [Expr.instantiate1, FvarTysNoLetE, h1, h2]
  | .fvar _ _, _, h => h
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => trivial
  | .app f a, k, ⟨h1, h2⟩ => ⟨fvarTysNoLetE_instantiate1 hv k (e := f) h1, fvarTysNoLetE_instantiate1 hv k (e := a) h2⟩
  | .lam t b _, k, ⟨h1, h2⟩ => ⟨fvarTysNoLetE_instantiate1 hv k (e := t) h1, fvarTysNoLetE_instantiate1 hv (k + 1) (e := b) h2⟩
  | .forallE t b _, k, ⟨h1, h2⟩ => ⟨fvarTysNoLetE_instantiate1 hv k (e := t) h1, fvarTysNoLetE_instantiate1 hv (k + 1) (e := b) h2⟩
  | .letE t v' b _, k, ⟨h1, h2, h3⟩ =>
    ⟨fvarTysNoLetE_instantiate1 hv k (e := t) h1, fvarTysNoLetE_instantiate1 hv k (e := v') h2,
     fvarTysNoLetE_instantiate1 hv (k + 1) (e := b) h3⟩
  | .proj _ _ e, k, h => fvarTysNoLetE_instantiate1 hv k (e := e) h

private theorem annot_zeta_aux :
    ∀ (lc sz : Nat) (e : Expr .anon) (d : Nat),
      letCount e ≤ lc → e.sizeB ≤ sz →
      Expr.WScoped d e → FvarTysNoLetE e → e.looseBVarsBounded 0 = true →
      Ix.Kernel.Rules.Annot d e (zeta e) := by
  intro lc
  induction lc with
  | zero =>
    intro sz
    induction sz with
    | zero => intro e _ _ hsz _ _ _; cases e <;> simp [Expr.sizeB] at hsz
    | succ sz ihsz =>
      intro e d hlc hsz hws hfv hbd
      cases e with
      | bvar _ => exact .bvar
      | fvar idx ty =>
        simp only [Expr.WScoped, FvarTysNoLetE] at hws hfv
        rw [zeta, zeta_of_noLetE hfv]
        exact .fvar hws.1
      | sort _ => exact .sort
      | const _ _ => exact .const
      | lit _ => exact .lit
      | app f a =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded, Bool.and_eq_true] at hlc hsz hws hfv hbd
        exact .app (ihsz f d (by omega) (by omega) hws.1 hfv.1 hbd.1)
                   (ihsz a d (by omega) (by omega) hws.2 hfv.2 hbd.2)
      | forallE ty b mb =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded, Bool.and_eq_true] at hlc hsz hws hfv hbd
        have hty := ihsz ty d (by omega) (by omega) hws.1 hfv.1 hbd.1
        have hfvWS : Expr.WScoped (d + 1) (.fvar d (zeta ty)) := by
          simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, wscoped_zeta hws.1⟩
        have hopenLC : letCount (b.instantiate1 (.fvar d (zeta ty)) 0) ≤ 0 := by
          rw [letCount_instantiate1_noLetE (v := .fvar d (zeta ty)) (noLetE_zeta ty)]; omega
        have hopenSZ : (b.instantiate1 (.fvar d (zeta ty)) 0).sizeB ≤ sz := by
          rw [Expr.sizeB_instantiate1 _ rfl]; omega
        have hopenWS : Expr.WScoped (d + 1) (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          wscoped_instantiate1_gen hfvWS 0 (wscoped_mono (Nat.le_succ d) hws.2)
        have hopenFV : FvarTysNoLetE (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          fvarTysNoLetE_instantiate1 (v := .fvar d (zeta ty)) (noLetE_zeta ty) 0 hfv.2
        have hopenBD : (b.instantiate1 (.fvar d (zeta ty)) 0).looseBVarsBounded 0 = true :=
          looseBVarsBounded_instantiate1_closed rfl 0 hbd.2
        have hb := ihsz _ (d + 1) hopenLC hopenSZ hopenWS hopenFV hopenBD
        have hzb : zeta (b.instantiate1 (.fvar d (zeta ty)) 0) = (zeta b).instantiate1 (.fvar d (zeta ty)) 0 := by
          rw [zeta_instantiate1 rfl, zeta, zeta_idemp]
        rw [hzb] at hb
        have habs : ((zeta b).instantiate1 (.fvar d (zeta ty)) 0).abstract1 d 0 = zeta b :=
          abstract1_instantiate1_fresh (zeta b) 0 (wscoped_zeta hws.2) (looseBVarsBounded_zeta hbd.2)
        have hfin := Ix.Kernel.Rules.Annot.forallE (mb := mb) (pw := mb.pw) hty hb
        simpa [zeta, habs] using hfin
      | lam ty b mb =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded, Bool.and_eq_true] at hlc hsz hws hfv hbd
        have hty := ihsz ty d (by omega) (by omega) hws.1 hfv.1 hbd.1
        have hfvWS : Expr.WScoped (d + 1) (.fvar d (zeta ty)) := by
          simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, wscoped_zeta hws.1⟩
        have hopenLC : letCount (b.instantiate1 (.fvar d (zeta ty)) 0) ≤ 0 := by
          rw [letCount_instantiate1_noLetE (v := .fvar d (zeta ty)) (noLetE_zeta ty)]; omega
        have hopenSZ : (b.instantiate1 (.fvar d (zeta ty)) 0).sizeB ≤ sz := by
          rw [Expr.sizeB_instantiate1 _ rfl]; omega
        have hopenWS : Expr.WScoped (d + 1) (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          wscoped_instantiate1_gen hfvWS 0 (wscoped_mono (Nat.le_succ d) hws.2)
        have hopenFV : FvarTysNoLetE (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          fvarTysNoLetE_instantiate1 (v := .fvar d (zeta ty)) (noLetE_zeta ty) 0 hfv.2
        have hopenBD : (b.instantiate1 (.fvar d (zeta ty)) 0).looseBVarsBounded 0 = true :=
          looseBVarsBounded_instantiate1_closed rfl 0 hbd.2
        have hb := ihsz _ (d + 1) hopenLC hopenSZ hopenWS hopenFV hopenBD
        have hzb : zeta (b.instantiate1 (.fvar d (zeta ty)) 0) = (zeta b).instantiate1 (.fvar d (zeta ty)) 0 := by
          rw [zeta_instantiate1 rfl, zeta, zeta_idemp]
        rw [hzb] at hb
        have habs : ((zeta b).instantiate1 (.fvar d (zeta ty)) 0).abstract1 d 0 = zeta b :=
          abstract1_instantiate1_fresh (zeta b) 0 (wscoped_zeta hws.2) (looseBVarsBounded_zeta hbd.2)
        have hfin := Ix.Kernel.Rules.Annot.lam (mb := mb) (pw := mb.pw) hty hb
        simpa [zeta, habs] using hfin
      | letE _ _ _ _ => simp [letCount] at hlc
      | proj _ _ sub =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded] at hlc hsz hws hfv hbd
        exact .proj (ihsz sub d hlc (by omega) hws hfv hbd)
  | succ lc ihlc =>
    intro sz
    induction sz with
    | zero => intro e _ _ hsz _ _ _; cases e <;> simp [Expr.sizeB] at hsz
    | succ sz ihsz =>
      intro e d hlc hsz hws hfv hbd
      cases e with
      | bvar _ => exact .bvar
      | fvar idx ty =>
        simp only [Expr.WScoped, FvarTysNoLetE] at hws hfv
        rw [zeta, zeta_of_noLetE hfv]
        exact .fvar hws.1
      | sort _ => exact .sort
      | const _ _ => exact .const
      | lit _ => exact .lit
      | app f a =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded, Bool.and_eq_true] at hlc hsz hws hfv hbd
        exact .app (ihsz f d (by omega) (by omega) hws.1 hfv.1 hbd.1)
                   (ihsz a d (by omega) (by omega) hws.2 hfv.2 hbd.2)
      | forallE ty b mb =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded, Bool.and_eq_true] at hlc hsz hws hfv hbd
        have hty := ihsz ty d (by omega) (by omega) hws.1 hfv.1 hbd.1
        have hfvWS : Expr.WScoped (d + 1) (.fvar d (zeta ty)) := by
          simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, wscoped_zeta hws.1⟩
        have hopenLC : letCount (b.instantiate1 (.fvar d (zeta ty)) 0) ≤ lc + 1 := by
          rw [letCount_instantiate1_noLetE (v := .fvar d (zeta ty)) (noLetE_zeta ty)]; omega
        have hopenSZ : (b.instantiate1 (.fvar d (zeta ty)) 0).sizeB ≤ sz := by
          rw [Expr.sizeB_instantiate1 _ rfl]; omega
        have hopenWS : Expr.WScoped (d + 1) (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          wscoped_instantiate1_gen hfvWS 0 (wscoped_mono (Nat.le_succ d) hws.2)
        have hopenFV : FvarTysNoLetE (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          fvarTysNoLetE_instantiate1 (v := .fvar d (zeta ty)) (noLetE_zeta ty) 0 hfv.2
        have hopenBD : (b.instantiate1 (.fvar d (zeta ty)) 0).looseBVarsBounded 0 = true :=
          looseBVarsBounded_instantiate1_closed rfl 0 hbd.2
        have hb := ihsz _ (d + 1) hopenLC hopenSZ hopenWS hopenFV hopenBD
        have hzb : zeta (b.instantiate1 (.fvar d (zeta ty)) 0) = (zeta b).instantiate1 (.fvar d (zeta ty)) 0 := by
          rw [zeta_instantiate1 rfl, zeta, zeta_idemp]
        rw [hzb] at hb
        have habs : ((zeta b).instantiate1 (.fvar d (zeta ty)) 0).abstract1 d 0 = zeta b :=
          abstract1_instantiate1_fresh (zeta b) 0 (wscoped_zeta hws.2) (looseBVarsBounded_zeta hbd.2)
        have hfin := Ix.Kernel.Rules.Annot.forallE (mb := mb) (pw := mb.pw) hty hb
        simpa [zeta, habs] using hfin
      | lam ty b mb =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded, Bool.and_eq_true] at hlc hsz hws hfv hbd
        have hty := ihsz ty d (by omega) (by omega) hws.1 hfv.1 hbd.1
        have hfvWS : Expr.WScoped (d + 1) (.fvar d (zeta ty)) := by
          simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, wscoped_zeta hws.1⟩
        have hopenLC : letCount (b.instantiate1 (.fvar d (zeta ty)) 0) ≤ lc + 1 := by
          rw [letCount_instantiate1_noLetE (v := .fvar d (zeta ty)) (noLetE_zeta ty)]; omega
        have hopenSZ : (b.instantiate1 (.fvar d (zeta ty)) 0).sizeB ≤ sz := by
          rw [Expr.sizeB_instantiate1 _ rfl]; omega
        have hopenWS : Expr.WScoped (d + 1) (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          wscoped_instantiate1_gen hfvWS 0 (wscoped_mono (Nat.le_succ d) hws.2)
        have hopenFV : FvarTysNoLetE (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          fvarTysNoLetE_instantiate1 (v := .fvar d (zeta ty)) (noLetE_zeta ty) 0 hfv.2
        have hopenBD : (b.instantiate1 (.fvar d (zeta ty)) 0).looseBVarsBounded 0 = true :=
          looseBVarsBounded_instantiate1_closed rfl 0 hbd.2
        have hb := ihsz _ (d + 1) hopenLC hopenSZ hopenWS hopenFV hopenBD
        have hzb : zeta (b.instantiate1 (.fvar d (zeta ty)) 0) = (zeta b).instantiate1 (.fvar d (zeta ty)) 0 := by
          rw [zeta_instantiate1 rfl, zeta, zeta_idemp]
        rw [hzb] at hb
        have habs : ((zeta b).instantiate1 (.fvar d (zeta ty)) 0).abstract1 d 0 = zeta b :=
          abstract1_instantiate1_fresh (zeta b) 0 (wscoped_zeta hws.2) (looseBVarsBounded_zeta hbd.2)
        have hfin := Ix.Kernel.Rules.Annot.lam (mb := mb) (pw := mb.pw) hty hb
        simpa [zeta, habs] using hfin
      | letE ty v b lm =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded, Bool.and_eq_true] at hlc hsz hws hfv hbd
        have hv := ihsz v d (by omega) (by omega) hws.2.1 hfv.2.1 hbd.1.2
        have hvCl : (zeta v).bvarBound = 0 :=
          Nat.eq_zero_of_le_zero (Nat.le_trans (bvarBound_zeta v) ((looseBVarsBounded_iff_bvarBound_le v 0).mp hbd.1.2))
        have hsubLC : letCount (b.instantiate1 (zeta v) 0) ≤ lc := by
          rw [letCount_instantiate1_noLetE (noLetE_zeta v)]; omega
        have hsubWS : Expr.WScoped d (b.instantiate1 (zeta v) 0) :=
          wscoped_instantiate1_gen (wscoped_zeta hws.2.1) 0 hws.2.2
        have hsubFV : FvarTysNoLetE (b.instantiate1 (zeta v) 0) :=
          fvarTysNoLetE_instantiate1 (fvarTysNoLetE_of_noLetE (noLetE_zeta v)) 0 hfv.2.2
        have hsubBD : (b.instantiate1 (zeta v) 0).looseBVarsBounded 0 = true :=
          looseBVarsBounded_instantiate1_closed hvCl 0 hbd.2
        have hb := ihlc (b.instantiate1 (zeta v) 0).sizeB (b.instantiate1 (zeta v) 0) d
          hsubLC (Nat.le_refl _) hsubWS hsubFV hsubBD
        have hzb : zeta (b.instantiate1 (zeta v) 0) = zeta (.letE ty v b lm) := by
          rw [zeta_instantiate1 hvCl, zeta_idemp, zeta, instantiate1Lift_eq_instantiate1 hvCl]
        rw [hzb] at hb
        exact .letE' hv hb
      | proj _ _ sub =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded] at hlc hsz hws hfv hbd
        exact .proj (ihsz sub d hlc (by omega) hws hfv hbd)

/-- Any closed `fvar`-free expression satisfies `Ix.Kernel.Rules.Annot 0 e (zeta e)`. -/
theorem annot_zeta_closed {e : Expr .anon} (hws : Expr.WScoped 0 e)
    (hbd : e.looseBVarsBounded 0 = true) :
    Ix.Kernel.Rules.Annot 0 e (zeta e) :=
  annot_zeta_aux (letCount e) e.sizeB e 0 (Nat.le_refl _) (Nat.le_refl _)
    hws (fvarTysNoLetE_of_wscoped0 hws) hbd

/-! ### 6.2 `exprInstLevels`, `wmInstEnv`, `wmInst1`, `wmAbstract1`, & Spine Helpers -/

private theorem pwCodeValid_lt_256 {pw : UInt32} (h : pwCodeValid pw = true) : pw.toNat < 256 := by
  unfold pwCodeValid at h
  have h251 : pw.toNat < 251 := (u32Lt_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).2
  omega

private theorem pwCodeValid_of_substFromBuf_valid {a : ConIxArena} {wm : WmArea}
    {lvlBase lvlLen pwCode : UInt32}
    (hv : pwCodeValid (pwCodeSubstFromBuf a wm lvlBase lvlLen pwCode) = true) :
    pwCodeValid pwCode = true := by
  unfold pwCodeSubstFromBuf at hv
  by_cases h1 : (pwCode == pwCodeNever) = true
  · obtain rfl := (beqU32_eq_true _ _).mp h1; decide
  · have h1f := eq_false_of_not_eq_true h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hv
    by_cases h2 : (pwCode == pwCodeAlways) = true
    · obtain rfl := (beqU32_eq_true _ _).mp h2; decide
    · have h2f := eq_false_of_not_eq_true h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hv
      cases h3 : pwCodeValid pwCode with
      | true => rfl
      | false => simp only [h3, Bool.not_false, ↓reduceIte] at hv; exact Bool.noConfusion hv

theorem exprNoLP_inst_levelEquiv {E : Expr .anon} (hnl : NoLetE E) (hno : ExprNoLP E)
    (us : List Level) :
    LevelEquivExpr (E.instantiateLevelParams (List.range us.length) us) E := by
  induction E with
  | bvar _ => exact .bvar
  | lit _ => exact .lit
  | fvar _ ty ih => exact .fvar (ih hnl hno)
  | sort u =>
    refine .sort (fun φ => ?_)
    rw [Level.eval_subst]
    exact hno (Level.substFn φ (List.range us.length) us) φ
  | const n vs =>
    clear hnl
    refine .const (fun φ => ?_)
    induction vs with
    | nil => trivial
    | cons v vs ihv =>
      refine ⟨?_, ihv (fun u hu => hno u (List.mem_cons_of_mem v hu))⟩
      rw [Level.eval_subst]
      exact hno v List.mem_cons_self (Level.substFn φ (List.range us.length) us) φ
  | app f x ihf ihx => exact .app (ihf hnl.1 hno.1) (ihx hnl.2 hno.2)
  | lam ty b mb iht ihb =>
    have hpw : Level.substPW (List.range us.length) us mb.pw = mb.pw := by
      rcases hno.2.2 with h | h <;> rw [h] <;> rfl
    simp only [Expr.instantiateLevelParams, hpw]
    exact .lam (iht hnl.1 hno.1) (ihb hnl.2 hno.2.1)
  | forallE ty b mb iht ihb =>
    have hpw : Level.substPW (List.range us.length) us mb.pw = mb.pw := by
      rcases hno.2.2 with h | h <;> rw [h] <;> rfl
    simp only [Expr.instantiateLevelParams, hpw]
    exact .forallE (iht hnl.1 hno.1) (ihb hnl.2 hno.2.1)
  | letE _ _ _ _ => exact False.elim hnl
  | proj _ _ s ih => exact .proj (ih hnl hno)

private theorem getAppFn_instantiateLevelParams (ks : List LevelParam) (us : List Level) :
    ∀ e : Expr .anon,
      (e.instantiateLevelParams ks us).getAppFn = (e.getAppFn).instantiateLevelParams ks us
  | .app f _ => getAppFn_instantiateLevelParams ks us f
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _
  | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _ | .proj _ _ _ => rfl

private theorem numArgs_instantiateLevelParams (ks : List LevelParam) (us : List Level) :
    ∀ e : Expr .anon, (e.instantiateLevelParams ks us).numArgs = e.numArgs
  | .app f _ => congrArg (· + 1) (numArgs_instantiateLevelParams ks us f)
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _
  | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _ | .proj _ _ _ => rfl

private theorem levelEquivExpr_numArgs {e₁ e₂ : Expr .anon} (h : LevelEquivExpr e₁ e₂) :
    e₁.numArgs = e₂.numArgs := by
  induction h with
  | app _ _ ihf _ => exact congrArg (· + 1) ihf
  | _ => rfl

private theorem typeSortPropSpec_inst_levelEquiv {cenv : ConIxEnv} {Dom Dom' : Expr .anon}
    {us : List Level} (ht : TypeSortPropSpec cenv Dom)
    (heq : LevelEquivExpr (Dom.instantiateLevelParams (List.range us.length) us) Dom') :
    TypeSortPropSpec cenv Dom' := by
  rcases ht with ⟨d, b, rfl⟩ | ⟨dcid, dus, hfn, hlt, hfl, hne, hna, hdl⟩
  · simp only [Expr.instantiateLevelParams] at heq
    have hpw : Level.substPW (List.range us.length) us (.ifAllZero []) = .ifAllZero [] := rfl
    rw [hpw] at heq
    cases heq with
    | forallE _ _ => exact Or.inl ⟨_, _, rfl⟩
  · right
    have hfn' := LevelEquivExpr.getAppFn heq
    rw [getAppFn_instantiateLevelParams, hfn] at hfn'
    simp only [Expr.instantiateLevelParams] at hfn'
    cases hfn2 : Dom'.getAppFn with
    | const n' dus' =>
      rw [hfn2] at hfn'
      cases hfn' with
      | const husE =>
        refine ⟨dcid, dus', rfl, hlt, hfl, hne, ?_, ?_⟩
        · rw [← levelEquivExpr_numArgs heq, numArgs_instantiateLevelParams]; exact hna
        · rw [← levelEquivList_length husE, List.length_map]; exact hdl
    | _ => rw [hfn2] at hfn'; cases hfn'

private theorem exprInstLvlsArrLoop_sound (wm : WmArea) (lvlBase lvlLen epoch : UInt32)
    (e : ExprId) (n : Nat) {usInst usE : List Level} :
    ∀ (rem i : Nat) (a : ConIxArena) (acc : Array LevelId) (LsAcc : List Level),
      i + rem = n → usE.length = n → LsAcc.length = acc.size →
      ArenaInv a → WmLvlSliceDenotes a wm lvlBase lvlLen usInst →
      LiveExprHandle a e →
      (∀ (j : Nat), j < n → LvlDenotes a (a.exprConstLvlAt e j) usE[j]!) →
      (∀ (j : Nat) (hj : j < LsAcc.length), LvlDenotes a (acc.getD j 0) LsAcc[j]) →
      let (a', arr', ok) := exprInstLvlsArrLoop wm lvlBase lvlLen epoch e n rem i a acc
      ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaInv a' ∧
      (ok = true →
        ∃ LsRem : List Level,
          (LsAcc ++ LsRem).length = arr'.size ∧
          LsRem.length = rem ∧
          (∀ (j : Nat) (hj : j < (LsAcc ++ LsRem).length), LvlDenotes a' (arr'.getD j 0) (LsAcc ++ LsRem)[j]) ∧
          ∀ (k : Nat) (hk : k < LsRem.length),
            LevelEquiv LsRem[k] (Level.subst (List.range usInst.length) usInst usE[i + k]!))
  | 0, i, a, acc, LsAcc, _, _, haccLen, hi, _, _, _, haccDen => by
    unfold exprInstLvlsArrLoop; dsimp only
    refine ⟨ArenaExt.refl _, rfl, hi, fun _ => ⟨[], by simpa using haccLen, rfl, ?_, fun _ hk => by simp at hk⟩⟩
    intro j hj; simpa using haccDen j (by simpa using hj)
  | rem + 1, i, a, acc, LsAcc, heq, husE, haccLen, hi, husI, heLive, heDen, haccDen => by
    unfold exprInstLvlsArrLoop
    have hnf : Nat.ble n i = false := by
      cases hb : Nat.ble n i with
      | false => rfl | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    have hilt : i < n := by omega
    have hex1 := lvlInstFromBufGo_ext wm lvlBase lvlLen epoch 64 a (a.exprConstLvlAt e i) hi.lvlInv husI (heDen i hilt)
    have hsp1 := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch 64 a (a.exprConstLvlAt e i) hi.lvlInv husI (heDen i hilt)
    rcases hr1 : lvlInstFromBufGo wm lvlBase lvlLen epoch 64 a (a.exprConstLvlAt e i) with ⟨a1, u'⟩
    rw [hr1] at hex1 hsp1; dsimp only at hex1 hsp1 ⊢
    obtain ⟨hext1, hexpr1, hlvl1⟩ := hex1
    have hi1 : ArenaInv a1 := arenaInv_of_same_exprCount hi hext1 hlvl1
      (by rw [hexpr1]; exact hi.sizesOk) (by rw [hexpr1])
    cases hs : isSentinel32 u' with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hext1, hexpr1, hi1, fun h => Bool.noConfusion h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨_, _, _, Lu', hu'D, hu'Eq⟩ := hsp1 hs
      have hconstLvlEq : ∀ j, a1.exprConstLvlAt e j = a.exprConstLvlAt e j := by
        intro j; unfold ConIxArena.exprConstLvlAt
        rw [hext1.exprTag_eq heLive, hext1.exprArg1_eq heLive]
        unfold ConIxArena.lvlSliceElemAt; rw [hexpr1, hext1.env_eq_get]
      have husI1 : WmLvlSliceDenotes a1 wm lvlBase lvlLen usInst :=
        ⟨husI.1, husI.2.1, fun j hjj => (husI.2.2 j hjj).mono hext1⟩
      have haccDen1 : ∀ (j : Nat) (hj : j < (LsAcc ++ [Lu']).length),
          LvlDenotes a1 ((acc.push u').getD j 0) (LsAcc ++ [Lu'])[j] := by
        intro j hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < LsAcc.length
        · have hget : (acc.push u').getD j 0 = acc.getD j 0 := by
            rw [array_getD_eq_getElem! _ j 0 (by rw [Array.size_push]; omega),
                array_getD_eq_getElem! _ j 0 (by omega),
                getElem!_pos (acc.push u') j (by rw [Array.size_push]; omega),
                getElem!_pos acc j (by omega), Array.getElem_push_lt (by omega)]
          rw [hget, List.getElem_append_left hlt]
          exact (haccDen j hlt).mono hext1
        · have hjeq : j = LsAcc.length := by omega
          subst hjeq
          have hget : (acc.push u').getD acc.size 0 = u' := by
            rw [array_getD_eq_getElem! _ _ 0 (by rw [Array.size_push]; omega),
                getElem!_pos (acc.push u') _ (by rw [Array.size_push]; omega),
                Array.getElem_push_eq]
          have helem : (LsAcc ++ [Lu'])[LsAcc.length]'(by simp) = Lu' := by simp
          rw [helem, haccLen, hget]; exact hu'D
      have hih := exprInstLvlsArrLoop_sound wm lvlBase lvlLen epoch e n (usInst := usInst) (usE := usE)
        rem (i + 1) a1 (acc.push u') (LsAcc ++ [Lu']) (by omega) husE
        (by simp [Array.size_push, haccLen]) hi1 husI1 (hext1.liveExpr_mono heLive)
        (fun j hj => by rw [hconstLvlEq j]; exact (heDen j hj).mono hext1) haccDen1
      rcases hr2 : exprInstLvlsArrLoop wm lvlBase lvlLen epoch e n rem (i + 1) a1 (acc.push u') with ⟨a2, arr2, ok2⟩
      rw [hr2] at hih; dsimp only at hih ⊢
      obtain ⟨hext2, hexpr2, hi2, hok2⟩ := hih
      refine ⟨hext1.trans hext2, hexpr2.trans hexpr1, hi2, fun h2t => ?_⟩
      obtain ⟨LsRem, hlen2, hrem2, hden2, heqv2⟩ := hok2 h2t
      refine ⟨Lu' :: LsRem, ?_, ?_, ?_, ?_⟩
      · simpa [List.append_assoc] using hlen2
      · simp [hrem2]
      · intro j hj
        simpa [List.append_assoc] using hden2 j (by simpa [List.append_assoc] using hj)
      · intro k hk
        cases k with
        | zero => simpa using hu'Eq
        | succ k' =>
          have hk' : k' < LsRem.length := by simp at hk; omega
          have := heqv2 k' hk'
          rwa [show i + 1 + k' = i + (k' + 1) by omega] at this

/-! ### Per-Pass Epoch-Stamped `substMemo` Soundness Infrastructure -/

private theorem u32_and_handleMag_sub_mr (x m : UInt32) (hsub : handleMagMask32 &&& m = m) :
    (x &&& handleMagMask32) &&& m = x &&& m := by
  apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
  have hm := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) hsub
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and] at hm ⊢
  rw [Bool.and_assoc, hm]

private theorem u32_and_handleMag_eq_of_lt_mr {x : UInt32} (hx : x.toNat < 2 ^ 30) :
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

private theorem exprDenotes_of_mag_eq_mr {a : ConIxArena} (hi : ArenaInv a) {e₁ e₂ : ExprId} {E : Expr .anon}
    (h1 : ExprDenotes a e₁ E) (hr2 : RealExprHandle a e₂)
    (hmag : e₁ &&& handleMagMask32 = e₂ &&& handleMagMask32) :
    ExprDenotes a e₂ E := by
  have hsf : e₁ &&& scratchFlag32 = e₂ &&& scratchFlag32 := by
    rw [← u32_and_handleMag_sub_mr e₁ scratchFlag32 (by decide),
        ← u32_and_handleMag_sub_mr e₂ scratchFlag32 (by decide), hmag]
  have hsi : e₁ &&& scratchIdxMask32 = e₂ &&& scratchIdxMask32 := by
    rw [← u32_and_handleMag_sub_mr e₁ scratchIdxMask32 (by decide),
        ← u32_and_handleMag_sub_mr e₂ scratchIdxMask32 (by decide), hmag]
  have hsEq : isScratchHandle e₁ = isScratchHandle e₂ := by unfold isScratchHandle; rw [hsf]
  have hiEq : scratchIndex e₁ = scratchIndex e₂ := by unfold scratchIndex; rw [hsi]
  cases hs : isScratchHandle e₁ with
  | true =>
    have hs2 : isScratchHandle e₂ = true := hsEq.symm.trans hs
    refine exprDenotes_of_same_slot hr2 ?_ ?_ ?_ h1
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
    rw [u32_and_handleMag_eq_of_lt_mr he1Lt, u32_and_handleMag_eq_of_lt_mr he2Lt] at hmag
    exact hmag ▸ h1

private theorem packPair30_mag_eq_mr {a₁ b₁ a₂ b₂ : UInt32}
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
  exact ⟨u32_eq_of_toNat_eq (by omega), u32_eq_of_toNat_eq (by omega)⟩

private theorem beginSubstMemo_spec (a : ConIxArena) (hi : ArenaInv a)
    (P : UInt64 → UInt32 → UInt32 → UInt32 → Prop) :
    ArenaExt a a.beginSubstMemo ∧ ArenaInv a.beginSubstMemo ∧
    a.beginSubstMemo.scratchExprs.substMemo.Inv P a.beginSubstMemo.scratchExprs.substEpoch := by
  rcases a with ⟨eb, sl, ⟨inf, x0, x1, hs, lo, hi', sls, e0, e1, np, so, sb,
    ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩⟩
  unfold ConIxArena.beginSubstMemo ScratchExprSoA.beginSubstMemo
  dsimp only
  have hspec := nextEpoch_spec se
  rcases hne : nextEpoch se with ⟨ep', wr⟩
  rw [hne] at hspec
  dsimp only at hspec ⊢
  cases wr with
  | true =>
    simp only [↓reduceIte]
    have hne0 : ep' ≠ (0 : UInt32) := hspec.1
    have hinv : (EpochMap64.clearStamps sm).Inv P ep' := EpochMap64.clearStamps_inv hi.substMemoOk.1 hne0 P
    have hext : ArenaExt
        ⟨eb, sl, ⟨inf, x0, x1, hs, lo, hi', sls, e0, e1, np, so, sb,
          ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩⟩
        ⟨eb, sl, ⟨inf, x0, x1, hs, lo, hi', sls, e0, e1, np, so, sb,
          ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm.clearStamps, ep'⟩⟩ :=
      ⟨rfl, ScratchLvlExt.refl _,
       ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ => ⟨hinv.1, hinv.2.1, hne0⟩⟩⟩
    exact ⟨hext, arenaInv_of_same_exprCount hi hext (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hi.sizesOk rfl, hinv⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ⟨hneMax, hepEq, _⟩ := hspec.2.1 rfl
    have hinv : sm.Inv P ep' := hepEq.symm ▸ EpochMap64.inv_bump_epoch hi.substMemoOk.1 hi.substMemoOk.2.1 hneMax P
    have hext : ArenaExt
        ⟨eb, sl, ⟨inf, x0, x1, hs, lo, hi', sls, e0, e1, np, so, sb,
          ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩⟩
        ⟨eb, sl, ⟨inf, x0, x1, hs, lo, hi', sls, e0, e1, np, so, sb,
          ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, ep'⟩⟩ :=
      ⟨rfl, ScratchLvlExt.refl _,
       ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ => ⟨hinv.1, hinv.2.1, hspec.1⟩⟩⟩
    exact ⟨hext, arenaInv_of_same_exprCount hi hext (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hi.sizesOk rfl, hinv⟩

private theorem substMemoPut_spec (a : ConIxArena) (hi : ArenaInv a)
    {P : UInt64 → UInt32 → UInt32 → UInt32 → Prop}
    (hinv : a.scratchExprs.substMemo.Inv P a.scratchExprs.substEpoch)
    (k : UInt64) (v : ExprId) (hPnew : ∀ rLim cSnap, P (k &&& keyMask63) v rLim cSnap) :
    ArenaExt a (a.substMemoPut k v) ∧ ArenaInv (a.substMemoPut k v) ∧
    (a.substMemoPut k v).scratchExprs.substMemo.Inv P (a.substMemoPut k v).scratchExprs.substEpoch := by
  rcases a with ⟨eb, sl, ⟨inf, x0, x1, hs, lo, hi', sls, e0, e1, np, so, sb,
    ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩⟩
  have hext : ArenaExt
      ⟨eb, sl, ⟨inf, x0, x1, hs, lo, hi', sls, e0, e1, np, so, sb,
        ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩⟩
      (ConIxArena.substMemoPut ⟨eb, sl, ⟨inf, x0, x1, hs, lo, hi', sls, e0, e1, np, so, sb,
        ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩⟩ k v) :=
    ⟨rfl, ScratchLvlExt.refl _,
     ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun ⟨hwf, hbd, hne⟩ => ⟨EpochMap64.insertSession_wellFormed hwf k v se,
                              EpochMap64.insertSession_stampsBounded hbd k v, hne⟩⟩⟩
  have hi' := arenaInv_of_same_exprCount hi hext (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hi.sizesOk rfl
  exact ⟨hext, hi', EpochMap64.insertSession_inv hinv hPnew⟩

private theorem allocNode_substMemo_eq (s : ScratchExprSoA) (info a0 a1 h mLo mHi : UInt32) :
    (s.allocNode info a0 a1 h mLo mHi).1.substMemo = s.substMemo ∧
    (s.allocNode info a0 a1 h mLo mHi).1.substEpoch = s.substEpoch := by
  unfold ScratchExprSoA.allocNode; dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · rcases s with ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
      ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩
    exact ⟨rfl, rfl⟩

private theorem allocExtra_substMemo_eq (s : ScratchExprSoA) (v0 v1 : UInt32) :
    (s.allocExtra v0 v1).1.substMemo = s.substMemo ∧
    (s.allocExtra v0 v1).1.substEpoch = s.substEpoch := by
  unfold ScratchExprSoA.allocExtra; dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · rcases s with ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
      ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩
    exact ⟨rfl, rfl⟩

private theorem allocLvlSlice_substMemo_eq (s : ScratchExprSoA) (us : Array LevelId) :
    (s.allocLvlSlice us).1.substMemo = s.substMemo ∧
    (s.allocLvlSlice us).1.substEpoch = s.substEpoch := by
  unfold ScratchExprSoA.allocLvlSlice; dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · rcases s with ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
        ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩
      exact ⟨rfl, rfl⟩

private theorem mkScratchExpr2_substMemo_eq (a : ConIxArena) (etag a0 a1 info h mLo mHi epoch : UInt32) :
    (a.mkScratchExpr2 etag a0 a1 info h mLo mHi epoch).1.scratchExprs.substMemo = a.scratchExprs.substMemo ∧
    (a.mkScratchExpr2 etag a0 a1 info h mLo mHi epoch).1.scratchExprs.substEpoch = a.scratchExprs.substEpoch := by
  rcases hres : a.mkScratchExpr2 etag a0 a1 info h mLo mHi epoch with ⟨a', id⟩
  dsimp only
  have hAlloc := allocNode_substMemo_eq a.scratchExprs info a0 a1 (nonZeroHash32 h) mLo mHi
  unfold ConIxArena.mkScratchExpr2 at hres
  dsimp only at hres
  split at hres
  · split at hres
    · cases hres; exact ⟨rfl, rfl⟩
    · split at hres
      · split at hres
        · cases hres; exact ⟨rfl, rfl⟩
        · rcases a with ⟨eb, sl, se⟩; dsimp only at hres hAlloc ⊢
          cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
          | mk se1 id1 => rw [hal] at hres hAlloc; cases hres; exact hAlloc
      · split at hres
        · rcases a with ⟨eb, sl, se⟩; dsimp only at hres hAlloc ⊢
          cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
          | mk se1 id1 => rw [hal] at hres hAlloc; cases hres; exact hAlloc
        · rcases a with ⟨eb, sl, se⟩; dsimp only at hres hAlloc ⊢
          cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
          | mk se1 id1 => rw [hal] at hres hAlloc; cases hres; exact hAlloc
  · split at hres
    · split at hres
      · cases hres; exact ⟨rfl, rfl⟩
      · rcases a with ⟨eb, sl, se⟩; dsimp only at hres hAlloc ⊢
        cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
        | mk se1 id1 => rw [hal] at hres hAlloc; cases hres; exact hAlloc
    · split at hres
      · rcases a with ⟨eb, sl, se⟩; dsimp only at hres hAlloc ⊢
        cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
        | mk se1 id1 => rw [hal] at hres hAlloc; cases hres; exact hAlloc
      · rcases a with ⟨eb, sl, se⟩; dsimp only at hres hAlloc ⊢
        cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
        | mk se1 id1 => rw [hal] at hres hAlloc; cases hres; exact hAlloc

private theorem mkBVar_substMemo_eq (a : ConIxArena) (idx epoch : UInt32) :
    (a.mkBVar idx epoch).1.scratchExprs.substMemo = a.scratchExprs.substMemo ∧
    (a.mkBVar idx epoch).1.scratchExprs.substEpoch = a.scratchExprs.substEpoch := by
  unfold ConIxArena.mkBVar; exact mkScratchExpr2_substMemo_eq ..

private theorem mkFVar_substMemo_eq (a : ConIxArena) (fid ty epoch : UInt32) (isPrf : Bool) :
    (a.mkFVar fid ty epoch isPrf).1.scratchExprs.substMemo = a.scratchExprs.substMemo ∧
    (a.mkFVar fid ty epoch isPrf).1.scratchExprs.substEpoch = a.scratchExprs.substEpoch := by
  unfold ConIxArena.mkFVar; exact mkScratchExpr2_substMemo_eq ..

private theorem mkSort_substMemo_eq (a : ConIxArena) (u epoch : UInt32) :
    (a.mkSort u epoch).1.scratchExprs.substMemo = a.scratchExprs.substMemo ∧
    (a.mkSort u epoch).1.scratchExprs.substEpoch = a.scratchExprs.substEpoch := by
  unfold ConIxArena.mkSort; exact mkScratchExpr2_substMemo_eq ..

private theorem mkConst1_substMemo_eq (a : ConIxArena) (cid u epoch : UInt32) :
    (a.mkConst1 cid u epoch).1.scratchExprs.substMemo = a.scratchExprs.substMemo ∧
    (a.mkConst1 cid u epoch).1.scratchExprs.substEpoch = a.scratchExprs.substEpoch := by
  unfold ConIxArena.mkConst1; exact mkScratchExpr2_substMemo_eq ..

private theorem mkConst_substMemo_eq (a : ConIxArena) (cid : ConstId) (us : Array LevelId) (epoch : UInt32) :
    (a.mkConst cid us epoch).1.scratchExprs.substMemo = a.scratchExprs.substMemo ∧
    (a.mkConst cid us epoch).1.scratchExprs.substEpoch = a.scratchExprs.substEpoch := by
  unfold ConIxArena.mkConst
  split
  · unfold ConIxArena.mkConst0; exact mkScratchExpr2_substMemo_eq ..
  · split
    · exact mkConst1_substMemo_eq ..
    · rcases a with ⟨eb, sl, se⟩
      have h1 := allocLvlSlice_substMemo_eq se us
      rcases hal : se.allocLvlSlice us with ⟨se1, packed⟩
      simp only [hal] at h1 ⊢
      split
      · exact h1
      · have h2 := allocNode_substMemo_eq se1
          (packInfo etagConst false (ConIxArena.mkConst.anyLP us ⟨eb, sl, se1⟩ us.size 0) false
            (((cmetaPropFlags ((⟨eb, sl, se1⟩ : ConIxArena).env.consts.meta0At cid) &&& pflagAlwaysProp) != 0) &&
             Nat.beq us.size (cmetaNumLvls ((⟨eb, sl, se1⟩ : ConIxArena).env.consts.meta0At cid)).toNat)
            pwCodeUnknown 0)
          cid packed (ConIxArena.mkConst.hashUs us us.size 0 (mixHash32 17 cid)) 0 0
        exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem mkApp_substMemo_eq (a : ConIxArena) (f x epoch : UInt32) :
    (a.mkApp f x epoch).1.scratchExprs.substMemo = a.scratchExprs.substMemo ∧
    (a.mkApp f x epoch).1.scratchExprs.substEpoch = a.scratchExprs.substEpoch := by
  unfold ConIxArena.mkApp; exact mkScratchExpr2_substMemo_eq ..

private theorem mkLam_substMemo_eq (a : ConIxArena) (ty body pw epoch : UInt32) :
    (a.mkLam ty body pw epoch).1.scratchExprs.substMemo = a.scratchExprs.substMemo ∧
    (a.mkLam ty body pw epoch).1.scratchExprs.substEpoch = a.scratchExprs.substEpoch := by
  unfold ConIxArena.mkLam; exact mkScratchExpr2_substMemo_eq ..

private theorem mkForallE_substMemo_eq (a : ConIxArena) (ty body pw epoch : UInt32) :
    (a.mkForallE ty body pw epoch).1.scratchExprs.substMemo = a.scratchExprs.substMemo ∧
    (a.mkForallE ty body pw epoch).1.scratchExprs.substEpoch = a.scratchExprs.substEpoch := by
  unfold ConIxArena.mkForallE; exact mkScratchExpr2_substMemo_eq ..

private theorem mkLetE_substMemo_eq (a : ConIxArena) (ty val body epoch : UInt32) :
    (a.mkLetE ty val body epoch).1.scratchExprs.substMemo = a.scratchExprs.substMemo ∧
    (a.mkLetE ty val body epoch).1.scratchExprs.substEpoch = a.scratchExprs.substEpoch := by
  rcases a with ⟨eb, sl, se⟩
  unfold ConIxArena.mkLetE
  have h1 := allocExtra_substMemo_eq se val body
  rcases hal : se.allocExtra val body with ⟨se1, ex⟩
  simp only [hal] at h1 ⊢
  split
  · exact h1
  · rw [← h1.1, ← h1.2]; exact mkScratchExpr2_substMemo_eq ..

private theorem mkProj_substMemo_eq (a : ConIxArena) (scid fidx sub epoch : UInt32) :
    (a.mkProj scid fidx sub epoch).1.scratchExprs.substMemo = a.scratchExprs.substMemo ∧
    (a.mkProj scid fidx sub epoch).1.scratchExprs.substEpoch = a.scratchExprs.substEpoch := by
  rcases hres : a.mkProj scid fidx sub epoch with ⟨a', id⟩
  dsimp only
  unfold ConIxArena.mkProj at hres
  dsimp only at hres
  split at hres
  · cases hres; exact ⟨rfl, rfl⟩
  · rcases a with ⟨eb, sl, se⟩; dsimp only at hres ⊢
    have h1 := allocExtra_substMemo_eq se fidx sub
    rcases hal : se.allocExtra fidx sub with ⟨se1, ex⟩
    rw [hal] at hres h1; dsimp only at hres h1
    split at hres
    · cases hres; exact h1
    · have h2 := allocNode_substMemo_eq se1
        (packInfo etagProj (infoHasFVar ((⟨eb, sl, se⟩ : ConIxArena).exprInfo sub))
          (infoHasLP ((⟨eb, sl, se⟩ : ConIxArena).exprInfo sub)) true false pwCodeUnknown
          (infoBVarBound ((⟨eb, sl, se⟩ : ConIxArena).exprInfo sub)))
        scid ex (1 : UInt32)
        ((⟨eb, sl, se⟩ : ConIxArena).exprMaskLo sub) ((⟨eb, sl, se⟩ : ConIxArena).exprMaskHi sub)
      rcases hn : se1.allocNode
        (packInfo etagProj (infoHasFVar ((⟨eb, sl, se⟩ : ConIxArena).exprInfo sub))
          (infoHasLP ((⟨eb, sl, se⟩ : ConIxArena).exprInfo sub)) true false pwCodeUnknown
          (infoBVarBound ((⟨eb, sl, se⟩ : ConIxArena).exprInfo sub)))
        scid ex (1 : UInt32)
        ((⟨eb, sl, se⟩ : ConIxArena).exprMaskLo sub) ((⟨eb, sl, se⟩ : ConIxArena).exprMaskHi sub) with ⟨se2, id2⟩
      rw [hn] at hres h2; dsimp only at hres h2
      split at hres
      · cases hres; exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      · cases hres; exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private def ExprInstMemoPred (a : ConIxArena) (us : List Level) :
    UInt64 → UInt32 → UInt32 → UInt32 → Prop :=
  fun k v _ _ =>
    ∃ (e0 : UInt32) (E0 E' : Expr .anon),
      k = packPair30 e0 (0 : UInt32) ∧
      ExprDenotes a e0 E0 ∧
      ExprDenotes a v E' ∧
      LevelEquivExpr (E0.instantiateLevelParams (List.range us.length) us) E'

private def ExprInstMemoInv (a : ConIxArena) (us : List Level) : Prop :=
  a.scratchExprs.substMemo.Inv (ExprInstMemoPred a us) a.scratchExprs.substEpoch

private theorem ExprInstMemoInv.mono {a a' : ConIxArena} {us : List Level}
    (hext : ArenaExt a a')
    (hsm : a'.scratchExprs.substMemo = a.scratchExprs.substMemo)
    (hse : a'.scratchExprs.substEpoch = a.scratchExprs.substEpoch)
    (h : ExprInstMemoInv a us) : ExprInstMemoInv a' us := by
  unfold ExprInstMemoInv at h ⊢
  rw [hsm, hse]
  refine ⟨h.1, h.2.1, fun i hi hst => ?_⟩
  obtain ⟨e0, E0, E', hk, he0, hv, heqv⟩ := h.2.2 i hi hst
  exact ⟨e0, E0, E', hk, he0.mono hext, hv.mono hext, heqv⟩

private theorem exprInstMemo_enter (isRoot : Bool) (a : ConIxArena) (us : List Level)
    (hi : ArenaInv a) (hmem : isRoot = false → ExprInstMemoInv a us) :
    let aCur := if isRoot then a.beginSubstMemo else a
    ArenaExt a aCur ∧ ArenaInv aCur ∧ ExprInstMemoInv aCur us := by
  cases isRoot with
  | true =>
    simp only [↓reduceIte]
    exact beginSubstMemo_spec a hi (ExprInstMemoPred a.beginSubstMemo us)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨ArenaExt.refl _, hi, hmem rfl⟩

private theorem exprInstMemo_finish (isRoot : Bool) {a ar : ConIxArena} {us : List Level} {e res : ExprId} {E : Expr .anon}
    (hextA : ArenaExt a ar) (hiA : ArenaInv ar) (hmemA : ExprInstMemoInv ar us)
    (he : ExprDenotes a e E)
    (hokA : isSentinel32 res = false →
      ∃ E', ExprDenotes ar res E' ∧
        LevelEquivExpr (E.instantiateLevelParams (List.range us.length) us) E') :
    let p := substMemoFinish (!isRoot) (packPair30 e (0 : UInt32)) ar res
    ArenaExt a p.1 ∧ ArenaInv p.1 ∧ (isRoot = false → ExprInstMemoInv p.1 us) ∧
    (isSentinel32 p.2 = false →
      ∃ E', ExprDenotes p.1 p.2 E' ∧
        LevelEquivExpr (E.instantiateLevelParams (List.range us.length) us) E') := by
  unfold substMemoFinish
  cases isRoot with
  | true =>
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hextA, hiA, fun h => Bool.noConfusion h, hokA⟩
  | false =>
    simp only [Bool.not_false, Bool.true_and]
    cases hsR : isSentinel32 res with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hextA, hiA, fun _ => hmemA, fun h => Bool.noConfusion (hsR.symm.trans h)⟩
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      obtain ⟨E', hE'D, hE'Eq⟩ := hokA hsR
      have hput := substMemoPut_spec ar hiA hmemA (packPair30 e (0 : UInt32)) res
        (fun _ _ => ⟨e, E, E', packPair30_and_keyMask63 e (0 : UInt32), he.mono hextA, hE'D, hE'Eq⟩)
      exact ⟨hextA.trans hput.1, hput.2.1,
             fun _ => ⟨hput.2.2.1, hput.2.2.2.1, fun i hi0 hst => by
               obtain ⟨e0, E0, E0', hk, he0, hv, heqv⟩ := hput.2.2.2.2 i hi0 hst
               exact ⟨e0, E0, E0', hk, he0.mono hput.1, hv.mono hput.1, heqv⟩⟩,
             fun _ => ⟨E', hE'D.mono hput.1, hE'Eq⟩⟩

private theorem exprInstMemo_hit (isRoot : Bool) {a : ConIxArena} {us : List Level} {e : ExprId} {E : Expr .anon}
    (hi : ArenaInv a) (hmem : isRoot = false → ExprInstMemoInv a us) (he : ExprDenotes a e E)
    (hne : ((if !isRoot then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e (0 : UInt32)) else notFound32) != notFound32) = true) :
    let aCur := if isRoot then a.beginSubstMemo else a
    let hit := if !isRoot then aCur.substMemoGet (packPair30 e (0 : UInt32)) else notFound32
    ArenaExt a aCur ∧ ArenaInv aCur ∧ (isRoot = false → ExprInstMemoInv aCur us) ∧
    (isSentinel32 hit = false →
      ∃ E', ExprDenotes aCur hit E' ∧
        LevelEquivExpr (E.instantiateLevelParams (List.range us.length) us) E') := by
  cases isRoot with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hne
    exact absurd hne (by decide)
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    have hm := hmem rfl
    have hne' : a.scratchExprs.substMemo.getSessionRaw (packPair30 e (0 : UInt32)) a.scratchExprs.substEpoch ≠ notFound32 :=
      (bneU32_eq_true _ _).mp hne
    obtain ⟨_, _, e0, E0, E', hk, he0, hv, heqv⟩ := EpochMap64.getSessionRaw_sound hm (packPair30 e (0 : UInt32)) hne'
    rw [packPair30_and_keyMask63] at hk
    have ⟨hmE, _⟩ := packPair30_mag_eq_mr hk
    have hEeq : E0 = E := (exprDenotes_of_mag_eq_mr hi he0 he.real hmE.symm).det he
    subst hEeq
    exact ⟨ArenaExt.refl _, hi, fun _ => hm, fun _ => ⟨E', hv, heqv⟩⟩

private theorem exprInstLevelsCore_sound (wm : WmArea) (lvlBase lvlLen epoch : UInt32) {us : List Level} :
    ∀ (isRoot : Bool) (fuel : Nat) (a : ConIxArena) (e : ExprId) {E : Expr .anon},
      ArenaInv a → WmLvlSliceDenotes a wm lvlBase lvlLen us →
      (isRoot = false → ExprInstMemoInv a us) →
      ExprDenotes a e E → NoLetE E →
      let (a', r) := exprInstLevelsCore wm lvlBase lvlLen epoch isRoot fuel a e
      ArenaExt a a' ∧ ArenaInv a' ∧ (isRoot = false → ExprInstMemoInv a' us) ∧
      (isSentinel32 r = false →
        ∃ E', ExprDenotes a' r E' ∧
          LevelEquivExpr (E.instantiateLevelParams (List.range us.length) us) E')
  | _, 0, a, _, _, hi, _, hmem, _, _ => by
    unfold exprInstLevelsCore; dsimp only
    exact ⟨ArenaExt.refl _, hi, hmem, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
  | isRoot, fuel + 1, a, e, E, hi, hus, hmem, he, hnl => by
    unfold exprInstLevelsCore
    cases hl0 : (isRoot && lvlLen == (0 : UInt32)) with
    | true =>
      simp only [↓reduceIte]
      have ⟨_, hlz⟩ := (Bool.and_eq_true _ _).mp hl0
      refine ⟨ArenaExt.refl _, hi, hmem, fun _ => ⟨E, he, ?_⟩⟩
      have hlen0 : us.length = 0 := by
        rw [hus.1]; exact congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hlz)
      have husNil : us = [] := List.eq_nil_of_length_eq_zero hlen0
      subst husNil
      have hsub0 : ∀ u : Level, Level.subst [] [] u = u := by
        intro u; induction u with
        | zero => rfl
        | succ _ ih => simp [Level.subst, ih]
        | max _ _ ih1 ih2 => simp [Level.subst, ih1, ih2]
        | imax _ _ ih1 ih2 => simp [Level.subst, ih1, ih2]
        | param _ => rfl
      have hmap0 : ∀ ls : List Level, ls.map (Level.subst [] []) = ls := by
        intro ls; induction ls with
        | nil => rfl
        | cons l ls ih => simp [hsub0 l, ih]
      have hid : ∀ e' : Expr .anon, NoLetE e' → e'.instantiateLevelParams [] [] = e' := by
        intro e'; induction e' with
        | bvar _ | lit _ => intro _; rfl
        | fvar _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
        | sort u => intro _; simp [Expr.instantiateLevelParams, hsub0 u]
        | const n ls => intro _; simp [Expr.instantiateLevelParams, hmap0 ls]
        | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; simp [Expr.instantiateLevelParams, ih1 h1, ih2 h2]
        | lam _ _ mb ih1 ih2 =>
          intro ⟨h1, h2⟩
          have hpw : Level.substPW [] [] mb.pw = mb.pw := by
            rw [PropWhen.eq_iff_holds]; intro φ; rw [Level.holds_substPW]; rfl
          simp [Expr.instantiateLevelParams, ih1 h1, ih2 h2, hpw]
        | forallE _ _ mb ih1 ih2 =>
          intro ⟨h1, h2⟩
          have hpw : Level.substPW [] [] mb.pw = mb.pw := by
            rw [PropWhen.eq_iff_holds]; intro φ; rw [Level.holds_substPW]; rfl
          simp [Expr.instantiateLevelParams, ih1 h1, ih2 h2, hpw]
        | letE _ _ _ _ => intro h; exact False.elim h
        | proj _ _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
      simp only [List.length_nil, List.range_zero, hid E hnl]
      exact noLetE_levelEquiv_refl hnl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlp : a.exprHasLP e = false
      · simp only [show (!infoHasLP (a.exprInfo e)) = true from by show (!a.exprHasLP e) = true; rw [hlp]; rfl, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hmem, fun _ => ⟨E, he, exprNoLP_inst_levelEquiv hnl ((hi.metaOk he).noLP hlp) us⟩⟩
      have hlpT : a.exprHasLP e = true := by cases h : a.exprHasLP e with | true => rfl | false => exact absurd h hlp
      simp only [show (!infoHasLP (a.exprInfo e)) = false from by show (!a.exprHasLP e) = false; rw [hlpT]; rfl,
        Bool.false_eq_true, ↓reduceIte,
        show infoTag (a.exprInfo e) = a.exprTag e from rfl,
        show infoPwCode (a.exprInfo e) = a.exprPwCode e from rfl,
        show infoIsProofFast (a.exprInfo e) = a.exprIsProofFast e from rfl]
      cases he with
      | bvar hr ht ha0 =>
        rw [ht]
        simp only [show (etagBVar == etagSort) = false by decide,
          show (etagBVar == etagConst1) = false by decide,
          show (etagBVar == etagConst) = false by decide,
          show (etagBVar != etagFVar) = true by decide,
          show (etagBVar != etagApp) = true by decide,
          show (etagBVar != etagLam) = true by decide,
          show (etagBVar != etagForallE) = true by decide,
          show (etagBVar != etagLetE) = true by decide,
          show (etagBVar != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hmem, fun _ => ⟨_, .bvar hr ht ha0, .bvar⟩⟩
      | const0 hr ht ha0 =>
        rw [ht]
        simp only [show (etagConst0 == etagSort) = false by decide,
          show (etagConst0 == etagConst1) = false by decide,
          show (etagConst0 == etagConst) = false by decide,
          show (etagConst0 != etagFVar) = true by decide,
          show (etagConst0 != etagApp) = true by decide,
          show (etagConst0 != etagLam) = true by decide,
          show (etagConst0 != etagForallE) = true by decide,
          show (etagConst0 != etagLetE) = true by decide,
          show (etagConst0 != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hmem, fun _ => ⟨_, .const0 hr ht ha0, .const (levelEquivList_refl [])⟩⟩
      | natImm hr ht ha0 ha1 =>
        rw [ht]
        simp only [show (etagNatImm == etagSort) = false by decide,
          show (etagNatImm == etagConst1) = false by decide,
          show (etagNatImm == etagConst) = false by decide,
          show (etagNatImm != etagFVar) = true by decide,
          show (etagNatImm != etagApp) = true by decide,
          show (etagNatImm != etagLam) = true by decide,
          show (etagNatImm != etagForallE) = true by decide,
          show (etagNatImm != etagLetE) = true by decide,
          show (etagNatImm != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hmem, fun _ => ⟨_, .natImm hr ht ha0 ha1, .lit⟩⟩
      | natBig hr ht ha0 hnat =>
        rw [ht]
        simp only [show (etagNatBig == etagSort) = false by decide,
          show (etagNatBig == etagConst1) = false by decide,
          show (etagNatBig == etagConst) = false by decide,
          show (etagNatBig != etagFVar) = true by decide,
          show (etagNatBig != etagApp) = true by decide,
          show (etagNatBig != etagLam) = true by decide,
          show (etagNatBig != etagForallE) = true by decide,
          show (etagNatBig != etagLetE) = true by decide,
          show (etagNatBig != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hmem, fun _ => ⟨_, .natBig hr ht ha0 hnat, .lit⟩⟩
      | strLit hr ht ha0 ha1 hstr =>
        rw [ht]
        simp only [show (etagStrLit == etagSort) = false by decide,
          show (etagStrLit == etagConst1) = false by decide,
          show (etagStrLit == etagConst) = false by decide,
          show (etagStrLit != etagFVar) = true by decide,
          show (etagStrLit != etagApp) = true by decide,
          show (etagStrLit != etagLam) = true by decide,
          show (etagStrLit != etagForallE) = true by decide,
          show (etagStrLit != etagLetE) = true by decide,
          show (etagStrLit != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hmem, fun _ => ⟨_, .strLit hr ht ha0 ha1 hstr, .lit⟩⟩
      | letE _ _ _ _ _ _ _ _ _ _ => exact False.elim hnl
      | @sort _ u L _ ht ha0 hu =>
        rw [ht, ha0]
        simp only [show (etagSort == etagSort) = true by decide, ↓reduceIte]
        have hex1 := lvlInstFromBufGo_ext wm lvlBase lvlLen epoch 64 a u hi.lvlInv hus hu
        have hsp1 := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch 64 a u hi.lvlInv hus hu
        rcases hr1 : lvlInstFromBufGo wm lvlBase lvlLen epoch 64 a u with ⟨ar1, u'⟩
        rw [hr1] at hex1 hsp1; dsimp only at hex1 hsp1 ⊢
        obtain ⟨hext1, hexpr1, hlvl1⟩ := hex1
        have hi1 := arenaInv_of_same_exprCount hi hext1 hlvl1 (by rw [hexpr1]; exact hi.sizesOk) (by rw [hexpr1])
        have hmem1 : isRoot = false → ExprInstMemoInv ar1 us := fun hf => (hmem hf).mono hext1 (by rw [hexpr1]) (by rw [hexpr1])
        cases hs1 : isSentinel32 u' with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, hmem1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨_, _, _, L', hu'D, hu'Eq⟩ := hsp1 hs1
          have hms := mkSort_spec ar1 u' epoch hi1 hu'D
          have hmsM := mkSort_substMemo_eq ar1 u' epoch
          rcases hr2 : ar1.mkSort u' epoch with ⟨ar2, id⟩
          rw [hr2] at hms hmsM; dsimp only at hms hmsM ⊢
          exact ⟨hext1.trans hms.1, hms.2.1, fun hf => (hmem1 hf).mono hms.1 hmsM.1 hmsM.2, fun hns =>
            ⟨.sort L', hms.2.2 hns, .sort (fun φ => (hu'Eq φ).symm)⟩⟩
      | @const1 _ cid u L _ ht ha0 ha1 hu =>
        rw [ht, ha0, ha1]
        simp only [show (etagConst1 == etagSort) = false by decide,
          show (etagConst1 == etagConst1) = true by decide, Bool.false_eq_true, ↓reduceIte]
        have hex1 := lvlInstFromBufGo_ext wm lvlBase lvlLen epoch 64 a u hi.lvlInv hus hu
        have hsp1 := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch 64 a u hi.lvlInv hus hu
        rcases hr1 : lvlInstFromBufGo wm lvlBase lvlLen epoch 64 a u with ⟨ar1, u'⟩
        rw [hr1] at hex1 hsp1; dsimp only at hex1 hsp1 ⊢
        obtain ⟨hext1, hexpr1, hlvl1⟩ := hex1
        have hi1 := arenaInv_of_same_exprCount hi hext1 hlvl1 (by rw [hexpr1]; exact hi.sizesOk) (by rw [hexpr1])
        have hmem1 : isRoot = false → ExprInstMemoInv ar1 us := fun hf => (hmem hf).mono hext1 (by rw [hexpr1]) (by rw [hexpr1])
        cases hs1 : isSentinel32 u' with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, hmem1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨_, _, _, L', hu'D, hu'Eq⟩ := hsp1 hs1
          have hmc := mkConst1_spec ar1 cid u' epoch hi1 hu'D
          have hmcM := mkConst1_substMemo_eq ar1 cid u' epoch
          rcases hr2 : ar1.mkConst1 cid u' epoch with ⟨ar2, id⟩
          rw [hr2] at hmc hmcM; dsimp only at hmc hmcM ⊢
          refine ⟨hext1.trans hmc.1, hmc.2.1, fun hf => (hmem1 hf).mono hmc.1 hmcM.1 hmcM.2, fun hns => ?_⟩
          refine ⟨.const (a.env.keyOfCid cid) [L'], ?_, .const (fun φ => ⟨(hu'Eq φ).symm, trivial⟩)⟩
          rw [← hext1.env_eq_get]; exact hmc.2.2 hns
      | @const _ cid p usE hr ht ha0 ha1 hsl hlen husE =>
        rw [ht, ha0]
        simp only [show (etagConst == etagSort) = false by decide,
          show (etagConst == etagConst1) = false by decide,
          show (etagConst == etagConst) = true by decide, Bool.false_eq_true, ↓reduceIte]
        have heC : ExprDenotes a e (.const (a.env.keyOfCid cid) usE) :=
          .const hr ht ha0 ha1 hsl hlen husE
        have hct : isConstTag (a.exprTag e) = true := by rw [ht]; decide
        obtain ⟨usE', heqU, hcnt, hdenU⟩ := heC.const_inv hct
        rw [ha0] at heqU
        have husEq : usE = usE' := (Expr.const.inj heqU).2
        subst husEq
        have hloop := exprInstLvlsArrLoop_sound wm lvlBase lvlLen epoch e (a.exprConstLvlCount e)
          (usInst := us) (usE := usE) (a.exprConstLvlCount e) 0 a (emptyU32 (a.exprConstLvlCount e)) []
          (Nat.zero_add _) hcnt (by simp [emptyU32]) hi hus hr.toLive
          (fun j hj => by rw [getElem!_pos usE j (by omega)]; exact hdenU j (by omega))
          (fun _ hj => by simp at hj)
        rcases hr1 : exprInstLvlsArrLoop wm lvlBase lvlLen epoch e (a.exprConstLvlCount e)
            (a.exprConstLvlCount e) 0 a (emptyU32 (a.exprConstLvlCount e)) with ⟨ar1, us', ok⟩
        rw [hr1] at hloop; dsimp only at hloop ⊢
        obtain ⟨hext1, hexpr1, hi1, hok1⟩ := hloop
        have hmem1 : isRoot = false → ExprInstMemoInv ar1 us := fun hf => (hmem hf).mono hext1 (by rw [hexpr1]) (by rw [hexpr1])
        cases ok with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨hext1, hi1, hmem1, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨Ls', hlen', hrem', hden', heqv'⟩ := hok1 rfl
          simp only [List.nil_append] at hlen' hden'
          have hmc := mkConst_spec ar1 cid us' epoch hi1 hlen' hden'
          have hmcM := mkConst_substMemo_eq ar1 cid us' epoch
          rcases hr2 : ar1.mkConst cid us' epoch with ⟨ar2, id⟩
          rw [hr2] at hmc hmcM; dsimp only at hmc hmcM ⊢
          refine ⟨hext1.trans hmc.1, hmc.2.1, fun hf => (hmem1 hf).mono hmc.1 hmcM.1 hmcM.2, fun hns => ?_⟩
          refine ⟨.const (a.env.keyOfCid cid) Ls', ?_, .const ?_⟩
          · rw [← hext1.env_eq_get]; exact hmc.2.2 hns
          · apply levelEquivList_of_getElem! (by simp [hcnt, hrem'])
            intro j hj
            have hj' : j < usE.length := by simpa using hj
            have h1 := heqv' j (by omega)
            rw [Nat.zero_add] at h1
            rw [getElem!_pos Ls' j (by omega),
                getElem!_pos (usE.map _) j (by simpa using hj'), List.getElem_map]
            rw [getElem!_pos usE j hj'] at h1
            exact fun φ => (h1 φ).symm
      | @fvar _ fid ty Ty hr ht ha0 ha1 hty =>
        have heF : ExprDenotes a e (.fvar fid.toNat Ty) := .fvar hr ht ha0 ha1 hty
        rw [ht, ha0, ha1]
        simp only [show (etagFVar == etagSort) = false by decide,
          show (etagFVar == etagConst1) = false by decide,
          show (etagFVar == etagConst) = false by decide,
          show (etagFVar != etagFVar) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hht : ((if !isRoot then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e (0 : UInt32)) else notFound32) != notFound32) with
        | true => simp only [↓reduceIte]; exact exprInstMemo_hit isRoot hi hmem heF hht
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, show (etagFVar == etagFVar) = true by decide, ↓reduceIte]
          have ⟨hext0, hi0, hmem0⟩ := exprInstMemo_enter isRoot a us hi hmem
          let aCur := if isRoot then a.beginSubstMemo else a
          have hus0 : WmLvlSliceDenotes aCur wm lvlBase lvlLen us :=
            ⟨hus.1, hus.2.1, fun j hjj => (hus.2.2 j hjj).mono hext0⟩
          have hih := exprInstLevelsCore_sound wm lvlBase lvlLen epoch false fuel aCur ty hi0 hus0 (fun _ => hmem0) (hty.mono hext0) hnl
          rcases hr1 : exprInstLevelsCore wm lvlBase lvlLen epoch false fuel aCur ty with ⟨ar1, ty'⟩
          rw [hr1] at hih; dsimp only at hih ⊢
          obtain ⟨hext1, hi1, hmem1, hok1⟩ := hih
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext0.trans hext1, hi1, fun _ => hmem1 rfl, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨Ty', hty'D, hty'Eq⟩ := hok1 hs1
            have hprf : a.exprIsProofFast e = true → TypeSortPropSpec ar1.env Ty' := by
              intro hp
              have hspec := (hi.metaOk heF).proofFast hp
              rcases hspec with h0 | ⟨_, _, h0, _⟩ | ⟨_, _, h0, hts⟩
              · simp [Expr.getAppFn] at h0
              · simp [Expr.getAppFn] at h0
              · simp only [Expr.getAppFn, Expr.fvar.injEq] at h0
                rw [← h0.2] at hts
                rw [(hext0.trans hext1).env_eq_get]
                exact typeSortPropSpec_inst_levelEquiv hts hty'Eq
            have hmf := mkFVar_spec ar1 fid ty' epoch (a.exprIsProofFast e) hi1 hty'D hprf
            have hmfM := mkFVar_substMemo_eq ar1 fid ty' epoch (a.exprIsProofFast e)
            rcases hr2 : ar1.mkFVar fid ty' epoch (a.exprIsProofFast e) with ⟨ar2, id⟩
            rw [hr2] at hmf hmfM; dsimp only at hmf hmfM ⊢
            exact exprInstMemo_finish isRoot ((hext0.trans hext1).trans hmf.1) hmf.2.1 ((hmem1 rfl).mono hmf.1 hmfM.1 hmfM.2) heF
              (fun hns => ⟨.fvar fid.toNat Ty', hmf.2.2 hns, .fvar hty'Eq⟩)
      | @app _ f x F X hr ht ha0 ha1 hf hx =>
        have heA : ExprDenotes a e (.app F X) := .app hr ht ha0 ha1 hf hx
        rw [ht, ha0, ha1]
        simp only [show (etagApp == etagSort) = false by decide,
          show (etagApp == etagConst1) = false by decide,
          show (etagApp == etagConst) = false by decide,
          show (etagApp != etagFVar) = true by decide,
          show (etagApp != etagApp) = false by decide, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hht : ((if !isRoot then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e (0 : UInt32)) else notFound32) != notFound32) with
        | true => simp only [↓reduceIte]; exact exprInstMemo_hit isRoot hi hmem heA hht
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte,
            show (etagApp == etagFVar) = false by decide,
            show (etagApp == etagApp) = true by decide, ↓reduceIte]
          have ⟨hext0, hi0, hmem0⟩ := exprInstMemo_enter isRoot a us hi hmem
          let aCur := if isRoot then a.beginSubstMemo else a
          have hus0 : WmLvlSliceDenotes aCur wm lvlBase lvlLen us :=
            ⟨hus.1, hus.2.1, fun j hjj => (hus.2.2 j hjj).mono hext0⟩
          have hih1 := exprInstLevelsCore_sound wm lvlBase lvlLen epoch false fuel aCur f hi0 hus0 (fun _ => hmem0) (hf.mono hext0) hnl.1
          rcases hr1 : exprInstLevelsCore wm lvlBase lvlLen epoch false fuel aCur f with ⟨ar1, f'⟩
          rw [hr1] at hih1; dsimp only at hih1 ⊢
          obtain ⟨hext1, hi1, hmem1, hok1⟩ := hih1
          cases hs1 : isSentinel32 f' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext0.trans hext1, hi1, fun _ => hmem1 rfl, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨F', hf'D, hf'Eq⟩ := hok1 hs1
            have hus1 : WmLvlSliceDenotes ar1 wm lvlBase lvlLen us :=
              ⟨hus0.1, hus0.2.1, fun j hjj => (hus0.2.2 j hjj).mono hext1⟩
            have hih2 := exprInstLevelsCore_sound wm lvlBase lvlLen epoch false fuel ar1 x hi1 hus1 hmem1 (hx.mono (hext0.trans hext1)) hnl.2
            rcases hr2 : exprInstLevelsCore wm lvlBase lvlLen epoch false fuel ar1 x with ⟨ar2, x'⟩
            rw [hr2] at hih2; dsimp only at hih2 ⊢
            obtain ⟨hext2, hi2, hmem2, hok2⟩ := hih2
            cases hs2 : isSentinel32 x' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨(hext0.trans hext1).trans hext2, hi2, fun _ => hmem2 rfl, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨X', hx'D, hx'Eq⟩ := hok2 hs2
              have hma := mkApp_spec ar2 f' x' epoch hi2 (hf'D.mono hext2) hx'D
              have hmaM := mkApp_substMemo_eq ar2 f' x' epoch
              rcases hr3 : ar2.mkApp f' x' epoch with ⟨ar3, id⟩
              rw [hr3] at hma hmaM; dsimp only at hma hmaM ⊢
              exact exprInstMemo_finish isRoot (((hext0.trans hext1).trans hext2).trans hma.1) hma.2.1
                ((hmem2 rfl).mono hma.1 hmaM.1 hmaM.2) heA
                (fun hns => ⟨.app F' X', hma.2.2 hns, .app hf'Eq hx'Eq⟩)
      | @lam _ dom body Dom Body hr ht ha0 ha1 hdom hbody =>
        have heL : ExprDenotes a e (.lam Dom Body { pw := decodePwCode8 (a.exprPwCode e) }) := .lam hr ht ha0 ha1 hdom hbody
        rw [ht, ha0, ha1]
        simp only [show (etagLam == etagSort) = false by decide,
          show (etagLam == etagConst1) = false by decide,
          show (etagLam == etagConst) = false by decide,
          show (etagLam != etagFVar) = true by decide,
          show (etagLam != etagApp) = true by decide,
          show (etagLam != etagLam) = false by decide, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hht : ((if !isRoot then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e (0 : UInt32)) else notFound32) != notFound32) with
        | true => simp only [↓reduceIte]; exact exprInstMemo_hit isRoot hi hmem heL hht
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte,
            show (etagLam == etagFVar) = false by decide,
            show (etagLam == etagApp) = false by decide,
            show (etagLam == etagLam) = true by decide, ↓reduceIte]
          have ⟨hext0, hi0, hmem0⟩ := exprInstMemo_enter isRoot a us hi hmem
          let aCur := if isRoot then a.beginSubstMemo else a
          have hus0 : WmLvlSliceDenotes aCur wm lvlBase lvlLen us :=
            ⟨hus.1, hus.2.1, fun j hjj => (hus.2.2 j hjj).mono hext0⟩
          have hih1 := exprInstLevelsCore_sound wm lvlBase lvlLen epoch false fuel aCur dom hi0 hus0 (fun _ => hmem0) (hdom.mono hext0) hnl.1
          rcases hr1 : exprInstLevelsCore wm lvlBase lvlLen epoch false fuel aCur dom with ⟨ar1, ty'⟩
          rw [hr1] at hih1; dsimp only at hih1 ⊢
          obtain ⟨hext1, hi1, hmem1, hok1⟩ := hih1
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext0.trans hext1, hi1, fun _ => hmem1 rfl, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨Dom', hty'D, hty'Eq⟩ := hok1 hs1
            have hus1 : WmLvlSliceDenotes ar1 wm lvlBase lvlLen us :=
              ⟨hus0.1, hus0.2.1, fun j hjj => (hus0.2.2 j hjj).mono hext1⟩
            have hih2 := exprInstLevelsCore_sound wm lvlBase lvlLen epoch false fuel ar1 body hi1 hus1 hmem1 (hbody.mono (hext0.trans hext1)) hnl.2
            rcases hr2 : exprInstLevelsCore wm lvlBase lvlLen epoch false fuel ar1 body with ⟨ar2, b'⟩
            rw [hr2] at hih2; dsimp only at hih2 ⊢
            obtain ⟨hext2, hi2, hmem2, hok2⟩ := hih2
            cases hs2 : isSentinel32 b' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨(hext0.trans hext1).trans hext2, hi2, fun _ => hmem2 rfl, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨Body', hb'D, hb'Eq⟩ := hok2 hs2
              cases hpwv : pwCodeValid (pwCodeSubstFromBuf ar2 wm lvlBase lvlLen (a.exprPwCode e)) with
              | false =>
                simp only [Bool.not_false, ↓reduceIte]
                exact ⟨(hext0.trans hext1).trans hext2, hi2, fun _ => hmem2 rfl, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hus2 : WmLvlSliceDenotes ar2 wm lvlBase lvlLen us :=
                  ⟨hus1.1, hus1.2.1, fun j hjj => (hus1.2.2 j hjj).mono hext2⟩
                have hpwEq := pwCodeSubstFromBuf_sound ar2 wm lvlBase lvlLen (a.exprPwCode e)
                  hi2.lvlInv hus2 (pwCodeValid_of_substFromBuf_valid hpwv) hpwv
                have hml := mkLam_spec ar2 ty' b' (pwCodeSubstFromBuf ar2 wm lvlBase lvlLen (a.exprPwCode e))
                  epoch hi2 (hty'D.mono hext2) hb'D (pwCodeValid_lt_256 hpwv)
                have hmlM := mkLam_substMemo_eq ar2 ty' b' (pwCodeSubstFromBuf ar2 wm lvlBase lvlLen (a.exprPwCode e)) epoch
                rcases hr3 : ar2.mkLam ty' b' _ epoch with ⟨ar3, id⟩
                rw [hr3] at hml hmlM; dsimp only at hml hmlM ⊢
                exact exprInstMemo_finish isRoot (((hext0.trans hext1).trans hext2).trans hml.1) hml.2.1
                  ((hmem2 rfl).mono hml.1 hmlM.1 hmlM.2) heL
                  (fun hns => ⟨.lam Dom' Body' { pw := decodePwCode8 _ }, hml.2.2 hns, by
                    simp only [Expr.instantiateLevelParams, hpwEq]; exact .lam hty'Eq hb'Eq⟩)
      | @forallE _ dom body Dom Body hr ht ha0 ha1 hdom hbody =>
        have heP : ExprDenotes a e (.forallE Dom Body { pw := decodePwCode8 (a.exprPwCode e) }) := .forallE hr ht ha0 ha1 hdom hbody
        rw [ht, ha0, ha1]
        simp only [show (etagForallE == etagSort) = false by decide,
          show (etagForallE == etagConst1) = false by decide,
          show (etagForallE == etagConst) = false by decide,
          show (etagForallE != etagFVar) = true by decide,
          show (etagForallE != etagApp) = true by decide,
          show (etagForallE != etagLam) = true by decide,
          show (etagForallE != etagForallE) = false by decide, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hht : ((if !isRoot then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e (0 : UInt32)) else notFound32) != notFound32) with
        | true => simp only [↓reduceIte]; exact exprInstMemo_hit isRoot hi hmem heP hht
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte,
            show (etagForallE == etagFVar) = false by decide,
            show (etagForallE == etagApp) = false by decide,
            show (etagForallE == etagLam) = false by decide,
            show (etagForallE == etagForallE) = true by decide, ↓reduceIte]
          have ⟨hext0, hi0, hmem0⟩ := exprInstMemo_enter isRoot a us hi hmem
          let aCur := if isRoot then a.beginSubstMemo else a
          have hus0 : WmLvlSliceDenotes aCur wm lvlBase lvlLen us :=
            ⟨hus.1, hus.2.1, fun j hjj => (hus.2.2 j hjj).mono hext0⟩
          have hih1 := exprInstLevelsCore_sound wm lvlBase lvlLen epoch false fuel aCur dom hi0 hus0 (fun _ => hmem0) (hdom.mono hext0) hnl.1
          rcases hr1 : exprInstLevelsCore wm lvlBase lvlLen epoch false fuel aCur dom with ⟨ar1, ty'⟩
          rw [hr1] at hih1; dsimp only at hih1 ⊢
          obtain ⟨hext1, hi1, hmem1, hok1⟩ := hih1
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext0.trans hext1, hi1, fun _ => hmem1 rfl, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨Dom', hty'D, hty'Eq⟩ := hok1 hs1
            have hus1 : WmLvlSliceDenotes ar1 wm lvlBase lvlLen us :=
              ⟨hus0.1, hus0.2.1, fun j hjj => (hus0.2.2 j hjj).mono hext1⟩
            have hih2 := exprInstLevelsCore_sound wm lvlBase lvlLen epoch false fuel ar1 body hi1 hus1 hmem1 (hbody.mono (hext0.trans hext1)) hnl.2
            rcases hr2 : exprInstLevelsCore wm lvlBase lvlLen epoch false fuel ar1 body with ⟨ar2, b'⟩
            rw [hr2] at hih2; dsimp only at hih2 ⊢
            obtain ⟨hext2, hi2, hmem2, hok2⟩ := hih2
            cases hs2 : isSentinel32 b' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨(hext0.trans hext1).trans hext2, hi2, fun _ => hmem2 rfl, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨Body', hb'D, hb'Eq⟩ := hok2 hs2
              cases hpwv : pwCodeValid (pwCodeSubstFromBuf ar2 wm lvlBase lvlLen (a.exprPwCode e)) with
              | false =>
                simp only [Bool.not_false, ↓reduceIte]
                exact ⟨(hext0.trans hext1).trans hext2, hi2, fun _ => hmem2 rfl, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hus2 : WmLvlSliceDenotes ar2 wm lvlBase lvlLen us :=
                  ⟨hus1.1, hus1.2.1, fun j hjj => (hus1.2.2 j hjj).mono hext2⟩
                have hpwEq := pwCodeSubstFromBuf_sound ar2 wm lvlBase lvlLen (a.exprPwCode e)
                  hi2.lvlInv hus2 (pwCodeValid_of_substFromBuf_valid hpwv) hpwv
                have hmf := mkForallE_spec ar2 ty' b' (pwCodeSubstFromBuf ar2 wm lvlBase lvlLen (a.exprPwCode e))
                  epoch hi2 (hty'D.mono hext2) hb'D (pwCodeValid_lt_256 hpwv)
                have hmfM := mkForallE_substMemo_eq ar2 ty' b' (pwCodeSubstFromBuf ar2 wm lvlBase lvlLen (a.exprPwCode e)) epoch
                rcases hr3 : ar2.mkForallE ty' b' _ epoch with ⟨ar3, id⟩
                rw [hr3] at hmf hmfM; dsimp only at hmf hmfM ⊢
                exact exprInstMemo_finish isRoot (((hext0.trans hext1).trans hext2).trans hmf.1) hmf.2.1
                  ((hmem2 rfl).mono hmf.1 hmfM.1 hmfM.2) heP
                  (fun hns => ⟨.forallE Dom' Body' { pw := decodePwCode8 _ }, hmf.2.2 hns, by
                    simp only [Expr.instantiateLevelParams, hpwEq]; exact .forallE hty'Eq hb'Eq⟩)
      | @proj _ scid ex fidx sub Sub hr ht ha0 ha1 hex hx0 hx1 hsub =>
        have heJ : ExprDenotes a e (.proj (a.env.keyOfCid scid) fidx.toNat Sub) := .proj hr ht ha0 ha1 hex hx0 hx1 hsub
        rw [ht, ha0, ha1]
        simp only [show (etagProj == etagSort) = false by decide,
          show (etagProj == etagConst1) = false by decide,
          show (etagProj == etagConst) = false by decide,
          show (etagProj != etagFVar) = true by decide,
          show (etagProj != etagApp) = true by decide,
          show (etagProj != etagLam) = true by decide,
          show (etagProj != etagForallE) = true by decide,
          show (etagProj != etagLetE) = true by decide,
          show (etagProj != etagProj) = false by decide, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        cases hht : ((if !isRoot then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e (0 : UInt32)) else notFound32) != notFound32) with
        | true => simp only [↓reduceIte]; exact exprInstMemo_hit isRoot hi hmem heJ hht
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte,
            show (etagProj == etagFVar) = false by decide,
            show (etagProj == etagApp) = false by decide,
            show (etagProj == etagLam) = false by decide,
            show (etagProj == etagForallE) = false by decide,
            show (etagProj == etagLetE) = false by decide, ↓reduceIte]
          have ⟨hext0, hi0, hmem0⟩ := exprInstMemo_enter isRoot a us hi hmem
          let aCur := if isRoot then a.beginSubstMemo else a
          rw [hext0.extra0At_eq hex, hext0.extra1At_eq hex, hx0, hx1]
          have hus0 : WmLvlSliceDenotes aCur wm lvlBase lvlLen us :=
            ⟨hus.1, hus.2.1, fun j hjj => (hus.2.2 j hjj).mono hext0⟩
          have hih := exprInstLevelsCore_sound wm lvlBase lvlLen epoch false fuel aCur sub hi0 hus0 (fun _ => hmem0) (hsub.mono hext0) hnl
          rcases hr1 : exprInstLevelsCore wm lvlBase lvlLen epoch false fuel aCur sub with ⟨ar1, sub'⟩
          rw [hr1] at hih; dsimp only at hih ⊢
          obtain ⟨hext1, hi1, hmem1, hok1⟩ := hih
          cases hs1 : isSentinel32 sub' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext0.trans hext1, hi1, fun _ => hmem1 rfl, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨Sub', hsub'D, hsub'Eq⟩ := hok1 hs1
            have hmp := mkProj_spec ar1 scid fidx sub' epoch hi1 hsub'D
            have hmpM := mkProj_substMemo_eq ar1 scid fidx sub' epoch
            rcases hr2 : ar1.mkProj scid fidx sub' epoch with ⟨ar2, id⟩
            rw [hr2] at hmp hmpM; dsimp only at hmp hmpM ⊢
            exact exprInstMemo_finish isRoot ((hext0.trans hext1).trans hmp.1) hmp.2.1
              ((hmem1 rfl).mono hmp.1 hmpM.1 hmpM.2) heJ
              (fun hns => ⟨.proj (a.env.keyOfCid scid) fidx.toNat Sub', by rw [← (hext0.trans hext1).env_eq_get]; exact hmp.2.2 hns, .proj hsub'Eq⟩)

theorem exprInstLevels_sound (wm : WmArea) (lvlBase lvlLen epoch : UInt32) {us : List Level}
    (fuel : Nat) (a : ConIxArena) (e : ExprId) {E : Expr .anon}
    (hi : ArenaInv a) (hus : WmLvlSliceDenotes a wm lvlBase lvlLen us)
    (he : ExprDenotes a e E) (hnl : NoLetE E) :
    let (a', r) := exprInstLevels wm lvlBase lvlLen epoch fuel a e
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isSentinel32 r = false →
      ∃ E', ExprDenotes a' r E' ∧
        LevelEquivExpr (E.instantiateLevelParams (List.range us.length) us) E') := by
  have h := exprInstLevelsCore_sound wm lvlBase lvlLen epoch true fuel a e hi hus (fun hc => Bool.noConfusion hc) he hnl
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-! ### `wmInstEnv`, `wmInst1`, & `wmAbstract1` Soundness -/

/-- `wm.envExprs[envBase .. envBase + envLen)` denotes the closed replacement list `vs`
with `vs[0]` at the top (`envBase + envLen - 1`) and `vs[k]` at `envBase + envLen - 1 - k`. -/
@[expose] def WmEnvSliceDenotes (a : ConIxArena) (wm : WmArea) (envBase envLen : UInt32)
    (vs : List (Expr .anon)) : Prop :=
  vs.length = envLen.toNat ∧
  envBase.toNat + envLen.toNat ≤ wm.envSp.toNat ∧
  ∀ (k : Nat) (hk : k < vs.length),
    ExprDenotes a (wm.envAt (envBase + envLen - (1 : UInt32) - UInt32.ofNat k)) vs[k] ∧
    vs[k].bvarBound = 0

theorem WmEnvSliceDenotes.mono {a a' : ConIxArena} (hext : ArenaExt a a')
    {wm : WmArea} {envBase envLen : UInt32} {vs : List (Expr .anon)}
    (h : WmEnvSliceDenotes a wm envBase envLen vs) :
    WmEnvSliceDenotes a' wm envBase envLen vs :=
  ⟨h.1, h.2.1, fun k hk => ⟨(h.2.2 k hk).1.mono hext, (h.2.2 k hk).2⟩⟩

theorem instantiateList_nil : ∀ (e : Expr .anon) (d : Nat), e.instantiateList [] d = e
  | .bvar i, d => by
    rw [Expr.instantiateList]
    by_cases h : i < d <;> simp [h]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by rw [Expr.instantiateList]
  | .app f x, d => by rw [Expr.instantiateList, instantiateList_nil f d, instantiateList_nil x d]
  | .lam t b _, d => by rw [Expr.instantiateList, instantiateList_nil t d, instantiateList_nil b (d + 1)]
  | .forallE t b _, d => by rw [Expr.instantiateList, instantiateList_nil t d, instantiateList_nil b (d + 1)]
  | .letE t v b _, d => by
    rw [Expr.instantiateList, instantiateList_nil t d, instantiateList_nil v d, instantiateList_nil b (d + 1)]
  | .proj _ _ s, d => by rw [Expr.instantiateList, instantiateList_nil s d]

private theorem instantiateList_singleton_closed {v : Expr .anon} (hv : v.bvarBound = 0) :
    ∀ (e : Expr .anon) (d : Nat), e.instantiateList [v] d = e.instantiate1 v d
  | .bvar i, d => by
    rw [Expr.instantiateList, Expr.instantiate1]
    by_cases hlt : i < d
    · simp [hlt, show i ≠ d by omega, show ¬(i > d) by omega]
    · by_cases heq : i = d
      · subst heq; simp [show i - i = 0 by omega, Expr.instantiateList_of_bvarBound_le v [] i (by omega)]
      · simp [hlt, heq, show ¬(i - d < 1) by omega, show i > d by omega]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by rw [Expr.instantiateList, Expr.instantiate1]
  | .app f x, d => by
    rw [Expr.instantiateList, Expr.instantiate1,
        instantiateList_singleton_closed hv f d, instantiateList_singleton_closed hv x d]
  | .lam t b _, d => by
    rw [Expr.instantiateList, Expr.instantiate1,
        instantiateList_singleton_closed hv t d, instantiateList_singleton_closed hv b (d + 1)]
  | .forallE t b _, d => by
    rw [Expr.instantiateList, Expr.instantiate1,
        instantiateList_singleton_closed hv t d, instantiateList_singleton_closed hv b (d + 1)]
  | .letE t v' b _, d => by
    rw [Expr.instantiateList, Expr.instantiate1,
        instantiateList_singleton_closed hv t d, instantiateList_singleton_closed hv v' d,
        instantiateList_singleton_closed hv b (d + 1)]
  | .proj _ _ s, d => by
    rw [Expr.instantiateList, Expr.instantiate1, instantiateList_singleton_closed hv s d]

private def WmInstMemoPred (a : ConIxArena) (vs : List (Expr .anon)) :
    UInt64 → UInt32 → UInt32 → UInt32 → Prop :=
  fun k v _ _ =>
    ∃ (e0 depth0 : UInt32) (E0 : Expr .anon),
      k = packPair30 e0 depth0 ∧
      depth0.toNat < 2 ^ 30 ∧
      ExprDenotes a e0 E0 ∧
      ExprDenotes a v (E0.instantiateList vs depth0.toNat)

private def WmInstMemoInv (a : ConIxArena) (vs : List (Expr .anon)) : Prop :=
  a.scratchExprs.substMemo.Inv (WmInstMemoPred a vs) a.scratchExprs.substEpoch

private theorem WmInstMemoInv.mono {a a' : ConIxArena} {vs : List (Expr .anon)}
    (hext : ArenaExt a a')
    (hsm : a'.scratchExprs.substMemo = a.scratchExprs.substMemo)
    (hse : a'.scratchExprs.substEpoch = a.scratchExprs.substEpoch)
    (h : WmInstMemoInv a vs) : WmInstMemoInv a' vs := by
  unfold WmInstMemoInv at h ⊢
  rw [hsm, hse]
  refine ⟨h.1, h.2.1, fun i hi hst => ?_⟩
  obtain ⟨e0, d0, E0, hk, hd0, he0, hv⟩ := h.2.2 i hi hst
  exact ⟨e0, d0, E0, hk, hd0, he0.mono hext, hv.mono hext⟩

private theorem wmInstMemo_enter (isRoot : Bool) (a : ConIxArena) (vs : List (Expr .anon))
    (hi : ArenaInv a) (hmem : isRoot = false → WmInstMemoInv a vs) :
    let aCur := if isRoot then a.beginSubstMemo else a
    ArenaExt a aCur ∧ ArenaInv aCur ∧ WmInstMemoInv aCur vs := by
  cases isRoot with
  | true =>
    simp only [↓reduceIte]
    exact beginSubstMemo_spec a hi (WmInstMemoPred a.beginSubstMemo vs)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨ArenaExt.refl _, hi, hmem rfl⟩

private theorem wmInstMemo_finish (isRoot : Bool) {a ar : ConIxArena} {vs : List (Expr .anon)} {depth e res : ExprId} {E : Expr .anon}
    (hextA : ArenaExt a ar) (hiA : ArenaInv ar) (hmemA : WmInstMemoInv ar vs)
    (he : ExprDenotes a e E)
    (hokA : isSentinel32 res = false → ExprDenotes ar res (E.instantiateList vs depth.toNat)) :
    let p := substMemoFinish (!isRoot && u32Lt depth (0x40000000 : UInt32)) (packPair30 e depth) ar res
    ArenaExt a p.1 ∧ ArenaInv p.1 ∧ (isRoot = false → WmInstMemoInv p.1 vs) ∧
    (isSentinel32 p.2 = false → ExprDenotes p.1 p.2 (E.instantiateList vs depth.toNat)) := by
  unfold substMemoFinish
  cases isRoot with
  | true =>
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hextA, hiA, fun h => Bool.noConfusion h, hokA⟩
  | false =>
    simp only [Bool.not_false, Bool.true_and]
    cases hcm : (u32Lt depth (0x40000000 : UInt32) && !isSentinel32 res) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hextA, hiA, fun _ => hmemA, hokA⟩
    | true =>
      simp only [↓reduceIte]
      have ⟨hcmD, hnsR⟩ := (Bool.and_eq_true _ _).mp hcm
      have hdLt : depth.toNat < 2 ^ 30 := by
        have := (u32Lt_eq_true _ _).mp hcmD
        have h4 : (0x40000000 : UInt32).toNat = 2 ^ 30 := by decide
        omega
      have hnsF : isSentinel32 res = false := by cases h : isSentinel32 res with | false => rfl | true => rw [h] at hnsR; simp at hnsR
      have hresD := hokA hnsF
      have hput := substMemoPut_spec ar hiA hmemA (packPair30 e depth) res
        (fun _ _ => ⟨e, depth, E, packPair30_and_keyMask63 e depth, hdLt, he.mono hextA, hresD⟩)
      exact ⟨hextA.trans hput.1, hput.2.1,
             fun _ => ⟨hput.2.2.1, hput.2.2.2.1, fun i hi0 hst => by
               obtain ⟨e0, d0, E0, hk, hd0, he0, hv⟩ := hput.2.2.2.2 i hi0 hst
               exact ⟨e0, d0, E0, hk, hd0, he0.mono hput.1, hv.mono hput.1⟩⟩,
             fun _ => hresD.mono hput.1⟩

private theorem wmInstMemo_hit (isRoot : Bool) {a : ConIxArena} {vs : List (Expr .anon)} {depth e : ExprId} {E : Expr .anon}
    (hi : ArenaInv a) (hmem : isRoot = false → WmInstMemoInv a vs) (he : ExprDenotes a e E)
    (hne : ((if !isRoot && u32Lt depth (0x40000000 : UInt32) then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e depth) else notFound32) != notFound32) = true) :
    let aCur := if isRoot then a.beginSubstMemo else a
    let hit := if !isRoot && u32Lt depth (0x40000000 : UInt32) then aCur.substMemoGet (packPair30 e depth) else notFound32
    ArenaExt a aCur ∧ ArenaInv aCur ∧ (isRoot = false → WmInstMemoInv aCur vs) ∧
    (isSentinel32 hit = false → ExprDenotes aCur hit (E.instantiateList vs depth.toNat)) := by
  cases isRoot with
  | true =>
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hne
    exact absurd hne (by decide)
  | false =>
    simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    have hm := hmem rfl
    cases hcmD : u32Lt depth (0x40000000 : UInt32) with
    | false =>
      simp only [hcmD, Bool.false_eq_true, ↓reduceIte] at hne
      exact absurd hne (by decide)
    | true =>
      simp only [hcmD, ↓reduceIte] at hne ⊢
      have hdLt : depth.toNat < 2 ^ 30 := by
        have := (u32Lt_eq_true _ _).mp hcmD
        have h4 : (0x40000000 : UInt32).toNat = 2 ^ 30 := by decide
        omega
      have hne' : a.scratchExprs.substMemo.getSessionRaw (packPair30 e depth) a.scratchExprs.substEpoch ≠ notFound32 :=
        (bneU32_eq_true _ _).mp hne
      obtain ⟨_, _, e0, d0, E0, hk, hd0, he0, hv⟩ := EpochMap64.getSessionRaw_sound hm (packPair30 e depth) hne'
      rw [packPair30_and_keyMask63] at hk
      have ⟨hmE, hmD⟩ := packPair30_mag_eq_mr hk
      rw [u32_and_handleMag_eq_of_lt_mr hdLt, u32_and_handleMag_eq_of_lt_mr hd0] at hmD
      subst hmD
      have hEeq : E0 = E := (exprDenotes_of_mag_eq_mr hi he0 he.real hmE.symm).det he
      subst hEeq
      exact ⟨ArenaExt.refl _, hi, fun _ => hm, fun _ => hv⟩

private theorem wmInstEnvCore_sound (wm : WmArea) (envBase envLen epoch : UInt32) {vs : List (Expr .anon)} :
    ∀ (isRoot : Bool) (fuel : Nat) (a : ConIxArena) (depth : UInt32) (e : ExprId) {E : Expr .anon},
      ArenaInv a → WmEnvSliceDenotes a wm envBase envLen vs →
      (isRoot = false → WmInstMemoInv a vs) →
      ExprDenotes a e E → depth.toNat + fuel < 2 ^ 32 →
      let (a', r) := wmInstEnvCore wm envBase envLen epoch isRoot fuel a depth e
      ArenaExt a a' ∧ ArenaInv a' ∧ (isRoot = false → WmInstMemoInv a' vs) ∧
      (isSentinel32 r = false → ExprDenotes a' r (E.instantiateList vs depth.toNat))
  | _, 0, a, _, _, _, hi, _, hmem, _, _ => by
    unfold wmInstEnvCore; dsimp only
    exact ⟨ArenaExt.refl _, hi, hmem, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
  | isRoot, fuel + 1, a, depth, e, E, hi, hvs, hmem, he, hdBound => by
    unfold wmInstEnvCore
    cases h0 : (isRoot && envLen == (0 : UInt32)) with
    | true =>
      simp only [↓reduceIte]
      have ⟨_, hlenZ⟩ := (Bool.and_eq_true _ _).mp h0
      refine ⟨ArenaExt.refl _, hi, hmem, fun _ => ?_⟩
      have hlen0 : vs.length = 0 := by
        rw [hvs.1]; exact congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hlenZ)
      have hnil : vs = [] := List.eq_nil_of_length_eq_zero hlen0
      subst hnil; rw [instantiateList_nil]; exact he
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hbvb : (a.exprBVarBound e != bvarSat16 && u32Le (a.exprBVarBound e) depth) with
      | true =>
        simp only [show (infoBVarBound (a.exprInfo e) != bvarSat16 && u32Le (infoBVarBound (a.exprInfo e)) depth) = true from hbvb, ↓reduceIte]
        have ⟨hne, hle⟩ := (Bool.and_eq_true _ _).mp hbvb
        have hbd : E.bvarBound ≤ depth.toNat :=
          Nat.le_trans ((hi.metaOk he).bvb ((bneU32_eq_true _ _).mp hne)) ((u32Le_eq_true _ _).mp hle)
        rw [Expr.instantiateList_of_bvarBound_le E vs depth.toNat hbd]
        exact ⟨ArenaExt.refl _, hi, hmem, fun _ => he⟩
      | false =>
        simp only [show (infoBVarBound (a.exprInfo e) != bvarSat16 && u32Le (infoBVarBound (a.exprInfo e)) depth) = false from hbvb,
          Bool.false_eq_true, ↓reduceIte,
          show infoTag (a.exprInfo e) = a.exprTag e from rfl,
          show infoPwCode (a.exprInfo e) = a.exprPwCode e from rfl]
        have hdSucc : (depth + (1 : UInt32)).toNat = depth.toNat + 1 := by
          rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        cases he with
        | @bvar _ idx hr ht ha0 =>
          rw [ht, ha0]
          simp only [show (etagBVar == etagBVar) = true by decide, ↓reduceIte]
          cases hlt : u32Lt idx depth with
          | true =>
            simp only [↓reduceIte]
            have hilt : idx.toNat < depth.toNat := (u32Lt_eq_true _ _).mp hlt
            rw [Expr.instantiateList]; simp only [hilt, ↓reduceIte]
            exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .bvar hr ht ha0⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hge : depth.toNat ≤ idx.toNat := by
              by_cases h0 : depth.toNat ≤ idx.toNat
              · exact h0
              · exfalso; rw [(u32Lt_eq_true _ _).mpr (by omega)] at hlt; exact Bool.noConfusion hlt
            have hrelN : (idx - depth).toNat = idx.toNat - depth.toNat := u32_sub_toNat hge
            have hidxLt := UInt32.toNat_lt idx
            cases hrl : u32Lt (idx - depth) envLen with
            | true =>
              simp only [↓reduceIte]
              have hrlt : idx.toNat - depth.toNat < vs.length := by
                rw [hvs.1, ← hrelN]; exact (u32Lt_eq_true _ _).mp hrl
              have hrelEq : UInt32.ofNat (idx.toNat - depth.toNat) = idx - depth :=
                u32_eq_of_toNat_eq (by rw [u32_ofNat_toNat (by omega), hrelN])
              rw [Expr.instantiateList]
              simp only [show ¬(idx.toNat < depth.toNat) by omega, hrlt, ↓reduceIte, ↓reduceDIte]
              have ⟨hrepD, hrepCl⟩ := hvs.2.2 (idx.toNat - depth.toNat) hrlt
              rw [Expr.instantiateList_of_bvarBound_le _ _ _ (by omega), ← hrelEq]
              exact ⟨ArenaExt.refl _, hi, hmem, fun _ => hrepD⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hrge : envLen.toNat ≤ idx.toNat - depth.toNat := by
                by_cases h0 : envLen.toNat ≤ idx.toNat - depth.toNat
                · exact h0
                · exfalso; rw [(u32Lt_eq_true _ _).mpr (by omega)] at hrl; exact Bool.noConfusion hrl
              have hnge : ¬ (idx.toNat - depth.toNat < vs.length) := by rw [hvs.1]; omega
              rw [Expr.instantiateList]
              simp only [show ¬(idx.toNat < depth.toNat) by omega, hnge, ↓reduceIte, ↓reduceDIte]
              have hsubN : (idx - envLen).toNat = idx.toNat - envLen.toNat := u32_sub_toNat (by omega)
              rw [hvs.1, ← hsubN]
              have hmb := mkBVar_spec a (idx - envLen) epoch hi
              have hmbM := mkBVar_substMemo_eq a (idx - envLen) epoch
              rcases hr0 : a.mkBVar (idx - envLen) epoch with ⟨ar0, id0⟩
              rw [hr0] at hmb hmbM; dsimp only at hmb hmbM ⊢
              exact ⟨hmb.1, hmb.2.1, fun hf => (hmem hf).mono hmb.1 hmbM.1 hmbM.2, hmb.2.2⟩
        | fvar hr ht ha0 ha1 hty =>
          rw [ht]
          simp only [show (etagFVar == etagBVar) = false by decide,
            show (etagFVar != etagApp) = true by decide,
            show (etagFVar != etagLam) = true by decide,
            show (etagFVar != etagForallE) = true by decide,
            show (etagFVar != etagLetE) = true by decide,
            show (etagFVar != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .fvar hr ht ha0 ha1 hty⟩
        | sort hr ht ha0 hu =>
          rw [ht]
          simp only [show (etagSort == etagBVar) = false by decide,
            show (etagSort != etagApp) = true by decide,
            show (etagSort != etagLam) = true by decide,
            show (etagSort != etagForallE) = true by decide,
            show (etagSort != etagLetE) = true by decide,
            show (etagSort != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .sort hr ht ha0 hu⟩
        | const0 hr ht ha0 =>
          rw [ht]
          simp only [show (etagConst0 == etagBVar) = false by decide,
            show (etagConst0 != etagApp) = true by decide,
            show (etagConst0 != etagLam) = true by decide,
            show (etagConst0 != etagForallE) = true by decide,
            show (etagConst0 != etagLetE) = true by decide,
            show (etagConst0 != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .const0 hr ht ha0⟩
        | const1 hr ht ha0 ha1 hu =>
          rw [ht]
          simp only [show (etagConst1 == etagBVar) = false by decide,
            show (etagConst1 != etagApp) = true by decide,
            show (etagConst1 != etagLam) = true by decide,
            show (etagConst1 != etagForallE) = true by decide,
            show (etagConst1 != etagLetE) = true by decide,
            show (etagConst1 != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .const1 hr ht ha0 ha1 hu⟩
        | const hr ht ha0 ha1 hsl hlen hus =>
          rw [ht]
          simp only [show (etagConst == etagBVar) = false by decide,
            show (etagConst != etagApp) = true by decide,
            show (etagConst != etagLam) = true by decide,
            show (etagConst != etagForallE) = true by decide,
            show (etagConst != etagLetE) = true by decide,
            show (etagConst != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .const hr ht ha0 ha1 hsl hlen hus⟩
        | natImm hr ht ha0 ha1 =>
          rw [ht]
          simp only [show (etagNatImm == etagBVar) = false by decide,
            show (etagNatImm != etagApp) = true by decide,
            show (etagNatImm != etagLam) = true by decide,
            show (etagNatImm != etagForallE) = true by decide,
            show (etagNatImm != etagLetE) = true by decide,
            show (etagNatImm != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .natImm hr ht ha0 ha1⟩
        | natBig hr ht ha0 hnat =>
          rw [ht]
          simp only [show (etagNatBig == etagBVar) = false by decide,
            show (etagNatBig != etagApp) = true by decide,
            show (etagNatBig != etagLam) = true by decide,
            show (etagNatBig != etagForallE) = true by decide,
            show (etagNatBig != etagLetE) = true by decide,
            show (etagNatBig != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .natBig hr ht ha0 hnat⟩
        | strLit hr ht ha0 ha1 hstr =>
          rw [ht]
          simp only [show (etagStrLit == etagBVar) = false by decide,
            show (etagStrLit != etagApp) = true by decide,
            show (etagStrLit != etagLam) = true by decide,
            show (etagStrLit != etagForallE) = true by decide,
            show (etagStrLit != etagLetE) = true by decide,
            show (etagStrLit != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .strLit hr ht ha0 ha1 hstr⟩
        | @app _ f x F X hr ht ha0 ha1 hf hx =>
          have heOrig : ExprDenotes a e (.app F X) := .app hr ht ha0 ha1 hf hx
          rw [ht, ha0, ha1]
          simp only [show (etagApp == etagBVar) = false by decide,
            show (etagApp != etagApp) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          cases hht : ((if !isRoot && u32Lt depth (0x40000000 : UInt32) then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e depth) else notFound32) != notFound32) with
          | true => simp only [↓reduceIte]; exact wmInstMemo_hit isRoot hi hmem heOrig hht
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte,
              show (etagApp == etagApp) = true by decide, ↓reduceIte]
            have ⟨hext0, hi0, hmem0⟩ := wmInstMemo_enter isRoot a vs hi hmem
            let aCur := if isRoot then a.beginSubstMemo else a
            have hih1 := wmInstEnvCore_sound wm envBase envLen epoch false fuel aCur depth f hi0 (hvs.mono hext0) (fun _ => hmem0) (hf.mono hext0) (by omega)
            rcases hr1 : wmInstEnvCore wm envBase envLen epoch false fuel aCur depth f with ⟨ar1, f'⟩
            rw [hr1] at hih1; dsimp only at hih1 ⊢
            obtain ⟨hext1, hi1, hmem1, hok1⟩ := hih1
            cases hs1 : isSentinel32 f' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨hext0.trans hext1, hi1, fun _ => hmem1 rfl, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hf'D := hok1 hs1
              have hih2 := wmInstEnvCore_sound wm envBase envLen epoch false fuel ar1 depth x hi1 (hvs.mono (hext0.trans hext1)) hmem1 (hx.mono (hext0.trans hext1)) (by omega)
              rcases hr2 : wmInstEnvCore wm envBase envLen epoch false fuel ar1 depth x with ⟨ar2, x'⟩
              rw [hr2] at hih2; dsimp only at hih2 ⊢
              obtain ⟨hext2, hi2, hmem2, hok2⟩ := hih2
              cases hs2 : isSentinel32 x' with
              | true =>
                simp only [↓reduceIte]
                exact ⟨(hext0.trans hext1).trans hext2, hi2, fun _ => hmem2 rfl, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hx'D := hok2 hs2
                have hext012 := (hext0.trans hext1).trans hext2
                cases hsame : (f' == f && x' == x) with
                | true =>
                  simp only [↓reduceIte]
                  have ⟨hfEq, hxEq⟩ := (Bool.and_eq_true _ _).mp hsame
                  obtain rfl := (beqU32_eq_true _ _).mp hfEq
                  obtain rfl := (beqU32_eq_true _ _).mp hxEq
                  have hF : F = F.instantiateList vs depth.toNat := (hf.mono hext012).det (hf'D.mono hext2)
                  have hX : X = X.instantiateList vs depth.toNat := (hx.mono hext012).det hx'D
                  exact wmInstMemo_finish isRoot hext012 hi2 (hmem2 rfl) heOrig (fun _ => by
                    rw [Expr.instantiateList, ← hF, ← hX]; exact heOrig.mono hext012)
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hma := mkApp_spec ar2 f' x' epoch hi2 (hf'D.mono hext2) hx'D
                  have hmaM := mkApp_substMemo_eq ar2 f' x' epoch
                  rcases hr3 : ar2.mkApp f' x' epoch with ⟨ar3, id⟩
                  rw [hr3] at hma hmaM; dsimp only at hma hmaM ⊢
                  exact wmInstMemo_finish isRoot (hext012.trans hma.1) hma.2.1 ((hmem2 rfl).mono hma.1 hmaM.1 hmaM.2) heOrig
                    (fun hns => by rw [Expr.instantiateList]; exact hma.2.2 hns)
        | @lam _ dom body Dom Body hr ht ha0 ha1 hdom hbody =>
          have heOrig : ExprDenotes a e (.lam Dom Body { pw := decodePwCode8 (a.exprPwCode e) }) :=
            .lam hr ht ha0 ha1 hdom hbody
          rw [ht, ha0, ha1]
          simp only [show (etagLam == etagBVar) = false by decide,
            show (etagLam != etagApp) = true by decide,
            show (etagLam != etagLam) = false by decide, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          cases hht : ((if !isRoot && u32Lt depth (0x40000000 : UInt32) then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e depth) else notFound32) != notFound32) with
          | true => simp only [↓reduceIte]; exact wmInstMemo_hit isRoot hi hmem heOrig hht
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte,
              show (etagLam == etagApp) = false by decide,
              show (etagLam == etagLam) = true by decide, ↓reduceIte]
            have ⟨hext0, hi0, hmem0⟩ := wmInstMemo_enter isRoot a vs hi hmem
            let aCur := if isRoot then a.beginSubstMemo else a
            have hih1 := wmInstEnvCore_sound wm envBase envLen epoch false fuel aCur depth dom hi0 (hvs.mono hext0) (fun _ => hmem0) (hdom.mono hext0) (by omega)
            rcases hr1 : wmInstEnvCore wm envBase envLen epoch false fuel aCur depth dom with ⟨ar1, ty'⟩
            rw [hr1] at hih1; dsimp only at hih1 ⊢
            obtain ⟨hext1, hi1, hmem1, hok1⟩ := hih1
            cases hs1 : isSentinel32 ty' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨hext0.trans hext1, hi1, fun _ => hmem1 rfl, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hty'D := hok1 hs1
              have hih2 := wmInstEnvCore_sound wm envBase envLen epoch false fuel ar1 (depth + (1 : UInt32)) body
                hi1 (hvs.mono (hext0.trans hext1)) hmem1 (hbody.mono (hext0.trans hext1)) (by omega)
              rcases hr2 : wmInstEnvCore wm envBase envLen epoch false fuel ar1 (depth + (1 : UInt32)) body with ⟨ar2, b'⟩
              rw [hr2] at hih2; dsimp only at hih2 ⊢
              obtain ⟨hext2, hi2, hmem2, hok2⟩ := hih2
              cases hs2 : isSentinel32 b' with
              | true =>
                simp only [↓reduceIte]
                exact ⟨(hext0.trans hext1).trans hext2, hi2, fun _ => hmem2 rfl, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hb'D := hok2 hs2
                rw [hdSucc] at hb'D
                have hext012 := (hext0.trans hext1).trans hext2
                cases hsame : (ty' == dom && b' == body) with
                | true =>
                  simp only [↓reduceIte]
                  have ⟨htEq, hbEq⟩ := (Bool.and_eq_true _ _).mp hsame
                  obtain rfl := (beqU32_eq_true _ _).mp htEq
                  obtain rfl := (beqU32_eq_true _ _).mp hbEq
                  have hD : Dom = Dom.instantiateList vs depth.toNat := (hdom.mono hext012).det (hty'D.mono hext2)
                  have hB : Body = Body.instantiateList vs (depth.toNat + 1) := (hbody.mono hext012).det hb'D
                  exact wmInstMemo_finish isRoot hext012 hi2 (hmem2 rfl) heOrig (fun _ => by
                    rw [Expr.instantiateList, ← hD, ← hB]; exact heOrig.mono hext012)
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hpwLt : (a.exprPwCode e).toNat < 256 := by
                    unfold ConIxArena.exprPwCode infoPwCode
                    have : ((a.exprInfo e >>> (8 : UInt32)) &&& (0xFF : UInt32)).toNat ≤ (0xFF : UInt32).toNat := by
                      rw [UInt32.toNat_and]; exact Nat.and_le_right
                    have hff : (0xFF : UInt32).toNat = 255 := by decide
                    omega
                  have hml := mkLam_spec ar2 ty' b' (a.exprPwCode e) epoch hi2 (hty'D.mono hext2) hb'D hpwLt
                  have hmlM := mkLam_substMemo_eq ar2 ty' b' (a.exprPwCode e) epoch
                  rcases hr3 : ar2.mkLam ty' b' (a.exprPwCode e) epoch with ⟨ar3, id⟩
                  rw [hr3] at hml hmlM; dsimp only at hml hmlM ⊢
                  exact wmInstMemo_finish isRoot (hext012.trans hml.1) hml.2.1 ((hmem2 rfl).mono hml.1 hmlM.1 hmlM.2) heOrig
                    (fun hns => by rw [Expr.instantiateList]; exact hml.2.2 hns)
        | @forallE _ dom body Dom Body hr ht ha0 ha1 hdom hbody =>
          have heOrig : ExprDenotes a e (.forallE Dom Body { pw := decodePwCode8 (a.exprPwCode e) }) :=
            .forallE hr ht ha0 ha1 hdom hbody
          rw [ht, ha0, ha1]
          simp only [show (etagForallE == etagBVar) = false by decide,
            show (etagForallE != etagApp) = true by decide,
            show (etagForallE != etagLam) = true by decide,
            show (etagForallE != etagForallE) = false by decide, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          cases hht : ((if !isRoot && u32Lt depth (0x40000000 : UInt32) then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e depth) else notFound32) != notFound32) with
          | true => simp only [↓reduceIte]; exact wmInstMemo_hit isRoot hi hmem heOrig hht
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte,
              show (etagForallE == etagApp) = false by decide,
              show (etagForallE == etagLam) = false by decide,
              show (etagForallE == etagForallE) = true by decide, ↓reduceIte]
            have ⟨hext0, hi0, hmem0⟩ := wmInstMemo_enter isRoot a vs hi hmem
            let aCur := if isRoot then a.beginSubstMemo else a
            have hih1 := wmInstEnvCore_sound wm envBase envLen epoch false fuel aCur depth dom hi0 (hvs.mono hext0) (fun _ => hmem0) (hdom.mono hext0) (by omega)
            rcases hr1 : wmInstEnvCore wm envBase envLen epoch false fuel aCur depth dom with ⟨ar1, ty'⟩
            rw [hr1] at hih1; dsimp only at hih1 ⊢
            obtain ⟨hext1, hi1, hmem1, hok1⟩ := hih1
            cases hs1 : isSentinel32 ty' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨hext0.trans hext1, hi1, fun _ => hmem1 rfl, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hty'D := hok1 hs1
              have hih2 := wmInstEnvCore_sound wm envBase envLen epoch false fuel ar1 (depth + (1 : UInt32)) body
                hi1 (hvs.mono (hext0.trans hext1)) hmem1 (hbody.mono (hext0.trans hext1)) (by omega)
              rcases hr2 : wmInstEnvCore wm envBase envLen epoch false fuel ar1 (depth + (1 : UInt32)) body with ⟨ar2, b'⟩
              rw [hr2] at hih2; dsimp only at hih2 ⊢
              obtain ⟨hext2, hi2, hmem2, hok2⟩ := hih2
              cases hs2 : isSentinel32 b' with
              | true =>
                simp only [↓reduceIte]
                exact ⟨(hext0.trans hext1).trans hext2, hi2, fun _ => hmem2 rfl, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hb'D := hok2 hs2
                rw [hdSucc] at hb'D
                have hext012 := (hext0.trans hext1).trans hext2
                cases hsame : (ty' == dom && b' == body) with
                | true =>
                  simp only [↓reduceIte]
                  have ⟨htEq, hbEq⟩ := (Bool.and_eq_true _ _).mp hsame
                  obtain rfl := (beqU32_eq_true _ _).mp htEq
                  obtain rfl := (beqU32_eq_true _ _).mp hbEq
                  have hD : Dom = Dom.instantiateList vs depth.toNat := (hdom.mono hext012).det (hty'D.mono hext2)
                  have hB : Body = Body.instantiateList vs (depth.toNat + 1) := (hbody.mono hext012).det hb'D
                  exact wmInstMemo_finish isRoot hext012 hi2 (hmem2 rfl) heOrig (fun _ => by
                    rw [Expr.instantiateList, ← hD, ← hB]; exact heOrig.mono hext012)
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hpwLt : (a.exprPwCode e).toNat < 256 := by
                    unfold ConIxArena.exprPwCode infoPwCode
                    have : ((a.exprInfo e >>> (8 : UInt32)) &&& (0xFF : UInt32)).toNat ≤ (0xFF : UInt32).toNat := by
                      rw [UInt32.toNat_and]; exact Nat.and_le_right
                    have hff : (0xFF : UInt32).toNat = 255 := by decide
                    omega
                  have hmf := mkForallE_spec ar2 ty' b' (a.exprPwCode e) epoch hi2 (hty'D.mono hext2) hb'D hpwLt
                  have hmfM := mkForallE_substMemo_eq ar2 ty' b' (a.exprPwCode e) epoch
                  rcases hr3 : ar2.mkForallE ty' b' (a.exprPwCode e) epoch with ⟨ar3, id⟩
                  rw [hr3] at hmf hmfM; dsimp only at hmf hmfM ⊢
                  exact wmInstMemo_finish isRoot (hext012.trans hmf.1) hmf.2.1 ((hmem2 rfl).mono hmf.1 hmfM.1 hmfM.2) heOrig
                    (fun hns => by rw [Expr.instantiateList]; exact hmf.2.2 hns)
        | @letE _ ty ex v0 b0 Ty V B hr ht ha0 ha1 hex hx0 hx1 hty hv hb =>
          have heOrig : ExprDenotes a e (.letE Ty V B { nonDep := false }) :=
            .letE hr ht ha0 ha1 hex hx0 hx1 hty hv hb
          rw [ht, ha0, ha1]
          simp only [show (etagLetE == etagBVar) = false by decide,
            show (etagLetE != etagApp) = true by decide,
            show (etagLetE != etagLam) = true by decide,
            show (etagLetE != etagForallE) = true by decide,
            show (etagLetE != etagLetE) = false by decide, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          cases hht : ((if !isRoot && u32Lt depth (0x40000000 : UInt32) then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e depth) else notFound32) != notFound32) with
          | true => simp only [↓reduceIte]; exact wmInstMemo_hit isRoot hi hmem heOrig hht
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte,
              show (etagLetE == etagApp) = false by decide,
              show (etagLetE == etagLam) = false by decide,
              show (etagLetE == etagForallE) = false by decide,
              show (etagLetE == etagLetE) = true by decide, ↓reduceIte]
            have ⟨hext0, hi0, hmem0⟩ := wmInstMemo_enter isRoot a vs hi hmem
            let aCur := if isRoot then a.beginSubstMemo else a
            rw [hext0.extra0At_eq hex, hext0.extra1At_eq hex, hx0, hx1]
            have hih1 := wmInstEnvCore_sound wm envBase envLen epoch false fuel aCur depth ty hi0 (hvs.mono hext0) (fun _ => hmem0) (hty.mono hext0) (by omega)
            rcases hr1 : wmInstEnvCore wm envBase envLen epoch false fuel aCur depth ty with ⟨ar1, ty'⟩
            rw [hr1] at hih1; dsimp only at hih1 ⊢
            obtain ⟨hext1, hi1, hmem1, hok1⟩ := hih1
            cases hs1 : isSentinel32 ty' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨hext0.trans hext1, hi1, fun _ => hmem1 rfl, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hty'D := hok1 hs1
              have hih2 := wmInstEnvCore_sound wm envBase envLen epoch false fuel ar1 depth v0 hi1 (hvs.mono (hext0.trans hext1)) hmem1 (hv.mono (hext0.trans hext1)) (by omega)
              rcases hr2 : wmInstEnvCore wm envBase envLen epoch false fuel ar1 depth v0 with ⟨ar2, v'⟩
              rw [hr2] at hih2; dsimp only at hih2 ⊢
              obtain ⟨hext2, hi2, hmem2, hok2⟩ := hih2
              cases hs2 : isSentinel32 v' with
              | true =>
                simp only [↓reduceIte]
                exact ⟨(hext0.trans hext1).trans hext2, hi2, fun _ => hmem2 rfl, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hv'D := hok2 hs2
                have hext012 := (hext0.trans hext1).trans hext2
                have hih3 := wmInstEnvCore_sound wm envBase envLen epoch false fuel ar2 (depth + (1 : UInt32)) b0
                  hi2 (hvs.mono hext012) hmem2 (hb.mono hext012) (by omega)
                rcases hr3 : wmInstEnvCore wm envBase envLen epoch false fuel ar2 (depth + (1 : UInt32)) b0 with ⟨ar3, b'⟩
                rw [hr3] at hih3; dsimp only at hih3 ⊢
                obtain ⟨hext3, hi3, hmem3, hok3⟩ := hih3
                cases hs3 : isSentinel32 b' with
                | true =>
                  simp only [↓reduceIte]
                  exact ⟨hext012.trans hext3, hi3, fun _ => hmem3 rfl, fun h => Bool.noConfusion (hs3.symm.trans h)⟩
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hb'D := hok3 hs3
                  rw [hdSucc] at hb'D
                  have hext0123 := hext012.trans hext3
                  cases hsame : (ty' == ty && v' == v0 && b' == b0) with
                  | true =>
                    simp only [↓reduceIte]
                    have ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp hsame
                    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
                    obtain rfl := (beqU32_eq_true _ _).mp h1
                    obtain rfl := (beqU32_eq_true _ _).mp h2
                    obtain rfl := (beqU32_eq_true _ _).mp h3
                    have hT := (hty.mono hext0123).det (hty'D.mono (hext2.trans hext3))
                    have hV := (hv.mono hext0123).det (hv'D.mono hext3)
                    have hB := (hb.mono hext0123).det hb'D
                    exact wmInstMemo_finish isRoot hext0123 hi3 (hmem3 rfl) heOrig (fun _ => by
                      rw [Expr.instantiateList, ← hT, ← hV, ← hB]; exact heOrig.mono hext0123)
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hml := mkLetE_spec ar3 ty' v' b' epoch hi3
                      (hty'D.mono (hext2.trans hext3)) (hv'D.mono hext3) hb'D
                    have hmlM := mkLetE_substMemo_eq ar3 ty' v' b' epoch
                    rcases hr4 : ar3.mkLetE ty' v' b' epoch with ⟨ar4, id⟩
                    rw [hr4] at hml hmlM; dsimp only at hml hmlM ⊢
                    exact wmInstMemo_finish isRoot (hext0123.trans hml.1) hml.2.1
                      ((hmem3 rfl).mono hml.1 hmlM.1 hmlM.2) heOrig
                      (fun hns => by rw [Expr.instantiateList]; exact hml.2.2 hns)
        | @proj _ scid ex fidx sub Sub hr ht ha0 ha1 hex hx0 hx1 hsub =>
          have heOrig : ExprDenotes a e (.proj (a.env.keyOfCid scid) fidx.toNat Sub) :=
            .proj hr ht ha0 ha1 hex hx0 hx1 hsub
          rw [ht, ha0, ha1]
          simp only [show (etagProj == etagBVar) = false by decide,
            show (etagProj != etagApp) = true by decide,
            show (etagProj != etagLam) = true by decide,
            show (etagProj != etagForallE) = true by decide,
            show (etagProj != etagLetE) = true by decide,
            show (etagProj != etagProj) = false by decide, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          cases hht : ((if !isRoot && u32Lt depth (0x40000000 : UInt32) then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e depth) else notFound32) != notFound32) with
          | true => simp only [↓reduceIte]; exact wmInstMemo_hit isRoot hi hmem heOrig hht
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte,
              show (etagProj == etagApp) = false by decide,
              show (etagProj == etagLam) = false by decide,
              show (etagProj == etagForallE) = false by decide,
              show (etagProj == etagLetE) = false by decide, ↓reduceIte]
            have ⟨hext0, hi0, hmem0⟩ := wmInstMemo_enter isRoot a vs hi hmem
            let aCur := if isRoot then a.beginSubstMemo else a
            rw [hext0.extra0At_eq hex, hext0.extra1At_eq hex, hx0, hx1]
            have hih := wmInstEnvCore_sound wm envBase envLen epoch false fuel aCur depth sub hi0 (hvs.mono hext0) (fun _ => hmem0) (hsub.mono hext0) (by omega)
            rcases hr1 : wmInstEnvCore wm envBase envLen epoch false fuel aCur depth sub with ⟨ar1, sub'⟩
            rw [hr1] at hih; dsimp only at hih ⊢
            obtain ⟨hext1, hi1, hmem1, hok1⟩ := hih
            cases hs1 : isSentinel32 sub' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨hext0.trans hext1, hi1, fun _ => hmem1 rfl, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hsub'D := hok1 hs1
              have hext01 := hext0.trans hext1
              cases hsame : (sub' == sub) with
              | true =>
                simp only [↓reduceIte]
                obtain rfl := (beqU32_eq_true _ _).mp hsame
                have hS := (hsub.mono hext01).det hsub'D
                exact wmInstMemo_finish isRoot hext01 hi1 (hmem1 rfl) heOrig (fun _ => by
                  rw [Expr.instantiateList, ← hS]; exact heOrig.mono hext01)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hmp := mkProj_spec ar1 scid fidx sub' epoch hi1 hsub'D
                have hmpM := mkProj_substMemo_eq ar1 scid fidx sub' epoch
                rcases hr2 : ar1.mkProj scid fidx sub' epoch with ⟨ar2, id⟩
                rw [hr2] at hmp hmpM; dsimp only at hmp hmpM ⊢
                exact wmInstMemo_finish isRoot (hext01.trans hmp.1) hmp.2.1 ((hmem1 rfl).mono hmp.1 hmpM.1 hmpM.2) heOrig
                  (fun hns => by rw [Expr.instantiateList, ← hext01.env_eq_get]; exact hmp.2.2 hns)

theorem wmInstEnv_sound (wm : WmArea) (envBase envLen epoch : UInt32) {vs : List (Expr .anon)}
    (fuel : Nat) (a : ConIxArena) (depth : UInt32) (e : ExprId) {E : Expr .anon}
    (hi : ArenaInv a) (hvs : WmEnvSliceDenotes a wm envBase envLen vs)
    (he : ExprDenotes a e E) (hdBound : depth.toNat + fuel < 2 ^ 32) :
    let (a', r) := wmInstEnv wm envBase envLen epoch fuel a depth e
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isSentinel32 r = false → ExprDenotes a' r (E.instantiateList vs depth.toNat)) := by
  have h := wmInstEnvCore_sound wm envBase envLen epoch true fuel a depth e hi hvs (fun hc => Bool.noConfusion hc) he hdBound
  exact ⟨h.1, h.2.1, h.2.2.2⟩

theorem bvarBound_zero_of_isClosedExact {a : ConIxArena} {e : ExprId} {E : Expr .anon}
    (hi : ArenaInv a) (hE : ExprDenotes a e E) (hcl : a.isClosedExact e = true) :
    E.bvarBound = 0 := by
  unfold ConIxArena.isClosedExact at hcl
  rcases (Bool.or_eq_true _ _).mp hcl with hmask | hbvb
  · exact Nat.eq_zero_of_le_zero ((looseBVarsBounded_iff_bvarBound_le E 0).mp
      (maskIsClosed_looseBVarsBounded (hi.metaOk hE).mask hmask))
  · have hbvb0 : a.exprBVarBound e = (0 : UInt32) := (beqU32_eq_true _ _).mp hbvb
    have hne : a.exprBVarBound e ≠ bvarSat16 := by rw [hbvb0]; decide
    have hle := (hi.metaOk hE).bvb hne
    rw [hbvb0] at hle
    exact Nat.eq_zero_of_le_zero hle

theorem isClosedExact_instantiate1_eq_self {a : ConIxArena} {e : ExprId} {E arg : Expr .anon}
    (hi : ArenaInv a) (hE : ExprDenotes a e E) (hcl : a.isClosedExact e = true) (k : Nat) :
    E.instantiate1 arg k = E := by
  have hb0 := bvarBound_zero_of_isClosedExact hi hE hcl
  exact Expr.instantiate1_of_bvarBound_le E arg k (by omega)

theorem wmInst1_sound (fuel : Nat) (a : ConIxArena) (wm : WmArea) (body arg epoch : UInt32)
    {Body Arg : Expr .anon} (hi : ArenaInv a) (hwm : wm.WellFormed)
    (hbody : ExprDenotes a body Body) (harg : ExprDenotes a arg Arg) (hfuel : fuel < 2 ^ 32) :
    let (a', wm', res) := wmInst1 fuel a wm body arg epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ wm'.WellFormed ∧
    wm'.argStack = wm.argStack ∧ wm'.argSp = wm.argSp ∧ wm'.argCap = wm.argCap ∧
    wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧
    (∀ idx : UInt32, idx.toNat < wm.envSp.toNat → wm'.envAt idx = wm.envAt idx) ∧
    wm'.projStruct = wm.projStruct ∧ wm'.projField = wm.projField ∧ wm'.projArgMark = wm.projArgMark ∧
    wm'.projSp = wm.projSp ∧ wm'.projCap = wm.projCap ∧
    wm'.lvlBuf = wm.lvlBuf ∧ wm'.lvlSp = wm.lvlSp ∧ wm'.lvlCap = wm.lvlCap ∧
    (isSentinel32 res = false → ExprDenotes a' res (Body.instantiate1 Arg 0)) := by
  unfold wmInst1
  cases hclB : a.isClosedExact body with
  | true =>
    simp only [↓reduceIte]
    refine ⟨ArenaExt.refl _, hi, hwm, trivial, trivial, trivial, trivial, trivial, fun _ _ => trivial,
            trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, fun _ => ?_⟩
    rw [isClosedExact_instantiate1_eq_self hi hbody hclB]; exact hbody
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hbv0 : (a.exprTag body == etagBVar && a.exprArg0 body == (0 : UInt32)) with
    | true =>
      simp only [↓reduceIte]
      have ⟨ht, ha0⟩ := (Bool.and_eq_true _ _).mp hbv0
      have htEq := (beqU32_eq_true _ _).mp ht
      have ha0Eq := (beqU32_eq_true _ _).mp ha0
      cases hbody with
      | bvar _ _ ha0' =>
        rw [ha0'] at ha0Eq; subst ha0Eq
        exact ⟨ArenaExt.refl _, hi, hwm, trivial, trivial, trivial, trivial, trivial, fun _ _ => trivial,
               trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, fun _ => harg⟩
      | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htEq] at ht'; exact absurd ht' (by decide)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hclA : a.isClosedExact arg with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hwm, trivial, trivial, trivial, trivial, trivial, fun _ _ => trivial,
               trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hargCl : Arg.bvarBound = 0 := bvarBound_zero_of_isClosedExact hi harg hclA
        have hp := WmArea.pushEnv_spec hwm arg
        rcases hrp : wm.pushEnv arg with ⟨wm1, ok⟩
        rw [hrp] at hp; dsimp only at hp ⊢
        obtain ⟨hwm1, haS, haSp, haC, heC, hpSt, hpFd, hpMk, hpSp, hpC, hlB, hlSp, hlC, hf, ht⟩ := hp
        cases ok with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          have hwmEq : wm1 = wm := hf rfl
          subst hwmEq
          exact ⟨ArenaExt.refl _, hi, hwm, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
                 rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨heSp1, htop1, hkeep1⟩ := ht rfl
          have hslice : WmEnvSliceDenotes a wm1 wm.envSp (1 : UInt32) [Arg] := by
            refine ⟨rfl, by rw [heSp1]; exact Nat.le_refl _, fun k hk => ?_⟩
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0
            have hidx : wm.envSp + (1 : UInt32) - (1 : UInt32) - UInt32.ofNat 0 = wm.envSp := by
              apply u32_eq_of_toNat_eq
              have hlt : wm.envSp.toNat + 1 < 2 ^ 32 := by
                have := hwm1.2.2.1; have := UInt32.toNat_lt wm1.envCap; omega
              rw [u32_sub_toNat (by simp), show (UInt32.ofNat 0).toNat = 0 from rfl, Nat.sub_zero,
                  u32_sub_toNat (by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt]; omega),
                  UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt]
              omega
            rw [hidx, htop1]; exact ⟨harg, hargCl⟩
          have hinst := wmInstEnv_sound wm1 wm.envSp (1 : UInt32) epoch fuel a (0 : UInt32) body
            hi hslice hbody (by simpa using hfuel)
          rcases hri : wmInstEnv wm1 wm.envSp (1 : UInt32) epoch fuel a (0 : UInt32) body with ⟨a1, res⟩
          rw [hri] at hinst; dsimp only at hinst ⊢
          refine ⟨hinst.1, hinst.2.1, WmArea.setEnvSp_wf hwm1 (by rw [heC]; exact hwm.2.2.1),
                  haS, haSp, haC, rfl, heC, fun idx hidx => hkeep1 idx hidx,
                  hpSt, hpFd, hpMk, hpSp, hpC, hlB, hlSp, hlC, fun hns => ?_⟩
          have hd := hinst.2.2 hns
          rwa [show (0 : UInt32).toNat = 0 from rfl, instantiateList_singleton_closed hargCl] at hd

private theorem abstract1_of_not_hasFvar (d : Nat) :
    ∀ (e : Expr .anon) (k : Nat), e.hasFvar = false → e.abstract1 d k = e
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .fvar _ _, _, h => by simp [Expr.hasFvar] at h
  | .app f x, k, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.abstract1, abstract1_of_not_hasFvar d f k h.1, abstract1_of_not_hasFvar d x k h.2]
  | .lam t b _, k, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.abstract1, abstract1_of_not_hasFvar d t k h.1, abstract1_of_not_hasFvar d b (k + 1) h.2]
  | .forallE t b _, k, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.abstract1, abstract1_of_not_hasFvar d t k h.1, abstract1_of_not_hasFvar d b (k + 1) h.2]
  | .letE t v b _, k, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.abstract1, abstract1_of_not_hasFvar d t k h.1.1,
          abstract1_of_not_hasFvar d v k h.1.2, abstract1_of_not_hasFvar d b (k + 1) h.2]
  | .proj _ _ s, k, h => by simp [Expr.abstract1, abstract1_of_not_hasFvar d s k h]

private def WmAbsMemoPred (a : ConIxArena) (targetFVarId : UInt32) :
    UInt64 → UInt32 → UInt32 → UInt32 → Prop :=
  fun k v _ _ =>
    ∃ (e0 depth0 : UInt32) (E0 : Expr .anon),
      k = packPair30 e0 depth0 ∧
      depth0.toNat < 2 ^ 30 ∧
      ExprDenotes a e0 E0 ∧
      ExprDenotes a v (E0.abstract1 targetFVarId.toNat depth0.toNat)

private def WmAbsMemoInv (a : ConIxArena) (targetFVarId : UInt32) : Prop :=
  a.scratchExprs.substMemo.Inv (WmAbsMemoPred a targetFVarId) a.scratchExprs.substEpoch

private theorem WmAbsMemoInv.mono {a a' : ConIxArena} {targetFVarId : UInt32}
    (hext : ArenaExt a a')
    (hsm : a'.scratchExprs.substMemo = a.scratchExprs.substMemo)
    (hse : a'.scratchExprs.substEpoch = a.scratchExprs.substEpoch)
    (h : WmAbsMemoInv a targetFVarId) : WmAbsMemoInv a' targetFVarId := by
  unfold WmAbsMemoInv at h ⊢
  rw [hsm, hse]
  refine ⟨h.1, h.2.1, fun i hi hst => ?_⟩
  obtain ⟨e0, d0, E0, hk, hd0, he0, hv⟩ := h.2.2 i hi hst
  exact ⟨e0, d0, E0, hk, hd0, he0.mono hext, hv.mono hext⟩

private theorem wmAbsMemo_enter (isRoot : Bool) (a : ConIxArena) (targetFVarId : UInt32)
    (hi : ArenaInv a) (hmem : isRoot = false → WmAbsMemoInv a targetFVarId) :
    let aCur := if isRoot then a.beginSubstMemo else a
    ArenaExt a aCur ∧ ArenaInv aCur ∧ WmAbsMemoInv aCur targetFVarId := by
  cases isRoot with
  | true =>
    simp only [↓reduceIte]
    exact beginSubstMemo_spec a hi (WmAbsMemoPred a.beginSubstMemo targetFVarId)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨ArenaExt.refl _, hi, hmem rfl⟩

private theorem wmAbsMemo_finish (isRoot : Bool) {a ar : ConIxArena} {targetFVarId depth e res : UInt32} {E : Expr .anon}
    (hextA : ArenaExt a ar) (hiA : ArenaInv ar) (hmemA : WmAbsMemoInv ar targetFVarId)
    (he : ExprDenotes a e E)
    (hokA : isSentinel32 res = false → ExprDenotes ar res (E.abstract1 targetFVarId.toNat depth.toNat)) :
    let p := substMemoFinish (!isRoot && u32Lt depth (0x40000000 : UInt32)) (packPair30 e depth) ar res
    ArenaExt a p.1 ∧ ArenaInv p.1 ∧ (isRoot = false → WmAbsMemoInv p.1 targetFVarId) ∧
    (isSentinel32 p.2 = false → ExprDenotes p.1 p.2 (E.abstract1 targetFVarId.toNat depth.toNat)) := by
  unfold substMemoFinish
  cases isRoot with
  | true =>
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hextA, hiA, fun h => Bool.noConfusion h, hokA⟩
  | false =>
    simp only [Bool.not_false, Bool.true_and]
    cases hcm : (u32Lt depth (0x40000000 : UInt32) && !isSentinel32 res) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hextA, hiA, fun _ => hmemA, hokA⟩
    | true =>
      simp only [↓reduceIte]
      have ⟨hcmD, hnsR⟩ := (Bool.and_eq_true _ _).mp hcm
      have hdLt : depth.toNat < 2 ^ 30 := by
        have := (u32Lt_eq_true _ _).mp hcmD
        have h4 : (0x40000000 : UInt32).toNat = 2 ^ 30 := by decide
        omega
      have hnsF : isSentinel32 res = false := by cases h : isSentinel32 res with | false => rfl | true => rw [h] at hnsR; simp at hnsR
      have hresD := hokA hnsF
      have hput := substMemoPut_spec ar hiA hmemA (packPair30 e depth) res
        (fun _ _ => ⟨e, depth, E, packPair30_and_keyMask63 e depth, hdLt, he.mono hextA, hresD⟩)
      exact ⟨hextA.trans hput.1, hput.2.1,
             fun _ => ⟨hput.2.2.1, hput.2.2.2.1, fun i hi0 hst => by
               obtain ⟨e0, d0, E0, hk, hd0, he0, hv⟩ := hput.2.2.2.2 i hi0 hst
               exact ⟨e0, d0, E0, hk, hd0, he0.mono hput.1, hv.mono hput.1⟩⟩,
             fun _ => hresD.mono hput.1⟩

private theorem wmAbsMemo_hit (isRoot : Bool) {a : ConIxArena} {targetFVarId depth e : UInt32} {E : Expr .anon}
    (hi : ArenaInv a) (hmem : isRoot = false → WmAbsMemoInv a targetFVarId) (he : ExprDenotes a e E)
    (hne : ((if !isRoot && u32Lt depth (0x40000000 : UInt32) then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e depth) else notFound32) != notFound32) = true) :
    let aCur := if isRoot then a.beginSubstMemo else a
    let hit := if !isRoot && u32Lt depth (0x40000000 : UInt32) then aCur.substMemoGet (packPair30 e depth) else notFound32
    ArenaExt a aCur ∧ ArenaInv aCur ∧ (isRoot = false → WmAbsMemoInv aCur targetFVarId) ∧
    (isSentinel32 hit = false → ExprDenotes aCur hit (E.abstract1 targetFVarId.toNat depth.toNat)) := by
  cases isRoot with
  | true =>
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hne
    exact absurd hne (by decide)
  | false =>
    simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    have hm := hmem rfl
    cases hcmD : u32Lt depth (0x40000000 : UInt32) with
    | false =>
      simp only [hcmD, Bool.false_eq_true, ↓reduceIte] at hne
      exact absurd hne (by decide)
    | true =>
      simp only [hcmD, ↓reduceIte] at hne ⊢
      have hdLt : depth.toNat < 2 ^ 30 := by
        have := (u32Lt_eq_true _ _).mp hcmD
        have h4 : (0x40000000 : UInt32).toNat = 2 ^ 30 := by decide
        omega
      have hne' : a.scratchExprs.substMemo.getSessionRaw (packPair30 e depth) a.scratchExprs.substEpoch ≠ notFound32 :=
        (bneU32_eq_true _ _).mp hne
      obtain ⟨_, _, e0, d0, E0, hk, hd0, he0, hv⟩ := EpochMap64.getSessionRaw_sound hm (packPair30 e depth) hne'
      rw [packPair30_and_keyMask63] at hk
      have ⟨hmE, hmD⟩ := packPair30_mag_eq_mr hk
      rw [u32_and_handleMag_eq_of_lt_mr hdLt, u32_and_handleMag_eq_of_lt_mr hd0] at hmD
      subst hmD
      have hEeq : E0 = E := (exprDenotes_of_mag_eq_mr hi he0 he.real hmE.symm).det he
      subst hEeq
      exact ⟨ArenaExt.refl _, hi, fun _ => hm, fun _ => hv⟩

private theorem wmAbstract1Core_sound (targetFVarId epoch : UInt32) :
    ∀ (isRoot : Bool) (fuel : Nat) (a : ConIxArena) (depth : UInt32) (e : ExprId) {E : Expr .anon},
      ArenaInv a → (isRoot = false → WmAbsMemoInv a targetFVarId) →
      ExprDenotes a e E → depth.toNat + fuel < 2 ^ 32 →
      let (a', r) := wmAbstract1Core targetFVarId epoch isRoot fuel a depth e
      ArenaExt a a' ∧ ArenaInv a' ∧ (isRoot = false → WmAbsMemoInv a' targetFVarId) ∧
      (isSentinel32 r = false → ExprDenotes a' r (E.abstract1 targetFVarId.toNat depth.toNat))
  | _, 0, a, _, _, _, hi, hmem, _, _ => by
    unfold wmAbstract1Core; dsimp only
    exact ⟨ArenaExt.refl _, hi, hmem, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
  | isRoot, fuel + 1, a, depth, e, E, hi, hmem, he, hdBound => by
    unfold wmAbstract1Core
    cases hfv : a.exprHasFVar e with
    | false =>
      simp only [show (!infoHasFVar (a.exprInfo e)) = true from by show (!a.exprHasFVar e) = true; rw [hfv]; rfl, ↓reduceIte]
      rw [abstract1_of_not_hasFvar targetFVarId.toNat E depth.toNat ((hi.metaOk he).noFVar hfv)]
      exact ⟨ArenaExt.refl _, hi, hmem, fun _ => he⟩
    | true =>
      simp only [show (!infoHasFVar (a.exprInfo e)) = false from by show (!a.exprHasFVar e) = false; rw [hfv]; rfl,
        Bool.false_eq_true, ↓reduceIte,
        show infoTag (a.exprInfo e) = a.exprTag e from rfl,
        show infoPwCode (a.exprInfo e) = a.exprPwCode e from rfl]
      have hdSucc : (depth + (1 : UInt32)).toNat = depth.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      cases he with
      | @fvar _ fid ty Ty hr ht ha0 ha1 hty =>
        rw [ht, ha0]
        simp only [show (etagFVar == etagFVar) = true by decide, ↓reduceIte]
        cases hEq : (fid == targetFVarId) with
        | true =>
          simp only [↓reduceIte]
          obtain rfl := (beqU32_eq_true _ _).mp hEq
          simp only [Expr.abstract1, ↓reduceIte]
          have hmb := mkBVar_spec a depth epoch hi
          have hmbM := mkBVar_substMemo_eq a depth epoch
          rcases hr0 : a.mkBVar depth epoch with ⟨ar0, id0⟩
          rw [hr0] at hmb hmbM; dsimp only at hmb hmbM ⊢
          exact ⟨hmb.1, hmb.2.1, fun hf => (hmem hf).mono hmb.1 hmbM.1 hmbM.2, hmb.2.2⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hne : fid.toNat ≠ targetFVarId.toNat := fun h => by
            have := u32_eq_of_toNat_eq h; subst this
            exact Bool.noConfusion (((beqU32_eq_true _ _).mpr rfl).symm.trans hEq)
          simp only [Expr.abstract1, hne, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .fvar hr ht ha0 ha1 hty⟩
      | bvar hr ht ha0 =>
        rw [ht]; simp only [show (etagBVar == etagFVar) = false by decide,
          show (etagBVar != etagApp) = true by decide, show (etagBVar != etagLam) = true by decide,
          show (etagBVar != etagForallE) = true by decide, show (etagBVar != etagLetE) = true by decide,
          show (etagBVar != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .bvar hr ht ha0⟩
      | sort hr ht ha0 hu =>
        rw [ht]; simp only [show (etagSort == etagFVar) = false by decide,
          show (etagSort != etagApp) = true by decide, show (etagSort != etagLam) = true by decide,
          show (etagSort != etagForallE) = true by decide, show (etagSort != etagLetE) = true by decide,
          show (etagSort != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .sort hr ht ha0 hu⟩
      | const0 hr ht ha0 =>
        rw [ht]; simp only [show (etagConst0 == etagFVar) = false by decide,
          show (etagConst0 != etagApp) = true by decide, show (etagConst0 != etagLam) = true by decide,
          show (etagConst0 != etagForallE) = true by decide, show (etagConst0 != etagLetE) = true by decide,
          show (etagConst0 != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .const0 hr ht ha0⟩
      | const1 hr ht ha0 ha1 hu =>
        rw [ht]; simp only [show (etagConst1 == etagFVar) = false by decide,
          show (etagConst1 != etagApp) = true by decide, show (etagConst1 != etagLam) = true by decide,
          show (etagConst1 != etagForallE) = true by decide, show (etagConst1 != etagLetE) = true by decide,
          show (etagConst1 != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .const1 hr ht ha0 ha1 hu⟩
      | const hr ht ha0 ha1 hsl hlen hus =>
        rw [ht]; simp only [show (etagConst == etagFVar) = false by decide,
          show (etagConst != etagApp) = true by decide, show (etagConst != etagLam) = true by decide,
          show (etagConst != etagForallE) = true by decide, show (etagConst != etagLetE) = true by decide,
          show (etagConst != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .const hr ht ha0 ha1 hsl hlen hus⟩
      | natImm hr ht ha0 ha1 =>
        rw [ht]; simp only [show (etagNatImm == etagFVar) = false by decide,
          show (etagNatImm != etagApp) = true by decide, show (etagNatImm != etagLam) = true by decide,
          show (etagNatImm != etagForallE) = true by decide, show (etagNatImm != etagLetE) = true by decide,
          show (etagNatImm != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .natImm hr ht ha0 ha1⟩
      | natBig hr ht ha0 hnat =>
        rw [ht]; simp only [show (etagNatBig == etagFVar) = false by decide,
          show (etagNatBig != etagApp) = true by decide, show (etagNatBig != etagLam) = true by decide,
          show (etagNatBig != etagForallE) = true by decide, show (etagNatBig != etagLetE) = true by decide,
          show (etagNatBig != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .natBig hr ht ha0 hnat⟩
      | strLit hr ht ha0 ha1 hstr =>
        rw [ht]; simp only [show (etagStrLit == etagFVar) = false by decide,
          show (etagStrLit != etagApp) = true by decide, show (etagStrLit != etagLam) = true by decide,
          show (etagStrLit != etagForallE) = true by decide, show (etagStrLit != etagLetE) = true by decide,
          show (etagStrLit != etagProj) = true by decide, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hmem, fun _ => .strLit hr ht ha0 ha1 hstr⟩
      | @app _ f x F X hr ht ha0 ha1 hf hx =>
        have heOrig : ExprDenotes a e (.app F X) := .app hr ht ha0 ha1 hf hx
        rw [ht, ha0, ha1]
        simp only [show (etagApp == etagFVar) = false by decide,
          show (etagApp != etagApp) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hht : ((if !isRoot && u32Lt depth (0x40000000 : UInt32) then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e depth) else notFound32) != notFound32) with
        | true => simp only [↓reduceIte]; exact wmAbsMemo_hit isRoot hi hmem heOrig hht
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte,
            show (etagApp == etagApp) = true by decide, ↓reduceIte]
          have ⟨hext0, hi0, hmem0⟩ := wmAbsMemo_enter isRoot a targetFVarId hi hmem
          let aCur := if isRoot then a.beginSubstMemo else a
          have hih1 := wmAbstract1Core_sound targetFVarId epoch false fuel aCur depth f hi0 (fun _ => hmem0) (hf.mono hext0) (by omega)
          rcases hr1 : wmAbstract1Core targetFVarId epoch false fuel aCur depth f with ⟨ar1, f'⟩
          rw [hr1] at hih1; dsimp only at hih1 ⊢
          obtain ⟨hext1, hi1, hmem1, hok1⟩ := hih1
          cases hs1 : isSentinel32 f' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext0.trans hext1, hi1, fun _ => hmem1 rfl, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hf'D := hok1 hs1
            have hih2 := wmAbstract1Core_sound targetFVarId epoch false fuel ar1 depth x hi1 hmem1 (hx.mono (hext0.trans hext1)) (by omega)
            rcases hr2 : wmAbstract1Core targetFVarId epoch false fuel ar1 depth x with ⟨ar2, x'⟩
            rw [hr2] at hih2; dsimp only at hih2 ⊢
            obtain ⟨hext2, hi2, hmem2, hok2⟩ := hih2
            cases hs2 : isSentinel32 x' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨(hext0.trans hext1).trans hext2, hi2, fun _ => hmem2 rfl, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hx'D := hok2 hs2
              have hext012 := (hext0.trans hext1).trans hext2
              cases hsame : (f' == f && x' == x) with
              | true =>
                simp only [↓reduceIte]
                have ⟨hfEq, hxEq⟩ := (Bool.and_eq_true _ _).mp hsame
                obtain rfl := (beqU32_eq_true _ _).mp hfEq
                obtain rfl := (beqU32_eq_true _ _).mp hxEq
                have hF := (hf.mono hext012).det (hf'D.mono hext2)
                have hX := (hx.mono hext012).det hx'D
                exact wmAbsMemo_finish isRoot hext012 hi2 (hmem2 rfl) heOrig (fun _ => by
                  rw [Expr.abstract1, ← hF, ← hX]; exact heOrig.mono hext012)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hma := mkApp_spec ar2 f' x' epoch hi2 (hf'D.mono hext2) hx'D
                have hmaM := mkApp_substMemo_eq ar2 f' x' epoch
                rcases hr3 : ar2.mkApp f' x' epoch with ⟨ar3, id⟩
                rw [hr3] at hma hmaM; dsimp only at hma hmaM ⊢
                exact wmAbsMemo_finish isRoot (hext012.trans hma.1) hma.2.1 ((hmem2 rfl).mono hma.1 hmaM.1 hmaM.2) heOrig
                  (fun hns => by rw [Expr.abstract1]; exact hma.2.2 hns)
      | @lam _ dom body Dom Body hr ht ha0 ha1 hdom hbody =>
        have heOrig : ExprDenotes a e (.lam Dom Body { pw := decodePwCode8 (a.exprPwCode e) }) :=
          .lam hr ht ha0 ha1 hdom hbody
        rw [ht, ha0, ha1]
        simp only [show (etagLam == etagFVar) = false by decide,
          show (etagLam != etagApp) = true by decide,
          show (etagLam != etagLam) = false by decide, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hht : ((if !isRoot && u32Lt depth (0x40000000 : UInt32) then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e depth) else notFound32) != notFound32) with
        | true => simp only [↓reduceIte]; exact wmAbsMemo_hit isRoot hi hmem heOrig hht
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte,
            show (etagLam == etagApp) = false by decide,
            show (etagLam == etagLam) = true by decide, ↓reduceIte]
          have ⟨hext0, hi0, hmem0⟩ := wmAbsMemo_enter isRoot a targetFVarId hi hmem
          let aCur := if isRoot then a.beginSubstMemo else a
          have hih1 := wmAbstract1Core_sound targetFVarId epoch false fuel aCur depth dom hi0 (fun _ => hmem0) (hdom.mono hext0) (by omega)
          rcases hr1 : wmAbstract1Core targetFVarId epoch false fuel aCur depth dom with ⟨ar1, ty'⟩
          rw [hr1] at hih1; dsimp only at hih1 ⊢
          obtain ⟨hext1, hi1, hmem1, hok1⟩ := hih1
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext0.trans hext1, hi1, fun _ => hmem1 rfl, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hty'D := hok1 hs1
            have hih2 := wmAbstract1Core_sound targetFVarId epoch false fuel ar1 (depth + (1 : UInt32)) body hi1 hmem1 (hbody.mono (hext0.trans hext1)) (by omega)
            rcases hr2 : wmAbstract1Core targetFVarId epoch false fuel ar1 (depth + (1 : UInt32)) body with ⟨ar2, b'⟩
            rw [hr2] at hih2; dsimp only at hih2 ⊢
            obtain ⟨hext2, hi2, hmem2, hok2⟩ := hih2
            cases hs2 : isSentinel32 b' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨(hext0.trans hext1).trans hext2, hi2, fun _ => hmem2 rfl, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hb'D := hok2 hs2; rw [hdSucc] at hb'D
              have hext012 := (hext0.trans hext1).trans hext2
              cases hsame : (ty' == dom && b' == body) with
              | true =>
                simp only [↓reduceIte]
                have ⟨htEq, hbEq⟩ := (Bool.and_eq_true _ _).mp hsame
                obtain rfl := (beqU32_eq_true _ _).mp htEq
                obtain rfl := (beqU32_eq_true _ _).mp hbEq
                have hD := (hdom.mono hext012).det (hty'D.mono hext2)
                have hB := (hbody.mono hext012).det hb'D
                exact wmAbsMemo_finish isRoot hext012 hi2 (hmem2 rfl) heOrig (fun _ => by
                  rw [Expr.abstract1, ← hD, ← hB]; exact heOrig.mono hext012)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hpwLt : (a.exprPwCode e).toNat < 256 := by
                  unfold ConIxArena.exprPwCode infoPwCode
                  have : ((a.exprInfo e >>> (8 : UInt32)) &&& (0xFF : UInt32)).toNat ≤ (0xFF : UInt32).toNat := by
                    rw [UInt32.toNat_and]; exact Nat.and_le_right
                  have hff : (0xFF : UInt32).toNat = 255 := by decide
                  omega
                have hml := mkLam_spec ar2 ty' b' (a.exprPwCode e) epoch hi2 (hty'D.mono hext2) hb'D hpwLt
                have hmlM := mkLam_substMemo_eq ar2 ty' b' (a.exprPwCode e) epoch
                rcases hr3 : ar2.mkLam ty' b' (a.exprPwCode e) epoch with ⟨ar3, id⟩
                rw [hr3] at hml hmlM; dsimp only at hml hmlM ⊢
                exact wmAbsMemo_finish isRoot (hext012.trans hml.1) hml.2.1 ((hmem2 rfl).mono hml.1 hmlM.1 hmlM.2) heOrig
                  (fun hns => by rw [Expr.abstract1]; exact hml.2.2 hns)
      | @forallE _ dom body Dom Body hr ht ha0 ha1 hdom hbody =>
        have heOrig : ExprDenotes a e (.forallE Dom Body { pw := decodePwCode8 (a.exprPwCode e) }) :=
          .forallE hr ht ha0 ha1 hdom hbody
        rw [ht, ha0, ha1]
        simp only [show (etagForallE == etagFVar) = false by decide,
          show (etagForallE != etagApp) = true by decide,
          show (etagForallE != etagLam) = true by decide,
          show (etagForallE != etagForallE) = false by decide, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hht : ((if !isRoot && u32Lt depth (0x40000000 : UInt32) then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e depth) else notFound32) != notFound32) with
        | true => simp only [↓reduceIte]; exact wmAbsMemo_hit isRoot hi hmem heOrig hht
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte,
            show (etagForallE == etagApp) = false by decide,
            show (etagForallE == etagLam) = false by decide,
            show (etagForallE == etagForallE) = true by decide, ↓reduceIte]
          have ⟨hext0, hi0, hmem0⟩ := wmAbsMemo_enter isRoot a targetFVarId hi hmem
          let aCur := if isRoot then a.beginSubstMemo else a
          have hih1 := wmAbstract1Core_sound targetFVarId epoch false fuel aCur depth dom hi0 (fun _ => hmem0) (hdom.mono hext0) (by omega)
          rcases hr1 : wmAbstract1Core targetFVarId epoch false fuel aCur depth dom with ⟨ar1, ty'⟩
          rw [hr1] at hih1; dsimp only at hih1 ⊢
          obtain ⟨hext1, hi1, hmem1, hok1⟩ := hih1
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext0.trans hext1, hi1, fun _ => hmem1 rfl, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hty'D := hok1 hs1
            have hih2 := wmAbstract1Core_sound targetFVarId epoch false fuel ar1 (depth + (1 : UInt32)) body hi1 hmem1 (hbody.mono (hext0.trans hext1)) (by omega)
            rcases hr2 : wmAbstract1Core targetFVarId epoch false fuel ar1 (depth + (1 : UInt32)) body with ⟨ar2, b'⟩
            rw [hr2] at hih2; dsimp only at hih2 ⊢
            obtain ⟨hext2, hi2, hmem2, hok2⟩ := hih2
            cases hs2 : isSentinel32 b' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨(hext0.trans hext1).trans hext2, hi2, fun _ => hmem2 rfl, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hb'D := hok2 hs2; rw [hdSucc] at hb'D
              have hext012 := (hext0.trans hext1).trans hext2
              cases hsame : (ty' == dom && b' == body) with
              | true =>
                simp only [↓reduceIte]
                have ⟨htEq, hbEq⟩ := (Bool.and_eq_true _ _).mp hsame
                obtain rfl := (beqU32_eq_true _ _).mp htEq
                obtain rfl := (beqU32_eq_true _ _).mp hbEq
                have hD := (hdom.mono hext012).det (hty'D.mono hext2)
                have hB := (hbody.mono hext012).det hb'D
                exact wmAbsMemo_finish isRoot hext012 hi2 (hmem2 rfl) heOrig (fun _ => by
                  rw [Expr.abstract1, ← hD, ← hB]; exact heOrig.mono hext012)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hpwLt : (a.exprPwCode e).toNat < 256 := by
                  unfold ConIxArena.exprPwCode infoPwCode
                  have : ((a.exprInfo e >>> (8 : UInt32)) &&& (0xFF : UInt32)).toNat ≤ (0xFF : UInt32).toNat := by
                    rw [UInt32.toNat_and]; exact Nat.and_le_right
                  have hff : (0xFF : UInt32).toNat = 255 := by decide
                  omega
                have hmf := mkForallE_spec ar2 ty' b' (a.exprPwCode e) epoch hi2 (hty'D.mono hext2) hb'D hpwLt
                have hmfM := mkForallE_substMemo_eq ar2 ty' b' (a.exprPwCode e) epoch
                rcases hr3 : ar2.mkForallE ty' b' (a.exprPwCode e) epoch with ⟨ar3, id⟩
                rw [hr3] at hmf hmfM; dsimp only at hmf hmfM ⊢
                exact wmAbsMemo_finish isRoot (hext012.trans hmf.1) hmf.2.1 ((hmem2 rfl).mono hmf.1 hmfM.1 hmfM.2) heOrig
                  (fun hns => by rw [Expr.abstract1]; exact hmf.2.2 hns)
      | @letE _ ty ex v0 b0 Ty V B hr ht ha0 ha1 hex hx0 hx1 hty hv hb =>
        have heOrig : ExprDenotes a e (.letE Ty V B { nonDep := false }) :=
          .letE hr ht ha0 ha1 hex hx0 hx1 hty hv hb
        rw [ht, ha0, ha1]
        simp only [show (etagLetE == etagFVar) = false by decide,
          show (etagLetE != etagApp) = true by decide,
          show (etagLetE != etagLam) = true by decide,
          show (etagLetE != etagForallE) = true by decide,
          show (etagLetE != etagLetE) = false by decide, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hht : ((if !isRoot && u32Lt depth (0x40000000 : UInt32) then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e depth) else notFound32) != notFound32) with
        | true => simp only [↓reduceIte]; exact wmAbsMemo_hit isRoot hi hmem heOrig hht
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte,
            show (etagLetE == etagApp) = false by decide,
            show (etagLetE == etagLam) = false by decide,
            show (etagLetE == etagForallE) = false by decide,
            show (etagLetE == etagLetE) = true by decide, ↓reduceIte]
          have ⟨hext0, hi0, hmem0⟩ := wmAbsMemo_enter isRoot a targetFVarId hi hmem
          let aCur := if isRoot then a.beginSubstMemo else a
          rw [hext0.extra0At_eq hex, hext0.extra1At_eq hex, hx0, hx1]
          have hih1 := wmAbstract1Core_sound targetFVarId epoch false fuel aCur depth ty hi0 (fun _ => hmem0) (hty.mono hext0) (by omega)
          rcases hr1 : wmAbstract1Core targetFVarId epoch false fuel aCur depth ty with ⟨ar1, ty'⟩
          rw [hr1] at hih1; dsimp only at hih1 ⊢
          obtain ⟨hext1, hi1, hmem1, hok1⟩ := hih1
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext0.trans hext1, hi1, fun _ => hmem1 rfl, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hty'D := hok1 hs1
            have hih2 := wmAbstract1Core_sound targetFVarId epoch false fuel ar1 depth v0 hi1 hmem1 (hv.mono (hext0.trans hext1)) (by omega)
            rcases hr2 : wmAbstract1Core targetFVarId epoch false fuel ar1 depth v0 with ⟨ar2, v'⟩
            rw [hr2] at hih2; dsimp only at hih2 ⊢
            obtain ⟨hext2, hi2, hmem2, hok2⟩ := hih2
            cases hs2 : isSentinel32 v' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨(hext0.trans hext1).trans hext2, hi2, fun _ => hmem2 rfl, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hv'D := hok2 hs2
              have hext012 := (hext0.trans hext1).trans hext2
              have hih3 := wmAbstract1Core_sound targetFVarId epoch false fuel ar2 (depth + (1 : UInt32)) b0
                hi2 hmem2 (hb.mono hext012) (by omega)
              rcases hr3 : wmAbstract1Core targetFVarId epoch false fuel ar2 (depth + (1 : UInt32)) b0 with ⟨ar3, b'⟩
              rw [hr3] at hih3; dsimp only at hih3 ⊢
              obtain ⟨hext3, hi3, hmem3, hok3⟩ := hih3
              cases hs3 : isSentinel32 b' with
              | true =>
                simp only [↓reduceIte]
                exact ⟨hext012.trans hext3, hi3, fun _ => hmem3 rfl, fun h => Bool.noConfusion (hs3.symm.trans h)⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hb'D := hok3 hs3; rw [hdSucc] at hb'D
                have hext0123 := hext012.trans hext3
                cases hsame : (ty' == ty && v' == v0 && b' == b0) with
                | true =>
                  simp only [↓reduceIte]
                  have ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp hsame
                  have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
                  obtain rfl := (beqU32_eq_true _ _).mp h1
                  obtain rfl := (beqU32_eq_true _ _).mp h2
                  obtain rfl := (beqU32_eq_true _ _).mp h3
                  have hT := (hty.mono hext0123).det (hty'D.mono (hext2.trans hext3))
                  have hV := (hv.mono hext0123).det (hv'D.mono hext3)
                  have hB := (hb.mono hext0123).det hb'D
                  exact wmAbsMemo_finish isRoot hext0123 hi3 (hmem3 rfl) heOrig (fun _ => by
                    rw [Expr.abstract1, ← hT, ← hV, ← hB]; exact heOrig.mono hext0123)
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hml := mkLetE_spec ar3 ty' v' b' epoch hi3
                    (hty'D.mono (hext2.trans hext3)) (hv'D.mono hext3) hb'D
                  have hmlM := mkLetE_substMemo_eq ar3 ty' v' b' epoch
                  rcases hr4 : ar3.mkLetE ty' v' b' epoch with ⟨ar4, id⟩
                  rw [hr4] at hml hmlM; dsimp only at hml hmlM ⊢
                  exact wmAbsMemo_finish isRoot (hext0123.trans hml.1) hml.2.1
                    ((hmem3 rfl).mono hml.1 hmlM.1 hmlM.2) heOrig
                    (fun hns => by rw [Expr.abstract1]; exact hml.2.2 hns)
      | @proj _ scid ex fidx sub Sub hr ht ha0 ha1 hex hx0 hx1 hsub =>
        have heOrig : ExprDenotes a e (.proj (a.env.keyOfCid scid) fidx.toNat Sub) :=
          .proj hr ht ha0 ha1 hex hx0 hx1 hsub
        rw [ht, ha0, ha1]
        simp only [show (etagProj == etagFVar) = false by decide,
          show (etagProj != etagApp) = true by decide,
          show (etagProj != etagLam) = true by decide,
          show (etagProj != etagForallE) = true by decide,
          show (etagProj != etagLetE) = true by decide,
          show (etagProj != etagProj) = false by decide, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        cases hht : ((if !isRoot && u32Lt depth (0x40000000 : UInt32) then (if isRoot then a.beginSubstMemo else a).substMemoGet (packPair30 e depth) else notFound32) != notFound32) with
        | true => simp only [↓reduceIte]; exact wmAbsMemo_hit isRoot hi hmem heOrig hht
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte,
            show (etagProj == etagApp) = false by decide,
            show (etagProj == etagLam) = false by decide,
            show (etagProj == etagForallE) = false by decide,
            show (etagProj == etagLetE) = false by decide, ↓reduceIte]
          have ⟨hext0, hi0, hmem0⟩ := wmAbsMemo_enter isRoot a targetFVarId hi hmem
          let aCur := if isRoot then a.beginSubstMemo else a
          rw [hext0.extra0At_eq hex, hext0.extra1At_eq hex, hx0, hx1]
          have hih := wmAbstract1Core_sound targetFVarId epoch false fuel aCur depth sub hi0 (fun _ => hmem0) (hsub.mono hext0) (by omega)
          rcases hr1 : wmAbstract1Core targetFVarId epoch false fuel aCur depth sub with ⟨ar1, sub'⟩
          rw [hr1] at hih; dsimp only at hih ⊢
          obtain ⟨hext1, hi1, hmem1, hok1⟩ := hih
          cases hs1 : isSentinel32 sub' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext0.trans hext1, hi1, fun _ => hmem1 rfl, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hsub'D := hok1 hs1
            have hext01 := hext0.trans hext1
            cases hsame : (sub' == sub) with
            | true =>
              simp only [↓reduceIte]
              obtain rfl := (beqU32_eq_true _ _).mp hsame
              have hS := (hsub.mono hext01).det hsub'D
              exact wmAbsMemo_finish isRoot hext01 hi1 (hmem1 rfl) heOrig (fun _ => by
                rw [Expr.abstract1, ← hS]; exact heOrig.mono hext01)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hmp := mkProj_spec ar1 scid fidx sub' epoch hi1 hsub'D
              have hmpM := mkProj_substMemo_eq ar1 scid fidx sub' epoch
              rcases hr2 : ar1.mkProj scid fidx sub' epoch with ⟨ar2, id⟩
              rw [hr2] at hmp hmpM; dsimp only at hmp hmpM ⊢
              exact wmAbsMemo_finish isRoot (hext01.trans hmp.1) hmp.2.1 ((hmem1 rfl).mono hmp.1 hmpM.1 hmpM.2) heOrig
                (fun hns => by rw [Expr.abstract1, ← hext01.env_eq_get]; exact hmp.2.2 hns)

theorem wmAbstract1_sound (targetFVarId epoch : UInt32)
    (fuel : Nat) (a : ConIxArena) (depth : UInt32) (e : ExprId) {E : Expr .anon}
    (hi : ArenaInv a) (he : ExprDenotes a e E) (hdBound : depth.toNat + fuel < 2 ^ 32) :
    let (a', r) := wmAbstract1 targetFVarId epoch fuel a depth e
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isSentinel32 r = false → ExprDenotes a' r (E.abstract1 targetFVarId.toNat depth.toNat)) := by
  have h := wmAbstract1Core_sound targetFVarId epoch true fuel a depth e hi (fun hc => Bool.noConfusion hc) he hdBound
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-! ### Spine Helpers (`ArgStackDenotes`, `unwindAppToStackLoop`, `rebuildArgsLoop`, `applyStackSliceLoop`, `telescopeSlotsAllNever`) -/

/-- `wm.argStack[base .. top)` denotes `args` in spine order (`args[0]` at `top - 1`,
`args[k]` at `top - 1 - k`, `args[args.length - 1]` at `base`). -/
@[expose] def ArgStackDenotes (a : ConIxArena) (wm : WmArea) (base top : UInt32)
    (args : List (Expr .anon)) : Prop :=
  base.toNat ≤ top.toNat ∧
  top.toNat ≤ wm.argSp.toNat ∧
  args.length = top.toNat - base.toNat ∧
  ∀ (k : Nat) (hk : k < args.length),
    ExprDenotes a (wm.argAt (top - (1 : UInt32) - UInt32.ofNat k)) args[k]

theorem ArgStackDenotes.mono {a a' : ConIxArena} (hext : ArenaExt a a')
    {wm : WmArea} {base top : UInt32} {args : List (Expr .anon)}
    (h : ArgStackDenotes a wm base top args) : ArgStackDenotes a' wm base top args :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk => (h.2.2.2 k hk).mono hext⟩

theorem ArgStackDenotes.agree {a : ConIxArena} {wm wm' : WmArea} {base top : UInt32}
    {args : List (Expr .anon)} (h : ArgStackDenotes a wm base top args)
    (htop : top.toNat ≤ wm'.argSp.toNat)
    (hkeep : ∀ idx : UInt32, idx.toNat < top.toNat → wm'.argAt idx = wm.argAt idx) :
    ArgStackDenotes a wm' base top args := by
  refine ⟨h.1, htop, h.2.2.1, fun k hk => ?_⟩
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hge1 : (1 : UInt32).toNat ≤ top.toNat := by have := h.1; have := h.2.2.1; omega
  have htopLt := UInt32.toNat_lt top
  have hlt : (top - (1 : UInt32) - UInt32.ofNat k).toNat < top.toNat := by
    have hkLe : (UInt32.ofNat k).toNat ≤ (top - (1 : UInt32)).toNat := by
      rw [u32_sub_toNat hge1, u32_ofNat_toNat (by have := h.1; have := h.2.2.1; omega)]; have := h.1; have := h.2.2.1; omega
    rw [u32_sub_toNat hkLe, u32_sub_toNat hge1, u32_ofNat_toNat (by have := h.1; have := h.2.2.1; omega)]
    omega
  rw [hkeep _ hlt]; exact h.2.2.2 k hk

theorem ArgStackDenotes.nil {a : ConIxArena} {wm : WmArea} {base : UInt32}
    (h : base.toNat ≤ wm.argSp.toNat) : ArgStackDenotes a wm base base [] :=
  ⟨Nat.le_refl _, h, by simp, fun _ hk => by simp at hk⟩

theorem mkAppN_append (f : Expr .anon) (as bs : List (Expr .anon)) :
    Expr.mkAppN f (as ++ bs) = Expr.mkAppN (Expr.mkAppN f as) bs := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem mkAppN_getAppFn_getAppArgs : ∀ e : Expr .anon,
    Expr.mkAppN e.getAppFn e.getAppArgs = e
  | .app f x => by
    rw [Expr.getAppFn, Expr.getAppArgs, mkAppN_append, mkAppN_getAppFn_getAppArgs f]; rfl
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _
  | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _ | .proj _ _ _ => rfl

theorem unwindAppToStackLoop_spec (a : ConIxArena) :
    ∀ (fuel : Nat) (wm : WmArea) (e : ExprId) {E : Expr .anon},
      wm.WellFormed → ExprDenotes a e E →
      let (wm', head, ok) := unwindAppToStackLoop a fuel wm e
      wm'.WellFormed ∧
      wm'.argCap = wm.argCap ∧ wm'.envExprs = wm.envExprs ∧ wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧
      wm'.projStruct = wm.projStruct ∧ wm'.projField = wm.projField ∧ wm'.projArgMark = wm.projArgMark ∧
      wm'.projSp = wm.projSp ∧ wm'.projCap = wm.projCap ∧
      wm'.lvlBuf = wm.lvlBuf ∧ wm'.lvlSp = wm.lvlSp ∧ wm'.lvlCap = wm.lvlCap ∧
      wm.argSp.toNat ≤ wm'.argSp.toNat ∧
      (∀ idx : UInt32, idx.toNat < wm.argSp.toNat → wm'.argAt idx = wm.argAt idx) ∧
      (ok = true →
        ExprDenotes a head E.getAppFn ∧
        ArgStackDenotes a wm' wm.argSp wm'.argSp E.getAppArgs)
  | 0, wm, e, _, hwm, _ => by
    unfold unwindAppToStackLoop; dsimp only
    exact ⟨hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           Nat.le_refl _, fun _ _ => rfl, fun h => Bool.noConfusion h⟩
  | fuel + 1, wm, e, E, hwm, he => by
    unfold unwindAppToStackLoop
    cases happ : (a.exprTag e == etagApp) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnotApp : ∀ f x, E ≠ .app f x := by
        intro f x hEq; subst hEq
        cases he with
        | app _ ht _ _ _ _ => rw [ht] at happ; exact absurd happ (by decide)
      have hfn : E.getAppFn = E ∧ E.getAppArgs = [] := by
        cases E with
        | app f x => exact False.elim (hnotApp f x rfl)
        | _ => exact ⟨rfl, rfl⟩
      exact ⟨hwm, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
             trivial, trivial, trivial, Nat.le_refl _, fun _ _ => trivial,
             fun _ => ⟨hfn.1.symm ▸ he, hfn.2.symm ▸ ArgStackDenotes.nil (Nat.le_refl _)⟩⟩
    | true =>
      simp only [↓reduceIte]
      have htEq := (beqU32_eq_true _ _).mp happ
      cases he with
      | @app _ f x F X _ _ ha0 ha1 hf hx =>
        rw [ha0, ha1]
        have hp := WmArea.pushArg_spec hwm x
        rcases hrp : wm.pushArg x with ⟨wm1, ok1⟩
        rw [hrp] at hp; dsimp only at hp ⊢
        obtain ⟨hwm1, haC1, heS1, heSp1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlB1, hlSp1, hlC1, hf1, ht1⟩ := hp
        cases ok1 with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          rw [hf1 rfl]
          exact ⟨hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                 Nat.le_refl _, fun _ _ => rfl, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨haSp1, htop1, hkeep1⟩ := ht1 rfl
          have hih := unwindAppToStackLoop_spec a fuel wm1 f hwm1 hf
          rcases hru : unwindAppToStackLoop a fuel wm1 f with ⟨wm2, head, ok2⟩
          rw [hru] at hih; dsimp only at hih ⊢
          obtain ⟨hwm2, haC2, heS2, heSp2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hlB2, hlSp2, hlC2, hle2, hkeep2, hok2⟩ := hih
          refine ⟨hwm2, haC2.trans haC1, heS2.trans heS1, heSp2.trans heSp1, heC2.trans heC1,
                  hpSt2.trans hpSt1, hpFd2.trans hpFd1, hpMk2.trans hpMk1, hpSp2.trans hpSp1, hpC2.trans hpC1,
                  hlB2.trans hlB1, hlSp2.trans hlSp1, hlC2.trans hlC1,
                  by omega, fun idx hidx => (hkeep2 idx (by omega)).trans (hkeep1 idx hidx), fun h2t => ?_⟩
          obtain ⟨hhead, hstack⟩ := hok2 h2t
          refine ⟨hhead, by omega, Nat.le_refl _, ?_, fun k hk => ?_⟩
          · simp only [Expr.getAppArgs, List.length_append, List.length_singleton, hstack.2.2.1]; omega
          · simp only [Expr.getAppArgs] at hk ⊢
            by_cases hlt : k < F.getAppArgs.length
            · rw [List.getElem_append_left hlt]; exact hstack.2.2.2 k hlt
            · have hkeq : k = F.getAppArgs.length := by simp at hk; omega
              subst hkeq
              rw [List.getElem_append_right (Nat.le_refl _)]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              have hidxEq : wm2.argSp - (1 : UInt32) - UInt32.ofNat F.getAppArgs.length = wm.argSp := by
                apply u32_eq_of_toNat_eq
                have h1 : (1 : UInt32).toNat = 1 := rfl
                have hlt32 := UInt32.toNat_lt wm2.argSp
                have hlen := hstack.2.2.1
                rw [u32_sub_toNat (by rw [u32_sub_toNat (by omega), u32_ofNat_toNat (by omega)]; omega),
                    u32_sub_toNat (by omega), u32_ofNat_toNat (by omega)]
                omega
              rw [hidxEq, hkeep2 wm.argSp (by omega), htop1]
              exact hx
      | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htEq] at ht'; exact absurd ht' (by decide)

theorem rebuildArgsLoop_spec (argBase epoch : UInt32) :
    ∀ (fuel : Nat) (a : ConIxArena) (wm : WmArea) (acc : ExprId) {Acc : Expr .anon} {args : List (Expr .anon)},
      ArenaInv a → wm.WellFormed → ExprDenotes a acc Acc →
      ArgStackDenotes a wm argBase wm.argSp args →
      let (a', wm', res) := rebuildArgsLoop argBase epoch fuel a wm acc
      ArenaExt a a' ∧ ArenaInv a' ∧ wm'.WellFormed ∧
      wm'.argStack = wm.argStack ∧ wm'.argSp = argBase ∧ wm'.argCap = wm.argCap ∧
      wm'.envExprs = wm.envExprs ∧ wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧
      wm'.projStruct = wm.projStruct ∧ wm'.projField = wm.projField ∧ wm'.projArgMark = wm.projArgMark ∧
      wm'.projSp = wm.projSp ∧ wm'.projCap = wm.projCap ∧
      wm'.lvlBuf = wm.lvlBuf ∧ wm'.lvlSp = wm.lvlSp ∧ wm'.lvlCap = wm.lvlCap ∧
      (isSentinel32 res = false → ExprDenotes a' res (Expr.mkAppN Acc args))
  | 0, a, wm, _, _, _, hi, hwm, _, hst => by
    unfold rebuildArgsLoop; dsimp only
    exact ⟨ArenaExt.refl _, hi, WmArea.setArgSp_wf hwm (Nat.le_trans hst.1 hwm.1),
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
  | fuel + 1, a, wm, acc, Acc, args, hi, hwm, hacc, hst => by
    unfold rebuildArgsLoop
    cases hle : u32Le wm.argSp argBase with
    | true =>
      simp only [↓reduceIte]
      have hspEq : wm.argSp = argBase := u32_eq_of_toNat_eq (Nat.le_antisymm ((u32Le_eq_true _ _).mp hle) hst.1)
      have hnil : args = [] := List.eq_nil_of_length_eq_zero (by rw [hst.2.2.1, hspEq]; omega)
      subst hnil
      exact ⟨ArenaExt.refl _, hi, hwm, trivial, hspEq, trivial, trivial, trivial, trivial, trivial,
             trivial, trivial, trivial, trivial, trivial, trivial, trivial, fun _ => hacc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlt : argBase.toNat < wm.argSp.toNat := by
        by_cases h0 : argBase.toNat < wm.argSp.toNat
        · exact h0
        · exfalso; rw [(u32Le_eq_true _ _).mpr (by omega)] at hle; exact Bool.noConfusion hle
      have hne0 : wm.argSp ≠ (0 : UInt32) := fun hc => by
        have := congrArg UInt32.toNat hc; change wm.argSp.toNat = 0 at this; omega
      have hpop := WmArea.popArg_spec hwm hne0
      rcases hrp : wm.popArg with ⟨wm1, arg⟩
      rw [hrp] at hpop; dsimp only at hpop ⊢
      obtain ⟨hwm1, _, haSp1, hargEq, haS1, haC1, heS1, heSp1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlB1, hlSp1, hlC1⟩ := hpop
      cases args with
      | nil => have := hst.2.2.1; simp at this; omega
      | cons a0 rest =>
        have hargD : ExprDenotes a arg a0 := by
          have h0 := hst.2.2.2 0 (by simp)
          have hsub0 : wm.argSp - (1 : UInt32) - UInt32.ofNat 0 = wm.argSp - (1 : UInt32) := by
            apply u32_eq_of_toNat_eq; rw [u32_sub_toNat (by simp)]; simp
          rw [hsub0, ← hargEq] at h0; exact h0
        have hma := mkApp_spec a acc arg epoch hi hacc hargD
        rcases hrm : a.mkApp acc arg epoch with ⟨a1, acc1⟩
        rw [hrm] at hma; dsimp only at hma ⊢
        obtain ⟨hext1, hi1, hok1⟩ := hma
        cases hs1 : isSentinel32 acc1 with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, WmArea.setArgSp_wf hwm1 (by rw [haC1]; exact Nat.le_trans hst.1 hwm.1),
                 haS1, rfl, haC1, heS1, heSp1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlB1, hlSp1, hlC1,
                 fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hst1 : ArgStackDenotes a1 wm1 argBase wm1.argSp rest := by
            refine ⟨by omega, Nat.le_refl _, by have := hst.2.2.1; simp at this; omega, fun k hk => ?_⟩
            have hidxEq : wm1.argSp - (1 : UInt32) - UInt32.ofNat k =
                wm.argSp - (1 : UInt32) - UInt32.ofNat (k + 1) := by
              apply u32_eq_of_toNat_eq
              have h1 : (1 : UInt32).toNat = 1 := rfl
              have hlt32 := UInt32.toNat_lt wm.argSp
              have hlen := hst.2.2.1; simp at hlen
              rw [u32_sub_toNat (by rw [u32_sub_toNat (by omega), u32_ofNat_toNat (by omega)]; omega),
                  u32_sub_toNat (by omega), u32_ofNat_toNat (by omega),
                  u32_sub_toNat (by rw [u32_sub_toNat (by omega), u32_ofNat_toNat (by omega)]; omega),
                  u32_sub_toNat (by omega), u32_ofNat_toNat (by omega)]
              omega
            have hkeep : wm1.argAt (wm1.argSp - (1 : UInt32) - UInt32.ofNat k) =
                wm.argAt (wm.argSp - (1 : UInt32) - UInt32.ofNat (k + 1)) := by
              rw [hidxEq]; unfold WmArea.argAt; rw [haS1]
            rw [hkeep]; exact (hst.2.2.2 (k + 1) (by simp; omega)).mono hext1
          have hih := rebuildArgsLoop_spec argBase epoch fuel a1 wm1 acc1 hi1 hwm1 (hok1 hs1) hst1
          rcases hrr : rebuildArgsLoop argBase epoch fuel a1 wm1 acc1 with ⟨a2, wm2, res⟩
          rw [hrr] at hih; dsimp only at hih ⊢
          obtain ⟨hext2, hi2, hwm2, haS2, haSp2, haC2, heS2, heSp2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hlB2, hlSp2, hlC2, hok2⟩ := hih
          exact ⟨hext1.trans hext2, hi2, hwm2, haS2.trans haS1, haSp2, haC2.trans haC1,
                 heS2.trans heS1, heSp2.trans heSp1, heC2.trans heC1,
                 hpSt2.trans hpSt1, hpFd2.trans hpFd1, hpMk2.trans hpMk1, hpSp2.trans hpSp1, hpC2.trans hpC1,
                 hlB2.trans hlB1, hlSp2.trans hlSp1, hlC2.trans hlC1, hok2⟩

theorem applyStackSliceLoop_spec (wm : WmArea) (topIdx epoch : UInt32) {slice : List (Expr .anon)} :
    ∀ (rem k : Nat) (a : ConIxArena) (acc : ExprId) {Acc : Expr .anon},
      k + rem = slice.length → ArenaInv a → ExprDenotes a acc Acc →
      (∀ (j : Nat) (hj : j < slice.length), ExprDenotes a (wm.argAt (topIdx - UInt32.ofNat j)) slice[j]) →
      let (a', res) := applyStackSliceLoop wm topIdx epoch rem k a acc
      ArenaExt a a' ∧ ArenaInv a' ∧
      (isSentinel32 res = false → ExprDenotes a' res (Expr.mkAppN Acc (slice.drop k)))
  | 0, k, a, acc, Acc, heq, hi, hacc, _ => by
    unfold applyStackSliceLoop; dsimp only
    rw [List.drop_of_length_le (by omega)]
    exact ⟨ArenaExt.refl _, hi, fun _ => hacc⟩
  | rem + 1, k, a, acc, Acc, heq, hi, hacc, hden => by
    unfold applyStackSliceLoop; dsimp only
    have hklt : k < slice.length := by omega
    have hma := mkApp_spec a acc (wm.argAt (topIdx - UInt32.ofNat k)) epoch hi hacc (hden k hklt)
    rcases hrm : a.mkApp acc (wm.argAt (topIdx - UInt32.ofNat k)) epoch with ⟨a1, acc1⟩
    rw [hrm] at hma; dsimp only at hma ⊢
    obtain ⟨hext1, hi1, hok1⟩ := hma
    cases hs1 : isSentinel32 acc1 with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hih := applyStackSliceLoop_spec wm topIdx epoch (slice := slice) rem (k + 1) a1 acc1
        (by omega) hi1 (hok1 hs1) (fun j hj => (hden j hj).mono hext1)
      rcases hrr : applyStackSliceLoop wm topIdx epoch rem (k + 1) a1 acc1 with ⟨a2, res⟩
      rw [hrr] at hih; dsimp only at hih ⊢
      refine ⟨hext1.trans hih.1, hih.2.1, fun hns => ?_⟩
      have hd := hih.2.2 hns
      rw [List.drop_eq_getElem_cons hklt]; exact hd

private def SyntacticAllNever : Nat → Expr .anon → Prop
  | 0, _ => True
  | n + 1, .forallE _ body mb => mb.pw.isNever = true ∧ SyntacticAllNever n body
  | _ + 1, _ => False

private theorem syntacticAllNever_instantiate1 (v : Expr .anon) :
    ∀ (n : Nat) (T : Expr .anon) (k : Nat),
      SyntacticAllNever n T → SyntacticAllNever n (T.instantiate1 v k)
  | 0, _, _, _ => trivial
  | n + 1, .forallE _ body _, k, ⟨hnev, hrest⟩ =>
    ⟨hnev, syntacticAllNever_instantiate1 v n body (k + 1) hrest⟩
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .app _ _, _, h
  | _ + 1, .lam _ _ _, _, h | _ + 1, .letE _ _ _ _, _, h | _ + 1, .proj _ _ _, _, h =>
    False.elim h

private theorem syntacticAllNever_to_khmCerts {env : Env .anon} {d : Nat} :
    ∀ (args : List (Expr .anon)) (T : Expr .anon),
      SyntacticAllNever args.length T → KhmCerts env d true T args
  | [], _, _ => .nil
  | arg :: rest, .forallE _ body _, ⟨hnev, hrest⟩ =>
    .skip rfl hnev (syntacticAllNever_to_khmCerts rest (body.instantiate1 arg 0)
      (syntacticAllNever_instantiate1 arg rest.length body 0 hrest))
  | _ :: _, .bvar _, h | _ :: _, .fvar _ _, h | _ :: _, .sort _, h
  | _ :: _, .const _ _, h | _ :: _, .lit _, h | _ :: _, .app _ _, h
  | _ :: _, .lam _ _ _, h | _ :: _, .letE _ _ _ _, h | _ :: _, .proj _ _ _, h =>
    False.elim h

private theorem telescopeSlotsAllNever_syntactic (a : ConIxArena) :
    ∀ (n : Nat) (ty : ExprId) {Ty : Expr .anon},
      ExprDenotes a ty Ty → telescopeSlotsAllNever a n ty = true →
      SyntacticAllNever n (zeta Ty)
  | 0, _, _, _, _ => trivial
  | n + 1, ty, Ty, hty, hnev => by
    unfold telescopeSlotsAllNever at hnev
    cases hcond : (a.exprTag ty == etagForallE && a.exprPwCode ty == pwCodeNever) with
    | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hnev
    | true =>
      simp only [hcond, ↓reduceIte] at hnev
      have ⟨ht, hpw⟩ := (Bool.and_eq_true _ _).mp hcond
      have htEq := (beqU32_eq_true _ _).mp ht
      have hpwEq := (beqU32_eq_true _ _).mp hpw
      cases hty with
      | @forallE _ dom body Dom Body _ _ ha0 ha1 hdom hbody =>
        rw [ha1] at hnev
        have hpwN : decodePwCode8 (a.exprPwCode ty) = .never := by rw [hpwEq]; rfl
        simp only [zeta, hpwN]
        exact ⟨rfl, telescopeSlotsAllNever_syntactic a n body hbody hnev⟩
      | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htEq] at ht'; exact absurd ht' (by decide)

theorem telescopeSlotsAllNever_sound {env : Env .anon} {d : Nat} (a : ConIxArena)
    (n : Nat) (ty : ExprId) {Ty : Expr .anon} (args : List (Expr .anon))
    (hlen : args.length = n) (hty : ExprDenotes a ty Ty)
    (hnev : telescopeSlotsAllNever a n ty = true) :
    KhmCerts env d true (zeta Ty) (args.map zeta) :=
  syntacticAllNever_to_khmCerts (args.map zeta) (zeta Ty)
    (by rw [List.length_map, hlen]; exact telescopeSlotsAllNever_syntactic a n ty hty hnev)

private theorem syntacticAllNever_instantiateLevelParams (ps : List LevelParam) (us : List Level) :
    ∀ (n : Nat) (T : Expr .anon),
      SyntacticAllNever n T → SyntacticAllNever n (T.instantiateLevelParams ps us)
  | 0, _, _ => trivial
  | n + 1, .forallE _ body m, ⟨hnev, hrest⟩ => by
    refine ⟨?_, syntacticAllNever_instantiateLevelParams ps us n body hrest⟩
    have hpw : m.pw = .never := PropWhen.isNever_iff.mp hnev
    change (Level.substPW ps us m.pw).isNever = true
    have hsub : Level.substPW ps us m.pw = .never := by
      rw [PropWhen.eq_iff_holds]; intro φ; rw [Level.holds_substPW, hpw]; rfl
    rw [hsub]; rfl
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h
  | _ + 1, .const _ _, h | _ + 1, .lit _, h | _ + 1, .app _ _, h
  | _ + 1, .lam _ _ _, h | _ + 1, .letE _ _ _ _, h | _ + 1, .proj _ _ _, h =>
    False.elim h

theorem telescopeSlotsAllNever_inst_sound {env : Env .anon} {d : Nat} (a : ConIxArena)
    (n : Nat) (ty : ExprId) {Ty : Expr .anon} (ps : List LevelParam) (us : List Level)
    (args : List (Expr .anon)) (hlen : args.length = n) (hty : ExprDenotes a ty Ty)
    (hnl : NoLetE Ty) (hnev : telescopeSlotsAllNever a n ty = true) :
    KhmCerts env d true (Ty.instantiateLevelParams ps us) args := by
  have hsyn := telescopeSlotsAllNever_syntactic a n ty hty hnev
  rw [zeta_of_noLetE hnl] at hsyn
  exact syntacticAllNever_to_khmCerts args (Ty.instantiateLevelParams ps us)
    (by rw [hlen]; exact syntacticAllNever_instantiateLevelParams ps us n Ty hsyn)

/-! ## 7. `CapsSound`, `EnvSim`, & Krivine Head Machine (`wmRunLoop` / `wmRun`) Soundness -/

/-! ### 7.1 `CapsSound`, `EnvSim`, `WmFullStateInv`, & `KhmRedLE` Algebra -/

/-- Capability snapshot soundness for `(lim, caps)` against `(ce, envAt)`. -/
structure CapsSound (ce : ConIxEnv) (envAt : UInt32 → Env .anon) (lim caps : UInt32) : Prop where
  natLit   : capsHasNat caps = true →
      natLitSupported (envAt lim) = true ∧ ce.consts.isVisibleAt cidNatSucc lim = true
  strLit   : capsHasStr caps = true →
      strLitSupported (envAt lim) = true
  punit    : capsHasPUnit caps = true →
      ∀ us : List Level, isUnitLikeTy (envAt lim) (.const punitName us) = true
  natOp    : ∀ cid : ConstId,
      natOpIdxOfCid cid ≠ notFound32 →
      capsHasNatOp caps (natOpIdxOfCid cid) = true →
      ce.consts.isVisibleAt cid lim = true →
      natOpStored (envAt lim) (ce.keyOfCid cid) = true

/-- Simulation relation between an immutable `PhaseA` `ConIxEnv` and a monotone family
of `IxCK` prefix environments `envAt : UInt32 → Env .anon`.
Captures the exact Phase-A / Ingress contract for Track 2 & Track 3 composition. -/
structure EnvSim (ce : ConIxEnv) (envAt : UInt32 → Env .anon) : Prop where
  envMono      : ∀ {l₁ l₂ : UInt32}, l₁.toNat ≤ l₂.toNat → EnvExt (envAt l₁) (envAt l₂)
  storeNoLetE  : ∀ lim : UInt32, StoreNoLetE (envAt lim)
  storeClosed  : ∀ lim : UInt32, StoreClosed (envAt lim)
  pinnedRoles  : ∀ (cid : ConstId) (r : Ix.Kernel.Role), cidToRole? cid = some r → ce.keyOfCid cid = .role r
  constInfo    : ∀ {cid lim : UInt32},
      ce.consts.isVisibleAt cid lim = true →
      ce.consts.typeIdAt cid ≠ nullHandle →
      ∃ (ci : ConstantInfo .anon) (TyRaw : Expr .anon),
        (envAt lim).find? (ce.keyOfCid cid) = some ci ∧
        ci.isTowerEntry = false ∧
        ci.toConstantVal.levelParams.length = (cmetaNumLvls (ce.consts.meta0At cid)).toNat ∧
        NoLetE TyRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a (ce.consts.typeIdAt cid) TyRaw) ∧
        (∀ us : List Level, us.length = ci.toConstantVal.levelParams.length →
          TyRaw.instantiateLevelParams (List.range us.length) us =
            ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
  defnUnfold   : ∀ {cid lim : UInt32},
      ce.consts.isVisibleAt cid lim = true →
      cmetaKind (ce.consts.meta0At cid) = ckindDefn →
      cmetaCanUnfold (ce.consts.meta0At cid) = true →
      ce.consts.valAt cid ≠ nullHandle →
      ∃ (cv : ConstantVal .anon) (val : Expr .anon) (hint : Ix.Kernel.ReducibilityHint) (ValRaw : Expr .anon),
        (envAt lim).find? (ce.keyOfCid cid) = some (.defnInfo cv val hint) ∧
        cv.levelParams.length = (cmetaNumLvls (ce.consts.meta0At cid)).toNat ∧
        NoLetE ValRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a (ce.consts.valAt cid) ValRaw) ∧
        (∀ us : List Level, us.length = cv.levelParams.length →
          ValRaw.instantiateLevelParams (List.range us.length) us =
            val.instantiateLevelParams cv.levelParams us)
  projTable    : ∀ {structCid fieldIdx lim : UInt32},
      ce.consts.isVisibleAt structCid lim = true →
      let tblIdx := ce.consts.aux1At structCid
      tblIdx ≠ (0 : UInt32) → tblIdx.toNat < ce.projTbls.structCid.size →
      let ti := tblIdx.toNat
      let numFields := (ce.projTbls.numFields.getD ti 0) ||| 0
      fieldIdx.toNat < numFields.toNat →
      let ctorCid := (ce.projTbls.ctorCid.getD ti 0) ||| 0
      let numParams := (ce.projTbls.numParams.getD ti 0) ||| 0
      let numLvls := (ce.projTbls.numLvls.getD ti 0) ||| 0
      let structSort := (ce.projTbls.structSort.getD ti 0) ||| 0
      let gIdx := ((ce.projTbls.guardStart.getD ti 0) ||| 0).toNat + fieldIdx.toNat
      let guardLvl := (ce.projTbls.guards.getD gIdx 0) ||| 0
      let bIdx := ((ce.projTbls.bodyStart.getD ti 0) ||| 0).toNat + fieldIdx.toNat
      let bodyId := (ce.projTbls.bodies.getD bIdx nullHandle) ||| 0
      ∃ (entry : ProjEntry .anon) (BodyRaw : Expr .anon),
        (envAt lim).findProj? (ce.keyOfCid structCid) fieldIdx.toNat = some entry ∧
        entry.ctor = ce.keyOfCid ctorCid ∧
        entry.numParams = numParams.toNat ∧
        entry.numFields = numFields.toNat ∧
        numParams.toNat + numFields.toNat < 2 ^ 32 ∧
        entry.levelParams.length = numLvls.toNat ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a →
          ∃ gL : Level, LvlDenotes a guardLvl gL ∧
            (Level.isEquiv entry.structSort .zero = some true →
              a.lvlIsAlwaysZero structSort = true ∧
              ∀ us : List Level, us.length = numLvls.toNat →
                LevelEquiv (Level.subst (List.range us.length) us gL)
                  (Level.subst entry.levelParams us entry.fieldSort))) ∧
        NoLetE BodyRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a bodyId BodyRaw) ∧
        (∀ us : List Level, us.length = numLvls.toNat →
          BodyRaw.instantiateLevelParams (List.range us.length) us =
            entry.body.instantiateLevelParams entry.levelParams us)
  projCtorInfo : ∀ {structCid fieldIdx lim : UInt32},
      ce.consts.isVisibleAt structCid lim = true →
      let tblIdx := ce.consts.aux1At structCid
      tblIdx ≠ (0 : UInt32) → tblIdx.toNat < ce.projTbls.structCid.size →
      let ti := tblIdx.toNat
      let ctorCid := (ce.projTbls.ctorCid.getD ti 0) ||| 0
      let numFields := (ce.projTbls.numFields.getD ti 0) ||| 0
      let numLvls := (ce.projTbls.numLvls.getD ti 0) ||| 0
      fieldIdx.toNat < numFields.toNat →
      ce.consts.isVisibleAt ctorCid lim = true →
      ∃ (cvC : ConstantVal .anon) (nP nF : Nat) (CtorTyRaw : Expr .anon),
        (envAt lim).find? (ce.keyOfCid ctorCid) = some (.ctorInfo cvC nP nF) ∧
        cvC.levelParams.length = numLvls.toNat ∧
        NoLetE CtorTyRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a (ce.consts.typeIdAt ctorCid) CtorTyRaw) ∧
        (∀ us : List Level, us.length = numLvls.toNat →
          CtorTyRaw.instantiateLevelParams (List.range us.length) us =
            cvC.type.instantiateLevelParams cvC.levelParams us)
  recRulePlain : ∀ {recCid lim : UInt32} {ri : Nat},
      ce.consts.isVisibleAt recCid lim = true →
      cmetaKind (ce.consts.meta0At recCid) = ckindRec →
      let aux0 := ce.consts.aux0At recCid
      let rulesSlice := ce.consts.aux1At recCid
      let rStart := recRulesStart rulesSlice
      let rCount := recRulesCount rulesSlice
      rStart ≤ ri → ri < rStart + rCount →
      let ctorCid := (ce.recRules.ctorCid.getD ri 0) ||| 0
      let rFlags := (ce.recRules.flags.getD ri 0) ||| 0
      let ctorParams := (ce.recRules.ctorParams.getD ri 0) ||| 0
      let nfields := (ce.recRules.nfields.getD ri 0) ||| 0
      let rhsRaw := (ce.recRules.rhs.getD ri nullHandle) ||| 0
      ce.consts.isVisibleAt ctorCid lim = true →
      (rFlags &&& rflagInert) = (0 : UInt32) →
      (rFlags &&& rflagPlain) ≠ (0 : UInt32) →
      ∃ (cv : ConstantVal .anon) (rules : List (RecRule .anon))
        (rl : RecRule .anon) (cvj : ConstantVal .anon) (cnP cnF : Nat)
        (RecTyRaw CtorTyRaw RhsRaw : Expr .anon),
        (envAt lim).find? (ce.keyOfCid recCid) = some (.recInfo cv (hi16 aux0).toNat (lo16 aux0).toNat rules) ∧
        cv.levelParams.length = (cmetaNumLvls (ce.consts.meta0At recCid)).toNat ∧
        (envAt lim).find? (ce.keyOfCid ctorCid) = some (.ctorInfo cvj cnP cnF) ∧
        cvj.levelParams.length = (cmetaNumLvls (ce.consts.meta0At ctorCid)).toNat ∧
        rules.find? (fun r' => r'.ctor == ce.keyOfCid ctorCid) = some rl ∧
        rl.ctorParams = ctorParams.toNat ∧
        rl.nfields = nfields.toNat ∧
        ctorParams.toNat ≤ (lo16 aux0).toNat ∧
        (lo16 aux0).toNat ≤ (hi16 aux0).toNat ∧
        ctorParams.toNat + nfields.toNat < 2 ^ 32 ∧
        rl.fire = .plain ∧
        ((rFlags &&& rflagParamsBlind) ≠ (0 : UInt32) → rl.paramsBlind = true) ∧
        (cvj.levelParams.length ≤ cv.levelParams.length →
          cv.levelParams.length - cvj.levelParams.length ≤ 1 →
          ∀ (us : List Level), us.length = cv.levelParams.length →
          ∀ (j : Nat) (hj : j < cvj.levelParams.length),
            Level.subst cv.levelParams us (.param cvj.levelParams[j]) =
              us[cv.levelParams.length - cvj.levelParams.length + j]!) ∧
        NoLetE RecTyRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a (ce.consts.typeIdAt recCid) RecTyRaw) ∧
        (∀ us : List Level, us.length = cv.levelParams.length →
          RecTyRaw.instantiateLevelParams (List.range us.length) us =
            cv.type.instantiateLevelParams cv.levelParams us) ∧
        NoLetE CtorTyRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a (ce.consts.typeIdAt ctorCid) CtorTyRaw) ∧
        (∀ us : List Level, us.length = cvj.levelParams.length →
          CtorTyRaw.instantiateLevelParams (List.range us.length) us =
            cvj.type.instantiateLevelParams cvj.levelParams us) ∧
        NoLetE RhsRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a rhsRaw RhsRaw) ∧
        (∀ us : List Level, us.length = cv.levelParams.length →
          RhsRaw.instantiateLevelParams (List.range us.length) us =
            rl.rhs.instantiateLevelParams cv.levelParams us)
  proofFastConst : ∀ {cid lim : UInt32} {us : List Level} {e : Expr .anon},
      ce.consts.isVisibleAt cid lim = true →
      (cmetaPropFlags (ce.consts.meta0At cid) &&& pflagAlwaysProp) ≠ (0 : UInt32) →
      us.length = (cmetaNumLvls (ce.consts.meta0At cid)).toNat →
      NoLetE e → e.getAppFn = .const (ce.keyOfCid cid) us →
      isProofFast (envAt lim).find? e = true
  typeSortPropConst : ∀ {dcid lim : UInt32} {dus : List Level} {dom : Expr .anon},
      ce.consts.isVisibleAt dcid lim = true →
      (cmetaPropFlags (ce.consts.meta0At dcid) &&& pflagTypeAlwaysZero) ≠ (0 : UInt32) →
      cmetaTypeArity (ce.consts.meta0At dcid) ≠ (0xFFFF : UInt32) →
      NoLetE dom → dom.getAppFn = .const (ce.keyOfCid dcid) dus →
      dom.numArgs = (cmetaTypeArity (ce.consts.meta0At dcid)).toNat →
      dus.length = (cmetaNumLvls (ce.consts.meta0At dcid)).toNat →
      Ix.Kernel.typeSortPW (envAt lim).find? dom = some (.ifAllZero [])
  indEta       : ∀ {structCid lim : UInt32},
      ce.consts.isVisibleAt structCid lim = true →
      cmetaKind (ce.consts.meta0At structCid) = ckindInd →
      (ce.consts.aux0At structCid &&& indCapEta) ≠ (0 : UInt32) →
      let tblIdx := ce.consts.aux1At structCid
      tblIdx ≠ (0 : UInt32) → tblIdx.toNat < ce.projTbls.structCid.size →
      let ti := tblIdx.toNat
      let ctorCid := (ce.projTbls.ctorCid.getD ti 0) ||| 0
      let numParams := (ce.projTbls.numParams.getD ti 0) ||| 0
      let numFields := (ce.projTbls.numFields.getD ti 0) ||| 0
      ce.consts.isVisibleAt ctorCid lim = true →
      cmetaKind (ce.consts.meta0At ctorCid) = ckindCtor →
      (hi16 (ce.consts.aux0At ctorCid)).toNat = numParams.toNat →
      (lo16 (ce.consts.aux0At ctorCid)).toNat = numFields.toNat →
      0 < numFields.toNat →
      ∃ (cvT : ConstantVal .anon) (caps : Ix.Kernel.IndCaps .anon)
        (cvc : ConstantVal .anon) (IndTyRaw : Expr .anon),
        (envAt lim).find? (ce.keyOfCid structCid) = some (.indInfo cvT caps) ∧
        cvT.levelParams.length = (cmetaNumLvls (ce.consts.meta0At structCid)).toNat ∧
        caps.eta = true ∧
        caps.etaCtor = some (ce.keyOfCid ctorCid) ∧
        caps.etaParams = numParams.toNat ∧
        caps.etaFields = numFields.toNat ∧
        Ix.Kernel.reservedBasisNames.contains (ce.keyOfCid structCid) = false ∧
        Ix.Kernel.reservedBasisNames.contains (ce.keyOfCid ctorCid) = false ∧
        (envAt lim).find? (ce.keyOfCid ctorCid) = some (.ctorInfo cvc numParams.toNat numFields.toNat) ∧
        cvc.levelParams = cvT.levelParams ∧
        NoLetE IndTyRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a (ce.consts.typeIdAt structCid) IndTyRaw) ∧
        (∀ us : List Level, us.length = cvT.levelParams.length →
          IndTyRaw.instantiateLevelParams (List.range us.length) us =
            cvT.type.instantiateLevelParams cvT.levelParams us)
  indUnitLike  : ∀ {structCid lim : UInt32},
      ce.consts.isVisibleAt structCid lim = true →
      structCid ≠ cidPUnit →
      cmetaKind (ce.consts.meta0At structCid) = ckindInd →
      (ce.consts.aux0At structCid &&& indCapUnitLike) ≠ (0 : UInt32) →
      ∃ (cvT : ConstantVal .anon) (caps : Ix.Kernel.IndCaps .anon) (IndTyRaw : Expr .anon),
        (envAt lim).find? (ce.keyOfCid structCid) = some (.indInfo cvT caps) ∧
        cvT.levelParams.length = (cmetaNumLvls (ce.consts.meta0At structCid)).toNat ∧
        caps.unitlike = true ∧
        Ix.Kernel.reservedBasisNames.contains (ce.keyOfCid structCid) = false ∧
        (∀ (us : List Level) (args : List (Expr .anon)) (u : Level),
          us.length = cvT.levelParams.length →
          piResidual (cvT.type.instantiateLevelParams cvT.levelParams us) args = some (.sort u) →
          args.length = caps.unitParams) ∧
        NoLetE IndTyRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a (ce.consts.typeIdAt structCid) IndTyRaw) ∧
        (∀ us : List Level, us.length = cvT.levelParams.length →
          IndTyRaw.instantiateLevelParams (List.range us.length) us =
            cvT.type.instantiateLevelParams cvT.levelParams us)

theorem EnvSim.towerSlotsAll_of_projTable {ce : ConIxEnv} {envAt : UInt32 → Env .anon}
    (hsim : EnvSim ce envAt) {structCid lim : UInt32}
    (hvis : ce.consts.isVisibleAt structCid lim = true)
    (htbl0 : ce.consts.aux1At structCid ≠ (0 : UInt32))
    (htblLt : (ce.consts.aux1At structCid).toNat < ce.projTbls.structCid.size) :
    Ix.Kernel.towerSlotsAll (envAt lim) (ce.keyOfCid structCid)
      (((ce.projTbls.numFields.getD (ce.consts.aux1At structCid).toNat 0) ||| 0).toNat) = true := by
  unfold Ix.Kernel.towerSlotsAll
  rw [List.all_eq_true]
  intro j hj
  rw [List.mem_range] at hj
  have hjLt32 : j < 2 ^ 32 := Nat.lt_trans hj (((ce.projTbls.numFields.getD (ce.consts.aux1At structCid).toNat 0) ||| 0).toNat_lt)
  have hfEq : (UInt32.ofNat j).toNat = j := by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hjLt32]
  obtain ⟨entry, _, hfp, _⟩ := hsim.projTable hvis htbl0 htblLt (fieldIdx := UInt32.ofNat j) (by rw [hfEq]; exact hj)
  rw [hfEq] at hfp
  rw [hfp]; rfl

/-- Head reduction modulo `LevelEquivExpr` (on `zeta`-expanded terms):
`KhmRedLE env d E₁ E₂` means `∃ K, KhmRed env d (zeta E₁) K ∧ LevelEquivExpr K (zeta E₂)`. -/
@[expose] def KhmRedLE (env : Env .anon) (d : Nat) (E₁ E₂ : Expr .anon) : Prop :=
  ∃ K : Expr .anon, KhmRed env d (zeta E₁) K ∧ LevelEquivExpr K (zeta E₂)

/-- Semantic cache entry for `deltaC` (`EpochMap32`, closed constant `head -> level-instantiated body`). -/
@[expose] def DeltaCacheEntry (envAt : UInt32 → Env .anon) (a : ConIxArena) :
    UInt32 → UInt32 → UInt32 → UInt32 → Prop :=
  fun k v reqLim _caps =>
    isSentinel32 v = false ∧
    ∃ Head Body : Expr .anon,
      ExprDenotes a k Head ∧ ExprDenotes a v Body ∧
      (∀ S : Nat → Prop, FVarsOrdered S Body) ∧
      (∀ lim : UInt32, ∀ d : Nat, reqLim.toNat ≤ lim.toNat → KhmRedLE (envAt lim) d Head Body)

theorem deltaCacheInv_mono {envAt : UInt32 → Env .anon} {a a' : ConIxArena}
    {m : EpochMap32} {ep : UInt32} (hextA : ArenaExt a a')
    (hinv : m.Inv (DeltaCacheEntry envAt a) ep) :
    m.Inv (DeltaCacheEntry envAt a') ep := by
  refine ⟨hinv.1, hinv.2.1, fun i hi hst => ?_⟩
  obtain ⟨hNs, Head, Body, hH, hB, hOrd, hRed⟩ := hinv.2.2 i hi hst
  exact ⟨hNs, Head, Body, hH.mono hextA, hB.mono hextA, hOrd, hRed⟩

/-- Semantic cache entry for `rawWhnfC` (`EpochMap32`: pure `KhmRedLE` WHNF cache for `wmIota` major premises). -/
@[expose] def WmWhnfCacheEntry (envAt : UInt32 → Env .anon) (a : ConIxArena) :
    UInt32 → UInt32 → UInt32 → UInt32 → Prop :=
  fun k v reqLim caps =>
    ∃ E W : Expr .anon,
      ExprDenotes a k E ∧ ExprDenotes a v W ∧
      (∀ S : Nat → Prop, FVarsOrdered S E → FVarsOrdered S W) ∧
      (∀ (lim caps' : UInt32) (d : Nat),
        reqLim.toNat ≤ lim.toNat → capsCompatible caps caps' = true →
        CapsSound a.env envAt lim caps' → KhmRedLE (envAt lim) d E W)

theorem rawWhnfCacheInv_mono {envAt : UInt32 → Env .anon} {a a' : ConIxArena}
    {m : EpochMap32} {ep : UInt32} (hextA : ArenaExt a a')
    (hinv : m.Inv (WmWhnfCacheEntry envAt a) ep) :
    m.Inv (WmWhnfCacheEntry envAt a') ep := by
  refine ⟨hinv.1, hinv.2.1, fun i hi hst => ?_⟩
  obtain ⟨E, W, hE, hW, hOrd, hRed⟩ := hinv.2.2 i hi hst
  exact ⟨E, W, hE.mono hextA, hW.mono hextA, hOrd,
         fun lim caps' d hlim hcomp hcs => hRed lim caps' d hlim hcomp (hextA.env_eq_get ▸ hcs)⟩

/-- Semantic cache entry for `instC` (`EpochMap64`: pure syntactic `(constExpr, rawExpr) ↦ instExpr`). -/
@[expose] def InstCacheEntry (a : ConIxArena) :
    UInt64 → UInt32 → UInt32 → UInt32 → Prop :=
  fun k v _ _ =>
    isSentinel32 v = false ∧
    ∃ (constE rawE : ExprId) (kC : Key .anon) (us : List Level) (Raw Out : Expr .anon),
      k = packPair30 constE rawE ∧
      ExprDenotes a constE (.const kC us) ∧
      ExprDenotes a rawE Raw ∧
      ExprDenotes a v Out ∧
      LevelEquivExpr (Raw.instantiateLevelParams (List.range us.length) us) Out

theorem instCacheInv_mono {a a' : ConIxArena}
    {m : EpochMap64} {ep : UInt32} (hextA : ArenaExt a a')
    (hinv : m.Inv (InstCacheEntry a) ep) :
    m.Inv (InstCacheEntry a') ep := by
  refine ⟨hinv.1, hinv.2.1, fun i hi hst => ?_⟩
  obtain ⟨hNs, cE, rE, kC, us, Raw, Out, hk, hC, hR, hO, hLE⟩ := hinv.2.2 i hi hst
  exact ⟨hNs, cE, rE, kC, us, Raw, Out, hk, hC.mono hextA, hR.mono hextA, hO.mono hextA, hLE⟩

/-- Complete state invariant for `WmState`. -/
structure WmFullStateInv (envAt : UInt32 → Env .anon) (st : WmState) : Prop where
  arenaInv     : ArenaInv st.arena
  wmWF         : st.wm.WellFormed
  rawWhnfCache : st.rawWhnfC.Inv (WmWhnfCacheEntry envAt st.arena) st.curEpoch
  deltaCache   : st.deltaC.Inv (DeltaCacheEntry envAt st.arena) st.curEpoch
  instCache    : st.instC.Inv (InstCacheEntry st.arena) st.curEpoch
  lvlCache     : LvlLeqCacheInv st.arena st.curEpoch st.lvlLeqC
  envSim       : EnvSim st.arena.env envAt
  capsSound    : CapsSound st.arena.env envAt st.taskLimit st.taskCaps
  readLimLe    : st.maxReadLim.toNat ≤ st.taskLimit.toNat

theorem WmFullStateInv.toLvl {envAt : UInt32 → Env .anon} {st : WmState}
    (h : WmFullStateInv envAt st) : WmLvlStateInv st :=
  ⟨h.arenaInv.lvlInv, h.lvlCache⟩

theorem WmFullStateInv.withArena {envAt : UInt32 → Env .anon} {st : WmState} {a' : ConIxArena}
    (h : WmFullStateInv envAt st) (hext : ArenaExt st.arena a') (hi' : ArenaInv a') :
    WmFullStateInv envAt { st with arena := a' } :=
  ⟨hi', h.wmWF, rawWhnfCacheInv_mono hext h.rawWhnfCache, deltaCacheInv_mono hext h.deltaCache,
   instCacheInv_mono hext h.instCache, lvlLeqCacheInv_mono hext h.lvlCache,
   hext.env_eq_get ▸ h.envSim, hext.env_eq_get ▸ h.capsSound, h.readLimLe⟩

theorem WmFullStateInv.withWm {envAt : UInt32 → Env .anon} {st : WmState} {wm' : WmArea}
    (h : WmFullStateInv envAt st) (hwm' : wm'.WellFormed) :
    WmFullStateInv envAt { st with wm := wm' } :=
  ⟨h.arenaInv, hwm', h.rawWhnfCache, h.deltaCache, h.instCache, h.lvlCache,
   h.envSim, h.capsSound, h.readLimLe⟩

theorem WmFullStateInv.withArenaWm {envAt : UInt32 → Env .anon} {st : WmState}
    {a' : ConIxArena} {wm' : WmArea}
    (h : WmFullStateInv envAt st) (hext : ArenaExt st.arena a') (hi' : ArenaInv a')
    (hwm' : wm'.WellFormed) :
    WmFullStateInv envAt { st with arena := a', wm := wm' } :=
  ⟨hi', hwm', rawWhnfCacheInv_mono hext h.rawWhnfCache, deltaCacheInv_mono hext h.deltaCache,
   instCacheInv_mono hext h.instCache, lvlLeqCacheInv_mono hext h.lvlCache,
   hext.env_eq_get ▸ h.envSim, hext.env_eq_get ▸ h.capsSound, h.readLimLe⟩

theorem WmFullStateInv.withArenaWmDelta {envAt : UInt32 → Env .anon} {st : WmState}
    {a' : ConIxArena} {wm' : WmArea} {dc' : EpochMap32}
    (h : WmFullStateInv envAt st) (hext : ArenaExt st.arena a') (hi' : ArenaInv a')
    (hwm' : wm'.WellFormed) (hdc' : dc'.Inv (DeltaCacheEntry envAt a') st.curEpoch) :
    WmFullStateInv envAt { st with arena := a', wm := wm', deltaC := dc' } :=
  ⟨hi', hwm', rawWhnfCacheInv_mono hext h.rawWhnfCache, hdc',
   instCacheInv_mono hext h.instCache, lvlLeqCacheInv_mono hext h.lvlCache,
   hext.env_eq_get ▸ h.envSim, hext.env_eq_get ▸ h.capsSound, h.readLimLe⟩

theorem WmFullStateInv.withArenaWmInst {envAt : UInt32 → Env .anon} {st : WmState}
    {a' : ConIxArena} {wm' : WmArea} {ic' : EpochMap64}
    (h : WmFullStateInv envAt st) (hext : ArenaExt st.arena a') (hi' : ArenaInv a')
    (hwm' : wm'.WellFormed) (hic' : ic'.Inv (InstCacheEntry a') st.curEpoch) :
    WmFullStateInv envAt { st with arena := a', wm := wm', instC := ic' } :=
  ⟨hi', hwm', rawWhnfCacheInv_mono hext h.rawWhnfCache, deltaCacheInv_mono hext h.deltaCache,
   hic', lvlLeqCacheInv_mono hext h.lvlCache,
   hext.env_eq_get ▸ h.envSim, hext.env_eq_get ▸ h.capsSound, h.readLimLe⟩

theorem WmFullStateInv.ofLvlState {envAt : UInt32 → Env .anon} {st st' : WmState}
    (h : WmFullStateInv envAt st) (hext : ArenaExt st.arena st'.arena)
    (hexpr : st'.arena.scratchExprs = st.arena.scratchExprs)
    (hwm : st'.wm = st.wm)
    (hcaches : (st'.rawWhnfC, st'.deltaC, st'.instC) = (st.rawWhnfC, st.deltaC, st.instC))
    (hep : st'.curEpoch = st.curEpoch) (htl : st'.taskLimit = st.taskLimit)
    (htc : st'.taskCaps = st.taskCaps) (hmr : st'.maxReadLim = st.maxReadLim)
    (hlvl : WmLvlStateInv st') :
    WmFullStateInv envAt st' :=
  have ⟨hrwc, hrest⟩ := Prod.mk.inj hcaches
  have ⟨hdc, hic⟩ := Prod.mk.inj hrest
  ⟨arenaInv_of_same_exprCount h.arenaInv hext hlvl.1 (by rw [hexpr]; exact h.arenaInv.sizesOk) (by rw [hexpr]),
   hwm ▸ h.wmWF,
   hrwc ▸ hep ▸ rawWhnfCacheInv_mono hext h.rawWhnfCache,
   hdc ▸ hep ▸ deltaCacheInv_mono hext h.deltaCache,
   hic ▸ hep ▸ instCacheInv_mono hext h.instCache,
   hlvl.2,
   hext.env_eq_get ▸ h.envSim, htl ▸ htc ▸ hext.env_eq_get ▸ h.capsSound, hmr ▸ htl ▸ h.readLimLe⟩

theorem noteReadLim_spec {envAt : UInt32 → Env .anon} {st : WmState} {lim : UInt32}
    (h : WmFullStateInv envAt st) (hle : lim.toNat ≤ st.taskLimit.toNat) :
    let st' := st.noteReadLim lim
    st'.arena = st.arena ∧ st'.wm = st.wm ∧ st'.lvlLeqC = st.lvlLeqC ∧
    st'.curEpoch = st.curEpoch ∧ st'.taskLimit = st.taskLimit ∧ st'.taskCaps = st.taskCaps ∧
    st.maxReadLim.toNat ≤ st'.maxReadLim.toNat ∧
    lim.toNat ≤ st'.maxReadLim.toNat ∧
    WmFullStateInv envAt st' := by
  unfold WmState.noteReadLim
  cases hle0 : u32Le lim st.maxReadLim with
  | true =>
    simp only [↓reduceIte]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
           Nat.le_refl _, (u32Le_eq_true _ _).mp hle0, h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : st.maxReadLim.toNat < lim.toNat := by
      by_cases h0 : st.maxReadLim.toNat < lim.toNat
      · exact h0
      · exfalso; rw [(u32Le_eq_true _ _).mpr (by omega)] at hle0; exact Bool.noConfusion hle0
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
           by omega, Nat.le_refl _,
           ⟨h.arenaInv, h.wmWF, h.rawWhnfCache, h.deltaCache, h.instCache, h.lvlCache,
            h.envSim, h.capsSound, hle⟩⟩

private theorem wmInstLevelsCached_miss_eq (st : WmState) (constExpr rawExpr : ExprId) (nLvls instFuel : Nat)
    (hskip : ¬(Nat.beq nLvls 0 || !st.arena.exprHasLP rawExpr) = true)
    (hhit : ¬(st.instC.getSessionRaw (packPair30 constExpr rawExpr) st.curEpoch != notFound32) = true) :
    wmInstLevelsCached st constExpr rawExpr nLvls instFuel =
      (let (wm1, okL) := pushConstLvlsLoop st.arena constExpr nLvls nLvls 0 st.wm
       if !okL then ({ st with wm := wm1.setLvlSp st.wm.lvlSp }, fallbackSentinel32)
       else
         let (a1, res) := exprInstLevels wm1 st.wm.lvlSp (UInt32.ofNat nLvls) st.curEpoch instFuel st.arena rawExpr
         let wm2 := wm1.setLvlSp st.wm.lvlSp
         if isSentinel32 res then ({ st with arena := a1, wm := wm2 }, res)
         else ({ st with arena := a1, wm := wm2, instC := st.instC.insertSession (packPair30 constExpr rawExpr) res st.curEpoch }, res)) := by
  unfold wmInstLevelsCached
  rw [ite_eq_right hskip, ite_eq_right hhit]

theorem wmInstLevelsCached_sound {envAt : UInt32 → Env .anon} {st : WmState}
    {constExpr rawExpr : ExprId} {nLvls instFuel : Nat}
    {kC : Key .anon} {us : List Level} {Raw : Expr .anon}
    (hst : WmFullStateInv envAt st)
    (hconst : ExprDenotes st.arena constExpr (.const kC us))
    (hlen : us.length = nLvls)
    (hraw : ExprDenotes st.arena rawExpr Raw)
    (hnl : NoLetE Raw) :
    let (st', res) := wmInstLevelsCached st constExpr rawExpr nLvls instFuel
    ArenaExt st.arena st'.arena ∧
    WmFullStateInv envAt st' ∧
    st'.curEpoch = st.curEpoch ∧ st'.taskLimit = st.taskLimit ∧
    st'.taskCaps = st.taskCaps ∧ st'.maxReadLim = st.maxReadLim ∧
    st'.wm.argStack = st.wm.argStack ∧ st'.wm.argSp = st.wm.argSp ∧ st'.wm.argCap = st.wm.argCap ∧
    st'.wm.projStruct = st.wm.projStruct ∧ st'.wm.projField = st.wm.projField ∧
    st'.wm.projArgMark = st.wm.projArgMark ∧ st'.wm.projSp = st.wm.projSp ∧ st'.wm.projCap = st.wm.projCap ∧
    st'.wm.lvlSp = st.wm.lvlSp ∧ st'.wm.lvlCap = st.wm.lvlCap ∧
    (isSentinel32 res = false →
      ∃ Out : Expr .anon,
        ExprDenotes st'.arena res Out ∧
        LevelEquivExpr (Raw.instantiateLevelParams (List.range us.length) us) Out) := by
  by_cases hskip : (Nat.beq nLvls 0 || !st.arena.exprHasLP rawExpr) = true
  · unfold wmInstLevelsCached; rw [ite_eq_left hskip]; dsimp only
    refine ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            fun _ => ⟨Raw, hraw, ?_⟩⟩
    rcases (Bool.or_eq_true _ _).mp hskip with hz | hnlp
    · have hus0 : us.length = 0 := hlen.trans (Nat.eq_of_beq_eq_true hz)
      have hnil : us = [] := List.eq_nil_of_length_eq_zero hus0
      subst hnil
      have hsub0 : ∀ u : Level, Level.subst [] [] u = u := by
        intro u; induction u with
        | zero => rfl
        | succ _ ih => exact congrArg Level.succ ih
        | max _ _ i1 i2 => unfold Level.subst; rw [i1, i2]
        | imax _ _ i1 i2 => unfold Level.subst; rw [i1, i2]
        | param _ => rfl
      have hpw0 : ∀ pw : PropWhen, Level.substPW [] [] pw = pw := by
        intro pw; rw [PropWhen.eq_iff_holds]; intro φ; rw [Level.holds_substPW]; rfl
      have hrawEq : Raw.instantiateLevelParams [] [] = Raw := by
        clear hraw hconst hnl
        induction Raw with
        | bvar _ | lit _ => rfl
        | fvar _ _ ih => exact congrArg _ ih
        | sort u => exact congrArg Expr.sort (hsub0 u)
        | const _ vs =>
          exact congrArg (Expr.const _) (by
            induction vs with
            | nil => rfl
            | cons a as ih => rw [List.map_cons, hsub0, ih])
        | app _ _ i1 i2 => unfold Expr.instantiateLevelParams; rw [i1, i2]
        | lam _ _ mb i1 i2 => unfold Expr.instantiateLevelParams; rw [i1, i2, hpw0]
        | forallE _ _ mb i1 i2 => unfold Expr.instantiateLevelParams; rw [i1, i2, hpw0]
        | letE _ _ _ _ i1 i2 i3 => unfold Expr.instantiateLevelParams; rw [i1, i2, i3]
        | proj _ _ _ ih => exact congrArg _ ih
      change LevelEquivExpr (Raw.instantiateLevelParams [] []) Raw
      rw [hrawEq]; exact noLetE_levelEquiv_refl hnl
    · have hno : st.arena.exprHasLP rawExpr = false := by
        cases hb : st.arena.exprHasLP rawExpr with | false => rfl | true => rw [hb] at hnlp; exact Bool.noConfusion hnlp
      exact exprNoLP_inst_levelEquiv hnl ((hst.arenaInv.metaOk hraw).noLP hno) us
  · by_cases hhit : (st.instC.getSessionRaw (packPair30 constExpr rawExpr) st.curEpoch != notFound32) = true
    · unfold wmInstLevelsCached; rw [ite_eq_right hskip, ite_eq_left hhit]; dsimp only
      have hne : st.instC.getSessionRaw (packPair30 constExpr rawExpr) st.curEpoch ≠ notFound32 :=
        (bneU32_eq_true _ _).mp hhit
      obtain ⟨_, _, hns, cE, rE, kC', us', Raw', Out, hk, hC', hR', hO', hLE'⟩ :=
        EpochMap64.getSessionRaw_sound hst.instCache (packPair30 constExpr rawExpr) hne
      rw [packPair30_and_keyMask63] at hk
      have ⟨hmC, hmR⟩ := packPair30_mag_eq_mr hk
      have hCEq := (exprDenotes_of_mag_eq_mr hst.arenaInv hC' hconst.real hmC.symm).det hconst
      have hREq := (exprDenotes_of_mag_eq_mr hst.arenaInv hR' hraw.real hmR.symm).det hraw
      injection hCEq with _ husEq
      subst husEq; subst hREq
      exact ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
             fun _ => ⟨Out, hO', hLE'⟩⟩
    · rw [wmInstLevelsCached_miss_eq st constExpr rawExpr nLvls instFuel hskip hhit]
      have hpush := pushConstLvlsLoop_spec st.arena constExpr nLvls nLvls 0 st.wm (Nat.zero_add _) hst.wmWF
      rcases hrp : pushConstLvlsLoop st.arena constExpr nLvls nLvls 0 st.wm with ⟨wm1, okL⟩
      rw [hrp] at hpush; dsimp only at hpush
      obtain ⟨hwm1, haS1, haSp1, haC1, _, _, _, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlC1, _, _, hokL⟩ := hpush
      have hwm2WF : (wm1.setLvlSp st.wm.lvlSp).WellFormed :=
        WmArea.setLvlSp_wf hwm1 (by rw [hlC1]; exact hst.wmWF.2.2.2.2.2.2.2.2.1)
      cases hokb : okL with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hst.withWm hwm2WF, trivial, trivial, trivial, trivial,
               haS1, haSp1, haC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, rfl, hlC1,
               fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hlSp1, hget1⟩ := hokL hokb
        have hlt32 : wm1.lvlSp.toNat < 2 ^ 32 := UInt32.toNat_lt wm1.lvlSp
        have hnLt : nLvls < 2 ^ 32 := by omega
        have hnU32 : (UInt32.ofNat nLvls).toNat = nLvls := u32_ofNat_toNat hnLt
        have hct : isConstTag (st.arena.exprTag constExpr) = true := by
          cases hconst with
          | const0 _ ht _ => rw [ht]; decide
          | const1 _ ht _ _ _ => rw [ht]; decide
          | const _ ht _ _ _ _ _ => rw [ht]; decide
        obtain ⟨us', hce', _, hlvlAt⟩ := hconst.const_inv hct
        injection hce' with _ hus'Eq; subst hus'Eq
        have hslice : WmLvlSliceDenotes st.arena wm1 st.wm.lvlSp (UInt32.ofNat nLvls) us := by
          refine ⟨hlen.trans hnU32.symm, by rw [hnU32]; omega, fun k hk => ?_⟩
          rw [hget1 k (by omega), Nat.zero_add]
          exact hlvlAt k hk
        have hinst := exprInstLevels_sound wm1 st.wm.lvlSp (UInt32.ofNat nLvls) st.curEpoch instFuel
          st.arena rawExpr hst.arenaInv hslice hraw hnl
        rcases hri : exprInstLevels wm1 st.wm.lvlSp (UInt32.ofNat nLvls) st.curEpoch instFuel
            st.arena rawExpr with ⟨a1, res1⟩
        rw [hri] at hinst; dsimp only at hinst
        obtain ⟨hext1, hi1, hokRes⟩ := hinst
        cases hsb : isSentinel32 res1 with
        | true =>
          simp only [hsb, ↓reduceIte]
          exact ⟨hext1, hst.withArenaWm hext1 hi1 hwm2WF, trivial, trivial, trivial, trivial,
                 haS1, haSp1, haC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, rfl, hlC1,
                 fun h => Bool.noConfusion h⟩
        | false =>
          simp only [hsb, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨Out, hOutD, hOutLE⟩ := hokRes hsb
          have hic1 : (st.instC.insertSession (packPair30 constExpr rawExpr) res1 st.curEpoch).Inv
              (InstCacheEntry a1) st.curEpoch :=
            EpochMap64.insertSession_inv (instCacheInv_mono hext1 hst.instCache) fun _ _ =>
              ⟨hsb, constExpr, rawExpr, kC, us, Raw, Out, packPair30_and_keyMask63 constExpr rawExpr,
               hconst.mono hext1, hraw.mono hext1, hOutD, hOutLE⟩
          exact ⟨hext1, hst.withArenaWmInst hext1 hi1 hwm2WF hic1, trivial, trivial, trivial, trivial,
                 haS1, haSp1, haC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, rfl, hlC1,
                 fun _ => ⟨Out, hOutD, hOutLE⟩⟩


end Ix.ConIx.Verify
