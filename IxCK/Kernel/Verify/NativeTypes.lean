module

public import IxCK.Kernel.Checker.NativeTypes
public import IxCK.Kernel.Verify.SubstFast
public import IxCK.Kernel.Verify.EqFast
public import IxCK.Kernel.Verify.KeyTrie
public import IxCK.Kernel.Verify.LevelFast
public import IxCK.Kernel.Rules.Rel
public import IxCK.Kernel.Rules.Annot
public import IxCK.Kernel.Rules.Transport

set_option linter.unusedSimpArgs false

public section

/-!
# Soundness and exact erasure specifications for `IxCK/Kernel/Checker/NativeTypes.lean`

Establishes:
1. Soundness and reflexivity of zero-allocation byte/key equality (`keyEqArr`, `addressEqArr`,
   `stringEqArr`, `nameEqArr`) and `PtrEqReflect`-ready structural equality (`hexprEqFO`).
2. `HExpr.Wf` (closure of the 10 `HExpr.mk*` constructors), canonical uniqueness
   (`HExpr.Wf.eq_of_toExpr_eq`), and exact metadata erasure (`bvarBound`, `fvarBound`,
   `maxLP`, `hasLet`, `hasLetProj`, `looseBVarsBounded`, `hasFvar`, `clampDepth`).
3. Exact erasure and `HExpr.Wf` preservation for all non-memo `HExpr` operations,
   `InternCache.intern*`, and `SubstMemo`-accelerated DAG walks.
4. Slotwise soundness (`Sound`) and monotonic environment weakening (`weaken`) for all
   pure-`Array` caches (`ExprCache`, `AnnotCache`, `DefEqCache`, `LvlEquivCache`,
   `ConstInstCache`, `RuleBodyCache`, `SubstMemo`, `InternCache`) and `CheckCache.Ok`.
5. `HConstInfo.Wf`, `KeyTable` invariant, `HEnvAgree`, `FinalHCapsMatch`, and `FinalHEnvAgree`.
-/

namespace Ix.Kernel

open Ix.Kernel.Rules

/-! ## Section 1: Zero-allocation `ByteArray`, `Address`, `String`, `Name`, `Key` equality -/

private theorem array_getD_eq_getElem {α : Type} [Inhabited α] (a : Array α) {i : Nat}
    (hi : i < a.size) (d : α) : a.getD i d = a[i] := by
  simp [Array.getD, hi]

private theorem array_getD_of_ge {α : Type} [Inhabited α] (a : Array α) {i : Nat}
    (hi : a.size ≤ i) (d : α) : a.getD i d = d := by
  have hlt : ¬ (i < a.size) := Nat.not_lt.mpr hi
  simp [Array.getD, hlt]

theorem bytesEqRev_sound (a b : Array UInt8) :
    ∀ (n : Nat), bytesEqRev n a b = true →
      ∀ j, j < n → a.getD j 0 = b.getD j 0
  | 0, _, j, hj => by omega
  | n + 1, h, j, hj => by
    unfold bytesEqRev at h
    by_cases h1 : Nat.blt n a.size = true
    · rw [dif_pos h1] at h
      by_cases h2 : Nat.blt n b.size = true
      · rw [dif_pos h2] at h
        simp only [Bool.and_eq_true] at h
        by_cases hjn : j = n
        · subst hjn
          have hlt1 : j < a.size := Nat.le_of_ble_eq_true h1
          have hlt2 : j < b.size := Nat.le_of_ble_eq_true h2
          rw [array_getD_eq_getElem a hlt1, array_getD_eq_getElem b hlt2]
          exact UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true h.1)
        · exact bytesEqRev_sound a b n h.2 j (by omega)
      · rw [dif_neg h2] at h; exact nomatch h
    · rw [dif_neg h1] at h
      by_cases h2 : Nat.blt n b.size = true
      · rw [ite_eq_left h2] at h; exact nomatch h
      · rw [ite_eq_right h2] at h
        by_cases hjn : j = n
        · subst hjn
          have hge1 : a.size ≤ j := Nat.le_of_not_lt fun hlt => h1 (Nat.ble_eq_true_of_le hlt)
          have hge2 : b.size ≤ j := Nat.le_of_not_lt fun hlt => h2 (Nat.ble_eq_true_of_le hlt)
          rw [array_getD_of_ge a hge1, array_getD_of_ge b hge2]
        · exact bytesEqRev_sound a b n h j (by omega)

theorem bytesEqRev_refl (a : Array UInt8) :
    ∀ (n : Nat), bytesEqRev n a a = true
  | 0 => rfl
  | n + 1 => by
    unfold bytesEqRev
    by_cases h1 : Nat.blt n a.size = true
    · rw [dif_pos h1, dif_pos h1]
      simp only [Nat.beq_refl, Bool.true_and]
      exact bytesEqRev_refl a n
    · rw [dif_neg h1, ite_eq_right h1]
      exact bytesEqRev_refl a n

theorem addressEqArr_sound {a b : Address} (h : addressEqArr a b = true) : a = b := by
  unfold addressEqArr at h
  by_cases hsz : Nat.beq a.hash.data.size b.hash.data.size = true
  · rw [ite_eq_left hsz] at h
    have hszEq : a.hash.data.size = b.hash.data.size := Nat.eq_of_beq_eq_true hsz
    have hget := bytesEqRev_sound a.hash.data b.hash.data a.hash.data.size h
    have hdata : a.hash.data = b.hash.data := by
      apply Array.ext
      · exact hszEq
      · intro i hi1 hi2
        have h1 := hget i hi1
        rw [array_getD_eq_getElem a.hash.data hi1, array_getD_eq_getElem b.hash.data hi2] at h1
        exact h1
    cases a with
    | mk ha =>
      cases b with
      | mk hb =>
        cases ha; cases hb
        dsimp only at hdata
        subst hdata
        rfl
  · rw [ite_eq_right hsz] at h; exact nomatch h

theorem addressEqArr_refl (a : Address) : addressEqArr a a = true := by
  unfold addressEqArr
  simp only [Nat.beq_refl, ↓reduceIte]
  exact bytesEqRev_refl a.hash.data a.hash.data.size

theorem stringEqArr_sound {a b : String} (h : stringEqArr a b = true) : a = b := by
  unfold stringEqArr at h
  by_cases hsz : Nat.beq a.toByteArray.data.size b.toByteArray.data.size = true
  · rw [ite_eq_left hsz] at h
    have hszEq : a.toByteArray.data.size = b.toByteArray.data.size := Nat.eq_of_beq_eq_true hsz
    have hget := bytesEqRev_sound a.toByteArray.data b.toByteArray.data a.toByteArray.data.size h
    have hdata : a.toByteArray.data = b.toByteArray.data := by
      apply Array.ext
      · exact hszEq
      · intro i hi1 hi2
        have h1 := hget i hi1
        rw [array_getD_eq_getElem a.toByteArray.data hi1,
            array_getD_eq_getElem b.toByteArray.data hi2] at h1
        exact h1
    have hba : a.toByteArray = b.toByteArray := by
      cases h1 : a.toByteArray
      cases h2 : b.toByteArray
      rw [h1, h2] at hdata
      dsimp only at hdata
      subst hdata; rfl
    exact String.toByteArray_inj.mp hba
  · rw [ite_eq_right hsz] at h; exact nomatch h

theorem stringEqArr_refl (a : String) : stringEqArr a a = true := by
  unfold stringEqArr
  simp only [Nat.beq_refl, ↓reduceIte]
  exact bytesEqRev_refl a.toByteArray.data a.toByteArray.data.size

theorem litEqArr_sound {a b : Literal} (h : litEqArr a b = true) : a = b := by
  cases a <;> cases b <;> simp only [litEqArr] at h
  · exact congrArg Literal.natVal (Nat.eq_of_beq_eq_true h)
  · exact nomatch h
  · exact nomatch h
  · exact congrArg Literal.strVal (stringEqArr_sound h)

theorem litEqArr_refl (a : Literal) : litEqArr a a = true := by
  cases a with
  | natVal n => exact Nat.beq_refl n
  | strVal s => exact stringEqArr_refl s

@[simp] theorem litEqArr_eq (a b : Literal) : litEqArr a b = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  exact ⟨litEqArr_sound, fun h => h ▸ litEqArr_refl a⟩

theorem nameEqArr_sound : ∀ {a b : Name}, nameEqArr a b = true → a = b
  | .anonymous, .anonymous, _ => rfl
  | .anonymous, .str _ _, h => nomatch h
  | .anonymous, .num _ _, h => nomatch h
  | .str _ _, .anonymous, h => nomatch h
  | .str _ _, .num _ _, h => nomatch h
  | .num _ _, .anonymous, h => nomatch h
  | .num _ _, .str _ _, h => nomatch h
  | .str p₁ s₁, .str p₂ s₂, h => by
    simp only [nameEqArr, Bool.and_eq_true] at h
    rw [stringEqArr_sound h.1, nameEqArr_sound h.2]
  | .num p₁ n₁, .num p₂ n₂, h => by
    simp only [nameEqArr, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, nameEqArr_sound h.2]

theorem nameEqArr_refl : ∀ (a : Name), nameEqArr a a = true
  | .anonymous => rfl
  | .str p s => by simp only [nameEqArr, stringEqArr_refl, nameEqArr_refl p, Bool.and_self]
  | .num p n => by simp only [nameEqArr, Nat.beq_refl, nameEqArr_refl p, Bool.and_self]

theorem keyIdEqArr_sound {md : Mode} {a b : md.Id} (h : keyIdEqArr a b = true) : a = b := by
  cases md with
  | anon => exact addressEqArr_sound h
  | «meta» => exact addressEqArr_sound h
  | source => exact nameEqArr_sound h

theorem keyIdEqArr_refl {md : Mode} (a : md.Id) : keyIdEqArr a a = true := by
  cases md with
  | anon => exact addressEqArr_refl a
  | «meta» => exact addressEqArr_refl a
  | source => exact nameEqArr_refl a

theorem keyEqArr_sound {md : Mode} : ∀ {a b : Key md}, keyEqArr a b = true → a = b
  | .id a, .id b, h => congrArg Key.id (keyIdEqArr_sound h)
  | .id _, .role _, h => nomatch h
  | .id _, .aux _ _, h => nomatch h
  | .role _, .id _, h => nomatch h
  | .role r₁, .role r₂, h => by
    simp only [keyEqArr, roleEqFO_eq, beq_iff_eq] at h
    exact congrArg Key.role h
  | .role _, .aux _ _, h => nomatch h
  | .aux _ _, .id _, h => nomatch h
  | .aux _ _, .role _, h => nomatch h
  | .aux k₁ d₁, .aux k₂ d₂, h => by
    simp only [keyEqArr, Bool.and_eq_true, derivedEqFO_eq, beq_iff_eq] at h
    rw [keyEqArr_sound h.2, h.1]

theorem keyEqArr_refl {md : Mode} : ∀ (a : Key md), keyEqArr a a = true
  | .id a => keyIdEqArr_refl a
  | .role r => by simp only [keyEqArr, roleEqFO_eq, beq_self_eq_true]
  | .aux k d => by
    simp only [keyEqArr, derivedEqFO_eq, beq_self_eq_true, Bool.true_and]
    exact keyEqArr_refl k

@[simp] theorem keyEqArr_eq {md : Mode} (a b : Key md) : keyEqArr a b = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  exact ⟨keyEqArr_sound, fun h => h ▸ keyEqArr_refl a⟩

/-! ## Section 2: Unconditional `hexprEqFO_toExpr` and `HExpr.Wf` -/

/-- Unconditional erasure soundness of `hexprEqFO` (zero `Wf` hypothesis needed!). -/
theorem hexprEqFO_toExpr {md : Mode} :
    ∀ {a b : HExpr md}, hexprEqFO a b = true → a.toExpr = b.toExpr
  | .bvar _ _ i₁, .bvar _ _ i₂, h => by
    simp only [hexprEqFO, Bool.and_eq_true] at h
    exact congrArg Expr.bvar (Nat.eq_of_beq_eq_true h.2)
  | .fvar _ _ i₁ t₁, .fvar _ _ i₂ t₂, h => by
    simp only [hexprEqFO, Bool.and_eq_true] at h
    simp only [HExpr.toExpr]
    rw [Nat.eq_of_beq_eq_true h.1.2, hexprEqFO_toExpr h.2]
  | .sort _ _ u₁, .sort _ _ u₂, h => by
    simp only [hexprEqFO, Bool.and_eq_true, levelEqFO_eq, beq_iff_eq] at h
    exact congrArg Expr.sort h.2
  | .const _ _ n₁ us₁, .const _ _ n₂ us₂, h => by
    simp only [hexprEqFO, Bool.and_eq_true, keyEqArr_eq, levelListEqFO_eq, beq_iff_eq] at h
    simp only [HExpr.toExpr]
    rw [h.1.2, h.2]
  | .app _ _ f₁ a₁, .app _ _ f₂ a₂, h => by
    simp only [hexprEqFO, Bool.and_eq_true] at h
    simp only [HExpr.toExpr]
    rw [hexprEqFO_toExpr h.2, hexprEqFO_toExpr h.1.2]
  | .lam _ _ t₁ b₁ m₁, .lam _ _ t₂ b₂ m₂, h => by
    simp only [hexprEqFO, Bool.and_eq_true, beq_iff_eq] at h
    simp only [HExpr.toExpr]
    rw [hexprEqFO_toExpr h.1.2, hexprEqFO_toExpr h.2, h.1.1.2]
  | .forallE _ _ t₁ b₁ m₁, .forallE _ _ t₂ b₂ m₂, h => by
    simp only [hexprEqFO, Bool.and_eq_true, beq_iff_eq] at h
    simp only [HExpr.toExpr]
    rw [hexprEqFO_toExpr h.1.2, hexprEqFO_toExpr h.2, h.1.1.2]
  | .letE _ _ t₁ v₁ b₁ l₁, .letE _ _ t₂ v₂ b₂ l₂, h => by
    simp only [hexprEqFO, Bool.and_eq_true, letMetaEqFO_eq, beq_iff_eq] at h
    simp only [HExpr.toExpr]
    rw [hexprEqFO_toExpr h.1.1.2, hexprEqFO_toExpr h.1.2, hexprEqFO_toExpr h.2, h.1.1.1.2]
  | .lit _ _ l₁, .lit _ _ l₂, h => by
    simp only [hexprEqFO, Bool.and_eq_true, litEqArr_eq, beq_iff_eq] at h
    exact congrArg Expr.lit h.2
  | .proj _ _ s₁ i₁ e₁, .proj _ _ s₂ i₂ e₂, h => by
    simp only [hexprEqFO, Bool.and_eq_true, keyEqArr_eq, beq_iff_eq] at h
    simp only [HExpr.toExpr]
    rw [h.1.2, Nat.eq_of_beq_eq_true h.1.1.2, hexprEqFO_toExpr h.2]
  | .bvar _ _ _, .fvar _ _ _ _, h | .bvar _ _ _, .sort _ _ _, h | .bvar _ _ _, .const _ _ _ _, h
  | .bvar _ _ _, .app _ _ _ _, h | .bvar _ _ _, .lam _ _ _ _ _, h | .bvar _ _ _, .forallE _ _ _ _ _, h
  | .bvar _ _ _, .letE _ _ _ _ _ _, h | .bvar _ _ _, .lit _ _ _, h | .bvar _ _ _, .proj _ _ _ _ _, h
  | .fvar _ _ _ _, .bvar _ _ _, h | .fvar _ _ _ _, .sort _ _ _, h | .fvar _ _ _ _, .const _ _ _ _, h
  | .fvar _ _ _ _, .app _ _ _ _, h | .fvar _ _ _ _, .lam _ _ _ _ _, h | .fvar _ _ _ _, .forallE _ _ _ _ _, h
  | .fvar _ _ _ _, .letE _ _ _ _ _ _, h | .fvar _ _ _ _, .lit _ _ _, h | .fvar _ _ _ _, .proj _ _ _ _ _, h
  | .sort _ _ _, .bvar _ _ _, h | .sort _ _ _, .fvar _ _ _ _, h | .sort _ _ _, .const _ _ _ _, h
  | .sort _ _ _, .app _ _ _ _, h | .sort _ _ _, .lam _ _ _ _ _, h | .sort _ _ _, .forallE _ _ _ _ _, h
  | .sort _ _ _, .letE _ _ _ _ _ _, h | .sort _ _ _, .lit _ _ _, h | .sort _ _ _, .proj _ _ _ _ _, h
  | .const _ _ _ _, .bvar _ _ _, h | .const _ _ _ _, .fvar _ _ _ _, h | .const _ _ _ _, .sort _ _ _, h
  | .const _ _ _ _, .app _ _ _ _, h | .const _ _ _ _, .lam _ _ _ _ _, h | .const _ _ _ _, .forallE _ _ _ _ _, h
  | .const _ _ _ _, .letE _ _ _ _ _ _, h | .const _ _ _ _, .lit _ _ _, h | .const _ _ _ _, .proj _ _ _ _ _, h
  | .app _ _ _ _, .bvar _ _ _, h | .app _ _ _ _, .fvar _ _ _ _, h | .app _ _ _ _, .sort _ _ _, h
  | .app _ _ _ _, .const _ _ _ _, h | .app _ _ _ _, .lam _ _ _ _ _, h | .app _ _ _ _, .forallE _ _ _ _ _, h
  | .app _ _ _ _, .letE _ _ _ _ _ _, h | .app _ _ _ _, .lit _ _ _, h | .app _ _ _ _, .proj _ _ _ _ _, h
  | .lam _ _ _ _ _, .bvar _ _ _, h | .lam _ _ _ _ _, .fvar _ _ _ _, h | .lam _ _ _ _ _, .sort _ _ _, h
  | .lam _ _ _ _ _, .const _ _ _ _, h | .lam _ _ _ _ _, .app _ _ _ _, h | .lam _ _ _ _ _, .forallE _ _ _ _ _, h
  | .lam _ _ _ _ _, .letE _ _ _ _ _ _, h | .lam _ _ _ _ _, .lit _ _ _, h | .lam _ _ _ _ _, .proj _ _ _ _ _, h
  | .forallE _ _ _ _ _, .bvar _ _ _, h | .forallE _ _ _ _ _, .fvar _ _ _ _, h | .forallE _ _ _ _ _, .sort _ _ _, h
  | .forallE _ _ _ _ _, .const _ _ _ _, h | .forallE _ _ _ _ _, .app _ _ _ _, h | .forallE _ _ _ _ _, .lam _ _ _ _ _, h
  | .forallE _ _ _ _ _, .letE _ _ _ _ _ _, h | .forallE _ _ _ _ _, .lit _ _ _, h | .forallE _ _ _ _ _, .proj _ _ _ _ _, h
  | .letE _ _ _ _ _ _, .bvar _ _ _, h | .letE _ _ _ _ _ _, .fvar _ _ _ _, h | .letE _ _ _ _ _ _, .sort _ _ _, h
  | .letE _ _ _ _ _ _, .const _ _ _ _, h | .letE _ _ _ _ _ _, .app _ _ _ _, h | .letE _ _ _ _ _ _, .lam _ _ _ _ _, h
  | .letE _ _ _ _ _ _, .forallE _ _ _ _ _, h | .letE _ _ _ _ _ _, .lit _ _ _, h | .letE _ _ _ _ _ _, .proj _ _ _ _ _, h
  | .lit _ _ _, .bvar _ _ _, h | .lit _ _ _, .fvar _ _ _ _, h | .lit _ _ _, .sort _ _ _, h
  | .lit _ _ _, .const _ _ _ _, h | .lit _ _ _, .app _ _ _ _, h | .lit _ _ _, .lam _ _ _ _ _, h
  | .lit _ _ _, .forallE _ _ _ _ _, h | .lit _ _ _, .letE _ _ _ _ _ _, h | .lit _ _ _, .proj _ _ _ _ _, h
  | .proj _ _ _ _ _, .bvar _ _ _, h | .proj _ _ _ _ _, .fvar _ _ _ _, h | .proj _ _ _ _ _, .sort _ _ _, h
  | .proj _ _ _ _ _, .const _ _ _ _, h | .proj _ _ _ _ _, .app _ _ _ _, h | .proj _ _ _ _ _, .lam _ _ _ _ _, h
  | .proj _ _ _ _ _, .forallE _ _ _ _ _, h | .proj _ _ _ _ _, .letE _ _ _ _ _ _, h | .proj _ _ _ _ _, .lit _ _ _, h =>
    nomatch h

/-- Canonical well-formedness of `HExpr md`: inductive closure of the 10 `HExpr.mk*`
smart constructors. Any two `Wf` expressions with equal erasure are propositionally equal! -/
inductive HExpr.Wf {md : Mode} : HExpr md → Prop where
  | bvar (i : Nat) : HExpr.Wf (HExpr.mkBVar i)
  | fvar (idx : Nat) {ty : HExpr md} : HExpr.Wf ty → HExpr.Wf (HExpr.mkFVar idx ty)
  | sort (u : Level) : HExpr.Wf (HExpr.mkSort u)
  | const (n : Key md) (us : List Level) : HExpr.Wf (HExpr.mkConst n us)
  | app {f a : HExpr md} : HExpr.Wf f → HExpr.Wf a → HExpr.Wf (HExpr.mkApp f a)
  | lam {ty b : HExpr md} (bm : BinderMeta) : HExpr.Wf ty → HExpr.Wf b → HExpr.Wf (HExpr.mkLam ty b bm)
  | forallE {ty b : HExpr md} (bm : BinderMeta) : HExpr.Wf ty → HExpr.Wf b → HExpr.Wf (HExpr.mkForallE ty b bm)
  | letE {ty v b : HExpr md} (lm : LetMeta) :
      HExpr.Wf ty → HExpr.Wf v → HExpr.Wf b → HExpr.Wf (HExpr.mkLetE ty v b lm)
  | lit (l : Literal) : HExpr.Wf (HExpr.mkLit l)
  | proj (s : Key md) (i : Nat) {e : HExpr md} : HExpr.Wf e → HExpr.Wf (HExpr.mkProj s i e)

@[simp] theorem HExpr.toExpr_mkBVar (i : Nat) : (HExpr.mkBVar (md := md) i).toExpr = .bvar i := rfl
@[simp] theorem HExpr.toExpr_mkFVar (idx : Nat) (ty : HExpr md) :
    (HExpr.mkFVar idx ty).toExpr = .fvar idx ty.toExpr := rfl
@[simp] theorem HExpr.toExpr_mkSort (u : Level) :
    (HExpr.mkSort (md := md) u).toExpr = .sort u := rfl
@[simp] theorem HExpr.toExpr_mkConst (n : Key md) (us : List Level) :
    (HExpr.mkConst n us).toExpr = .const n us := by
  unfold HExpr.mkConst; cases us <;> rfl
@[simp] theorem HExpr.toExpr_mkApp (f a : HExpr md) :
    (HExpr.mkApp f a).toExpr = .app f.toExpr a.toExpr := rfl
@[simp] theorem HExpr.toExpr_mkLam (ty b : HExpr md) (bm : BinderMeta) :
    (HExpr.mkLam ty b bm).toExpr = .lam ty.toExpr b.toExpr bm := rfl
@[simp] theorem HExpr.toExpr_mkForallE (ty b : HExpr md) (bm : BinderMeta) :
    (HExpr.mkForallE ty b bm).toExpr = .forallE ty.toExpr b.toExpr bm := rfl
@[simp] theorem HExpr.toExpr_mkLetE (ty v b : HExpr md) (lm : LetMeta) :
    (HExpr.mkLetE ty v b lm).toExpr = .letE ty.toExpr v.toExpr b.toExpr lm := rfl
@[simp] theorem HExpr.toExpr_mkLit (l : Literal) :
    (HExpr.mkLit (md := md) l).toExpr = .lit l := rfl
@[simp] theorem HExpr.toExpr_mkProj (s : Key md) (i : Nat) (e : HExpr md) :
    (HExpr.mkProj s i e).toExpr = .proj s i e.toExpr := rfl

@[simp] theorem HExpr.toExpr_ofExpr {md : Mode} : ∀ (e : Expr md), (HExpr.ofExpr e).toExpr = e
  | .bvar _ => rfl
  | .fvar _ ty => by simp only [HExpr.ofExpr, HExpr.toExpr_mkFVar, HExpr.toExpr_ofExpr ty]
  | .sort _ => rfl
  | .const _ _ => by simp only [HExpr.ofExpr, HExpr.toExpr_mkConst]
  | .app f a => by simp only [HExpr.ofExpr, HExpr.toExpr_mkApp, HExpr.toExpr_ofExpr f, HExpr.toExpr_ofExpr a]
  | .lam ty b _ => by simp only [HExpr.ofExpr, HExpr.toExpr_mkLam, HExpr.toExpr_ofExpr ty, HExpr.toExpr_ofExpr b]
  | .forallE ty b _ => by simp only [HExpr.ofExpr, HExpr.toExpr_mkForallE, HExpr.toExpr_ofExpr ty, HExpr.toExpr_ofExpr b]
  | .letE ty v b _ => by
    simp only [HExpr.ofExpr, HExpr.toExpr_mkLetE, HExpr.toExpr_ofExpr ty, HExpr.toExpr_ofExpr v, HExpr.toExpr_ofExpr b]
  | .lit _ => rfl
  | .proj _ _ e => by simp only [HExpr.ofExpr, HExpr.toExpr_mkProj, HExpr.toExpr_ofExpr e]

theorem HExpr.Wf.ofExpr {md : Mode} : ∀ (e : Expr md), (HExpr.ofExpr e).Wf
  | .bvar i => .bvar i
  | .fvar idx ty => .fvar idx (ofExpr ty)
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (ofExpr f) (ofExpr a)
  | .lam ty b bm => .lam bm (ofExpr ty) (ofExpr b)
  | .forallE ty b bm => .forallE bm (ofExpr ty) (ofExpr b)
  | .letE ty v b lm => .letE lm (ofExpr ty) (ofExpr v) (ofExpr b)
  | .lit l => .lit l
  | .proj s i e => .proj s i (ofExpr e)

theorem HExpr.Wf.dummy {md : Mode} : (HExpr.dummy (md := md)).Wf := .bvar 0

theorem HExpr.Wf.eq_ofExpr_toExpr {md : Mode} {e : HExpr md} (h : e.Wf) :
    e = HExpr.ofExpr e.toExpr := by
  induction h with
  | bvar _ => rfl
  | fvar _ _ ih => simp only [HExpr.toExpr_mkFVar, HExpr.ofExpr]; exact congrArg _ ih
  | sort _ => rfl
  | const _ _ => simp only [HExpr.toExpr_mkConst, HExpr.ofExpr]
  | app _ _ ihf iha =>
    simp only [HExpr.toExpr_mkApp, HExpr.ofExpr]; rw [← ihf, ← iha]
  | lam bm _ _ iht ihb =>
    simp only [HExpr.toExpr_mkLam, HExpr.ofExpr]; rw [← iht, ← ihb]
  | forallE bm _ _ iht ihb =>
    simp only [HExpr.toExpr_mkForallE, HExpr.ofExpr]; rw [← iht, ← ihb]
  | letE lm _ _ _ iht ihv ihb =>
    simp only [HExpr.toExpr_mkLetE, HExpr.ofExpr]; rw [← iht, ← ihv, ← ihb]
  | lit _ => rfl
  | proj s i _ ihe =>
    simp only [HExpr.toExpr_mkProj, HExpr.ofExpr]; exact congrArg (HExpr.mkProj s i) ihe

theorem HExpr.Wf.eq_of_toExpr_eq {md : Mode} {a b : HExpr md} (ha : a.Wf) (hb : b.Wf)
    (h : a.toExpr = b.toExpr) : a = b := by
  rw [ha.eq_ofExpr_toExpr, hb.eq_ofExpr_toExpr, h]

theorem HExpr.Wf.eq_of_hexprEqFO {md : Mode} {a b : HExpr md} (ha : a.Wf) (hb : b.Wf)
    (h : hexprEqFO a b = true) : a = b :=
  ha.eq_of_toExpr_eq hb (hexprEqFO_toExpr h)

theorem HExpr.Wf.inv_fvar {md : Mode} {h m : UInt64} {idx : Nat} {ty : HExpr md}
    (hwf : (HExpr.fvar h m idx ty).Wf) : ty.Wf := by
  cases hwf; assumption

theorem HExpr.Wf.inv_app {md : Mode} {h m : UInt64} {f a : HExpr md}
    (hwf : (HExpr.app h m f a).Wf) : f.Wf ∧ a.Wf := by
  cases hwf; exact ⟨‹_›, ‹_›⟩

theorem HExpr.Wf.inv_lam {md : Mode} {h m : UInt64} {ty b : HExpr md} {bm : BinderMeta}
    (hwf : (HExpr.lam h m ty b bm).Wf) : ty.Wf ∧ b.Wf := by
  cases hwf; exact ⟨‹_›, ‹_›⟩

theorem HExpr.Wf.inv_forallE {md : Mode} {h m : UInt64} {ty b : HExpr md} {bm : BinderMeta}
    (hwf : (HExpr.forallE h m ty b bm).Wf) : ty.Wf ∧ b.Wf := by
  cases hwf; exact ⟨‹_›, ‹_›⟩

theorem HExpr.Wf.inv_letE {md : Mode} {h m : UInt64} {ty v b : HExpr md} {lm : LetMeta}
    (hwf : (HExpr.letE h m ty v b lm).Wf) : ty.Wf ∧ v.Wf ∧ b.Wf := by
  cases hwf; exact ⟨‹_›, ‹_›, ‹_›⟩

theorem HExpr.Wf.inv_proj {md : Mode} {h m : UInt64} {s : Key md} {i : Nat} {e : HExpr md}
    (hwf : (HExpr.proj h m s i e).Wf) : e.Wf := by
  cases hwf; assumption

/-! ## Section 3: Packed 56-bit metadata field extraction and exactness on `HExpr.Wf` -/

private theorem u64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_eq_of_testBit {a b : UInt64}
    (h : ∀ i, i < 64 → a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  apply u64_eq_of_toNat
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · exact h i hi
  · have ha : a.toNat < 2 ^ i := Nat.lt_of_lt_of_le a.toBitVec.isLt
      (Nat.pow_le_pow_right (by omega) (by omega))
    have hb : b.toNat < 2 ^ i := Nat.lt_of_lt_of_le b.toBitVec.isLt
      (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]

private theorem u64_toNat_shl_lt64 (x : UInt64) {k : Nat} (hk : k < 64) :
    (x <<< UInt64.ofNat k).toNat = (x.toNat <<< k) % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft]
  have hmod : (UInt64.ofNat k).toNat % 64 = k := by
    have : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt hk
  rw [hmod]

private theorem u64_toNat_shr_lt64 (x : UInt64) {k : Nat} (hk : k < 64) :
    (x >>> UInt64.ofNat k).toNat = x.toNat >>> k := by
  rw [UInt64.toNat_shiftRight]
  have hmod : (UInt64.ofNat k).toNat % 64 = k := by
    have : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt hk
  rw [hmod]

private theorem testBit_mod_two_pow64 (n : Nat) {i : Nat} (hi : i < 64) :
    (n % 2 ^ 64).testBit i = n.testBit i := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]

private theorem testBit_ffff_of_ge {i : Nat} (h : 16 ≤ i) : (0xFFFF : Nat).testBit i = false :=
  Nat.testBit_lt_two_pow (by
    have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h
    omega)

private theorem testBit_one_of_pos {i : Nat} (h : 0 < i) : (1 : Nat).testBit i = false :=
  Nat.testBit_lt_two_pow (by
    have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h
    omega)

private theorem testBit_ite_pow (b : Bool) (k : Nat) (k64 : UInt64) (i : Nat)
    (hk : k < 64) (hkEq : k64.toNat = k) :
    (if b then ((1 : UInt64) <<< k64) else (0 : UInt64)).toNat.testBit i =
      (b && decide (i = k)) := by
  cases b with
  | false => simp
  | true =>
    have hk64 : k64 = UInt64.ofNat k := by
      apply u64_eq_of_toNat
      have hto : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
      exact hkEq.trans hto.symm
    rw [if_pos rfl, hk64, u64_toNat_shl_lt64 (1 : UInt64) hk, show (1 : UInt64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk),
      Nat.testBit_two_pow]
    by_cases heq : i = k <;> simp [heq, Ne.symm]

private theorem testBit_pack (bv fv lp sz : UInt64) (hasLet hasLetProj hasBLP hasLit : Bool)
    {i : Nat} (hi : i < 64) :
    (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit).toNat.testBit i =
      if i < 16 then bv.toNat.testBit i
      else if i < 32 then fv.toNat.testBit (i - 16)
      else if i < 48 then lp.toNat.testBit (i - 32)
      else if i = 48 then hasLet
      else if i = 49 then hasLetProj
      else if i < 60 then sz.toNat.testBit (i - 50)
      else if i = 60 then hasBLP
      else if i = 61 then hasLit
      else false := by
  unfold hPackMeta
  have hshl16 : ((fv &&& (0xFFFF : UInt64)) <<< (16 : UInt64)).toNat = ((fv.toNat &&& 0xFFFF) <<< 16) % 2 ^ 64 := by
    have h := u64_toNat_shl_lt64 (fv &&& (0xFFFF : UInt64)) (k := 16) (by omega)
    simp only [UInt64.toNat_and] at h; exact h
  have hshl32 : ((lp &&& (0xFFFF : UInt64)) <<< (32 : UInt64)).toNat = ((lp.toNat &&& 0xFFFF) <<< 32) % 2 ^ 64 := by
    have h := u64_toNat_shl_lt64 (lp &&& (0xFFFF : UInt64)) (k := 32) (by omega)
    simp only [UInt64.toNat_and] at h; exact h
  have hshl50 : ((sz &&& (1023 : UInt64)) <<< (50 : UInt64)).toNat = ((sz.toNat &&& 1023) <<< 50) % 2 ^ 64 := by
    have h := u64_toNat_shl_lt64 (sz &&& (1023 : UInt64)) (k := 50) (by omega)
    simp only [UInt64.toNat_and] at h; exact h
  simp only [UInt64.toNat_or, Nat.testBit_or,
    testBit_ite_pow hasLet 48 (48 : UInt64) i (by omega) rfl,
    testBit_ite_pow hasLetProj 49 (49 : UInt64) i (by omega) rfl,
    testBit_ite_pow hasBLP 60 (60 : UInt64) i (by omega) rfl,
    testBit_ite_pow hasLit 61 (61 : UInt64) i (by omega) rfl,
    UInt64.toNat_and, hshl16, hshl32, hshl50,
    testBit_mod_two_pow64 _ hi, Nat.testBit_shiftLeft, Nat.testBit_and]
  have h0xFFFF : (0xFFFF : UInt64).toNat = 0xFFFF := rfl
  rw [h0xFFFF]
  have hff_lt : ∀ j, j < 16 → (0xFFFF : Nat).testBit j = true := fun j hj => by
    have : 0xFFFF = 2 ^ 16 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
  have h1023_lt : ∀ j, j < 10 → (1023 : Nat).testBit j = true := fun j hj => by
    have : (1023 : Nat) = 2 ^ 10 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
  have h1023_ge : ∀ j, 10 ≤ j → (1023 : Nat).testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (by
      have : 2 ^ 10 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj; omega)
  by_cases h1 : i < 16
  · simp [h1, hff_lt i h1, show ¬ (16 ≤ i) by omega, show ¬ (32 ≤ i) by omega,
      show ¬ (50 ≤ i) by omega, show i ≠ 48 by omega, show i ≠ 49 by omega,
      show i ≠ 60 by omega, show i ≠ 61 by omega]
  · by_cases h2 : i < 32
    · simp [h1, h2, testBit_ffff_of_ge (by omega : 16 ≤ i), show 16 ≤ i by omega,
        hff_lt (i - 16) (by omega), show ¬ (32 ≤ i) by omega, show ¬ (50 ≤ i) by omega,
        show i ≠ 48 by omega, show i ≠ 49 by omega, show i ≠ 60 by omega, show i ≠ 61 by omega]
    · by_cases h3 : i < 48
      · simp [h1, h2, h3, testBit_ffff_of_ge (by omega : 16 ≤ i),
          testBit_ffff_of_ge (by omega : 16 ≤ i - 16), show 16 ≤ i by omega, show 32 ≤ i by omega,
          hff_lt (i - 32) (by omega), show ¬ (50 ≤ i) by omega, show i ≠ 48 by omega,
          show i ≠ 49 by omega, show i ≠ 60 by omega, show i ≠ 61 by omega]
      · by_cases h4 : i = 48
        · subst h4
          simp [testBit_ffff_of_ge (by omega : 16 ≤ 48),
            testBit_ffff_of_ge (by omega : 16 ≤ 48 - 16),
            testBit_ffff_of_ge (by omega : 16 ≤ 48 - 32)]
        · by_cases h5 : i = 49
          · subst h5
            simp [testBit_ffff_of_ge (by omega : 16 ≤ 49),
              testBit_ffff_of_ge (by omega : 16 ≤ 49 - 16),
              testBit_ffff_of_ge (by omega : 16 ≤ 49 - 32)]
          · by_cases h6 : i < 60
            · simp [h1, h2, h3, h4, h5, h6, show 50 ≤ i by omega, h1023_lt (i - 50) (by omega),
                testBit_ffff_of_ge (by omega : 16 ≤ i),
                testBit_ffff_of_ge (by omega : 16 ≤ i - 16),
                testBit_ffff_of_ge (by omega : 16 ≤ i - 32),
                show i ≠ 60 by omega, show i ≠ 61 by omega]
            · by_cases h7 : i = 60
              · subst h7
                simp [testBit_ffff_of_ge (by omega : 16 ≤ 60),
                  testBit_ffff_of_ge (by omega : 16 ≤ 60 - 16),
                  testBit_ffff_of_ge (by omega : 16 ≤ 60 - 32),
                  h1023_ge (60 - 50) (by omega)]
              · by_cases h8 : i = 61
                · subst h8
                  simp [testBit_ffff_of_ge (by omega : 16 ≤ 61),
                    testBit_ffff_of_ge (by omega : 16 ≤ 61 - 16),
                    testBit_ffff_of_ge (by omega : 16 ≤ 61 - 32),
                    h1023_ge (61 - 50) (by omega)]
                · simp [h1, h2, h3, h4, h5, h6, h7, h8, show 50 ≤ i by omega,
                    testBit_ffff_of_ge (by omega : 16 ≤ i),
                    testBit_ffff_of_ge (by omega : 16 ≤ i - 16),
                    testBit_ffff_of_ge (by omega : 16 ≤ i - 32),
                    h1023_ge (i - 50) (by omega)]

private theorem u64_pack_bvar (bv fv lp sz : UInt64) (hasLet hasLetProj hasBLP hasLit : Bool) :
    hMetaBVarRaw (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit) = (bv &&& (0xFFFF : UInt64)) := by
  apply u64_eq_of_testBit; intro i hi
  unfold hMetaBVarRaw
  simp only [UInt64.toNat_and, Nat.testBit_and, testBit_pack bv fv lp sz hasLet hasLetProj hasBLP hasLit hi]
  by_cases h16 : i < 16
  · simp [h16]
  · have h0x : (0xFFFF : UInt64).toNat = 0xFFFF := rfl
    rw [h0x, testBit_ffff_of_ge (by omega)]; simp

private theorem u64_pack_fvar (bv fv lp sz : UInt64) (hasLet hasLetProj hasBLP hasLit : Bool) :
    hMetaFVarRaw (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit) = (fv &&& (0xFFFF : UInt64)) := by
  apply u64_eq_of_testBit; intro i hi
  unfold hMetaFVarRaw
  have hshr : (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit >>> (16 : UInt64)).toNat =
      (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit).toNat >>> 16 :=
    u64_toNat_shr_lt64 _ (k := 16) (by omega)
  simp only [UInt64.toNat_and, hshr, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases h16 : i < 16
  · rw [testBit_pack bv fv lp sz hasLet hasLetProj hasBLP hasLit (by omega : 16 + i < 64)]
    simp [show ¬ (16 + i < 16) by omega, show 16 + i < 32 by omega, show 16 + i - 16 = i by omega]
  · have h0x : (0xFFFF : UInt64).toNat = 0xFFFF := rfl
    rw [h0x, testBit_ffff_of_ge (by omega)]; simp

private theorem u64_pack_maxLP (bv fv lp sz : UInt64) (hasLet hasLetProj hasBLP hasLit : Bool) :
    hMetaMaxLPRaw (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit) = (lp &&& (0xFFFF : UInt64)) := by
  apply u64_eq_of_testBit; intro i hi
  unfold hMetaMaxLPRaw
  have hshr : (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit >>> (32 : UInt64)).toNat =
      (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit).toNat >>> 32 :=
    u64_toNat_shr_lt64 _ (k := 32) (by omega)
  simp only [UInt64.toNat_and, hshr, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases h16 : i < 16
  · rw [testBit_pack bv fv lp sz hasLet hasLetProj hasBLP hasLit (by omega : 32 + i < 64)]
    simp [show ¬ (32 + i < 16) by omega, show ¬ (32 + i < 32) by omega,
      show 32 + i < 48 by omega, show 32 + i - 32 = i by omega]
  · have h0x : (0xFFFF : UInt64).toNat = 0xFFFF := rfl
    rw [h0x, testBit_ffff_of_ge (by omega)]; simp

private theorem u64_pack_hasLet (bv fv lp sz : UInt64) (hasLet hasLetProj hasBLP hasLit : Bool) :
    hMetaHasLet (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit) = hasLet := by
  unfold hMetaHasLet
  have hbit : (((hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit) >>> (48 : UInt64)) &&& (1 : UInt64)) =
      if hasLet then (1 : UInt64) else (0 : UInt64) := by
    apply u64_eq_of_testBit; intro i hi
    have hshr : (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit >>> (48 : UInt64)).toNat =
        (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit).toNat >>> 48 :=
      u64_toNat_shr_lt64 _ (k := 48) (by omega)
    simp only [UInt64.toNat_and, hshr, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases h0 : i = 0
    · subst h0
      rw [testBit_pack bv fv lp sz hasLet hasLetProj hasBLP hasLit (by omega : 48 + 0 < 64)]
      cases hasLet <;> simp [show (1 : UInt64).toNat = 1 from rfl, show (0 : UInt64).toNat = 0 from rfl]
    · have hpos : 0 < i := by omega
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have h0n : (0 : UInt64).toNat = 0 := rfl
      rw [h1, testBit_one_of_pos hpos]
      cases hasLet
      · simp [h0n]
      · simp [h1, testBit_one_of_pos hpos]
  rw [hbit]
  cases hasLet <;> decide

private theorem u64_pack_hasLetProj (bv fv lp sz : UInt64) (hasLet hasLetProj hasBLP hasLit : Bool) :
    hMetaHasLetProj (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit) = hasLetProj := by
  unfold hMetaHasLetProj
  have hbit : (((hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit) >>> (49 : UInt64)) &&& (1 : UInt64)) =
      if hasLetProj then (1 : UInt64) else (0 : UInt64) := by
    apply u64_eq_of_testBit; intro i hi
    have hshr : (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit >>> (49 : UInt64)).toNat =
        (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit).toNat >>> 49 :=
      u64_toNat_shr_lt64 _ (k := 49) (by omega)
    simp only [UInt64.toNat_and, hshr, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases h0 : i = 0
    · subst h0
      rw [testBit_pack bv fv lp sz hasLet hasLetProj hasBLP hasLit (by omega : 49 + 0 < 64)]
      cases hasLetProj <;> simp [show (1 : UInt64).toNat = 1 from rfl, show (0 : UInt64).toNat = 0 from rfl]
    · have hpos : 0 < i := by omega
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have h0n : (0 : UInt64).toNat = 0 := rfl
      rw [h1, testBit_one_of_pos hpos]
      cases hasLetProj
      · simp [h0n]
      · simp [h1, testBit_one_of_pos hpos]
  rw [hbit]
  cases hasLetProj <;> decide

private theorem u64_pack_hasBLP (bv fv lp sz : UInt64) (hasLet hasLetProj hasBLP hasLit : Bool) :
    hMetaHasBLP (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit) = hasBLP := by
  unfold hMetaHasBLP
  have hmask : (0x1000000000000000 : UInt64).toNat = 2 ^ 60 := by decide
  have hbit : (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit &&& (0x1000000000000000 : UInt64)) =
      if hasBLP then (0x1000000000000000 : UInt64) else (0 : UInt64) := by
    apply u64_eq_of_testBit; intro i hi
    simp only [UInt64.toNat_and, Nat.testBit_and]
    rw [hmask, Nat.testBit_two_pow]
    by_cases h60 : i = 60
    · subst h60
      rw [testBit_pack bv fv lp sz hasLet hasLetProj hasBLP hasLit (by omega)]
      cases hasBLP
      · simp
      · simp only [↓reduceIte]; rw [hmask, Nat.testBit_two_pow]; simp
    · have hne : decide (60 = i) = false := decide_eq_false (Ne.symm h60)
      rw [hne, Bool.and_false]
      cases hasBLP
      · simp
      · simp only [↓reduceIte, hmask, Nat.testBit_two_pow, hne]
  rw [hbit]
  cases hasBLP <;> decide

private theorem u64_pack_hasLit (bv fv lp sz : UInt64) (hasLet hasLetProj hasBLP hasLit : Bool) :
    hMetaHasLit (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit) = hasLit := by
  unfold hMetaHasLit
  have hmask : (0x2000000000000000 : UInt64).toNat = 2 ^ 61 := by decide
  have hbit : (hPackMeta bv fv lp hasLet hasLetProj sz hasBLP hasLit &&& (0x2000000000000000 : UInt64)) =
      if hasLit then (0x2000000000000000 : UInt64) else (0 : UInt64) := by
    apply u64_eq_of_testBit; intro i hi
    simp only [UInt64.toNat_and, Nat.testBit_and]
    rw [hmask, Nat.testBit_two_pow]
    by_cases h61 : i = 61
    · subst h61
      rw [testBit_pack bv fv lp sz hasLet hasLetProj hasBLP hasLit (by omega)]
      cases hasLit
      · simp
      · simp only [↓reduceIte]; rw [hmask, Nat.testBit_two_pow]; simp
    · have hne : decide (61 = i) = false := decide_eq_false (Ne.symm h61)
      rw [hne, Bool.and_false]
      cases hasLit
      · simp
      · simp only [↓reduceIte, hmask, Nat.testBit_two_pow, hne]
  rw [hbit]
  cases hasLit <;> decide

private theorem hMaxU64_zero_left (x : UInt64) : hMaxU64 (0 : UInt64) x = x := by
  unfold hMaxU64; simp

private theorem hMaxU64_zero_right {x : UInt64} (hx : x.toNat < 2 ^ 32) :
    hMaxU64 x (0 : UInt64) = x := by
  unfold hMaxU64
  have hx32 : x.toUInt32.toNat = x.toNat := by
    rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hx]
  have h032 : (0 : UInt64).toUInt32.toNat = 0 := rfl
  rw [hx32, h032]
  by_cases h0 : x.toNat = 0
  · rw [h0]
    have hx0 : x = (0 : UInt64) := u64_eq_of_toNat (show x.toNat = (0 : UInt64).toNat from h0)
    simp [hx0]
  · have hble : Nat.ble x.toNat 0 = false := by
      cases hn : x.toNat with
      | zero => exact absurd hn h0
      | succ _ => rfl
    rw [hble]; rfl

private theorem hMaxU64_self (x : UInt64) : hMaxU64 x x = x := by
  unfold hMaxU64; simp [Nat.ble_eq]

private theorem u64_and_ffff_lt (x : UInt64) : (x &&& (0xFFFF : UInt64)).toNat < 65536 := by
  rw [UInt64.toNat_and]
  have h0x : (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 := rfl
  rw [h0x, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by omega)

private theorem u64_hMax_lt65536 {x y : UInt64} (hx : x.toNat < 65536) (hy : y.toNat < 65536) :
    (hMaxU64 x y).toNat < 65536 := by
  unfold hMaxU64; split <;> assumption

private theorem u64_lo48_decomp (m : UInt64) :
    (m &&& (0x0000FFFFFFFFFFFF : UInt64)) =
      hMetaBVarRaw m ||| (hMetaFVarRaw m <<< (16 : UInt64)) ||| (hMetaMaxLPRaw m <<< (32 : UInt64)) := by
  apply u64_eq_of_testBit; intro i hi
  unfold hMetaBVarRaw hMetaFVarRaw hMetaMaxLPRaw
  have hshl16 : (((m >>> (16 : UInt64)) &&& (0xFFFF : UInt64)) <<< (16 : UInt64)).toNat =
      ((((m >>> (16 : UInt64)).toNat &&& 0xFFFF) <<< 16) % 2 ^ 64) := by
    have h := u64_toNat_shl_lt64 ((m >>> (16 : UInt64)) &&& (0xFFFF : UInt64)) (k := 16) (by omega)
    simp only [UInt64.toNat_and] at h; exact h
  have hshl32 : (((m >>> (32 : UInt64)) &&& (0xFFFF : UInt64)) <<< (32 : UInt64)).toNat =
      ((((m >>> (32 : UInt64)).toNat &&& 0xFFFF) <<< 32) % 2 ^ 64) := by
    have h := u64_toNat_shl_lt64 ((m >>> (32 : UInt64)) &&& (0xFFFF : UInt64)) (k := 32) (by omega)
    simp only [UInt64.toNat_and] at h; exact h
  have hshr16 : (m >>> (16 : UInt64)).toNat = m.toNat >>> 16 := u64_toNat_shr_lt64 m (k := 16) (by omega)
  have hshr32 : (m >>> (32 : UInt64)).toNat = m.toNat >>> 32 := u64_toNat_shr_lt64 m (k := 32) (by omega)
  simp only [UInt64.toNat_or, UInt64.toNat_and, hshl16, hshl32, hshr16, hshr32,
    Nat.testBit_or, Nat.testBit_and, testBit_mod_two_pow64 _ hi, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have h0x48 : (0x0000FFFFFFFFFFFF : UInt64).toNat = 2 ^ 48 - 1 := rfl
  have h0x16 : (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 := rfl
  rw [h0x48, h0x16, Nat.testBit_two_pow_sub_one]
  have hff : ∀ j, (0xFFFF : Nat).testBit j = decide (j < 16) := fun j => by
    have : (0xFFFF : Nat) = 2 ^ 16 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]
  by_cases h1 : i < 16
  · simp [h1, Nat.testBit_two_pow_sub_one, hff, show i < 48 by omega,
      show ¬ (16 ≤ i) by omega, show ¬ (32 ≤ i) by omega]
  · by_cases h2 : i < 32
    · simp [h1, h2, Nat.testBit_two_pow_sub_one, hff, show i < 48 by omega,
        show 16 ≤ i by omega, show i - 16 < 16 by omega, show ¬ (32 ≤ i) by omega,
        show 16 + (i - 16) = i by omega]
    · by_cases h3 : i < 48
      · simp [h1, h2, h3, Nat.testBit_two_pow_sub_one, hff,
          show 16 ≤ i by omega, show ¬ (i - 16 < 16) by omega,
          show 32 ≤ i by omega, show i - 32 < 16 by omega,
          show 32 + (i - 32) = i by omega]
      · simp [h1, h2, h3, Nat.testBit_two_pow_sub_one, hff,
          show 16 ≤ i by omega, show ¬ (i - 16 < 16) by omega,
          show 32 ≤ i by omega, show ¬ (i - 32 < 16) by omega]

private theorem u64_lo48_raw_eq {m1 m2 : UInt64}
    (h : (m1 &&& (0x0000FFFFFFFFFFFF : UInt64)) = (m2 &&& (0x0000FFFFFFFFFFFF : UInt64))) :
    hMetaBVarRaw m1 = hMetaBVarRaw m2 ∧
    hMetaFVarRaw m1 = hMetaFVarRaw m2 ∧
    hMetaMaxLPRaw m1 = hMetaMaxLPRaw m2 := by
  have hbit : ∀ j, j < 48 → m1.toNat.testBit j = m2.toNat.testBit j := fun j hj => by
    have h0 := congrArg (fun x : UInt64 => x.toNat.testBit j) h
    simp only [UInt64.toNat_and, Nat.testBit_and] at h0
    have h0x48 : (0x0000FFFFFFFFFFFF : UInt64).toNat = 2 ^ 48 - 1 := rfl
    rw [h0x48, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true, Bool.and_true] at h0
    exact h0
  refine ⟨?_, ?_, ?_⟩
  · apply u64_eq_of_testBit; intro i hi
    unfold hMetaBVarRaw; simp only [UInt64.toNat_and, Nat.testBit_and]
    by_cases h16 : i < 16
    · rw [hbit i (by omega)]
    · have h0x : (0xFFFF : UInt64).toNat = 0xFFFF := rfl
      rw [h0x, testBit_ffff_of_ge (by omega)]; simp
  · apply u64_eq_of_testBit; intro i hi
    unfold hMetaFVarRaw
    have hshr1 : (m1 >>> (16 : UInt64)).toNat = m1.toNat >>> 16 := u64_toNat_shr_lt64 m1 (k := 16) (by omega)
    have hshr2 : (m2 >>> (16 : UInt64)).toNat = m2.toNat >>> 16 := u64_toNat_shr_lt64 m2 (k := 16) (by omega)
    rw [UInt64.toNat_and, UInt64.toNat_and, hshr1, hshr2]
    simp only [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases h16 : i < 16
    · rw [hbit (16 + i) (by omega)]
    · have h0x : (0xFFFF : UInt64).toNat = 0xFFFF := rfl
      rw [h0x, testBit_ffff_of_ge (by omega)]; simp
  · apply u64_eq_of_testBit; intro i hi
    unfold hMetaMaxLPRaw
    have hshr1 : (m1 >>> (32 : UInt64)).toNat = m1.toNat >>> 32 := u64_toNat_shr_lt64 m1 (k := 32) (by omega)
    have hshr2 : (m2 >>> (32 : UInt64)).toNat = m2.toNat >>> 32 := u64_toNat_shr_lt64 m2 (k := 32) (by omega)
    rw [UInt64.toNat_and, UInt64.toNat_and, hshr1, hshr2]
    simp only [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases h16 : i < 16
    · rw [hbit (32 + i) (by omega)]
    · have h0x : (0xFFFF : UInt64).toNat = 0xFFFF := rfl
      rw [h0x, testBit_ffff_of_ge (by omega)]; simp

private theorem u64_hasLet_eq_testBit (m : UInt64) : hMetaHasLet m = m.toNat.testBit 48 := by
  unfold hMetaHasLet
  have hbit : ((m >>> (48 : UInt64)) &&& (1 : UInt64)) =
      if m.toNat.testBit 48 then (1 : UInt64) else (0 : UInt64) := by
    apply u64_eq_of_testBit; intro i hi
    have hshr : (m >>> (48 : UInt64)).toNat = m.toNat >>> 48 := u64_toNat_shr_lt64 m (k := 48) (by omega)
    rw [UInt64.toNat_and, hshr]
    simp only [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases h0 : i = 0
    · subst h0
      cases ht : m.toNat.testBit 48 <;>
        simp [ht, show (1 : UInt64).toNat = 1 from rfl, show (0 : UInt64).toNat = 0 from rfl]
    · have hpos : 0 < i := by omega
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have h0n : (0 : UInt64).toNat = 0 := rfl
      rw [h1, testBit_one_of_pos hpos, Bool.and_false]
      cases m.toNat.testBit 48
      · simp [h0n]
      · simp [h1, testBit_one_of_pos hpos]
  rw [hbit]
  cases m.toNat.testBit 48 <;> decide

private theorem u64_hasLetProj_eq_testBit (m : UInt64) : hMetaHasLetProj m = m.toNat.testBit 49 := by
  unfold hMetaHasLetProj
  have hbit : ((m >>> (49 : UInt64)) &&& (1 : UInt64)) =
      if m.toNat.testBit 49 then (1 : UInt64) else (0 : UInt64) := by
    apply u64_eq_of_testBit; intro i hi
    have hshr : (m >>> (49 : UInt64)).toNat = m.toNat >>> 49 := u64_toNat_shr_lt64 m (k := 49) (by omega)
    rw [UInt64.toNat_and, hshr]
    simp only [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases h0 : i = 0
    · subst h0
      cases ht : m.toNat.testBit 49 <;>
        simp [ht, show (1 : UInt64).toNat = 1 from rfl, show (0 : UInt64).toNat = 0 from rfl]
    · have hpos : 0 < i := by omega
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have h0n : (0 : UInt64).toNat = 0 := rfl
      rw [h1, testBit_one_of_pos hpos, Bool.and_false]
      cases m.toNat.testBit 49
      · simp [h0n]
      · simp [h1, testBit_one_of_pos hpos]
  rw [hbit]
  cases m.toNat.testBit 49 <;> decide

private theorem u64_hasBLP_eq_testBit (m : UInt64) : hMetaHasBLP m = m.toNat.testBit 60 := by
  unfold hMetaHasBLP
  have hmask : (0x1000000000000000 : UInt64).toNat = 2 ^ 60 := by decide
  have hbit : (m &&& (0x1000000000000000 : UInt64)) =
      if m.toNat.testBit 60 then (0x1000000000000000 : UInt64) else (0 : UInt64) := by
    apply u64_eq_of_testBit; intro i hi
    simp only [UInt64.toNat_and, Nat.testBit_and, hmask, Nat.testBit_two_pow]
    by_cases h60 : i = 60
    · subst h60
      cases ht : m.toNat.testBit 60
      · simp [ht]
      · simp only [ht, ↓reduceIte]; rw [hmask, Nat.testBit_two_pow]; simp
    · have hne : decide (60 = i) = false := decide_eq_false (Ne.symm h60)
      rw [hne, Bool.and_false]
      cases m.toNat.testBit 60
      · simp
      · simp only [↓reduceIte, hmask, Nat.testBit_two_pow, hne]
  rw [hbit]
  cases m.toNat.testBit 60 <;> decide

private theorem u64_hasLit_eq_testBit (m : UInt64) : hMetaHasLit m = m.toNat.testBit 61 := by
  unfold hMetaHasLit
  have hmask : (0x2000000000000000 : UInt64).toNat = 2 ^ 61 := by decide
  have hbit : (m &&& (0x2000000000000000 : UInt64)) =
      if m.toNat.testBit 61 then (0x2000000000000000 : UInt64) else (0 : UInt64) := by
    apply u64_eq_of_testBit; intro i hi
    simp only [UInt64.toNat_and, Nat.testBit_and, hmask, Nat.testBit_two_pow]
    by_cases h61 : i = 61
    · subst h61
      cases ht : m.toNat.testBit 61
      · simp [ht]
      · simp only [ht, ↓reduceIte]; rw [hmask, Nat.testBit_two_pow]; simp
    · have hne : decide (61 = i) = false := decide_eq_false (Ne.symm h61)
      rw [hne, Bool.and_false]
      cases m.toNat.testBit 61
      · simp
      · simp only [↓reduceIte, hmask, Nat.testBit_two_pow, hne]
  rw [hbit]
  cases m.toNat.testBit 61 <;> decide

private theorem hMergeMetaBin_eq_pack (m1 m2 : UInt64) :
    hMergeMetaBin m1 m2 =
      hPackMeta
        (hMaxU64 (hMetaBVarRaw m1) (hMetaBVarRaw m2))
        (hMaxU64 (hMetaFVarRaw m1) (hMetaFVarRaw m2))
        (hMaxU64 (hMetaMaxLPRaw m1) (hMetaMaxLPRaw m2))
        (hMetaHasLet m1 || hMetaHasLet m2)
        (hMetaHasLetProj m1 || hMetaHasLetProj m2)
        (hSat10 ((1 : UInt64) + hMetaSizeRaw m1 + hMetaSizeRaw m2))
        (hMetaHasBLP m1 || hMetaHasBLP m2)
        (hMetaHasLit m1 || hMetaHasLit m2) := by
  unfold hMergeMetaBin
  dsimp only
  let bv := hMaxU64 (hMetaBVarRaw m1) (hMetaBVarRaw m2)
  let fv := hMaxU64 (hMetaFVarRaw m1) (hMetaFVarRaw m2)
  let lp := hMaxU64 (hMetaMaxLPRaw m1) (hMetaMaxLPRaw m2)
  let sz := hSat10 ((1 : UInt64) + hMetaSizeRaw m1 + hMetaSizeRaw m2)
  have hbvLt : bv.toNat < 65536 := u64_hMax_lt65536 (u64_and_ffff_lt _) (u64_and_ffff_lt _)
  have hfvLt : fv.toNat < 65536 := u64_hMax_lt65536 (u64_and_ffff_lt _) (u64_and_ffff_lt _)
  have hlpLt : lp.toNat < 65536 := u64_hMax_lt65536 (u64_and_ffff_lt _) (u64_and_ffff_lt _)
  have hlo :
      (if (m1 &&& (0x0000FFFFFFFFFFFF : UInt64)) == (0 : UInt64) then
         m2 &&& (0x0000FFFFFFFFFFFF : UInt64)
       else if (m2 &&& (0x0000FFFFFFFFFFFF : UInt64)) == (0 : UInt64) ||
           (m1 &&& (0x0000FFFFFFFFFFFF : UInt64)) == (m2 &&& (0x0000FFFFFFFFFFFF : UInt64)) then
         m1 &&& (0x0000FFFFFFFFFFFF : UInt64)
       else bv ||| (fv <<< (16 : UInt64)) ||| (lp <<< (32 : UInt64))) =
      bv ||| (fv <<< (16 : UInt64)) ||| (lp <<< (32 : UInt64)) := by
    by_cases h1 : ((m1 &&& (0x0000FFFFFFFFFFFF : UInt64)) == (0 : UInt64)) = true
    · rw [ite_eq_left h1]
      have hz := beq_iff_eq.mp h1
      have h0 : (0 : UInt64) = ((0 : UInt64) &&& (0x0000FFFFFFFFFFFF : UInt64)) := by decide
      obtain ⟨hb0, hf0, hl0⟩ := u64_lo48_raw_eq (hz.trans h0)
      have hb0' : hMetaBVarRaw m1 = 0 := hb0.trans (by decide)
      have hf0' : hMetaFVarRaw m1 = 0 := hf0.trans (by decide)
      have hl0' : hMetaMaxLPRaw m1 = 0 := hl0.trans (by decide)
      rw [u64_lo48_decomp m2]
      simp only [bv, fv, lp, hb0', hf0', hl0', hMaxU64_zero_left]
    · rw [ite_eq_right h1]
      by_cases h2 : ((m2 &&& (0x0000FFFFFFFFFFFF : UInt64)) == (0 : UInt64) ||
          (m1 &&& (0x0000FFFFFFFFFFFF : UInt64)) == (m2 &&& (0x0000FFFFFFFFFFFF : UInt64))) = true
      · rw [ite_eq_left h2]
        rw [u64_lo48_decomp m1]
        rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
        · have hz := beq_iff_eq.mp h2a
          have h0 : (0 : UInt64) = ((0 : UInt64) &&& (0x0000FFFFFFFFFFFF : UInt64)) := by decide
          obtain ⟨hb0, hf0, hl0⟩ := u64_lo48_raw_eq (hz.trans h0)
          have hb0' : hMetaBVarRaw m2 = 0 := hb0.trans (by decide)
          have hf0' : hMetaFVarRaw m2 = 0 := hf0.trans (by decide)
          have hl0' : hMetaMaxLPRaw m2 = 0 := hl0.trans (by decide)
          have hb1 : (hMetaBVarRaw m1).toNat < 2 ^ 32 := Nat.lt_trans (u64_and_ffff_lt _) (by decide)
          have hf1 : (hMetaFVarRaw m1).toNat < 2 ^ 32 := Nat.lt_trans (u64_and_ffff_lt _) (by decide)
          have hl1 : (hMetaMaxLPRaw m1).toNat < 2 ^ 32 := Nat.lt_trans (u64_and_ffff_lt _) (by decide)
          simp only [bv, fv, lp, hb0', hf0', hl0',
            hMaxU64_zero_right hb1, hMaxU64_zero_right hf1, hMaxU64_zero_right hl1]
        · obtain ⟨hbe, hfe, hle⟩ := u64_lo48_raw_eq (beq_iff_eq.mp h2b)
          simp only [bv, fv, lp, hbe, hfe, hle, hMaxU64_self]
      · rw [ite_eq_right h2]
  change (if (m1 &&& (0x0000FFFFFFFFFFFF : UInt64)) == (0 : UInt64) then
            m2 &&& (0x0000FFFFFFFFFFFF : UInt64)
          else if (m2 &&& (0x0000FFFFFFFFFFFF : UInt64)) == (0 : UInt64) ||
              (m1 &&& (0x0000FFFFFFFFFFFF : UInt64)) == (m2 &&& (0x0000FFFFFFFFFFFF : UInt64)) then
            m1 &&& (0x0000FFFFFFFFFFFF : UInt64)
          else bv ||| (fv <<< (16 : UInt64)) ||| (lp <<< (32 : UInt64))) |||
         ((m1 ||| m2) &&& (0x3003000000000000 : UInt64)) |||
         ((sz &&& (1023 : UInt64)) <<< (50 : UInt64)) =
         hPackMeta bv fv lp
           (hMetaHasLet m1 || hMetaHasLet m2)
           (hMetaHasLetProj m1 || hMetaHasLetProj m2)
           sz
           (hMetaHasBLP m1 || hMetaHasBLP m2)
           (hMetaHasLit m1 || hMetaHasLit m2)
  rw [hlo]
  apply u64_eq_of_testBit; intro i hi
  rw [testBit_pack bv fv lp sz _ _ _ _ hi]
  have hshl16 : (fv <<< (16 : UInt64)).toNat = (fv.toNat <<< 16) % 2 ^ 64 :=
    u64_toNat_shl_lt64 fv (k := 16) (by omega)
  have hshl32 : (lp <<< (32 : UInt64)).toNat = (lp.toNat <<< 32) % 2 ^ 64 :=
    u64_toNat_shl_lt64 lp (k := 32) (by omega)
  have hshl50 : ((sz &&& (1023 : UInt64)) <<< (50 : UInt64)).toNat = ((sz.toNat &&& 1023) <<< 50) % 2 ^ 64 := by
    have h := u64_toNat_shl_lt64 (sz &&& (1023 : UInt64)) (k := 50) (by omega)
    simp only [UInt64.toNat_and] at h; exact h
  simp only [UInt64.toNat_or, UInt64.toNat_and, hshl16, hshl32, hshl50,
    Nat.testBit_or, Nat.testBit_and, testBit_mod_two_pow64 _ hi, Nat.testBit_shiftLeft,
    u64_hasLet_eq_testBit, u64_hasLetProj_eq_testBit, u64_hasBLP_eq_testBit, u64_hasLit_eq_testBit]
  have hflagBit : ∀ j, j < 64 →
      (0x3003000000000000 : UInt64).toNat.testBit j =
        (decide (j = 48) || decide (j = 49) || decide (j = 60) || decide (j = 61)) := by
    have hgoal : ∀ k < 64, (0x3003000000000000 : UInt64).toNat.testBit k =
        (decide (k = 48) || decide (k = 49) || decide (k = 60) || decide (k = 61)) := by decide
    exact hgoal
  rw [hflagBit i hi]
  have hbv_ge : ∀ j, 16 ≤ j → bv.toNat.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (by have : 2 ^ 16 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj; omega)
  have hfv_ge : ∀ j, 16 ≤ j → fv.toNat.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (by have : 2 ^ 16 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj; omega)
  have hlp_ge : ∀ j, 16 ≤ j → lp.toNat.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (by have : 2 ^ 16 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj; omega)
  have h1023_lt : ∀ j, j < 10 → (1023 : Nat).testBit j = true := fun j hj => by
    have : (1023 : Nat) = 2 ^ 10 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
  have h1023_ge : ∀ j, 10 ≤ j → (1023 : Nat).testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (by have : 2 ^ 10 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj; omega)
  by_cases h1 : i < 16
  · simp [h1, show ¬ (16 ≤ i) by omega, show ¬ (32 ≤ i) by omega, show ¬ (50 ≤ i) by omega,
      show i ≠ 48 by omega, show i ≠ 49 by omega, show i ≠ 60 by omega, show i ≠ 61 by omega]
  · by_cases h2 : i < 32
    · simp [h1, h2, hbv_ge i (by omega), show 16 ≤ i by omega, show ¬ (32 ≤ i) by omega,
        show ¬ (50 ≤ i) by omega, show i ≠ 48 by omega, show i ≠ 49 by omega,
        show i ≠ 60 by omega, show i ≠ 61 by omega]
    · by_cases h3 : i < 48
      · simp [h1, h2, h3, hbv_ge i (by omega), hfv_ge (i - 16) (by omega),
          show 16 ≤ i by omega, show 32 ≤ i by omega, show ¬ (50 ≤ i) by omega,
          show i ≠ 48 by omega, show i ≠ 49 by omega, show i ≠ 60 by omega, show i ≠ 61 by omega]
      · by_cases h4 : i = 48
        · subst h4; simp [hbv_ge 48 (by omega), hfv_ge 32 (by omega), hlp_ge 16 (by omega)]
        · by_cases h5 : i = 49
          · subst h5; simp [hbv_ge 49 (by omega), hfv_ge 33 (by omega), hlp_ge 17 (by omega)]
          · by_cases h6 : i < 60
            · simp [h1, h2, h3, h4, h5, h6, hbv_ge i (by omega), hfv_ge (i - 16) (by omega),
                hlp_ge (i - 32) (by omega), show 50 ≤ i by omega, h1023_lt (i - 50) (by omega),
                show i ≠ 60 by omega, show i ≠ 61 by omega]
            · by_cases h7 : i = 60
              · subst h7; simp [hbv_ge 60 (by omega), hfv_ge 44 (by omega), hlp_ge 28 (by omega), h1023_ge 10 (by omega)]
              · by_cases h8 : i = 61
                · subst h8; simp [hbv_ge 61 (by omega), hfv_ge 45 (by omega), hlp_ge 29 (by omega), h1023_ge 11 (by omega)]
                · simp [h1, h2, h3, h4, h5, h6, h7, h8, hbv_ge i (by omega), hfv_ge (i - 16) (by omega),
                    hlp_ge (i - 32) (by omega), show 50 ≤ i by omega, h1023_ge (i - 50) (by omega)]

private theorem u64_hSatPred16_lt65536 {x : UInt64} (hx : x.toNat < 65536) :
    (hSatPred16 x).toNat < 65536 := by
  unfold hSatPred16
  by_cases hsat : (x == hMetaSat64) = true
  · rw [ite_eq_left hsat]; decide
  · rw [ite_eq_right hsat]
    by_cases h0 : (x == (0 : UInt64)) = true
    · rw [ite_eq_left h0]; decide
    · rw [ite_eq_right h0]
      have hxPos : 1 ≤ x.toNat := by
        have hne : x ≠ (0 : UInt64) := fun h => h0 (beq_iff_eq.mpr h)
        have : x.toNat ≠ 0 := fun h => hne (UInt64.toNat_inj.mp h)
        omega
      have hsub : (x - (1 : UInt64)).toNat = x.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le]
        · rfl
        · exact UInt64.le_iff_toNat_le.mpr hxPos
      omega

private theorem u64_or_eq_zero {a b : UInt64} (h : (a ||| b) = (0 : UInt64)) :
    a = (0 : UInt64) ∧ b = (0 : UInt64) := by
  constructor
  · apply u64_eq_of_testBit; intro i hi
    have hb := congrArg (fun x : UInt64 => x.toNat.testBit i) h
    simp only [UInt64.toNat_or, Nat.testBit_or, show (0 : UInt64).toNat = 0 from rfl,
      Nat.zero_testBit, Bool.or_eq_false_iff] at hb
    simp [hb.1]
  · apply u64_eq_of_testBit; intro i hi
    have hb := congrArg (fun x : UInt64 => x.toNat.testBit i) h
    simp only [UInt64.toNat_or, Nat.testBit_or, show (0 : UInt64).toNat = 0 from rfl,
      Nat.zero_testBit, Bool.or_eq_false_iff] at hb
    simp [hb.2]

private theorem hMergeMetaBinder_eq_pack (mt mb pwLP : UInt64) :
    hMergeMetaBinder mt mb pwLP =
      hPackMeta
        (hMaxU64 (hMetaBVarRaw mt) (hSatPred16 (hMetaBVarRaw mb)))
        (hMaxU64 (hMetaFVarRaw mt) (hMetaFVarRaw mb))
        (hMaxU64 (hMaxU64 (hMetaMaxLPRaw mt) (hMetaMaxLPRaw mb)) pwLP)
        (hMetaHasLet mt || hMetaHasLet mb)
        (hMetaHasLetProj mt || hMetaHasLetProj mb)
        (hSat10 ((1 : UInt64) + hMetaSizeRaw mt + hMetaSizeRaw mb))
        true
        (hMetaHasLit mt || hMetaHasLit mb) := by
  unfold hMergeMetaBinder
  dsimp only
  let bv := hMaxU64 (hMetaBVarRaw mt) (hSatPred16 (hMetaBVarRaw mb))
  let fv := hMaxU64 (hMetaFVarRaw mt) (hMetaFVarRaw mb)
  let lp := hMaxU64 (hMaxU64 (hMetaMaxLPRaw mt) (hMetaMaxLPRaw mb)) pwLP
  let lp16 := lp &&& (0xFFFF : UInt64)
  let sz := hSat10 ((1 : UInt64) + hMetaSizeRaw mt + hMetaSizeRaw mb)
  have hbvLt : bv.toNat < 65536 :=
    u64_hMax_lt65536 (u64_and_ffff_lt _) (u64_hSatPred16_lt65536 (u64_and_ffff_lt _))
  have hfvLt : fv.toNat < 65536 := u64_hMax_lt65536 (u64_and_ffff_lt _) (u64_and_ffff_lt _)
  have hlp16Lt : lp16.toNat < 65536 := u64_and_ffff_lt _
  have hlo :
      (if ((mt &&& (0x0000FFFFFFFFFFFF : UInt64)) |||
           (mb &&& (0x0000FFFFFFFFFFFE : UInt64)) ||| pwLP) == (0 : UInt64) then (0 : UInt64)
       else bv ||| (fv <<< (16 : UInt64)) ||| (lp16 <<< (32 : UInt64))) =
      bv ||| (fv <<< (16 : UInt64)) ||| (lp16 <<< (32 : UInt64)) := by
    by_cases hz : (((mt &&& (0x0000FFFFFFFFFFFF : UInt64)) |||
        (mb &&& (0x0000FFFFFFFFFFFE : UInt64)) ||| pwLP) == (0 : UInt64)) = true
    · rw [ite_eq_left hz]
      obtain ⟨h12, hpw0⟩ := u64_or_eq_zero (beq_iff_eq.mp hz)
      obtain ⟨hmt0, hmb0⟩ := u64_or_eq_zero h12
      have h0 : (0 : UInt64) = ((0 : UInt64) &&& (0x0000FFFFFFFFFFFF : UInt64)) := by decide
      obtain ⟨hbt, hft, hlt⟩ := u64_lo48_raw_eq (hmt0.trans h0)
      have hbt0 : hMetaBVarRaw mt = 0 := hbt.trans (by decide)
      have hft0 : hMetaFVarRaw mt = 0 := hft.trans (by decide)
      have hlt0 : hMetaMaxLPRaw mt = 0 := hlt.trans (by decide)
      have hmbBit : ∀ i, 1 ≤ i → i < 48 → mb.toNat.testBit i = false := by
        intro i hi1 hi48
        have hb := congrArg (fun x : UInt64 => x.toNat.testBit i) hmb0
        have hm : (0x0000FFFFFFFFFFFE : UInt64).toNat.testBit i = true := by
          have hall : ∀ k < 64, 1 ≤ k → k < 48 → (0x0000FFFFFFFFFFFE : UInt64).toNat.testBit k = true := by decide
          exact hall i (by omega) hi1 hi48
        simp only [UInt64.toNat_and, Nat.testBit_and, hm, Bool.and_true,
          show (0 : UInt64).toNat = 0 from rfl, Nat.zero_testBit] at hb
        exact hb
      have hfb0 : hMetaFVarRaw mb = 0 := by
        apply u64_eq_of_testBit; intro i hi
        unfold hMetaFVarRaw
        have hshr : (mb >>> (16 : UInt64)).toNat = mb.toNat >>> 16 := u64_toNat_shr_lt64 mb (k := 16) (by omega)
        rw [UInt64.toNat_and, hshr, Nat.testBit_and, Nat.testBit_shiftRight]
        by_cases h16 : i < 16
        · rw [hmbBit (16 + i) (by omega) (by omega)]; simp
        · have h0x : (0xFFFF : UInt64).toNat = 0xFFFF := rfl
          rw [h0x, testBit_ffff_of_ge (by omega)]; simp
      have hlb0 : hMetaMaxLPRaw mb = 0 := by
        apply u64_eq_of_testBit; intro i hi
        unfold hMetaMaxLPRaw
        have hshr : (mb >>> (32 : UInt64)).toNat = mb.toNat >>> 32 := u64_toNat_shr_lt64 mb (k := 32) (by omega)
        rw [UInt64.toNat_and, hshr, Nat.testBit_and, Nat.testBit_shiftRight]
        by_cases h16 : i < 16
        · rw [hmbBit (32 + i) (by omega) (by omega)]; simp
        · have h0x : (0xFFFF : UInt64).toNat = 0xFFFF := rfl
          rw [h0x, testBit_ffff_of_ge (by omega)]; simp
      have hbbPred0 : hSatPred16 (hMetaBVarRaw mb) = 0 := by
        have hbb01 : hMetaBVarRaw mb = 0 ∨ hMetaBVarRaw mb = 1 := by
          cases hbit0 : mb.toNat.testBit 0
          · left; apply u64_eq_of_testBit; intro i hi
            unfold hMetaBVarRaw
            rw [UInt64.toNat_and, Nat.testBit_and]
            by_cases hi0 : i = 0
            · subst hi0; simp [hbit0]
            · by_cases h16 : i < 16
              · rw [hmbBit i (by omega) (by omega)]; simp
              · have h0x : (0xFFFF : UInt64).toNat = 0xFFFF := rfl
                rw [h0x, testBit_ffff_of_ge (by omega)]; simp
          · right; apply u64_eq_of_testBit; intro i hi
            unfold hMetaBVarRaw
            rw [UInt64.toNat_and, Nat.testBit_and]
            by_cases hi0 : i = 0
            · subst hi0; simp [hbit0, show (0xFFFF : UInt64).toNat = 0xFFFF from rfl,
                show (1 : UInt64).toNat = 1 from rfl]
            · have h1 : (1 : UInt64).toNat = 1 := rfl
              rw [h1, testBit_one_of_pos (by omega)]
              by_cases h16 : i < 16
              · rw [hmbBit i (by omega) (by omega)]; simp
              · have h0x : (0xFFFF : UInt64).toNat = 0xFFFF := rfl
                rw [h0x, testBit_ffff_of_ge (by omega)]; simp
        rcases hbb01 with h' | h' <;> rw [h'] <;> decide
      have hbv0 : bv = 0 := by simp only [bv, hbt0, hbbPred0]; decide
      have hfv0 : fv = 0 := by simp only [fv, hft0, hfb0]; decide
      have hlp0 : lp16 = 0 := by simp only [lp16, lp, hlt0, hlb0, hpw0]; decide
      rw [hbv0, hfv0, hlp0]; decide
    · rw [ite_eq_right hz]
  change (if ((mt &&& (0x0000FFFFFFFFFFFF : UInt64)) |||
              (mb &&& (0x0000FFFFFFFFFFFE : UInt64)) ||| pwLP) == (0 : UInt64) then (0 : UInt64)
          else bv ||| (fv <<< (16 : UInt64)) ||| (lp16 <<< (32 : UInt64))) |||
         (((mt ||| mb) &&& (0x2003000000000000 : UInt64)) ||| (0x1000000000000000 : UInt64)) |||
         ((sz &&& (1023 : UInt64)) <<< (50 : UInt64)) =
         hPackMeta bv fv lp
           (hMetaHasLet mt || hMetaHasLet mb)
           (hMetaHasLetProj mt || hMetaHasLetProj mb)
           sz true
           (hMetaHasLit mt || hMetaHasLit mb)
  rw [hlo]
  apply u64_eq_of_testBit; intro i hi
  rw [testBit_pack bv fv lp sz _ _ _ _ hi]
  have hshl16 : (fv <<< (16 : UInt64)).toNat = (fv.toNat <<< 16) % 2 ^ 64 :=
    u64_toNat_shl_lt64 fv (k := 16) (by omega)
  have hshl32 : (lp16 <<< (32 : UInt64)).toNat = (lp16.toNat <<< 32) % 2 ^ 64 :=
    u64_toNat_shl_lt64 lp16 (k := 32) (by omega)
  have hshl50 : ((sz &&& (1023 : UInt64)) <<< (50 : UInt64)).toNat = ((sz.toNat &&& 1023) <<< 50) % 2 ^ 64 := by
    have h := u64_toNat_shl_lt64 (sz &&& (1023 : UInt64)) (k := 50) (by omega)
    simp only [UInt64.toNat_and] at h; exact h
  simp only [UInt64.toNat_or, UInt64.toNat_and, hshl16, hshl32, hshl50,
    Nat.testBit_or, Nat.testBit_and, testBit_mod_two_pow64 _ hi, Nat.testBit_shiftLeft,
    u64_hasLet_eq_testBit, u64_hasLetProj_eq_testBit, u64_hasLit_eq_testBit]
  have hflagBit : ∀ j, j < 64 →
      (0x2003000000000000 : UInt64).toNat.testBit j =
        (decide (j = 48) || decide (j = 49) || decide (j = 61)) := by
    have hgoal : ∀ k < 64, (0x2003000000000000 : UInt64).toNat.testBit k =
        (decide (k = 48) || decide (k = 49) || decide (k = 61)) := by decide
    exact hgoal
  have hblpBit : ∀ j, j < 64 →
      (0x1000000000000000 : UInt64).toNat.testBit j = decide (j = 60) := by
    have hgoal : ∀ k < 64, (0x1000000000000000 : UInt64).toNat.testBit k = decide (k = 60) := by decide
    exact hgoal
  rw [hflagBit i hi, hblpBit i hi]
  have hbv_ge : ∀ j, 16 ≤ j → bv.toNat.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (by have : 2 ^ 16 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj; omega)
  have hfv_ge : ∀ j, 16 ≤ j → fv.toNat.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (by have : 2 ^ 16 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj; omega)
  have hlp16_ge : ∀ j, 16 ≤ j → lp16.toNat.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (by have : 2 ^ 16 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj; omega)
  have hlp16_lt : ∀ j, j < 16 → lp16.toNat.testBit j = lp.toNat.testBit j := fun j hj => by
    simp only [lp16, UInt64.toNat_and, Nat.testBit_and]
    have h0x : (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 := rfl
    rw [h0x, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true]
  have h1023_lt : ∀ j, j < 10 → (1023 : Nat).testBit j = true := fun j hj => by
    have : (1023 : Nat) = 2 ^ 10 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
  have h1023_ge : ∀ j, 10 ≤ j → (1023 : Nat).testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (by have : 2 ^ 10 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj; omega)
  by_cases h1 : i < 16
  · simp [h1, show ¬ (16 ≤ i) by omega, show ¬ (32 ≤ i) by omega, show ¬ (50 ≤ i) by omega,
      show i ≠ 48 by omega, show i ≠ 49 by omega, show i ≠ 60 by omega, show i ≠ 61 by omega]
  · by_cases h2 : i < 32
    · simp [h1, h2, hbv_ge i (by omega), show 16 ≤ i by omega, show ¬ (32 ≤ i) by omega,
        show ¬ (50 ≤ i) by omega, show i ≠ 48 by omega, show i ≠ 49 by omega,
        show i ≠ 60 by omega, show i ≠ 61 by omega]
    · by_cases h3 : i < 48
      · simp [h1, h2, h3, hbv_ge i (by omega), hfv_ge (i - 16) (by omega),
          hlp16_lt (i - 32) (by omega),
          show 16 ≤ i by omega, show 32 ≤ i by omega, show ¬ (50 ≤ i) by omega,
          show i ≠ 48 by omega, show i ≠ 49 by omega, show i ≠ 60 by omega, show i ≠ 61 by omega]
      · by_cases h4 : i = 48
        · subst h4; simp [hbv_ge 48 (by omega), hfv_ge 32 (by omega), hlp16_ge 16 (by omega)]
        · by_cases h5 : i = 49
          · subst h5; simp [hbv_ge 49 (by omega), hfv_ge 33 (by omega), hlp16_ge 17 (by omega)]
          · by_cases h6 : i < 60
            · simp [h1, h2, h3, h4, h5, h6, hbv_ge i (by omega), hfv_ge (i - 16) (by omega),
                hlp16_ge (i - 32) (by omega), show 50 ≤ i by omega, h1023_lt (i - 50) (by omega),
                show i ≠ 60 by omega, show i ≠ 61 by omega]
            · by_cases h7 : i = 60
              · subst h7; simp [hbv_ge 60 (by omega), hfv_ge 44 (by omega), hlp16_ge 28 (by omega), h1023_ge 10 (by omega)]
              · by_cases h8 : i = 61
                · subst h8; simp [hbv_ge 61 (by omega), hfv_ge 45 (by omega), hlp16_ge 29 (by omega), h1023_ge 11 (by omega)]
                · simp [h1, h2, h3, h4, h5, h6, h7, h8, hbv_ge i (by omega), hfv_ge (i - 16) (by omega),
                    hlp16_ge (i - 32) (by omega), show 50 ≤ i by omega, h1023_ge (i - 50) (by omega)]

/-- 16-bit saturating metadata match: either saturated at `65535` (falling back to exact walk)
or strictly `< 65535` and equal to the exact structural quantity. -/
def SatMatch16 (raw : UInt64) (exact : Nat) : Prop :=
  raw.toNat ≤ 65535 ∧ (raw ≠ hMetaSat64 → raw.toNat = exact)

private theorem u64_and_ffff_of_le {x : UInt64} (hle : x.toNat ≤ 65535) :
    (x &&& (0xFFFF : UInt64)) = x := by
  apply u64_eq_of_testBit; intro i hi
  simp only [UInt64.toNat_and, Nat.testBit_and]
  have h0x : (0xFFFF : UInt64).toNat = 0xFFFF := rfl
  rw [h0x]
  by_cases h16 : i < 16
  · have hm : (0xFFFF : Nat).testBit i = true := by
      have : 0xFFFF = 2 ^ 16 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h16
    simp [hm]
  · have hx : x.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
      have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
    simp [hx]

private theorem satMatch16_zero : SatMatch16 (0 : UInt64) 0 :=
  ⟨by decide, fun _ => rfl⟩

private theorem satMatch16_hSat16 (n : Nat) : SatMatch16 (hSat16 n) n := by
  unfold hSat16
  by_cases h : Nat.ble hMetaSat n = true
  · rw [ite_eq_left h]
    exact ⟨by decide, fun hne => absurd rfl hne⟩
  · rw [ite_eq_right h]
    have hlt : n < 65535 := by
      have : ¬ (65535 ≤ n) := fun hle => h (Nat.ble_eq_true_of_le hle)
      omega
    have hto : (UInt64.ofNat n).toNat = n := Nat.mod_eq_of_lt (by omega)
    exact ⟨by omega, fun _ => hto⟩

private theorem satMatch16_hSatSucc16 (n : Nat) : SatMatch16 (hSatSucc16 n) (n + 1) := by
  unfold hSatSucc16
  by_cases h : Nat.ble hMetaSat (n + 1) = true
  · rw [ite_eq_left h]
    exact ⟨by decide, fun hne => absurd rfl hne⟩
  · rw [ite_eq_right h]
    have hlt : n + 1 < 65535 := by
      have : ¬ (65535 ≤ n + 1) := fun hle => h (Nat.ble_eq_true_of_le hle)
      omega
    have hto : (UInt64.ofNat (n + 1)).toNat = n + 1 := Nat.mod_eq_of_lt (by omega)
    exact ⟨by omega, fun _ => hto⟩

private theorem satMatch16_hSatPred16 {x : UInt64} {n : Nat} (hx : SatMatch16 x n) :
    SatMatch16 (hSatPred16 x) (n - 1) := by
  unfold hSatPred16
  by_cases hsat : (x == hMetaSat64) = true
  · rw [ite_eq_left hsat]
    exact ⟨by decide, fun hne => absurd rfl hne⟩
  · rw [ite_eq_right hsat]
    have hne : x ≠ hMetaSat64 := fun heq => hsat (beq_iff_eq.mpr heq)
    have hxeq : x.toNat = n := hx.2 hne
    by_cases hz : (x == (0 : UInt64)) = true
    · rw [ite_eq_left hz]
      have hx0 : x = 0 := beq_iff_eq.mp hz
      subst hx0
      have h0n : n = 0 := by change 0 = n at hxeq; exact hxeq.symm
      subst h0n
      exact ⟨by decide, fun _ => rfl⟩
    · rw [ite_eq_right hz]
      have hxne0 : x ≠ 0 := fun heq => hz (beq_iff_eq.mpr heq)
      have hxpos : 0 < x.toNat := by
        cases h0 : x.toNat with
        | zero => exact absurd (u64_eq_of_toNat h0) hxne0
        | succ _ => omega
      have hsub : (x - (1 : UInt64)).toNat = x.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le x (1 : UInt64) (by show 1 ≤ x.toNat; omega)]
        rfl
      have hle := hx.1
      exact ⟨by omega, fun _ => by omega⟩

private theorem satMatch16_hMaxU64 {x y : UInt64} {m n : Nat}
    (hx : SatMatch16 x m) (hy : SatMatch16 y n) :
    SatMatch16 (hMaxU64 x y) (max m n) := by
  unfold hMaxU64
  have hx32 : x.toUInt32.toNat = x.toNat := by
    rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by have := hx.1; omega)]
  have hy32 : y.toUInt32.toNat = y.toNat := by
    rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by have := hy.1; omega)]
  rw [hx32, hy32]
  by_cases hle : Nat.ble x.toNat y.toNat = true
  · rw [ite_eq_left hle]
    have hxy : x.toNat ≤ y.toNat := Nat.le_of_ble_eq_true hle
    refine ⟨hy.1, fun hyne => ?_⟩
    have hySatLt : y.toNat < 65535 := by
      have hle' := hy.1
      have hne' : y.toNat ≠ 65535 := fun heq => hyne (u64_eq_of_toNat heq)
      omega
    have hxne : x ≠ hMetaSat64 := fun heq => by
      have : x.toNat = 65535 := congrArg UInt64.toNat heq
      omega
    have h1 := hx.2 hxne
    have h2 := hy.2 hyne
    omega
  · rw [ite_eq_right hle]
    have hyx : y.toNat < x.toNat := by
      have : ¬ (x.toNat ≤ y.toNat) := fun h => hle (Nat.ble_eq_true_of_le h)
      omega
    refine ⟨hx.1, fun hxne => ?_⟩
    have hxSatLt : x.toNat < 65535 := by
      have hle' := hx.1
      have hne' : x.toNat ≠ 65535 := fun heq => hxne (u64_eq_of_toNat heq)
      omega
    have hyne : y ≠ hMetaSat64 := fun heq => by
      have : y.toNat = 65535 := congrArg UInt64.toNat heq
      omega
    have h1 := hx.2 hxne
    have h2 := hy.2 hyne
    omega

private theorem satMatch16_hLevelMaxParamGo :
    ∀ (d : Nat) (u : Level), SatMatch16 (hLevelMaxParamGo d u) (levelMaxParamFO u)
  | 0, _ => ⟨by show (65535 : Nat) ≤ 65535; omega, fun hne => absurd rfl hne⟩
  | _ + 1, .zero => satMatch16_zero
  | d + 1, .succ u => satMatch16_hLevelMaxParamGo d u
  | d + 1, .max u v => by
    simp only [hLevelMaxParamGo, levelMaxParamFO, natMaxFO_eq]
    exact satMatch16_hMaxU64 (satMatch16_hLevelMaxParamGo d u) (satMatch16_hLevelMaxParamGo d v)
  | d + 1, .imax u v => by
    simp only [hLevelMaxParamGo, levelMaxParamFO, natMaxFO_eq]
    exact satMatch16_hMaxU64 (satMatch16_hLevelMaxParamGo d u) (satMatch16_hLevelMaxParamGo d v)
  | _ + 1, .param p => satMatch16_hSatSucc16 p

private theorem satMatch16_hLevelListMaxParam :
    ∀ (us : List Level), SatMatch16 (hLevelListMaxParam us) (levelListMaxParamFO us)
  | [] => satMatch16_zero
  | u :: us => by
    simp only [hLevelListMaxParam, levelListMaxParamFO, natMaxFO_eq]
    exact satMatch16_hMaxU64 (satMatch16_hLevelMaxParamGo 16 u) (satMatch16_hLevelListMaxParam us)

private theorem pwMaxParamFO_zero_of_hasParams_false {pw : PropWhen}
    (hp : pw.hasParams = false) : pwMaxParamFO pw = 0 := by
  cases pw with
  | never => simp [pwMaxParamFO]
  | ifAllZero ps =>
    simp only [PropWhen.hasParams_ifAllZero] at hp
    cases ps with
    | nil => simp [pwMaxParamFO]
    | cons p rest => simp at hp

private theorem satMatch16_hPwMaxParam (pw : PropWhen) :
    SatMatch16 (hPwMaxParam pw) (pwMaxParamFO pw) := by
  unfold hPwMaxParam
  cases hp : pw.hasParams with
  | true => simp only [↓reduceIte]; exact satMatch16_hSat16 (pwMaxParamFO pw)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [pwMaxParamFO_zero_of_hasParams_false hp]
    exact satMatch16_zero

theorem HExpr.bvarBoundSlow_eq {md : Mode} : ∀ (e : HExpr md), e.bvarBoundSlow = e.toExpr.bvarBound
  | .bvar _ _ _ | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => rfl
  | .app _ _ f a => by
    simp only [HExpr.bvarBoundSlow, HExpr.toExpr, Expr.bvarBound, natMaxFO_eq,
      HExpr.bvarBoundSlow_eq f, HExpr.bvarBoundSlow_eq a]
  | .lam _ _ ty b _ | .forallE _ _ ty b _ => by
    simp only [HExpr.bvarBoundSlow, HExpr.toExpr, Expr.bvarBound, natMaxFO_eq,
      HExpr.bvarBoundSlow_eq ty, HExpr.bvarBoundSlow_eq b]
  | .letE _ _ ty v b _ => by
    simp only [HExpr.bvarBoundSlow, HExpr.toExpr, Expr.bvarBound, natMaxFO_eq,
      HExpr.bvarBoundSlow_eq ty, HExpr.bvarBoundSlow_eq v, HExpr.bvarBoundSlow_eq b]
  | .proj _ _ _ _ e => HExpr.bvarBoundSlow_eq e

theorem HExpr.fvarBoundSlow_eq {md : Mode} : ∀ (e : HExpr md), e.fvarBoundSlow = fvarBoundDeep e.toExpr
  | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => rfl
  | .fvar _ _ idx ty => by
    simp only [HExpr.fvarBoundSlow, HExpr.toExpr, fvarBoundDeep, natMaxFO_eq,
      HExpr.fvarBoundSlow_eq ty]
  | .app _ _ f a => by
    simp only [HExpr.fvarBoundSlow, HExpr.toExpr, fvarBoundDeep, natMaxFO_eq,
      HExpr.fvarBoundSlow_eq f, HExpr.fvarBoundSlow_eq a]
  | .lam _ _ ty b _ | .forallE _ _ ty b _ => by
    simp only [HExpr.fvarBoundSlow, HExpr.toExpr, fvarBoundDeep, natMaxFO_eq,
      HExpr.fvarBoundSlow_eq ty, HExpr.fvarBoundSlow_eq b]
  | .letE _ _ ty v b _ => by
    simp only [HExpr.fvarBoundSlow, HExpr.toExpr, fvarBoundDeep, natMaxFO_eq,
      HExpr.fvarBoundSlow_eq ty, HExpr.fvarBoundSlow_eq v, HExpr.fvarBoundSlow_eq b]
  | .proj _ _ _ _ e => HExpr.fvarBoundSlow_eq e

private theorem exprMaxLevelParamFO_const {md : Mode} (n : Key md) (us : List Level) :
    exprMaxLevelParamFO (Expr.const n us) = levelListMaxParamFO us := by
  cases us with
  | nil => rfl
  | cons u rest =>
    cases rest with
    | nil => simp [exprMaxLevelParamFO, levelListMaxParamFO, natMaxFO_eq]
    | cons _ _ => rfl

theorem HExpr.maxLPSlow_eq {md : Mode} : ∀ (e : HExpr md), e.maxLPSlow = exprMaxLevelParamFO e.toExpr
  | .bvar _ _ _ | .lit _ _ _ | .sort _ _ _ => rfl
  | .const _ _ n us => (exprMaxLevelParamFO_const n us).symm
  | .fvar _ _ _ ty => HExpr.maxLPSlow_eq ty
  | .app _ _ f a => by
    simp only [HExpr.maxLPSlow, HExpr.toExpr, exprMaxLevelParamFO, natMaxFO_eq,
      HExpr.maxLPSlow_eq f, HExpr.maxLPSlow_eq a]
  | .lam _ _ ty b bm | .forallE _ _ ty b bm => by
    simp only [HExpr.maxLPSlow, HExpr.toExpr, exprMaxLevelParamFO, natMaxFO_eq,
      HExpr.maxLPSlow_eq ty, HExpr.maxLPSlow_eq b]
  | .letE _ _ ty v b _ => by
    simp only [HExpr.maxLPSlow, HExpr.toExpr, exprMaxLevelParamFO, natMaxFO_eq,
      HExpr.maxLPSlow_eq ty, HExpr.maxLPSlow_eq v, HExpr.maxLPSlow_eq b]
  | .proj _ _ _ _ e => HExpr.maxLPSlow_eq e

/-- Exact structural predicate tracked by bit 60 (`hasBLP`) of `HExpr.metaW`:
`true` iff the expression contains any `.lam`, `.forallE`, `.letE`, or `.proj` (ignoring `.fvar` types). -/
@[expose] def exprHasBLP {md : Mode} : Expr md → Bool
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => false
  | .app f a => exprHasBLP f || exprHasBLP a
  | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _ | .proj _ _ _ => true

/-- Exact structural predicate tracked by bit 61 (`hasLit`) of `HExpr.metaW`:
`true` iff the expression contains any `.lit` outside `.fvar` types. -/
@[expose] def exprHasLit {md : Mode} : Expr md → Bool
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ => false
  | .lit _ => true
  | .app f a => exprHasLit f || exprHasLit a
  | .lam ty b _ | .forallE ty b _ => exprHasLit ty || exprHasLit b
  | .letE ty v b _ => exprHasLit ty || exprHasLit v || exprHasLit b
  | .proj _ _ e => exprHasLit e

/-- Master metadata invariant for every well-formed `HExpr md`. -/
theorem HExpr.Wf.meta_spec {md : Mode} {e : HExpr md} (h : e.Wf) :
    SatMatch16 (hMetaBVarRaw e.metaW) e.toExpr.bvarBound ∧
    SatMatch16 (hMetaFVarRaw e.metaW) (fvarBoundDeep e.toExpr) ∧
    SatMatch16 (hMetaMaxLPRaw e.metaW) (exprMaxLevelParamFO e.toExpr) ∧
    hMetaHasLet e.metaW = (exprMetaFO e.toExpr).hasLet ∧
    hMetaHasLetProj e.metaW = (exprMetaFO e.toExpr).hasLetProj ∧
    hMetaHasBLP e.metaW = exprHasBLP e.toExpr ∧
    hMetaHasLit e.metaW = exprHasLit e.toExpr := by
  induction h with
  | bvar i =>
    have hb := satMatch16_hSatSucc16 i
    have hmw : (HExpr.mkBVar (md := md) i).metaW =
        hPackMeta (hSatSucc16 i) 0 0 false false 1 false false := rfl
    rw [hmw]
    simp only [HExpr.toExpr_mkBVar, Expr.bvarBound, fvarBoundDeep, exprMaxLevelParamFO, exprMetaFO,
      exprHasBLP, exprHasLit, u64_pack_bvar, u64_pack_fvar, u64_pack_maxLP, u64_pack_hasLet,
      u64_pack_hasLetProj, u64_pack_hasBLP, u64_pack_hasLit, u64_and_ffff_of_le hb.1]
    exact ⟨hb, satMatch16_zero, satMatch16_zero, trivial, trivial, trivial, trivial⟩
  | @fvar idx ty _ iht =>
    obtain ⟨_, hfv, hlp, _, _, _, _⟩ := iht
    have hfv' := satMatch16_hMaxU64 (satMatch16_hSatSucc16 idx) hfv
    have hmw : (HExpr.mkFVar idx ty).metaW =
        hPackMeta 0 (hMaxU64 (hSatSucc16 idx) (hMetaFVarRaw ty.metaW)) (hMetaMaxLPRaw ty.metaW)
          false false (hSat10 ((1 : UInt64) + hMetaSizeRaw ty.metaW)) false false := rfl
    rw [hmw]
    simp only [HExpr.toExpr_mkFVar, Expr.bvarBound, fvarBoundDeep, exprMaxLevelParamFO, exprMetaFO,
      exprHasBLP, exprHasLit, u64_pack_bvar, u64_pack_fvar, u64_pack_maxLP, u64_pack_hasLet,
      u64_pack_hasLetProj, u64_pack_hasBLP, u64_pack_hasLit, u64_and_ffff_of_le hfv'.1,
      u64_and_ffff_of_le hlp.1]
    exact ⟨satMatch16_zero, hfv', hlp, trivial, trivial, trivial, trivial⟩
  | sort u =>
    have hlp := satMatch16_hLevelMaxParamGo 16 u
    have hmw : (HExpr.mkSort (md := md) u).metaW =
        hPackMeta 0 0 (hLevelMaxParam u) false false 1 false false := rfl
    rw [hmw]
    simp only [HExpr.toExpr_mkSort, Expr.bvarBound, fvarBoundDeep, exprMaxLevelParamFO, exprMetaFO,
      exprHasBLP, exprHasLit, hLevelMaxParam, u64_pack_bvar, u64_pack_fvar, u64_pack_maxLP,
      u64_pack_hasLet, u64_pack_hasLetProj, u64_pack_hasBLP, u64_pack_hasLit,
      u64_and_ffff_of_le hlp.1]
    exact ⟨satMatch16_zero, satMatch16_zero, hlp, trivial, trivial, trivial, trivial⟩
  | const n us =>
    cases us with
    | nil =>
      have hmw : (HExpr.mkConst n []).metaW = hPackMeta 0 0 0 false false 1 false false := rfl
      rw [hmw]
      simp only [HExpr.toExpr_mkConst, Expr.bvarBound, fvarBoundDeep, exprMaxLevelParamFO_const,
        levelListMaxParamFO, exprMetaFO, exprHasBLP, exprHasLit, u64_pack_bvar, u64_pack_fvar,
        u64_pack_maxLP, u64_pack_hasLet, u64_pack_hasLetProj, u64_pack_hasBLP, u64_pack_hasLit]
      exact ⟨satMatch16_zero, satMatch16_zero, satMatch16_zero, trivial, trivial, trivial, trivial⟩
    | cons u us' =>
      have hlp' := satMatch16_hLevelListMaxParam (u :: us')
      have hmw : (HExpr.mkConst n (u :: us')).metaW =
          hPackMeta 0 0 (hLevelListMaxParam (u :: us')) false false 1 false false := rfl
      rw [hmw]
      simp only [HExpr.toExpr_mkConst, Expr.bvarBound, fvarBoundDeep, exprMaxLevelParamFO_const,
        exprMetaFO, exprHasBLP, exprHasLit, u64_pack_bvar, u64_pack_fvar, u64_pack_maxLP,
        u64_pack_hasLet, u64_pack_hasLetProj, u64_pack_hasBLP, u64_pack_hasLit,
        u64_and_ffff_of_le hlp'.1]
      exact ⟨satMatch16_zero, satMatch16_zero, hlp', trivial, trivial, trivial, trivial⟩
  | @app f a _ _ ihf iha =>
    obtain ⟨hb1, hf1, hl1, hlet1, hlp1, hblp1, hlit1⟩ := ihf
    obtain ⟨hb2, hf2, hl2, hlet2, hlp2, hblp2, hlit2⟩ := iha
    have hb := satMatch16_hMaxU64 hb1 hb2
    have hf := satMatch16_hMaxU64 hf1 hf2
    have hl := satMatch16_hMaxU64 hl1 hl2
    have hmw : (HExpr.mkApp f a).metaW = hMergeMetaBin f.metaW a.metaW := rfl
    rw [hmw]
    simp only [HExpr.toExpr_mkApp, hMergeMetaBin_eq_pack, Expr.bvarBound, fvarBoundDeep,
      exprMaxLevelParamFO, exprMetaFO, exprMetaMergeBinFO, exprHasBLP, exprHasLit, natMaxFO_eq,
      u64_pack_bvar, u64_pack_fvar, u64_pack_maxLP, u64_pack_hasLet, u64_pack_hasLetProj,
      u64_pack_hasBLP, u64_pack_hasLit, u64_and_ffff_of_le hb.1, u64_and_ffff_of_le hf.1,
      u64_and_ffff_of_le hl.1, hlet1, hlet2, hlp1, hlp2, hblp1, hblp2, hlit1, hlit2]
    exact ⟨hb, hf, hl, trivial, trivial, trivial, trivial⟩
  | @lam ty b bm _ _ iht ihb =>
    obtain ⟨hb1, hf1, hl1, hlet1, hlp1, _, hlit1⟩ := iht
    obtain ⟨hb2, hf2, hl2, hlet2, hlp2, _, hlit2⟩ := ihb
    have hb := satMatch16_hMaxU64 hb1 (satMatch16_hSatPred16 hb2)
    have hf := satMatch16_hMaxU64 hf1 hf2
    have hl0 := satMatch16_hMaxU64 (satMatch16_hMaxU64 hl1 hl2) (satMatch16_hPwMaxParam bm.pw)
    have hlpEq : (if bm.pw.hasParams = true then
          max (pwMaxParamFO bm.pw) (max (exprMaxLevelParamFO ty.toExpr) (exprMaxLevelParamFO b.toExpr))
        else max (exprMaxLevelParamFO ty.toExpr) (exprMaxLevelParamFO b.toExpr)) =
        max (max (exprMaxLevelParamFO ty.toExpr) (exprMaxLevelParamFO b.toExpr)) (pwMaxParamFO bm.pw) := by
      cases hp : bm.pw.hasParams with
      | true => simp only [↓reduceIte]; omega
      | false => simp only [Bool.false_eq_true, ↓reduceIte, pwMaxParamFO_zero_of_hasParams_false hp]; omega
    have hmw : (HExpr.mkLam ty b bm).metaW = hMergeMetaBinder ty.metaW b.metaW (hPwMaxParam bm.pw) := rfl
    rw [hmw]
    simp only [HExpr.toExpr_mkLam, hMergeMetaBinder_eq_pack, Expr.bvarBound, fvarBoundDeep,
      exprMaxLevelParamFO, exprMetaFO, exprMetaMergeBinFO, exprHasBLP, exprHasLit, natMaxFO_eq,
      u64_pack_bvar, u64_pack_fvar, u64_pack_maxLP, u64_pack_hasLet, u64_pack_hasLetProj,
      u64_pack_hasBLP, u64_pack_hasLit, u64_and_ffff_of_le hb.1, u64_and_ffff_of_le hf.1,
      u64_and_ffff_of_le hl0.1, hlet1, hlet2, hlp1, hlp2, hlit1, hlit2, hlpEq]
    exact ⟨hb, hf, hl0, trivial, trivial, trivial, trivial⟩
  | @forallE ty b bm _ _ iht ihb =>
    obtain ⟨hb1, hf1, hl1, hlet1, hlp1, _, hlit1⟩ := iht
    obtain ⟨hb2, hf2, hl2, hlet2, hlp2, _, hlit2⟩ := ihb
    have hb := satMatch16_hMaxU64 hb1 (satMatch16_hSatPred16 hb2)
    have hf := satMatch16_hMaxU64 hf1 hf2
    have hl0 := satMatch16_hMaxU64 (satMatch16_hMaxU64 hl1 hl2) (satMatch16_hPwMaxParam bm.pw)
    have hlpEq : (if bm.pw.hasParams = true then
          max (pwMaxParamFO bm.pw) (max (exprMaxLevelParamFO ty.toExpr) (exprMaxLevelParamFO b.toExpr))
        else max (exprMaxLevelParamFO ty.toExpr) (exprMaxLevelParamFO b.toExpr)) =
        max (max (exprMaxLevelParamFO ty.toExpr) (exprMaxLevelParamFO b.toExpr)) (pwMaxParamFO bm.pw) := by
      cases hp : bm.pw.hasParams with
      | true => simp only [↓reduceIte]; omega
      | false => simp only [Bool.false_eq_true, ↓reduceIte, pwMaxParamFO_zero_of_hasParams_false hp]; omega
    have hmw : (HExpr.mkForallE ty b bm).metaW = hMergeMetaBinder ty.metaW b.metaW (hPwMaxParam bm.pw) := rfl
    rw [hmw]
    simp only [HExpr.toExpr_mkForallE, hMergeMetaBinder_eq_pack, Expr.bvarBound, fvarBoundDeep,
      exprMaxLevelParamFO, exprMetaFO, exprMetaMergeBinFO, exprHasBLP, exprHasLit, natMaxFO_eq,
      u64_pack_bvar, u64_pack_fvar, u64_pack_maxLP, u64_pack_hasLet, u64_pack_hasLetProj,
      u64_pack_hasBLP, u64_pack_hasLit, u64_and_ffff_of_le hb.1, u64_and_ffff_of_le hf.1,
      u64_and_ffff_of_le hl0.1, hlet1, hlet2, hlp1, hlp2, hlit1, hlit2, hlpEq]
    exact ⟨hb, hf, hl0, trivial, trivial, trivial, trivial⟩
  | @letE ty v b lm _ _ _ iht ihv ihb =>
    obtain ⟨hb1, hf1, hl1, _, _, _, hlit1⟩ := iht
    obtain ⟨hb2, hf2, hl2, _, _, _, hlit2⟩ := ihv
    obtain ⟨hb3, hf3, hl3, _, _, _, hlit3⟩ := ihb
    have hb := satMatch16_hMaxU64 (satMatch16_hMaxU64 hb1 hb2) (satMatch16_hSatPred16 hb3)
    have hf := satMatch16_hMaxU64 (satMatch16_hMaxU64 hf1 hf2) hf3
    have hl := satMatch16_hMaxU64 (satMatch16_hMaxU64 hl1 hl2) hl3
    have hmw : (HExpr.mkLetE ty v b lm).metaW =
        hPackMeta
          (hMaxU64 (hMaxU64 (hMetaBVarRaw ty.metaW) (hMetaBVarRaw v.metaW)) (hSatPred16 (hMetaBVarRaw b.metaW)))
          (hMaxU64 (hMaxU64 (hMetaFVarRaw ty.metaW) (hMetaFVarRaw v.metaW)) (hMetaFVarRaw b.metaW))
          (hMaxU64 (hMaxU64 (hMetaMaxLPRaw ty.metaW) (hMetaMaxLPRaw v.metaW)) (hMetaMaxLPRaw b.metaW))
          true true
          (hSat10 ((1 : UInt64) + hMetaSizeRaw ty.metaW + hMetaSizeRaw v.metaW + hMetaSizeRaw b.metaW))
          true (hMetaHasLit ty.metaW || hMetaHasLit v.metaW || hMetaHasLit b.metaW) := rfl
    rw [hmw]
    simp only [HExpr.toExpr_mkLetE, Expr.bvarBound, fvarBoundDeep, exprMaxLevelParamFO, exprMetaFO,
      exprHasBLP, exprHasLit, natMaxFO_eq, u64_pack_bvar, u64_pack_fvar, u64_pack_maxLP,
      u64_pack_hasLet, u64_pack_hasLetProj, u64_pack_hasBLP, u64_pack_hasLit,
      u64_and_ffff_of_le hb.1, u64_and_ffff_of_le hf.1, u64_and_ffff_of_le hl.1,
      hlit1, hlit2, hlit3]
    exact ⟨hb, hf, hl, trivial, trivial, trivial, trivial⟩
  | lit l =>
    simp only [HExpr.mkLit, HExpr.metaW, HExpr.toExpr, Expr.bvarBound, fvarBoundDeep,
      exprMaxLevelParamFO, exprMetaFO, exprHasBLP, exprHasLit]
    refine ⟨⟨by decide, fun _ => by decide⟩, ⟨by decide, fun _ => by decide⟩,
      ⟨by decide, fun _ => by decide⟩, by decide, by decide, by decide, by decide⟩
  | @proj s i e _ ihe =>
    obtain ⟨hb, hf, hl, hlet, _, _, hlit⟩ := ihe
    have hmw : (HExpr.mkProj s i e).metaW =
        hPackMeta (hMetaBVarRaw e.metaW) (hMetaFVarRaw e.metaW) (hMetaMaxLPRaw e.metaW)
          (hMetaHasLet e.metaW) true (hSat10 ((1 : UInt64) + hMetaSizeRaw e.metaW))
          true (hMetaHasLit e.metaW) := rfl
    rw [hmw]
    simp only [HExpr.toExpr_mkProj, Expr.bvarBound, fvarBoundDeep, exprMaxLevelParamFO, exprMetaFO,
      exprHasBLP, exprHasLit, u64_pack_bvar, u64_pack_fvar, u64_pack_maxLP, u64_pack_hasLet,
      u64_pack_hasLetProj, u64_pack_hasBLP, u64_pack_hasLit, u64_and_ffff_of_le hb.1,
      u64_and_ffff_of_le hf.1, u64_and_ffff_of_le hl.1, hlet, hlit]
    exact ⟨hb, hf, hl, trivial, trivial, trivial, trivial⟩

theorem HExpr.Wf.bvarBound_eq {md : Mode} {e : HExpr md} (h : e.Wf) :
    e.bvarBound = e.toExpr.bvarBound := by
  unfold HExpr.bvarBound
  by_cases hs : (hMetaBVarRaw e.metaW == hMetaSat64) = true
  · rw [ite_eq_left hs]; exact HExpr.bvarBoundSlow_eq e
  · rw [ite_eq_right hs]; exact h.meta_spec.1.2 (fun heq => hs (beq_iff_eq.mpr heq))

theorem HExpr.Wf.fvarBound_eq {md : Mode} {e : HExpr md} (h : e.Wf) :
    e.fvarBound = fvarBoundDeep e.toExpr := by
  unfold HExpr.fvarBound
  by_cases hs : (hMetaFVarRaw e.metaW == hMetaSat64) = true
  · rw [ite_eq_left hs]; exact HExpr.fvarBoundSlow_eq e
  · rw [ite_eq_right hs]; exact h.meta_spec.2.1.2 (fun heq => hs (beq_iff_eq.mpr heq))

theorem HExpr.Wf.maxLP_eq {md : Mode} {e : HExpr md} (h : e.Wf) :
    e.maxLP = exprMaxLevelParamFO e.toExpr := by
  unfold HExpr.maxLP
  by_cases hs : (hMetaMaxLPRaw e.metaW == hMetaSat64) = true
  · rw [ite_eq_left hs]; exact HExpr.maxLPSlow_eq e
  · rw [ite_eq_right hs]; exact h.meta_spec.2.2.1.2 (fun heq => hs (beq_iff_eq.mpr heq))

theorem HExpr.Wf.hasLet_eq {md : Mode} {e : HExpr md} (h : e.Wf) :
    e.hasLet = (exprMetaFO e.toExpr).hasLet :=
  h.meta_spec.2.2.2.1

theorem HExpr.Wf.hasLetProj_eq {md : Mode} {e : HExpr md} (h : e.Wf) :
    e.hasLetProj = (exprMetaFO e.toExpr).hasLetProj :=
  h.meta_spec.2.2.2.2.1

theorem HExpr.Wf.hasBLP_eq {md : Mode} {e : HExpr md} (h : e.Wf) :
    e.hasBLP = exprHasBLP e.toExpr :=
  h.meta_spec.2.2.2.2.2.1

theorem HExpr.Wf.hasLit_eq {md : Mode} {e : HExpr md} (h : e.Wf) :
    e.hasLit = exprHasLit e.toExpr :=
  h.meta_spec.2.2.2.2.2.2

theorem HExpr.Wf.hasFvar_eq {md : Mode} {e : HExpr md} (h : e.Wf) :
    e.hasFvar = e.toExpr.hasFvar := by
  unfold HExpr.hasFvar hFVarBoundZero
  rw [h.fvarBound_eq, natBeq_eq_beq, ← Expr.fvarRange_bne_zero, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', bne_iff_ne, beq_iff_eq, beq_eq_false_iff_ne]
  exact not_congr (fvarBoundDeep_eq_zero_iff e.toExpr)

theorem HExpr.Wf.looseBVarsBounded_eq {md : Mode} {e : HExpr md} (h : e.Wf) (k : Nat) :
    e.looseBVarsBounded k = e.toExpr.looseBVarsBounded k := by
  unfold HExpr.looseBVarsBounded
  cases k with
  | zero =>
    unfold hBVarBoundZero
    rw [h.bvarBound_eq, Bool.eq_iff_iff, Expr.looseBVarsBounded_iff]
    exact ⟨fun hb => Nat.le_of_eq (Nat.eq_of_beq_eq_true hb), fun hle => by
      have hz : e.toExpr.bvarBound = 0 := by omega
      rw [hz]; exact Nat.beq_refl 0⟩
  | succ n =>
    unfold hBVarBoundLe
    rw [h.bvarBound_eq, Bool.eq_iff_iff, Expr.looseBVarsBounded_iff]
    exact ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

theorem HExpr.Wf.fvarBoundLe_iff {md : Mode} {e : HExpr md} (h : e.Wf) (k : Nat) :
    e.fvarBoundLe k = true ↔ fvarBoundDeep e.toExpr ≤ k := by
  unfold HExpr.fvarBoundLe hFVarBoundLe
  rw [h.fvarBound_eq]
  exact ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

/-! ## Section 4: `Array.setIfInBounds`, `cfMkFill*`, and pure-`Array` cache soundness -/

theorem hNonZeroHash_ne_zero (x : UInt64) : hNonZeroHash x ≠ (0 : UInt64) := by
  unfold hNonZeroHash
  by_cases h : ((x &&& hHashMask63) == (0 : UInt64)) = true
  · rw [ite_eq_left h]; decide
  · rw [ite_eq_right h]; exact fun heq => h (beq_iff_eq.mpr heq)

theorem hNonZeroHash32_ne_zero (x : UInt64) : hNonZeroHash32 x ≠ (0 : UInt32) := by
  unfold hNonZeroHash32
  by_cases h : (((x ^^^ (x >>> (32 : UInt64))).toUInt32) == (0 : UInt32)) = true
  · rw [ite_eq_left h]; decide
  · rw [ite_eq_right h]; exact fun heq => h (beq_iff_eq.mpr heq)

theorem array_getD_setIfInBounds_eq {α : Type} [Inhabited α] (a : Array α) {idx : Nat}
    (h : idx < a.size) (v d : α) :
    (a.setIfInBounds idx v).getD idx d = v := by
  have hlt : idx < (a.setIfInBounds idx v).size := by rw [Array.size_setIfInBounds]; exact h
  rw [array_getD_eq_getElem _ hlt, Array.getElem_setIfInBounds_self]

theorem array_getD_setIfInBounds_ne {α : Type} [Inhabited α] (a : Array α) {idx i : Nat}
    (hne : i ≠ idx) (v d : α) :
    (a.setIfInBounds idx v).getD i d = a.getD i d := by
  by_cases hi : i < a.size
  · have hi' : i < (a.setIfInBounds idx v).size := by rw [Array.size_setIfInBounds]; exact hi
    rw [array_getD_eq_getElem _ hi', array_getD_eq_getElem _ hi]
    exact Array.getElem_setIfInBounds_ne hi (Ne.symm hne)
  · have hge : a.size ≤ i := Nat.le_of_not_lt hi
    have hge' : (a.setIfInBounds idx v).size ≤ i := by rw [Array.size_setIfInBounds]; exact hge
    rw [array_getD_of_ge _ hge', array_getD_of_ge _ hge]

theorem array_getD_setIfInBounds_of_ge {α : Type} [Inhabited α] (a : Array α) {idx : Nat}
    (hge : a.size ≤ idx) (v d : α) (i : Nat) :
    (a.setIfInBounds idx v).getD i d = a.getD i d := by
  have heq : a.setIfInBounds idx v = a := by
    unfold Array.setIfInBounds
    rw [dite_eq_right (Nat.not_lt.mpr hge)]
  rw [heq]

private theorem cfMkFillU64Loop_size (v : UInt64) :
    ∀ n acc, (cfMkFillU64Loop v n acc).size = acc.size + n
  | 0, acc => (Nat.add_zero _).symm
  | n + 1, acc => by
    unfold cfMkFillU64Loop
    rw [cfMkFillU64Loop_size v n (acc.push v), Array.size_push]
    omega

private theorem cfMkFillU64Loop_getD (v : UInt64) :
    ∀ n acc, (∀ j, acc.getD j v = v) → ∀ i, (cfMkFillU64Loop v n acc).getD i v = v
  | 0, acc, h, i => h i
  | n + 1, acc, h, i => by
    unfold cfMkFillU64Loop
    refine cfMkFillU64Loop_getD v n (acc.push v) (fun j => ?_) i
    by_cases hj : j < acc.size
    · have hj' : j < (acc.push v).size := by rw [Array.size_push]; omega
      rw [array_getD_eq_getElem _ hj', Array.getElem_push_lt hj]
      have := h j; rw [array_getD_eq_getElem _ hj] at this; exact this
    · by_cases heq : j = acc.size
      · subst heq
        have hj' : acc.size < (acc.push v).size := by rw [Array.size_push]; omega
        rw [array_getD_eq_getElem _ hj', Array.getElem_push_eq]
      · exact array_getD_of_ge (acc.push v) (by rw [Array.size_push]; omega) v

private theorem cfMkFillU32Loop_size (v : UInt32) :
    ∀ n acc, (cfMkFillU32Loop v n acc).size = acc.size + n
  | 0, acc => (Nat.add_zero _).symm
  | n + 1, acc => by
    unfold cfMkFillU32Loop
    rw [cfMkFillU32Loop_size v n (acc.push v), Array.size_push]
    omega

private theorem cfMkFillU32Loop_getD (v : UInt32) :
    ∀ n acc, (∀ j, acc.getD j v = v) → ∀ i, (cfMkFillU32Loop v n acc).getD i v = v
  | 0, acc, h, i => h i
  | n + 1, acc, h, i => by
    unfold cfMkFillU32Loop
    refine cfMkFillU32Loop_getD v n (acc.push v) (fun j => ?_) i
    by_cases hj : j < acc.size
    · have hj' : j < (acc.push v).size := by rw [Array.size_push]; omega
      rw [array_getD_eq_getElem _ hj', Array.getElem_push_lt hj]
      have := h j; rw [array_getD_eq_getElem _ hj] at this; exact this
    · by_cases heq : j = acc.size
      · subst heq
        have hj' : acc.size < (acc.push v).size := by rw [Array.size_push]; omega
        rw [array_getD_eq_getElem _ hj', Array.getElem_push_eq]
      · exact array_getD_of_ge (acc.push v) (by rw [Array.size_push]; omega) v

private theorem cfMkFillU8Loop_size (v : UInt8) :
    ∀ n acc, (cfMkFillU8Loop v n acc).size = acc.size + n
  | 0, acc => (Nat.add_zero _).symm
  | n + 1, acc => by
    unfold cfMkFillU8Loop
    rw [cfMkFillU8Loop_size v n (acc.push v), Array.size_push]
    omega

private theorem cfMkFillHExprLoop_size {md : Mode} (v : HExpr md) :
    ∀ n acc, (cfMkFillHExprLoop v n acc).size = acc.size + n
  | 0, acc => (Nat.add_zero _).symm
  | n + 1, acc => by
    unfold cfMkFillHExprLoop
    rw [cfMkFillHExprLoop_size v n (acc.push v), Array.size_push]
    omega

private theorem cfMkFillHExprLoop_getD {md : Mode} (v : HExpr md) :
    ∀ n acc, (∀ j, acc.getD j v = v) → ∀ i, (cfMkFillHExprLoop v n acc).getD i v = v
  | 0, acc, h, i => h i
  | n + 1, acc, h, i => by
    unfold cfMkFillHExprLoop
    refine cfMkFillHExprLoop_getD v n (acc.push v) (fun j => ?_) i
    by_cases hj : j < acc.size
    · have hj' : j < (acc.push v).size := by rw [Array.size_push]; omega
      rw [array_getD_eq_getElem _ hj', Array.getElem_push_lt hj]
      have := h j; rw [array_getD_eq_getElem _ hj] at this; exact this
    · by_cases heq : j = acc.size
      · subst heq
        have hj' : acc.size < (acc.push v).size := by rw [Array.size_push]; omega
        rw [array_getD_eq_getElem _ hj', Array.getElem_push_eq]
      · exact array_getD_of_ge (acc.push v) (by rw [Array.size_push]; omega) v

private theorem cfMkFillLevelLoop_size (v : Level) :
    ∀ n acc, (cfMkFillLevelLoop v n acc).size = acc.size + n
  | 0, acc => (Nat.add_zero _).symm
  | n + 1, acc => by
    unfold cfMkFillLevelLoop
    rw [cfMkFillLevelLoop_size v n (acc.push v), Array.size_push]
    omega

private theorem cfMkFillKeyLoop_size {md : Mode} (v : Key md) :
    ∀ n acc, (cfMkFillKeyLoop v n acc).size = acc.size + n
  | 0, acc => (Nat.add_zero _).symm
  | n + 1, acc => by
    unfold cfMkFillKeyLoop
    rw [cfMkFillKeyLoop_size v n (acc.push v), Array.size_push]
    omega

private theorem cfMkFillLevelListLoop_size (v : List Level) :
    ∀ n acc, (cfMkFillLevelListLoop v n acc).size = acc.size + n
  | 0, acc => (Nat.add_zero _).symm
  | n + 1, acc => by
    unfold cfMkFillLevelListLoop
    rw [cfMkFillLevelListLoop_size v n (acc.push v), Array.size_push]
    omega

theorem cfMkFillU64_size (n : Nat) (v : UInt64) : (cfMkFillU64 n v).size = n := by
  unfold cfMkFillU64; rw [cfMkFillU64Loop_size]; simp

theorem cfMkFillU64_getD (n : Nat) (v : UInt64) (i : Nat) : (cfMkFillU64 n v).getD i v = v := by
  unfold cfMkFillU64
  exact cfMkFillU64Loop_getD v n _ (fun j => array_getD_of_ge _ (by simp) v) i

theorem cfMkFillU32_size (n : Nat) (v : UInt32) : (cfMkFillU32 n v).size = n := by
  unfold cfMkFillU32; rw [cfMkFillU32Loop_size]; simp

theorem cfMkFillU32_getD (n : Nat) (v : UInt32) (i : Nat) : (cfMkFillU32 n v).getD i v = v := by
  unfold cfMkFillU32
  exact cfMkFillU32Loop_getD v n _ (fun j => array_getD_of_ge _ (by simp) v) i

theorem cfMkFillU32A_size (n : Nat) (v : UInt32) : (cfMkFillU32A n v).size = n := by
  unfold cfMkFillU32A; rw [cfMkFillU32Loop_size]; simp

theorem cfMkFillU32A_getD (n : Nat) (v : UInt32) (i : Nat) : (cfMkFillU32A n v).getD i v = v := by
  unfold cfMkFillU32A
  exact cfMkFillU32Loop_getD v n _ (fun j => array_getD_of_ge _ (by simp) v) i

theorem cfMkFillU32B_size (n : Nat) (v : UInt32) : (cfMkFillU32B n v).size = n := by
  unfold cfMkFillU32B; rw [cfMkFillU32Loop_size]; simp

theorem cfMkFillU32B_getD (n : Nat) (v : UInt32) (i : Nat) : (cfMkFillU32B n v).getD i v = v := by
  unfold cfMkFillU32B
  exact cfMkFillU32Loop_getD v n _ (fun j => array_getD_of_ge _ (by simp) v) i

theorem cfMkFillU32C_size (n : Nat) (v : UInt32) : (cfMkFillU32C n v).size = n := by
  unfold cfMkFillU32C; rw [cfMkFillU32Loop_size]; simp

theorem cfMkFillU32C_getD (n : Nat) (v : UInt32) (i : Nat) : (cfMkFillU32C n v).getD i v = v := by
  unfold cfMkFillU32C
  exact cfMkFillU32Loop_getD v n _ (fun j => array_getD_of_ge _ (by simp) v) i

theorem cfMkFillU8_size (n : Nat) (v : UInt8) : (cfMkFillU8 n v).size = n := by
  unfold cfMkFillU8; rw [cfMkFillU8Loop_size]; simp

theorem cfMkFillHExpr_size {md : Mode} (n : Nat) : (cfMkFillHExpr (md := md) n).size = n := by
  unfold cfMkFillHExpr; rw [cfMkFillHExprLoop_size]; simp

theorem cfMkFillHExpr_getD {md : Mode} (n i : Nat) :
    (cfMkFillHExpr (md := md) n).getD i HExpr.dummy = HExpr.dummy := by
  unfold cfMkFillHExpr
  exact cfMkFillHExprLoop_getD HExpr.dummy n _ (fun j => array_getD_of_ge _ (by simp) HExpr.dummy) i

theorem cfMkFillHExprA_size {md : Mode} (n : Nat) : (cfMkFillHExprA (md := md) n).size = n := by
  unfold cfMkFillHExprA; rw [cfMkFillHExprLoop_size]; simp

theorem cfMkFillHExprA_getD {md : Mode} (n i : Nat) :
    (cfMkFillHExprA (md := md) n).getD i HExpr.dummy = HExpr.dummy := by
  unfold cfMkFillHExprA
  exact cfMkFillHExprLoop_getD HExpr.dummy n _ (fun j => array_getD_of_ge _ (by simp) HExpr.dummy) i

theorem cfMkFillHExprB_size {md : Mode} (n : Nat) : (cfMkFillHExprB (md := md) n).size = n := by
  unfold cfMkFillHExprB; rw [cfMkFillHExprLoop_size]; simp

theorem cfMkFillHExprB_getD {md : Mode} (n i : Nat) :
    (cfMkFillHExprB (md := md) n).getD i HExpr.dummy = HExpr.dummy := by
  unfold cfMkFillHExprB
  exact cfMkFillHExprLoop_getD HExpr.dummy n _ (fun j => array_getD_of_ge _ (by simp) HExpr.dummy) i

theorem cfMkFillLevel_size (n : Nat) : (cfMkFillLevel n).size = n := by
  unfold cfMkFillLevel; rw [cfMkFillLevelLoop_size]; simp

theorem cfMkFillKey_size {md : Mode} (n : Nat) : (cfMkFillKey (md := md) n).size = n := by
  unfold cfMkFillKey; rw [cfMkFillKeyLoop_size]; simp

theorem cfMkFillLevelList_size (n : Nat) : (cfMkFillLevelList n).size = n := by
  unfold cfMkFillLevelList; rw [cfMkFillLevelListLoop_size]; simp

/-! ### 4.1 `ExprCache` soundness (covers `whnfCoreC`, `whnfCoreCheapC`, `whnfC`, `inferC`, `inferIOC`) -/

/-- Slotwise soundness invariant for any growing open-addressed `ExprCache md`. -/
def ExprCache.Sound {md : Mode} (P : HExpr md → HExpr md → Prop) (c : ExprCache md) : Prop :=
  c.hashes.size = c.keys.size ∧
  c.keys.size = c.vals.size ∧
  ∀ i, c.hashes.getD i (0 : UInt32) ≠ (0 : UInt32) →
    (c.keys.getD i HExpr.dummy).Wf ∧
    (c.vals.getD i HExpr.dummy).Wf ∧
    P (c.keys.getD i HExpr.dummy) (c.vals.getD i HExpr.dummy)

theorem ExprCache.empty_sound {md : Mode} (P : HExpr md → HExpr md → Prop) (cap : Nat) :
    (ExprCache.empty cap).Sound P := by
  unfold ExprCache.empty ExprCache.Sound
  dsimp only
  refine ⟨by rw [cfMkFillU32B_size, cfMkFillHExprA_size],
          by rw [cfMkFillHExprA_size, cfMkFillHExprB_size],
          fun i hne => absurd (cfMkFillU32B_getD _ (0 : UInt32) i) hne⟩

theorem ExprCache.maybeReset_sound {md : Mode} {P : HExpr md → HExpr md → Prop}
    (limit : UInt32) {c : ExprCache md} (hc : c.Sound P) : (c.maybeReset limit).Sound P := by
  rcases c with ⟨hs, ks, vs, m, lv⟩
  unfold ExprCache.maybeReset
  dsimp only
  split
  · exact ExprCache.empty_sound P _
  · exact hc

theorem ExprCache.Sound.mono {md : Mode} {P Q : HExpr md → HExpr md → Prop} {c : ExprCache md}
    (himp : ∀ k v, k.Wf → v.Wf → P k v → Q k v) (hc : c.Sound P) : c.Sound Q :=
  ⟨hc.1, hc.2.1, fun i hne =>
    let ⟨hk, hv, hp⟩ := hc.2.2 i hne
    ⟨hk, hv, himp _ _ hk hv hp⟩⟩

private theorem ExprCache.probeGetLoop_sound {md : Mode} {P : HExpr md → HExpr md → Prop}
    {c : ExprCache md} (hc : c.Sound P) {e v : HExpr md} (he : e.Wf) :
    ∀ (fuel : Nat) (slot : UInt32),
      ExprCache.probeGetLoop c.hashes c.keys c.vals c.mask
        (hNonZeroHash32 (e.hash ||| (0 : UInt64))) e fuel slot = some v →
      v.Wf ∧ P e v
  | 0, _, h => nomatch h
  | fuel + 1, slot, h => by
    unfold ExprCache.probeGetLoop at h
    dsimp only at h
    by_cases h0 : (c.hashes.getD slot.toNat (0 : UInt32) == (0 : UInt32)) = true
    · rw [ite_eq_left h0] at h; exact nomatch h
    · rw [ite_eq_right h0] at h
      by_cases hcond : (c.hashes.getD slot.toNat (0 : UInt32) ==
            hNonZeroHash32 (e.hash ||| (0 : UInt64)) &&
          hexprEqFO (c.keys.getD slot.toNat HExpr.dummy) e) = true
      · rw [ite_eq_left hcond] at h
        obtain rfl := Option.some.inj h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hne : c.hashes.getD slot.toNat (0 : UInt32) ≠ (0 : UInt32) := by
          rw [hcond.1]; exact hNonZeroHash32_ne_zero _
        obtain ⟨hk, hv, hp⟩ := hc.2.2 slot.toNat hne
        have heq : c.keys.getD slot.toNat HExpr.dummy = e := hk.eq_of_hexprEqFO he hcond.2
        rw [heq] at hp
        exact ⟨hv, hp⟩
      · rw [ite_eq_right hcond] at h
        exact ExprCache.probeGetLoop_sound hc he fuel _ h

theorem ExprCache.get?_sound {md : Mode} {P : HExpr md → HExpr md → Prop} {c : ExprCache md}
    (hc : c.Sound P) {e v : HExpr md} (he : e.Wf) (hget : c.get? e = some v) :
    v.Wf ∧ P e v := by
  unfold ExprCache.get? at hget
  exact ExprCache.probeGetLoop_sound hc he 16 _ hget

private theorem ExprCache.setAt_sound {md : Mode} {P : HExpr md → HExpr md → Prop}
    {hs : Array UInt32} {ks vs : Array (HExpr md)} {m lv' h : UInt32} {k v : HExpr md}
    (hsz1 : hs.size = ks.size) (hsz2 : ks.size = vs.size)
    (hall : ∀ i, hs.getD i (0 : UInt32) ≠ (0 : UInt32) →
      (ks.getD i HExpr.dummy).Wf ∧ (vs.getD i HExpr.dummy).Wf ∧
      P (ks.getD i HExpr.dummy) (vs.getD i HExpr.dummy))
    (hk : k.Wf) (hv : v.Wf) (hp : P k v) (idx : Nat) :
    (ExprCache.mk (hs.setIfInBounds idx (h ||| (0 : UInt32))) (ks.setIfInBounds idx k)
      (vs.setIfInBounds idx v) m lv').Sound P := by
  unfold ExprCache.Sound
  dsimp only
  refine ⟨by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz1,
          by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz2,
          fun i hne => ?_⟩
  by_cases hlt : idx < hs.size
  · by_cases hi : i = idx
    · subst hi
      rw [array_getD_setIfInBounds_eq ks (hsz1 ▸ hlt),
          array_getD_setIfInBounds_eq vs (hsz2 ▸ hsz1 ▸ hlt)]
      exact ⟨hk, hv, hp⟩
    · rw [array_getD_setIfInBounds_ne hs hi] at hne
      rw [array_getD_setIfInBounds_ne ks hi, array_getD_setIfInBounds_ne vs hi]
      exact hall i hne
  · have hge : hs.size ≤ idx := Nat.le_of_not_lt hlt
    rw [array_getD_setIfInBounds_of_ge hs hge] at hne
    rw [array_getD_setIfInBounds_of_ge ks (hsz1 ▸ hge),
        array_getD_setIfInBounds_of_ge vs (hsz2 ▸ hsz1 ▸ hge)]
    exact hall i hne

private theorem ExprCache.rehashPut_sound {md : Mode} {P : HExpr md → HExpr md → Prop}
    {dst : ExprCache md} (hdst : dst.Sound P) (h : UInt32) {k v : HExpr md}
    (hk : k.Wf) (hv : v.Wf) (hp : P k v) :
    (ExprCache.rehashPut dst h k v).Sound P := by
  rcases dst with ⟨hs, ks, vs, m, lv⟩
  obtain ⟨hsz1, hsz2, hall⟩ := hdst
  unfold ExprCache.rehashPut
  dsimp only at hsz1 hsz2 hall ⊢
  exact ExprCache.setAt_sound hsz1 hsz2 hall hk hv hp _

private theorem ExprCache.rehashLoop_sound {md : Mode} {P : HExpr md → HExpr md → Prop}
    (oldHs : Array UInt32) (oldKs oldVs : Array (HExpr md))
    (hold : ∀ j, oldHs.getD j (0 : UInt32) ≠ (0 : UInt32) →
      (oldKs.getD j HExpr.dummy).Wf ∧ (oldVs.getD j HExpr.dummy).Wf ∧
      P (oldKs.getD j HExpr.dummy) (oldVs.getD j HExpr.dummy)) :
    ∀ fuel i {dst : ExprCache md}, dst.Sound P →
      (ExprCache.rehashLoop oldHs oldKs oldVs fuel i dst).Sound P
  | 0, _, _, hdst => hdst
  | fuel + 1, i, dst, hdst => by
    unfold ExprCache.rehashLoop
    dsimp only
    by_cases h0 : (oldHs.getD i (0 : UInt32) == (0 : UInt32)) = true
    · rw [ite_eq_left h0]
      exact ExprCache.rehashLoop_sound oldHs oldKs oldVs hold fuel (i + 1) hdst
    · rw [ite_eq_right h0]
      have hne : oldHs.getD i (0 : UInt32) ≠ (0 : UInt32) := fun h => h0 (beq_iff_eq.mpr h)
      obtain ⟨hk, hv, hp⟩ := hold i hne
      exact ExprCache.rehashLoop_sound oldHs oldKs oldVs hold fuel (i + 1)
        (ExprCache.rehashPut_sound hdst _ hk hv hp)

private theorem ExprCache.growAndPut_sound {md : Mode} {P : HExpr md → HExpr md → Prop}
    (hs : Array UInt32) (ks vs : Array (HExpr md)) (newCap : Nat) (h : UInt32)
    {e v : HExpr md}
    (hold : ∀ j, hs.getD j (0 : UInt32) ≠ (0 : UInt32) →
      (ks.getD j HExpr.dummy).Wf ∧ (vs.getD j HExpr.dummy).Wf ∧
      P (ks.getD j HExpr.dummy) (vs.getD j HExpr.dummy))
    (he : e.Wf) (hv : v.Wf) (hp : P e v) :
    (ExprCache.growAndPut hs ks vs newCap h e v).Sound P := by
  unfold ExprCache.growAndPut
  exact ExprCache.rehashPut_sound
    (ExprCache.rehashLoop_sound hs ks vs hold hs.size 0 (ExprCache.empty_sound P newCap))
    h he hv hp

theorem ExprCache.set_sound {md : Mode} {P : HExpr md → HExpr md → Prop} {c : ExprCache md}
    (hc : c.Sound P) {e v : HExpr md} (he : e.Wf) (hv : v.Wf) (hp : P e v) :
    (c.set e v).Sound P := by
  rcases c with ⟨hs, ks, vs, m, lv⟩
  obtain ⟨hsz1, hsz2, hall⟩ := hc
  unfold ExprCache.set
  dsimp only at hsz1 hsz2 hall ⊢
  by_cases hgrow : (Nat.ble (m.toNat + 1) (lv.toNat * 2) && Nat.blt (m.toNat + 1) 131072) = true
  · rw [ite_eq_left hgrow]
    exact ExprCache.growAndPut_sound hs ks vs _ _ hall he hv hp
  · rw [ite_eq_right hgrow]
    exact ExprCache.setAt_sound hsz1 hsz2 hall he hv hp _

/-! ### 4.2 `AnnotCache` soundness -/

/-- Slotwise soundness for `AnnotCache md`: every occupied slot stores a well-formed
annotation at `fvarBoundDeep k.toExpr`, has `v.toExpr.constsResolve env = true`, and satisfies
`changed = false → val = key`. -/
def AnnotCache.Sound {md : Mode} (env : Env md) (c : AnnotCache md) : Prop :=
  c.hashes.size = c.keys.size ∧
  c.keys.size = c.vals.size ∧
  c.vals.size = c.flags.size ∧
  ∀ i, c.hashes.getD i (0 : UInt32) ≠ (0 : UInt32) →
    let k := c.keys.getD i HExpr.dummy
    let v := c.vals.getD i HExpr.dummy
    let ch := c.flags.getD i (0 : UInt8) != (0 : UInt8)
    k.Wf ∧ v.Wf ∧
    Rules.Annot (fvarBoundDeep k.toExpr) k.toExpr v.toExpr ∧
    fvarBoundDeep v.toExpr ≤ fvarBoundDeep k.toExpr ∧
    v.toExpr.constsResolve env = true ∧
    (ch = false → v = k)

theorem AnnotCache.empty_sound {md : Mode} (env : Env md) (cap : Nat) :
    (AnnotCache.empty cap).Sound env := by
  unfold AnnotCache.empty AnnotCache.Sound
  dsimp only
  refine ⟨by rw [cfMkFillU32B_size, cfMkFillHExprA_size],
          by rw [cfMkFillHExprA_size, cfMkFillHExprB_size],
          by rw [cfMkFillHExprB_size, cfMkFillU8_size],
          fun i hne => absurd (cfMkFillU32B_getD _ (0 : UInt32) i) hne⟩

theorem AnnotCache.maybeReset_sound {md : Mode} {env : Env md}
    (limit : UInt32) {c : AnnotCache md} (hc : c.Sound env) : (c.maybeReset limit).Sound env := by
  rcases c with ⟨hs, ks, vs, fs, m, lv⟩
  unfold AnnotCache.maybeReset
  dsimp only
  split
  · exact AnnotCache.empty_sound env _
  · exact hc

private theorem expr_constsResolve_mono {md : Mode} {env env' : Env md} (hext : EnvExt env env')
    {e : Expr md} (h : e.constsResolve env = true) : e.constsResolve env' = true := by
  have his : ∀ k, (env.find? k).isSome = true → (env'.find? k).isSome = true := by
    intro k hk
    cases hf : env.find? k with
    | none => rw [hf] at hk; exact nomatch hk
    | some ci => rw [hext.find hf]; rfl
  induction e with
  | bvar _ | sort _ => rfl
  | lit l =>
    cases l with
    | natVal _ =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact ⟨⟨his _ h.1.1, his _ h.1.2⟩, his _ h.2⟩
    | strVal _ =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨his _ h.1.1.1.1.1.1.1.1.1, his _ h.1.1.1.1.1.1.1.1.2⟩,
        his _ h.1.1.1.1.1.1.1.2⟩, his _ h.1.1.1.1.1.1.2⟩, his _ h.1.1.1.1.1.2⟩,
        his _ h.1.1.1.1.2⟩, his _ h.1.1.1.2⟩, his _ h.1.1.2⟩, his _ h.1.2⟩, his _ h.2⟩
  | fvar _ ty ih => exact ih h
  | const n _ => exact his n h
  | app f a ihf iha =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | lam ty b _ iht ihb =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | forallE ty b _ iht ihb =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b _ iht ihv ihb =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s _ e ihe =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨his s h.1, ihe h.2⟩

theorem AnnotCache.Sound.mono {md : Mode} {env env' : Env md} {c : AnnotCache md}
    (hcr : ∀ {e : Expr md}, e.constsResolve env = true → e.constsResolve env' = true)
    (hc : c.Sound env) : c.Sound env' := by
  refine ⟨hc.1, hc.2.1, hc.2.2.1, fun i hne => ?_⟩
  obtain ⟨hk, hv, han, hfv, hcr0, hch⟩ := hc.2.2.2 i hne
  exact ⟨hk, hv, han, hfv, hcr hcr0, hch⟩

theorem AnnotCache.Sound.weaken {md : Mode} {env env' : Env md} {c : AnnotCache md}
    (hext : EnvExt env env') (hc : c.Sound env) : c.Sound env' :=
  hc.mono (fun h => expr_constsResolve_mono hext h)

private theorem AnnotCache.probeGetHitLoop_sound {md : Mode} {env : Env md} {c : AnnotCache md}
    (hc : c.Sound env) {e v : HExpr md} {ch : Bool} (he : e.Wf) :
    ∀ (fuel : Nat) (slot : UInt32),
      AnnotCache.probeGetHitLoop c.hashes c.keys c.vals c.flags c.mask
        (hNonZeroHash32 (e.hash ||| (0 : UInt64))) e fuel slot = .hit v ch →
      v.Wf ∧
      Rules.Annot (fvarBoundDeep e.toExpr) e.toExpr v.toExpr ∧
      fvarBoundDeep v.toExpr ≤ fvarBoundDeep e.toExpr ∧
      v.toExpr.constsResolve env = true ∧
      (ch = false → v = e)
  | 0, _, h => nomatch h
  | fuel + 1, slot, h => by
    unfold AnnotCache.probeGetHitLoop at h
    dsimp only at h
    by_cases h0 : (c.hashes.getD slot.toNat (0 : UInt32) == (0 : UInt32)) = true
    · rw [ite_eq_left h0] at h; exact nomatch h
    · rw [ite_eq_right h0] at h
      by_cases hcond : (c.hashes.getD slot.toNat (0 : UInt32) ==
            hNonZeroHash32 (e.hash ||| (0 : UInt64)) &&
          hexprEqFO (c.keys.getD slot.toNat HExpr.dummy) e) = true
      · rw [ite_eq_left hcond] at h
        obtain ⟨rfl, rfl⟩ := HSubstHit.hit.inj h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hne : c.hashes.getD slot.toNat (0 : UInt32) ≠ (0 : UInt32) := by
          rw [hcond.1]; exact hNonZeroHash32_ne_zero _
        obtain ⟨hk, hv, han, hfv, hcr, hch⟩ := hc.2.2.2 slot.toNat hne
        have heq : c.keys.getD slot.toNat HExpr.dummy = e := hk.eq_of_hexprEqFO he hcond.2
        rw [heq] at han hfv hch
        exact ⟨hv, han, hfv, hcr, hch⟩
      · rw [ite_eq_right hcond] at h
        exact AnnotCache.probeGetHitLoop_sound hc he fuel _ h

theorem AnnotCache.getHit_sound {md : Mode} {env : Env md} {c : AnnotCache md}
    (hc : c.Sound env) {e v : HExpr md} {ch : Bool} (he : e.Wf)
    (hget : c.getHit e = .hit v ch) :
    v.Wf ∧
    Rules.Annot (fvarBoundDeep e.toExpr) e.toExpr v.toExpr ∧
    fvarBoundDeep v.toExpr ≤ fvarBoundDeep e.toExpr ∧
    v.toExpr.constsResolve env = true ∧
    (ch = false → v = e) := by
  unfold AnnotCache.getHit at hget
  exact AnnotCache.probeGetHitLoop_sound hc he 16 _ hget

private theorem AnnotCache.setAt_sound {md : Mode} {env : Env md}
    {hs : Array UInt32} {ks vs : Array (HExpr md)} {fs : Array UInt8}
    {m lv' h : UInt32} {k v : HExpr md} {fl : UInt8}
    (hsz1 : hs.size = ks.size) (hsz2 : ks.size = vs.size) (hsz3 : vs.size = fs.size)
    (hall : ∀ i, hs.getD i (0 : UInt32) ≠ (0 : UInt32) →
      let k := ks.getD i HExpr.dummy
      let v := vs.getD i HExpr.dummy
      let ch := fs.getD i (0 : UInt8) != (0 : UInt8)
      k.Wf ∧ v.Wf ∧
      Rules.Annot (fvarBoundDeep k.toExpr) k.toExpr v.toExpr ∧
      fvarBoundDeep v.toExpr ≤ fvarBoundDeep k.toExpr ∧
      v.toExpr.constsResolve env = true ∧
      (ch = false → v = k))
    (hk : k.Wf) (hv : v.Wf)
    (han : Rules.Annot (fvarBoundDeep k.toExpr) k.toExpr v.toExpr)
    (hfv : fvarBoundDeep v.toExpr ≤ fvarBoundDeep k.toExpr)
    (hcr : v.toExpr.constsResolve env = true)
    (hch : (fl != (0 : UInt8)) = false → v = k) (idx : Nat) :
    (AnnotCache.mk (hs.setIfInBounds idx (h ||| (0 : UInt32))) (ks.setIfInBounds idx k)
      (vs.setIfInBounds idx v) (fs.setIfInBounds idx fl) m lv').Sound env := by
  unfold AnnotCache.Sound
  dsimp only
  refine ⟨by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz1,
          by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz2,
          by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz3,
          fun i hne => ?_⟩
  by_cases hlt : idx < hs.size
  · by_cases hi : i = idx
    · subst hi
      rw [array_getD_setIfInBounds_eq ks (hsz1 ▸ hlt),
          array_getD_setIfInBounds_eq vs (hsz2 ▸ hsz1 ▸ hlt),
          array_getD_setIfInBounds_eq fs (hsz3 ▸ hsz2 ▸ hsz1 ▸ hlt)]
      exact ⟨hk, hv, han, hfv, hcr, hch⟩
    · rw [array_getD_setIfInBounds_ne hs hi] at hne
      rw [array_getD_setIfInBounds_ne ks hi, array_getD_setIfInBounds_ne vs hi,
          array_getD_setIfInBounds_ne fs hi]
      exact hall i hne
  · have hge : hs.size ≤ idx := Nat.le_of_not_lt hlt
    rw [array_getD_setIfInBounds_of_ge hs hge] at hne
    rw [array_getD_setIfInBounds_of_ge ks (hsz1 ▸ hge),
        array_getD_setIfInBounds_of_ge vs (hsz2 ▸ hsz1 ▸ hge),
        array_getD_setIfInBounds_of_ge fs (hsz3 ▸ hsz2 ▸ hsz1 ▸ hge)]
    exact hall i hne

private theorem AnnotCache.rehashPut_sound {md : Mode} {env : Env md}
    {dst : AnnotCache md} (hdst : dst.Sound env) (h : UInt32) {k v : HExpr md} {fl : UInt8}
    (hk : k.Wf) (hv : v.Wf)
    (han : Rules.Annot (fvarBoundDeep k.toExpr) k.toExpr v.toExpr)
    (hfv : fvarBoundDeep v.toExpr ≤ fvarBoundDeep k.toExpr)
    (hcr : v.toExpr.constsResolve env = true)
    (hch : (fl != (0 : UInt8)) = false → v = k) :
    (AnnotCache.rehashPut dst h k v fl).Sound env := by
  rcases dst with ⟨hs, ks, vs, fs, m, lv⟩
  obtain ⟨hsz1, hsz2, hsz3, hall⟩ := hdst
  unfold AnnotCache.rehashPut
  dsimp only at hsz1 hsz2 hsz3 hall ⊢
  exact AnnotCache.setAt_sound hsz1 hsz2 hsz3 hall hk hv han hfv hcr hch _

private theorem AnnotCache.rehashLoop_sound {md : Mode} {env : Env md}
    (oldHs : Array UInt32) (oldKs oldVs : Array (HExpr md)) (oldFs : Array UInt8)
    (hold : ∀ j, oldHs.getD j (0 : UInt32) ≠ (0 : UInt32) →
      let k := oldKs.getD j HExpr.dummy
      let v := oldVs.getD j HExpr.dummy
      let ch := oldFs.getD j (0 : UInt8) != (0 : UInt8)
      k.Wf ∧ v.Wf ∧
      Rules.Annot (fvarBoundDeep k.toExpr) k.toExpr v.toExpr ∧
      fvarBoundDeep v.toExpr ≤ fvarBoundDeep k.toExpr ∧
      v.toExpr.constsResolve env = true ∧
      (ch = false → v = k)) :
    ∀ fuel i {dst : AnnotCache md}, dst.Sound env →
      (AnnotCache.rehashLoop oldHs oldKs oldVs oldFs fuel i dst).Sound env
  | 0, _, _, hdst => hdst
  | fuel + 1, i, dst, hdst => by
    unfold AnnotCache.rehashLoop
    dsimp only
    by_cases h0 : (oldHs.getD i (0 : UInt32) == (0 : UInt32)) = true
    · rw [ite_eq_left h0]
      exact AnnotCache.rehashLoop_sound oldHs oldKs oldVs oldFs hold fuel (i + 1) hdst
    · rw [ite_eq_right h0]
      have hne : oldHs.getD i (0 : UInt32) ≠ (0 : UInt32) := fun h => h0 (beq_iff_eq.mpr h)
      obtain ⟨hk, hv, han, hfv, hcr, hch⟩ := hold i hne
      exact AnnotCache.rehashLoop_sound oldHs oldKs oldVs oldFs hold fuel (i + 1)
        (AnnotCache.rehashPut_sound hdst _ hk hv han hfv hcr hch)

private theorem AnnotCache.growAndPut_sound {md : Mode} {env : Env md}
    (hs : Array UInt32) (ks vs : Array (HExpr md)) (fs : Array UInt8) (newCap : Nat) (h : UInt32)
    {e v : HExpr md} {fl : UInt8}
    (hold : ∀ j, hs.getD j (0 : UInt32) ≠ (0 : UInt32) →
      let k := ks.getD j HExpr.dummy
      let w := vs.getD j HExpr.dummy
      let ch := fs.getD j (0 : UInt8) != (0 : UInt8)
      k.Wf ∧ w.Wf ∧
      Rules.Annot (fvarBoundDeep k.toExpr) k.toExpr w.toExpr ∧
      fvarBoundDeep w.toExpr ≤ fvarBoundDeep k.toExpr ∧
      w.toExpr.constsResolve env = true ∧
      (ch = false → w = k))
    (he : e.Wf) (hv : v.Wf)
    (han : Rules.Annot (fvarBoundDeep e.toExpr) e.toExpr v.toExpr)
    (hfv : fvarBoundDeep v.toExpr ≤ fvarBoundDeep e.toExpr)
    (hcr : v.toExpr.constsResolve env = true)
    (hch : (fl != (0 : UInt8)) = false → v = e) :
    (AnnotCache.growAndPut hs ks vs fs newCap h e v fl).Sound env := by
  unfold AnnotCache.growAndPut
  exact AnnotCache.rehashPut_sound
    (AnnotCache.rehashLoop_sound hs ks vs fs hold hs.size 0 (AnnotCache.empty_sound env newCap))
    h he hv han hfv hcr hch

theorem AnnotCache.set_sound {md : Mode} {env : Env md} {c : AnnotCache md}
    (hc : c.Sound env) {e v : HExpr md} {ch : Bool}
    (he : e.Wf) (hv : v.Wf)
    (han : Rules.Annot (fvarBoundDeep e.toExpr) e.toExpr v.toExpr)
    (hfv : fvarBoundDeep v.toExpr ≤ fvarBoundDeep e.toExpr)
    (hcr : v.toExpr.constsResolve env = true)
    (hch : ch = false → v = e) :
    (c.set e v ch).Sound env := by
  have hflOk : (((if ch then (1 : UInt8) else (0 : UInt8)) != (0 : UInt8)) = false) → v = e := by
    intro hfl
    apply hch
    cases ch with
    | false => rfl
    | true => simp at hfl
  rcases c with ⟨hs, ks, vs, fs, m, lv⟩
  obtain ⟨hsz1, hsz2, hsz3, hall⟩ := hc
  unfold AnnotCache.set
  dsimp only at hsz1 hsz2 hsz3 hall ⊢
  by_cases hgrow : (Nat.ble (m.toNat + 1) (lv.toNat * 2) && Nat.blt (m.toNat + 1) 65536) = true
  · rw [ite_eq_left hgrow]
    exact AnnotCache.growAndPut_sound hs ks vs fs _ _ hall he hv han hfv hcr hflOk
  · rw [ite_eq_right hgrow]
    exact AnnotCache.setAt_sound hsz1 hsz2 hsz3 hall he hv han hfv hcr hflOk _

/-! ### 4.3 `DefEqCache`, `LvlEquivCache`, `ConstInstCache`, `RuleBodyCache` soundness -/

/-- Slotwise soundness for symmetric `DefEqCache md`: every `true` (`2`) slot certifies
`Rules.DefEq env (max (fvarBoundDeep ka) (fvarBoundDeep kb)) ka.toExpr kb.toExpr`. -/
def DefEqCache.Sound {md : Mode} (env : Env md) (c : DefEqCache md) : Prop :=
  c.hashes.size = c.keysA.size ∧
  c.keysA.size = c.keysB.size ∧
  c.keysB.size = c.vals.size ∧
  ∀ i, c.hashes.getD i (0 : UInt32) ≠ (0 : UInt32) →
    c.vals.getD i (0 : UInt8) = (2 : UInt8) →
    let ka := c.keysA.getD i HExpr.dummy
    let kb := c.keysB.getD i HExpr.dummy
    ka.Wf ∧ kb.Wf ∧
    Rules.DefEq env (max (fvarBoundDeep ka.toExpr) (fvarBoundDeep kb.toExpr)) ka.toExpr kb.toExpr

theorem DefEqCache.empty_sound {md : Mode} (env : Env md) (cap : Nat) :
    (DefEqCache.empty cap).Sound env := by
  unfold DefEqCache.empty DefEqCache.Sound
  dsimp only
  refine ⟨by rw [cfMkFillU32B_size, cfMkFillHExprA_size],
          by rw [cfMkFillHExprA_size, cfMkFillHExprB_size],
          by rw [cfMkFillHExprB_size, cfMkFillU8_size],
          fun i hne _ => absurd (cfMkFillU32B_getD _ (0 : UInt32) i) hne⟩

theorem DefEqCache.maybeReset_sound {md : Mode} {env : Env md}
    (limit : UInt32) {c : DefEqCache md} (hc : c.Sound env) : (c.maybeReset limit).Sound env := by
  rcases c with ⟨hs, ka, kb, vs, m, lv⟩
  unfold DefEqCache.maybeReset
  dsimp only
  split
  · exact DefEqCache.empty_sound env _
  · exact hc

theorem DefEqCache.Sound.mono {md : Mode} {env env' : Env md} {c : DefEqCache md}
    (hde : ∀ {d : Nat} {a b : Expr md}, Rules.DefEq env d a b → Rules.DefEq env' d a b)
    (hc : c.Sound env) : c.Sound env' := by
  refine ⟨hc.1, hc.2.1, hc.2.2.1, fun i hne hv => ?_⟩
  obtain ⟨ha, hb, hde0⟩ := hc.2.2.2 i hne hv
  exact ⟨ha, hb, hde hde0⟩

theorem DefEqCache.Sound.weaken {md : Mode} {env env' : Env md} {c : DefEqCache md}
    (hext : EnvExt env env') (hc : c.Sound env) : c.Sound env' :=
  hc.mono (fun h => Rules.DefEq.weaken hext h)

private theorem DefEqCache.probeGetLoop_sound {md : Mode} {env : Env md} {c : DefEqCache md}
    (hc : c.Sound env) {qa qb : HExpr md} {h64 : UInt64} (hqa : qa.Wf) (hqb : qb.Wf) :
    ∀ (fuel : Nat) (slot : UInt32),
      DefEqCache.probeGetLoop c.hashes c.keysA c.keysB c.vals c.mask
        (hNonZeroHash32 h64) qa qb fuel slot = (2 : UInt8) →
      Rules.DefEq env (max (fvarBoundDeep qa.toExpr) (fvarBoundDeep qb.toExpr)) qa.toExpr qb.toExpr
  | 0, _, h => nomatch h
  | fuel + 1, slot, h => by
    unfold DefEqCache.probeGetLoop at h
    dsimp only at h
    by_cases h0 : (c.hashes.getD slot.toNat (0 : UInt32) == (0 : UInt32)) = true
    · rw [ite_eq_left h0] at h; exact nomatch h
    · rw [ite_eq_right h0] at h
      by_cases hcond : (c.hashes.getD slot.toNat (0 : UInt32) == hNonZeroHash32 h64 &&
          hexprEqFO (c.keysA.getD slot.toNat HExpr.dummy) qa &&
          hexprEqFO (c.keysB.getD slot.toNat HExpr.dummy) qb) = true
      · rw [ite_eq_left hcond] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hne : c.hashes.getD slot.toNat (0 : UInt32) ≠ (0 : UInt32) := by
          rw [hcond.1.1]; exact hNonZeroHash32_ne_zero _
        obtain ⟨hka, hkb, hde⟩ := hc.2.2.2 slot.toNat hne h
        have heqa : c.keysA.getD slot.toNat HExpr.dummy = qa := hka.eq_of_hexprEqFO hqa hcond.1.2
        have heqb : c.keysB.getD slot.toNat HExpr.dummy = qb := hkb.eq_of_hexprEqFO hqb hcond.2
        rw [heqa, heqb] at hde
        exact hde
      · rw [ite_eq_right hcond] at h
        exact DefEqCache.probeGetLoop_sound hc hqa hqb fuel _ h

theorem DefEqCache.getRaw_sound {md : Mode} {env : Env md} {c : DefEqCache md}
    (hc : c.Sound env) {a b : HExpr md} (ha : a.Wf) (hb : b.Wf)
    (hget : c.getRaw a b = (2 : UInt8)) :
    Rules.DefEq env (max (fvarBoundDeep a.toExpr) (fvarBoundDeep b.toExpr)) a.toExpr b.toExpr := by
  unfold DefEqCache.getRaw at hget
  dsimp only at hget
  cases hsw : u32LtFO (hNonZeroHash32 (b.hash ||| (0 : UInt64)))
      (hNonZeroHash32 (a.hash ||| (0 : UInt64))) with
  | false =>
    simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hget
    exact DefEqCache.probeGetLoop_sound hc ha hb 16 _ hget
  | true =>
    simp only [hsw, ↓reduceIte] at hget
    have hq := DefEqCache.probeGetLoop_sound hc hb ha 16 _ hget
    rw [Nat.max_comm] at hq
    exact hq.symm

private theorem DefEqCache.setAt_sound {md : Mode} {env : Env md}
    {hs : Array UInt32} {ka kb : Array (HExpr md)} {vs : Array UInt8}
    {m lv' h : UInt32} {qa qb : HExpr md} {v : UInt8}
    (hsz1 : hs.size = ka.size) (hsz2 : ka.size = kb.size) (hsz3 : kb.size = vs.size)
    (hall : ∀ i, hs.getD i (0 : UInt32) ≠ (0 : UInt32) →
      vs.getD i (0 : UInt8) = (2 : UInt8) →
      let ka := ka.getD i HExpr.dummy
      let kb := kb.getD i HExpr.dummy
      ka.Wf ∧ kb.Wf ∧
      Rules.DefEq env (max (fvarBoundDeep ka.toExpr) (fvarBoundDeep kb.toExpr)) ka.toExpr kb.toExpr)
    (hv : v = (2 : UInt8) → qa.Wf ∧ qb.Wf ∧
      Rules.DefEq env (max (fvarBoundDeep qa.toExpr) (fvarBoundDeep qb.toExpr)) qa.toExpr qb.toExpr)
    (idx : Nat) :
    (DefEqCache.mk (hs.setIfInBounds idx (h ||| (0 : UInt32))) (ka.setIfInBounds idx qa)
      (kb.setIfInBounds idx qb) (vs.setIfInBounds idx v) m lv').Sound env := by
  unfold DefEqCache.Sound
  dsimp only
  refine ⟨by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz1,
          by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz2,
          by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz3,
          fun i hne hvi => ?_⟩
  by_cases hlt : idx < hs.size
  · by_cases hi : i = idx
    · subst hi
      rw [array_getD_setIfInBounds_eq ka (hsz1 ▸ hlt),
          array_getD_setIfInBounds_eq kb (hsz2 ▸ hsz1 ▸ hlt)]
      rw [array_getD_setIfInBounds_eq vs (hsz3 ▸ hsz2 ▸ hsz1 ▸ hlt)] at hvi
      exact hv hvi
    · rw [array_getD_setIfInBounds_ne hs hi] at hne
      rw [array_getD_setIfInBounds_ne vs hi] at hvi
      rw [array_getD_setIfInBounds_ne ka hi, array_getD_setIfInBounds_ne kb hi]
      exact hall i hne hvi
  · have hge : hs.size ≤ idx := Nat.le_of_not_lt hlt
    rw [array_getD_setIfInBounds_of_ge hs hge] at hne
    rw [array_getD_setIfInBounds_of_ge vs (hsz3 ▸ hsz2 ▸ hsz1 ▸ hge)] at hvi
    rw [array_getD_setIfInBounds_of_ge ka (hsz1 ▸ hge),
        array_getD_setIfInBounds_of_ge kb (hsz2 ▸ hsz1 ▸ hge)]
    exact hall i hne hvi

private theorem DefEqCache.rehashPut_sound {md : Mode} {env : Env md}
    {dst : DefEqCache md} (hdst : dst.Sound env) (h : UInt32) {qa qb : HExpr md} {v : UInt8}
    (hv : v = (2 : UInt8) → qa.Wf ∧ qb.Wf ∧
      Rules.DefEq env (max (fvarBoundDeep qa.toExpr) (fvarBoundDeep qb.toExpr)) qa.toExpr qb.toExpr) :
    (DefEqCache.rehashPut dst h qa qb v).Sound env := by
  rcases dst with ⟨hs, ka, kb, vs, m, lv⟩
  obtain ⟨hsz1, hsz2, hsz3, hall⟩ := hdst
  unfold DefEqCache.rehashPut
  dsimp only at hsz1 hsz2 hsz3 hall ⊢
  exact DefEqCache.setAt_sound hsz1 hsz2 hsz3 hall hv _

private theorem DefEqCache.rehashLoop_sound {md : Mode} {env : Env md}
    (oldHs : Array UInt32) (oldKa oldKb : Array (HExpr md)) (oldVs : Array UInt8)
    (hold : ∀ j, oldHs.getD j (0 : UInt32) ≠ (0 : UInt32) →
      oldVs.getD j (0 : UInt8) = (2 : UInt8) →
      let ka := oldKa.getD j HExpr.dummy
      let kb := oldKb.getD j HExpr.dummy
      ka.Wf ∧ kb.Wf ∧
      Rules.DefEq env (max (fvarBoundDeep ka.toExpr) (fvarBoundDeep kb.toExpr)) ka.toExpr kb.toExpr) :
    ∀ fuel i {dst : DefEqCache md}, dst.Sound env →
      (DefEqCache.rehashLoop oldHs oldKa oldKb oldVs fuel i dst).Sound env
  | 0, _, _, hdst => hdst
  | fuel + 1, i, dst, hdst => by
    unfold DefEqCache.rehashLoop
    dsimp only
    by_cases h0 : (oldHs.getD i (0 : UInt32) == (0 : UInt32)) = true
    · rw [ite_eq_left h0]
      exact DefEqCache.rehashLoop_sound oldHs oldKa oldKb oldVs hold fuel (i + 1) hdst
    · rw [ite_eq_right h0]
      have hne : oldHs.getD i (0 : UInt32) ≠ (0 : UInt32) := fun h => h0 (beq_iff_eq.mpr h)
      exact DefEqCache.rehashLoop_sound oldHs oldKa oldKb oldVs hold fuel (i + 1)
        (DefEqCache.rehashPut_sound hdst _ (fun h2 => hold i hne h2))

private theorem DefEqCache.growAndPut_sound {md : Mode} {env : Env md}
    (hs : Array UInt32) (ka kb : Array (HExpr md)) (vs : Array UInt8) (newCap : Nat) (h : UInt32)
    {qa qb : HExpr md} {v : UInt8}
    (hold : ∀ j, hs.getD j (0 : UInt32) ≠ (0 : UInt32) →
      vs.getD j (0 : UInt8) = (2 : UInt8) →
      let a0 := ka.getD j HExpr.dummy
      let b0 := kb.getD j HExpr.dummy
      a0.Wf ∧ b0.Wf ∧
      Rules.DefEq env (max (fvarBoundDeep a0.toExpr) (fvarBoundDeep b0.toExpr)) a0.toExpr b0.toExpr)
    (hv : v = (2 : UInt8) → qa.Wf ∧ qb.Wf ∧
      Rules.DefEq env (max (fvarBoundDeep qa.toExpr) (fvarBoundDeep qb.toExpr)) qa.toExpr qb.toExpr) :
    (DefEqCache.growAndPut hs ka kb vs newCap h qa qb v).Sound env := by
  unfold DefEqCache.growAndPut
  exact DefEqCache.rehashPut_sound
    (DefEqCache.rehashLoop_sound hs ka kb vs hold hs.size 0 (DefEqCache.empty_sound env newCap))
    h hv

theorem DefEqCache.set_sound {md : Mode} {env : Env md} {c : DefEqCache md}
    (hc : c.Sound env) {a b : HExpr md} {res : Bool}
    (ha : a.Wf) (hb : b.Wf)
    (hde : res = true →
      Rules.DefEq env (max (fvarBoundDeep a.toExpr) (fvarBoundDeep b.toExpr)) a.toExpr b.toExpr) :
    (c.set a b res).Sound env := by
  have hvOk : ∀ (swap : Bool),
      (if res then (2 : UInt8) else (1 : UInt8)) = (2 : UInt8) →
      let qa := if swap then b else a
      let qb := if swap then a else b
      qa.Wf ∧ qb.Wf ∧
      Rules.DefEq env (max (fvarBoundDeep qa.toExpr) (fvarBoundDeep qb.toExpr)) qa.toExpr qb.toExpr := by
    intro swap hv2
    have hres : res = true := by
      cases res with
      | true => rfl
      | false => exact nomatch hv2
    have hde' := hde hres
    cases swap with
    | false => exact ⟨ha, hb, hde'⟩
    | true =>
      dsimp only
      rw [Nat.max_comm]
      exact ⟨hb, ha, hde'.symm⟩
  rcases c with ⟨hs, ka, kb, vs, m, lv⟩
  obtain ⟨hsz1, hsz2, hsz3, hall⟩ := hc
  unfold DefEqCache.set
  dsimp only at hsz1 hsz2 hsz3 hall ⊢
  by_cases hgrow : (Nat.ble (m.toNat + 1) (lv.toNat * 2) && Nat.blt (m.toNat + 1) 131072) = true
  · rw [ite_eq_left hgrow]
    exact DefEqCache.growAndPut_sound hs ka kb vs _ _ hall (hvOk _)
  · rw [ite_eq_right hgrow]
    exact DefEqCache.setAt_sound hsz1 hsz2 hsz3 hall (hvOk _) _

/-- Slotwise soundness for `LvlEquivCache`: every `true` (`2`) slot certifies
semantic level equivalence `∀ φ, Level.eval φ u = Level.eval φ v`. -/
def LvlEquivCache.Sound (c : LvlEquivCache) : Prop :=
  c.hashes.size = c.keysA.size ∧
  c.keysA.size = c.keysB.size ∧
  c.keysB.size = c.vals.size ∧
  ∀ i, c.hashes.getD i (0 : UInt32) ≠ (0 : UInt32) →
    c.vals.getD i (0 : UInt8) = (2 : UInt8) →
    ∀ φ : LevelParam → Nat, Level.eval φ (c.keysA.getD i .zero) = Level.eval φ (c.keysB.getD i .zero)

theorem LvlEquivCache.empty_sound (cap : Nat) : (LvlEquivCache.empty cap).Sound := by
  unfold LvlEquivCache.empty LvlEquivCache.Sound
  dsimp only
  refine ⟨by rw [cfMkFillU32_size, cfMkFillLevel_size],
          rfl,
          by rw [cfMkFillLevel_size, cfMkFillU8_size],
          fun i hne _ => absurd (cfMkFillU32_getD _ (0 : UInt32) i) hne⟩

private theorem LvlEquivCache.probeGetLoop_sound {c : LvlEquivCache} (hc : c.Sound) {u v : Level} :
    ∀ (fuel : Nat) (slot : UInt32),
      LvlEquivCache.probeGetLoop c.hashes c.keysA c.keysB c.vals c.mask
        (hNonZeroHash32 (hMixHash (hHashLevel u) (hHashLevel v))) u v fuel slot = (2 : UInt8) →
      ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v
  | 0, _, h => nomatch h
  | fuel + 1, slot, h => by
    unfold LvlEquivCache.probeGetLoop at h
    dsimp only at h
    by_cases h0 : (c.hashes.getD slot.toNat (0 : UInt32) == (0 : UInt32)) = true
    · rw [ite_eq_left h0] at h; exact nomatch h
    · rw [ite_eq_right h0] at h
      by_cases hcond : (c.hashes.getD slot.toNat (0 : UInt32) ==
            hNonZeroHash32 (hMixHash (hHashLevel u) (hHashLevel v)) &&
          levelEqFO (c.keysA.getD slot.toNat .zero) u &&
          levelEqFO (c.keysB.getD slot.toNat .zero) v) = true
      · rw [ite_eq_left hcond] at h
        simp only [Bool.and_eq_true, beq_iff_eq, levelEqFO_eq] at hcond
        have hne : c.hashes.getD slot.toNat (0 : UInt32) ≠ (0 : UInt32) := by
          rw [hcond.1.1]; exact hNonZeroHash32_ne_zero _
        have heq := hc.2.2.2 slot.toNat hne h
        rw [hcond.1.2, hcond.2] at heq
        exact heq
      · rw [ite_eq_right hcond] at h
        exact LvlEquivCache.probeGetLoop_sound hc fuel _ h

theorem LvlEquivCache.getRaw_sound {c : LvlEquivCache} (hc : c.Sound) {u v : Level}
    (hget : c.getRaw u v = (2 : UInt8)) : ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v := by
  unfold LvlEquivCache.getRaw at hget
  exact LvlEquivCache.probeGetLoop_sound hc 16 _ hget

private theorem LvlEquivCache.setAt_sound
    {hs : Array UInt32} {ka kb : Array Level} {vs : Array UInt8}
    {m lv' h : UInt32} {u v : Level} {bv : UInt8}
    (hsz1 : hs.size = ka.size) (hsz2 : ka.size = kb.size) (hsz3 : kb.size = vs.size)
    (hall : ∀ i, hs.getD i (0 : UInt32) ≠ (0 : UInt32) →
      vs.getD i (0 : UInt8) = (2 : UInt8) →
      ∀ φ : LevelParam → Nat, Level.eval φ (ka.getD i .zero) = Level.eval φ (kb.getD i .zero))
    (heq : bv = (2 : UInt8) → ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v)
    (idx : Nat) :
    (LvlEquivCache.mk (hs.setIfInBounds idx (h ||| (0 : UInt32))) (ka.setIfInBounds idx u)
      (kb.setIfInBounds idx v) (vs.setIfInBounds idx bv) m lv').Sound := by
  unfold LvlEquivCache.Sound
  dsimp only
  refine ⟨by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz1,
          by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz2,
          by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz3,
          fun i hne hv => ?_⟩
  by_cases hlt : idx < hs.size
  · by_cases hi : i = idx
    · subst hi
      rw [array_getD_setIfInBounds_eq ka (hsz1 ▸ hlt),
          array_getD_setIfInBounds_eq kb (hsz2 ▸ hsz1 ▸ hlt)]
      rw [array_getD_setIfInBounds_eq vs (hsz3 ▸ hsz2 ▸ hsz1 ▸ hlt)] at hv
      exact heq hv
    · rw [array_getD_setIfInBounds_ne hs hi] at hne
      rw [array_getD_setIfInBounds_ne vs hi] at hv
      rw [array_getD_setIfInBounds_ne ka hi, array_getD_setIfInBounds_ne kb hi]
      exact hall i hne hv
  · have hge : hs.size ≤ idx := Nat.le_of_not_lt hlt
    rw [array_getD_setIfInBounds_of_ge hs hge] at hne
    rw [array_getD_setIfInBounds_of_ge vs (hsz3 ▸ hsz2 ▸ hsz1 ▸ hge)] at hv
    rw [array_getD_setIfInBounds_of_ge ka (hsz1 ▸ hge),
        array_getD_setIfInBounds_of_ge kb (hsz2 ▸ hsz1 ▸ hge)]
    exact hall i hne hv

private theorem LvlEquivCache.rehashPut_sound {dst : LvlEquivCache} (hdst : dst.Sound)
    (h : UInt32) {u v : Level} {bv : UInt8}
    (heq : bv = (2 : UInt8) → ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v) :
    (LvlEquivCache.rehashPut dst h u v bv).Sound := by
  rcases dst with ⟨hs, ka, kb, vs, m, lv⟩
  obtain ⟨hsz1, hsz2, hsz3, hall⟩ := hdst
  unfold LvlEquivCache.rehashPut
  dsimp only at hsz1 hsz2 hsz3 hall ⊢
  exact LvlEquivCache.setAt_sound hsz1 hsz2 hsz3 hall heq _

private theorem LvlEquivCache.rehashLoop_sound (oldHs : Array UInt32) (oldKa oldKb : Array Level)
    (oldVs : Array UInt8)
    (hold : ∀ j, oldHs.getD j (0 : UInt32) ≠ (0 : UInt32) →
      oldVs.getD j (0 : UInt8) = (2 : UInt8) →
      ∀ φ : LevelParam → Nat, Level.eval φ (oldKa.getD j .zero) = Level.eval φ (oldKb.getD j .zero)) :
    ∀ fuel i {dst : LvlEquivCache}, dst.Sound →
      (LvlEquivCache.rehashLoop oldHs oldKa oldKb oldVs fuel i dst).Sound
  | 0, _, _, hdst => hdst
  | fuel + 1, i, dst, hdst => by
    unfold LvlEquivCache.rehashLoop
    dsimp only
    by_cases h0 : (oldHs.getD i (0 : UInt32) == (0 : UInt32)) = true
    · rw [ite_eq_left h0]
      exact LvlEquivCache.rehashLoop_sound oldHs oldKa oldKb oldVs hold fuel (i + 1) hdst
    · rw [ite_eq_right h0]
      have hne : oldHs.getD i (0 : UInt32) ≠ (0 : UInt32) := fun h => h0 (beq_iff_eq.mpr h)
      exact LvlEquivCache.rehashLoop_sound oldHs oldKa oldKb oldVs hold fuel (i + 1)
        (LvlEquivCache.rehashPut_sound hdst _ (fun h2 => hold i hne h2))

private theorem LvlEquivCache.growAndPut_sound (hs : Array UInt32) (ka kb : Array Level)
    (vs : Array UInt8) (newCap : Nat) (h : UInt32) {u v : Level} {bv : UInt8}
    (hold : ∀ j, hs.getD j (0 : UInt32) ≠ (0 : UInt32) →
      vs.getD j (0 : UInt8) = (2 : UInt8) →
      ∀ φ : LevelParam → Nat, Level.eval φ (ka.getD j .zero) = Level.eval φ (kb.getD j .zero))
    (heq : bv = (2 : UInt8) → ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v) :
    (LvlEquivCache.growAndPut hs ka kb vs newCap h u v bv).Sound := by
  unfold LvlEquivCache.growAndPut
  exact LvlEquivCache.rehashPut_sound
    (LvlEquivCache.rehashLoop_sound hs ka kb vs hold hs.size 0 (LvlEquivCache.empty_sound newCap))
    h heq

theorem LvlEquivCache.set_sound {c : LvlEquivCache} (hc : c.Sound) {u v : Level} {res : Bool}
    (heq : res = true → ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v) :
    (c.set u v res).Sound := by
  have hbv : (if res then (2 : UInt8) else (1 : UInt8)) = (2 : UInt8) →
      ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v := by
    intro hv2
    cases res with
    | false => exact nomatch hv2
    | true => exact heq rfl
  rcases c with ⟨hs, ka, kb, vs, m, lv⟩
  obtain ⟨hsz1, hsz2, hsz3, hall⟩ := hc
  unfold LvlEquivCache.set
  dsimp only at hsz1 hsz2 hsz3 hall ⊢
  by_cases hgrow : (Nat.ble (m.toNat + 1) (lv.toNat * 2) && Nat.blt (m.toNat + 1) 131072) = true
  · rw [ite_eq_left hgrow]
    exact LvlEquivCache.growAndPut_sound hs ka kb vs _ _ hall hbv
  · rw [ite_eq_right hgrow]
    exact LvlEquivCache.setAt_sound hsz1 hsz2 hsz3 hall hbv _

/-- Generic slotwise soundness for `ConstInstCache md` (covers `constTyC` and `constValC`). -/
def ConstInstCache.Sound {md : Mode} (P : Key md → List Level → HExpr md → Prop)
    (c : ConstInstCache md) : Prop :=
  c.hashes.size = c.keysK.size ∧
  c.keysK.size = c.keysU.size ∧
  c.keysU.size = c.vals.size ∧
  ∀ i, c.hashes.getD i (0 : UInt32) ≠ (0 : UInt32) →
    (c.vals.getD i HExpr.dummy).Wf ∧
    P (c.keysK.getD i (.role .nat)) (c.keysU.getD i []) (c.vals.getD i HExpr.dummy)

theorem ConstInstCache.empty_sound {md : Mode} (P : Key md → List Level → HExpr md → Prop)
    (cap : Nat) : (ConstInstCache.empty cap).Sound P := by
  unfold ConstInstCache.empty ConstInstCache.Sound
  dsimp only
  refine ⟨by rw [cfMkFillU32_size, cfMkFillKey_size],
          by rw [cfMkFillKey_size, cfMkFillLevelList_size],
          by rw [cfMkFillLevelList_size, cfMkFillHExpr_size],
          fun i hne => absurd (cfMkFillU32_getD _ (0 : UInt32) i) hne⟩

theorem ConstInstCache.Sound.mono {md : Mode} {P Q : Key md → List Level → HExpr md → Prop}
    {c : ConstInstCache md} (himp : ∀ k us v, v.Wf → P k us v → Q k us v)
    (hc : c.Sound P) : c.Sound Q :=
  ⟨hc.1, hc.2.1, hc.2.2.1, fun i hne =>
    let ⟨hv, hp⟩ := hc.2.2.2 i hne
    ⟨hv, himp _ _ _ hv hp⟩⟩

private theorem ConstInstCache.probeGetLoop_sound {md : Mode}
    {P : Key md → List Level → HExpr md → Prop} {c : ConstInstCache md}
    (hc : c.Sound P) {k : Key md} {us : List Level} {v : HExpr md} :
    ∀ (fuel : Nat) (slot : UInt32),
      ConstInstCache.probeGetLoop c.hashes c.keysK c.keysU c.vals c.mask
        (hNonZeroHash32 (hMixHash (hHashKey k) (hHashLevelList us))) k us fuel slot = some v →
      v.Wf ∧ P k us v
  | 0, _, h => nomatch h
  | fuel + 1, slot, h => by
    unfold ConstInstCache.probeGetLoop at h
    dsimp only at h
    by_cases h0 : (c.hashes.getD slot.toNat (0 : UInt32) == (0 : UInt32)) = true
    · rw [ite_eq_left h0] at h; exact nomatch h
    · rw [ite_eq_right h0] at h
      by_cases hcond : (c.hashes.getD slot.toNat (0 : UInt32) ==
            hNonZeroHash32 (hMixHash (hHashKey k) (hHashLevelList us)) &&
          keyEqArr (c.keysK.getD slot.toNat (.role .nat)) k &&
          levelListEqFO (c.keysU.getD slot.toNat []) us) = true
      · rw [ite_eq_left hcond] at h
        obtain rfl := Option.some.inj h
        simp only [Bool.and_eq_true, beq_iff_eq, keyEqArr_eq, levelListEqFO_eq] at hcond
        have hne : c.hashes.getD slot.toNat (0 : UInt32) ≠ (0 : UInt32) := by
          rw [hcond.1.1]; exact hNonZeroHash32_ne_zero _
        obtain ⟨hv, hp⟩ := hc.2.2.2 slot.toNat hne
        rw [hcond.1.2, hcond.2] at hp
        exact ⟨hv, hp⟩
      · rw [ite_eq_right hcond] at h
        exact ConstInstCache.probeGetLoop_sound hc fuel _ h

theorem ConstInstCache.get?_sound {md : Mode} {P : Key md → List Level → HExpr md → Prop}
    {c : ConstInstCache md} (hc : c.Sound P) {k : Key md} {us : List Level} {v : HExpr md}
    (hget : c.get? k us = some v) : v.Wf ∧ P k us v := by
  unfold ConstInstCache.get? at hget
  exact ConstInstCache.probeGetLoop_sound hc 16 _ hget

private theorem ConstInstCache.setAt_sound {md : Mode}
    {P : Key md → List Level → HExpr md → Prop}
    {hs : Array UInt32} {kk : Array (Key md)} {ku : Array (List Level)} {vs : Array (HExpr md)}
    {m lv' h : UInt32} {k : Key md} {us : List Level} {v : HExpr md}
    (hsz1 : hs.size = kk.size) (hsz2 : kk.size = ku.size) (hsz3 : ku.size = vs.size)
    (hall : ∀ i, hs.getD i (0 : UInt32) ≠ (0 : UInt32) →
      (vs.getD i HExpr.dummy).Wf ∧
      P (kk.getD i (.role .nat)) (ku.getD i []) (vs.getD i HExpr.dummy))
    (hv : v.Wf) (hp : P k us v) (idx : Nat) :
    (ConstInstCache.mk (hs.setIfInBounds idx (h ||| (0 : UInt32))) (kk.setIfInBounds idx k)
      (ku.setIfInBounds idx us) (vs.setIfInBounds idx v) m lv').Sound P := by
  unfold ConstInstCache.Sound
  dsimp only
  refine ⟨by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz1,
          by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz2,
          by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz3,
          fun i hne => ?_⟩
  by_cases hlt : idx < hs.size
  · by_cases hi : i = idx
    · subst hi
      rw [array_getD_setIfInBounds_eq kk (hsz1 ▸ hlt),
          array_getD_setIfInBounds_eq ku (hsz2 ▸ hsz1 ▸ hlt),
          array_getD_setIfInBounds_eq vs (hsz3 ▸ hsz2 ▸ hsz1 ▸ hlt)]
      exact ⟨hv, hp⟩
    · rw [array_getD_setIfInBounds_ne hs hi] at hne
      rw [array_getD_setIfInBounds_ne kk hi, array_getD_setIfInBounds_ne ku hi,
          array_getD_setIfInBounds_ne vs hi]
      exact hall i hne
  · have hge : hs.size ≤ idx := Nat.le_of_not_lt hlt
    rw [array_getD_setIfInBounds_of_ge hs hge] at hne
    rw [array_getD_setIfInBounds_of_ge kk (hsz1 ▸ hge),
        array_getD_setIfInBounds_of_ge ku (hsz2 ▸ hsz1 ▸ hge),
        array_getD_setIfInBounds_of_ge vs (hsz3 ▸ hsz2 ▸ hsz1 ▸ hge)]
    exact hall i hne

private theorem ConstInstCache.rehashPut_sound {md : Mode}
    {P : Key md → List Level → HExpr md → Prop} {dst : ConstInstCache md} (hdst : dst.Sound P)
    (h : UInt32) {k : Key md} {us : List Level} {v : HExpr md}
    (hv : v.Wf) (hp : P k us v) :
    (ConstInstCache.rehashPut dst h k us v).Sound P := by
  rcases dst with ⟨hs, kk, ku, vs, m, lv⟩
  obtain ⟨hsz1, hsz2, hsz3, hall⟩ := hdst
  unfold ConstInstCache.rehashPut
  dsimp only at hsz1 hsz2 hsz3 hall ⊢
  exact ConstInstCache.setAt_sound hsz1 hsz2 hsz3 hall hv hp _

private theorem ConstInstCache.rehashLoop_sound {md : Mode}
    {P : Key md → List Level → HExpr md → Prop}
    (oldHs : Array UInt32) (oldKk : Array (Key md)) (oldKu : Array (List Level))
    (oldVs : Array (HExpr md))
    (hold : ∀ j, oldHs.getD j (0 : UInt32) ≠ (0 : UInt32) →
      (oldVs.getD j HExpr.dummy).Wf ∧
      P (oldKk.getD j (.role .nat)) (oldKu.getD j []) (oldVs.getD j HExpr.dummy)) :
    ∀ fuel i {dst : ConstInstCache md}, dst.Sound P →
      (ConstInstCache.rehashLoop oldHs oldKk oldKu oldVs fuel i dst).Sound P
  | 0, _, _, hdst => hdst
  | fuel + 1, i, dst, hdst => by
    unfold ConstInstCache.rehashLoop
    dsimp only
    by_cases h0 : (oldHs.getD i (0 : UInt32) == (0 : UInt32)) = true
    · rw [ite_eq_left h0]
      exact ConstInstCache.rehashLoop_sound oldHs oldKk oldKu oldVs hold fuel (i + 1) hdst
    · rw [ite_eq_right h0]
      have hne : oldHs.getD i (0 : UInt32) ≠ (0 : UInt32) := fun h => h0 (beq_iff_eq.mpr h)
      obtain ⟨hv, hp⟩ := hold i hne
      exact ConstInstCache.rehashLoop_sound oldHs oldKk oldKu oldVs hold fuel (i + 1)
        (ConstInstCache.rehashPut_sound hdst _ hv hp)

private theorem ConstInstCache.growAndPut_sound {md : Mode}
    {P : Key md → List Level → HExpr md → Prop}
    (hs : Array UInt32) (kk : Array (Key md)) (ku : Array (List Level)) (vs : Array (HExpr md))
    (newCap : Nat) (h : UInt32) {k : Key md} {us : List Level} {v : HExpr md}
    (hold : ∀ j, hs.getD j (0 : UInt32) ≠ (0 : UInt32) →
      (vs.getD j HExpr.dummy).Wf ∧
      P (kk.getD j (.role .nat)) (ku.getD j []) (vs.getD j HExpr.dummy))
    (hv : v.Wf) (hp : P k us v) :
    (ConstInstCache.growAndPut hs kk ku vs newCap h k us v).Sound P := by
  unfold ConstInstCache.growAndPut
  exact ConstInstCache.rehashPut_sound
    (ConstInstCache.rehashLoop_sound hs kk ku vs hold hs.size 0 (ConstInstCache.empty_sound P newCap))
    h hv hp

theorem ConstInstCache.set_sound {md : Mode} {P : Key md → List Level → HExpr md → Prop}
    {c : ConstInstCache md} (hc : c.Sound P) {k : Key md} {us : List Level} {v : HExpr md}
    (hv : v.Wf) (hp : P k us v) : (c.set k us v).Sound P := by
  rcases c with ⟨hs, kk, ku, vs, m, lv⟩
  obtain ⟨hsz1, hsz2, hsz3, hall⟩ := hc
  unfold ConstInstCache.set
  dsimp only at hsz1 hsz2 hsz3 hall ⊢
  by_cases hgrow : (Nat.ble (m.toNat + 1) (lv.toNat * 2) && Nat.blt (m.toNat + 1) 262144) = true
  · rw [ite_eq_left hgrow]
    exact ConstInstCache.growAndPut_sound hs kk ku vs _ _ hall hv hp
  · rw [ite_eq_right hgrow]
    exact ConstInstCache.setAt_sound hsz1 hsz2 hsz3 hall hv hp _

/-- Slotwise soundness for `RuleBodyCache md`. -/
def RuleBodyCache.Sound {md : Mode} (P : Key md → Key md → List Level → HExpr md → Prop)
    (c : RuleBodyCache md) : Prop :=
  c.hashes.size = c.keysR.size ∧
  c.keysR.size = c.keysC.size ∧
  c.keysC.size = c.keysU.size ∧
  c.keysU.size = c.vals.size ∧
  ∀ i, c.hashes.getD i (0 : UInt32) ≠ (0 : UInt32) →
    (c.vals.getD i HExpr.dummy).Wf ∧
    P (c.keysR.getD i (.role .nat)) (c.keysC.getD i (.role .nat))
      (c.keysU.getD i []) (c.vals.getD i HExpr.dummy)

theorem RuleBodyCache.empty_sound {md : Mode} (P : Key md → Key md → List Level → HExpr md → Prop)
    (cap : Nat) : (RuleBodyCache.empty cap).Sound P := by
  unfold RuleBodyCache.empty RuleBodyCache.Sound
  dsimp only
  refine ⟨by rw [cfMkFillU32_size, cfMkFillKey_size],
          rfl,
          by rw [cfMkFillKey_size, cfMkFillLevelList_size],
          by rw [cfMkFillLevelList_size, cfMkFillHExpr_size],
          fun i hne => absurd (cfMkFillU32_getD _ (0 : UInt32) i) hne⟩

theorem RuleBodyCache.Sound.mono {md : Mode}
    {P Q : Key md → Key md → List Level → HExpr md → Prop} {c : RuleBodyCache md}
    (himp : ∀ rk ck us v, v.Wf → P rk ck us v → Q rk ck us v)
    (hc : c.Sound P) : c.Sound Q :=
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, fun i hne =>
    let ⟨hv, hp⟩ := hc.2.2.2.2 i hne
    ⟨hv, himp _ _ _ _ hv hp⟩⟩

private theorem RuleBodyCache.probeGetLoop_sound {md : Mode}
    {P : Key md → Key md → List Level → HExpr md → Prop} {c : RuleBodyCache md}
    (hc : c.Sound P) {rk ck : Key md} {us : List Level} {v : HExpr md} :
    ∀ (fuel : Nat) (slot : UInt32),
      RuleBodyCache.probeGetLoop c.hashes c.keysR c.keysC c.keysU c.vals c.mask
        (hNonZeroHash32 (hMixHash (hMixHash (hHashKey rk) (hHashKey ck)) (hHashLevelList us)))
        rk ck us fuel slot = some v →
      v.Wf ∧ P rk ck us v
  | 0, _, h => nomatch h
  | fuel + 1, slot, h => by
    unfold RuleBodyCache.probeGetLoop at h
    dsimp only at h
    by_cases h0 : (c.hashes.getD slot.toNat (0 : UInt32) == (0 : UInt32)) = true
    · rw [ite_eq_left h0] at h; exact nomatch h
    · rw [ite_eq_right h0] at h
      by_cases hcond : (c.hashes.getD slot.toNat (0 : UInt32) ==
            hNonZeroHash32 (hMixHash (hMixHash (hHashKey rk) (hHashKey ck)) (hHashLevelList us)) &&
          keyEqArr (c.keysR.getD slot.toNat (.role .nat)) rk &&
          keyEqArr (c.keysC.getD slot.toNat (.role .nat)) ck &&
          levelListEqFO (c.keysU.getD slot.toNat []) us) = true
      · rw [ite_eq_left hcond] at h
        obtain rfl := Option.some.inj h
        simp only [Bool.and_eq_true, beq_iff_eq, keyEqArr_eq, levelListEqFO_eq] at hcond
        have hne : c.hashes.getD slot.toNat (0 : UInt32) ≠ (0 : UInt32) := by
          rw [hcond.1.1.1]; exact hNonZeroHash32_ne_zero _
        obtain ⟨hv, hp⟩ := hc.2.2.2.2 slot.toNat hne
        rw [hcond.1.1.2, hcond.1.2, hcond.2] at hp
        exact ⟨hv, hp⟩
      · rw [ite_eq_right hcond] at h
        exact RuleBodyCache.probeGetLoop_sound hc fuel _ h

theorem RuleBodyCache.get?_sound {md : Mode}
    {P : Key md → Key md → List Level → HExpr md → Prop} {c : RuleBodyCache md}
    (hc : c.Sound P) {rk ck : Key md} {us : List Level} {v : HExpr md}
    (hget : c.get? rk ck us = some v) : v.Wf ∧ P rk ck us v := by
  unfold RuleBodyCache.get? at hget
  exact RuleBodyCache.probeGetLoop_sound hc 16 _ hget

private theorem RuleBodyCache.setAt_sound {md : Mode}
    {P : Key md → Key md → List Level → HExpr md → Prop}
    {hs : Array UInt32} {kr kc : Array (Key md)} {ku : Array (List Level)} {vs : Array (HExpr md)}
    {m lv' h : UInt32} {rk ck : Key md} {us : List Level} {v : HExpr md}
    (hsz1 : hs.size = kr.size) (hsz2 : kr.size = kc.size)
    (hsz3 : kc.size = ku.size) (hsz4 : ku.size = vs.size)
    (hall : ∀ i, hs.getD i (0 : UInt32) ≠ (0 : UInt32) →
      (vs.getD i HExpr.dummy).Wf ∧
      P (kr.getD i (.role .nat)) (kc.getD i (.role .nat))
        (ku.getD i []) (vs.getD i HExpr.dummy))
    (hv : v.Wf) (hp : P rk ck us v) (idx : Nat) :
    (RuleBodyCache.mk (hs.setIfInBounds idx (h ||| (0 : UInt32))) (kr.setIfInBounds idx rk)
      (kc.setIfInBounds idx ck) (ku.setIfInBounds idx us) (vs.setIfInBounds idx v) m lv').Sound P := by
  unfold RuleBodyCache.Sound
  dsimp only
  refine ⟨by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz1,
          by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz2,
          by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz3,
          by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz4,
          fun i hne => ?_⟩
  by_cases hlt : idx < hs.size
  · by_cases hi : i = idx
    · subst hi
      rw [array_getD_setIfInBounds_eq kr (hsz1 ▸ hlt),
          array_getD_setIfInBounds_eq kc (hsz2 ▸ hsz1 ▸ hlt),
          array_getD_setIfInBounds_eq ku (hsz3 ▸ hsz2 ▸ hsz1 ▸ hlt),
          array_getD_setIfInBounds_eq vs (hsz4 ▸ hsz3 ▸ hsz2 ▸ hsz1 ▸ hlt)]
      exact ⟨hv, hp⟩
    · rw [array_getD_setIfInBounds_ne hs hi] at hne
      rw [array_getD_setIfInBounds_ne kr hi, array_getD_setIfInBounds_ne kc hi,
          array_getD_setIfInBounds_ne ku hi, array_getD_setIfInBounds_ne vs hi]
      exact hall i hne
  · have hge : hs.size ≤ idx := Nat.le_of_not_lt hlt
    rw [array_getD_setIfInBounds_of_ge hs hge] at hne
    rw [array_getD_setIfInBounds_of_ge kr (hsz1 ▸ hge),
        array_getD_setIfInBounds_of_ge kc (hsz2 ▸ hsz1 ▸ hge),
        array_getD_setIfInBounds_of_ge ku (hsz3 ▸ hsz2 ▸ hsz1 ▸ hge),
        array_getD_setIfInBounds_of_ge vs (hsz4 ▸ hsz3 ▸ hsz2 ▸ hsz1 ▸ hge)]
    exact hall i hne

private theorem RuleBodyCache.rehashPut_sound {md : Mode}
    {P : Key md → Key md → List Level → HExpr md → Prop} {dst : RuleBodyCache md} (hdst : dst.Sound P)
    (h : UInt32) {rk ck : Key md} {us : List Level} {v : HExpr md}
    (hv : v.Wf) (hp : P rk ck us v) :
    (RuleBodyCache.rehashPut dst h rk ck us v).Sound P := by
  rcases dst with ⟨hs, kr, kc, ku, vs, m, lv⟩
  obtain ⟨hsz1, hsz2, hsz3, hsz4, hall⟩ := hdst
  unfold RuleBodyCache.rehashPut
  dsimp only at hsz1 hsz2 hsz3 hsz4 hall ⊢
  exact RuleBodyCache.setAt_sound hsz1 hsz2 hsz3 hsz4 hall hv hp _

private theorem RuleBodyCache.rehashLoop_sound {md : Mode}
    {P : Key md → Key md → List Level → HExpr md → Prop}
    (oldHs : Array UInt32) (oldKr oldKc : Array (Key md)) (oldKu : Array (List Level))
    (oldVs : Array (HExpr md))
    (hold : ∀ j, oldHs.getD j (0 : UInt32) ≠ (0 : UInt32) →
      (oldVs.getD j HExpr.dummy).Wf ∧
      P (oldKr.getD j (.role .nat)) (oldKc.getD j (.role .nat))
        (oldKu.getD j []) (oldVs.getD j HExpr.dummy)) :
    ∀ fuel i {dst : RuleBodyCache md}, dst.Sound P →
      (RuleBodyCache.rehashLoop oldHs oldKr oldKc oldKu oldVs fuel i dst).Sound P
  | 0, _, _, hdst => hdst
  | fuel + 1, i, dst, hdst => by
    unfold RuleBodyCache.rehashLoop
    dsimp only
    by_cases h0 : (oldHs.getD i (0 : UInt32) == (0 : UInt32)) = true
    · rw [ite_eq_left h0]
      exact RuleBodyCache.rehashLoop_sound oldHs oldKr oldKc oldKu oldVs hold fuel (i + 1) hdst
    · rw [ite_eq_right h0]
      have hne : oldHs.getD i (0 : UInt32) ≠ (0 : UInt32) := fun h => h0 (beq_iff_eq.mpr h)
      obtain ⟨hv, hp⟩ := hold i hne
      exact RuleBodyCache.rehashLoop_sound oldHs oldKr oldKc oldKu oldVs hold fuel (i + 1)
        (RuleBodyCache.rehashPut_sound hdst _ hv hp)

private theorem RuleBodyCache.growAndPut_sound {md : Mode}
    {P : Key md → Key md → List Level → HExpr md → Prop}
    (hs : Array UInt32) (kr kc : Array (Key md)) (ku : Array (List Level)) (vs : Array (HExpr md))
    (newCap : Nat) (h : UInt32) {rk ck : Key md} {us : List Level} {v : HExpr md}
    (hold : ∀ j, hs.getD j (0 : UInt32) ≠ (0 : UInt32) →
      (vs.getD j HExpr.dummy).Wf ∧
      P (kr.getD j (.role .nat)) (kc.getD j (.role .nat))
        (ku.getD j []) (vs.getD j HExpr.dummy))
    (hv : v.Wf) (hp : P rk ck us v) :
    (RuleBodyCache.growAndPut hs kr kc ku vs newCap h rk ck us v).Sound P := by
  unfold RuleBodyCache.growAndPut
  exact RuleBodyCache.rehashPut_sound
    (RuleBodyCache.rehashLoop_sound hs kr kc ku vs hold hs.size 0 (RuleBodyCache.empty_sound P newCap))
    h hv hp

theorem RuleBodyCache.set_sound {md : Mode}
    {P : Key md → Key md → List Level → HExpr md → Prop} {c : RuleBodyCache md}
    (hc : c.Sound P) {rk ck : Key md} {us : List Level} {v : HExpr md}
    (hv : v.Wf) (hp : P rk ck us v) : (c.set rk ck us v).Sound P := by
  rcases c with ⟨hs, kr, kc, ku, vs, m, lv⟩
  obtain ⟨hsz1, hsz2, hsz3, hsz4, hall⟩ := hc
  unfold RuleBodyCache.set
  dsimp only at hsz1 hsz2 hsz3 hsz4 hall ⊢
  by_cases hgrow : (Nat.ble (m.toNat + 1) (lv.toNat * 2) && Nat.blt (m.toNat + 1) 131072) = true
  · rw [ite_eq_left hgrow]
    exact RuleBodyCache.growAndPut_sound hs kr kc ku vs _ _ hall hv hp
  · rw [ite_eq_right hgrow]
    exact RuleBodyCache.setAt_sound hsz1 hsz2 hsz3 hsz4 hall hv hp _

/-! ### 4.4 `InternCache.Wf` and exact `intern*` collapse to `HExpr.mk*` -/

/-- `InternCache` invariant: every stored node is canonically well-formed (`HExpr.Wf`). -/
def InternCache.Wf {md : Mode} (ic : InternCache md) : Prop :=
  ∀ i, (ic.vals.getD i HExpr.dummy).Wf

theorem InternCache.empty_wf {md : Mode} (cap : Nat) : (InternCache.empty (md := md) cap).Wf := by
  intro i
  unfold InternCache.empty
  dsimp only
  rw [cfMkFillHExprA_getD]
  exact HExpr.Wf.dummy

theorem InternCache.bump_wf {md : Mode} {ic : InternCache md} (hic : ic.Wf) : ic.bump.Wf := by
  rcases ic with ⟨hs, vs, m, clk⟩
  unfold InternCache.bump
  dsimp only
  split
  · exact InternCache.empty_wf 16384
  · exact hic

private theorem InternCache.rehashPut_wf {md : Mode} {dst : InternCache md} (hdst : dst.Wf)
    (h : UInt32) {v : HExpr md} (hv : v.Wf) :
    (InternCache.rehashPut dst h v).Wf := by
  rcases dst with ⟨hs, vs, m, clk⟩
  unfold InternCache.rehashPut
  dsimp only
  intro i
  generalize hidx : (if hs.getD (((h &&& m) &&& 4294967292).toNat) 0 == 0 then _ else _) = idx
  by_cases hlt : idx < vs.size
  · by_cases hi : i = idx
    · subst hi; rw [array_getD_setIfInBounds_eq vs hlt]; exact hv
    · rw [array_getD_setIfInBounds_ne vs hi]; exact hdst i
  · rw [array_getD_setIfInBounds_of_ge vs (Nat.le_of_not_lt hlt)]; exact hdst i

private theorem InternCache.rehashLoop_wf {md : Mode}
    (oldHs : Array UInt32) {oldVs : Array (HExpr md)}
    (hold : ∀ j, (oldVs.getD j HExpr.dummy).Wf) :
    ∀ (fuel i : Nat) {dst : InternCache md}, dst.Wf →
      (InternCache.rehashLoop oldHs oldVs fuel i dst).Wf
  | 0, _, _, hdst => hdst
  | fuel + 1, i, dst, hdst => by
    unfold InternCache.rehashLoop
    dsimp only
    apply InternCache.rehashLoop_wf oldHs hold fuel (i + 1)
    split
    · exact hdst
    · exact InternCache.rehashPut_wf hdst _ (hold i)

private theorem InternCache.insertAt_wf {md : Mode} {ic : InternCache md} (hic : ic.Wf)
    (idx : Nat) (h : UInt32) {res : HExpr md} (hres : res.Wf) :
    (ic.insertAt idx h res).val = res ∧ (ic.insertAt idx h res).intern.Wf := by
  rcases ic with ⟨hs, vs, m, clk⟩
  unfold InternCache.insertAt
  dsimp only
  refine ⟨rfl, fun i => ?_⟩
  by_cases hlt : idx < vs.size
  · by_cases hi : i = idx
    · subst hi; rw [array_getD_setIfInBounds_eq vs hlt]; exact hres
    · rw [array_getD_setIfInBounds_ne vs hi]; exact hic i
  · rw [array_getD_setIfInBounds_of_ge vs (Nat.le_of_not_lt hlt)]; exact hic i

private theorem InternCache.insertClock_wf {md : Mode} {ic : InternCache md} (hic : ic.Wf)
    (base : Nat) (h : UInt32) {res : HExpr md} (hres : res.Wf) :
    (ic.insertClock base h res).val = res ∧ (ic.insertClock base h res).intern.Wf := by
  rcases ic with ⟨hs, vs, m, clk⟩
  unfold InternCache.insertClock
  dsimp only
  by_cases hgr : (Nat.ble (m.toNat + 1) (clk.toNat * 32) && Nat.blt (m.toNat + 1) 262144) = true
  · rw [ite_eq_left hgr]
    refine ⟨rfl, ?_⟩
    have hdst0 : InternCache.Wf (md := md) {
        hashes := cfMkFillU32B ((m.toNat + 1) * 2) (0 : UInt32)
        vals := cfMkFillHExprA ((m.toNat + 1) * 2)
        mask := UInt32.ofNat ((m.toNat + 1) * 2 - 1)
        clock := (0 : UInt32) } := fun i => by
      dsimp only; rw [cfMkFillHExprA_getD]; exact HExpr.Wf.dummy
    have hdst1 := InternCache.rehashLoop_wf hs hic (m.toNat + 1) 0 hdst0
    exact InternCache.rehashPut_wf hdst1 h hres
  · rw [ite_eq_right hgr]
    refine ⟨rfl, fun i => ?_⟩
    generalize hidx : base + (clk &&& 3).toNat = idx
    by_cases hlt : idx < vs.size
    · by_cases hi : i = idx
      · subst hi; rw [array_getD_setIfInBounds_eq vs hlt]; exact hres
      · rw [array_getD_setIfInBounds_ne vs hi]; exact hic i
    · rw [array_getD_setIfInBounds_of_ge vs (Nat.le_of_not_lt hlt)]; exact hic i

private theorem InternCache.intern1Step_wf {md : Mode} {ic : InternCache md} (hic : ic.Wf)
    (idx : Nat) (h32 : UInt32) {res : HExpr md} (hres : res.Wf)
    (slotOk : Bool)
    (hslot : (ic.hashes.getD idx (0 : UInt32) == h32 && slotOk) = true →
      ic.vals.getD idx HExpr.dummy = res)
    {cont : HInternRes md} (hcont : cont.val = res ∧ cont.intern.Wf) :
    let h := ic.hashes.getD idx (0 : UInt32)
    let out :=
      if h == (0 : UInt32) then ic.insertAt idx h32 res
      else if h == h32 && slotOk then ⟨ic.vals.getD idx HExpr.dummy, ic⟩
      else cont
    out.val = res ∧ out.intern.Wf := by
  dsimp only
  split
  · exact ic.insertAt_wf hic idx h32 hres
  · split
    · rename_i _ hm; exact ⟨hslot hm, hic⟩
    · exact hcont

private theorem InternCache.intern4Way_spec {md : Mode} {ic : InternCache md} (hic : ic.Wf)
    (base : Nat) (h32 : UInt32) {res : HExpr md} (hres : res.Wf)
    (slotOk : HExpr md → Bool)
    (hslot : ∀ idx,
      (ic.hashes.getD idx (0 : UInt32) == h32 && slotOk (ic.vals.getD idx HExpr.dummy)) = true →
      ic.vals.getD idx HExpr.dummy = res) :
    let out :=
      let h0 := ic.hashes.getD base (0 : UInt32)
      if h0 == (0 : UInt32) then ic.insertAt base h32 res
      else if h0 == h32 && slotOk (ic.vals.getD base HExpr.dummy) then
        ⟨ic.vals.getD base HExpr.dummy, ic⟩
      else
        let h1 := ic.hashes.getD (base + 1) (0 : UInt32)
        if h1 == (0 : UInt32) then ic.insertAt (base + 1) h32 res
        else if h1 == h32 && slotOk (ic.vals.getD (base + 1) HExpr.dummy) then
          ⟨ic.vals.getD (base + 1) HExpr.dummy, ic⟩
        else
          let h2 := ic.hashes.getD (base + 2) (0 : UInt32)
          if h2 == (0 : UInt32) then ic.insertAt (base + 2) h32 res
          else if h2 == h32 && slotOk (ic.vals.getD (base + 2) HExpr.dummy) then
            ⟨ic.vals.getD (base + 2) HExpr.dummy, ic⟩
          else
            let h3 := ic.hashes.getD (base + 3) (0 : UInt32)
            if h3 == (0 : UInt32) then ic.insertAt (base + 3) h32 res
            else if h3 == h32 && slotOk (ic.vals.getD (base + 3) HExpr.dummy) then
              ⟨ic.vals.getD (base + 3) HExpr.dummy, ic⟩
            else ic.insertClock base h32 res
    out.val = res ∧ out.intern.Wf :=
  intern1Step_wf hic base h32 hres _ (hslot base)
    (intern1Step_wf hic (base + 1) h32 hres _ (hslot (base + 1))
      (intern1Step_wf hic (base + 2) h32 hres _ (hslot (base + 2))
        (intern1Step_wf hic (base + 3) h32 hres _ (hslot (base + 3))
          (ic.insertClock_wf hic base h32 hres))))

private theorem InternCache.internGuard4Way_spec {md : Mode} {ic : InternCache md} (hic : ic.Wf)
    (m : UInt64) (h : UInt64) {res : HExpr md} (hres : res.Wf)
    (slotOk : HExpr md → Bool)
    (hslot : ∀ idx,
      (ic.hashes.getD idx (0 : UInt32) == hNonZeroHash32 h && slotOk (ic.vals.getD idx HExpr.dummy)) = true →
      ic.vals.getD idx HExpr.dummy = res) :
    let out :=
      if !hShouldInternMeta m then ⟨res, ic⟩
      else
        let h32 := hNonZeroHash32 h
        let base := ((h32 &&& ic.mask) &&& (0xfffffffc : UInt32)).toNat
        let i0 := base
        let h0 := ic.hashes.getD i0 (0 : UInt32)
        if h0 == (0 : UInt32) then ic.insertAt i0 h32 res
        else if h0 == h32 && slotOk (ic.vals.getD i0 HExpr.dummy) then
          ⟨ic.vals.getD i0 HExpr.dummy, ic⟩
        else
          let i1 := base + 1
          let h1 := ic.hashes.getD i1 (0 : UInt32)
          if h1 == (0 : UInt32) then ic.insertAt i1 h32 res
          else if h1 == h32 && slotOk (ic.vals.getD i1 HExpr.dummy) then
            ⟨ic.vals.getD i1 HExpr.dummy, ic⟩
          else
            let i2 := base + 2
            let h2 := ic.hashes.getD i2 (0 : UInt32)
            if h2 == (0 : UInt32) then ic.insertAt i2 h32 res
            else if h2 == h32 && slotOk (ic.vals.getD i2 HExpr.dummy) then
              ⟨ic.vals.getD i2 HExpr.dummy, ic⟩
            else
              let i3 := base + 3
              let h3 := ic.hashes.getD i3 (0 : UInt32)
              if h3 == (0 : UInt32) then ic.insertAt i3 h32 res
              else if h3 == h32 && slotOk (ic.vals.getD i3 HExpr.dummy) then
                ⟨ic.vals.getD i3 HExpr.dummy, ic⟩
              else ic.insertClock base h32 res
    out.val = res ∧ out.intern.Wf := by
  dsimp only
  split
  · exact ⟨rfl, hic⟩
  · exact InternCache.intern4Way_spec hic _ _ hres slotOk hslot

theorem InternCache.internApp_spec {md : Mode} {ic : InternCache md} (hic : ic.Wf)
    {f a : HExpr md} (hf : f.Wf) (ha : a.Wf) :
    (ic.internApp f a).val = HExpr.mkApp f a ∧ (ic.internApp f a).intern.Wf :=
  InternCache.internGuard4Way_spec hic _ _ (.app hf ha)
    (fun slot => slotEqApp slot _ _ f a) fun idx hcond => by
      simp only [Bool.and_eq_true] at hcond
      have hwf := hic idx
      have hto : (ic.vals.getD idx HExpr.dummy).toExpr = (HExpr.mkApp f a).toExpr := by
        cases hs : ic.vals.getD idx HExpr.dummy with
        | app _ _ sf sa =>
          rw [hs] at hcond
          simp only [slotEqApp, Bool.and_eq_true] at hcond
          simp only [HExpr.toExpr, HExpr.toExpr_mkApp,
            hexprEqFO_toExpr hcond.2.2, hexprEqFO_toExpr hcond.2.1.2]
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
        | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
          rw [hs] at hcond; simp [slotEqApp] at hcond
      exact hwf.eq_of_toExpr_eq (.app hf ha) hto

theorem InternCache.internLam_spec {md : Mode} {ic : InternCache md} (hic : ic.Wf)
    {ty b : HExpr md} (bm : BinderMeta) (hty : ty.Wf) (hb : b.Wf) :
    (ic.internLam ty b bm).val = HExpr.mkLam ty b bm ∧ (ic.internLam ty b bm).intern.Wf :=
  InternCache.internGuard4Way_spec hic _ _ (.lam bm hty hb)
    (fun slot => slotEqLam slot _ _ ty b bm) fun idx hcond => by
      simp only [Bool.and_eq_true] at hcond
      have hwf := hic idx
      have hto : (ic.vals.getD idx HExpr.dummy).toExpr = (HExpr.mkLam ty b bm).toExpr := by
        cases hs : ic.vals.getD idx HExpr.dummy with
        | lam _ _ sty sb sbm =>
          rw [hs] at hcond
          simp only [slotEqLam, Bool.and_eq_true, binderMetaEqFO_eq, beq_iff_eq] at hcond
          simp only [HExpr.toExpr, HExpr.toExpr_mkLam,
            hexprEqFO_toExpr hcond.2.1.2, hexprEqFO_toExpr hcond.2.2, hcond.2.1.1.1.1.2]
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
        | app _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
          rw [hs] at hcond; simp [slotEqLam] at hcond
      exact hwf.eq_of_toExpr_eq (.lam bm hty hb) hto

theorem InternCache.internForallE_spec {md : Mode} {ic : InternCache md} (hic : ic.Wf)
    {ty b : HExpr md} (bm : BinderMeta) (hty : ty.Wf) (hb : b.Wf) :
    (ic.internForallE ty b bm).val = HExpr.mkForallE ty b bm ∧
    (ic.internForallE ty b bm).intern.Wf :=
  InternCache.internGuard4Way_spec hic _ _ (.forallE bm hty hb)
    (fun slot => slotEqForallE slot _ _ ty b bm) fun idx hcond => by
      simp only [Bool.and_eq_true] at hcond
      have hwf := hic idx
      have hto : (ic.vals.getD idx HExpr.dummy).toExpr = (HExpr.mkForallE ty b bm).toExpr := by
        cases hs : ic.vals.getD idx HExpr.dummy with
        | forallE _ _ sty sb sbm =>
          rw [hs] at hcond
          simp only [slotEqForallE, Bool.and_eq_true, binderMetaEqFO_eq, beq_iff_eq] at hcond
          simp only [HExpr.toExpr, HExpr.toExpr_mkForallE,
            hexprEqFO_toExpr hcond.2.1.2, hexprEqFO_toExpr hcond.2.2, hcond.2.1.1.1.1.2]
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
        | app _ _ _ _ | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
          rw [hs] at hcond; simp [slotEqForallE] at hcond
      exact hwf.eq_of_toExpr_eq (.forallE bm hty hb) hto

theorem InternCache.internLetE_spec {md : Mode} {ic : InternCache md} (hic : ic.Wf)
    {ty v b : HExpr md} (lm : LetMeta) (hty : ty.Wf) (hv : v.Wf) (hb : b.Wf) :
    (ic.internLetE ty v b lm).val = HExpr.mkLetE ty v b lm ∧
    (ic.internLetE ty v b lm).intern.Wf :=
  InternCache.internGuard4Way_spec hic _ _ (.letE lm hty hv hb)
    (fun slot => slotEqLetE slot _ _ ty v b lm) fun idx hcond => by
      simp only [Bool.and_eq_true] at hcond
      have hwf := hic idx
      have hto : (ic.vals.getD idx HExpr.dummy).toExpr = (HExpr.mkLetE ty v b lm).toExpr := by
        cases hs : ic.vals.getD idx HExpr.dummy with
        | letE _ _ sty sv sb slm =>
          rw [hs] at hcond
          simp only [slotEqLetE, Bool.and_eq_true, letMetaEqFO_eq, beq_iff_eq] at hcond
          simp only [HExpr.toExpr, HExpr.toExpr_mkLetE,
            hexprEqFO_toExpr hcond.2.1.1.2, hexprEqFO_toExpr hcond.2.1.2,
            hexprEqFO_toExpr hcond.2.2, hcond.2.1.1.1.1.1.1.2]
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
        | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
          rw [hs] at hcond; simp [slotEqLetE] at hcond
      exact hwf.eq_of_toExpr_eq (.letE lm hty hv hb) hto

theorem InternCache.internProj_spec {md : Mode} {ic : InternCache md} (hic : ic.Wf)
    (s : Key md) (i : Nat) {sub : HExpr md} (hsub : sub.Wf) :
    (ic.internProj s i sub).val = HExpr.mkProj s i sub ∧
    (ic.internProj s i sub).intern.Wf :=
  InternCache.internGuard4Way_spec hic _ _ (.proj s i hsub)
    (fun slot => slotEqProj slot _ _ s i sub) fun idx hcond => by
      simp only [Bool.and_eq_true] at hcond
      have hwf := hic idx
      have hto : (ic.vals.getD idx HExpr.dummy).toExpr = (HExpr.mkProj s i sub).toExpr := by
        cases hs : ic.vals.getD idx HExpr.dummy with
        | proj _ _ ss si ssub =>
          rw [hs] at hcond
          simp only [slotEqProj, Bool.and_eq_true, keyEqArr_eq, beq_iff_eq] at hcond
          simp only [HExpr.toExpr, HExpr.toExpr_mkProj,
            hcond.2.1.2, Nat.eq_of_beq_eq_true hcond.2.1.1.1.2, hexprEqFO_toExpr hcond.2.2]
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
        | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ =>
          rw [hs] at hcond; simp [slotEqProj] at hcond
      exact hwf.eq_of_toExpr_eq (.proj s i hsub) hto

theorem InternCache.internFVar_spec {md : Mode} {ic : InternCache md} (hic : ic.Wf)
    (idx : Nat) {ty : HExpr md} (hty : ty.Wf) :
    (ic.internFVar idx ty).val = HExpr.mkFVar idx ty ∧
    (ic.internFVar idx ty).intern.Wf :=
  InternCache.internGuard4Way_spec hic _ _ (.fvar idx hty)
    (fun slot => slotEqFVar slot _ _ idx ty) fun slot hcond => by
      simp only [Bool.and_eq_true] at hcond
      have hwf := hic slot
      have hto : (ic.vals.getD slot HExpr.dummy).toExpr = (HExpr.mkFVar idx ty).toExpr := by
        cases hs : ic.vals.getD slot HExpr.dummy with
        | fvar _ _ sidx sty =>
          rw [hs] at hcond
          simp only [slotEqFVar, Bool.and_eq_true] at hcond
          simp only [HExpr.toExpr, HExpr.toExpr_mkFVar,
            Nat.eq_of_beq_eq_true hcond.2.1.1.2, hexprEqFO_toExpr hcond.2.2]
        | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _ | lam _ _ _ _ _
        | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
          rw [hs] at hcond; simp [slotEqFVar] at hcond
      exact hwf.eq_of_toExpr_eq (.fvar idx hty) hto

/-! ## Section 5: `SubstMemo` soundness, DAG-memoized walks, and `CheckCache.Ok` -/

private theorem u32_pack_offset_shr {d : Nat} (hd : d < 1073741824) (ch : Bool) :
    (((UInt32.ofNat d <<< (1 : UInt32)) ||| (if ch then (1 : UInt32) else (0 : UInt32))) >>>
      (1 : UInt32)) = UInt32.ofNat d := by
  apply u32_eq_of_toNat
  have hd32 : (UInt32.ofNat d).toNat = d := Nat.mod_eq_of_lt (by omega)
  have hshl : (UInt32.ofNat d <<< (1 : UInt32)).toNat = d * 2 := by
    rw [UInt32.toNat_shiftLeft, show (1 : UInt32).toNat % 32 = 1 from rfl, hd32,
        Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  have hbit : (if ch then (1 : UInt32) else (0 : UInt32)).toNat = if ch then 1 else 0 := by
    cases ch <;> rfl
  have hor : ((UInt32.ofNat d <<< (1 : UInt32)) ||| (if ch then (1 : UInt32) else (0 : UInt32))).toNat =
      d * 2 + (if ch then 1 else 0) := by
    rw [UInt32.toNat_or, hshl, hbit]
    cases ch
    · simp
    · simp only [↓reduceIte]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or]
      cases i with
      | zero => simp [Nat.testBit_zero]
      | succ k =>
        have h1 : (1 : Nat).testBit (k + 1) = false := Nat.testBit_lt_two_pow (by
          have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega)
        rw [h1, Bool.or_false]
        have hmul : (d * 2 + 1) / 2 = d := by omega
        have hmul0 : (d * 2) / 2 = d := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hmul, hmul0]
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat % 32 = 1 from rfl, hor, hd32,
      Nat.shiftRight_eq_div_pow, Nat.pow_one]
  cases ch <;> simp <;> omega

private theorem u32_pack_offset_flag {d : Nat} (hd : d < 1073741824) (ch : Bool) :
    ((((UInt32.ofNat d <<< (1 : UInt32)) ||| (if ch then (1 : UInt32) else (0 : UInt32))) &&&
      (1 : UInt32)) != (0 : UInt32)) = ch := by
  have hd32 : (UInt32.ofNat d).toNat = d := Nat.mod_eq_of_lt (by omega)
  have hshl : (UInt32.ofNat d <<< (1 : UInt32)).toNat = d * 2 := by
    rw [UInt32.toNat_shiftLeft, show (1 : UInt32).toNat % 32 = 1 from rfl, hd32,
        Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  have hbit : (if ch then (1 : UInt32) else (0 : UInt32)).toNat = if ch then 1 else 0 := by
    cases ch <;> rfl
  have hand : (((UInt32.ofNat d <<< (1 : UInt32)) ||| (if ch then (1 : UInt32) else (0 : UInt32))) &&&
      (1 : UInt32)) = (if ch then (1 : UInt32) else (0 : UInt32)) := by
    apply u32_eq_of_toNat
    rw [UInt32.toNat_and, UInt32.toNat_or, hshl, hbit, show (1 : UInt32).toNat = 1 from rfl]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_or]
    cases i with
    | zero =>
      cases ch <;> simp [Nat.testBit_zero]
    | succ k =>
      have h1 : (1 : Nat).testBit (k + 1) = false := Nat.testBit_lt_two_pow (by
        have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega)
      cases ch <;> simp [h1]
  rw [hand]
  cases ch <;> decide

/-- Structural invariant on `SubstMemo md`: equal array lengths matching `mask + 1`,
and every slot epoch is `≤ curEpoch`. -/
def SubstMemo.BaseInv {md : Mode} (sm : SubstMemo md) : Prop :=
  sm.epochs.size = sm.mask.toNat + 1 ∧
  sm.epochs.size = sm.hashes.size ∧
  sm.hashes.size = sm.offsets.size ∧
  sm.offsets.size = sm.keys.size ∧
  sm.keys.size = sm.vals.size ∧
  ∀ i, (sm.epochs.getD i (0 : UInt32)).toNat ≤ sm.curEpoch.toNat

/-- Per-operation soundness invariant for `SubstMemo md` during one DAG walk
(`curEpoch ≠ 0`, ensuring freshly zeroed rehash buffers are vacuously sound). -/
def SubstMemo.OpOk {md : Mode} (P : HExpr md → Nat → HExpr md → Bool → Prop)
    (sm : SubstMemo md) : Prop :=
  sm.BaseInv ∧
  sm.curEpoch ≠ (0 : UInt32) ∧
  ∀ i, sm.epochs.getD i (0 : UInt32) = sm.curEpoch →
    let k := sm.keys.getD i HExpr.dummy
    let ow := sm.offsets.getD i (0 : UInt32)
    let d := (ow >>> (1 : UInt32)).toNat
    let ch := (ow &&& (1 : UInt32)) != (0 : UInt32)
    let v := if ch then sm.vals.getD i HExpr.dummy else k
    k.Wf ∧ P k d v ch

theorem SubstMemo.OpOk.baseInv {md : Mode} {P : HExpr md → Nat → HExpr md → Bool → Prop}
    {sm : SubstMemo md} (h : sm.OpOk P) : sm.BaseInv := h.1

theorem SubstMemo.empty_baseInv {md : Mode} {cap : Nat} (hcap : cap < 4294967296) :
    (SubstMemo.empty (md := md) cap).BaseInv := by
  unfold SubstMemo.empty SubstMemo.BaseInv
  dsimp only
  let c := if Nat.blt cap 16 then 16 else cap
  have hcGe : 16 ≤ c := by
    dsimp only [c]
    split
    · omega
    · rename_i h; have : ¬ (cap < 16) := fun hlt => h (Nat.ble_eq_true_of_le hlt); omega
  have hcLt : c < 4294967296 := by
    dsimp only [c]; split <;> omega
  have hm : (UInt32.ofNat (c - 1)).toNat + 1 = c := by
    have : (UInt32.ofNat (c - 1)).toNat = c - 1 := Nat.mod_eq_of_lt (by omega)
    omega
  refine ⟨by rw [cfMkFillU32A_size, hm],
          by rw [cfMkFillU32A_size, cfMkFillU32B_size],
          by rw [cfMkFillU32B_size, cfMkFillU32C_size],
          by rw [cfMkFillU32C_size, cfMkFillHExprA_size],
          by rw [cfMkFillHExprA_size, cfMkFillHExprB_size],
          fun i => by rw [cfMkFillU32A_getD]; exact Nat.zero_le _⟩

theorem SubstMemo.bump_opOk {md : Mode} (P : HExpr md → Nat → HExpr md → Bool → Prop)
    {sm : SubstMemo md} (hinv : sm.BaseInv) : sm.bump.OpOk P := by
  rcases sm with ⟨eps, hs, offs, ks, vs, ep, m, lv⟩
  obtain ⟨hsz0, hsz1, hsz2, hsz3, hsz4, hle⟩ := hinv
  unfold SubstMemo.bump SubstMemo.OpOk SubstMemo.BaseInv
  dsimp only at hsz0 hsz1 hsz2 hsz3 hsz4 hle ⊢
  by_cases hwrap : ((ep + (1 : UInt32)) == (0 : UInt32)) = true
  · rw [ite_eq_left hwrap]
    dsimp only
    refine ⟨⟨by rw [cfMkFillU32A_size], by rw [cfMkFillU32A_size, ← hsz0]; exact hsz1,
             hsz2, hsz3, hsz4,
             fun i => by rw [cfMkFillU32A_getD]; decide⟩,
            by decide,
            fun i heq => by rw [cfMkFillU32A_getD] at heq; exact absurd heq (by decide)⟩
  · rw [ite_eq_right hwrap]
    dsimp only
    have hne0 : ep + (1 : UInt32) ≠ (0 : UInt32) := fun h => hwrap (beq_iff_eq.mpr h)
    have hepLt : ep.toNat + 1 < 4294967296 := by
      have hlt : ep.toNat < 4294967296 := ep.toBitVec.isLt
      by_cases hmax : ep.toNat = 4294967295
      · exfalso; apply hne0; apply u32_eq_of_toNat
        show (ep.toNat + 1) % 4294967296 = 0; omega
      · omega
    have hsucc : (ep + (1 : UInt32)).toNat = ep.toNat + 1 :=
      Nat.mod_eq_of_lt hepLt
    refine ⟨⟨hsz0, hsz1, hsz2, hsz3, hsz4,
             fun i => by have := hle i; omega⟩,
            hne0,
            fun i heq => by
              have h1 := hle i
              have h2 := congrArg UInt32.toNat heq
              omega⟩

theorem SubstMemo.shrinkIfBig_baseInv {md : Mode} {sm : SubstMemo md} (hinv : sm.BaseInv) :
    sm.shrinkIfBig.BaseInv := by
  unfold SubstMemo.shrinkIfBig
  split
  · exact SubstMemo.empty_baseInv (by decide)
  · exact hinv

theorem SubstMemo.probeGetLoop_opOk {md : Mode} {P : HExpr md → Nat → HExpr md → Bool → Prop}
    {sm : SubstMemo md} (hok : sm.OpOk P) {e v : HExpr md} {d : Nat}
    (he : e.Wf) (hd : d < 1073741824) :
    ∀ (fuel : Nat) (slot : UInt32),
      SubstMemo.probeGetLoop sm.epochs sm.hashes sm.offsets sm.keys sm.vals sm.curEpoch sm.mask
        (hNonZeroHash32 (hMixHash e.hash (UInt32.ofNat d).toUInt64)) (UInt32.ofNat d) e fuel slot = some v →
      ∃ ch, P e d v ch
  | 0, _, h => nomatch h
  | fuel + 1, slot, h => by
    unfold SubstMemo.probeGetLoop at h
    dsimp only at h
    by_cases hep : (sm.epochs.getD slot.toNat (0 : UInt32) != sm.curEpoch) = true
    · rw [ite_eq_left hep] at h; exact nomatch h
    · rw [ite_eq_right hep] at h
      have hepEq : sm.epochs.getD slot.toNat (0 : UInt32) = sm.curEpoch := by
        cases hcmp : (sm.epochs.getD slot.toNat (0 : UInt32) == sm.curEpoch) with
        | true => exact beq_iff_eq.mp hcmp
        | false =>
          have hne : (sm.epochs.getD slot.toNat (0 : UInt32) != sm.curEpoch) =
              !(sm.epochs.getD slot.toNat (0 : UInt32) == sm.curEpoch) := rfl
          rw [hne, hcmp] at hep
          exact nomatch hep
      by_cases hh : (sm.hashes.getD slot.toNat (0 : UInt32) ==
            hNonZeroHash32 (hMixHash e.hash (UInt32.ofNat d).toUInt64)) = true
      · rw [ite_eq_left hh] at h
        by_cases hcond : ((sm.offsets.getD slot.toNat (0 : UInt32) >>> (1 : UInt32)) == UInt32.ofNat d &&
            hexprEqFO (sm.keys.getD slot.toNat HExpr.dummy) e) = true
        · rw [ite_eq_left hcond] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨hk, hp⟩ := hok.2.2 slot.toNat hepEq
          have heq : sm.keys.getD slot.toNat HExpr.dummy = e := hk.eq_of_hexprEqFO he hcond.2
          have hdEq : (sm.offsets.getD slot.toNat (0 : UInt32) >>> (1 : UInt32)).toNat = d := by
            rw [hcond.1]; exact Nat.mod_eq_of_lt (by omega)
          rw [heq, hdEq] at hp
          by_cases hfl : ((sm.offsets.getD slot.toNat (0 : UInt32) &&& (1 : UInt32)) == (0 : UInt32)) = true
          · rw [ite_eq_left hfl] at h
            obtain rfl := Option.some.inj h
            have hne : ((sm.offsets.getD slot.toNat (0 : UInt32) &&& (1 : UInt32)) != (0 : UInt32)) = false := by
              change (!((sm.offsets.getD slot.toNat (0 : UInt32) &&& (1 : UInt32)) == (0 : UInt32))) = false; rw [hfl]; rfl
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hp
            exact ⟨false, hp⟩
          · rw [ite_eq_right hfl] at h
            obtain rfl := Option.some.inj h
            have hne : ((sm.offsets.getD slot.toNat (0 : UInt32) &&& (1 : UInt32)) != (0 : UInt32)) = true := by
              change (!((sm.offsets.getD slot.toNat (0 : UInt32) &&& (1 : UInt32)) == (0 : UInt32))) = true; rw [Bool.eq_false_iff.mpr hfl]; rfl
            simp only [hne, ↓reduceIte] at hp
            exact ⟨true, hp⟩
        · rw [ite_eq_right hcond] at h
          exact probeGetLoop_opOk hok he hd fuel _ h
      · rw [ite_eq_right hh] at h
        exact probeGetLoop_opOk hok he hd fuel _ h

theorem SubstMemo.probeGetHitLoop_opOk {md : Mode} {P : HExpr md → Nat → HExpr md → Bool → Prop}
    {sm : SubstMemo md} (hok : sm.OpOk P) {e v : HExpr md} {d : Nat} {ch : Bool}
    (he : e.Wf) (hd : d < 1073741824) :
    ∀ (fuel : Nat) (slot : UInt32),
      SubstMemo.probeGetHitLoop sm.epochs sm.hashes sm.offsets sm.keys sm.vals
        sm.curEpoch sm.mask (hNonZeroHash32 (hMixHash e.hash (UInt32.ofNat d).toUInt64))
        (UInt32.ofNat d) e fuel slot = .hit v ch →
      P e d v ch
  | 0, _, h => nomatch h
  | fuel + 1, slot, h => by
    unfold SubstMemo.probeGetHitLoop at h
    dsimp only at h
    by_cases hep : (sm.epochs.getD slot.toNat (0 : UInt32) != sm.curEpoch) = true
    · rw [ite_eq_left hep] at h; exact nomatch h
    · rw [ite_eq_right hep] at h
      have hepEq : sm.epochs.getD slot.toNat (0 : UInt32) = sm.curEpoch := by
        cases hcmp : (sm.epochs.getD slot.toNat (0 : UInt32) == sm.curEpoch) with
        | true => exact beq_iff_eq.mp hcmp
        | false =>
          have hne : (sm.epochs.getD slot.toNat (0 : UInt32) != sm.curEpoch) =
              !(sm.epochs.getD slot.toNat (0 : UInt32) == sm.curEpoch) := rfl
          rw [hne, hcmp] at hep
          exact nomatch hep
      by_cases hh : (sm.hashes.getD slot.toNat (0 : UInt32) ==
            hNonZeroHash32 (hMixHash e.hash (UInt32.ofNat d).toUInt64)) = true
      · rw [ite_eq_left hh] at h
        by_cases hcond : ((sm.offsets.getD slot.toNat (0 : UInt32) >>> (1 : UInt32)) == UInt32.ofNat d &&
            hexprEqFO (sm.keys.getD slot.toNat HExpr.dummy) e) = true
        · rw [ite_eq_left hcond] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨hk, hp⟩ := hok.2.2 slot.toNat hepEq
          have heq : sm.keys.getD slot.toNat HExpr.dummy = e := hk.eq_of_hexprEqFO he hcond.2
          have hdEq : (sm.offsets.getD slot.toNat (0 : UInt32) >>> (1 : UInt32)).toNat = d := by
            rw [hcond.1]; exact Nat.mod_eq_of_lt (by omega)
          rw [heq, hdEq] at hp
          by_cases hfl : ((sm.offsets.getD slot.toNat (0 : UInt32) &&& (1 : UInt32)) == (0 : UInt32)) = true
          · rw [ite_eq_left hfl] at h
            obtain ⟨rfl, rfl⟩ := HSubstHit.hit.inj h
            have hne : ((sm.offsets.getD slot.toNat (0 : UInt32) &&& (1 : UInt32)) != (0 : UInt32)) = false := by
              change (!((sm.offsets.getD slot.toNat (0 : UInt32) &&& (1 : UInt32)) == (0 : UInt32))) = false; rw [hfl]; rfl
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hp
            exact hp
          · rw [ite_eq_right hfl] at h
            obtain ⟨rfl, rfl⟩ := HSubstHit.hit.inj h
            have hne : ((sm.offsets.getD slot.toNat (0 : UInt32) &&& (1 : UInt32)) != (0 : UInt32)) = true := by
              change (!((sm.offsets.getD slot.toNat (0 : UInt32) &&& (1 : UInt32)) == (0 : UInt32))) = true; rw [Bool.eq_false_iff.mpr hfl]; rfl
            simp only [hne, ↓reduceIte] at hp
            exact hp
        · rw [ite_eq_right hcond] at h
          exact probeGetHitLoop_opOk hok he hd fuel _ h
      · rw [ite_eq_right hh] at h
        exact probeGetHitLoop_opOk hok he hd fuel _ h

theorem SubstMemo.get?_opOk {md : Mode} {P : HExpr md → Nat → HExpr md → Bool → Prop}
    {sm : SubstMemo md} (hok : sm.OpOk P) {e v : HExpr md} {d : Nat}
    (he : e.Wf) (hget : sm.get? e d = some v) : ∃ ch, P e d v ch := by
  unfold SubstMemo.get? at hget
  by_cases hd : Nat.blt d 1073741824 = true
  · rw [ite_eq_left hd] at hget
    exact probeGetLoop_opOk hok he (Nat.le_of_ble_eq_true hd) 16 _ hget
  · rw [ite_eq_right hd] at hget; exact nomatch hget

theorem SubstMemo.getHit_opOk {md : Mode} {P : HExpr md → Nat → HExpr md → Bool → Prop}
    {sm : SubstMemo md} (hok : sm.OpOk P) {e v : HExpr md} {d : Nat} {ch : Bool}
    (he : e.Wf) (hget : sm.getHit e d = .hit v ch) : P e d v ch := by
  unfold SubstMemo.getHit at hget
  by_cases hd : Nat.blt d 1073741824 = true
  · rw [ite_eq_left hd] at hget
    exact probeGetHitLoop_opOk hok he (Nat.le_of_ble_eq_true hd) 16 _ hget
  · rw [ite_eq_right hd] at hget; exact nomatch hget

theorem SubstMemo.getHitSized_opOk {md : Mode} {P : HExpr md → Nat → HExpr md → Bool → Prop}
    {sm : SubstMemo md} (hok : sm.OpOk P) {e v : HExpr md} {d : Nat} {ch : Bool}
    (he : e.Wf) (hget : sm.getHitSized e d = .hit v ch) : P e d v ch := by
  unfold SubstMemo.getHitSized at hget
  split at hget
  · exact nomatch hget
  · exact sm.getHit_opOk hok he hget

private theorem SubstMemo.rehashPut_baseInv {md : Mode} {dst : SubstMemo md} (hinv : dst.BaseInv)
    (h ow : UInt32) (k v : HExpr md) :
    (SubstMemo.rehashPut dst h ow k v).BaseInv ∧ (SubstMemo.rehashPut dst h ow k v).curEpoch = dst.curEpoch := by
  rcases dst with ⟨eps, hs, offs, ks, vs, ep, m, lv⟩
  obtain ⟨hsz0, hsz1, hsz2, hsz3, hsz4, hle⟩ := hinv
  unfold SubstMemo.rehashPut SubstMemo.BaseInv
  dsimp only at hsz0 hsz1 hsz2 hsz3 hsz4 hle ⊢
  let idx :=
    if eps.getD (h &&& m).toNat (0 : UInt32) != ep then (h &&& m).toNat
    else probeEmptySlot eps ep m (h &&& m).toNat 15 (((h &&& m) + (1 : UInt32)) &&& m)
  refine ⟨⟨by rw [Array.size_setIfInBounds]; exact hsz0,
           by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz1,
           by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz2,
           by rw [Array.size_setIfInBounds, Array.size_setIfInBounds]; exact hsz3,
           by rw [Array.size_setIfInBounds]; split <;> simp [Array.size_setIfInBounds, hsz4],
           fun i => by
             by_cases hlt : idx < eps.size
             · by_cases hi : i = idx
               · subst hi; rw [array_getD_setIfInBounds_eq eps hlt]; exact Nat.le_refl _
               · rw [array_getD_setIfInBounds_ne eps hi]; exact hle i
             · rw [array_getD_setIfInBounds_of_ge eps (Nat.le_of_not_lt hlt)]; exact hle i⟩, rfl⟩

private theorem SubstMemo.rehashLoop_baseInv {md : Mode} (oldEps oldHs oldOffs : Array UInt32)
    (oldKs oldVs : Array (HExpr md)) (ep : UInt32) :
    ∀ fuel i {dst : SubstMemo md}, dst.BaseInv →
      (SubstMemo.rehashLoop oldEps oldHs oldOffs oldKs oldVs ep fuel i dst).BaseInv
  | 0, _, _, hinv => hinv
  | fuel + 1, i, dst, hinv => by
    unfold SubstMemo.rehashLoop
    split
    · exact SubstMemo.rehashLoop_baseInv oldEps oldHs oldOffs oldKs oldVs ep fuel (i + 1)
        (SubstMemo.rehashPut_baseInv hinv _ _ _ _).1
    · exact SubstMemo.rehashLoop_baseInv oldEps oldHs oldOffs oldKs oldVs ep fuel (i + 1) hinv

private theorem SubstMemo.rehashPut_opOk {md : Mode} {P : HExpr md → Nat → HExpr md → Bool → Prop}
    {dst : SubstMemo md} (hok : dst.OpOk P) (h ow : UInt32) {k v : HExpr md}
    (hk : k.Wf)
    (hp : P k (ow >>> (1 : UInt32)).toNat
      (if (ow &&& (1 : UInt32)) != (0 : UInt32) then v else k)
      ((ow &&& (1 : UInt32)) != (0 : UInt32))) :
    (SubstMemo.rehashPut dst h ow k v).OpOk P ∧ (SubstMemo.rehashPut dst h ow k v).curEpoch = dst.curEpoch := by
  have hbi := SubstMemo.rehashPut_baseInv hok.1 h ow k v
  rcases dst with ⟨eps, hs, offs, ks, vs, ep, m, lv⟩
  obtain ⟨⟨hsz0, hsz1, hsz2, hsz3, hsz4, hle⟩, hepNe, hall⟩ := hok
  unfold SubstMemo.rehashPut at hbi ⊢
  dsimp only at hsz0 hsz1 hsz2 hsz3 hsz4 hle hall hbi ⊢
  refine ⟨⟨hbi.1, hepNe, fun i heq => ?_⟩, rfl⟩
  let idx :=
    if eps.getD (h &&& m).toNat (0 : UInt32) != ep then (h &&& m).toNat
    else probeEmptySlot eps ep m (h &&& m).toNat 15 (((h &&& m) + (1 : UInt32)) &&& m)
  change (eps.setIfInBounds idx ep).getD i (0 : UInt32) = ep at heq
  by_cases hlt : idx < eps.size
  · by_cases hi : i = idx
    · subst hi
      rw [array_getD_setIfInBounds_eq ks (hsz3 ▸ hsz2 ▸ hsz1 ▸ hlt),
          array_getD_setIfInBounds_eq offs (hsz2 ▸ hsz1 ▸ hlt)]
      have how : (ow ||| (0 : UInt32)) = ow := by
        apply u32_eq_of_toNat; simp [UInt32.toNat_or]
      rw [how]
      by_cases hfl : ((ow &&& (1 : UInt32)) == (0 : UInt32)) = true
      · have hne : ((ow &&& (1 : UInt32)) != (0 : UInt32)) = false := by simp [bne, hfl]
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        exact ⟨hk, hp⟩
      · have hne : ((ow &&& (1 : UInt32)) != (0 : UInt32)) = true := by simp [bne, hfl]
        simp only [hne, ↓reduceIte] at hp ⊢
        rw [ite_eq_right hfl, array_getD_setIfInBounds_eq vs (hsz4 ▸ hsz3 ▸ hsz2 ▸ hsz1 ▸ hlt)]
        exact ⟨hk, hp⟩
    · rw [array_getD_setIfInBounds_ne eps hi] at heq
      rw [array_getD_setIfInBounds_ne ks hi, array_getD_setIfInBounds_ne offs hi]
      have hvsNe : (if (ow &&& (1 : UInt32)) == (0 : UInt32) then vs else vs.setIfInBounds idx v).getD i HExpr.dummy =
          vs.getD i HExpr.dummy := by
        split
        · rfl
        · exact array_getD_setIfInBounds_ne vs hi v HExpr.dummy
      rw [hvsNe]
      exact hall i heq
  · have hge : eps.size ≤ idx := Nat.le_of_not_lt hlt
    rw [array_getD_setIfInBounds_of_ge eps hge] at heq
    rw [array_getD_setIfInBounds_of_ge ks (hsz3 ▸ hsz2 ▸ hsz1 ▸ hge),
        array_getD_setIfInBounds_of_ge offs (hsz2 ▸ hsz1 ▸ hge)]
    have hvsGe : (if (ow &&& (1 : UInt32)) == (0 : UInt32) then vs else vs.setIfInBounds idx v).getD i HExpr.dummy =
        vs.getD i HExpr.dummy := by
      split
      · rfl
      · exact array_getD_setIfInBounds_of_ge vs (hsz4 ▸ hsz3 ▸ hsz2 ▸ hsz1 ▸ hge) v HExpr.dummy i
    rw [hvsGe]
    exact hall i heq

private theorem SubstMemo.rehashLoop_opOk {md : Mode} {P : HExpr md → Nat → HExpr md → Bool → Prop}
    (oldEps oldHs oldOffs : Array UInt32) (oldKs oldVs : Array (HExpr md)) (ep : UInt32)
    (hold : ∀ j, oldEps.getD j (0 : UInt32) = ep →
      (oldKs.getD j HExpr.dummy).Wf ∧
      P (oldKs.getD j HExpr.dummy) ((oldOffs.getD j (0 : UInt32)) >>> (1 : UInt32)).toNat
        (if ((oldOffs.getD j (0 : UInt32)) &&& (1 : UInt32)) != (0 : UInt32)
         then oldVs.getD j HExpr.dummy else oldKs.getD j HExpr.dummy)
        (((oldOffs.getD j (0 : UInt32)) &&& (1 : UInt32)) != (0 : UInt32))) :
    ∀ fuel i {dst : SubstMemo md}, dst.OpOk P → dst.curEpoch = ep →
      (SubstMemo.rehashLoop oldEps oldHs oldOffs oldKs oldVs ep fuel i dst).OpOk P
  | 0, _, _, hok, _ => hok
  | fuel + 1, i, dst, hok, hep => by
    unfold SubstMemo.rehashLoop
    by_cases hmatch : (oldEps.getD i (0 : UInt32) == ep) = true
    · rw [ite_eq_left hmatch]
      obtain ⟨hk, hp⟩ := hold i (beq_iff_eq.mp hmatch)
      have hp' : P (oldKs.getD i HExpr.dummy) ((oldOffs.getD i (0 : UInt32)) >>> (1 : UInt32)).toNat
          (if ((oldOffs.getD i (0 : UInt32)) &&& (1 : UInt32)) != (0 : UInt32) then
            (if ((oldOffs.getD i (0 : UInt32)) &&& (1 : UInt32)) == (0 : UInt32) then HExpr.dummy
             else oldVs.getD i HExpr.dummy)
           else oldKs.getD i HExpr.dummy)
          (((oldOffs.getD i (0 : UInt32)) &&& (1 : UInt32)) != (0 : UInt32)) := by
        by_cases hfl : ((oldOffs.getD i (0 : UInt32) &&& (1 : UInt32)) == (0 : UInt32)) = true
        · have hne : ((oldOffs.getD i (0 : UInt32) &&& (1 : UInt32)) != (0 : UInt32)) = false := by
            change (!((oldOffs.getD i (0 : UInt32) &&& (1 : UInt32)) == (0 : UInt32))) = false; rw [hfl]; rfl
          simpa only [hne, Bool.false_eq_true, ↓reduceIte] using hp
        · have hne : ((oldOffs.getD i (0 : UInt32) &&& (1 : UInt32)) != (0 : UInt32)) = true := by
            change (!((oldOffs.getD i (0 : UInt32) &&& (1 : UInt32)) == (0 : UInt32))) = true; rw [Bool.eq_false_iff.mpr hfl]; rfl
          simpa only [hne, hfl, Bool.false_eq_true, ↓reduceIte] using hp
      obtain ⟨hok1, hep1⟩ := SubstMemo.rehashPut_opOk hok _ _ hk hp'
      exact SubstMemo.rehashLoop_opOk oldEps oldHs oldOffs oldKs oldVs ep hold fuel (i + 1) hok1 (hep1.trans hep)
    · rw [ite_eq_right hmatch]
      exact SubstMemo.rehashLoop_opOk oldEps oldHs oldOffs oldKs oldVs ep hold fuel (i + 1) hok hep

theorem SubstMemo.setFlag_opOk {md : Mode} {P : HExpr md → Nat → HExpr md → Bool → Prop}
    {sm : SubstMemo md} (hok : sm.OpOk P) {e v : HExpr md} {d : Nat} {ch : Bool}
    (he : e.Wf) (hp : P e d (if ch then v else e) ch) : (sm.setFlag e d v ch).OpOk P := by
  unfold SubstMemo.setFlag
  by_cases hd : Nat.blt d 1073741824 = true
  · rw [ite_eq_left hd]
    have hdLt : d < 1073741824 := Nat.le_of_ble_eq_true hd
    rcases sm with ⟨eps, hs, offs, ks, vs, ep, m, lv⟩
    obtain ⟨⟨hsz0, hsz1, hsz2, hsz3, hsz4, hle⟩, hepNe, hall⟩ := hok
    dsimp only at hsz0 hsz1 hsz2 hsz3 hsz4 hle hepNe hall ⊢
    let ow : UInt32 := (UInt32.ofNat d <<< (1 : UInt32)) ||| (if ch then (1 : UInt32) else (0 : UInt32))
    have howD : (ow >>> (1 : UInt32)).toNat = d := by
      dsimp only [ow]; rw [u32_pack_offset_shr hdLt ch]; exact Nat.mod_eq_of_lt (by omega)
    have howFl : ((ow &&& (1 : UInt32)) != (0 : UInt32)) = ch := u32_pack_offset_flag hdLt ch
    by_cases hgrow : (Nat.ble (m.toNat + 1) (lv.toNat * 2) && Nat.blt (m.toNat + 1) 131072) = true
    · rw [ite_eq_left hgrow]
      simp only [Bool.and_eq_true] at hgrow
      have hcapLt : m.toNat + 1 < 131072 := Nat.le_of_ble_eq_true hgrow.2
      have hnewMask : (UInt32.ofNat ((m.toNat + 1) * 2 - 1)).toNat + 1 = (m.toNat + 1) * 2 := by
        have : (UInt32.ofNat ((m.toNat + 1) * 2 - 1)).toNat = (m.toNat + 1) * 2 - 1 :=
          Nat.mod_eq_of_lt (by omega)
        omega
      have hdst0 : SubstMemo.OpOk P {
          epochs := cfMkFillU32A ((m.toNat + 1) * 2) (0 : UInt32)
          hashes := cfMkFillU32B ((m.toNat + 1) * 2) (0 : UInt32)
          offsets := cfMkFillU32C ((m.toNat + 1) * 2) (0 : UInt32)
          keys := cfMkFillHExprA ((m.toNat + 1) * 2)
          vals := cfMkFillHExprB ((m.toNat + 1) * 2)
          curEpoch := ep
          mask := UInt32.ofNat ((m.toNat + 1) * 2 - 1)
          live := (0 : UInt32) } :=
        ⟨⟨by rw [cfMkFillU32A_size, hnewMask],
          by rw [cfMkFillU32A_size, cfMkFillU32B_size],
          by rw [cfMkFillU32B_size, cfMkFillU32C_size],
          by rw [cfMkFillU32C_size, cfMkFillHExprA_size],
          by rw [cfMkFillHExprA_size, cfMkFillHExprB_size],
          fun i => by rw [cfMkFillU32A_getD]; exact Nat.zero_le _⟩,
         hepNe,
         fun i heq => by rw [cfMkFillU32A_getD] at heq; exact absurd heq.symm hepNe⟩
      have hdst1 := SubstMemo.rehashLoop_opOk eps hs offs ks vs ep hall (m.toNat + 1) 0 hdst0 rfl
      exact (SubstMemo.rehashPut_opOk hdst1 _ ow he (by rw [howD, howFl]; exact hp)).1
    · rw [ite_eq_right hgrow]
      have hput := SubstMemo.rehashPut_opOk (P := P)
        (dst := ⟨eps, hs, offs, ks, vs, ep, m, lv⟩) ⟨⟨hsz0, hsz1, hsz2, hsz3, hsz4, hle⟩, hepNe, hall⟩
        (hNonZeroHash32 (hMixHash e.hash (UInt32.ofNat d).toUInt64)) ow
        he (by rw [howD, howFl]; exact hp)
      have hvsEq : ∀ idx, (if ch then vs.setIfInBounds idx v else vs) =
          (if (ow &&& (1 : UInt32)) == (0 : UInt32) then vs else vs.setIfInBounds idx v) := fun idx => by
        have hfl0 : ((ow &&& (1 : UInt32)) == (0 : UInt32)) = !ch := by
          cases hc : ((ow &&& (1 : UInt32)) == (0 : UInt32)) <;>
            simp [bne, hc] at howFl <;> simp [howFl.symm]
        rw [hfl0]; cases ch <;> rfl
      have hput1 := hput.1
      unfold SubstMemo.rehashPut at hput1
      dsimp only at hput1 ⊢
      rw [hvsEq]
      exact hput1
  · rw [ite_eq_right hd]; exact hok

theorem SubstMemo.setFlagSized_opOk {md : Mode} {P : HExpr md → Nat → HExpr md → Bool → Prop}
    {sm : SubstMemo md} (hok : sm.OpOk P) {e v : HExpr md} {d : Nat} {ch : Bool}
    (he : e.Wf) (hp : P e d (if ch then v else e) ch) : (sm.setFlagSized e d v ch).OpOk P := by
  unfold SubstMemo.setFlagSized
  split
  · exact hok
  · exact sm.setFlag_opOk hok he hp

theorem SubstMemo.set_opOk {md : Mode} {P : HExpr md → Nat → HExpr md → Bool → Prop}
    {sm : SubstMemo md} (hok : sm.OpOk P) {e v : HExpr md} {d : Nat}
    (he : e.Wf) (hp : P e d e false) : (sm.set e d v).OpOk P :=
  sm.setFlag_opOk hok he hp

/-! ## Section 6: `CheckCache.Ok` and monotonic environment weakening -/

/-- Exact predicate for `whnfCoreC` and `whnfC` entries. -/
@[expose] def RedCacheRel {md : Mode} (env : Env md) (k v : HExpr md) : Prop :=
  Rules.Red env (fvarBoundDeep k.toExpr) k.toExpr v.toExpr ∧
  fvarBoundDeep v.toExpr ≤ fvarBoundDeep k.toExpr ∧
  v.toExpr.constsResolve env = true

/-- Exact predicate for `inferC` (`.full`) and `inferIOC` (`.io`) entries. -/
@[expose] def InferCacheRel {md : Mode} (env : Env md) (g : Grade) (k v : HExpr md) : Prop :=
  Rules.Infer env g (fvarBoundDeep k.toExpr) k.toExpr v.toExpr ∧
  fvarBoundDeep v.toExpr ≤ fvarBoundDeep k.toExpr ∧
  v.toExpr.constsResolve env = true

/-- Exact predicate for `constTyC` entries. -/
@[expose] def ConstTyRel {md : Mode} (env : Env md) (k : Key md) (us : List Level) (v : HExpr md) : Prop :=
  ∃ ci : ConstantInfo md,
    env.find? k = some ci ∧
    ci.isTowerEntry = false ∧
    v.toExpr = ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us ∧
    v.toExpr.constsResolve env = true

/-- Exact predicate for `constValC` entries (definitions only). -/
@[expose] def ConstValRel {md : Mode} (env : Env md) (k : Key md) (us : List Level) (v : HExpr md) : Prop :=
  ∃ (cv : ConstantVal md) (val : Expr md) (hint : ReducibilityHint),
    env.find? k = some (.defnInfo cv val hint) ∧
    v.toExpr = val.instantiateLevelParams cv.levelParams us ∧
    v.toExpr.constsResolve env = true

/-- Exact predicate for `ruleBodyC` entries. -/
@[expose] def RuleBodyRel {md : Mode} (env : Env md) (rk ck : Key md) (us : List Level)
    (v : HExpr md) : Prop :=
  ∃ (cv : ConstantVal md) (mI rP : Nat) (rules : List (RecRule md)) (rl : RecRule md),
    env.find? rk = some (.recInfo cv mI rP rules) ∧
    findRecRuleByCtor ck rules = some rl ∧
    v.toExpr = rl.rhs.instantiateLevelParams cv.levelParams us ∧
    v.toExpr.constsResolve env = true

/-- Master cache soundness invariant for `CheckCache md` against prefix environment `env`. -/
structure CheckCache.Ok {md : Mode} (env : Env md) (c : CheckCache md) : Prop where
  whnfCoreOk      : c.whnfCoreC.Sound (RedCacheRel env)
  whnfCoreCheapOk : c.whnfCoreCheapC.Sound (RedCacheRel env)
  whnfOk          : c.whnfC.Sound (RedCacheRel env)
  inferOk         : c.inferC.Sound (InferCacheRel env .full)
  inferIOOk       : c.inferIOC.Sound (InferCacheRel env .io)
  annotOk         : c.annotC.Sound env
  defeqOk         : c.defeqC.Sound env
  lvlEquivOk      : c.lvlEquivC.Sound
  constTyOk       : c.constTyC.Sound (ConstTyRel env)
  constValOk      : c.constValC.Sound (ConstValRel env)
  ruleBodyOk      : c.ruleBodyC.Sound (RuleBodyRel env)
  substOk         : c.substM.BaseInv
  internOk        : c.internC.Wf

theorem CheckCache.Ok.empty {md : Mode} (env : Env md)
    {whnfCap inferCap defeqCap constCap : Nat} :
    (CheckCache.empty (md := md) whnfCap inferCap defeqCap constCap).Ok env where
  whnfCoreOk      := ExprCache.empty_sound _ _
  whnfCoreCheapOk := ExprCache.empty_sound _ _
  whnfOk          := ExprCache.empty_sound _ _
  inferOk         := ExprCache.empty_sound _ _
  inferIOOk       := ExprCache.empty_sound _ _
  annotOk         := AnnotCache.empty_sound _ _
  defeqOk         := DefEqCache.empty_sound _ _
  lvlEquivOk      := LvlEquivCache.empty_sound _
  constTyOk       := ConstInstCache.empty_sound _ _
  constValOk      := ConstInstCache.empty_sound _ _
  ruleBodyOk      := RuleBodyCache.empty_sound _ _
  substOk         := SubstMemo.empty_baseInv (by split <;> (try rename_i h; have := Nat.le_of_ble_eq_true h) <;> omega)
  internOk        := InternCache.empty_wf _

/-- Monotonic environment weakening of `CheckCache.Ok`: a warm cache checked against
`env` remains 100% sound in any extension `env'` (`EnvExt env env'`, zero cache flushing!). -/
theorem CheckCache.Ok.weaken {md : Mode} {env env' : Env md} {c : CheckCache md}
    (hext : EnvExt env env') (hc : c.Ok env) : c.Ok env' where
  whnfCoreOk      := hc.whnfCoreOk.mono fun _ _ _ _ ⟨hred, hfv, hcr⟩ =>
    ⟨Rules.Red.weaken hext hred, hfv, expr_constsResolve_mono hext hcr⟩
  whnfCoreCheapOk := hc.whnfCoreCheapOk.mono fun _ _ _ _ ⟨hred, hfv, hcr⟩ =>
    ⟨Rules.Red.weaken hext hred, hfv, expr_constsResolve_mono hext hcr⟩
  whnfOk          := hc.whnfOk.mono fun _ _ _ _ ⟨hred, hfv, hcr⟩ =>
    ⟨Rules.Red.weaken hext hred, hfv, expr_constsResolve_mono hext hcr⟩
  inferOk         := hc.inferOk.mono fun _ _ _ _ ⟨hinf, hfv, hcr⟩ =>
    ⟨Rules.Infer.weaken hext hinf, hfv, expr_constsResolve_mono hext hcr⟩
  inferIOOk       := hc.inferIOOk.mono fun _ _ _ _ ⟨hinf, hfv, hcr⟩ =>
    ⟨Rules.Infer.weaken hext hinf, hfv, expr_constsResolve_mono hext hcr⟩
  annotOk         := hc.annotOk.weaken hext
  defeqOk         := hc.defeqOk.weaken hext
  lvlEquivOk      := hc.lvlEquivOk
  constTyOk       := hc.constTyOk.mono fun _ _ _ _ ⟨ci, hf, ht, heq, hcr⟩ =>
    ⟨ci, hext.find hf, ht, heq, expr_constsResolve_mono hext hcr⟩
  constValOk      := hc.constValOk.mono fun _ _ _ _ ⟨cv, val, hint, hf, heq, hcr⟩ =>
    ⟨cv, val, hint, hext.find hf, heq, expr_constsResolve_mono hext hcr⟩
  ruleBodyOk      := hc.ruleBodyOk.mono fun _ _ _ _ _ ⟨cv, mI, rP, rules, rl, hf, hrl, heq, hcr⟩ =>
    ⟨cv, mI, rP, rules, rl, hext.find hf, hrl, heq, expr_constsResolve_mono hext hcr⟩
  substOk         := hc.substOk
  internOk        := hc.internOk

theorem CheckCache.Ok.bumpIntern {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) : c.bumpIntern.Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  exact ⟨ExprCache.maybeReset_sound 65536 hc.whnfCoreOk,
    ExprCache.maybeReset_sound 32768 hc.whnfCoreCheapOk,
    ExprCache.maybeReset_sound 65536 hc.whnfOk,
    ExprCache.maybeReset_sound 65536 hc.inferOk,
    ExprCache.maybeReset_sound 32768 hc.inferIOOk,
    AnnotCache.maybeReset_sound 32768 hc.annotOk,
    DefEqCache.maybeReset_sound 65536 hc.defeqOk,
    hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk,
    SubstMemo.shrinkIfBig_baseInv hc.substOk,
    InternCache.bump_wf hc.internOk⟩

theorem CheckCache.Ok.setWhnfCore {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {e v : HExpr md} (he : e.Wf) (hv : v.Wf) (hp : RedCacheRel env e v) :
    (c.setWhnfCore e v).Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  exact ⟨ExprCache.set_sound hc.whnfCoreOk he hv hp, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk,
    hc.inferIOOk, hc.annotOk, hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk,
    hc.ruleBodyOk, hc.substOk, hc.internOk⟩

theorem CheckCache.Ok.setWhnfCoreCheap {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {e v : HExpr md} (he : e.Wf) (hv : v.Wf) (hp : RedCacheRel env e v) :
    (c.setWhnfCoreCheap e v).Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  exact ⟨hc.whnfCoreOk, ExprCache.set_sound hc.whnfCoreCheapOk he hv hp, hc.whnfOk, hc.inferOk,
    hc.inferIOOk, hc.annotOk, hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk,
    hc.ruleBodyOk, hc.substOk, hc.internOk⟩

theorem CheckCache.exprCacheSetList_sound {md : Mode} {P : HExpr md → HExpr md → Prop}
    {v : HExpr md} (hv : v.Wf) :
    ∀ {ks : List (HExpr md)} {m : ExprCache md},
      m.Sound P → (∀ k ∈ ks, k.Wf ∧ P k v) →
      (CheckCache.exprCacheSetList v ks m).Sound P
  | [], _, hm, _ => hm
  | k :: ks, m, hm, hall => by
    unfold CheckCache.exprCacheSetList
    have ⟨hk, hp⟩ := hall k (List.mem_cons_self ..)
    exact CheckCache.exprCacheSetList_sound hv (ExprCache.set_sound hm hk hv hp)
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))

theorem CheckCache.Ok.storeWhnfCoreChain {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {pend pendC : List (HExpr md)} {v : HExpr md} (hv : v.Wf)
    (hp : ∀ k ∈ pend, k.Wf ∧ RedCacheRel env k v)
    (hpC : ∀ k ∈ pendC, k.Wf ∧ RedCacheRel env k v) :
    (c.storeWhnfCoreChain pend pendC v).Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  exact ⟨CheckCache.exprCacheSetList_sound hv hc.whnfCoreOk hp,
    CheckCache.exprCacheSetList_sound hv hc.whnfCoreCheapOk hpC,
    hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk, hc.defeqOk, hc.lvlEquivOk,
    hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hc.substOk, hc.internOk⟩

theorem CheckCache.Ok.storeWhnfChain {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {pend : List (HExpr md)} {v : HExpr md} (hv : v.Wf)
    (hp : ∀ k ∈ pend, k.Wf ∧ RedCacheRel env k v) :
    (c.storeWhnfChain pend v).Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  exact ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk,
    CheckCache.exprCacheSetList_sound hv hc.whnfOk hp,
    hc.inferOk, hc.inferIOOk, hc.annotOk, hc.defeqOk, hc.lvlEquivOk,
    hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hc.substOk, hc.internOk⟩

theorem CheckCache.Ok.setWhnf {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {e v : HExpr md} (he : e.Wf) (hv : v.Wf) (hp : RedCacheRel env e v) :
    (c.setWhnf e v).Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  exact ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, ExprCache.set_sound hc.whnfOk he hv hp, hc.inferOk,
    hc.inferIOOk, hc.annotOk, hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk,
    hc.ruleBodyOk, hc.substOk, hc.internOk⟩

theorem CheckCache.Ok.setInfer {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {e v : HExpr md} (he : e.Wf) (hv : v.Wf) (hp : InferCacheRel env .full e v) :
    (c.setInfer e v).Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  exact ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, ExprCache.set_sound hc.inferOk he hv hp,
    hc.inferIOOk, hc.annotOk, hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk,
    hc.ruleBodyOk, hc.substOk, hc.internOk⟩

theorem CheckCache.Ok.setInferIO {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {e v : HExpr md} (he : e.Wf) (hv : v.Wf) (hp : InferCacheRel env .io e v) :
    (c.setInferIO e v).Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  exact ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk,
    ExprCache.set_sound hc.inferIOOk he hv hp, hc.annotOk, hc.defeqOk, hc.lvlEquivOk,
    hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hc.substOk, hc.internOk⟩

theorem CheckCache.Ok.setAnnot {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {e v : HExpr md} {ch : Bool} (he : e.Wf) (hv : v.Wf)
    (han : Rules.Annot (fvarBoundDeep e.toExpr) e.toExpr v.toExpr)
    (hfv : fvarBoundDeep v.toExpr ≤ fvarBoundDeep e.toExpr)
    (hcr : v.toExpr.constsResolve env = true) (hch : ch = false → v = e) :
    (c.setAnnot e v ch).Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  exact ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk,
    AnnotCache.set_sound hc.annotOk he hv han hfv hcr hch,
    hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hc.substOk, hc.internOk⟩

theorem CheckCache.Ok.setDefeq {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {a b : HExpr md} {res : Bool} (ha : a.Wf) (hb : b.Wf)
    (hde : res = true →
      Rules.DefEq env (max (fvarBoundDeep a.toExpr) (fvarBoundDeep b.toExpr)) a.toExpr b.toExpr) :
    (c.setDefeq a b res).Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  exact ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
    DefEqCache.set_sound hc.defeqOk ha hb hde,
    hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hc.substOk, hc.internOk⟩

theorem CheckCache.Ok.setLvlEquiv {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {u v : Level} {res : Bool}
    (heq : res = true → ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v) :
    (c.setLvlEquiv u v res).Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  exact ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
    hc.defeqOk, LvlEquivCache.set_sound hc.lvlEquivOk heq,
    hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hc.substOk, hc.internOk⟩

theorem CheckCache.Ok.setConstTy {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {k : Key md} {us : List Level} {v : HExpr md}
    (hv : v.Wf) (hp : ConstTyRel env k us v) :
    (c.setConstTy k us v).Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  exact ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
    hc.defeqOk, hc.lvlEquivOk, ConstInstCache.set_sound hc.constTyOk hv hp, hc.constValOk,
    hc.ruleBodyOk, hc.substOk, hc.internOk⟩

theorem CheckCache.Ok.setConstVal {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {k : Key md} {us : List Level} {v : HExpr md}
    (hv : v.Wf) (hp : ConstValRel env k us v) :
    (c.setConstVal k us v).Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  exact ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
    hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, ConstInstCache.set_sound hc.constValOk hv hp,
    hc.ruleBodyOk, hc.substOk, hc.internOk⟩

theorem CheckCache.Ok.setRuleBody {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {rk ck : Key md} {us : List Level} {v : HExpr md}
    (hv : v.Wf) (hp : RuleBodyRel env rk ck us v) :
    (c.setRuleBody rk ck us v).Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  exact ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
    hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk,
    RuleBodyCache.set_sound hc.ruleBodyOk hv hp, hc.substOk, hc.internOk⟩

/-! ### 6.1 Depth-lifting helpers for cache hits (`fvarBoundDeep ≤ k ≤ depth`) -/

theorem renFV_lift_of_fvarBoundDeep_le {p g : Nat} :
    ∀ {e : Expr md}, fvarBoundDeep e ≤ p →
      e.renFV (fun i => if i < p then i else i + g) = e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar idx ty, h => by
    dsimp only [fvarBoundDeep] at h
    have hlt : idx < p := by omega
    have hty : fvarBoundDeep ty ≤ p := by omega
    show Expr.fvar (if idx < p then idx else idx + g) (ty.renFV _) = _
    rw [ite_eq_left hlt, renFV_lift_of_fvarBoundDeep_le hty]
  | .app f a, h => by
    dsimp only [fvarBoundDeep] at h
    simp only [Expr.renFV, renFV_lift_of_fvarBoundDeep_le (by omega : fvarBoundDeep f ≤ p),
      renFV_lift_of_fvarBoundDeep_le (by omega : fvarBoundDeep a ≤ p)]
  | .lam ty b _, h | .forallE ty b _, h => by
    dsimp only [fvarBoundDeep] at h
    simp only [Expr.renFV, renFV_lift_of_fvarBoundDeep_le (by omega : fvarBoundDeep ty ≤ p),
      renFV_lift_of_fvarBoundDeep_le (by omega : fvarBoundDeep b ≤ p)]
  | .letE ty v b _, h => by
    dsimp only [fvarBoundDeep] at h
    simp only [Expr.renFV, renFV_lift_of_fvarBoundDeep_le (by omega : fvarBoundDeep ty ≤ p),
      renFV_lift_of_fvarBoundDeep_le (by omega : fvarBoundDeep v ≤ p),
      renFV_lift_of_fvarBoundDeep_le (by omega : fvarBoundDeep b ≤ p)]
  | .proj _ _ e, h => by
    dsimp only [fvarBoundDeep] at h
    simp only [Expr.renFV, renFV_lift_of_fvarBoundDeep_le h]

theorem Red.lift_fvarBound {md : Mode} {env : Env md} (hSC : StoreClosed env)
    {k depth : Nat} {e e' : Expr md} (hle : k ≤ depth)
    (he : fvarBoundDeep e ≤ k) (he' : fvarBoundDeep e' ≤ k)
    (hr : Rules.Red env k e e') : Rules.Red env depth e e' := by
  have h1 := Rules.Red.lift (EnvExt.refl env) hSC (p := k) (g := depth - k) hr
  rw [Nat.add_sub_of_le hle, renFV_lift_of_fvarBoundDeep_le he,
      renFV_lift_of_fvarBoundDeep_le he'] at h1
  exact h1

theorem Infer.lift_fvarBound {md : Mode} {env : Env md} (hSC : StoreClosed env)
    {g : Grade} {k depth : Nat} {e t : Expr md} (hle : k ≤ depth)
    (he : fvarBoundDeep e ≤ k) (ht : fvarBoundDeep t ≤ k)
    (hi : Rules.Infer env g k e t) : Rules.Infer env g depth e t := by
  have h1 := Rules.Infer.lift (EnvExt.refl env) hSC (p := k) (g := depth - k) hi
  rw [Nat.add_sub_of_le hle, renFV_lift_of_fvarBoundDeep_le he,
      renFV_lift_of_fvarBoundDeep_le ht] at h1
  exact h1

theorem DefEq.lift_fvarBound {md : Mode} {env : Env md} (hSC : StoreClosed env)
    {k depth : Nat} {a b : Expr md} (hle : k ≤ depth)
    (ha : fvarBoundDeep a ≤ k) (hb : fvarBoundDeep b ≤ k)
    (hd : Rules.DefEq env k a b) : Rules.DefEq env depth a b := by
  have h1 := Rules.DefEq.lift (EnvExt.refl env) hSC (p := k) (g := depth - k) hd
  rw [Nat.add_sub_of_le hle, renFV_lift_of_fvarBoundDeep_le ha,
      renFV_lift_of_fvarBoundDeep_le hb] at h1
  exact h1

theorem Annot.lift_fvarBound {md : Mode} {k depth : Nat} {e e' : Expr md} (hle : k ≤ depth)
    (he : fvarBoundDeep e ≤ k) (he' : fvarBoundDeep e' ≤ k)
    (ha : Rules.Annot k e e') : Rules.Annot depth e e' := by
  -- `Annot` lifts along `k → k + (depth - k)` preserving all fvars `< k` verbatim.
  have hren : ∀ {d : Nat} {x y : Expr md}, Rules.Annot d x y →
      k ≤ d →
      Rules.Annot (d + (depth - k)) (x.renFV (fun i => if i < k then i else i + (depth - k)))
        (y.renFV (fun i => if i < k then i else i + (depth - k))) := by
    intro d x y h
    induction h with
    | bvar => intro _; exact .bvar
    | fvar hlt =>
      intro hkd
      rename_i idx ty
      show Rules.Annot _ (.fvar (if idx < k then idx else idx + (depth - k)) _)
        (.fvar (if idx < k then idx else idx + (depth - k)) _)
      by_cases hk : idx < k
      · rw [ite_eq_left hk]; exact .fvar (by omega)
      · rw [ite_eq_right hk]; exact .fvar (by omega)
    | sort => intro _; exact .sort
    | const => intro _; exact .const
    | lit => intro _; exact .lit
    | app _ _ ihf iha => intro hkd; exact .app (ihf hkd) (iha hkd)
    | forallE _ _ iht ihb =>
      intro hkd
      rename_i d₀ ty body ty' body' mb pw _ _
      have h1 := iht hkd
      have h2 := ihb (by omega)
      rw [Expr.renFV_instantiate1] at h2
      have hge : ¬ (d₀ < k) := by omega
      have hfv : (Expr.fvar d₀ ty').renFV (fun i => if i < k then i else i + (depth - k)) =
          .fvar (d₀ + (depth - k)) (ty'.renFV (fun i => if i < k then i else i + (depth - k))) := by
        show Expr.fvar (if d₀ < k then d₀ else d₀ + (depth - k)) _ = _
        rw [ite_eq_right hge]
      rw [hfv] at h2
      have hadd : d₀ + 1 + (depth - k) = d₀ + (depth - k) + 1 := by omega
      rw [hadd] at h2
      simp only [Expr.renFV]
      have hinj : ∀ {a b : Nat},
          (if a < k then a else a + (depth - k)) = (if b < k then b else b + (depth - k)) → a = b := by
        intro a b heq
        by_cases ha' : a < k <;> by_cases hb' : b < k <;> simp [ha', hb'] at heq <;> omega
      rw [Expr.renFV_abstract1 hinj]
      show Rules.Annot _ _ (.forallE _ ((body'.renFV _).abstract1 (if d₀ < k then d₀ else d₀ + (depth - k)) 0) _)
      rw [ite_eq_right hge]
      exact .forallE h1 h2
    | lam _ _ iht ihb =>
      intro hkd
      rename_i d₀ ty body ty' body' mb pw _ _
      have h1 := iht hkd
      have h2 := ihb (by omega)
      rw [Expr.renFV_instantiate1] at h2
      have hge : ¬ (d₀ < k) := by omega
      have hfv : (Expr.fvar d₀ ty').renFV (fun i => if i < k then i else i + (depth - k)) =
          .fvar (d₀ + (depth - k)) (ty'.renFV (fun i => if i < k then i else i + (depth - k))) := by
        show Expr.fvar (if d₀ < k then d₀ else d₀ + (depth - k)) _ = _
        rw [ite_eq_right hge]
      rw [hfv] at h2
      have hadd : d₀ + 1 + (depth - k) = d₀ + (depth - k) + 1 := by omega
      rw [hadd] at h2
      simp only [Expr.renFV]
      have hinj : ∀ {a b : Nat},
          (if a < k then a else a + (depth - k)) = (if b < k then b else b + (depth - k)) → a = b := by
        intro a b heq
        by_cases ha' : a < k <;> by_cases hb' : b < k <;> simp [ha', hb'] at heq <;> omega
      rw [Expr.renFV_abstract1 hinj]
      show Rules.Annot _ _ (.lam _ ((body'.renFV _).abstract1 (if d₀ < k then d₀ else d₀ + (depth - k)) 0) _)
      rw [ite_eq_right hge]
      exact .lam h1 h2
    | proj _ ih => intro hkd; exact .proj (ih hkd)
    | letE _ ih =>
      intro hkd
      have h1 := ih hkd
      rw [Expr.renFV_instantiate1] at h1
      exact .letE h1
    | letE' _ _ ihv ihb =>
      intro hkd
      have h1 := ihv hkd
      have h2 := ihb hkd
      rw [Expr.renFV_instantiate1] at h2
      exact .letE' h1 h2
  have h1 := hren ha (Nat.le_refl k)
  rw [Nat.add_sub_of_le hle, renFV_lift_of_fvarBoundDeep_le he,
      renFV_lift_of_fvarBoundDeep_le he'] at h1
  exact h1

/-- Any output of `Rules.Annot d e e'` is `.letE`-free (`hasLet = false`), enabling
idempotent `out ↦ (out, false)` caching via `annot_self_of_noLet`. -/
theorem Annot.hasLet_false {md : Mode} {d : Nat} {e e' : Expr md} (h : Rules.Annot d e e') :
    (exprMetaFO e').hasLet = false := by
  have habs : ∀ (x : Expr md) (d₀ k : Nat),
      (exprMetaFO x).hasLet = false → (exprMetaFO (x.abstract1 d₀ k)).hasLet = false := by
    intro x
    induction x with
    | bvar _ | sort _ | const _ _ | lit _ => intro _ _ _; rfl
    | fvar idx ty =>
      intro d₀ k _
      simp only [Expr.abstract1]
      split <;> rfl
    | app f a ihf iha =>
      intro d₀ k h
      simp only [exprMetaFO, exprMetaMergeBinFO, Bool.or_eq_false_iff] at h
      simp only [Expr.abstract1, exprMetaFO, exprMetaMergeBinFO, ihf d₀ k h.1, iha d₀ k h.2]; rfl
    | lam ty b _ iht ihb =>
      intro d₀ k h
      simp only [exprMetaFO, exprMetaMergeBinFO, Bool.or_eq_false_iff] at h
      simp only [Expr.abstract1, exprMetaFO, exprMetaMergeBinFO, iht d₀ k h.1, ihb d₀ (k + 1) h.2]; rfl
    | forallE ty b _ iht ihb =>
      intro d₀ k h
      simp only [exprMetaFO, exprMetaMergeBinFO, Bool.or_eq_false_iff] at h
      simp only [Expr.abstract1, exprMetaFO, exprMetaMergeBinFO, iht d₀ k h.1, ihb d₀ (k + 1) h.2]; rfl
    | letE _ _ _ _ => intro _ _ h; exact nomatch h
    | proj _ _ sub ihs =>
      intro d₀ k h
      simp only [Expr.abstract1, exprMetaFO] at h ⊢
      exact ihs d₀ k h
  induction h with
  | bvar | fvar _ | sort | const | lit => rfl
  | app _ _ ihf iha =>
    simp only [exprMetaFO, exprMetaMergeBinFO, ihf, iha]; rfl
  | forallE _ _ iht ihb =>
    simp only [exprMetaFO, exprMetaMergeBinFO, iht, habs _ _ _ ihb]; rfl
  | lam _ _ iht ihb =>
    simp only [exprMetaFO, exprMetaMergeBinFO, iht, habs _ _ _ ihb]; rfl
  | proj _ ih => exact ih
  | letE _ ih => exact ih
  | letE' _ _ _ ihb => exact ihb

theorem Annot.self_of_annot {md : Mode} {d : Nat} {e out : Expr md}
    (ha : Rules.Annot d e out) (hbv : out.bvarBound = 0) :
    Rules.Annot (fvarBoundDeep out) out out :=
  annot_self_of_noLet (Annot.hasLet_false ha) hbv (fvarRange_le_fvarBoundDeep out)

/-! ## Section 7: Exact erasure & `Wf` preservation for `HExpr` substitution, abstraction,
level instantiation, spine helpers, and `CheckCache.*C` -/

private theorem expr_instantiate1_of_bvarBound_le {md : Mode} {v : Expr md} :
    ∀ {e : Expr md} {d : Nat}, e.bvarBound ≤ d → e.instantiate1 v d = e
  | .bvar i, d, h => by
    dsimp only [Expr.bvarBound] at h
    simp only [Expr.instantiate1]
    have h1 : ¬ (i = d) := by omega
    have h2 : ¬ (d < i) := by omega
    simp [h1, h2]
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, d, h => by
    dsimp only [Expr.bvarBound] at h
    simp only [Expr.instantiate1,
      expr_instantiate1_of_bvarBound_le (by omega : f.bvarBound ≤ d),
      expr_instantiate1_of_bvarBound_le (by omega : a.bvarBound ≤ d)]
  | .lam ty b _, d, h | .forallE ty b _, d, h => by
    dsimp only [Expr.bvarBound] at h
    simp only [Expr.instantiate1,
      expr_instantiate1_of_bvarBound_le (by omega : ty.bvarBound ≤ d),
      expr_instantiate1_of_bvarBound_le (by omega : b.bvarBound ≤ d + 1)]
  | .letE ty val b _, d, h => by
    dsimp only [Expr.bvarBound] at h
    simp only [Expr.instantiate1,
      expr_instantiate1_of_bvarBound_le (by omega : ty.bvarBound ≤ d),
      expr_instantiate1_of_bvarBound_le (by omega : val.bvarBound ≤ d),
      expr_instantiate1_of_bvarBound_le (by omega : b.bvarBound ≤ d + 1)]
  | .proj _ _ e, d, h => by
    dsimp only [Expr.bvarBound] at h
    simp only [Expr.instantiate1, expr_instantiate1_of_bvarBound_le h]

private theorem expr_abstract1_of_fvarBoundDeep_le {md : Mode} :
    ∀ {e : Expr md} {d k : Nat}, fvarBoundDeep e ≤ d → e.abstract1 d k = e
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .fvar idx ty, d, k, h => by
    dsimp only [fvarBoundDeep] at h
    simp only [Expr.abstract1]
    have hne : ¬ (idx = d) := by omega
    simp [hne]
  | .app f a, d, k, h => by
    dsimp only [fvarBoundDeep] at h
    simp only [Expr.abstract1,
      expr_abstract1_of_fvarBoundDeep_le (by omega : fvarBoundDeep f ≤ d),
      expr_abstract1_of_fvarBoundDeep_le (by omega : fvarBoundDeep a ≤ d)]
  | .lam ty b _, d, k, h | .forallE ty b _, d, k, h => by
    dsimp only [fvarBoundDeep] at h
    simp only [Expr.abstract1,
      expr_abstract1_of_fvarBoundDeep_le (by omega : fvarBoundDeep ty ≤ d),
      expr_abstract1_of_fvarBoundDeep_le (by omega : fvarBoundDeep b ≤ d)]
  | .letE ty val b _, d, k, h => by
    dsimp only [fvarBoundDeep] at h
    simp only [Expr.abstract1,
      expr_abstract1_of_fvarBoundDeep_le (by omega : fvarBoundDeep ty ≤ d),
      expr_abstract1_of_fvarBoundDeep_le (by omega : fvarBoundDeep val ≤ d),
      expr_abstract1_of_fvarBoundDeep_le (by omega : fvarBoundDeep b ≤ d)]
  | .proj _ _ e, d, k, h => by
    dsimp only [fvarBoundDeep] at h
    simp only [Expr.abstract1, expr_abstract1_of_fvarBoundDeep_le h]

theorem hListNthOpt_spec {md : Mode} :
    ∀ (vs : List (HExpr md)) (i : Nat),
      match hListNthOpt vs i with
      | .hit r => vs[i]? = some r
      | .miss rem => vs.length ≤ i ∧ rem = i - vs.length
  | [], i => ⟨Nat.zero_le _, (Nat.sub_zero i).symm⟩
  | x0 :: xs0, 0 => rfl
  | x0 :: [], k1 + 1 => ⟨by simp, by simp⟩
  | x0 :: x1 :: xs1, 1 => rfl
  | x0 :: x1 :: xs1, k2 + 2 => by
    simpa [hListNthOpt] using hListNthOpt_spec xs1 k2

theorem hListNthOpt_wf {md : Mode} {vs : List (HExpr md)} (hvs : ∀ v ∈ vs, v.Wf)
    {i : Nat} {r : HExpr md} (h : hListNthOpt vs i = .hit r) : r.Wf := by
  have hs := hListNthOpt_spec vs i
  rw [h] at hs
  exact hvs r (List.mem_of_getElem? hs)

theorem hInstBVarList_eq_nthOpt {md : Mode} (d : Nat) :
    ∀ (vs : List (HExpr md)) (i : Nat),
      hInstBVarList d vs i =
        match hListNthOpt vs i with
        | .hit r => r
        | .miss rem => HExpr.mkBVar (d + rem)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: [], _ + 1 => rfl
  | _ :: _ :: _, 1 => rfl
  | _ :: _ :: xs1, k2 + 2 => by
    simpa [hInstBVarList, hListNthOpt] using hInstBVarList_eq_nthOpt d xs1 k2

/-! ### 7.1 `hInst1Go`, `hInst1MemoGo`, `CheckCache.inst1C` -/

theorem hInst1Go_spec {md : Mode} {v : HExpr md} (hv : v.Wf) :
    ∀ (d : Nat) {e : HExpr md}, e.Wf →
      (hInst1Go v d e).Wf ∧ (hInst1Go v d e).toExpr = e.toExpr.instantiate1 v.toExpr d
  | d, e, he => by
    unfold hInst1Go hBVarBoundLe
    by_cases hle : Nat.ble e.bvarBound d = true
    · rw [ite_eq_left hle]
      have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      exact ⟨he, (expr_instantiate1_of_bvarBound_le hbb).symm⟩
    · rw [ite_eq_right hle]
      have hgt : d < e.toExpr.bvarBound := by
        have : ¬ (e.bvarBound ≤ d) := fun h => hle (Nat.ble_eq_true_of_le h)
        rw [he.bvarBound_eq] at this; omega
      cases e with
      | bvar _ _ i =>
        dsimp only [HExpr.toExpr, Expr.bvarBound] at hgt ⊢
        simp only [Expr.instantiate1]
        by_cases heq : Nat.beq i d = true
        · rw [ite_eq_left heq]
          have hi : i = d := Nat.eq_of_beq_eq_true heq
          simp [hi, hv]
        · rw [ite_eq_right heq]
          have hne : i ≠ d := fun h => heq (by rw [h]; exact Nat.beq_refl d)
          have hlt : d < i := by omega
          simp [hne, hlt, HExpr.Wf.bvar]
      | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
        exact ⟨he, rfl⟩
      | app _ _ f a =>
        obtain ⟨hf, ha⟩ := he.inv_app
        obtain ⟨hf1, hf2⟩ := hInst1Go_spec hv d hf
        obtain ⟨ha1, ha2⟩ := hInst1Go_spec hv d ha
        exact ⟨.app hf1 ha1, by simp [HExpr.toExpr, Expr.instantiate1, hf2, ha2]⟩
      | lam _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_lam
        obtain ⟨ht1, ht2⟩ := hInst1Go_spec hv d ht
        obtain ⟨hb1, hb2⟩ := hInst1Go_spec hv (d + 1) hb
        exact ⟨.lam bm ht1 hb1, by simp [HExpr.toExpr, Expr.instantiate1, ht2, hb2]⟩
      | forallE _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_forallE
        obtain ⟨ht1, ht2⟩ := hInst1Go_spec hv d ht
        obtain ⟨hb1, hb2⟩ := hInst1Go_spec hv (d + 1) hb
        exact ⟨.forallE bm ht1 hb1, by simp [HExpr.toExpr, Expr.instantiate1, ht2, hb2]⟩
      | letE _ _ ty val b lm =>
        obtain ⟨ht, hval, hb⟩ := he.inv_letE
        obtain ⟨ht1, ht2⟩ := hInst1Go_spec hv d ht
        obtain ⟨hval1, hval2⟩ := hInst1Go_spec hv d hval
        obtain ⟨hb1, hb2⟩ := hInst1Go_spec hv (d + 1) hb
        exact ⟨.letE lm ht1 hval1 hb1, by simp [HExpr.toExpr, Expr.instantiate1, ht2, hval2, hb2]⟩
      | proj _ _ s i sub =>
        obtain ⟨hs1, hs2⟩ := hInst1Go_spec hv d he.inv_proj
        exact ⟨.proj s i hs1, by simp [HExpr.toExpr, Expr.instantiate1, hs2]⟩

theorem hInst1Go0_eq {md : Mode} (v : HExpr md) :
    ∀ (e : HExpr md), hInst1Go0 v e = hInst1Go v 0 e := by
  intro e
  have hble0 : ∀ x : HExpr md, hBVarBoundLe x 0 = hBVarBoundZero x := fun x => by
    unfold hBVarBoundLe hBVarBoundZero; cases x.bvarBound <;> rfl
  induction e with
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
    conv => lhs; unfold hInst1Go0
    conv => rhs; unfold hInst1Go
    rw [hble0]
  | app _ _ f a ihf iha =>
    conv => lhs; unfold hInst1Go0
    conv => rhs; unfold hInst1Go
    rw [hble0]; dsimp only; split
    · rfl
    · simp only [ihf, iha]
  | lam _ _ ty b bm iht _ =>
    conv => lhs; unfold hInst1Go0
    conv => rhs; unfold hInst1Go
    rw [hble0]; dsimp only; split
    · rfl
    · simp only [iht]
  | forallE _ _ ty b bm iht _ =>
    conv => lhs; unfold hInst1Go0
    conv => rhs; unfold hInst1Go
    rw [hble0]; dsimp only; split
    · rfl
    · simp only [iht]
  | letE _ _ ty val b lm iht ihv _ =>
    conv => lhs; unfold hInst1Go0
    conv => rhs; unfold hInst1Go
    rw [hble0]; dsimp only; split
    · rfl
    · simp only [iht, ihv]
  | proj _ _ s i sub ihs =>
    conv => lhs; unfold hInst1Go0
    conv => rhs; unfold hInst1Go
    rw [hble0]; dsimp only; split
    · rfl
    · simp only [ihs]

theorem hInst1_spec {md : Mode} {v : HExpr md} (hv : v.Wf) (d : Nat) {e : HExpr md} (he : e.Wf) :
    (hInst1 e v d).Wf ∧ (hInst1 e v d).toExpr = e.toExpr.instantiate1 v.toExpr d := by
  unfold hInst1 hBVarBoundZero hBVarBoundLe
  cases d with
  | zero =>
    by_cases h0 : Nat.beq e.bvarBound 0 = true
    · rw [ite_eq_left h0]
      have hbb : e.toExpr.bvarBound ≤ 0 := he.bvarBound_eq ▸ Nat.le_of_eq (Nat.eq_of_beq_eq_true h0)
      exact ⟨he, (expr_instantiate1_of_bvarBound_le hbb).symm⟩
    · rw [ite_eq_right h0, hInst1Go0_eq]; exact hInst1Go_spec hv 0 he
  | succ d' =>
    by_cases hle : Nat.ble e.bvarBound (d' + 1) = true
    · rw [ite_eq_left hle]
      have hbb : e.toExpr.bvarBound ≤ d' + 1 := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      exact ⟨he, (expr_instantiate1_of_bvarBound_le hbb).symm⟩
    · rw [ite_eq_right hle]; exact hInst1Go_spec hv (d' + 1) he

def Inst1Op {md : Mode} (v : HExpr md) (e : HExpr md) (d : Nat) (r : HExpr md)
    (ch : Bool) : Prop :=
  r.Wf ∧ r.toExpr = e.toExpr.instantiate1 v.toExpr d ∧ (ch = false → r = e)

theorem hInst1MemoGo_spec {md : Mode} {v : HExpr md} (hv : v.Wf) :
    ∀ (d : Nat) {e : HExpr md} {sm : SubstMemo md} {ic : InternCache md},
      e.Wf → sm.OpOk (Inst1Op v) → ic.Wf →
      let r := hInst1MemoGo v d e sm ic
      Inst1Op v e d r.val r.changed ∧ r.memo.OpOk (Inst1Op v) ∧ r.intern.Wf
  | d, e, sm, ic, he, hsm, hic => by
    unfold hInst1MemoGo hBVarBoundLe
    by_cases hle : Nat.ble e.bvarBound d = true
    · rw [ite_eq_left hle]
      have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      exact ⟨⟨he, (expr_instantiate1_of_bvarBound_le hbb).symm, fun _ => rfl⟩, hsm, hic⟩
    · rw [ite_eq_right hle]
      by_cases hsmMeta : hIsSmallMeta e.metaW = true
      · rw [ite_eq_left hsmMeta]
        obtain ⟨hwf, hto⟩ := hInst1_spec hv d he
        exact ⟨⟨hwf, hto, fun h => nomatch h⟩, hsm, hic⟩
      rw [ite_eq_right hsmMeta]
      cases e with
      | bvar _ _ i =>
        dsimp only
        by_cases heq : Nat.beq i d = true
        · rw [ite_eq_left heq]
          have hi : i = d := Nat.eq_of_beq_eq_true heq
          exact ⟨⟨hv, by simp [HExpr.toExpr, Expr.instantiate1, hi], fun h => nomatch h⟩, hsm, hic⟩
        · rw [ite_eq_right heq]
          have hne : i ≠ d := fun h => heq (by rw [h]; exact Nat.beq_refl d)
          by_cases hlt : Nat.blt d i = true
          · rw [ite_eq_left hlt]
            have hdi : d < i := Nat.le_of_ble_eq_true hlt
            exact ⟨⟨.bvar (i - 1), by simp [HExpr.toExpr, Expr.instantiate1, hne, hdi],
              fun h => nomatch h⟩, hsm, hic⟩
          · rw [ite_eq_right hlt]
            have hge : ¬ (d < i) := fun h => hlt (Nat.ble_eq_true_of_le h)
            exact ⟨⟨he, by simp [HExpr.toExpr, Expr.instantiate1, hne, hge], fun _ => rfl⟩, hsm, hic⟩
      | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
        exact ⟨⟨he, rfl, fun _ => rfl⟩, hsm, hic⟩
      | app h m f a =>
        dsimp only
        cases hhit : sm.getHitSized (.app h m f a) d with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨hf, ha⟩ := he.inv_app
          obtain ⟨⟨hfWf, hfTo, hfCh⟩, hsm1, hic1⟩ := hInst1MemoGo_spec hv d hf hsm hic
          obtain ⟨⟨haWf, haTo, haCh⟩, hsm2, hic2⟩ := hInst1MemoGo_spec hv d ha hsm1 hic1
          dsimp only
          by_cases hnc : (!(hInst1MemoGo v d f sm ic).changed && !(hInst1MemoGo v d a (hInst1MemoGo v d f sm ic).memo (hInst1MemoGo v d f sm ic).intern).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
            have hfEq := hfCh hnc.1
            have haEq := haCh hnc.2
            have hto : (HExpr.app h m f a).toExpr = (HExpr.app h m f a).toExpr.instantiate1 v.toExpr d := by
              rw [hfEq] at hfTo; rw [haEq] at haTo
              simp [HExpr.toExpr, Expr.instantiate1, ← hfTo, ← haTo]
            have hop : Inst1Op v (.app h m f a) d (.app h m f a) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic3⟩ := InternCache.internApp_spec hic2 hfWf haWf
            have hop : Inst1Op v (.app h m f a) d (HExpr.mkApp _ _) true :=
              ⟨.app hfWf haWf, by simp [HExpr.toExpr, Expr.instantiate1, hfTo, haTo],
                fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | lam h m ty b bm =>
        dsimp only
        cases hhit : sm.getHitSized (.lam h m ty b bm) d with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_lam
          obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := hInst1MemoGo_spec hv d ht hsm hic
          obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm2, hic2⟩ := hInst1MemoGo_spec hv (d + 1) hb hsm1 hic1
          dsimp only
          by_cases hnc : (!(hInst1MemoGo v d ty sm ic).changed && !(hInst1MemoGo v (d + 1) b (hInst1MemoGo v d ty sm ic).memo (hInst1MemoGo v d ty sm ic).intern).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
            have htEq := htCh hnc.1
            have hbEq := hbCh hnc.2
            have hto : (HExpr.lam h m ty b bm).toExpr = (HExpr.lam h m ty b bm).toExpr.instantiate1 v.toExpr d := by
              rw [htEq] at htTo; rw [hbEq] at hbTo
              simp [HExpr.toExpr, Expr.instantiate1, ← htTo, ← hbTo]
            have hop : Inst1Op v (.lam h m ty b bm) d (.lam h m ty b bm) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic3⟩ := InternCache.internLam_spec hic2 bm htWf hbWf
            have hop : Inst1Op v (.lam h m ty b bm) d _ true :=
              ⟨.lam bm htWf hbWf, by simp [HExpr.toExpr, Expr.instantiate1, htTo, hbTo],
                fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | forallE h m ty b bm =>
        dsimp only
        cases hhit : sm.getHitSized (.forallE h m ty b bm) d with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_forallE
          obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := hInst1MemoGo_spec hv d ht hsm hic
          obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm2, hic2⟩ := hInst1MemoGo_spec hv (d + 1) hb hsm1 hic1
          dsimp only
          by_cases hnc : (!(hInst1MemoGo v d ty sm ic).changed && !(hInst1MemoGo v (d + 1) b (hInst1MemoGo v d ty sm ic).memo (hInst1MemoGo v d ty sm ic).intern).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
            have htEq := htCh hnc.1
            have hbEq := hbCh hnc.2
            have hto : (HExpr.forallE h m ty b bm).toExpr = (HExpr.forallE h m ty b bm).toExpr.instantiate1 v.toExpr d := by
              rw [htEq] at htTo; rw [hbEq] at hbTo
              simp [HExpr.toExpr, Expr.instantiate1, ← htTo, ← hbTo]
            have hop : Inst1Op v (.forallE h m ty b bm) d (.forallE h m ty b bm) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic3⟩ := InternCache.internForallE_spec hic2 bm htWf hbWf
            have hop : Inst1Op v (.forallE h m ty b bm) d _ true :=
              ⟨.forallE bm htWf hbWf, by simp [HExpr.toExpr, Expr.instantiate1, htTo, hbTo],
                fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | letE h m ty val b lm =>
        dsimp only
        cases hhit : sm.getHitSized (.letE h m ty val b lm) d with
        | hit val' ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hval, hb⟩ := he.inv_letE
          have h1 := hInst1MemoGo_spec hv d ht hsm hic
          cases hr1 : hInst1MemoGo v d ty sm ic with
          | mk ty' chT sm1 ic1 =>
            rw [hr1] at h1
            obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := h1
            have h2 := hInst1MemoGo_spec hv d hval hsm1 hic1
            cases hr2 : hInst1MemoGo v d val sm1 ic1 with
            | mk val' chV sm2 ic2 =>
              rw [hr2] at h2
              obtain ⟨⟨hvalWf, hvalTo, hvalCh⟩, hsm2, hic2⟩ := h2
              have h3 := hInst1MemoGo_spec hv (d + 1) hb hsm2 hic2
              cases hr3 : hInst1MemoGo v (d + 1) b sm2 ic2 with
              | mk b' chB sm3 ic3 =>
                rw [hr3] at h3
                obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm3, hic3⟩ := h3
                dsimp only
                by_cases hnc : (!chT && !chV && !chB) = true
                · rw [ite_eq_left hnc]
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
                  have htEq := htCh hnc.1.1
                  have hvalEq := hvalCh hnc.1.2
                  have hbEq := hbCh hnc.2
                  have hto : (HExpr.letE h m ty val b lm).toExpr = (HExpr.letE h m ty val b lm).toExpr.instantiate1 v.toExpr d := by
                    rw [htEq] at htTo; rw [hvalEq] at hvalTo; rw [hbEq] at hbTo
                    simp [HExpr.toExpr, Expr.instantiate1, ← htTo, ← hvalTo, ← hbTo]
                  have hop : Inst1Op v (.letE h m ty val b lm) d (.letE h m ty val b lm) false := ⟨he, hto, fun _ => rfl⟩
                  exact ⟨hop, SubstMemo.setFlagSized_opOk hsm3 he hop, hic3⟩
                · rw [ite_eq_right hnc]
                  have hi := InternCache.internLetE_spec hic3 lm htWf hvalWf hbWf
                  cases hres : ic3.internLetE ty' val' b' lm with
                  | mk res ic4 =>
                    rw [hres] at hi; dsimp only at hi
                    obtain ⟨hvalEq, hic4⟩ := hi
                    have hop : Inst1Op v (.letE h m ty val b lm) d res true := by
                      rw [hvalEq]
                      exact ⟨.letE lm htWf hvalWf hbWf,
                        by simp [HExpr.toExpr, Expr.instantiate1, htTo, hvalTo, hbTo],
                        fun h => nomatch h⟩
                    exact ⟨hop, SubstMemo.setFlagSized_opOk hsm3 he hop, hic4⟩
      | proj h m s i sub =>
        dsimp only
        cases hhit : sm.getHitSized (.proj h m s i sub) d with
        | hit val' ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨⟨hsWf, hsTo, hsCh⟩, hsm1, hic1⟩ := hInst1MemoGo_spec hv d he.inv_proj hsm hic
          dsimp only
          by_cases hnc : (!(hInst1MemoGo v d sub sm ic).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.not_eq_true'] at hnc
            have hsEq := hsCh hnc
            have hto : (HExpr.proj h m s i sub).toExpr = (HExpr.proj h m s i sub).toExpr.instantiate1 v.toExpr d := by
              rw [hsEq] at hsTo
              simp [HExpr.toExpr, Expr.instantiate1, ← hsTo]
            have hop : Inst1Op v (.proj h m s i sub) d (.proj h m s i sub) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic1⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic2⟩ := InternCache.internProj_spec hic1 s i hsWf
            have hop : Inst1Op v (.proj h m s i sub) d _ true :=
              ⟨.proj s i hsWf, by simp [HExpr.toExpr, Expr.instantiate1, hsTo],
                fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic2⟩

theorem CheckCache.inst1C_spec {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {e v : HExpr md} (he : e.Wf) (hv : v.Wf) (d : Nat) :
    let r := c.inst1C e v d
    r.val.Wf ∧ r.val.toExpr = e.toExpr.instantiate1 v.toExpr d ∧ r.cache.Ok env := by
  unfold CheckCache.inst1C hBVarBoundLe
  by_cases hle : Nat.ble e.bvarBound d = true
  · rw [ite_eq_left hle]
    have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
    exact ⟨he, (expr_instantiate1_of_bvarBound_le hbb).symm, hc⟩
  · rw [ite_eq_right hle]
    by_cases hsm : hIsSmallMeta e.metaW = true
    · rw [ite_eq_left hsm]
      obtain ⟨hwf, hto⟩ := hInst1_spec hv d he
      exact ⟨hwf, hto, hc⟩
    · rw [ite_eq_right hsm]
      cases e with
      | bvar _ _ i =>
        dsimp only
        by_cases heq : Nat.beq i d = true
        · rw [ite_eq_left heq]
          have hi : i = d := Nat.eq_of_beq_eq_true heq
          exact ⟨hv, by simp [HExpr.toExpr, Expr.instantiate1, hi], hc⟩
        · rw [ite_eq_right heq]
          have hne : i ≠ d := fun h => heq (by rw [h]; exact Nat.beq_refl d)
          by_cases hlt : Nat.blt d i = true
          · rw [ite_eq_left hlt]
            have hdi : d < i := Nat.le_of_ble_eq_true hlt
            exact ⟨.bvar (i - 1), by simp [HExpr.toExpr, Expr.instantiate1, hne, hdi], hc⟩
          · rw [ite_eq_right hlt]
            have hge : ¬ (d < i) := fun h => hlt (Nat.ble_eq_true_of_le h)
            exact ⟨he, by simp [HExpr.toExpr, Expr.instantiate1, hne, hge], hc⟩
      | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
        exact ⟨he, rfl, hc⟩
      | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ =>
        rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
        have hop0 := sm.bump_opOk (Inst1Op v) hc.substOk
        obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ := hInst1MemoGo_spec hv d he hop0 hc.internOk
        exact ⟨hwf, hto, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
          hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hsm'.1, hic'⟩⟩

/-! ### 7.2 `CheckCache.intern*C` and `mkAppNC` specs -/

theorem CheckCache.internAppC_spec {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {f a : HExpr md} (hf : f.Wf) (ha : a.Wf) :
    (c.internAppC f a).val = HExpr.mkApp f a ∧ (c.internAppC f a).cache.Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  obtain ⟨hval, hic'⟩ := ic.internApp_spec hc.internOk hf ha
  exact ⟨hval, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
    hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hc.substOk, hic'⟩⟩

theorem CheckCache.internLamC_spec {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {ty b : HExpr md} (bm : BinderMeta) (hty : ty.Wf) (hb : b.Wf) :
    (c.internLamC ty b bm).val = HExpr.mkLam ty b bm ∧ (c.internLamC ty b bm).cache.Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  obtain ⟨hval, hic'⟩ := ic.internLam_spec hc.internOk bm hty hb
  exact ⟨hval, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
    hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hc.substOk, hic'⟩⟩

theorem CheckCache.internForallEC_spec {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {ty b : HExpr md} (bm : BinderMeta) (hty : ty.Wf) (hb : b.Wf) :
    (c.internForallEC ty b bm).val = HExpr.mkForallE ty b bm ∧
    (c.internForallEC ty b bm).cache.Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  obtain ⟨hval, hic'⟩ := ic.internForallE_spec hc.internOk bm hty hb
  exact ⟨hval, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
    hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hc.substOk, hic'⟩⟩

theorem CheckCache.internProjC_spec {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) (s : Key md) (i : Nat) {sub : HExpr md} (hsub : sub.Wf) :
    (c.internProjC s i sub).val = HExpr.mkProj s i sub ∧
    (c.internProjC s i sub).cache.Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  obtain ⟨hval, hic'⟩ := ic.internProj_spec hc.internOk s i hsub
  exact ⟨hval, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
    hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hc.substOk, hic'⟩⟩

theorem CheckCache.internFVarC_spec {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) (idx : Nat) {ty : HExpr md} (hty : ty.Wf) :
    (c.internFVarC idx ty).val = HExpr.mkFVar idx ty ∧
    (c.internFVarC idx ty).cache.Ok env := by
  rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
  obtain ⟨hval, hic'⟩ := ic.internFVar_spec hc.internOk idx hty
  exact ⟨hval, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
    hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hc.substOk, hic'⟩⟩

theorem CheckCache.mkAppNGo_spec {md : Mode} :
    ∀ {f : HExpr md} {args : List (HExpr md)} {ic : InternCache md},
      f.Wf → (∀ a ∈ args, a.Wf) → ic.Wf →
      let r := CheckCache.mkAppNGo f args ic
      r.val.Wf ∧ r.val.toExpr = Expr.mkAppN f.toExpr (args.map HExpr.toExpr) ∧ r.intern.Wf
  | f, [], ic, hf, _, hic => ⟨hf, rfl, hic⟩
  | f, a :: rest, ic, hf, hargs, hic => by
    unfold CheckCache.mkAppNGo
    have ha : a.Wf := hargs a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.Wf := fun x hx => hargs x (List.mem_cons_of_mem _ hx)
    obtain ⟨hval, hic1⟩ := ic.internApp_spec hic hf ha
    dsimp only
    rw [hval]
    exact CheckCache.mkAppNGo_spec (.app hf ha) hrest hic1

theorem CheckCache.mkAppNC_spec {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {f : HExpr md} {args : List (HExpr md)}
    (hf : f.Wf) (hargs : ∀ a ∈ args, a.Wf) :
    let r := c.mkAppNC f args
    r.val.Wf ∧ r.val.toExpr = Expr.mkAppN f.toExpr (args.map HExpr.toExpr) ∧ r.cache.Ok env := by
  unfold CheckCache.mkAppNC
  cases args with
  | nil => exact ⟨hf, rfl, hc⟩
  | cons a rest =>
    rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
    obtain ⟨hwf, hto, hic'⟩ := CheckCache.mkAppNGo_spec hf hargs hc.internOk
    exact ⟨hwf, hto, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
      hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hc.substOk, hic'⟩⟩

theorem hArrRevPrefixToList_spec {md : Mode} (argsRev : Array (HExpr md)) :
    ∀ (rem i : Nat) (acc : List (HExpr md)), i + rem ≤ argsRev.size →
      hArrRevPrefixToList argsRev rem i acc = ((argsRev.toList.drop i).take rem).reverse ++ acc
  | 0, i, acc, _ => by simp [hArrRevPrefixToList]
  | rem + 1, i, acc, hle => by
    unfold hArrRevPrefixToList
    have hi : i < argsRev.size := by omega
    have hgd : argsRev.getD i HExpr.dummy = argsRev.toList[i]'(by rw [Array.length_toList]; exact hi) := by
      simp [Array.getD, hi]
    rw [hgd, hArrRevPrefixToList_spec argsRev rem (i + 1) _ (by omega)]
    have hdrop : argsRev.toList.drop i =
        argsRev.toList[i]'(by rw [Array.length_toList]; exact hi) :: argsRev.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hi)
    rw [hdrop, List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem hArrRevToList_eq {md : Mode} (argsRev : Array (HExpr md)) :
    hArrRevToList argsRev = argsRev.toList.reverse := by
  unfold hArrRevToList
  rw [hArrRevPrefixToList_spec argsRev argsRev.size 0 [] (by omega)]
  simp [List.take_of_length_le]

theorem hArrRevDropFwdToList_eq {md : Mode} (argsRev : Array (HExpr md)) (need : Nat) :
    hArrRevDropFwdToList argsRev need = argsRev.toList.reverse.drop need := by
  unfold hArrRevDropFwdToList
  rw [hArrRevPrefixToList_spec argsRev (argsRev.size - need) 0 [] (by omega)]
  simp only [List.drop_zero, List.append_nil]
  rw [List.drop_reverse, Array.length_toList]

theorem hArrRevTakeFwdToList_eq {md : Mode} (argsRev : Array (HExpr md)) (need : Nat)
    (hle : need ≤ argsRev.size) :
    hArrRevPrefixToList argsRev need (argsRev.size - need) [] = argsRev.toList.reverse.take need := by
  rw [hArrRevPrefixToList_spec argsRev need (argsRev.size - need) [] (by omega)]
  simp only [List.append_nil]
  rw [List.take_reverse, Array.length_toList, List.take_of_length_le (by rw [List.length_drop, Array.length_toList]; omega)]

theorem hArrSliceToListGo_spec {md : Mode} (arr : Array (HExpr md)) (base : Nat) :
    ∀ (rem : Nat) (acc : List (HExpr md)), base + rem ≤ arr.size →
      hArrSliceToListGo arr base rem acc = (arr.toList.drop base).take rem ++ acc
  | 0, acc, _ => by simp [hArrSliceToListGo]
  | rem + 1, acc, hle => by
    unfold hArrSliceToListGo
    have hlt : base + rem < arr.size := by omega
    have hgd : arr.getD (base + rem) HExpr.dummy =
        arr.toList[base + rem]'(by rw [Array.length_toList]; exact hlt) := by
      simp [Array.getD, hlt]
    rw [hgd, hArrSliceToListGo_spec arr base rem _ (by omega)]
    have htake : (arr.toList.drop base).take (rem + 1) =
        (arr.toList.drop base).take rem ++ [arr.toList[base + rem]'(by rw [Array.length_toList]; exact hlt)] := by
      rw [List.take_succ_eq_append_getElem (by rw [List.length_drop, Array.length_toList]; omega),
        List.getElem_drop]
    rw [htake, List.append_assoc, List.singleton_append]

theorem hArrSliceToList_eq {md : Mode} (arr : Array (HExpr md)) (base count : Nat)
    (hle : base + count ≤ arr.size) :
    hArrSliceToList arr base count = (arr.toList.drop base).take count := by
  unfold hArrSliceToList
  rw [hArrSliceToListGo_spec arr base count [] hle, List.append_nil]

theorem CheckCache.mkAppNArrRevGo_spec {md : Mode} (argsRev : Array (HExpr md))
    (hargs : ∀ a ∈ argsRev.toList, a.Wf) :
    ∀ {f : HExpr md} (rem : Nat) {ic : InternCache md},
      rem ≤ argsRev.size → f.Wf → ic.Wf →
      let r := CheckCache.mkAppNArrRevGo f argsRev rem ic
      r.val.Wf ∧ r.val.toExpr = Expr.mkAppN f.toExpr ((argsRev.toList.take rem).reverse.map HExpr.toExpr) ∧
      r.intern.Wf
  | f, 0, ic, _, hf, hic => ⟨hf, rfl, hic⟩
  | f, rem + 1, ic, hle, hf, hic => by
    unfold CheckCache.mkAppNArrRevGo
    have hrlt : rem < argsRev.size := by omega
    have hgd : argsRev.getD rem HExpr.dummy = argsRev.toList[rem]'(by rw [Array.length_toList]; exact hrlt) := by
      simp [Array.getD, hrlt]
    have haWf : (argsRev.getD rem HExpr.dummy).Wf := hgd ▸ hargs _ (List.getElem_mem ..)
    obtain ⟨hfaEq, hic1⟩ := InternCache.internApp_spec hic hf haWf
    dsimp only
    cases hia : ic.internApp f (argsRev.getD rem HExpr.dummy) with
    | mk fa ic1 =>
      simp only [hia] at hfaEq hic1
      have hfaWf : fa.Wf := by rw [hfaEq]; exact HExpr.Wf.app hf haWf
      obtain ⟨hwf, hto, hic'⟩ := CheckCache.mkAppNArrRevGo_spec argsRev hargs rem (by omega) hfaWf hic1
      refine ⟨hwf, ?_, hic'⟩
      rw [hto, hfaEq]
      have htake : (argsRev.toList.take (rem + 1)).reverse =
          argsRev.toList[rem]'(by rw [Array.length_toList]; exact hrlt) :: (argsRev.toList.take rem).reverse := by
        rw [List.take_succ_eq_append_getElem (by rw [Array.length_toList]; exact hrlt), List.reverse_append,
          List.reverse_singleton, List.singleton_append]
      rw [htake, List.map_cons, Expr.mkAppN, ← hgd]
      rfl

theorem CheckCache.mkAppNArrRevC_spec {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {f : HExpr md} {argsRev : Array (HExpr md)}
    (hf : f.Wf) (hargs : ∀ a ∈ argsRev.toList, a.Wf) :
    let r := c.mkAppNArrRevC f argsRev
    r.val.Wf ∧ r.val.toExpr = Expr.mkAppN f.toExpr (argsRev.toList.reverse.map HExpr.toExpr) ∧ r.cache.Ok env := by
  unfold CheckCache.mkAppNArrRevC
  by_cases h0 : Nat.beq argsRev.size 0 = true
  · rw [ite_eq_left h0]
    have hsz : argsRev.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact Nat.eq_of_beq_eq_true h0)
    rw [hsz]; exact ⟨hf, rfl, hc⟩
  · rw [ite_eq_right h0]
    rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
    obtain ⟨hwf, hto, hic'⟩ := CheckCache.mkAppNArrRevGo_spec argsRev hargs argsRev.size (Nat.le_refl _) hf hc.internOk
    have htk : argsRev.toList.take argsRev.size = argsRev.toList :=
      List.take_of_length_le (by rw [Array.length_toList]; exact Nat.le_refl _)
    rw [htk] at hto
    exact ⟨hwf, hto, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
      hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hc.substOk, hic'⟩⟩

theorem CheckCache.mkAppNArrRevDropC_spec {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {f : HExpr md} {argsRev : Array (HExpr md)} (need : Nat)
    (hf : f.Wf) (hargs : ∀ a ∈ argsRev.toList, a.Wf) :
    let r := c.mkAppNArrRevDropC f argsRev need
    r.val.Wf ∧ r.val.toExpr = Expr.mkAppN f.toExpr ((argsRev.toList.reverse.drop need).map HExpr.toExpr) ∧
    r.cache.Ok env := by
  unfold CheckCache.mkAppNArrRevDropC
  dsimp only
  by_cases h0 : Nat.beq (argsRev.size - need) 0 = true
  · rw [ite_eq_left h0]
    have hsub : argsRev.toList.reverse.length ≤ need := by
      rw [List.length_reverse, Array.length_toList]
      have := Nat.eq_of_beq_eq_true h0; omega
    rw [List.drop_of_length_le hsub]; exact ⟨hf, rfl, hc⟩
  · rw [ite_eq_right h0]
    rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
    obtain ⟨hwf, hto, hic'⟩ := CheckCache.mkAppNArrRevGo_spec argsRev hargs (argsRev.size - need) (Nat.sub_le _ _) hf hc.internOk
    have htk : (argsRev.toList.take (argsRev.size - need)).reverse = argsRev.toList.reverse.drop need := by
      rw [List.drop_reverse, Array.length_toList]
    rw [htk] at hto
    exact ⟨hwf, hto, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
      hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hc.substOk, hic'⟩⟩

theorem hPeelBetaNeverArrGo_eq {md : Mode} :
    ∀ (e : HExpr md) (subsRev args : List (HExpr md)),
      let bp := hPeelBetaNever e subsRev args
      let ba := hPeelBetaNeverArrGo e args.length subsRev.length
      ba.expr = bp.expr ∧
      ba.consumed = bp.subsRev.length ∧
      subsRev.length ≤ bp.subsRev.length ∧
      bp.subsRev.length ≤ subsRev.length + args.length ∧
      bp.subsRev = (args.take (bp.subsRev.length - subsRev.length)).reverse ++ subsRev ∧
      bp.rest = args.drop (bp.subsRev.length - subsRev.length)
  | e, subsRev, [] => by
    simp [hPeelBetaNever, hPeelBetaNeverArrGo]
  | e, subsRev, arg :: rest => by
    cases e with
    | lam h m ty body mb =>
      unfold hPeelBetaNever hPeelBetaNeverArrGo
      dsimp only [List.length_cons]
      by_cases hnev : mb.pw.isNever = true
      · rw [ite_eq_left hnev, ite_eq_left hnev]
        cases rest with
        | nil =>
          simp [hPeelBetaNeverArrGo]
        | cons arg2 rest2 =>
          dsimp only
          have ih := hPeelBetaNeverArrGo_eq body (arg :: subsRev) (arg2 :: rest2)
          simp only [List.length_cons] at ih
          obtain ⟨he, hc, hge, hle, hs, hr⟩ := ih
          have hsub : (hPeelBetaNever body (arg :: subsRev) (arg2 :: rest2)).subsRev.length - subsRev.length =
              ((hPeelBetaNever body (arg :: subsRev) (arg2 :: rest2)).subsRev.length - (subsRev.length + 1)) + 1 := by
            omega
          refine ⟨he, hc, by omega, by simp only [List.length_cons]; omega, ?_, ?_⟩
          · rw [hsub, List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
            exact hs
          · rw [hsub, List.drop_succ_cons]
            exact hr
      · rw [ite_eq_right hnev, ite_eq_right hnev]
        simp
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
    | app _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
      simp [hPeelBetaNever, hPeelBetaNeverArrGo]

theorem hPeelBetaNeverArr_eq {md : Mode} (e : HExpr md) (argsRev : Array (HExpr md)) :
    let bp := hPeelBetaNever e [] argsRev.toList.reverse
    let ba := hPeelBetaNeverArr e argsRev.size
    ba.expr = bp.expr ∧
    ba.consumed = bp.subsRev.length ∧
    ba.consumed ≤ argsRev.size ∧
    bp.subsRev = (argsRev.toList.drop (argsRev.size - ba.consumed)).take ba.consumed ∧
    bp.rest = argsRev.toList.reverse.drop ba.consumed := by
  have h := hPeelBetaNeverArrGo_eq e [] argsRev.toList.reverse
  simp only [List.length_reverse, Array.length_toList, List.length_nil, Nat.zero_add,
    Nat.sub_zero, List.append_nil] at h
  obtain ⟨he, hc, _, hle, hs, hr⟩ := h
  refine ⟨he, hc, hc ▸ hle, ?_, hc ▸ hr⟩
  rw [hs, ← hc, List.take_reverse, Array.length_toList, List.reverse_reverse,
    List.take_of_length_le (by rw [List.length_drop, Array.length_toList]; omega)]
  rfl

/-! ### 7.3 `hAbstract1`, `hAbstractRange`, `hInstListClosed`, `hInstLevelParams` -/

theorem hAbstract1Go_spec {md : Mode} (d : Nat) :
    ∀ (k : Nat) {e : HExpr md}, e.Wf →
      (hAbstract1Go d k e).Wf ∧ (hAbstract1Go d k e).toExpr = e.toExpr.abstract1 d k
  | k, e, he => by
    unfold hAbstract1Go hFVarBoundLe
    by_cases hle : Nat.ble e.fvarBound d = true
    · rw [ite_eq_left hle]
      have hfv : fvarBoundDeep e.toExpr ≤ d := he.fvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      exact ⟨he, (expr_abstract1_of_fvarBoundDeep_le hfv).symm⟩
    · rw [ite_eq_right hle]
      cases e with
      | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ => exact ⟨he, rfl⟩
      | fvar _ _ idx _ =>
        dsimp only [HExpr.toExpr]
        simp only [Expr.abstract1]
        by_cases heq : Nat.beq idx d = true
        · rw [ite_eq_left heq]
          have hi : idx = d := Nat.eq_of_beq_eq_true heq
          simp [hi, HExpr.Wf.bvar]
        · rw [ite_eq_right heq]
          have hne : idx ≠ d := fun h => heq (by rw [h]; exact Nat.beq_refl d)
          simp [hne, he]; rfl
      | app _ _ f a =>
        obtain ⟨hf, ha⟩ := he.inv_app
        obtain ⟨hf1, hf2⟩ := hAbstract1Go_spec d k hf
        obtain ⟨ha1, ha2⟩ := hAbstract1Go_spec d k ha
        dsimp only
        by_cases hs : (hexprEqFO (hAbstract1Go d k f) f && hexprEqFO (hAbstract1Go d k a) a) = true
        · rw [ite_eq_left hs]
          simp only [Bool.and_eq_true] at hs
          exact ⟨he, by simp [HExpr.toExpr, Expr.abstract1, ← hf2, ← ha2,
            hexprEqFO_toExpr hs.1, hexprEqFO_toExpr hs.2]⟩
        · rw [ite_eq_right hs]
          exact ⟨.app hf1 ha1, by simp [HExpr.toExpr, Expr.abstract1, hf2, ha2]⟩
      | lam _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_lam
        obtain ⟨ht1, ht2⟩ := hAbstract1Go_spec d k ht
        obtain ⟨hb1, hb2⟩ := hAbstract1Go_spec d (k + 1) hb
        dsimp only
        by_cases hs : (hexprEqFO (hAbstract1Go d k ty) ty && hexprEqFO (hAbstract1Go d (k + 1) b) b) = true
        · rw [ite_eq_left hs]
          simp only [Bool.and_eq_true] at hs
          exact ⟨he, by simp [HExpr.toExpr, Expr.abstract1, ← ht2, ← hb2,
            hexprEqFO_toExpr hs.1, hexprEqFO_toExpr hs.2]⟩
        · rw [ite_eq_right hs]
          exact ⟨.lam bm ht1 hb1, by simp [HExpr.toExpr, Expr.abstract1, ht2, hb2]⟩
      | forallE _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_forallE
        obtain ⟨ht1, ht2⟩ := hAbstract1Go_spec d k ht
        obtain ⟨hb1, hb2⟩ := hAbstract1Go_spec d (k + 1) hb
        dsimp only
        by_cases hs : (hexprEqFO (hAbstract1Go d k ty) ty && hexprEqFO (hAbstract1Go d (k + 1) b) b) = true
        · rw [ite_eq_left hs]
          simp only [Bool.and_eq_true] at hs
          exact ⟨he, by simp [HExpr.toExpr, Expr.abstract1, ← ht2, ← hb2,
            hexprEqFO_toExpr hs.1, hexprEqFO_toExpr hs.2]⟩
        · rw [ite_eq_right hs]
          exact ⟨.forallE bm ht1 hb1, by simp [HExpr.toExpr, Expr.abstract1, ht2, hb2]⟩
      | letE _ _ ty val b lm =>
        obtain ⟨ht, hval, hb⟩ := he.inv_letE
        obtain ⟨ht1, ht2⟩ := hAbstract1Go_spec d k ht
        obtain ⟨hval1, hval2⟩ := hAbstract1Go_spec d k hval
        obtain ⟨hb1, hb2⟩ := hAbstract1Go_spec d (k + 1) hb
        dsimp only
        by_cases hs : (hexprEqFO (hAbstract1Go d k ty) ty && hexprEqFO (hAbstract1Go d k val) val &&
            hexprEqFO (hAbstract1Go d (k + 1) b) b) = true
        · rw [ite_eq_left hs]
          simp only [Bool.and_eq_true] at hs
          exact ⟨he, by simp [HExpr.toExpr, Expr.abstract1, ← ht2, ← hval2, ← hb2,
            hexprEqFO_toExpr hs.1.1, hexprEqFO_toExpr hs.1.2, hexprEqFO_toExpr hs.2]⟩
        · rw [ite_eq_right hs]
          exact ⟨.letE lm ht1 hval1 hb1, by simp [HExpr.toExpr, Expr.abstract1, ht2, hval2, hb2]⟩
      | proj _ _ s i sub =>
        obtain ⟨hs1, hs2⟩ := hAbstract1Go_spec d k he.inv_proj
        dsimp only
        by_cases hs : hexprEqFO (hAbstract1Go d k sub) sub = true
        · rw [ite_eq_left hs]
          exact ⟨he, by simp [HExpr.toExpr, Expr.abstract1, ← hs2, hexprEqFO_toExpr hs]⟩
        · rw [ite_eq_right hs]
          exact ⟨.proj s i hs1, by simp [HExpr.toExpr, Expr.abstract1, hs2]⟩

def Abs1Op {md : Mode} (d : Nat) (e : HExpr md) (k : Nat) (r : HExpr md)
    (ch : Bool) : Prop :=
  r.Wf ∧ r.toExpr = e.toExpr.abstract1 d k ∧ (ch = false → r = e)

theorem hAbstract1MemoGo_spec {md : Mode} (d : Nat) :
    ∀ (k : Nat) {e : HExpr md} {sm : SubstMemo md} {ic : InternCache md},
      e.Wf → sm.OpOk (Abs1Op d) → ic.Wf →
      let r := hAbstract1MemoGo d k e sm ic
      Abs1Op d e k r.val r.changed ∧ r.memo.OpOk (Abs1Op d) ∧ r.intern.Wf
  | k, e, sm, ic, he, hsm, hic => by
    unfold hAbstract1MemoGo hFVarBoundLe
    by_cases hle : Nat.ble e.fvarBound d = true
    · rw [ite_eq_left hle]
      have hfv : fvarBoundDeep e.toExpr ≤ d := he.fvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      exact ⟨⟨he, (expr_abstract1_of_fvarBoundDeep_le hfv).symm, fun _ => rfl⟩, hsm, hic⟩
    · rw [ite_eq_right hle]
      by_cases hsmMeta : hIsSmallMeta e.metaW = true
      · rw [ite_eq_left hsmMeta]
        obtain ⟨hwf, hto⟩ := hAbstract1Go_spec d k he
        refine ⟨⟨hwf, hto, fun h => ?_⟩, hsm, hic⟩
        by_cases heq : hexprEqFO (hAbstract1Go d k e) e = true
        · exact hwf.eq_of_hexprEqFO he heq
        · exfalso; simp [heq] at h
      rw [ite_eq_right hsmMeta]
      cases e with
      | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
        exact ⟨⟨he, rfl, fun _ => rfl⟩, hsm, hic⟩
      | fvar _ _ idx _ =>
        dsimp only
        by_cases heq : Nat.beq idx d = true
        · rw [ite_eq_left heq]
          have hi : idx = d := Nat.eq_of_beq_eq_true heq
          exact ⟨⟨.bvar k, by simp [HExpr.toExpr, Expr.abstract1, hi], fun h => nomatch h⟩, hsm, hic⟩
        · rw [ite_eq_right heq]
          have hne : idx ≠ d := fun h => heq (by rw [h]; exact Nat.beq_refl d)
          exact ⟨⟨he, by simp [HExpr.toExpr, Expr.abstract1, hne], fun _ => rfl⟩, hsm, hic⟩
      | app h m f a =>
        dsimp only
        cases hhit : sm.getHitSized (.app h m f a) k with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨hf, ha⟩ := he.inv_app
          obtain ⟨⟨hfWf, hfTo, hfCh⟩, hsm1, hic1⟩ := hAbstract1MemoGo_spec d k hf hsm hic
          obtain ⟨⟨haWf, haTo, haCh⟩, hsm2, hic2⟩ := hAbstract1MemoGo_spec d k ha hsm1 hic1
          dsimp only
          by_cases hnc : (!(hAbstract1MemoGo d k f sm ic).changed &&
              !(hAbstract1MemoGo d k a (hAbstract1MemoGo d k f sm ic).memo (hAbstract1MemoGo d k f sm ic).intern).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
            have hfEq := hfCh hnc.1; have haEq := haCh hnc.2
            have hto : (HExpr.app h m f a).toExpr = (HExpr.app h m f a).toExpr.abstract1 d k := by
              rw [hfEq] at hfTo; rw [haEq] at haTo
              simp [HExpr.toExpr, Expr.abstract1, ← hfTo, ← haTo]
            have hop : Abs1Op d (.app h m f a) k (.app h m f a) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic3⟩ := InternCache.internApp_spec hic2 hfWf haWf
            have hop : Abs1Op d (.app h m f a) k _ true :=
              ⟨.app hfWf haWf, by simp [HExpr.toExpr, Expr.abstract1, hfTo, haTo], fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | lam h m ty b bm =>
        dsimp only
        cases hhit : sm.getHitSized (.lam h m ty b bm) k with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_lam
          obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := hAbstract1MemoGo_spec d k ht hsm hic
          obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm2, hic2⟩ := hAbstract1MemoGo_spec d (k + 1) hb hsm1 hic1
          dsimp only
          by_cases hnc : (!(hAbstract1MemoGo d k ty sm ic).changed &&
              !(hAbstract1MemoGo d (k + 1) b (hAbstract1MemoGo d k ty sm ic).memo (hAbstract1MemoGo d k ty sm ic).intern).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
            have htEq := htCh hnc.1; have hbEq := hbCh hnc.2
            have hto : (HExpr.lam h m ty b bm).toExpr = (HExpr.lam h m ty b bm).toExpr.abstract1 d k := by
              rw [htEq] at htTo; rw [hbEq] at hbTo
              simp [HExpr.toExpr, Expr.abstract1, ← htTo, ← hbTo]
            have hop : Abs1Op d (.lam h m ty b bm) k (.lam h m ty b bm) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic3⟩ := InternCache.internLam_spec hic2 bm htWf hbWf
            have hop : Abs1Op d (.lam h m ty b bm) k _ true :=
              ⟨.lam bm htWf hbWf, by simp [HExpr.toExpr, Expr.abstract1, htTo, hbTo], fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | forallE h m ty b bm =>
        dsimp only
        cases hhit : sm.getHitSized (.forallE h m ty b bm) k with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_forallE
          obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := hAbstract1MemoGo_spec d k ht hsm hic
          obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm2, hic2⟩ := hAbstract1MemoGo_spec d (k + 1) hb hsm1 hic1
          dsimp only
          by_cases hnc : (!(hAbstract1MemoGo d k ty sm ic).changed &&
              !(hAbstract1MemoGo d (k + 1) b (hAbstract1MemoGo d k ty sm ic).memo (hAbstract1MemoGo d k ty sm ic).intern).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
            have htEq := htCh hnc.1; have hbEq := hbCh hnc.2
            have hto : (HExpr.forallE h m ty b bm).toExpr = (HExpr.forallE h m ty b bm).toExpr.abstract1 d k := by
              rw [htEq] at htTo; rw [hbEq] at hbTo
              simp [HExpr.toExpr, Expr.abstract1, ← htTo, ← hbTo]
            have hop : Abs1Op d (.forallE h m ty b bm) k (.forallE h m ty b bm) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic3⟩ := InternCache.internForallE_spec hic2 bm htWf hbWf
            have hop : Abs1Op d (.forallE h m ty b bm) k _ true :=
              ⟨.forallE bm htWf hbWf, by simp [HExpr.toExpr, Expr.abstract1, htTo, hbTo], fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | letE h m ty val b lm =>
        dsimp only
        cases hhit : sm.getHitSized (.letE h m ty val b lm) k with
        | hit val' ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hval, hb⟩ := he.inv_letE
          have h1 := hAbstract1MemoGo_spec d k ht hsm hic
          cases hr1 : hAbstract1MemoGo d k ty sm ic with
          | mk ty' chT sm1 ic1 =>
            rw [hr1] at h1
            obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := h1
            have h2 := hAbstract1MemoGo_spec d k hval hsm1 hic1
            cases hr2 : hAbstract1MemoGo d k val sm1 ic1 with
            | mk val' chV sm2 ic2 =>
              rw [hr2] at h2
              obtain ⟨⟨hvalWf, hvalTo, hvalCh⟩, hsm2, hic2⟩ := h2
              have h3 := hAbstract1MemoGo_spec d (k + 1) hb hsm2 hic2
              cases hr3 : hAbstract1MemoGo d (k + 1) b sm2 ic2 with
              | mk b' chB sm3 ic3 =>
                rw [hr3] at h3
                obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm3, hic3⟩ := h3
                dsimp only
                by_cases hnc : (!chT && !chV && !chB) = true
                · rw [ite_eq_left hnc]
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
                  have htEq := htCh hnc.1.1; have hvalEq := hvalCh hnc.1.2; have hbEq := hbCh hnc.2
                  have hto : (HExpr.letE h m ty val b lm).toExpr = (HExpr.letE h m ty val b lm).toExpr.abstract1 d k := by
                    rw [htEq] at htTo; rw [hvalEq] at hvalTo; rw [hbEq] at hbTo
                    simp [HExpr.toExpr, Expr.abstract1, ← htTo, ← hvalTo, ← hbTo]
                  have hop : Abs1Op d (.letE h m ty val b lm) k (.letE h m ty val b lm) false := ⟨he, hto, fun _ => rfl⟩
                  exact ⟨hop, SubstMemo.setFlagSized_opOk hsm3 he hop, hic3⟩
                · rw [ite_eq_right hnc]
                  have hi := InternCache.internLetE_spec hic3 lm htWf hvalWf hbWf
                  cases hres : ic3.internLetE ty' val' b' lm with
                  | mk res ic4 =>
                    rw [hres] at hi; dsimp only at hi
                    obtain ⟨hvalEq, hic4⟩ := hi
                    have hop : Abs1Op d (.letE h m ty val b lm) k res true := by
                      rw [hvalEq]
                      exact ⟨.letE lm htWf hvalWf hbWf, by simp [HExpr.toExpr, Expr.abstract1, htTo, hvalTo, hbTo], fun h => nomatch h⟩
                    exact ⟨hop, SubstMemo.setFlagSized_opOk hsm3 he hop, hic4⟩
      | proj h m s i sub =>
        dsimp only
        cases hhit : sm.getHitSized (.proj h m s i sub) k with
        | hit val' ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨⟨hsWf, hsTo, hsCh⟩, hsm1, hic1⟩ := hAbstract1MemoGo_spec d k he.inv_proj hsm hic
          dsimp only
          by_cases hnc : (!(hAbstract1MemoGo d k sub sm ic).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.not_eq_true'] at hnc
            have hsEq := hsCh hnc
            have hto : (HExpr.proj h m s i sub).toExpr = (HExpr.proj h m s i sub).toExpr.abstract1 d k := by
              rw [hsEq] at hsTo
              simp [HExpr.toExpr, Expr.abstract1, ← hsTo]
            have hop : Abs1Op d (.proj h m s i sub) k (.proj h m s i sub) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic1⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic2⟩ := InternCache.internProj_spec hic1 s i hsWf
            have hop : Abs1Op d (.proj h m s i sub) k _ true :=
              ⟨.proj s i hsWf, by simp [HExpr.toExpr, Expr.abstract1, hsTo], fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic2⟩

theorem CheckCache.abstract1C_spec {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {e : HExpr md} (he : e.Wf) (d k : Nat) :
    let r := c.abstract1C e d k
    r.val.Wf ∧ r.val.toExpr = e.toExpr.abstract1 d k ∧ r.cache.Ok env := by
  unfold CheckCache.abstract1C hFVarBoundLe
  by_cases hle : Nat.ble e.fvarBound d = true
  · rw [ite_eq_left hle]
    have hfv : fvarBoundDeep e.toExpr ≤ d := he.fvarBound_eq ▸ Nat.le_of_ble_eq_true hle
    exact ⟨he, (expr_abstract1_of_fvarBoundDeep_le hfv).symm, hc⟩
  · rw [ite_eq_right hle]
    by_cases hsm : hIsSmallMeta e.metaW = true
    · rw [ite_eq_left hsm]
      obtain ⟨hwf, hto⟩ := hAbstract1Go_spec d k he
      exact ⟨hwf, hto, hc⟩
    · rw [ite_eq_right hsm]
      cases e with
      | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ => exact ⟨he, rfl, hc⟩
      | fvar _ _ idx _ =>
        dsimp only
        by_cases heq : Nat.beq idx d = true
        · rw [ite_eq_left heq]
          have hi : idx = d := Nat.eq_of_beq_eq_true heq
          exact ⟨.bvar k, by simp [HExpr.toExpr, Expr.abstract1, hi], hc⟩
        · rw [ite_eq_right heq]
          have hne : idx ≠ d := fun h => heq (by rw [h]; exact Nat.beq_refl d)
          exact ⟨he, by simp [HExpr.toExpr, Expr.abstract1, hne], hc⟩
      | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ =>
        rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
        have hop0 := sm.bump_opOk (Abs1Op d) hc.substOk
        obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ := hAbstract1MemoGo_spec d k he hop0 hc.internOk
        exact ⟨hwf, hto, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
          hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hsm'.1, hic'⟩⟩

/-! ### 7.4 `hAbstractRange`, `hInstListClosed`, `hInstLevelParams`, `hAllLevelParamsDefined` -/

private theorem fvarsBelow_of_fvarRange_le {md : Mode} {d : Nat} :
    ∀ {e : Expr md}, e.fvarRange ≤ d → e.fvarsBelow d := by
  intro e
  induction e <;> intro h <;> simp_all [Expr.fvarRange, Expr.fvarsBelow, Nat.max_le] <;> omega

theorem hAbstractRangeGo_spec {md : Mode} (d k : Nat) :
    ∀ (c : Nat) {e : HExpr md}, e.Wf →
      (hAbstractRangeGo d (d + k) c e).Wf ∧
      (hAbstractRangeGo d (d + k) c e).toExpr = e.toExpr.abstractRange d k c
  | c, e, he => by
    unfold hAbstractRangeGo hFVarBoundLe
    by_cases hle : Nat.ble e.fvarBound d = true
    · rw [ite_eq_left hle]
      have hfv : e.toExpr.fvarRange ≤ d :=
        Nat.le_trans (fvarRange_le_fvarBoundDeep e.toExpr) (he.fvarBound_eq ▸ Nat.le_of_ble_eq_true hle)
      exact ⟨he, (abstractRange_eq_self (fvarsBelow_of_fvarRange_le hfv)).symm⟩
    · rw [ite_eq_right hle]
      cases e with
      | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ => exact ⟨he, rfl⟩
      | fvar _ _ idx _ =>
        dsimp only [HExpr.toExpr]
        simp only [Expr.abstractRange]
        by_cases hcond : (Nat.ble d idx && Nat.blt idx (d + k)) = true
        · rw [ite_eq_left hcond]
          simp only [Bool.and_eq_true] at hcond
          have h1 : d ≤ idx := Nat.le_of_ble_eq_true hcond.1
          have h2 : idx < d + k := Nat.le_of_ble_eq_true hcond.2
          have h3 : d ≤ idx ∧ idx < d + k := ⟨h1, h2⟩
          simp [h3, HExpr.Wf.bvar]
        · rw [ite_eq_right hcond]
          have h3 : ¬ (d ≤ idx ∧ idx < d + k) := fun ⟨h1, h2⟩ => by
            have hb1 : Nat.ble d idx = true := Nat.ble_eq_true_of_le h1
            have hb2 : Nat.blt idx (d + k) = true := Nat.ble_eq_true_of_le h2
            exact hcond (by simp [hb1, hb2])
          simp [h3, he]; rfl
      | app _ _ f a =>
        obtain ⟨hf, ha⟩ := he.inv_app
        obtain ⟨hf1, hf2⟩ := hAbstractRangeGo_spec d k c hf
        obtain ⟨ha1, ha2⟩ := hAbstractRangeGo_spec d k c ha
        dsimp only
        by_cases hs : (hexprEqFO (hAbstractRangeGo d (d + k) c f) f && hexprEqFO (hAbstractRangeGo d (d + k) c a) a) = true
        · rw [ite_eq_left hs]
          simp only [Bool.and_eq_true] at hs
          exact ⟨he, by simp [HExpr.toExpr, Expr.abstractRange, ← hf2, ← ha2,
            hexprEqFO_toExpr hs.1, hexprEqFO_toExpr hs.2]⟩
        · rw [ite_eq_right hs]
          exact ⟨.app hf1 ha1, by simp [HExpr.toExpr, Expr.abstractRange, hf2, ha2]⟩
      | lam _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_lam
        obtain ⟨ht1, ht2⟩ := hAbstractRangeGo_spec d k c ht
        obtain ⟨hb1, hb2⟩ := hAbstractRangeGo_spec d k (c + 1) hb
        dsimp only
        by_cases hs : (hexprEqFO (hAbstractRangeGo d (d + k) c ty) ty && hexprEqFO (hAbstractRangeGo d (d + k) (c + 1) b) b) = true
        · rw [ite_eq_left hs]
          simp only [Bool.and_eq_true] at hs
          exact ⟨he, by simp [HExpr.toExpr, Expr.abstractRange, ← ht2, ← hb2,
            hexprEqFO_toExpr hs.1, hexprEqFO_toExpr hs.2]⟩
        · rw [ite_eq_right hs]
          exact ⟨.lam bm ht1 hb1, by simp [HExpr.toExpr, Expr.abstractRange, ht2, hb2]⟩
      | forallE _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_forallE
        obtain ⟨ht1, ht2⟩ := hAbstractRangeGo_spec d k c ht
        obtain ⟨hb1, hb2⟩ := hAbstractRangeGo_spec d k (c + 1) hb
        dsimp only
        by_cases hs : (hexprEqFO (hAbstractRangeGo d (d + k) c ty) ty && hexprEqFO (hAbstractRangeGo d (d + k) (c + 1) b) b) = true
        · rw [ite_eq_left hs]
          simp only [Bool.and_eq_true] at hs
          exact ⟨he, by simp [HExpr.toExpr, Expr.abstractRange, ← ht2, ← hb2,
            hexprEqFO_toExpr hs.1, hexprEqFO_toExpr hs.2]⟩
        · rw [ite_eq_right hs]
          exact ⟨.forallE bm ht1 hb1, by simp [HExpr.toExpr, Expr.abstractRange, ht2, hb2]⟩
      | letE _ _ ty val b lm =>
        obtain ⟨ht, hval, hb⟩ := he.inv_letE
        obtain ⟨ht1, ht2⟩ := hAbstractRangeGo_spec d k c ht
        obtain ⟨hval1, hval2⟩ := hAbstractRangeGo_spec d k c hval
        obtain ⟨hb1, hb2⟩ := hAbstractRangeGo_spec d k (c + 1) hb
        dsimp only
        by_cases hs : (hexprEqFO (hAbstractRangeGo d (d + k) c ty) ty && hexprEqFO (hAbstractRangeGo d (d + k) c val) val &&
            hexprEqFO (hAbstractRangeGo d (d + k) (c + 1) b) b) = true
        · rw [ite_eq_left hs]
          simp only [Bool.and_eq_true] at hs
          exact ⟨he, by simp [HExpr.toExpr, Expr.abstractRange, ← ht2, ← hval2, ← hb2,
            hexprEqFO_toExpr hs.1.1, hexprEqFO_toExpr hs.1.2, hexprEqFO_toExpr hs.2]⟩
        · rw [ite_eq_right hs]
          exact ⟨.letE lm ht1 hval1 hb1, by simp [HExpr.toExpr, Expr.abstractRange, ht2, hval2, hb2]⟩
      | proj _ _ s i sub =>
        obtain ⟨hs1, hs2⟩ := hAbstractRangeGo_spec d k c he.inv_proj
        dsimp only
        by_cases hs : hexprEqFO (hAbstractRangeGo d (d + k) c sub) sub = true
        · rw [ite_eq_left hs]
          exact ⟨he, by simp [HExpr.toExpr, Expr.abstractRange, ← hs2, hexprEqFO_toExpr hs]⟩
        · rw [ite_eq_right hs]
          exact ⟨.proj s i hs1, by simp [HExpr.toExpr, Expr.abstractRange, hs2]⟩

def AbsRangeOp {md : Mode} (d k : Nat) (e : HExpr md) (c : Nat) (r : HExpr md)
    (ch : Bool) : Prop :=
  r.Wf ∧ r.toExpr = e.toExpr.abstractRange d k c ∧ (ch = false → r = e)

theorem hAbstractRangeMemoGo_spec {md : Mode} (d k : Nat) :
    ∀ (c : Nat) {e : HExpr md} {sm : SubstMemo md} {ic : InternCache md},
      e.Wf → sm.OpOk (AbsRangeOp d k) → ic.Wf →
      let r := hAbstractRangeMemoGo d (d + k) c e sm ic
      AbsRangeOp d k e c r.val r.changed ∧ r.memo.OpOk (AbsRangeOp d k) ∧ r.intern.Wf
  | c, e, sm, ic, he, hsm, hic => by
    unfold hAbstractRangeMemoGo hFVarBoundLe
    by_cases hle : Nat.ble e.fvarBound d = true
    · rw [ite_eq_left hle]
      have hfv : e.toExpr.fvarRange ≤ d :=
        Nat.le_trans (fvarRange_le_fvarBoundDeep e.toExpr) (he.fvarBound_eq ▸ Nat.le_of_ble_eq_true hle)
      exact ⟨⟨he, (abstractRange_eq_self (fvarsBelow_of_fvarRange_le hfv)).symm, fun _ => rfl⟩, hsm, hic⟩
    · rw [ite_eq_right hle]
      by_cases hsmMeta : hIsSmallMeta e.metaW = true
      · rw [ite_eq_left hsmMeta]
        obtain ⟨hwf, hto⟩ := hAbstractRangeGo_spec d k c he
        refine ⟨⟨hwf, hto, fun h => ?_⟩, hsm, hic⟩
        by_cases heq : hexprEqFO (hAbstractRangeGo d (d + k) c e) e = true
        · exact hwf.eq_of_hexprEqFO he heq
        · exfalso; simp [heq] at h
      rw [ite_eq_right hsmMeta]
      cases e with
      | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
        exact ⟨⟨he, rfl, fun _ => rfl⟩, hsm, hic⟩
      | fvar _ _ idx _ =>
        dsimp only
        by_cases hcond : (Nat.ble d idx && Nat.blt idx (d + k)) = true
        · rw [ite_eq_left hcond]
          simp only [Bool.and_eq_true] at hcond
          have h3 : d ≤ idx ∧ idx < d + k := ⟨Nat.le_of_ble_eq_true hcond.1, Nat.le_of_ble_eq_true hcond.2⟩
          exact ⟨⟨.bvar (c + (d + k - 1 - idx)), by simp [HExpr.toExpr, Expr.abstractRange, h3],
            fun h => nomatch h⟩, hsm, hic⟩
        · rw [ite_eq_right hcond]
          have h3 : ¬ (d ≤ idx ∧ idx < d + k) := fun ⟨h1, h2⟩ => by
            have hb1 : Nat.ble d idx = true := Nat.ble_eq_true_of_le h1
            have hb2 : Nat.blt idx (d + k) = true := Nat.ble_eq_true_of_le h2
            exact hcond (by simp [hb1, hb2])
          exact ⟨⟨he, by simp [HExpr.toExpr, Expr.abstractRange, h3], fun _ => rfl⟩, hsm, hic⟩
      | app h m f a =>
        dsimp only
        cases hhit : sm.getHitSized (.app h m f a) c with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨hf, ha⟩ := he.inv_app
          obtain ⟨⟨hfWf, hfTo, hfCh⟩, hsm1, hic1⟩ := hAbstractRangeMemoGo_spec d k c hf hsm hic
          obtain ⟨⟨haWf, haTo, haCh⟩, hsm2, hic2⟩ := hAbstractRangeMemoGo_spec d k c ha hsm1 hic1
          dsimp only
          by_cases hnc : (!(hAbstractRangeMemoGo d (d + k) c f sm ic).changed &&
              !(hAbstractRangeMemoGo d (d + k) c a (hAbstractRangeMemoGo d (d + k) c f sm ic).memo
                (hAbstractRangeMemoGo d (d + k) c f sm ic).intern).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
            have hfEq := hfCh hnc.1; have haEq := haCh hnc.2
            have hto : (HExpr.app h m f a).toExpr = (HExpr.app h m f a).toExpr.abstractRange d k c := by
              rw [hfEq] at hfTo; rw [haEq] at haTo
              simp [HExpr.toExpr, Expr.abstractRange, ← hfTo, ← haTo]
            have hop : AbsRangeOp d k (.app h m f a) c (.app h m f a) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic3⟩ := InternCache.internApp_spec hic2 hfWf haWf
            have hop : AbsRangeOp d k (.app h m f a) c _ true :=
              ⟨.app hfWf haWf, by simp [HExpr.toExpr, Expr.abstractRange, hfTo, haTo], fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | lam h m ty b bm =>
        dsimp only
        cases hhit : sm.getHitSized (.lam h m ty b bm) c with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_lam
          obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := hAbstractRangeMemoGo_spec d k c ht hsm hic
          obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm2, hic2⟩ := hAbstractRangeMemoGo_spec d k (c + 1) hb hsm1 hic1
          dsimp only
          by_cases hnc : (!(hAbstractRangeMemoGo d (d + k) c ty sm ic).changed &&
              !(hAbstractRangeMemoGo d (d + k) (c + 1) b (hAbstractRangeMemoGo d (d + k) c ty sm ic).memo
                (hAbstractRangeMemoGo d (d + k) c ty sm ic).intern).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
            have htEq := htCh hnc.1; have hbEq := hbCh hnc.2
            have hto : (HExpr.lam h m ty b bm).toExpr = (HExpr.lam h m ty b bm).toExpr.abstractRange d k c := by
              rw [htEq] at htTo; rw [hbEq] at hbTo
              simp [HExpr.toExpr, Expr.abstractRange, ← htTo, ← hbTo]
            have hop : AbsRangeOp d k (.lam h m ty b bm) c (.lam h m ty b bm) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic3⟩ := InternCache.internLam_spec hic2 bm htWf hbWf
            have hop : AbsRangeOp d k (.lam h m ty b bm) c _ true :=
              ⟨.lam bm htWf hbWf, by simp [HExpr.toExpr, Expr.abstractRange, htTo, hbTo], fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | forallE h m ty b bm =>
        dsimp only
        cases hhit : sm.getHitSized (.forallE h m ty b bm) c with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_forallE
          obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := hAbstractRangeMemoGo_spec d k c ht hsm hic
          obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm2, hic2⟩ := hAbstractRangeMemoGo_spec d k (c + 1) hb hsm1 hic1
          dsimp only
          by_cases hnc : (!(hAbstractRangeMemoGo d (d + k) c ty sm ic).changed &&
              !(hAbstractRangeMemoGo d (d + k) (c + 1) b (hAbstractRangeMemoGo d (d + k) c ty sm ic).memo
                (hAbstractRangeMemoGo d (d + k) c ty sm ic).intern).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
            have htEq := htCh hnc.1; have hbEq := hbCh hnc.2
            have hto : (HExpr.forallE h m ty b bm).toExpr = (HExpr.forallE h m ty b bm).toExpr.abstractRange d k c := by
              rw [htEq] at htTo; rw [hbEq] at hbTo
              simp [HExpr.toExpr, Expr.abstractRange, ← htTo, ← hbTo]
            have hop : AbsRangeOp d k (.forallE h m ty b bm) c (.forallE h m ty b bm) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic3⟩ := InternCache.internForallE_spec hic2 bm htWf hbWf
            have hop : AbsRangeOp d k (.forallE h m ty b bm) c _ true :=
              ⟨.forallE bm htWf hbWf, by simp [HExpr.toExpr, Expr.abstractRange, htTo, hbTo], fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | letE h m ty val b lm =>
        dsimp only
        cases hhit : sm.getHitSized (.letE h m ty val b lm) c with
        | hit val' ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hval, hb⟩ := he.inv_letE
          have h1 := hAbstractRangeMemoGo_spec d k c ht hsm hic
          cases hr1 : hAbstractRangeMemoGo d (d + k) c ty sm ic with
          | mk ty' chT sm1 ic1 =>
            rw [hr1] at h1
            obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := h1
            have h2 := hAbstractRangeMemoGo_spec d k c hval hsm1 hic1
            cases hr2 : hAbstractRangeMemoGo d (d + k) c val sm1 ic1 with
            | mk val' chV sm2 ic2 =>
              rw [hr2] at h2
              obtain ⟨⟨hvalWf, hvalTo, hvalCh⟩, hsm2, hic2⟩ := h2
              have h3 := hAbstractRangeMemoGo_spec d k (c + 1) hb hsm2 hic2
              cases hr3 : hAbstractRangeMemoGo d (d + k) (c + 1) b sm2 ic2 with
              | mk b' chB sm3 ic3 =>
                rw [hr3] at h3
                obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm3, hic3⟩ := h3
                dsimp only
                by_cases hnc : (!chT && !chV && !chB) = true
                · rw [ite_eq_left hnc]
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
                  have htEq := htCh hnc.1.1; have hvalEq := hvalCh hnc.1.2; have hbEq := hbCh hnc.2
                  have hto : (HExpr.letE h m ty val b lm).toExpr = (HExpr.letE h m ty val b lm).toExpr.abstractRange d k c := by
                    rw [htEq] at htTo; rw [hvalEq] at hvalTo; rw [hbEq] at hbTo
                    simp [HExpr.toExpr, Expr.abstractRange, ← htTo, ← hvalTo, ← hbTo]
                  have hop : AbsRangeOp d k (.letE h m ty val b lm) c (.letE h m ty val b lm) false := ⟨he, hto, fun _ => rfl⟩
                  exact ⟨hop, SubstMemo.setFlagSized_opOk hsm3 he hop, hic3⟩
                · rw [ite_eq_right hnc]
                  have hi := InternCache.internLetE_spec hic3 lm htWf hvalWf hbWf
                  cases hres : ic3.internLetE ty' val' b' lm with
                  | mk res ic4 =>
                    rw [hres] at hi; dsimp only at hi
                    obtain ⟨hvalEq, hic4⟩ := hi
                    have hop : AbsRangeOp d k (.letE h m ty val b lm) c res true := by
                      rw [hvalEq]
                      exact ⟨.letE lm htWf hvalWf hbWf, by simp [HExpr.toExpr, Expr.abstractRange, htTo, hvalTo, hbTo], fun h => nomatch h⟩
                    exact ⟨hop, SubstMemo.setFlagSized_opOk hsm3 he hop, hic4⟩
      | proj h m s i sub =>
        dsimp only
        cases hhit : sm.getHitSized (.proj h m s i sub) c with
        | hit val' ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨⟨hsWf, hsTo, hsCh⟩, hsm1, hic1⟩ := hAbstractRangeMemoGo_spec d k c he.inv_proj hsm hic
          dsimp only
          by_cases hnc : (!(hAbstractRangeMemoGo d (d + k) c sub sm ic).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.not_eq_true'] at hnc
            have hsEq := hsCh hnc
            have hto : (HExpr.proj h m s i sub).toExpr = (HExpr.proj h m s i sub).toExpr.abstractRange d k c := by
              rw [hsEq] at hsTo
              simp [HExpr.toExpr, Expr.abstractRange, ← hsTo]
            have hop : AbsRangeOp d k (.proj h m s i sub) c (.proj h m s i sub) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic1⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic2⟩ := InternCache.internProj_spec hic1 s i hsWf
            have hop : AbsRangeOp d k (.proj h m s i sub) c _ true :=
              ⟨.proj s i hsWf, by simp [HExpr.toExpr, Expr.abstractRange, hsTo], fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic2⟩

theorem CheckCache.abstractRangeC_spec {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {e : HExpr md} (he : e.Wf) (d k ch : Nat) :
    let r := c.abstractRangeC e d k ch
    r.val.Wf ∧ r.val.toExpr = e.toExpr.abstractRange d k ch ∧ r.cache.Ok env := by
  unfold CheckCache.abstractRangeC hFVarBoundLe
  by_cases hk0 : Nat.beq k 0 = true
  · rw [ite_eq_left hk0]
    have h0 : k = 0 := Nat.eq_of_beq_eq_true hk0
    subst h0
    exact ⟨he, (abstractRange_zero e.toExpr d ch).symm, hc⟩
  · rw [ite_eq_right hk0]
    by_cases hle : Nat.ble e.fvarBound d = true
    · rw [ite_eq_left hle]
      have hfv : e.toExpr.fvarRange ≤ d :=
        Nat.le_trans (fvarRange_le_fvarBoundDeep e.toExpr) (he.fvarBound_eq ▸ Nat.le_of_ble_eq_true hle)
      exact ⟨he, (abstractRange_eq_self (fvarsBelow_of_fvarRange_le hfv)).symm, hc⟩
    · rw [ite_eq_right hle]
      by_cases hk1 : Nat.beq k 1 = true
      · rw [ite_eq_left hk1]
        have h1 : k = 1 := Nat.eq_of_beq_eq_true hk1
        subst h1
        have hspec := c.abstract1C_spec hc he d ch
        have heq : e.toExpr.abstractRange d 1 ch = e.toExpr.abstract1 d ch := by
          rw [abstractRange_succ, abstractRange_zero, Nat.add_zero]
        rw [heq]; exact hspec
      · rw [ite_eq_right hk1]
        by_cases hsm : hIsSmallMeta e.metaW = true
        · rw [ite_eq_left hsm]
          obtain ⟨hwf, hto⟩ := hAbstractRangeGo_spec d k ch he
          exact ⟨hwf, hto, hc⟩
        · rw [ite_eq_right hsm]
          cases e with
          | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ => exact ⟨he, rfl, hc⟩
          | fvar _ _ idx _ =>
            dsimp only
            by_cases hcond : (Nat.ble d idx && Nat.blt idx (d + k)) = true
            · rw [ite_eq_left hcond]
              simp only [Bool.and_eq_true] at hcond
              have h3 : d ≤ idx ∧ idx < d + k := ⟨Nat.le_of_ble_eq_true hcond.1, Nat.le_of_ble_eq_true hcond.2⟩
              exact ⟨.bvar (ch + (d + k - 1 - idx)), by simp [HExpr.toExpr, Expr.abstractRange, h3], hc⟩
            · rw [ite_eq_right hcond]
              have h3 : ¬ (d ≤ idx ∧ idx < d + k) := fun ⟨h1, h2⟩ => by
                have hb1 : Nat.ble d idx = true := Nat.ble_eq_true_of_le h1
                have hb2 : Nat.blt idx (d + k) = true := Nat.ble_eq_true_of_le h2
                exact hcond (by simp [hb1, hb2])
              exact ⟨he, by simp [HExpr.toExpr, Expr.abstractRange, h3], hc⟩
          | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ =>
            rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
            have hop0 := sm.bump_opOk (AbsRangeOp d k) hc.substOk
            obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ := hAbstractRangeMemoGo_spec d k ch he hop0 hc.internOk
            exact ⟨hwf, hto, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
              hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hsm'.1, hic'⟩⟩

/-! ### 7.5 `hInstListClosed`, `hInstLevelParams`, `hAllLevelParamsDefined` -/

private theorem instantiateList_bvar_closed {md : Mode} {vs : List (HExpr md)}
    (hcl : ∀ v ∈ vs, v.toExpr.bvarBound = 0) {d i : Nat} (hle : d ≤ i) :
    (Expr.bvar (md := md) i).instantiateList (vs.map HExpr.toExpr) d =
      match hListNthOpt vs (i - d) with
      | .hit r => r.toExpr
      | .miss rem => .bvar (d + rem) := by
  rw [Expr.instantiateList]
  have hlt : ¬ (i < d) := by omega
  rw [ite_eq_right hlt]
  have hs := hListNthOpt_spec vs (i - d)
  cases hopt : hListNthOpt vs (i - d) with
  | hit r =>
    rw [hopt] at hs
    have hidx : i - d < (vs.map HExpr.toExpr).length := by
      rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hs).1
    rw [dite_eq_left hidx]
    have hget : (vs.map HExpr.toExpr)[i - d]'hidx = r.toExpr := by
      rw [List.getElem_map]
      have := (List.getElem?_eq_some_iff.mp hs).2
      exact congrArg HExpr.toExpr this
    rw [hget]
    exact Expr.instantiateList_of_bvarBound_le r.toExpr _ d (by have := hcl r (List.mem_of_getElem? hs); omega)
  | miss rem =>
    rw [hopt] at hs
    have hge : ¬ (i - d < (vs.map HExpr.toExpr).length) := by rw [List.length_map]; omega
    rw [dite_eq_right hge]
    congr 1; rw [List.length_map]; omega

theorem hInstListClosedGo_spec {md : Mode} {vs : List (HExpr md)}
    (hvsWf : ∀ v ∈ vs, v.Wf) (hvsCl : ∀ v ∈ vs, v.toExpr.bvarBound = 0) :
    ∀ (d : Nat) {e : HExpr md}, e.Wf →
      (hInstListClosedGo vs d e).Wf ∧
      (hInstListClosedGo vs d e).toExpr = e.toExpr.instantiateList (vs.map HExpr.toExpr) d
  | d, e, he => by
    unfold hInstListClosedGo hBVarBoundLe
    by_cases hle : Nat.ble e.bvarBound d = true
    · rw [ite_eq_left hle]
      have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      exact ⟨he, (Expr.instantiateList_of_bvarBound_le e.toExpr _ d hbb).symm⟩
    · rw [ite_eq_right hle]
      have hgt : d < e.toExpr.bvarBound := by
        have : ¬ (e.bvarBound ≤ d) := fun h => hle (Nat.ble_eq_true_of_le h)
        rw [he.bvarBound_eq] at this; omega
      cases e with
      | bvar _ _ i =>
        dsimp only [HExpr.toExpr, Expr.bvarBound] at hgt ⊢
        rw [instantiateList_bvar_closed hvsCl (by omega), hInstBVarList_eq_nthOpt]
        cases hopt : hListNthOpt vs (i - d) with
        | hit r => exact ⟨hListNthOpt_wf hvsWf hopt, rfl⟩
        | miss rem => exact ⟨.bvar _, rfl⟩
      | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
        dsimp only; exact ⟨he, by rw [Expr.instantiateList.eq_def]; rfl⟩
      | app _ _ f a =>
        obtain ⟨hf, ha⟩ := he.inv_app
        obtain ⟨hf1, hf2⟩ := hInstListClosedGo_spec hvsWf hvsCl d hf
        obtain ⟨ha1, ha2⟩ := hInstListClosedGo_spec hvsWf hvsCl d ha
        exact ⟨.app hf1 ha1, by simp [HExpr.toExpr, Expr.instantiateList, hf2, ha2]⟩
      | lam _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_lam
        obtain ⟨ht1, ht2⟩ := hInstListClosedGo_spec hvsWf hvsCl d ht
        obtain ⟨hb1, hb2⟩ := hInstListClosedGo_spec hvsWf hvsCl (d + 1) hb
        exact ⟨.lam bm ht1 hb1, by simp [HExpr.toExpr, Expr.instantiateList, ht2, hb2]⟩
      | forallE _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_forallE
        obtain ⟨ht1, ht2⟩ := hInstListClosedGo_spec hvsWf hvsCl d ht
        obtain ⟨hb1, hb2⟩ := hInstListClosedGo_spec hvsWf hvsCl (d + 1) hb
        exact ⟨.forallE bm ht1 hb1, by simp [HExpr.toExpr, Expr.instantiateList, ht2, hb2]⟩
      | letE _ _ ty val b lm =>
        obtain ⟨ht, hval, hb⟩ := he.inv_letE
        obtain ⟨ht1, ht2⟩ := hInstListClosedGo_spec hvsWf hvsCl d ht
        obtain ⟨hval1, hval2⟩ := hInstListClosedGo_spec hvsWf hvsCl d hval
        obtain ⟨hb1, hb2⟩ := hInstListClosedGo_spec hvsWf hvsCl (d + 1) hb
        exact ⟨.letE lm ht1 hval1 hb1, by simp [HExpr.toExpr, Expr.instantiateList, ht2, hval2, hb2]⟩
      | proj _ _ s i sub =>
        obtain ⟨hs1, hs2⟩ := hInstListClosedGo_spec hvsWf hvsCl d he.inv_proj
        exact ⟨.proj s i hs1, by simp [HExpr.toExpr, Expr.instantiateList, hs2]⟩

theorem hEqInstListClosedGo_sound {md : Mode} {vs : List (HExpr md)}
    (hvsCl : ∀ v ∈ vs, v.toExpr.bvarBound = 0) :
    ∀ (d : Nat) {ta e : HExpr md}, e.Wf →
      hEqInstListClosedGo vs d ta e = true →
      ta.toExpr = e.toExpr.instantiateList (vs.map HExpr.toExpr) d
  | d, ta, e, he, h => by
    unfold hEqInstListClosedGo hBVarBoundLe at h
    by_cases hle : Nat.ble e.bvarBound d = true
    · rw [ite_eq_left hle] at h
      have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      rw [hexprEqFO_toExpr h, Expr.instantiateList_of_bvarBound_le e.toExpr _ d hbb]
    · rw [ite_eq_right hle] at h
      have hgt : d < e.toExpr.bvarBound := by
        have : ¬ (e.bvarBound ≤ d) := fun h0 => hle (Nat.ble_eq_true_of_le h0)
        rw [he.bvarBound_eq] at this; omega
      cases e with
      | bvar _ _ i =>
        dsimp only [HExpr.toExpr, Expr.bvarBound] at hgt h ⊢
        have hltF : Nat.blt i d = false := by
          cases hb : Nat.blt i d with
          | false => rfl
          | true => have := Nat.le_of_ble_eq_true (show Nat.ble (i + 1) d = true from hb); omega
        simp only [hltF, Bool.false_eq_true, ↓reduceIte] at h
        rw [instantiateList_bvar_closed hvsCl (by omega)]
        cases hopt : hListNthOpt vs (i - d) with
        | hit v =>
          rw [hopt] at h; exact hexprEqFO_toExpr h
        | miss k =>
          rw [hopt] at h
          cases ta with
          | bvar _ _ j =>
            dsimp only [HExpr.toExpr] at h ⊢
            exact congrArg Expr.bvar (Nat.eq_of_beq_eq_true h)
          | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
          | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
            exact nomatch h
      | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
        dsimp only at h
        rw [hexprEqFO_toExpr h, Expr.instantiateList.eq_def]; rfl
      | app _ _ ef ea =>
        obtain ⟨hf, ha⟩ := he.inv_app
        cases ta with
        | app _ _ tf ta' =>
          dsimp only at h
          obtain ⟨haEq, hfEq⟩ := Bool.and_eq_true _ _ |>.mp h
          simp only [HExpr.toExpr, Expr.instantiateList,
            hEqInstListClosedGo_sound hvsCl d hf hfEq,
            hEqInstListClosedGo_sound hvsCl d ha haEq]
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
        | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
          exact nomatch h
      | lam _ _ ety eb ebm =>
        obtain ⟨ht, hb⟩ := he.inv_lam
        cases ta with
        | lam _ _ tty tb tbm =>
          dsimp only at h
          have h1 := (Bool.and_eq_true _ _).mp h
          have h2 := (Bool.and_eq_true _ _).mp h1.1
          have hbm := h2.1
          rw [binderMetaEqFO_eq, beq_iff_eq] at hbm
          simp only [HExpr.toExpr, Expr.instantiateList, hbm,
            hEqInstListClosedGo_sound hvsCl d ht h2.2,
            hEqInstListClosedGo_sound hvsCl (d + 1) hb h1.2]
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
        | app _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
          exact nomatch h
      | forallE _ _ ety eb ebm =>
        obtain ⟨ht, hb⟩ := he.inv_forallE
        cases ta with
        | forallE _ _ tty tb tbm =>
          dsimp only at h
          have h1 := (Bool.and_eq_true _ _).mp h
          have h2 := (Bool.and_eq_true _ _).mp h1.1
          have hbm := h2.1
          rw [binderMetaEqFO_eq, beq_iff_eq] at hbm
          simp only [HExpr.toExpr, Expr.instantiateList, hbm,
            hEqInstListClosedGo_sound hvsCl d ht h2.2,
            hEqInstListClosedGo_sound hvsCl (d + 1) hb h1.2]
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
        | app _ _ _ _ | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
          exact nomatch h
      | letE _ _ ety ev eb elm =>
        obtain ⟨ht, hv, hb⟩ := he.inv_letE
        cases ta with
        | letE _ _ tty tv tb tlm =>
          dsimp only at h
          have h1 := (Bool.and_eq_true _ _).mp h
          have h2 := (Bool.and_eq_true _ _).mp h1.1
          have h3 := (Bool.and_eq_true _ _).mp h2.1
          rw [letMetaEqFO_eq, beq_iff_eq] at h3
          simp only [HExpr.toExpr, Expr.instantiateList, h3.1,
            hEqInstListClosedGo_sound hvsCl d ht h3.2,
            hEqInstListClosedGo_sound hvsCl d hv h2.2,
            hEqInstListClosedGo_sound hvsCl (d + 1) hb h1.2]
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
        | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
          exact nomatch h
      | proj _ _ es ei esub =>
        cases ta with
        | proj _ _ ts ti tsub =>
          dsimp only at h
          have h1 := (Bool.and_eq_true _ _).mp h
          have h2 := (Bool.and_eq_true _ _).mp h1.1
          have hiEq := Nat.eq_of_beq_eq_true h2.1
          have hsEq : ts = es := eq_of_beq (keyEqArr_eq ts es ▸ h2.2)
          simp only [HExpr.toExpr, Expr.instantiateList, hsEq, hiEq,
            hEqInstListClosedGo_sound hvsCl d he.inv_proj h1.2]
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
        | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ =>
          exact nomatch h

theorem hEqInstListClosed_sound {md : Mode} {vs : List (HExpr md)}
    (hvsCl : ∀ v ∈ vs, v.toExpr.bvarBound = 0)
    {ta e : HExpr md} {d : Nat} (he : e.Wf)
    (h : hEqInstListClosed ta e vs d = true) :
    ta.toExpr = e.toExpr.instantiateList (vs.map HExpr.toExpr) d := by
  unfold hEqInstListClosed hBVarBoundLe at h
  cases vs with
  | nil =>
    rw [List.map_nil, Expr.instantiateList_nil]; exact hexprEqFO_toExpr h
  | cons v vs' =>
    dsimp only at h
    by_cases hle : Nat.ble e.bvarBound d = true
    · rw [ite_eq_left hle] at h
      have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      rw [hexprEqFO_toExpr h, Expr.instantiateList_of_bvarBound_le e.toExpr _ d hbb]
    · rw [ite_eq_right hle] at h
      by_cases hsh : (!hIsSmallMeta e.metaW) = true
      · rw [ite_eq_left hsh] at h; exact nomatch h
      · rw [ite_eq_right hsh] at h
        exact hEqInstListClosedGo_sound hvsCl d he h

private theorem expr_instantiateList_singleton {md : Mode} (v : Expr md) :
    ∀ (e : Expr md) (d : Nat), e.instantiateList [v] d = e.instantiate1 v d
  | .bvar i, d => by
    rw [Expr.instantiateList]
    simp only [Expr.instantiate1]
    by_cases hlt : i < d
    · rw [ite_eq_left hlt]
      have hne : ¬ (i = d) := by omega
      have hgt : ¬ (d < i) := by omega
      simp [hne, hgt]
    · rw [ite_eq_right hlt]
      by_cases heq : i = d
      · subst heq
        have hlt1 : i - i < ([v] : List (Expr md)).length := by simp
        rw [dite_eq_left hlt1]
        simp [Expr.instantiateList_nil]
      · have hgt : d < i := by omega
        have hge : ¬ (i - d < ([v] : List (Expr md)).length) := by simp; omega
        rw [dite_eq_right hge]
        simp [heq, hgt]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by
    rw [Expr.instantiateList]; rfl
  | .app f a, d => by
    rw [Expr.instantiateList]
    simp only [Expr.instantiate1, expr_instantiateList_singleton v f d, expr_instantiateList_singleton v a d]
  | .lam ty b _, d => by
    rw [Expr.instantiateList]
    simp only [Expr.instantiate1, expr_instantiateList_singleton v ty d, expr_instantiateList_singleton v b (d + 1)]
  | .forallE ty b _, d => by
    rw [Expr.instantiateList]
    simp only [Expr.instantiate1, expr_instantiateList_singleton v ty d, expr_instantiateList_singleton v b (d + 1)]
  | .letE ty val b _, d => by
    rw [Expr.instantiateList]
    simp only [Expr.instantiate1, expr_instantiateList_singleton v ty d, expr_instantiateList_singleton v val d,
      expr_instantiateList_singleton v b (d + 1)]
  | .proj _ _ sub, d => by
    rw [Expr.instantiateList]
    simp only [Expr.instantiate1, expr_instantiateList_singleton v sub d]

theorem hInstListClosedGo0_eq {md : Mode} (vs : List (HExpr md)) :
    ∀ (e : HExpr md), hInstListClosedGo0 vs e = hInstListClosedGo vs 0 e := by
  intro e
  have hble0 : ∀ x : HExpr md, hBVarBoundLe x 0 = hBVarBoundZero x := fun x => by
    unfold hBVarBoundLe hBVarBoundZero; cases x.bvarBound <;> rfl
  induction e with
  | bvar _ _ _ =>
    conv => lhs; unfold hInstListClosedGo0
    conv => rhs; unfold hInstListClosedGo
    rw [hble0]; dsimp only; split <;> simp
  | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
    conv => lhs; unfold hInstListClosedGo0
    conv => rhs; unfold hInstListClosedGo
    rw [hble0]
  | app _ _ f a ihf iha =>
    conv => lhs; unfold hInstListClosedGo0
    conv => rhs; unfold hInstListClosedGo
    rw [hble0]; dsimp only; split
    · rfl
    · simp only [ihf, iha]
  | lam _ _ ty b bm iht _ =>
    conv => lhs; unfold hInstListClosedGo0
    conv => rhs; unfold hInstListClosedGo
    rw [hble0]; dsimp only; split
    · rfl
    · simp only [iht]
  | forallE _ _ ty b bm iht _ =>
    conv => lhs; unfold hInstListClosedGo0
    conv => rhs; unfold hInstListClosedGo
    rw [hble0]; dsimp only; split
    · rfl
    · simp only [iht]
  | letE _ _ ty val b lm iht ihv _ =>
    conv => lhs; unfold hInstListClosedGo0
    conv => rhs; unfold hInstListClosedGo
    rw [hble0]; dsimp only; split
    · rfl
    · simp only [iht, ihv]
  | proj _ _ s i sub ihs =>
    conv => lhs; unfold hInstListClosedGo0
    conv => rhs; unfold hInstListClosedGo
    rw [hble0]; dsimp only; split
    · rfl
    · simp only [ihs]

theorem hInstListClosed_spec {md : Mode} {vs : List (HExpr md)}
    (hvsWf : ∀ v ∈ vs, v.Wf) (hvsCl : ∀ v ∈ vs, v.toExpr.bvarBound = 0)
    (d : Nat) {e : HExpr md} (he : e.Wf) :
    (hInstListClosed e vs d).Wf ∧
    (hInstListClosed e vs d).toExpr = e.toExpr.instantiateList (vs.map HExpr.toExpr) d := by
  unfold hInstListClosed hBVarBoundZero hBVarBoundLe
  cases vs with
  | nil => exact ⟨he, (Expr.instantiateList_nil e.toExpr d).symm⟩
  | cons v rest =>
    dsimp only
    have hvWf : v.Wf := hvsWf v (List.mem_cons_self ..)
    cases d with
    | zero =>
      by_cases h0 : Nat.beq e.bvarBound 0 = true
      · rw [ite_eq_left h0]
        have hbb : e.toExpr.bvarBound ≤ 0 := he.bvarBound_eq ▸ Nat.le_of_eq (Nat.eq_of_beq_eq_true h0)
        exact ⟨he, (Expr.instantiateList_of_bvarBound_le e.toExpr _ 0 hbb).symm⟩
      · rw [ite_eq_right h0]
        cases rest with
        | nil =>
          dsimp only; rw [hInst1Go0_eq]
          obtain ⟨hwf, hto⟩ := hInst1Go_spec hvWf 0 he
          exact ⟨hwf, hto.trans (by
            have h1 : ([v].map HExpr.toExpr) = [v.toExpr] := rfl
            rw [h1]; exact (expr_instantiateList_singleton v.toExpr e.toExpr 0).symm)⟩
        | cons _ _ =>
          dsimp only; rw [hInstListClosedGo0_eq]; exact hInstListClosedGo_spec hvsWf hvsCl 0 he
    | succ d' =>
      by_cases hle : Nat.ble e.bvarBound (d' + 1) = true
      · rw [ite_eq_left hle]
        have hbb : e.toExpr.bvarBound ≤ d' + 1 := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
        exact ⟨he, (Expr.instantiateList_of_bvarBound_le e.toExpr _ (d' + 1) hbb).symm⟩
      · rw [ite_eq_right hle]
        cases rest with
        | nil =>
          dsimp only
          obtain ⟨hwf, hto⟩ := hInst1Go_spec hvWf (d' + 1) he
          exact ⟨hwf, hto.trans (by
            have h1 : ([v].map HExpr.toExpr) = [v.toExpr] := rfl
            rw [h1]; exact (expr_instantiateList_singleton v.toExpr e.toExpr (d' + 1)).symm)⟩
        | cons _ _ => dsimp only; exact hInstListClosedGo_spec hvsWf hvsCl (d' + 1) he

def InstListOp {md : Mode} (vs : List (HExpr md)) (e : HExpr md) (d : Nat)
    (r : HExpr md) (ch : Bool) : Prop :=
  r.Wf ∧ r.toExpr = e.toExpr.instantiateList (vs.map HExpr.toExpr) d ∧ (ch = false → r = e)

theorem hInstListClosedMemoGo_spec {md : Mode} {vs : List (HExpr md)}
    (hvsWf : ∀ v ∈ vs, v.Wf) (hvsCl : ∀ v ∈ vs, v.toExpr.bvarBound = 0) :
    ∀ (d : Nat) {e : HExpr md} {sm : SubstMemo md} {ic : InternCache md},
      e.Wf → sm.OpOk (InstListOp vs) → ic.Wf →
      let r := hInstListClosedMemoGo vs d e sm ic
      InstListOp vs e d r.val r.changed ∧ r.memo.OpOk (InstListOp vs) ∧ r.intern.Wf
  | d, e, sm, ic, he, hsm, hic => by
    unfold hInstListClosedMemoGo hBVarBoundLe
    by_cases hle : Nat.ble e.bvarBound d = true
    · rw [ite_eq_left hle]
      have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      exact ⟨⟨he, (Expr.instantiateList_of_bvarBound_le e.toExpr _ d hbb).symm, fun _ => rfl⟩, hsm, hic⟩
    · rw [ite_eq_right hle]
      by_cases hsmMeta : hIsSmallMeta e.metaW = true
      · rw [ite_eq_left hsmMeta]
        obtain ⟨hwf, hto⟩ := hInstListClosed_spec hvsWf hvsCl d he
        exact ⟨⟨hwf, hto, fun h => nomatch h⟩, hsm, hic⟩
      rw [ite_eq_right hsmMeta]
      cases e with
      | bvar _ _ i =>
        dsimp only
        by_cases hlt : Nat.blt i d = true
        · rw [ite_eq_left hlt]
          have hid : i < d := Nat.le_of_ble_eq_true hlt
          exact ⟨⟨he, by simp [HExpr.toExpr, Expr.instantiateList, hid], fun _ => rfl⟩, hsm, hic⟩
        · rw [ite_eq_right hlt]
          have hge : d ≤ i := by
            have : ¬ (i < d) := fun h => hlt (Nat.ble_eq_true_of_le h)
            omega
          rw [hInstBVarList_eq_nthOpt]
          cases hopt : hListNthOpt vs (i - d) with
          | hit r =>
            have hto := instantiateList_bvar_closed hvsCl hge
            rw [hopt] at hto
            exact ⟨⟨hListNthOpt_wf hvsWf hopt, hto.symm, fun h => nomatch h⟩, hsm, hic⟩
          | miss rem =>
            have hto := instantiateList_bvar_closed hvsCl hge
            rw [hopt] at hto
            exact ⟨⟨.bvar _, hto.symm, fun h => nomatch h⟩, hsm, hic⟩
      | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
        dsimp only; exact ⟨⟨he, by rw [Expr.instantiateList.eq_def]; rfl, fun _ => rfl⟩, hsm, hic⟩
      | app h m f a =>
        dsimp only
        cases hhit : sm.getHitSized (.app h m f a) d with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨hf, ha⟩ := he.inv_app
          obtain ⟨⟨hfWf, hfTo, hfCh⟩, hsm1, hic1⟩ := hInstListClosedMemoGo_spec hvsWf hvsCl d hf hsm hic
          obtain ⟨⟨haWf, haTo, haCh⟩, hsm2, hic2⟩ := hInstListClosedMemoGo_spec hvsWf hvsCl d ha hsm1 hic1
          dsimp only
          by_cases hnc : (!(hInstListClosedMemoGo vs d f sm ic).changed &&
              !(hInstListClosedMemoGo vs d a (hInstListClosedMemoGo vs d f sm ic).memo
                (hInstListClosedMemoGo vs d f sm ic).intern).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
            have hfEq := hfCh hnc.1; have haEq := haCh hnc.2
            have hto : (HExpr.app h m f a).toExpr =
                (HExpr.app h m f a).toExpr.instantiateList (vs.map HExpr.toExpr) d := by
              rw [hfEq] at hfTo; rw [haEq] at haTo
              simp [HExpr.toExpr, Expr.instantiateList, ← hfTo, ← haTo]
            have hop : InstListOp vs (.app h m f a) d (.app h m f a) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic3⟩ := InternCache.internApp_spec hic2 hfWf haWf
            have hop : InstListOp vs (.app h m f a) d _ true :=
              ⟨.app hfWf haWf, by simp [HExpr.toExpr, Expr.instantiateList, hfTo, haTo],
                fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | lam h m ty b bm =>
        dsimp only
        cases hhit : sm.getHitSized (.lam h m ty b bm) d with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_lam
          obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := hInstListClosedMemoGo_spec hvsWf hvsCl d ht hsm hic
          obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm2, hic2⟩ := hInstListClosedMemoGo_spec hvsWf hvsCl (d + 1) hb hsm1 hic1
          dsimp only
          by_cases hnc : (!(hInstListClosedMemoGo vs d ty sm ic).changed &&
              !(hInstListClosedMemoGo vs (d + 1) b (hInstListClosedMemoGo vs d ty sm ic).memo
                (hInstListClosedMemoGo vs d ty sm ic).intern).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
            have htEq := htCh hnc.1; have hbEq := hbCh hnc.2
            have hto : (HExpr.lam h m ty b bm).toExpr =
                (HExpr.lam h m ty b bm).toExpr.instantiateList (vs.map HExpr.toExpr) d := by
              rw [htEq] at htTo; rw [hbEq] at hbTo
              simp [HExpr.toExpr, Expr.instantiateList, ← htTo, ← hbTo]
            have hop : InstListOp vs (.lam h m ty b bm) d (.lam h m ty b bm) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic3⟩ := InternCache.internLam_spec hic2 bm htWf hbWf
            have hop : InstListOp vs (.lam h m ty b bm) d _ true :=
              ⟨.lam bm htWf hbWf, by simp [HExpr.toExpr, Expr.instantiateList, htTo, hbTo],
                fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | forallE h m ty b bm =>
        dsimp only
        cases hhit : sm.getHitSized (.forallE h m ty b bm) d with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_forallE
          obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := hInstListClosedMemoGo_spec hvsWf hvsCl d ht hsm hic
          obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm2, hic2⟩ := hInstListClosedMemoGo_spec hvsWf hvsCl (d + 1) hb hsm1 hic1
          dsimp only
          by_cases hnc : (!(hInstListClosedMemoGo vs d ty sm ic).changed &&
              !(hInstListClosedMemoGo vs (d + 1) b (hInstListClosedMemoGo vs d ty sm ic).memo
                (hInstListClosedMemoGo vs d ty sm ic).intern).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
            have htEq := htCh hnc.1; have hbEq := hbCh hnc.2
            have hto : (HExpr.forallE h m ty b bm).toExpr =
                (HExpr.forallE h m ty b bm).toExpr.instantiateList (vs.map HExpr.toExpr) d := by
              rw [htEq] at htTo; rw [hbEq] at hbTo
              simp [HExpr.toExpr, Expr.instantiateList, ← htTo, ← hbTo]
            have hop : InstListOp vs (.forallE h m ty b bm) d (.forallE h m ty b bm) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic3⟩ := InternCache.internForallE_spec hic2 bm htWf hbWf
            have hop : InstListOp vs (.forallE h m ty b bm) d _ true :=
              ⟨.forallE bm htWf hbWf, by simp [HExpr.toExpr, Expr.instantiateList, htTo, hbTo],
                fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | letE h m ty val b lm =>
        dsimp only
        cases hhit : sm.getHitSized (.letE h m ty val b lm) d with
        | hit val' ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hval, hb⟩ := he.inv_letE
          have h1 := hInstListClosedMemoGo_spec hvsWf hvsCl d ht hsm hic
          cases hr1 : hInstListClosedMemoGo vs d ty sm ic with
          | mk ty' chT sm1 ic1 =>
            rw [hr1] at h1
            obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := h1
            have h2 := hInstListClosedMemoGo_spec hvsWf hvsCl d hval hsm1 hic1
            cases hr2 : hInstListClosedMemoGo vs d val sm1 ic1 with
            | mk val' chV sm2 ic2 =>
              rw [hr2] at h2
              obtain ⟨⟨hvalWf, hvalTo, hvalCh⟩, hsm2, hic2⟩ := h2
              have h3 := hInstListClosedMemoGo_spec hvsWf hvsCl (d + 1) hb hsm2 hic2
              cases hr3 : hInstListClosedMemoGo vs (d + 1) b sm2 ic2 with
              | mk b' chB sm3 ic3 =>
                rw [hr3] at h3
                obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm3, hic3⟩ := h3
                dsimp only
                by_cases hnc : (!chT && !chV && !chB) = true
                · rw [ite_eq_left hnc]
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
                  have htEq := htCh hnc.1.1; have hvalEq := hvalCh hnc.1.2; have hbEq := hbCh hnc.2
                  have hto : (HExpr.letE h m ty val b lm).toExpr =
                      (HExpr.letE h m ty val b lm).toExpr.instantiateList (vs.map HExpr.toExpr) d := by
                    rw [htEq] at htTo; rw [hvalEq] at hvalTo; rw [hbEq] at hbTo
                    simp only [HExpr.toExpr, Expr.instantiateList, ← htTo, ← hvalTo, ← hbTo]
                  have hop : InstListOp vs (.letE h m ty val b lm) d (.letE h m ty val b lm) false := ⟨he, hto, fun _ => rfl⟩
                  exact ⟨hop, SubstMemo.setFlagSized_opOk hsm3 he hop, hic3⟩
                · rw [ite_eq_right hnc]
                  have hi := InternCache.internLetE_spec hic3 lm htWf hvalWf hbWf
                  cases hres : ic3.internLetE ty' val' b' lm with
                  | mk res ic4 =>
                    rw [hres] at hi; dsimp only at hi
                    obtain ⟨hvalEq, hic4⟩ := hi
                    have hop : InstListOp vs (.letE h m ty val b lm) d res true := by
                      rw [hvalEq]
                      exact ⟨.letE lm htWf hvalWf hbWf,
                        by simp [HExpr.toExpr, Expr.instantiateList, htTo, hvalTo, hbTo], fun h => nomatch h⟩
                    exact ⟨hop, SubstMemo.setFlagSized_opOk hsm3 he hop, hic4⟩
      | proj h m s i sub =>
        dsimp only
        cases hhit : sm.getHitSized (.proj h m s i sub) d with
        | hit val' ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨⟨hsWf, hsTo, hsCh⟩, hsm1, hic1⟩ := hInstListClosedMemoGo_spec hvsWf hvsCl d he.inv_proj hsm hic
          dsimp only
          by_cases hnc : (!(hInstListClosedMemoGo vs d sub sm ic).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.not_eq_true'] at hnc
            have hsEq := hsCh hnc
            have hto : (HExpr.proj h m s i sub).toExpr =
                (HExpr.proj h m s i sub).toExpr.instantiateList (vs.map HExpr.toExpr) d := by
              rw [hsEq] at hsTo
              simp [HExpr.toExpr, Expr.instantiateList, ← hsTo]
            have hop : InstListOp vs (.proj h m s i sub) d (.proj h m s i sub) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic1⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic2⟩ := InternCache.internProj_spec hic1 s i hsWf
            have hop : InstListOp vs (.proj h m s i sub) d _ true :=
              ⟨.proj s i hsWf, by simp [HExpr.toExpr, Expr.instantiateList, hsTo], fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic2⟩

private theorem array_getD_rev_eq {md : Mode} (fvs : Array (HExpr md)) {rel : Nat}
    (hlt : rel < fvs.size) :
    fvs.getD (fvs.size - 1 - rel) HExpr.dummy =
      fvs.toList.reverse[rel]'(by simp [hlt]) := by
  have hlt' : fvs.size - 1 - rel < fvs.size := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some]
  have h1 : fvs.toList.reverse[rel]'(by simp [hlt]) = fvs.toList[fvs.toList.length - 1 - rel]'(by simp; omega) :=
    List.getElem_reverse (by simp [hlt])
  rw [h1]
  simp

private theorem instantiateList_bvar_arr_closed {md : Mode} {fvs : Array (HExpr md)}
    (hcl : ∀ v ∈ fvs.toList, v.toExpr.bvarBound = 0) {d i : Nat} (hle : d ≤ i) :
    (Expr.bvar (md := md) i).instantiateList (fvs.toList.reverse.map HExpr.toExpr) d =
      let rel := i - d
      if Nat.blt rel fvs.size then (fvs.getD (fvs.size - 1 - rel) HExpr.dummy).toExpr
      else .bvar (d + (rel - fvs.size)) := by
  rw [Expr.instantiateList]
  have hlt : ¬ (i < d) := by omega
  rw [ite_eq_right hlt]
  by_cases hrel : i - d < fvs.size
  · have hblt : Nat.blt (i - d) fvs.size = true := Nat.ble_eq_true_of_le hrel
    have hidx : i - d < (fvs.toList.reverse.map HExpr.toExpr).length := by simp [hrel]
    rw [dite_eq_left hidx]
    dsimp only
    rw [ite_eq_left hblt, array_getD_rev_eq fvs hrel, List.getElem_map]
    have hmem : fvs.toList.reverse[i - d]'(by simp [hrel]) ∈ fvs.toList :=
      List.mem_reverse.mp (List.getElem_mem ..)
    exact Expr.instantiateList_of_bvarBound_le _ _ d (by have := hcl _ hmem; omega)
  · have hblt : ¬ (Nat.blt (i - d) fvs.size = true) := fun h => hrel (Nat.le_of_ble_eq_true h)
    have hge : ¬ (i - d < (fvs.toList.reverse.map HExpr.toExpr).length) := by simp [hrel]
    rw [dite_eq_right hge]
    dsimp only
    rw [ite_eq_right hblt]
    congr 1; simp; omega

theorem hInstArrClosedGo_spec {md : Mode} {fvs : Array (HExpr md)}
    (hWf : ∀ v ∈ fvs.toList, v.Wf) (hCl : ∀ v ∈ fvs.toList, v.toExpr.bvarBound = 0) :
    ∀ (d : Nat) {e : HExpr md}, e.Wf →
      (CheckCache.hInstArrClosedGo fvs d e).Wf ∧
      (CheckCache.hInstArrClosedGo fvs d e).toExpr = e.toExpr.instantiateList (fvs.toList.reverse.map HExpr.toExpr) d
  | d, e, he => by
    unfold CheckCache.hInstArrClosedGo hBVarBoundLe
    by_cases hle : Nat.ble e.bvarBound d = true
    · rw [ite_eq_left hle]
      have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      exact ⟨he, (Expr.instantiateList_of_bvarBound_le e.toExpr _ d hbb).symm⟩
    · rw [ite_eq_right hle]
      have hgt : d < e.toExpr.bvarBound := by
        have : ¬ (e.bvarBound ≤ d) := fun h => hle (Nat.ble_eq_true_of_le h)
        rw [he.bvarBound_eq] at this; omega
      cases e with
      | bvar _ _ i =>
        dsimp only [HExpr.toExpr, Expr.bvarBound] at hgt ⊢
        rw [instantiateList_bvar_arr_closed hCl (by omega)]
        dsimp only
        by_cases hrel : Nat.blt (i - d) fvs.size = true
        · rw [ite_eq_left hrel, ite_eq_left hrel]
          have hlt : i - d < fvs.size := Nat.le_of_ble_eq_true hrel
          rw [array_getD_rev_eq fvs hlt]
          exact ⟨hWf _ (List.mem_reverse.mp (List.getElem_mem ..)), rfl⟩
        · rw [ite_eq_right hrel, ite_eq_right hrel]
          exact ⟨.bvar _, rfl⟩
      | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
        dsimp only; exact ⟨he, by rw [Expr.instantiateList.eq_def]; rfl⟩
      | app _ _ f a =>
        obtain ⟨hf, ha⟩ := he.inv_app
        obtain ⟨hf1, hf2⟩ := hInstArrClosedGo_spec hWf hCl d hf
        obtain ⟨ha1, ha2⟩ := hInstArrClosedGo_spec hWf hCl d ha
        exact ⟨.app hf1 ha1, by simp [HExpr.toExpr, Expr.instantiateList, hf2, ha2]⟩
      | lam _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_lam
        obtain ⟨ht1, ht2⟩ := hInstArrClosedGo_spec hWf hCl d ht
        obtain ⟨hb1, hb2⟩ := hInstArrClosedGo_spec hWf hCl (d + 1) hb
        exact ⟨.lam bm ht1 hb1, by simp [HExpr.toExpr, Expr.instantiateList, ht2, hb2]⟩
      | forallE _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_forallE
        obtain ⟨ht1, ht2⟩ := hInstArrClosedGo_spec hWf hCl d ht
        obtain ⟨hb1, hb2⟩ := hInstArrClosedGo_spec hWf hCl (d + 1) hb
        exact ⟨.forallE bm ht1 hb1, by simp [HExpr.toExpr, Expr.instantiateList, ht2, hb2]⟩
      | letE _ _ ty val b lm =>
        obtain ⟨ht, hval, hb⟩ := he.inv_letE
        obtain ⟨ht1, ht2⟩ := hInstArrClosedGo_spec hWf hCl d ht
        obtain ⟨hval1, hval2⟩ := hInstArrClosedGo_spec hWf hCl d hval
        obtain ⟨hb1, hb2⟩ := hInstArrClosedGo_spec hWf hCl (d + 1) hb
        exact ⟨.letE lm ht1 hval1 hb1, by simp [HExpr.toExpr, Expr.instantiateList, ht2, hval2, hb2]⟩
      | proj _ _ s i sub =>
        obtain ⟨hs1, hs2⟩ := hInstArrClosedGo_spec hWf hCl d he.inv_proj
        exact ⟨.proj s i hs1, by simp [HExpr.toExpr, Expr.instantiateList, hs2]⟩

theorem hInstArrClosedMemoGo_spec {md : Mode} {fvs : Array (HExpr md)}
    (hWf : ∀ v ∈ fvs.toList, v.Wf) (hCl : ∀ v ∈ fvs.toList, v.toExpr.bvarBound = 0) :
    ∀ (d : Nat) {e : HExpr md} {sm : SubstMemo md} {ic : InternCache md},
      e.Wf → sm.OpOk (InstListOp fvs.toList.reverse) → ic.Wf →
      let r := CheckCache.hInstArrClosedMemoGo fvs d e sm ic
      InstListOp fvs.toList.reverse e d r.val r.changed ∧
      r.memo.OpOk (InstListOp fvs.toList.reverse) ∧ r.intern.Wf
  | d, e, sm, ic, he, hsm, hic => by
    unfold CheckCache.hInstArrClosedMemoGo hBVarBoundLe
    by_cases hle : Nat.ble e.bvarBound d = true
    · rw [ite_eq_left hle]
      have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      exact ⟨⟨he, (Expr.instantiateList_of_bvarBound_le e.toExpr _ d hbb).symm, fun _ => rfl⟩, hsm, hic⟩
    · rw [ite_eq_right hle]
      by_cases hsmMeta : hIsSmallMeta e.metaW = true
      · rw [ite_eq_left hsmMeta]
        obtain ⟨hwf, hto⟩ := hInstArrClosedGo_spec hWf hCl d he
        exact ⟨⟨hwf, hto, fun h => nomatch h⟩, hsm, hic⟩
      rw [ite_eq_right hsmMeta]
      cases e with
      | bvar _ _ i =>
        dsimp only
        by_cases hlt : Nat.blt i d = true
        · rw [ite_eq_left hlt]
          have hid : i < d := Nat.le_of_ble_eq_true hlt
          exact ⟨⟨he, by simp [HExpr.toExpr, Expr.instantiateList, hid], fun _ => rfl⟩, hsm, hic⟩
        · rw [ite_eq_right hlt]
          have hge : d ≤ i := by
            have : ¬ (i < d) := fun h => hlt (Nat.ble_eq_true_of_le h)
            omega
          have hto := instantiateList_bvar_arr_closed hCl hge
          dsimp only at hto ⊢
          by_cases hrel : Nat.blt (i - d) fvs.size = true
          · rw [ite_eq_left hrel] at hto ⊢
            have hrlt : i - d < fvs.size := Nat.le_of_ble_eq_true hrel
            exact ⟨⟨by rw [array_getD_rev_eq fvs hrlt]; exact hWf _ (List.mem_reverse.mp (List.getElem_mem ..)),
              hto.symm, fun h => nomatch h⟩, hsm, hic⟩
          · rw [ite_eq_right hrel] at hto ⊢
            exact ⟨⟨.bvar _, hto.symm, fun h => nomatch h⟩, hsm, hic⟩
      | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
        dsimp only; exact ⟨⟨he, by rw [Expr.instantiateList.eq_def]; rfl, fun _ => rfl⟩, hsm, hic⟩
      | app h m f a =>
        dsimp only
        cases hhit : sm.getHitSized (.app h m f a) d with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨hf, ha⟩ := he.inv_app
          have h1 := hInstArrClosedMemoGo_spec hWf hCl d hf hsm hic
          cases hr1 : CheckCache.hInstArrClosedMemoGo fvs d f sm ic with
          | mk f' chF sm1 ic1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨⟨hfWf, hfTo, hfCh⟩, hsm1, hic1⟩ := h1
            have h2 := hInstArrClosedMemoGo_spec hWf hCl d ha hsm1 hic1
            cases hr2 : CheckCache.hInstArrClosedMemoGo fvs d a sm1 ic1 with
            | mk a' chA sm2 ic2 =>
              rw [hr2] at h2; dsimp only at h2; obtain ⟨⟨haWf, haTo, haCh⟩, hsm2, hic2⟩ := h2
              dsimp only
              by_cases hnc : (!chF && !chA) = true
              · rw [ite_eq_left hnc]
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
                have hfEq := hfCh hnc.1; have haEq := haCh hnc.2
                have hto : (HExpr.app h m f a).toExpr =
                    (HExpr.app h m f a).toExpr.instantiateList (fvs.toList.reverse.map HExpr.toExpr) d := by
                  rw [hfEq] at hfTo; rw [haEq] at haTo
                  simp only [HExpr.toExpr, Expr.instantiateList, ← hfTo, ← haTo]
                have hop : InstListOp fvs.toList.reverse (.app h m f a) d (.app h m f a) false := ⟨he, hto, fun _ => rfl⟩
                exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
              · rw [ite_eq_right hnc]
                have hi := InternCache.internApp_spec hic2 hfWf haWf
                cases hres : ic2.internApp f' a' with
                | mk res ic3 =>
                  rw [hres] at hi; dsimp only at hi; obtain ⟨hvalEq, hic3⟩ := hi
                  have hop : InstListOp fvs.toList.reverse (.app h m f a) d res true := by
                    rw [hvalEq]
                    exact ⟨.app hfWf haWf, by simp [HExpr.toExpr, Expr.instantiateList, hfTo, haTo], fun h => nomatch h⟩
                  exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | lam h m ty b bm =>
        dsimp only
        cases hhit : sm.getHitSized (.lam h m ty b bm) d with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_lam
          have h1 := hInstArrClosedMemoGo_spec hWf hCl d ht hsm hic
          cases hr1 : CheckCache.hInstArrClosedMemoGo fvs d ty sm ic with
          | mk ty' chT sm1 ic1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := h1
            have h2 := hInstArrClosedMemoGo_spec hWf hCl (d + 1) hb hsm1 hic1
            cases hr2 : CheckCache.hInstArrClosedMemoGo fvs (d + 1) b sm1 ic1 with
            | mk b' chB sm2 ic2 =>
              rw [hr2] at h2; dsimp only at h2; obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm2, hic2⟩ := h2
              dsimp only
              by_cases hnc : (!chT && !chB) = true
              · rw [ite_eq_left hnc]
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
                have htEq := htCh hnc.1; have hbEq := hbCh hnc.2
                have hto : (HExpr.lam h m ty b bm).toExpr =
                    (HExpr.lam h m ty b bm).toExpr.instantiateList (fvs.toList.reverse.map HExpr.toExpr) d := by
                  rw [htEq] at htTo; rw [hbEq] at hbTo
                  simp only [HExpr.toExpr, Expr.instantiateList, ← htTo, ← hbTo]
                have hop : InstListOp fvs.toList.reverse (.lam h m ty b bm) d (.lam h m ty b bm) false := ⟨he, hto, fun _ => rfl⟩
                exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
              · rw [ite_eq_right hnc]
                have hi := InternCache.internLam_spec hic2 bm htWf hbWf
                cases hres : ic2.internLam ty' b' bm with
                | mk res ic3 =>
                  rw [hres] at hi; dsimp only at hi; obtain ⟨hvalEq, hic3⟩ := hi
                  have hop : InstListOp fvs.toList.reverse (.lam h m ty b bm) d res true := by
                    rw [hvalEq]
                    exact ⟨.lam bm htWf hbWf, by simp [HExpr.toExpr, Expr.instantiateList, htTo, hbTo], fun h => nomatch h⟩
                  exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | forallE h m ty b bm =>
        dsimp only
        cases hhit : sm.getHitSized (.forallE h m ty b bm) d with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_forallE
          have h1 := hInstArrClosedMemoGo_spec hWf hCl d ht hsm hic
          cases hr1 : CheckCache.hInstArrClosedMemoGo fvs d ty sm ic with
          | mk ty' chT sm1 ic1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := h1
            have h2 := hInstArrClosedMemoGo_spec hWf hCl (d + 1) hb hsm1 hic1
            cases hr2 : CheckCache.hInstArrClosedMemoGo fvs (d + 1) b sm1 ic1 with
            | mk b' chB sm2 ic2 =>
              rw [hr2] at h2; dsimp only at h2; obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm2, hic2⟩ := h2
              dsimp only
              by_cases hnc : (!chT && !chB) = true
              · rw [ite_eq_left hnc]
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
                have htEq := htCh hnc.1; have hbEq := hbCh hnc.2
                have hto : (HExpr.forallE h m ty b bm).toExpr =
                    (HExpr.forallE h m ty b bm).toExpr.instantiateList (fvs.toList.reverse.map HExpr.toExpr) d := by
                  rw [htEq] at htTo; rw [hbEq] at hbTo
                  simp only [HExpr.toExpr, Expr.instantiateList, ← htTo, ← hbTo]
                have hop : InstListOp fvs.toList.reverse (.forallE h m ty b bm) d (.forallE h m ty b bm) false := ⟨he, hto, fun _ => rfl⟩
                exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
              · rw [ite_eq_right hnc]
                have hi := InternCache.internForallE_spec hic2 bm htWf hbWf
                cases hres : ic2.internForallE ty' b' bm with
                | mk res ic3 =>
                  rw [hres] at hi; dsimp only at hi; obtain ⟨hvalEq, hic3⟩ := hi
                  have hop : InstListOp fvs.toList.reverse (.forallE h m ty b bm) d res true := by
                    rw [hvalEq]
                    exact ⟨.forallE bm htWf hbWf, by simp [HExpr.toExpr, Expr.instantiateList, htTo, hbTo], fun h => nomatch h⟩
                  exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | letE h m ty val b lm =>
        dsimp only
        cases hhit : sm.getHitSized (.letE h m ty val b lm) d with
        | hit val' ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hval, hb⟩ := he.inv_letE
          have h1 := hInstArrClosedMemoGo_spec hWf hCl d ht hsm hic
          cases hr1 : CheckCache.hInstArrClosedMemoGo fvs d ty sm ic with
          | mk ty' chT sm1 ic1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := h1
            have h2 := hInstArrClosedMemoGo_spec hWf hCl d hval hsm1 hic1
            cases hr2 : CheckCache.hInstArrClosedMemoGo fvs d val sm1 ic1 with
            | mk val' chV sm2 ic2 =>
              rw [hr2] at h2; dsimp only at h2; obtain ⟨⟨hvalWf, hvalTo, hvalCh⟩, hsm2, hic2⟩ := h2
              have h3 := hInstArrClosedMemoGo_spec hWf hCl (d + 1) hb hsm2 hic2
              cases hr3 : CheckCache.hInstArrClosedMemoGo fvs (d + 1) b sm2 ic2 with
              | mk b' chB sm3 ic3 =>
                rw [hr3] at h3; dsimp only at h3; obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm3, hic3⟩ := h3
                dsimp only
                by_cases hnc : (!chT && !chV && !chB) = true
                · rw [ite_eq_left hnc]
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
                  have htEq := htCh hnc.1.1; have hvalEq := hvalCh hnc.1.2; have hbEq := hbCh hnc.2
                  have hto : (HExpr.letE h m ty val b lm).toExpr =
                      (HExpr.letE h m ty val b lm).toExpr.instantiateList (fvs.toList.reverse.map HExpr.toExpr) d := by
                    rw [htEq] at htTo; rw [hvalEq] at hvalTo; rw [hbEq] at hbTo
                    simp only [HExpr.toExpr, Expr.instantiateList, ← htTo, ← hvalTo, ← hbTo]
                  have hop : InstListOp fvs.toList.reverse (.letE h m ty val b lm) d (.letE h m ty val b lm) false := ⟨he, hto, fun _ => rfl⟩
                  exact ⟨hop, SubstMemo.setFlagSized_opOk hsm3 he hop, hic3⟩
                · rw [ite_eq_right hnc]
                  have hi := InternCache.internLetE_spec hic3 lm htWf hvalWf hbWf
                  cases hres : ic3.internLetE ty' val' b' lm with
                  | mk res ic4 =>
                    rw [hres] at hi; dsimp only at hi; obtain ⟨hvalEq, hic4⟩ := hi
                    have hop : InstListOp fvs.toList.reverse (.letE h m ty val b lm) d res true := by
                      rw [hvalEq]
                      exact ⟨.letE lm htWf hvalWf hbWf,
                        by simp [HExpr.toExpr, Expr.instantiateList, htTo, hvalTo, hbTo], fun h => nomatch h⟩
                    exact ⟨hop, SubstMemo.setFlagSized_opOk hsm3 he hop, hic4⟩
      | proj h m s i sub =>
        dsimp only
        cases hhit : sm.getHitSized (.proj h m s i sub) d with
        | hit val' ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          have h1 := hInstArrClosedMemoGo_spec hWf hCl d he.inv_proj hsm hic
          cases hr1 : CheckCache.hInstArrClosedMemoGo fvs d sub sm ic with
          | mk sub' chS sm1 ic1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨⟨hsWf, hsTo, hsCh⟩, hsm1, hic1⟩ := h1
            dsimp only
            by_cases hnc : (!chS) = true
            · rw [ite_eq_left hnc]
              simp only [Bool.not_eq_true'] at hnc
              have hsEq := hsCh hnc
              have hto : (HExpr.proj h m s i sub).toExpr =
                  (HExpr.proj h m s i sub).toExpr.instantiateList (fvs.toList.reverse.map HExpr.toExpr) d := by
                rw [hsEq] at hsTo; simp only [HExpr.toExpr, Expr.instantiateList, ← hsTo]
              have hop : InstListOp fvs.toList.reverse (.proj h m s i sub) d (.proj h m s i sub) false := ⟨he, hto, fun _ => rfl⟩
              exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic1⟩
            · rw [ite_eq_right hnc]
              have hi := InternCache.internProj_spec hic1 s i hsWf
              cases hres : ic1.internProj s i sub' with
              | mk res ic2 =>
                rw [hres] at hi; dsimp only at hi; obtain ⟨hvalEq, hic2⟩ := hi
                have hop : InstListOp fvs.toList.reverse (.proj h m s i sub) d res true := by
                  rw [hvalEq]
                  exact ⟨.proj s i hsWf, by simp [HExpr.toExpr, Expr.instantiateList, hsTo], fun h => nomatch h⟩
                exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic2⟩

theorem CheckCache.instArrRevC_spec {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {e : HExpr md} {fvs : Array (HExpr md)}
    (he : e.Wf) (hWf : ∀ v ∈ fvs.toList, v.Wf) (hCl : ∀ v ∈ fvs.toList, v.toExpr.bvarBound = 0)
    (d : Nat) :
    let r := c.instArrRevC e fvs d
    r.val.Wf ∧ r.val.toExpr = e.toExpr.instantiateList (fvs.toList.reverse.map HExpr.toExpr) d ∧
    r.cache.Ok env := by
  unfold CheckCache.instArrRevC hBVarBoundLe
  by_cases hskip : (Nat.beq fvs.size 0 || Nat.ble e.bvarBound d) = true
  · rw [ite_eq_left hskip]
    simp only [Bool.or_eq_true] at hskip
    rcases hskip with h0 | hle
    · have hsz0 : fvs.size = 0 := Nat.eq_of_beq_eq_true h0
      have hnil : fvs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz0)
      rw [hnil]; exact ⟨he, (Expr.instantiateList_nil e.toExpr d).symm, hc⟩
    · have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      exact ⟨he, (Expr.instantiateList_of_bvarBound_le e.toExpr _ d hbb).symm, hc⟩
  · rw [ite_eq_right hskip]
    by_cases h1 : Nat.beq fvs.size 1 = true
    · rw [ite_eq_left h1]
      have hsz1 : fvs.size = 1 := Nat.eq_of_beq_eq_true h1
      have hlt0 : 0 < fvs.size := by omega
      have hlist : fvs.toList = [fvs.getD 0 HExpr.dummy] := by
        cases hl : fvs.toList with
        | nil =>
          have : fvs.toList.length = 0 := by rw [hl]; rfl
          simp [hsz1] at this
        | cons x xs =>
          cases xs with
          | nil =>
            have hx : fvs.getD 0 HExpr.dummy = x := by
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt0, Option.getD_some]
              have : fvs[0]'hlt0 = fvs.toList[0]'(by simp [hsz1]) := rfl
              rw [this]; simp [hl]
            rw [hx]
          | cons _ _ =>
            have : fvs.toList.length ≥ 2 := by rw [hl]; simp
            simp [hsz1] at this
      have hvWf : (fvs.getD 0 HExpr.dummy).Wf := hWf _ (by rw [hlist]; exact List.mem_cons_self ..)
      obtain ⟨hwf, hto, hc'⟩ := c.inst1C_spec hc he hvWf d
      rw [hlist]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil]
      exact ⟨hwf, hto.trans (expr_instantiateList_singleton _ e.toExpr d).symm, hc'⟩
    · rw [ite_eq_right h1]
      by_cases hsm : hIsSmallMeta e.metaW = true
      · rw [ite_eq_left hsm]
        obtain ⟨hwf, hto⟩ := hInstArrClosedGo_spec hWf hCl d he
        exact ⟨hwf, hto, hc⟩
      · rw [ite_eq_right hsm]
        cases e with
        | bvar _ _ i =>
          dsimp only
          by_cases hlt : Nat.blt i d = true
          · rw [ite_eq_left hlt]
            have hid : i < d := Nat.le_of_ble_eq_true hlt
            exact ⟨he, by simp [HExpr.toExpr, Expr.instantiateList, hid], hc⟩
          · rw [ite_eq_right hlt]
            have hge : d ≤ i := by
              have : ¬ (i < d) := fun h => hlt (Nat.ble_eq_true_of_le h)
              omega
            have hto := instantiateList_bvar_arr_closed hCl hge
            dsimp only at hto ⊢
            by_cases hrel : Nat.blt (i - d) fvs.size = true
            · rw [ite_eq_left hrel] at hto ⊢
              have hrlt : i - d < fvs.size := Nat.le_of_ble_eq_true hrel
              exact ⟨by rw [array_getD_rev_eq fvs hrlt]; exact hWf _ (List.mem_reverse.mp (List.getElem_mem ..)),
                hto.symm, hc⟩
            · rw [ite_eq_right hrel] at hto ⊢
              exact ⟨.bvar _, hto.symm, hc⟩
        | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
          dsimp only; exact ⟨he, by rw [Expr.instantiateList.eq_def]; rfl, hc⟩
        | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ =>
          rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
          have hop0 := sm.bump_opOk (InstListOp fvs.toList.reverse) hc.substOk
          obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ := hInstArrClosedMemoGo_spec hWf hCl d he hop0 hc.internOk
          exact ⟨hwf, hto, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
            hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hsm'.1, hic'⟩⟩

private theorem array_getD_range_eq {md : Mode} (argsRev : Array (HExpr md))
    {base count rel : Nat} (hbound : base + count ≤ argsRev.size) (hlt : rel < count) :
    argsRev.getD (base + rel) HExpr.dummy =
      ((argsRev.toList.drop base).take count)[rel]'(by
        rw [List.length_take, List.length_drop, Array.length_toList]; omega) := by
  have hlt' : base + rel < argsRev.size := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some]
  rw [List.getElem_take, List.getElem_drop]
  rfl

private theorem instantiateList_bvar_arr_range_closed {md : Mode} {argsRev : Array (HExpr md)}
    {base count : Nat} (hbound : base + count ≤ argsRev.size)
    (hcl : ∀ v ∈ argsRev.toList, v.toExpr.bvarBound = 0) {d i : Nat} (hle : d ≤ i) :
    (Expr.bvar (md := md) i).instantiateList
        (((argsRev.toList.drop base).take count).map HExpr.toExpr) d =
      let rel := i - d
      if Nat.blt rel count then (argsRev.getD (base + rel) HExpr.dummy).toExpr
      else .bvar (d + (rel - count)) := by
  have hlen : ((argsRev.toList.drop base).take count).length = count := by
    rw [List.length_take, List.length_drop, Array.length_toList]; omega
  rw [Expr.instantiateList]
  have hlt : ¬ (i < d) := by omega
  rw [ite_eq_right hlt]
  by_cases hrel : i - d < count
  · have hblt : Nat.blt (i - d) count = true := Nat.ble_eq_true_of_le hrel
    have hidx : i - d < (((argsRev.toList.drop base).take count).map HExpr.toExpr).length := by
      rw [List.length_map, hlen]; exact hrel
    rw [dite_eq_left hidx]
    dsimp only
    rw [ite_eq_left hblt, array_getD_range_eq argsRev hbound hrel, List.getElem_map]
    have hmem : ((argsRev.toList.drop base).take count)[i - d]'(by rw [hlen]; exact hrel) ∈ argsRev.toList :=
      List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem ..))
    exact Expr.instantiateList_of_bvarBound_le _ _ d (by have := hcl _ hmem; omega)
  · have hblt : ¬ (Nat.blt (i - d) count = true) := fun h => hrel (Nat.le_of_ble_eq_true h)
    have hge : ¬ (i - d < (((argsRev.toList.drop base).take count).map HExpr.toExpr).length) := by
      rw [List.length_map, hlen]; exact hrel
    rw [dite_eq_right hge]
    dsimp only
    rw [ite_eq_right hblt]
    congr 1; rw [List.length_map, hlen]; omega

theorem hInstArrRevRangeGo_spec {md : Mode} {argsRev : Array (HExpr md)}
    {base count : Nat} (hbound : base + count ≤ argsRev.size)
    (hWf : ∀ v ∈ argsRev.toList, v.Wf) (hCl : ∀ v ∈ argsRev.toList, v.toExpr.bvarBound = 0) :
    ∀ (d : Nat) {e : HExpr md}, e.Wf →
      (CheckCache.hInstArrRevRangeGo argsRev base count d e).Wf ∧
      (CheckCache.hInstArrRevRangeGo argsRev base count d e).toExpr =
        e.toExpr.instantiateList (((argsRev.toList.drop base).take count).map HExpr.toExpr) d
  | d, e, he => by
    unfold CheckCache.hInstArrRevRangeGo hBVarBoundLe
    by_cases hle : Nat.ble e.bvarBound d = true
    · rw [ite_eq_left hle]
      have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      exact ⟨he, (Expr.instantiateList_of_bvarBound_le e.toExpr _ d hbb).symm⟩
    · rw [ite_eq_right hle]
      have hgt : d < e.toExpr.bvarBound := by
        have : ¬ (e.bvarBound ≤ d) := fun h => hle (Nat.ble_eq_true_of_le h)
        rw [he.bvarBound_eq] at this; omega
      cases e with
      | bvar _ _ i =>
        dsimp only [HExpr.toExpr, Expr.bvarBound] at hgt ⊢
        rw [instantiateList_bvar_arr_range_closed hbound hCl (by omega)]
        dsimp only
        by_cases hrel : Nat.blt (i - d) count = true
        · rw [ite_eq_left hrel, ite_eq_left hrel]
          have hlt : i - d < count := Nat.le_of_ble_eq_true hrel
          rw [array_getD_range_eq argsRev hbound hlt]
          exact ⟨hWf _ (List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem ..))), rfl⟩
        · rw [ite_eq_right hrel, ite_eq_right hrel]
          exact ⟨.bvar _, rfl⟩
      | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
        dsimp only; exact ⟨he, by rw [Expr.instantiateList.eq_def]; rfl⟩
      | app _ _ f a =>
        obtain ⟨hf, ha⟩ := he.inv_app
        obtain ⟨hf1, hf2⟩ := hInstArrRevRangeGo_spec hbound hWf hCl d hf
        obtain ⟨ha1, ha2⟩ := hInstArrRevRangeGo_spec hbound hWf hCl d ha
        exact ⟨.app hf1 ha1, by simp [HExpr.toExpr, Expr.instantiateList, hf2, ha2]⟩
      | lam _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_lam
        obtain ⟨ht1, ht2⟩ := hInstArrRevRangeGo_spec hbound hWf hCl d ht
        obtain ⟨hb1, hb2⟩ := hInstArrRevRangeGo_spec hbound hWf hCl (d + 1) hb
        exact ⟨.lam bm ht1 hb1, by simp [HExpr.toExpr, Expr.instantiateList, ht2, hb2]⟩
      | forallE _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_forallE
        obtain ⟨ht1, ht2⟩ := hInstArrRevRangeGo_spec hbound hWf hCl d ht
        obtain ⟨hb1, hb2⟩ := hInstArrRevRangeGo_spec hbound hWf hCl (d + 1) hb
        exact ⟨.forallE bm ht1 hb1, by simp [HExpr.toExpr, Expr.instantiateList, ht2, hb2]⟩
      | letE _ _ ty val b lm =>
        obtain ⟨ht, hval, hb⟩ := he.inv_letE
        obtain ⟨ht1, ht2⟩ := hInstArrRevRangeGo_spec hbound hWf hCl d ht
        obtain ⟨hval1, hval2⟩ := hInstArrRevRangeGo_spec hbound hWf hCl d hval
        obtain ⟨hb1, hb2⟩ := hInstArrRevRangeGo_spec hbound hWf hCl (d + 1) hb
        exact ⟨.letE lm ht1 hval1 hb1, by simp [HExpr.toExpr, Expr.instantiateList, ht2, hval2, hb2]⟩
      | proj _ _ s i sub =>
        obtain ⟨hs1, hs2⟩ := hInstArrRevRangeGo_spec hbound hWf hCl d he.inv_proj
        exact ⟨.proj s i hs1, by simp [HExpr.toExpr, Expr.instantiateList, hs2]⟩

theorem hInstArrRevRangeMemoGo_spec {md : Mode} {argsRev : Array (HExpr md)}
    {base count : Nat} (hbound : base + count ≤ argsRev.size)
    (hWf : ∀ v ∈ argsRev.toList, v.Wf) (hCl : ∀ v ∈ argsRev.toList, v.toExpr.bvarBound = 0) :
    ∀ (d : Nat) {e : HExpr md} {sm : SubstMemo md} {ic : InternCache md},
      e.Wf → sm.OpOk (InstListOp ((argsRev.toList.drop base).take count)) → ic.Wf →
      let r := CheckCache.hInstArrRevRangeMemoGo argsRev base count d e sm ic
      InstListOp ((argsRev.toList.drop base).take count) e d r.val r.changed ∧
      r.memo.OpOk (InstListOp ((argsRev.toList.drop base).take count)) ∧ r.intern.Wf
  | d, e, sm, ic, he, hsm, hic => by
    unfold CheckCache.hInstArrRevRangeMemoGo hBVarBoundLe
    by_cases hle : Nat.ble e.bvarBound d = true
    · rw [ite_eq_left hle]
      have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      exact ⟨⟨he, (Expr.instantiateList_of_bvarBound_le e.toExpr _ d hbb).symm, fun _ => rfl⟩, hsm, hic⟩
    · rw [ite_eq_right hle]
      by_cases hsmMeta : hIsSmallMeta e.metaW = true
      · rw [ite_eq_left hsmMeta]
        obtain ⟨hwf, hto⟩ := hInstArrRevRangeGo_spec hbound hWf hCl d he
        exact ⟨⟨hwf, hto, fun h => nomatch h⟩, hsm, hic⟩
      rw [ite_eq_right hsmMeta]
      cases e with
      | bvar _ _ i =>
        dsimp only
        by_cases hlt : Nat.blt i d = true
        · rw [ite_eq_left hlt]
          have hid : i < d := Nat.le_of_ble_eq_true hlt
          exact ⟨⟨he, by simp [HExpr.toExpr, Expr.instantiateList, hid], fun _ => rfl⟩, hsm, hic⟩
        · rw [ite_eq_right hlt]
          have hge : d ≤ i := by
            have : ¬ (i < d) := fun h => hlt (Nat.ble_eq_true_of_le h)
            omega
          have hto := instantiateList_bvar_arr_range_closed hbound hCl hge
          dsimp only at hto ⊢
          by_cases hrel : Nat.blt (i - d) count = true
          · rw [ite_eq_left hrel] at hto ⊢
            have hrlt : i - d < count := Nat.le_of_ble_eq_true hrel
            exact ⟨⟨by rw [array_getD_range_eq argsRev hbound hrlt]; exact hWf _ (List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem ..))),
              hto.symm, fun h => nomatch h⟩, hsm, hic⟩
          · rw [ite_eq_right hrel] at hto ⊢
            exact ⟨⟨.bvar _, hto.symm, fun h => nomatch h⟩, hsm, hic⟩
      | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
        dsimp only; exact ⟨⟨he, by rw [Expr.instantiateList.eq_def]; rfl, fun _ => rfl⟩, hsm, hic⟩
      | app h m f a =>
        dsimp only
        cases hhit : sm.getHitSized (.app h m f a) d with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨hf, ha⟩ := he.inv_app
          have h1 := hInstArrRevRangeMemoGo_spec hbound hWf hCl d hf hsm hic
          cases hr1 : CheckCache.hInstArrRevRangeMemoGo argsRev base count d f sm ic with
          | mk f' chF sm1 ic1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨⟨hfWf, hfTo, hfCh⟩, hsm1, hic1⟩ := h1
            have h2 := hInstArrRevRangeMemoGo_spec hbound hWf hCl d ha hsm1 hic1
            cases hr2 : CheckCache.hInstArrRevRangeMemoGo argsRev base count d a sm1 ic1 with
            | mk a' chA sm2 ic2 =>
              rw [hr2] at h2; dsimp only at h2; obtain ⟨⟨haWf, haTo, haCh⟩, hsm2, hic2⟩ := h2
              dsimp only
              by_cases hnc : (!chF && !chA) = true
              · rw [ite_eq_left hnc]
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
                have hfEq := hfCh hnc.1; have haEq := haCh hnc.2
                have hto : (HExpr.app h m f a).toExpr =
                    (HExpr.app h m f a).toExpr.instantiateList (((argsRev.toList.drop base).take count).map HExpr.toExpr) d := by
                  rw [hfEq] at hfTo; rw [haEq] at haTo
                  simp only [HExpr.toExpr, Expr.instantiateList, ← hfTo, ← haTo]
                have hop : InstListOp ((argsRev.toList.drop base).take count) (.app h m f a) d (.app h m f a) false := ⟨he, hto, fun _ => rfl⟩
                exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
              · rw [ite_eq_right hnc]
                have hi := InternCache.internApp_spec hic2 hfWf haWf
                cases hres : ic2.internApp f' a' with
                | mk res ic3 =>
                  rw [hres] at hi; dsimp only at hi; obtain ⟨hvalEq, hic3⟩ := hi
                  have hop : InstListOp ((argsRev.toList.drop base).take count) (.app h m f a) d res true := by
                    rw [hvalEq]
                    exact ⟨.app hfWf haWf, by simp [HExpr.toExpr, Expr.instantiateList, hfTo, haTo], fun h => nomatch h⟩
                  exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | lam h m ty b bm =>
        dsimp only
        cases hhit : sm.getHitSized (.lam h m ty b bm) d with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_lam
          have h1 := hInstArrRevRangeMemoGo_spec hbound hWf hCl d ht hsm hic
          cases hr1 : CheckCache.hInstArrRevRangeMemoGo argsRev base count d ty sm ic with
          | mk ty' chT sm1 ic1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := h1
            have h2 := hInstArrRevRangeMemoGo_spec hbound hWf hCl (d + 1) hb hsm1 hic1
            cases hr2 : CheckCache.hInstArrRevRangeMemoGo argsRev base count (d + 1) b sm1 ic1 with
            | mk b' chB sm2 ic2 =>
              rw [hr2] at h2; dsimp only at h2; obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm2, hic2⟩ := h2
              dsimp only
              by_cases hnc : (!chT && !chB) = true
              · rw [ite_eq_left hnc]
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
                have htEq := htCh hnc.1; have hbEq := hbCh hnc.2
                have hto : (HExpr.lam h m ty b bm).toExpr =
                    (HExpr.lam h m ty b bm).toExpr.instantiateList (((argsRev.toList.drop base).take count).map HExpr.toExpr) d := by
                  rw [htEq] at htTo; rw [hbEq] at hbTo
                  simp only [HExpr.toExpr, Expr.instantiateList, ← htTo, ← hbTo]
                have hop : InstListOp ((argsRev.toList.drop base).take count) (.lam h m ty b bm) d (.lam h m ty b bm) false := ⟨he, hto, fun _ => rfl⟩
                exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
              · rw [ite_eq_right hnc]
                have hi := InternCache.internLam_spec hic2 bm htWf hbWf
                cases hres : ic2.internLam ty' b' bm with
                | mk res ic3 =>
                  rw [hres] at hi; dsimp only at hi; obtain ⟨hvalEq, hic3⟩ := hi
                  have hop : InstListOp ((argsRev.toList.drop base).take count) (.lam h m ty b bm) d res true := by
                    rw [hvalEq]
                    exact ⟨.lam bm htWf hbWf, by simp [HExpr.toExpr, Expr.instantiateList, htTo, hbTo], fun h => nomatch h⟩
                  exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | forallE h m ty b bm =>
        dsimp only
        cases hhit : sm.getHitSized (.forallE h m ty b bm) d with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_forallE
          have h1 := hInstArrRevRangeMemoGo_spec hbound hWf hCl d ht hsm hic
          cases hr1 : CheckCache.hInstArrRevRangeMemoGo argsRev base count d ty sm ic with
          | mk ty' chT sm1 ic1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := h1
            have h2 := hInstArrRevRangeMemoGo_spec hbound hWf hCl (d + 1) hb hsm1 hic1
            cases hr2 : CheckCache.hInstArrRevRangeMemoGo argsRev base count (d + 1) b sm1 ic1 with
            | mk b' chB sm2 ic2 =>
              rw [hr2] at h2; dsimp only at h2; obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm2, hic2⟩ := h2
              dsimp only
              by_cases hnc : (!chT && !chB) = true
              · rw [ite_eq_left hnc]
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
                have htEq := htCh hnc.1; have hbEq := hbCh hnc.2
                have hto : (HExpr.forallE h m ty b bm).toExpr =
                    (HExpr.forallE h m ty b bm).toExpr.instantiateList (((argsRev.toList.drop base).take count).map HExpr.toExpr) d := by
                  rw [htEq] at htTo; rw [hbEq] at hbTo
                  simp only [HExpr.toExpr, Expr.instantiateList, ← htTo, ← hbTo]
                have hop : InstListOp ((argsRev.toList.drop base).take count) (.forallE h m ty b bm) d (.forallE h m ty b bm) false := ⟨he, hto, fun _ => rfl⟩
                exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
              · rw [ite_eq_right hnc]
                have hi := InternCache.internForallE_spec hic2 bm htWf hbWf
                cases hres : ic2.internForallE ty' b' bm with
                | mk res ic3 =>
                  rw [hres] at hi; dsimp only at hi; obtain ⟨hvalEq, hic3⟩ := hi
                  have hop : InstListOp ((argsRev.toList.drop base).take count) (.forallE h m ty b bm) d res true := by
                    rw [hvalEq]
                    exact ⟨.forallE bm htWf hbWf, by simp [HExpr.toExpr, Expr.instantiateList, htTo, hbTo], fun h => nomatch h⟩
                  exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | letE h m ty val b lm =>
        dsimp only
        cases hhit : sm.getHitSized (.letE h m ty val b lm) d with
        | hit val' ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hval, hb⟩ := he.inv_letE
          have h1 := hInstArrRevRangeMemoGo_spec hbound hWf hCl d ht hsm hic
          cases hr1 : CheckCache.hInstArrRevRangeMemoGo argsRev base count d ty sm ic with
          | mk ty' chT sm1 ic1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := h1
            have h2 := hInstArrRevRangeMemoGo_spec hbound hWf hCl d hval hsm1 hic1
            cases hr2 : CheckCache.hInstArrRevRangeMemoGo argsRev base count d val sm1 ic1 with
            | mk val' chV sm2 ic2 =>
              rw [hr2] at h2; dsimp only at h2; obtain ⟨⟨hvalWf, hvalTo, hvalCh⟩, hsm2, hic2⟩ := h2
              have h3 := hInstArrRevRangeMemoGo_spec hbound hWf hCl (d + 1) hb hsm2 hic2
              cases hr3 : CheckCache.hInstArrRevRangeMemoGo argsRev base count (d + 1) b sm2 ic2 with
              | mk b' chB sm3 ic3 =>
                rw [hr3] at h3; dsimp only at h3; obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm3, hic3⟩ := h3
                dsimp only
                by_cases hnc : (!chT && !chV && !chB) = true
                · rw [ite_eq_left hnc]
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
                  have htEq := htCh hnc.1.1; have hvalEq := hvalCh hnc.1.2; have hbEq := hbCh hnc.2
                  have hto : (HExpr.letE h m ty val b lm).toExpr =
                      (HExpr.letE h m ty val b lm).toExpr.instantiateList (((argsRev.toList.drop base).take count).map HExpr.toExpr) d := by
                    rw [htEq] at htTo; rw [hvalEq] at hvalTo; rw [hbEq] at hbTo
                    simp only [HExpr.toExpr, Expr.instantiateList, ← htTo, ← hvalTo, ← hbTo]
                  have hop : InstListOp ((argsRev.toList.drop base).take count) (.letE h m ty val b lm) d (.letE h m ty val b lm) false := ⟨he, hto, fun _ => rfl⟩
                  exact ⟨hop, SubstMemo.setFlagSized_opOk hsm3 he hop, hic3⟩
                · rw [ite_eq_right hnc]
                  have hi := InternCache.internLetE_spec hic3 lm htWf hvalWf hbWf
                  cases hres : ic3.internLetE ty' val' b' lm with
                  | mk res ic4 =>
                    rw [hres] at hi; dsimp only at hi; obtain ⟨hvalEq, hic4⟩ := hi
                    have hop : InstListOp ((argsRev.toList.drop base).take count) (.letE h m ty val b lm) d res true := by
                      rw [hvalEq]
                      exact ⟨.letE lm htWf hvalWf hbWf,
                        by simp [HExpr.toExpr, Expr.instantiateList, htTo, hvalTo, hbTo], fun h => nomatch h⟩
                    exact ⟨hop, SubstMemo.setFlagSized_opOk hsm3 he hop, hic4⟩
      | proj h m s i sub =>
        dsimp only
        cases hhit : sm.getHitSized (.proj h m s i sub) d with
        | hit val' ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          have h1 := hInstArrRevRangeMemoGo_spec hbound hWf hCl d he.inv_proj hsm hic
          cases hr1 : CheckCache.hInstArrRevRangeMemoGo argsRev base count d sub sm ic with
          | mk sub' chS sm1 ic1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨⟨hsWf, hsTo, hsCh⟩, hsm1, hic1⟩ := h1
            dsimp only
            by_cases hnc : (!chS) = true
            · rw [ite_eq_left hnc]
              simp only [Bool.not_eq_true'] at hnc
              have hsEq := hsCh hnc
              have hto : (HExpr.proj h m s i sub).toExpr =
                  (HExpr.proj h m s i sub).toExpr.instantiateList (((argsRev.toList.drop base).take count).map HExpr.toExpr) d := by
                rw [hsEq] at hsTo; simp only [HExpr.toExpr, Expr.instantiateList, ← hsTo]
              have hop : InstListOp ((argsRev.toList.drop base).take count) (.proj h m s i sub) d (.proj h m s i sub) false := ⟨he, hto, fun _ => rfl⟩
              exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic1⟩
            · rw [ite_eq_right hnc]
              have hi := InternCache.internProj_spec hic1 s i hsWf
              cases hres : ic1.internProj s i sub' with
              | mk res ic2 =>
                rw [hres] at hi; dsimp only at hi; obtain ⟨hvalEq, hic2⟩ := hi
                have hop : InstListOp ((argsRev.toList.drop base).take count) (.proj h m s i sub) d res true := by
                  rw [hvalEq]
                  exact ⟨.proj s i hsWf, by simp [HExpr.toExpr, Expr.instantiateList, hsTo], fun h => nomatch h⟩
                exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic2⟩

theorem CheckCache.instArrRevRangeC_spec {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {e : HExpr md} {argsRev : Array (HExpr md)} {base count : Nat}
    (hbound : base + count ≤ argsRev.size)
    (he : e.Wf) (hWf : ∀ v ∈ argsRev.toList, v.Wf) (hCl : ∀ v ∈ argsRev.toList, v.toExpr.bvarBound = 0)
    (d : Nat) :
    let r := c.instArrRevRangeC e argsRev base count d
    r.val.Wf ∧
    r.val.toExpr = e.toExpr.instantiateList (((argsRev.toList.drop base).take count).map HExpr.toExpr) d ∧
    r.cache.Ok env := by
  unfold CheckCache.instArrRevRangeC hBVarBoundLe
  by_cases hskip : (Nat.beq count 0 || Nat.ble e.bvarBound d) = true
  · rw [ite_eq_left hskip]
    simp only [Bool.or_eq_true] at hskip
    rcases hskip with h0 | hle
    · have hc0 : count = 0 := Nat.eq_of_beq_eq_true h0
      rw [hc0]; simp only [List.take_zero, List.map_nil]
      exact ⟨he, (Expr.instantiateList_nil e.toExpr d).symm, hc⟩
    · have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      exact ⟨he, (Expr.instantiateList_of_bvarBound_le e.toExpr _ d hbb).symm, hc⟩
  · rw [ite_eq_right hskip]
    by_cases h1 : Nat.beq count 1 = true
    · rw [ite_eq_left h1]
      have hc1 : count = 1 := Nat.eq_of_beq_eq_true h1
      have hltB : base < argsRev.size := by omega
      have hdrop : argsRev.toList.drop base =
          argsRev.toList[base]'(by rw [Array.length_toList]; exact hltB) :: argsRev.toList.drop (base + 1) :=
        List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hltB)
      have hgd : argsRev.getD base HExpr.dummy = argsRev.toList[base]'(by rw [Array.length_toList]; exact hltB) := by
        simp [Array.getD, hltB]
      have hslice1 : (argsRev.toList.drop base).take count = [argsRev.getD base HExpr.dummy] := by
        rw [hc1, hdrop, List.take_succ_cons, List.take_zero, hgd]
      have hvWf : (argsRev.getD base HExpr.dummy).Wf := hgd ▸ hWf _ (List.getElem_mem ..)
      obtain ⟨hwf, hto, hc'⟩ := c.inst1C_spec hc he hvWf d
      rw [hslice1]; simp only [List.map_cons, List.map_nil]
      exact ⟨hwf, hto.trans (expr_instantiateList_singleton _ e.toExpr d).symm, hc'⟩
    · rw [ite_eq_right h1]
      by_cases hsm : hIsSmallMeta e.metaW = true
      · rw [ite_eq_left hsm]
        obtain ⟨hwf, hto⟩ := hInstArrRevRangeGo_spec hbound hWf hCl d he
        exact ⟨hwf, hto, hc⟩
      · rw [ite_eq_right hsm]
        cases e with
        | bvar _ _ i =>
          dsimp only
          by_cases hlt : Nat.blt i d = true
          · rw [ite_eq_left hlt]
            have hid : i < d := Nat.le_of_ble_eq_true hlt
            exact ⟨he, by simp [HExpr.toExpr, Expr.instantiateList, hid], hc⟩
          · rw [ite_eq_right hlt]
            have hge : d ≤ i := by
              have : ¬ (i < d) := fun h => hlt (Nat.ble_eq_true_of_le h)
              omega
            have hto := instantiateList_bvar_arr_range_closed hbound hCl hge
            dsimp only at hto ⊢
            by_cases hrel : Nat.blt (i - d) count = true
            · rw [ite_eq_left hrel] at hto ⊢
              have hrlt : i - d < count := Nat.le_of_ble_eq_true hrel
              exact ⟨by rw [array_getD_range_eq argsRev hbound hrlt]; exact hWf _ (List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem ..))),
                hto.symm, hc⟩
            · rw [ite_eq_right hrel] at hto ⊢
              exact ⟨.bvar _, hto.symm, hc⟩
        | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
          dsimp only; exact ⟨he, by rw [Expr.instantiateList.eq_def]; rfl, hc⟩
        | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ =>
          rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
          have hop0 := sm.bump_opOk (InstListOp ((argsRev.toList.drop base).take count)) hc.substOk
          obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ := hInstArrRevRangeMemoGo_spec hbound hWf hCl d he hop0 hc.internOk
          exact ⟨hwf, hto, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
            hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hsm'.1, hic'⟩⟩

theorem CheckCache.instListClosedC_spec {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {e : HExpr md} {vs : List (HExpr md)}
    (he : e.Wf) (hvsWf : ∀ v ∈ vs, v.Wf) (hvsCl : ∀ v ∈ vs, v.toExpr.bvarBound = 0) (d : Nat) :
    let r := c.instListClosedC e vs d
    r.val.Wf ∧ r.val.toExpr = e.toExpr.instantiateList (vs.map HExpr.toExpr) d ∧ r.cache.Ok env := by
  unfold CheckCache.instListClosedC hBVarBoundLe
  cases vs with
  | nil => exact ⟨he, (Expr.instantiateList_nil e.toExpr d).symm, hc⟩
  | cons v rest =>
    dsimp only
    have hvWf : v.Wf := hvsWf v (List.mem_cons_self ..)
    by_cases hle : Nat.ble e.bvarBound d = true
    · rw [ite_eq_left hle]
      have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      exact ⟨he, (Expr.instantiateList_of_bvarBound_le e.toExpr _ d hbb).symm, hc⟩
    · rw [ite_eq_right hle]
      by_cases hsm : hIsSmallMeta e.metaW = true
      · rw [ite_eq_left hsm]
        cases rest with
        | nil =>
          obtain ⟨hwf, hto⟩ := hInst1_spec hvWf d he
          have heq := expr_instantiateList_singleton v.toExpr e.toExpr d
          exact ⟨hwf, hto.trans heq.symm, hc⟩
        | cons _ _ =>
          obtain ⟨hwf, hto⟩ := hInstListClosed_spec hvsWf hvsCl d he
          exact ⟨hwf, hto, hc⟩
      · rw [ite_eq_right hsm]
        cases e with
        | bvar _ _ i =>
          dsimp only
          by_cases hlt : Nat.blt i d = true
          · rw [ite_eq_left hlt]
            have hid : i < d := Nat.le_of_ble_eq_true hlt
            exact ⟨he, by simp [HExpr.toExpr, Expr.instantiateList, hid], hc⟩
          · rw [ite_eq_right hlt]
            have hge : d ≤ i := by
              have : ¬ (i < d) := fun h => hlt (Nat.ble_eq_true_of_le h)
              omega
            rw [hInstBVarList_eq_nthOpt]
            cases hopt : hListNthOpt (v :: rest) (i - d) with
            | hit r =>
              have hto := instantiateList_bvar_closed hvsCl hge
              rw [hopt] at hto
              exact ⟨hListNthOpt_wf hvsWf hopt, hto.symm, hc⟩
            | miss rem =>
              have hto := instantiateList_bvar_closed hvsCl hge
              rw [hopt] at hto
              exact ⟨.bvar _, hto.symm, hc⟩
        | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
          dsimp only; exact ⟨he, by rw [Expr.instantiateList.eq_def]; rfl, hc⟩
        | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ =>
          rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
          cases rest with
          | nil =>
            have hop0 := sm.bump_opOk (Inst1Op v) hc.substOk
            obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ := hInst1MemoGo_spec hvWf d he hop0 hc.internOk
            exact ⟨hwf, hto.trans (expr_instantiateList_singleton v.toExpr _ d).symm, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk,
              hc.annotOk, hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk,
              hsm'.1, hic'⟩⟩
          | cons v2 rest2 =>
            by_cases hlong : hListLongerThan 16 (v2 :: rest2) = true
            · rw [ite_eq_left hlong]
              let fvs := (v :: v2 :: rest2).reverse.toArray
              have hfvsRev : fvs.toList.reverse = v :: v2 :: rest2 := by simp [fvs]
              have hfvsList : fvs.toList = (v :: v2 :: rest2).reverse := by simp [fvs]
              have hfvsWf : ∀ x ∈ fvs.toList, x.Wf := fun x hx =>
                hvsWf x (List.mem_reverse.mp (hfvsList ▸ hx))
              have hfvsCl : ∀ x ∈ fvs.toList, x.toExpr.bvarBound = 0 := fun x hx =>
                hvsCl x (List.mem_reverse.mp (hfvsList ▸ hx))
              have hop0 := sm.bump_opOk (InstListOp fvs.toList.reverse) hc.substOk
              obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ :=
                hInstArrClosedMemoGo_spec hfvsWf hfvsCl d he hop0 hc.internOk
              rw [hfvsRev] at hto
              exact ⟨hwf, hto, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk,
                hc.annotOk, hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk,
                hsm'.1, hic'⟩⟩
            · rw [ite_eq_right hlong]
              have hop0 := sm.bump_opOk (InstListOp (v :: v2 :: rest2)) hc.substOk
              obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ :=
                hInstListClosedMemoGo_spec hvsWf hvsCl d he hop0 hc.internOk
              exact ⟨hwf, hto, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk,
                hc.annotOk, hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk,
                hsm'.1, hic'⟩⟩

theorem hNatOpResult_sound {md : Mode} {c : Key md} {n₁ n₂ : Nat} {res : HExpr md}
    (h : hNatOpResult c n₁ n₂ = some res) :
    res.Wf ∧ natOpResultFO (md := md) c n₁ n₂ = some res.toExpr := by
  unfold hNatOpResult at h
  split at h
  · exact nomatch h
  · cases hr : natOpResultFO (md := md) c n₁ n₂ with
    | none => rw [hr] at h; exact nomatch h
    | some e =>
      rw [hr] at h
      cases e with
      | lit l =>
        dsimp only at h; injection h with heq; subst heq
        exact ⟨.lit l, rfl⟩
      | const k us =>
        dsimp only at h; injection h with heq; subst heq
        exact ⟨.const k us, rfl⟩
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ =>
        dsimp only at h; injection h with heq; subst heq
        exact ⟨HExpr.Wf.ofExpr _, by rw [HExpr.toExpr_ofExpr]⟩

/-! ### 7.6 `hInstLevelParams`, `hAllLevelParamsDefined`, `hWscopedC`, `hExprListFvarLeavesSubC` -/

private theorem expr_instLevelParams_of_maxLP_zero {md : Mode} (ks : List LevelParam)
    (us : List Level) {e : Expr md} (h0 : exprMaxLevelParamFO e = 0) :
    e.instantiateLevelParams ks us = e :=
  Expr.instantiateLevelParams_eq_self ((exprMaxLevelParamFO_eq_zero_iff e).mp h0)

theorem hInstLevelParamsGo_spec {md : Mode} (ks : List LevelParam) (us : List Level) :
    ∀ {e : HExpr md}, e.Wf →
      (hInstLevelParamsGo ks us e).Wf ∧
      (hInstLevelParamsGo ks us e).toExpr = e.toExpr.instantiateLevelParams ks us
  | e, he => by
    unfold hInstLevelParamsGo hMaxLPZero
    by_cases h0 : Nat.beq e.maxLP 0 = true
    · rw [ite_eq_left h0]
      have hm0 : exprMaxLevelParamFO e.toExpr = 0 := he.maxLP_eq ▸ Nat.eq_of_beq_eq_true h0
      exact ⟨he, (expr_instLevelParams_of_maxLP_zero ks us hm0).symm⟩
    · rw [ite_eq_right h0]
      cases e with
      | bvar _ _ _ | lit _ _ _ => exact ⟨he, rfl⟩
      | fvar _ _ idx ty =>
        obtain ⟨ht1, ht2⟩ := hInstLevelParamsGo_spec ks us he.inv_fvar
        dsimp only
        by_cases hs : hexprEqFO (hInstLevelParamsGo ks us ty) ty = true
        · rw [ite_eq_left hs]
          exact ⟨he, by simp [HExpr.toExpr, Expr.instantiateLevelParams, ← ht2, hexprEqFO_toExpr hs]⟩
        · rw [ite_eq_right hs]
          exact ⟨.fvar idx ht1, by simp [HExpr.toExpr, Expr.instantiateLevelParams, ht2]⟩
      | sort _ _ u =>
        dsimp only
        by_cases hs : levelEqFO (levelSubstFO ks us u) u = true
        · rw [ite_eq_left hs]
          rw [levelEqFO_eq, beq_iff_eq, levelSubstFO_eq] at hs
          exact ⟨he, by simp [HExpr.toExpr, Expr.instantiateLevelParams, hs]⟩
        · rw [ite_eq_right hs]
          exact ⟨.sort _, by simp [HExpr.toExpr, Expr.instantiateLevelParams, levelSubstFO_eq]⟩
      | const _ _ n vs =>
        dsimp only
        by_cases hs : levelListEqFO (levelSubstListFO ks us vs) vs = true
        · rw [ite_eq_left hs]
          rw [levelListEqFO_eq, beq_iff_eq, levelSubstListFO_eq] at hs
          exact ⟨he, by simp [HExpr.toExpr, Expr.instantiateLevelParams, hs]⟩
        · rw [ite_eq_right hs]
          exact ⟨.const _ _, by simp [HExpr.toExpr, Expr.instantiateLevelParams, levelSubstListFO_eq]⟩
      | app _ _ f a =>
        obtain ⟨hf, ha⟩ := he.inv_app
        obtain ⟨hf1, hf2⟩ := hInstLevelParamsGo_spec ks us hf
        obtain ⟨ha1, ha2⟩ := hInstLevelParamsGo_spec ks us ha
        dsimp only
        by_cases hs : (hexprEqFO (hInstLevelParamsGo ks us f) f && hexprEqFO (hInstLevelParamsGo ks us a) a) = true
        · rw [ite_eq_left hs]
          simp only [Bool.and_eq_true] at hs
          exact ⟨he, by simp [HExpr.toExpr, Expr.instantiateLevelParams, ← hf2, ← ha2,
            hexprEqFO_toExpr hs.1, hexprEqFO_toExpr hs.2]⟩
        · rw [ite_eq_right hs]
          exact ⟨.app hf1 ha1, by simp [HExpr.toExpr, Expr.instantiateLevelParams, hf2, ha2]⟩
      | lam _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_lam
        obtain ⟨ht1, ht2⟩ := hInstLevelParamsGo_spec ks us ht
        obtain ⟨hb1, hb2⟩ := hInstLevelParamsGo_spec ks us hb
        dsimp only
        by_cases hs : (hexprEqFO (hInstLevelParamsGo ks us ty) ty && hexprEqFO (hInstLevelParamsGo ks us b) b &&
            pwEqFO (substPWFO ks us bm.pw) bm.pw) = true
        · rw [ite_eq_left hs]
          simp only [Bool.and_eq_true, pwEqFO_eq, beq_iff_eq] at hs
          exact ⟨he, by
            simp only [HExpr.toExpr, Expr.instantiateLevelParams, ← ht2, ← hb2,
              hexprEqFO_toExpr hs.1.1, hexprEqFO_toExpr hs.1.2, ← substPWFO_eq, hs.2]⟩
        · rw [ite_eq_right hs]
          exact ⟨.lam _ ht1 hb1, by simp [HExpr.toExpr, Expr.instantiateLevelParams, ht2, hb2, substPWFO_eq]⟩
      | forallE _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_forallE
        obtain ⟨ht1, ht2⟩ := hInstLevelParamsGo_spec ks us ht
        obtain ⟨hb1, hb2⟩ := hInstLevelParamsGo_spec ks us hb
        dsimp only
        by_cases hs : (hexprEqFO (hInstLevelParamsGo ks us ty) ty && hexprEqFO (hInstLevelParamsGo ks us b) b &&
            pwEqFO (substPWFO ks us bm.pw) bm.pw) = true
        · rw [ite_eq_left hs]
          simp only [Bool.and_eq_true, pwEqFO_eq, beq_iff_eq] at hs
          exact ⟨he, by
            simp only [HExpr.toExpr, Expr.instantiateLevelParams, ← ht2, ← hb2,
              hexprEqFO_toExpr hs.1.1, hexprEqFO_toExpr hs.1.2, ← substPWFO_eq, hs.2]⟩
        · rw [ite_eq_right hs]
          exact ⟨.forallE _ ht1 hb1, by simp [HExpr.toExpr, Expr.instantiateLevelParams, ht2, hb2, substPWFO_eq]⟩
      | letE _ _ ty val b lm =>
        obtain ⟨ht, hval, hb⟩ := he.inv_letE
        obtain ⟨ht1, ht2⟩ := hInstLevelParamsGo_spec ks us ht
        obtain ⟨hval1, hval2⟩ := hInstLevelParamsGo_spec ks us hval
        obtain ⟨hb1, hb2⟩ := hInstLevelParamsGo_spec ks us hb
        dsimp only
        by_cases hs : (hexprEqFO (hInstLevelParamsGo ks us ty) ty && hexprEqFO (hInstLevelParamsGo ks us val) val &&
            hexprEqFO (hInstLevelParamsGo ks us b) b) = true
        · rw [ite_eq_left hs]
          simp only [Bool.and_eq_true] at hs
          exact ⟨he, by simp [HExpr.toExpr, Expr.instantiateLevelParams, ← ht2, ← hval2, ← hb2,
            hexprEqFO_toExpr hs.1.1, hexprEqFO_toExpr hs.1.2, hexprEqFO_toExpr hs.2]⟩
        · rw [ite_eq_right hs]
          exact ⟨.letE lm ht1 hval1 hb1, by simp [HExpr.toExpr, Expr.instantiateLevelParams, ht2, hval2, hb2]⟩
      | proj _ _ s i sub =>
        obtain ⟨hs1, hs2⟩ := hInstLevelParamsGo_spec ks us he.inv_proj
        dsimp only
        by_cases hs : hexprEqFO (hInstLevelParamsGo ks us sub) sub = true
        · rw [ite_eq_left hs]
          exact ⟨he, by simp [HExpr.toExpr, Expr.instantiateLevelParams, ← hs2, hexprEqFO_toExpr hs]⟩
        · rw [ite_eq_right hs]
          exact ⟨.proj s i hs1, by simp [HExpr.toExpr, Expr.instantiateLevelParams, hs2]⟩

def InstLPOp {md : Mode} (ks : List LevelParam) (us : List Level)
    (e : HExpr md) (_ : Nat) (r : HExpr md) (ch : Bool) : Prop :=
  r.Wf ∧ r.toExpr = e.toExpr.instantiateLevelParams ks us ∧ (ch = false → r = e)

theorem hInstLevelParamsMemoGo_spec {md : Mode} (ks : List LevelParam) (us : List Level) :
    ∀ {e : HExpr md} {sm : SubstMemo md} {ic : InternCache md},
      e.Wf → sm.OpOk (InstLPOp ks us) → ic.Wf →
      let r := hInstLevelParamsMemoGo ks us e sm ic
      InstLPOp ks us e 0 r.val r.changed ∧ r.memo.OpOk (InstLPOp ks us) ∧ r.intern.Wf
  | e, sm, ic, he, hsm, hic => by
    unfold hInstLevelParamsMemoGo hMaxLPZero
    by_cases h0 : Nat.beq e.maxLP 0 = true
    · rw [ite_eq_left h0]
      have hm0 : exprMaxLevelParamFO e.toExpr = 0 := he.maxLP_eq ▸ Nat.eq_of_beq_eq_true h0
      exact ⟨⟨he, (expr_instLevelParams_of_maxLP_zero ks us hm0).symm, fun _ => rfl⟩, hsm, hic⟩
    · rw [ite_eq_right h0]
      by_cases hsmMeta : hIsSmallMeta e.metaW = true
      · rw [ite_eq_left hsmMeta]
        obtain ⟨hwf, hto⟩ := hInstLevelParamsGo_spec ks us he
        refine ⟨⟨hwf, hto, fun h => ?_⟩, hsm, hic⟩
        by_cases heq : hexprEqFO (hInstLevelParamsGo ks us e) e = true
        · exact hwf.eq_of_hexprEqFO he heq
        · exfalso; simp [heq] at h
      rw [ite_eq_right hsmMeta]
      cases e with
      | bvar _ _ _ | lit _ _ _ => exact ⟨⟨he, rfl, fun _ => rfl⟩, hsm, hic⟩
      | sort _ _ u =>
        dsimp only
        by_cases heq : levelEqFO (levelSubstFO ks us u) u = true
        · rw [ite_eq_left heq]
          rw [levelEqFO_eq, beq_iff_eq, levelSubstFO_eq] at heq
          exact ⟨⟨he, by simp [HExpr.toExpr, Expr.instantiateLevelParams, heq], fun _ => rfl⟩, hsm, hic⟩
        · rw [ite_eq_right heq]
          exact ⟨⟨.sort _, by simp [HExpr.toExpr, Expr.instantiateLevelParams, levelSubstFO_eq],
            fun h => nomatch h⟩, hsm, hic⟩
      | const _ _ n vs =>
        dsimp only
        by_cases heq : levelListEqFO (levelSubstListFO ks us vs) vs = true
        · rw [ite_eq_left heq]
          rw [levelListEqFO_eq, beq_iff_eq, levelSubstListFO_eq] at heq
          exact ⟨⟨he, by simp [HExpr.toExpr, Expr.instantiateLevelParams, heq], fun _ => rfl⟩, hsm, hic⟩
        · rw [ite_eq_right heq]
          exact ⟨⟨.const _ _, by simp [HExpr.toExpr, Expr.instantiateLevelParams, levelSubstListFO_eq],
            fun h => nomatch h⟩, hsm, hic⟩
      | fvar h m idx ty =>
        dsimp only
        cases hhit : sm.getHitSized (.fvar h m idx ty) 0 with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := hInstLevelParamsMemoGo_spec ks us he.inv_fvar hsm hic
          dsimp only
          by_cases hnc : (!(hInstLevelParamsMemoGo ks us ty sm ic).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.not_eq_true'] at hnc
            have htEq := htCh hnc
            have hto : (HExpr.fvar h m idx ty).toExpr = (HExpr.fvar h m idx ty).toExpr.instantiateLevelParams ks us := by
              rw [htEq] at htTo; simp [HExpr.toExpr, Expr.instantiateLevelParams, ← htTo]
            have hop : InstLPOp ks us (.fvar h m idx ty) 0 (.fvar h m idx ty) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic1⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic2⟩ := InternCache.internFVar_spec hic1 idx htWf
            have hop : InstLPOp ks us (.fvar h m idx ty) 0 _ true :=
              ⟨.fvar idx htWf, by simp [HExpr.toExpr, Expr.instantiateLevelParams, htTo], fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic2⟩
      | app h m f a =>
        dsimp only
        cases hhit : sm.getHitSized (.app h m f a) 0 with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨hf, ha⟩ := he.inv_app
          obtain ⟨⟨hfWf, hfTo, hfCh⟩, hsm1, hic1⟩ := hInstLevelParamsMemoGo_spec ks us hf hsm hic
          obtain ⟨⟨haWf, haTo, haCh⟩, hsm2, hic2⟩ := hInstLevelParamsMemoGo_spec ks us ha hsm1 hic1
          dsimp only
          by_cases hnc : (!(hInstLevelParamsMemoGo ks us f sm ic).changed &&
              !(hInstLevelParamsMemoGo ks us a (hInstLevelParamsMemoGo ks us f sm ic).memo
                (hInstLevelParamsMemoGo ks us f sm ic).intern).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
            have hfEq := hfCh hnc.1; have haEq := haCh hnc.2
            have hto : (HExpr.app h m f a).toExpr = (HExpr.app h m f a).toExpr.instantiateLevelParams ks us := by
              rw [hfEq] at hfTo; rw [haEq] at haTo
              simp [HExpr.toExpr, Expr.instantiateLevelParams, ← hfTo, ← haTo]
            have hop : InstLPOp ks us (.app h m f a) 0 (.app h m f a) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic3⟩ := InternCache.internApp_spec hic2 hfWf haWf
            have hop : InstLPOp ks us (.app h m f a) 0 _ true :=
              ⟨.app hfWf haWf, by simp [HExpr.toExpr, Expr.instantiateLevelParams, hfTo, haTo], fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | lam h m ty b bm =>
        dsimp only
        cases hhit : sm.getHitSized (.lam h m ty b bm) 0 with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_lam
          obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := hInstLevelParamsMemoGo_spec ks us ht hsm hic
          obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm2, hic2⟩ := hInstLevelParamsMemoGo_spec ks us hb hsm1 hic1
          dsimp only
          by_cases hnc : (!(hInstLevelParamsMemoGo ks us ty sm ic).changed &&
              !(hInstLevelParamsMemoGo ks us b (hInstLevelParamsMemoGo ks us ty sm ic).memo
                (hInstLevelParamsMemoGo ks us ty sm ic).intern).changed &&
              pwEqFO (substPWFO ks us bm.pw) bm.pw) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.and_eq_true, Bool.not_eq_true', pwEqFO_eq, beq_iff_eq, substPWFO_eq] at hnc
            have htEq := htCh hnc.1.1; have hbEq := hbCh hnc.1.2
            have hto : (HExpr.lam h m ty b bm).toExpr = (HExpr.lam h m ty b bm).toExpr.instantiateLevelParams ks us := by
              rw [htEq] at htTo; rw [hbEq] at hbTo
              simp [HExpr.toExpr, Expr.instantiateLevelParams, ← htTo, ← hbTo, hnc.2]
            have hop : InstLPOp ks us (.lam h m ty b bm) 0 (.lam h m ty b bm) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic3⟩ := InternCache.internLam_spec hic2 { bm with pw := substPWFO ks us bm.pw } htWf hbWf
            have hop : InstLPOp ks us (.lam h m ty b bm) 0 _ true :=
              ⟨.lam { bm with pw := substPWFO ks us bm.pw } htWf hbWf,
                by simp [HExpr.toExpr, Expr.instantiateLevelParams, htTo, hbTo, substPWFO_eq],
                fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | forallE h m ty b bm =>
        dsimp only
        cases hhit : sm.getHitSized (.forallE h m ty b bm) 0 with
        | hit val ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_forallE
          obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := hInstLevelParamsMemoGo_spec ks us ht hsm hic
          obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm2, hic2⟩ := hInstLevelParamsMemoGo_spec ks us hb hsm1 hic1
          dsimp only
          by_cases hnc : (!(hInstLevelParamsMemoGo ks us ty sm ic).changed &&
              !(hInstLevelParamsMemoGo ks us b (hInstLevelParamsMemoGo ks us ty sm ic).memo
                (hInstLevelParamsMemoGo ks us ty sm ic).intern).changed &&
              pwEqFO (substPWFO ks us bm.pw) bm.pw) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.and_eq_true, Bool.not_eq_true', pwEqFO_eq, beq_iff_eq, substPWFO_eq] at hnc
            have htEq := htCh hnc.1.1; have hbEq := hbCh hnc.1.2
            have hto : (HExpr.forallE h m ty b bm).toExpr = (HExpr.forallE h m ty b bm).toExpr.instantiateLevelParams ks us := by
              rw [htEq] at htTo; rw [hbEq] at hbTo
              simp [HExpr.toExpr, Expr.instantiateLevelParams, ← htTo, ← hbTo, hnc.2]
            have hop : InstLPOp ks us (.forallE h m ty b bm) 0 (.forallE h m ty b bm) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic2⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic3⟩ := InternCache.internForallE_spec hic2 { bm with pw := substPWFO ks us bm.pw } htWf hbWf
            have hop : InstLPOp ks us (.forallE h m ty b bm) 0 _ true :=
              ⟨.forallE { bm with pw := substPWFO ks us bm.pw } htWf hbWf,
                by simp [HExpr.toExpr, Expr.instantiateLevelParams, htTo, hbTo, substPWFO_eq],
                fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm2 he hop, hic3⟩
      | letE h m ty val b lm =>
        dsimp only
        cases hhit : sm.getHitSized (.letE h m ty val b lm) 0 with
        | hit val' ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨ht, hval, hb⟩ := he.inv_letE
          have h1 := hInstLevelParamsMemoGo_spec ks us ht hsm hic
          cases hr1 : hInstLevelParamsMemoGo ks us ty sm ic with
          | mk ty' chT sm1 ic1 =>
            rw [hr1] at h1
            obtain ⟨⟨htWf, htTo, htCh⟩, hsm1, hic1⟩ := h1
            have h2 := hInstLevelParamsMemoGo_spec ks us hval hsm1 hic1
            cases hr2 : hInstLevelParamsMemoGo ks us val sm1 ic1 with
            | mk val' chV sm2 ic2 =>
              rw [hr2] at h2
              obtain ⟨⟨hvalWf, hvalTo, hvalCh⟩, hsm2, hic2⟩ := h2
              have h3 := hInstLevelParamsMemoGo_spec ks us hb hsm2 hic2
              cases hr3 : hInstLevelParamsMemoGo ks us b sm2 ic2 with
              | mk b' chB sm3 ic3 =>
                rw [hr3] at h3
                obtain ⟨⟨hbWf, hbTo, hbCh⟩, hsm3, hic3⟩ := h3
                dsimp only
                by_cases hnc : (!chT && !chV && !chB) = true
                · rw [ite_eq_left hnc]
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc
                  have htEq := htCh hnc.1.1; have hvalEq := hvalCh hnc.1.2; have hbEq := hbCh hnc.2
                  have hto : (HExpr.letE h m ty val b lm).toExpr = (HExpr.letE h m ty val b lm).toExpr.instantiateLevelParams ks us := by
                    rw [htEq] at htTo; rw [hvalEq] at hvalTo; rw [hbEq] at hbTo
                    simp [HExpr.toExpr, Expr.instantiateLevelParams, ← htTo, ← hvalTo, ← hbTo]
                  have hop : InstLPOp ks us (.letE h m ty val b lm) 0 (.letE h m ty val b lm) false := ⟨he, hto, fun _ => rfl⟩
                  exact ⟨hop, SubstMemo.setFlagSized_opOk hsm3 he hop, hic3⟩
                · rw [ite_eq_right hnc]
                  have hi := InternCache.internLetE_spec hic3 lm htWf hvalWf hbWf
                  cases hres : ic3.internLetE ty' val' b' lm with
                  | mk res ic4 =>
                    rw [hres] at hi; dsimp only at hi
                    obtain ⟨hvalEq, hic4⟩ := hi
                    have hop : InstLPOp ks us (.letE h m ty val b lm) 0 res true := by
                      rw [hvalEq]
                      exact ⟨.letE lm htWf hvalWf hbWf,
                        by simp [HExpr.toExpr, Expr.instantiateLevelParams, htTo, hvalTo, hbTo], fun h => nomatch h⟩
                    exact ⟨hop, SubstMemo.setFlagSized_opOk hsm3 he hop, hic4⟩
      | proj h m s i sub =>
        dsimp only
        cases hhit : sm.getHitSized (.proj h m s i sub) 0 with
        | hit val' ch => exact ⟨sm.getHitSized_opOk hsm he hhit, hsm, hic⟩
        | miss =>
          obtain ⟨⟨hsWf, hsTo, hsCh⟩, hsm1, hic1⟩ := hInstLevelParamsMemoGo_spec ks us he.inv_proj hsm hic
          dsimp only
          by_cases hnc : (!(hInstLevelParamsMemoGo ks us sub sm ic).changed) = true
          · rw [ite_eq_left hnc]
            simp only [Bool.not_eq_true'] at hnc
            have hsEq := hsCh hnc
            have hto : (HExpr.proj h m s i sub).toExpr = (HExpr.proj h m s i sub).toExpr.instantiateLevelParams ks us := by
              rw [hsEq] at hsTo; simp [HExpr.toExpr, Expr.instantiateLevelParams, ← hsTo]
            have hop : InstLPOp ks us (.proj h m s i sub) 0 (.proj h m s i sub) false := ⟨he, hto, fun _ => rfl⟩
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic1⟩
          · rw [ite_eq_right hnc]
            obtain ⟨hvalEq, hic2⟩ := InternCache.internProj_spec hic1 s i hsWf
            have hop : InstLPOp ks us (.proj h m s i sub) 0 (HExpr.mkProj _ _ _) true :=
              ⟨.proj s i hsWf, by simp [HExpr.toExpr, Expr.instantiateLevelParams, hsTo], fun h => nomatch h⟩
            rw [← hvalEq] at hop
            exact ⟨hop, SubstMemo.setFlagSized_opOk hsm1 he hop, hic2⟩

theorem CheckCache.instLevelParamsC_spec {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) (ks : List LevelParam) (us : List Level) {e : HExpr md} (he : e.Wf) :
    let r := c.instLevelParamsC ks us e
    r.val.Wf ∧ r.val.toExpr = e.toExpr.instantiateLevelParams ks us ∧ r.cache.Ok env := by
  unfold CheckCache.instLevelParamsC hMaxLPZero
  cases ks with
  | nil => exact ⟨he, (exprInstLevelParams_nil us e.toExpr).symm, hc⟩
  | cons k ks' =>
    by_cases h0 : Nat.beq e.maxLP 0 = true
    · rw [ite_eq_left h0]
      have hm0 : exprMaxLevelParamFO e.toExpr = 0 := he.maxLP_eq ▸ Nat.eq_of_beq_eq_true h0
      exact ⟨he, (expr_instLevelParams_of_maxLP_zero (k :: ks') us hm0).symm, hc⟩
    · rw [ite_eq_right h0]
      by_cases hsm : hIsSmallMeta e.metaW = true
      · rw [ite_eq_left hsm]
        obtain ⟨hwf, hto⟩ := hInstLevelParamsGo_spec (k :: ks') us he
        exact ⟨hwf, hto, hc⟩
      · rw [ite_eq_right hsm]
        cases e with
        | bvar _ _ _ | lit _ _ _ => exact ⟨he, rfl, hc⟩
        | sort _ _ u =>
          dsimp only
          by_cases heq : levelEqFO (levelSubstFO (k :: ks') us u) u = true
          · rw [ite_eq_left heq]; rw [levelEqFO_eq, beq_iff_eq, levelSubstFO_eq] at heq
            exact ⟨he, by simp [HExpr.toExpr, Expr.instantiateLevelParams, heq], hc⟩
          · rw [ite_eq_right heq]
            exact ⟨.sort _, by simp [HExpr.toExpr, Expr.instantiateLevelParams, levelSubstFO_eq], hc⟩
        | const _ _ n vs =>
          dsimp only
          by_cases heq : levelListEqFO (levelSubstListFO (k :: ks') us vs) vs = true
          · rw [ite_eq_left heq]; rw [levelListEqFO_eq, beq_iff_eq, levelSubstListFO_eq] at heq
            exact ⟨he, by simp [HExpr.toExpr, Expr.instantiateLevelParams, heq], hc⟩
          · rw [ite_eq_right heq]
            exact ⟨.const _ _, by simp [HExpr.toExpr, Expr.instantiateLevelParams, levelSubstListFO_eq], hc⟩
        | fvar _ _ _ _ | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ =>
          rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
          have hop0 := sm.bump_opOk (InstLPOp (k :: ks') us) hc.substOk
          obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ := hInstLevelParamsMemoGo_spec (k :: ks') us he hop0 hc.internOk
          exact ⟨hwf, hto, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk,
            hc.defeqOk, hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hsm'.1, hic'⟩⟩

private theorem cf_levelParamsRangeFrom_spec :
    ∀ (k : Nat) (ps : List LevelParam) (n : Nat),
      levelParamsRangeFrom k ps = some n →
      k ≤ n ∧ ∀ p : Nat, p ∈ ps ↔ k ≤ p ∧ p < n
  | k, [], n, h => by
    unfold levelParamsRangeFrom at h
    obtain rfl := Option.some.inj h
    exact ⟨Nat.le_refl _, fun p => by simp⟩
  | k, p :: ps, n, h => by
    unfold levelParamsRangeFrom at h
    by_cases hpk : Nat.beq (p : Nat) k = true
    · rw [ite_eq_left hpk] at h
      have hpeq : p = k := Nat.eq_of_beq_eq_true hpk
      subst hpeq
      obtain ⟨hle, hrest⟩ := cf_levelParamsRangeFrom_spec (p + 1) ps n h
      refine ⟨by omega, fun q => ?_⟩
      simp only [List.mem_cons, hrest q]
      constructor
      · intro hq; rcases hq with rfl | ⟨h1, h2⟩ <;> omega
      · intro ⟨h1, h2⟩
        by_cases heq : q = p
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, h2⟩
    · rw [ite_eq_right hpk] at h; exact nomatch h

private theorem cf_levelParamsRangeLen_spec {params : List LevelParam} {n : Nat}
    (h : levelParamsRangeLen params = some n) :
    ∀ p : LevelParam, p ∈ params ↔ p < n := by
  unfold levelParamsRangeLen at h
  cases params with
  | nil =>
    dsimp only at h
    obtain rfl := Option.some.inj h
    intro p; simp
  | cons p ps =>
    dsimp only at h
    by_cases hp0 : Nat.beq (p : Nat) 0 = true
    · rw [ite_eq_left hp0] at h
      have hpeq : p = 0 := Nat.eq_of_beq_eq_true hp0
      subst hpeq
      obtain ⟨hle, hrest⟩ := cf_levelParamsRangeFrom_spec 1 ps n h
      intro q
      simp only [List.mem_cons, hrest q]
      constructor
      · intro hq
        rcases hq with rfl | ⟨_, h2⟩
        · exact Nat.lt_of_lt_of_le Nat.zero_lt_one hle
        · exact h2
      · intro hlt
        by_cases hq0 : q = 0
        · exact Or.inl hq0
        · exact Or.inr ⟨Nat.pos_of_ne_zero hq0, hlt⟩
    · rw [ite_eq_right hp0] at h
      cases hrf : levelParamsRangeFrom 0 ps with
      | none => rw [hrf] at h; dsimp only at h; exact nomatch h
      | some m =>
        rw [hrf] at h; dsimp only at h
        by_cases hpm : Nat.beq (p : Nat) m = true
        · rw [ite_eq_left hpm] at h
          have hpeq : p = m := Nat.eq_of_beq_eq_true hpm
          obtain rfl := Option.some.inj h
          subst hpeq
          obtain ⟨_, hrest⟩ := cf_levelParamsRangeFrom_spec 0 ps p hrf
          intro q
          simp only [List.mem_cons, hrest q]
          constructor
          · intro hq
            rcases hq with rfl | ⟨_, h2⟩
            · exact Nat.lt_succ_self _
            · exact Nat.lt_succ_of_lt h2
          · intro hlt
            by_cases hqp : q = p
            · exact Or.inl hqp
            · exact Or.inr ⟨Nat.zero_le _, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hqp⟩
        · rw [ite_eq_right hpm] at h; exact nomatch h

theorem hAllLevelParamsDefinedGo_eq {md : Mode} (params : List LevelParam) :
    ∀ {e : HExpr md}, e.Wf →
      hAllLevelParamsDefinedGo params e = e.toExpr.allLevelParamsDefined params
  | e, he => by
    unfold hAllLevelParamsDefinedGo hMaxLPZero
    by_cases h0 : Nat.beq e.maxLP 0 = true
    · rw [ite_eq_left h0]
      have hm0 : exprMaxLevelParamFO e.toExpr = 0 := he.maxLP_eq ▸ Nat.eq_of_beq_eq_true h0
      have hnil : e.toExpr.allLevelParamsDefined [] = true :=
        (exprMaxLevelParamFO_le_iff (n := 0) (fun p => by simp) e.toExpr).mp (by omega)
      have hmono : ∀ (x : Expr md), x.allLevelParamsDefined [] = true →
          x.allLevelParamsDefined params = true := by
        intro x
        have hlmono : ∀ (l : Level), l.allParamsDefined [] = true → l.allParamsDefined params = true := by
          intro l; induction l with
          | zero => intro _; rfl
          | succ _ ih => exact ih
          | max _ _ iha ihb | imax _ _ iha ihb =>
            intro h; simp only [Level.allParamsDefined, Bool.and_eq_true] at h ⊢
            exact ⟨iha h.1, ihb h.2⟩
          | param _ => intro h; simp [Level.allParamsDefined] at h
        induction x with
        | bvar _ | lit _ => intro _; rfl
        | sort u => exact hlmono u
        | const _ vs =>
          intro h; simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h ⊢
          exact fun u hu => hlmono u (h u hu)
        | fvar _ _ iht => exact iht
        | app _ _ ihf iha =>
          intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
          exact ⟨ihf h.1, iha h.2⟩
        | lam _ _ bm iht ihb | forallE _ _ bm iht ihb =>
          intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
          refine ⟨⟨iht h.1.1, ihb h.1.2⟩, ?_⟩
          cases hpw : bm.pw with
          | never => simp [PropWhen.paramsDefined_never]
          | ifAllZero ps =>
            rw [hpw] at h
            cases ps with
            | nil => simp [PropWhen.paramsDefined_ifAllZero]
            | cons p rest => simp [PropWhen.paramsDefined_ifAllZero] at h
        | letE _ _ _ _ iht ihv ihb =>
          intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
          exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
        | proj _ _ _ ihs => exact ihs
      exact (hmono e.toExpr hnil).symm
    · rw [ite_eq_right h0]
      cases e with
      | bvar _ _ _ | lit _ _ _ => rfl
      | fvar _ _ _ ty => exact hAllLevelParamsDefinedGo_eq params he.inv_fvar
      | sort _ _ u => simp [HExpr.toExpr, Expr.allLevelParamsDefined, levelAllParamsDefinedFO_eq]
      | const _ _ _ vs => simp [HExpr.toExpr, Expr.allLevelParamsDefined, levelListAllParamsDefinedFO_eq]
      | app _ _ f a =>
        obtain ⟨hf, ha⟩ := he.inv_app
        simp [HExpr.toExpr, Expr.allLevelParamsDefined, hAllLevelParamsDefinedGo_eq params hf,
          hAllLevelParamsDefinedGo_eq params ha]
      | lam _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_lam
        simp [HExpr.toExpr, Expr.allLevelParamsDefined, hAllLevelParamsDefinedGo_eq params ht,
          hAllLevelParamsDefinedGo_eq params hb, pwParamsDefinedFO_eq]
      | forallE _ _ ty b bm =>
        obtain ⟨ht, hb⟩ := he.inv_forallE
        simp [HExpr.toExpr, Expr.allLevelParamsDefined, hAllLevelParamsDefinedGo_eq params ht,
          hAllLevelParamsDefinedGo_eq params hb, pwParamsDefinedFO_eq]
      | letE _ _ ty v b _ =>
        obtain ⟨ht, hv, hb⟩ := he.inv_letE
        simp [HExpr.toExpr, Expr.allLevelParamsDefined, hAllLevelParamsDefinedGo_eq params ht,
          hAllLevelParamsDefinedGo_eq params hv, hAllLevelParamsDefinedGo_eq params hb]
      | proj _ _ _ _ s => exact hAllLevelParamsDefinedGo_eq params he.inv_proj

theorem hAllLevelParamsDefined_eq {md : Mode} (params : List LevelParam) {e : HExpr md}
    (he : e.Wf) : hAllLevelParamsDefined params e = e.toExpr.allLevelParamsDefined params := by
  unfold hAllLevelParamsDefined
  by_cases h0 : Nat.beq e.maxLP 0 = true
  · rw [ite_eq_left h0]
    have hgo := hAllLevelParamsDefinedGo_eq params he
    unfold hAllLevelParamsDefinedGo hMaxLPZero at hgo
    rw [ite_eq_left h0] at hgo
    exact hgo
  · rw [ite_eq_right h0]
    cases hr : levelParamsRangeLen params with
    | none => exact hAllLevelParamsDefinedGo_eq params he
    | some n =>
      rw [Bool.eq_iff_iff, ← exprMaxLevelParamFO_le_iff (cf_levelParamsRangeLen_spec hr) e.toExpr, ← he.maxLP_eq]
      exact ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

/-! ### 7.7 `hWscopedC`, `hExprListWscopedC`, and `hExprListFvarLeavesSubC` soundness -/

def exprFvarTypesWscoped {md : Mode} : Expr md → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar idx ty => fvarBoundDeep ty ≤ idx ∧ exprFvarTypesWscoped ty
  | .app f a => exprFvarTypesWscoped f ∧ exprFvarTypesWscoped a
  | .lam ty b _ | .forallE ty b _ => exprFvarTypesWscoped ty ∧ exprFvarTypesWscoped b
  | .letE ty v b _ => exprFvarTypesWscoped ty ∧ exprFvarTypesWscoped v ∧ exprFvarTypesWscoped b
  | .proj _ _ s => exprFvarTypesWscoped s

private theorem exprFvarTypesWscoped_of_zero {md : Mode} {e : Expr md}
    (h : fvarBoundDeep e = 0) : exprFvarTypesWscoped e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => trivial
  | fvar idx ty _ => simp [fvarBoundDeep] at h
  | app f a ihf iha =>
    simp only [fvarBoundDeep, Nat.max_eq_zero_iff] at h
    exact ⟨ihf h.1, iha h.2⟩
  | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
    simp only [fvarBoundDeep, Nat.max_eq_zero_iff] at h
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b _ iht ihv ihb =>
    simp only [fvarBoundDeep, Nat.max_eq_zero_iff] at h
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | proj _ _ s ihs =>
    dsimp only [fvarBoundDeep] at h
    exact ihs h

private theorem wscopedB_of_fvarBoundDeep_and_types {md : Mode} :
    ∀ {e : Expr md} {d : Nat}, fvarBoundDeep e ≤ d → exprFvarTypesWscoped e → e.wscopedB d = true
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => by
    rw [Expr.wscopedB.eq_def]
  | .fvar idx ty, d, hfv, ⟨htfv, htw⟩ => by
    dsimp only [fvarBoundDeep] at hfv
    rw [Expr.wscopedB.eq_def]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, wscopedB_of_fvarBoundDeep_and_types htfv htw⟩
  | .app f a, d, hfv, ⟨hf, ha⟩ => by
    dsimp only [fvarBoundDeep] at hfv
    rw [Expr.wscopedB.eq_def]; simp only [Bool.and_eq_true]
    exact ⟨wscopedB_of_fvarBoundDeep_and_types (by omega) hf,
           wscopedB_of_fvarBoundDeep_and_types (by omega) ha⟩
  | .lam ty b _, d, hfv, ⟨ht, hb⟩ | .forallE ty b _, d, hfv, ⟨ht, hb⟩ => by
    dsimp only [fvarBoundDeep] at hfv
    rw [Expr.wscopedB.eq_def]; simp only [Bool.and_eq_true]
    exact ⟨wscopedB_of_fvarBoundDeep_and_types (by omega) ht,
           wscopedB_of_fvarBoundDeep_and_types (by omega) hb⟩
  | .letE ty v b _, d, hfv, ⟨ht, hv, hb⟩ => by
    dsimp only [fvarBoundDeep] at hfv
    rw [Expr.wscopedB.eq_def]; simp only [Bool.and_eq_true]
    exact ⟨⟨wscopedB_of_fvarBoundDeep_and_types (by omega) ht,
            wscopedB_of_fvarBoundDeep_and_types (by omega) hv⟩,
           wscopedB_of_fvarBoundDeep_and_types (by omega) hb⟩
  | .proj _ _ s, d, hfv, hs => by
    dsimp only [fvarBoundDeep] at hfv
    rw [Expr.wscopedB.eq_def]; exact wscopedB_of_fvarBoundDeep_and_types hfv hs

def WscopedOp {md : Mode} (e : HExpr md) (_ : Nat) (_ : HExpr md) (_ : Bool) : Prop :=
  exprFvarTypesWscoped e.toExpr

theorem hFvarTypesWscopedMemoGo_sound {md : Mode} (tag : Nat) :
    ∀ {e : HExpr md} {sm : SubstMemo md},
      e.Wf → sm.OpOk WscopedOp →
      let r := hFvarTypesWscopedMemoGo tag e sm
      (r.ok = true → exprFvarTypesWscoped e.toExpr) ∧ r.memo.OpOk WscopedOp
  | e, sm, he, hsm => by
    unfold hFvarTypesWscopedMemoGo hFVarBoundZero hFVarBoundLe
    by_cases h0 : Nat.beq e.fvarBound 0 = true
    · rw [ite_eq_left h0]
      exact ⟨fun _ => exprFvarTypesWscoped_of_zero (he.fvarBound_eq ▸ Nat.eq_of_beq_eq_true h0), hsm⟩
    · rw [ite_eq_right h0]
      cases e with
      | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
        exact ⟨fun _ => trivial, hsm⟩
      | fvar h m idx ty =>
        dsimp only
        cases hhit : sm.getHit (.fvar h m idx ty) tag with
        | hit _ _ =>
          exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
        | miss =>
          by_cases hle : Nat.ble ty.fvarBound idx = true
          · simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have htfv : fvarBoundDeep ty.toExpr ≤ idx :=
              he.inv_fvar.fvarBound_eq ▸ Nat.le_of_ble_eq_true hle
            have h1 := hFvarTypesWscopedMemoGo_sound tag he.inv_fvar hsm
            cases hr : hFvarTypesWscopedMemoGo tag ty sm with
            | mk ok sm1 =>
              rw [hr] at h1; dsimp only at h1; obtain ⟨iht, hsm1⟩ := h1
              cases ok with
              | false => exact ⟨(fun h => nomatch h), hsm1⟩
              | true =>
                have hop : WscopedOp (.fvar h m idx ty) tag (.fvar h m idx ty) false :=
                  ⟨htfv, iht rfl⟩
                exact ⟨fun _ => hop, SubstMemo.set_opOk hsm1 he hop⟩
          · simp only [hle, Bool.not_false, ↓reduceIte]
            exact ⟨(fun h => nomatch h), hsm⟩
      | app h m f a =>
        dsimp only
        cases hhit : sm.getHit (.app h m f a) tag with
        | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
        | miss =>
          obtain ⟨hf, ha⟩ := he.inv_app
          have h1 := hFvarTypesWscopedMemoGo_sound tag hf hsm
          cases hr1 : hFvarTypesWscopedMemoGo tag f sm with
          | mk ok1 sm1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨ihf', hsm1⟩ := h1
            cases ok1 with
            | false => exact ⟨(fun h => nomatch h), hsm1⟩
            | true =>
              dsimp only
              have h2 := hFvarTypesWscopedMemoGo_sound tag ha hsm1
              cases hr2 : hFvarTypesWscopedMemoGo tag a sm1 with
              | mk ok2 sm2 =>
                rw [hr2] at h2; dsimp only at h2; obtain ⟨iha', hsm2⟩ := h2
                cases ok2 with
                | false => exact ⟨(fun h => nomatch h), hsm2⟩
                | true =>
                  dsimp only
                  have hop : WscopedOp (.app h m f a) tag (.app h m f a) false := ⟨ihf' rfl, iha' rfl⟩
                  exact ⟨fun _ => hop, SubstMemo.set_opOk hsm2 he hop⟩
      | lam h m ty b bm =>
        dsimp only
        cases hhit : sm.getHit (.lam h m ty b bm) tag with
        | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_lam
          have h1 := hFvarTypesWscopedMemoGo_sound tag ht hsm
          cases hr1 : hFvarTypesWscopedMemoGo tag ty sm with
          | mk ok1 sm1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨iht', hsm1⟩ := h1
            cases ok1 with
            | false => exact ⟨(fun h => nomatch h), hsm1⟩
            | true =>
              dsimp only
              have h2 := hFvarTypesWscopedMemoGo_sound tag hb hsm1
              cases hr2 : hFvarTypesWscopedMemoGo tag b sm1 with
              | mk ok2 sm2 =>
                rw [hr2] at h2; dsimp only at h2; obtain ⟨ihb', hsm2⟩ := h2
                cases ok2 with
                | false => exact ⟨(fun h => nomatch h), hsm2⟩
                | true =>
                  dsimp only
                  have hop : WscopedOp (.lam h m ty b bm) tag (.lam h m ty b bm) false := ⟨iht' rfl, ihb' rfl⟩
                  exact ⟨fun _ => hop, SubstMemo.set_opOk hsm2 he hop⟩
      | forallE h m ty b bm =>
        dsimp only
        cases hhit : sm.getHit (.forallE h m ty b bm) tag with
        | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_forallE
          have h1 := hFvarTypesWscopedMemoGo_sound tag ht hsm
          cases hr1 : hFvarTypesWscopedMemoGo tag ty sm with
          | mk ok1 sm1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨iht', hsm1⟩ := h1
            cases ok1 with
            | false => exact ⟨(fun h => nomatch h), hsm1⟩
            | true =>
              dsimp only
              have h2 := hFvarTypesWscopedMemoGo_sound tag hb hsm1
              cases hr2 : hFvarTypesWscopedMemoGo tag b sm1 with
              | mk ok2 sm2 =>
                rw [hr2] at h2; dsimp only at h2; obtain ⟨ihb', hsm2⟩ := h2
                cases ok2 with
                | false => exact ⟨(fun h => nomatch h), hsm2⟩
                | true =>
                  dsimp only
                  have hop : WscopedOp (.forallE h m ty b bm) tag (.forallE h m ty b bm) false := ⟨iht' rfl, ihb' rfl⟩
                  exact ⟨fun _ => hop, SubstMemo.set_opOk hsm2 he hop⟩
      | letE h m ty v b lm =>
        dsimp only
        cases hhit : sm.getHit (.letE h m ty v b lm) tag with
        | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
        | miss =>
          obtain ⟨ht, hv, hb⟩ := he.inv_letE
          have h1 := hFvarTypesWscopedMemoGo_sound tag ht hsm
          cases hr1 : hFvarTypesWscopedMemoGo tag ty sm with
          | mk ok1 sm1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨iht', hsm1⟩ := h1
            cases ok1 with
            | false => exact ⟨(fun h => nomatch h), hsm1⟩
            | true =>
              dsimp only
              have h2 := hFvarTypesWscopedMemoGo_sound tag hv hsm1
              cases hr2 : hFvarTypesWscopedMemoGo tag v sm1 with
              | mk ok2 sm2 =>
                rw [hr2] at h2; dsimp only at h2; obtain ⟨ihv', hsm2⟩ := h2
                cases ok2 with
                | false => exact ⟨(fun h => nomatch h), hsm2⟩
                | true =>
                  dsimp only
                  have h3 := hFvarTypesWscopedMemoGo_sound tag hb hsm2
                  cases hr3 : hFvarTypesWscopedMemoGo tag b sm2 with
                  | mk ok3 sm3 =>
                    rw [hr3] at h3; dsimp only at h3; obtain ⟨ihb', hsm3⟩ := h3
                    cases ok3 with
                    | false => exact ⟨(fun h => nomatch h), hsm3⟩
                    | true =>
                      dsimp only
                      have hop : WscopedOp (.letE h m ty v b lm) tag (.letE h m ty v b lm) false :=
                        ⟨iht' rfl, ihv' rfl, ihb' rfl⟩
                      exact ⟨fun _ => hop, SubstMemo.set_opOk hsm3 he hop⟩
      | proj h m s i sub =>
        dsimp only
        cases hhit : sm.getHit (.proj h m s i sub) tag with
        | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
        | miss =>
          have h1 := hFvarTypesWscopedMemoGo_sound tag he.inv_proj hsm
          cases hr1 : hFvarTypesWscopedMemoGo tag sub sm with
          | mk ok1 sm1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨ihs', hsm1⟩ := h1
            cases ok1 with
            | false => exact ⟨(fun h => nomatch h), hsm1⟩
            | true =>
              have hop : WscopedOp (.proj h m s i sub) tag (.proj h m s i sub) false := ihs' rfl
              exact ⟨fun _ => hop, SubstMemo.set_opOk hsm1 he hop⟩

theorem hWscopedC_sound {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) (d : Nat) {e : HExpr md} (he : e.Wf) :
    let r := hWscopedC d e c
    (r.ok = true → e.toExpr.wscopedB d = true) ∧ r.cache.Ok env := by
  unfold hWscopedC hFVarBoundLe hFVarBoundZero
  by_cases hle : Nat.ble e.fvarBound d = true
  · simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hfv : fvarBoundDeep e.toExpr ≤ d := he.fvarBound_eq ▸ Nat.le_of_ble_eq_true hle
    by_cases h0 : Nat.beq e.fvarBound 0 = true
    · rw [ite_eq_left h0]
      exact ⟨fun _ => wscopedB_of_fvarBoundDeep_and_types hfv
        (exprFvarTypesWscoped_of_zero (he.fvarBound_eq ▸ Nat.eq_of_beq_eq_true h0)), hc⟩
    · rw [ite_eq_right h0]
      rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
      have hop0 := sm.bump_opOk WscopedOp hc.substOk
      obtain ⟨hok, hsm'⟩ := hFvarTypesWscopedMemoGo_sound 0 he hop0
      exact ⟨fun ht => wscopedB_of_fvarBoundDeep_and_types hfv (hok ht),
        ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk, hc.defeqOk,
         hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hsm'.1, hc.internOk⟩⟩
  · simp only [hle, Bool.not_false, ↓reduceIte]
    exact ⟨(fun h => nomatch h), hc⟩

private theorem fvarLeaves_empty_of_zero {md : Mode} {e : Expr md}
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

private theorem fvarLeaves_downward_closed {md : Mode} :
    ∀ {target : Expr md} {idx : Nat} {ty : Expr md},
      (idx, ty) ∈ target.fvarLeaves →
      ∀ l ∈ ty.fvarLeaves, l ∈ target.fvarLeaves
  | .bvar _, _, _, h => by rw [Expr.fvarLeaves.eq_def] at h; exact nomatch h
  | .sort _, _, _, h => by rw [Expr.fvarLeaves.eq_def] at h; exact nomatch h
  | .const _ _, _, _, h => by rw [Expr.fvarLeaves.eq_def] at h; exact nomatch h
  | .lit _, _, _, h => by rw [Expr.fvarLeaves.eq_def] at h; exact nomatch h
  | .fvar idx₀ ty₀, idx, ty, h => by
    rw [Expr.fvarLeaves.eq_def] at h; dsimp only at h
    rcases List.mem_cons.mp h with heq | hmem
    · obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      intro l hl
      rw [Expr.fvarLeaves.eq_def]; dsimp only
      exact List.mem_cons_of_mem _ hl
    · intro l hl
      rw [Expr.fvarLeaves.eq_def]; dsimp only
      exact List.mem_cons_of_mem _ (fvarLeaves_downward_closed hmem l hl)
  | .app f a, _, _, h => by
    rw [Expr.fvarLeaves.eq_def] at h; dsimp only at h
    intro l hl
    rw [Expr.fvarLeaves.eq_def]; dsimp only
    rcases List.mem_append.mp h with hf | ha
    · exact List.mem_append_left _ (fvarLeaves_downward_closed hf l hl)
    · exact List.mem_append_right _ (fvarLeaves_downward_closed ha l hl)
  | .lam ty₀ b _, _, _, h | .forallE ty₀ b _, _, _, h => by
    rw [Expr.fvarLeaves.eq_def] at h; dsimp only at h
    intro l hl
    rw [Expr.fvarLeaves.eq_def]; dsimp only
    rcases List.mem_append.mp h with ht | hb
    · exact List.mem_append_left _ (fvarLeaves_downward_closed ht l hl)
    · exact List.mem_append_right _ (fvarLeaves_downward_closed hb l hl)
  | .letE ty₀ v b _, _, _, h => by
    rw [Expr.fvarLeaves.eq_def] at h; dsimp only at h
    intro l hl
    rw [Expr.fvarLeaves.eq_def]; dsimp only
    rcases List.mem_append.mp h with htv | hb
    · rcases List.mem_append.mp htv with ht | hv
      · exact List.mem_append_left _ (List.mem_append_left _ (fvarLeaves_downward_closed ht l hl))
      · exact List.mem_append_left _ (List.mem_append_right _ (fvarLeaves_downward_closed hv l hl))
    · exact List.mem_append_right _ (fvarLeaves_downward_closed hb l hl)
  | .proj _ _ s, _, _, h => by
    rw [Expr.fvarLeaves.eq_def] at h; dsimp only at h
    intro l hl
    rw [Expr.fvarLeaves.eq_def]; dsimp only
    exact fvarLeaves_downward_closed h l hl

private theorem hFvarPairInList_sound {md : Mode} {idx : Nat} {ty : HExpr md} :
    ∀ {xs : List (Nat × HExpr md)},
      hFvarPairInList idx ty xs = true →
      ∃ p ∈ xs, p.1 = idx ∧ p.2.toExpr = ty.toExpr
  | [], h => nomatch h
  | p :: rest, h => by
    simp only [hFvarPairInList, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | hr
    · exact ⟨p, List.mem_cons_self .., Nat.eq_of_beq_eq_true h1, hexprEqFO_toExpr h2⟩
    · obtain ⟨q, hq, h1, h2⟩ := hFvarPairInList_sound hr
      exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩

private theorem SubstMemo.setFlag_baseInv {md : Mode} {sm : SubstMemo md} (hinv : sm.BaseInv)
    (e : HExpr md) (d : Nat) (v : HExpr md) (ch : Bool) : (sm.setFlag e d v ch).BaseInv := by
  unfold SubstMemo.setFlag
  split
  · rcases sm with ⟨eps, hs, offs, ks, vs, ep, m, lv⟩
    obtain ⟨hsz0, hsz1, hsz2, hsz3, hsz4, hle⟩ := hinv
    dsimp only at hsz0 hsz1 hsz2 hsz3 hsz4 hle ⊢
    by_cases hgrow : (Nat.ble (m.toNat + 1) (lv.toNat * 2) && Nat.blt (m.toNat + 1) 131072) = true
    · rw [ite_eq_left hgrow]
      simp only [Bool.and_eq_true] at hgrow
      have hcapLt : m.toNat + 1 < 131072 := Nat.le_of_ble_eq_true hgrow.2
      have hnewMask : (UInt32.ofNat ((m.toNat + 1) * 2 - 1)).toNat + 1 = (m.toNat + 1) * 2 := by
        have : (UInt32.ofNat ((m.toNat + 1) * 2 - 1)).toNat = (m.toNat + 1) * 2 - 1 :=
          Nat.mod_eq_of_lt (by omega)
        omega
      have hdst0 : SubstMemo.BaseInv (md := md) {
          epochs := cfMkFillU32A ((m.toNat + 1) * 2) (0 : UInt32)
          hashes := cfMkFillU32B ((m.toNat + 1) * 2) (0 : UInt32)
          offsets := cfMkFillU32C ((m.toNat + 1) * 2) (0 : UInt32)
          keys := cfMkFillHExprA ((m.toNat + 1) * 2)
          vals := cfMkFillHExprB ((m.toNat + 1) * 2)
          curEpoch := ep
          mask := UInt32.ofNat ((m.toNat + 1) * 2 - 1)
          live := (0 : UInt32) } :=
        ⟨by rw [cfMkFillU32A_size, hnewMask],
         by rw [cfMkFillU32A_size, cfMkFillU32B_size],
         by rw [cfMkFillU32B_size, cfMkFillU32C_size],
         by rw [cfMkFillU32C_size, cfMkFillHExprA_size],
         by rw [cfMkFillHExprA_size, cfMkFillHExprB_size],
         fun i => by rw [cfMkFillU32A_getD]; exact Nat.zero_le _⟩
      have hdst1 := SubstMemo.rehashLoop_baseInv eps hs offs ks vs ep (m.toNat + 1) 0 hdst0
      exact (SubstMemo.rehashPut_baseInv hdst1 _ _ e v).1
    · rw [ite_eq_right hgrow]
      rename_i hd
      have hdLt : d < 1073741824 := Nat.le_of_ble_eq_true hd
      let ow : UInt32 := (UInt32.ofNat d <<< (1 : UInt32)) ||| (if ch then (1 : UInt32) else (0 : UInt32))
      have howFl : ((ow &&& (1 : UInt32)) != (0 : UInt32)) = ch := u32_pack_offset_flag hdLt ch
      have hput := (SubstMemo.rehashPut_baseInv (dst := ⟨eps, hs, offs, ks, vs, ep, m, lv⟩)
        ⟨hsz0, hsz1, hsz2, hsz3, hsz4, hle⟩
        (hNonZeroHash32 (hMixHash e.hash (UInt32.ofNat d).toUInt64)) ow e v).1
      unfold SubstMemo.rehashPut at hput
      dsimp only at hput ⊢
      have hvsEq : ∀ idx, (if ch then vs.setIfInBounds idx v else vs) =
          (if (ow &&& (1 : UInt32)) == (0 : UInt32) then vs else vs.setIfInBounds idx v) := fun idx => by
        have hfl0 : ((ow &&& (1 : UInt32)) == (0 : UInt32)) = !ch := by
          cases hc : ((ow &&& (1 : UInt32)) == (0 : UInt32)) <;>
            simp [bne, hc] at howFl <;> simp [howFl.symm]
        rw [hfl0]; cases ch <;> rfl
      rw [hvsEq]
      exact hput
  · exact hinv

theorem hCollectFvarLeavesMemoGo_sound {md : Mode} (target : Expr md) (tag : Nat) :
    ∀ {e : HExpr md} {acc : List (Nat × HExpr md)} {sm : SubstMemo md},
      e.Wf →
      (∀ l ∈ e.toExpr.fvarLeaves, l ∈ target.fvarLeaves) →
      (∀ p ∈ acc, (p.1, p.2.toExpr) ∈ target.fvarLeaves) →
      sm.BaseInv →
      let r := hCollectFvarLeavesMemoGo tag e acc sm
      (∀ p ∈ r.leaves, (p.1, p.2.toExpr) ∈ target.fvarLeaves) ∧ r.memo.BaseInv
  | e, acc, sm, he, hsub, hacc, hsm => by
    unfold hCollectFvarLeavesMemoGo hFVarBoundZero
    by_cases h0 : Nat.beq e.fvarBound 0 = true
    · rw [ite_eq_left h0]; exact ⟨hacc, hsm⟩
    · rw [ite_eq_right h0]
      cases e with
      | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ => exact ⟨hacc, hsm⟩
      | fvar h m idx ty =>
        dsimp only
        cases sm.getHit (.fvar h m idx ty) tag with
        | hit _ _ => exact ⟨hacc, hsm⟩
        | miss =>
          have hmem : (idx, ty.toExpr) ∈ target.fvarLeaves :=
            hsub (idx, ty.toExpr) (by rw [HExpr.toExpr, Expr.fvarLeaves.eq_def]; exact List.mem_cons_self ..)
          have hsubTy : ∀ l ∈ ty.toExpr.fvarLeaves, l ∈ target.fvarLeaves :=
            fun l hl => hsub l (by rw [HExpr.toExpr, Expr.fvarLeaves.eq_def]; exact List.mem_cons_of_mem _ hl)
          have hacc1 : ∀ p ∈ (if hFvarPairInList idx ty acc then acc else (idx, ty) :: acc),
              (p.1, p.2.toExpr) ∈ target.fvarLeaves := by
            intro p hp
            split at hp
            · exact hacc p hp
            · rcases List.mem_cons.mp hp with rfl | hp'
              · exact hmem
              · exact hacc p hp'
          have h1 := hCollectFvarLeavesMemoGo_sound target tag he.inv_fvar hsubTy hacc1 hsm
          cases hr1 : hCollectFvarLeavesMemoGo tag ty (if hFvarPairInList idx ty acc then acc else (idx, ty) :: acc) sm with
          | mk acc2 sm1 =>
            rw [hr1] at h1
            exact ⟨h1.1, SubstMemo.setFlag_baseInv h1.2 _ tag _ false⟩
      | app h m f a =>
        dsimp only
        cases sm.getHit (.app h m f a) tag with
        | hit _ _ => exact ⟨hacc, hsm⟩
        | miss =>
          obtain ⟨hf, ha⟩ := he.inv_app
          have hsubF : ∀ l ∈ f.toExpr.fvarLeaves, l ∈ target.fvarLeaves :=
            fun l hl => hsub l (by rw [HExpr.toExpr, Expr.fvarLeaves.eq_def]; exact List.mem_append_left _ hl)
          have hsubA : ∀ l ∈ a.toExpr.fvarLeaves, l ∈ target.fvarLeaves :=
            fun l hl => hsub l (by rw [HExpr.toExpr, Expr.fvarLeaves.eq_def]; exact List.mem_append_right _ hl)
          have h1 := hCollectFvarLeavesMemoGo_sound target tag hf hsubF hacc hsm
          cases hr1 : hCollectFvarLeavesMemoGo tag f acc sm with
          | mk acc1 sm1 =>
            rw [hr1] at h1
            have h2 := hCollectFvarLeavesMemoGo_sound target tag ha hsubA h1.1 h1.2
            cases hr2 : hCollectFvarLeavesMemoGo tag a acc1 sm1 with
            | mk acc2 sm2 =>
              rw [hr2] at h2
              exact ⟨h2.1, SubstMemo.setFlag_baseInv h2.2 _ tag _ false⟩
      | lam h m ty b bm =>
        dsimp only
        cases sm.getHit (.lam h m ty b bm) tag with
        | hit _ _ => exact ⟨hacc, hsm⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_lam
          have hsubT : ∀ l ∈ ty.toExpr.fvarLeaves, l ∈ target.fvarLeaves :=
            fun l hl => hsub l (by rw [HExpr.toExpr, Expr.fvarLeaves.eq_def]; exact List.mem_append_left _ hl)
          have hsubB : ∀ l ∈ b.toExpr.fvarLeaves, l ∈ target.fvarLeaves :=
            fun l hl => hsub l (by rw [HExpr.toExpr, Expr.fvarLeaves.eq_def]; exact List.mem_append_right _ hl)
          have h1 := hCollectFvarLeavesMemoGo_sound target tag ht hsubT hacc hsm
          cases hr1 : hCollectFvarLeavesMemoGo tag ty acc sm with
          | mk acc1 sm1 =>
            rw [hr1] at h1
            have h2 := hCollectFvarLeavesMemoGo_sound target tag hb hsubB h1.1 h1.2
            cases hr2 : hCollectFvarLeavesMemoGo tag b acc1 sm1 with
            | mk acc2 sm2 =>
              rw [hr2] at h2
              exact ⟨h2.1, SubstMemo.setFlag_baseInv h2.2 _ tag _ false⟩
      | forallE h m ty b bm =>
        dsimp only
        cases sm.getHit (.forallE h m ty b bm) tag with
        | hit _ _ => exact ⟨hacc, hsm⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_forallE
          have hsubT : ∀ l ∈ ty.toExpr.fvarLeaves, l ∈ target.fvarLeaves :=
            fun l hl => hsub l (by rw [HExpr.toExpr, Expr.fvarLeaves.eq_def]; exact List.mem_append_left _ hl)
          have hsubB : ∀ l ∈ b.toExpr.fvarLeaves, l ∈ target.fvarLeaves :=
            fun l hl => hsub l (by rw [HExpr.toExpr, Expr.fvarLeaves.eq_def]; exact List.mem_append_right _ hl)
          have h1 := hCollectFvarLeavesMemoGo_sound target tag ht hsubT hacc hsm
          cases hr1 : hCollectFvarLeavesMemoGo tag ty acc sm with
          | mk acc1 sm1 =>
            rw [hr1] at h1
            have h2 := hCollectFvarLeavesMemoGo_sound target tag hb hsubB h1.1 h1.2
            cases hr2 : hCollectFvarLeavesMemoGo tag b acc1 sm1 with
            | mk acc2 sm2 =>
              rw [hr2] at h2
              exact ⟨h2.1, SubstMemo.setFlag_baseInv h2.2 _ tag _ false⟩
      | letE h m ty v b lm =>
        dsimp only
        cases sm.getHit (.letE h m ty v b lm) tag with
        | hit _ _ => exact ⟨hacc, hsm⟩
        | miss =>
          obtain ⟨ht, hv, hb⟩ := he.inv_letE
          have hsubT : ∀ l ∈ ty.toExpr.fvarLeaves, l ∈ target.fvarLeaves :=
            fun l hl => hsub l (by rw [HExpr.toExpr, Expr.fvarLeaves.eq_def]; exact List.mem_append_left _ (List.mem_append_left _ hl))
          have hsubV : ∀ l ∈ v.toExpr.fvarLeaves, l ∈ target.fvarLeaves :=
            fun l hl => hsub l (by rw [HExpr.toExpr, Expr.fvarLeaves.eq_def]; exact List.mem_append_left _ (List.mem_append_right _ hl))
          have hsubB : ∀ l ∈ b.toExpr.fvarLeaves, l ∈ target.fvarLeaves :=
            fun l hl => hsub l (by rw [HExpr.toExpr, Expr.fvarLeaves.eq_def]; exact List.mem_append_right _ hl)
          have h1 := hCollectFvarLeavesMemoGo_sound target tag ht hsubT hacc hsm
          cases hr1 : hCollectFvarLeavesMemoGo tag ty acc sm with
          | mk acc1 sm1 =>
            rw [hr1] at h1
            have h2 := hCollectFvarLeavesMemoGo_sound target tag hv hsubV h1.1 h1.2
            cases hr2 : hCollectFvarLeavesMemoGo tag v acc1 sm1 with
            | mk acc2 sm2 =>
              rw [hr2] at h2
              have h3 := hCollectFvarLeavesMemoGo_sound target tag hb hsubB h2.1 h2.2
              cases hr3 : hCollectFvarLeavesMemoGo tag b acc2 sm2 with
              | mk acc3 sm3 =>
                rw [hr3] at h3
                exact ⟨h3.1, SubstMemo.setFlag_baseInv h3.2 _ tag _ false⟩
      | proj h m s i sub =>
        dsimp only
        cases sm.getHit (.proj h m s i sub) tag with
        | hit _ _ => exact ⟨hacc, hsm⟩
        | miss =>
          have hsubS : ∀ l ∈ sub.toExpr.fvarLeaves, l ∈ target.fvarLeaves :=
            fun l hl => hsub l (by rw [HExpr.toExpr, Expr.fvarLeaves.eq_def]; exact hl)
          have h1 := hCollectFvarLeavesMemoGo_sound target tag he.inv_proj hsubS hacc hsm
          cases hr1 : hCollectFvarLeavesMemoGo tag sub acc sm with
          | mk acc1 sm1 =>
            rw [hr1] at h1
            exact ⟨h1.1, SubstMemo.setFlag_baseInv h1.2 _ tag _ false⟩

def LeavesSubOp {md : Mode} (target : Expr md)
    (e : HExpr md) (_ : Nat) (_ : HExpr md) (_ : Bool) : Prop :=
  ∀ l ∈ e.toExpr.fvarLeaves, l ∈ target.fvarLeaves

theorem hCheckFvarLeavesInMemoGo_sound {md : Mode} (target : Expr md) (tag : Nat)
    {allowed : List (Nat × HExpr md)}
    (hall : ∀ p ∈ allowed, (p.1, p.2.toExpr) ∈ target.fvarLeaves) :
    ∀ {e : HExpr md} {sm : SubstMemo md},
      e.Wf → sm.OpOk (LeavesSubOp target) →
      let r := hCheckFvarLeavesInMemoGo tag allowed e sm
      (r.ok = true → ∀ l ∈ e.toExpr.fvarLeaves, l ∈ target.fvarLeaves) ∧
      r.memo.OpOk (LeavesSubOp target)
  | e, sm, he, hsm => by
    unfold hCheckFvarLeavesInMemoGo hFVarBoundZero
    by_cases h0 : Nat.beq e.fvarBound 0 = true
    · rw [ite_eq_left h0]
      have hempty := fvarLeaves_empty_of_zero (he.fvarBound_eq ▸ Nat.eq_of_beq_eq_true h0)
      exact ⟨(fun _ l hl => by rw [hempty] at hl; exact nomatch hl), hsm⟩
    · rw [ite_eq_right h0]
      cases e with
      | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
        exact ⟨(fun _ l hl => by rw [HExpr.toExpr, Expr.fvarLeaves.eq_def] at hl; exact nomatch hl), hsm⟩
      | fvar h m idx ty =>
        dsimp only
        by_cases hin : hFvarPairInList idx ty allowed = true
        · rw [ite_eq_left hin]
          obtain ⟨p, hp, h1, h2⟩ := hFvarPairInList_sound hin
          have hmem : (idx, ty.toExpr) ∈ target.fvarLeaves := by
            have := hall p hp; rwa [h1, h2] at this
          refine ⟨fun _ l hl => ?_, hsm⟩
          rw [HExpr.toExpr, Expr.fvarLeaves.eq_def] at hl
          rcases List.mem_cons.mp hl with rfl | hl'
          · exact hmem
          · exact fvarLeaves_downward_closed hmem l hl'
        · rw [ite_eq_right hin]; exact ⟨(fun h => nomatch h), hsm⟩
      | app h m f a =>
        dsimp only
        cases hhit : sm.getHit (.app h m f a) tag with
        | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
        | miss =>
          obtain ⟨hf, ha⟩ := he.inv_app
          have h1 := hCheckFvarLeavesInMemoGo_sound target tag hall hf hsm
          cases hr1 : hCheckFvarLeavesInMemoGo tag allowed f sm with
          | mk ok1 sm1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨ihf', hsm1⟩ := h1
            cases ok1 with
            | false => exact ⟨(fun h => nomatch h), hsm1⟩
            | true =>
              dsimp only
              have h2 := hCheckFvarLeavesInMemoGo_sound target tag hall ha hsm1
              cases hr2 : hCheckFvarLeavesInMemoGo tag allowed a sm1 with
              | mk ok2 sm2 =>
                rw [hr2] at h2; dsimp only at h2; obtain ⟨iha', hsm2⟩ := h2
                cases ok2 with
                | false => exact ⟨(fun h => nomatch h), hsm2⟩
                | true =>
                  dsimp only
                  have hop : LeavesSubOp target (.app h m f a) tag (.app h m f a) false := by
                    intro l hl; rw [HExpr.toExpr, Expr.fvarLeaves.eq_def] at hl; dsimp only at hl
                    rcases List.mem_append.mp hl with h1 | h2
                    · exact ihf' rfl l h1
                    · exact iha' rfl l h2
                  exact ⟨fun _ => hop, SubstMemo.set_opOk hsm2 he hop⟩
      | lam h m ty b bm =>
        dsimp only
        cases hhit : sm.getHit (.lam h m ty b bm) tag with
        | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_lam
          have h1 := hCheckFvarLeavesInMemoGo_sound target tag hall ht hsm
          cases hr1 : hCheckFvarLeavesInMemoGo tag allowed ty sm with
          | mk ok1 sm1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨iht', hsm1⟩ := h1
            cases ok1 with
            | false => exact ⟨(fun h => nomatch h), hsm1⟩
            | true =>
              dsimp only
              have h2 := hCheckFvarLeavesInMemoGo_sound target tag hall hb hsm1
              cases hr2 : hCheckFvarLeavesInMemoGo tag allowed b sm1 with
              | mk ok2 sm2 =>
                rw [hr2] at h2; dsimp only at h2; obtain ⟨ihb', hsm2⟩ := h2
                cases ok2 with
                | false => exact ⟨(fun h => nomatch h), hsm2⟩
                | true =>
                  dsimp only
                  have hop : LeavesSubOp target (.lam h m ty b bm) tag (.lam h m ty b bm) false := by
                    intro l hl; rw [HExpr.toExpr, Expr.fvarLeaves.eq_def] at hl; dsimp only at hl
                    rcases List.mem_append.mp hl with h1 | h2
                    · exact iht' rfl l h1
                    · exact ihb' rfl l h2
                  exact ⟨fun _ => hop, SubstMemo.set_opOk hsm2 he hop⟩
      | forallE h m ty b bm =>
        dsimp only
        cases hhit : sm.getHit (.forallE h m ty b bm) tag with
        | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
        | miss =>
          obtain ⟨ht, hb⟩ := he.inv_forallE
          have h1 := hCheckFvarLeavesInMemoGo_sound target tag hall ht hsm
          cases hr1 : hCheckFvarLeavesInMemoGo tag allowed ty sm with
          | mk ok1 sm1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨iht', hsm1⟩ := h1
            cases ok1 with
            | false => exact ⟨(fun h => nomatch h), hsm1⟩
            | true =>
              dsimp only
              have h2 := hCheckFvarLeavesInMemoGo_sound target tag hall hb hsm1
              cases hr2 : hCheckFvarLeavesInMemoGo tag allowed b sm1 with
              | mk ok2 sm2 =>
                rw [hr2] at h2; dsimp only at h2; obtain ⟨ihb', hsm2⟩ := h2
                cases ok2 with
                | false => exact ⟨(fun h => nomatch h), hsm2⟩
                | true =>
                  dsimp only
                  have hop : LeavesSubOp target (.forallE h m ty b bm) tag (.forallE h m ty b bm) false := by
                    intro l hl; rw [HExpr.toExpr, Expr.fvarLeaves.eq_def] at hl; dsimp only at hl
                    rcases List.mem_append.mp hl with h1 | h2
                    · exact iht' rfl l h1
                    · exact ihb' rfl l h2
                  exact ⟨fun _ => hop, SubstMemo.set_opOk hsm2 he hop⟩
      | letE h m ty v b lm =>
        dsimp only
        cases hhit : sm.getHit (.letE h m ty v b lm) tag with
        | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
        | miss =>
          obtain ⟨ht, hv, hb⟩ := he.inv_letE
          have h1 := hCheckFvarLeavesInMemoGo_sound target tag hall ht hsm
          cases hr1 : hCheckFvarLeavesInMemoGo tag allowed ty sm with
          | mk ok1 sm1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨iht', hsm1⟩ := h1
            cases ok1 with
            | false => exact ⟨(fun h => nomatch h), hsm1⟩
            | true =>
              dsimp only
              have h2 := hCheckFvarLeavesInMemoGo_sound target tag hall hv hsm1
              cases hr2 : hCheckFvarLeavesInMemoGo tag allowed v sm1 with
              | mk ok2 sm2 =>
                rw [hr2] at h2; dsimp only at h2; obtain ⟨ihv', hsm2⟩ := h2
                cases ok2 with
                | false => exact ⟨(fun h => nomatch h), hsm2⟩
                | true =>
                  dsimp only
                  have h3 := hCheckFvarLeavesInMemoGo_sound target tag hall hb hsm2
                  cases hr3 : hCheckFvarLeavesInMemoGo tag allowed b sm2 with
                  | mk ok3 sm3 =>
                    rw [hr3] at h3; dsimp only at h3; obtain ⟨ihb', hsm3⟩ := h3
                    cases ok3 with
                    | false => exact ⟨(fun h => nomatch h), hsm3⟩
                    | true =>
                      dsimp only
                      have hop : LeavesSubOp target (.letE h m ty v b lm) tag (.letE h m ty v b lm) false := by
                        intro l hl; rw [HExpr.toExpr, Expr.fvarLeaves.eq_def] at hl; dsimp only at hl
                        rcases List.mem_append.mp hl with h12 | h3
                        · rcases List.mem_append.mp h12 with h1 | h2
                          · exact iht' rfl l h1
                          · exact ihv' rfl l h2
                        · exact ihb' rfl l h3
                      exact ⟨fun _ => hop, SubstMemo.set_opOk hsm3 he hop⟩
      | proj h m s i sub =>
        dsimp only
        cases hhit : sm.getHit (.proj h m s i sub) tag with
        | hit _ _ => exact ⟨fun _ => sm.getHit_opOk hsm he hhit, hsm⟩
        | miss =>
          have h1 := hCheckFvarLeavesInMemoGo_sound target tag hall he.inv_proj hsm
          cases hr1 : hCheckFvarLeavesInMemoGo tag allowed sub sm with
          | mk ok1 sm1 =>
            rw [hr1] at h1; dsimp only at h1; obtain ⟨ihs', hsm1⟩ := h1
            cases ok1 with
            | false => exact ⟨(fun h => nomatch h), hsm1⟩
            | true =>
              have hop : LeavesSubOp target (.proj h m s i sub) tag (.proj h m s i sub) false := by
                intro l hl; rw [HExpr.toExpr, Expr.fvarLeaves.eq_def] at hl; dsimp only at hl; exact ihs' rfl l hl
              exact ⟨fun _ => hop, SubstMemo.set_opOk hsm1 he hop⟩

theorem hExprListWscopedC_sound {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) (d : Nat) {es : List (HExpr md)} (hes : ∀ e ∈ es, e.Wf) :
    let r := hExprListWscopedC d es c
    (r.ok = true → ∀ e ∈ es, e.toExpr.wscopedB d = true) ∧ r.cache.Ok env := by
  have hallClosed : ∀ {xs : List (HExpr md)}, (∀ e ∈ xs, e.Wf) →
      hExprListAllFvarClosed xs = true → ∀ e ∈ xs, e.toExpr.wscopedB d = true := by
    intro xs hxs hc' e he
    induction xs with
    | nil => exact nomatch he
    | cons x xs ih =>
      simp only [hExprListAllFvarClosed, hFVarBoundZero, Bool.and_eq_true] at hc'
      rcases List.mem_cons.mp he with rfl | hmem
      · have hx := hxs e (List.mem_cons_self ..)
        have hz : fvarBoundDeep e.toExpr = 0 := hx.fvarBound_eq ▸ Nat.eq_of_beq_eq_true hc'.1
        exact wscopedB_of_fvarBoundDeep_and_types (by omega) (exprFvarTypesWscoped_of_zero hz)
      · exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hc'.2 hmem
  have hgo : ∀ {xs : List (HExpr md)} {sm : SubstMemo md}, (∀ e ∈ xs, e.Wf) →
      sm.OpOk WscopedOp →
      let r := hFvarTypesWscopedListMemoGo d xs sm
      (r.ok = true → ∀ e ∈ xs, e.toExpr.wscopedB d = true) ∧ r.memo.OpOk WscopedOp := by
    intro xs
    induction xs with
    | nil => intro sm _ hsm; exact ⟨(fun _ _ h => nomatch h), hsm⟩
    | cons x xs ih =>
      intro sm hxs hsm
      unfold hFvarTypesWscopedListMemoGo hFVarBoundLe
      have hx := hxs x (List.mem_cons_self ..)
      have hrest := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      by_cases hle : Nat.ble x.fvarBound d = true
      · simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hfv : fvarBoundDeep x.toExpr ≤ d := hx.fvarBound_eq ▸ Nat.le_of_ble_eq_true hle
        obtain ⟨ihx, hsm1⟩ := hFvarTypesWscopedMemoGo_sound 0 hx hsm
        cases hr1 : hFvarTypesWscopedMemoGo 0 x sm with
        | mk ok1 sm1 =>
          rw [hr1] at ihx hsm1; dsimp only at ihx hsm1
          cases ok1 with
          | false => exact ⟨(fun h => nomatch h), hsm1⟩
          | true =>
            obtain ⟨ihxs, hsm2⟩ := ih hrest hsm1
            refine ⟨fun ht e he => ?_, hsm2⟩
            rcases List.mem_cons.mp he with rfl | hmem
            · exact wscopedB_of_fvarBoundDeep_and_types hfv (ihx rfl)
            · exact ihxs ht e hmem
      · simp only [hle, Bool.not_false, ↓reduceIte]
        exact ⟨(fun h => nomatch h), hsm⟩
  unfold hExprListWscopedC
  by_cases hcl : hExprListAllFvarClosed es = true
  · rw [ite_eq_left hcl]; exact ⟨fun _ => hallClosed hes hcl, hc⟩
  · rw [ite_eq_right hcl]
    rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
    obtain ⟨hok, hsm'⟩ := hgo hes (sm.bump_opOk WscopedOp hc.substOk)
    exact ⟨hok, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk, hc.defeqOk,
      hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hsm'.1, hc.internOk⟩⟩

theorem hExprListFvarLeavesSubC_sound {md : Mode} {env : Env md} {c : CheckCache md}
    (hc : c.Ok env) {target : HExpr md} {es : List (HExpr md)}
    (ht : target.Wf) (hes : ∀ e ∈ es, e.Wf) :
    let r := hExprListFvarLeavesSubC target es c
    (r.ok = true → ∀ e ∈ es, ∀ l ∈ e.toExpr.fvarLeaves, l ∈ target.toExpr.fvarLeaves) ∧
    r.cache.Ok env := by
  have hallClosed : ∀ {xs : List (HExpr md)}, (∀ e ∈ xs, e.Wf) →
      hExprListAllFvarClosed xs = true →
      ∀ e ∈ xs, ∀ l ∈ e.toExpr.fvarLeaves, l ∈ target.toExpr.fvarLeaves := by
    intro xs hxs hc' e he l hl
    induction xs with
    | nil => exact nomatch he
    | cons x xs ih =>
      simp only [hExprListAllFvarClosed, hFVarBoundZero, Bool.and_eq_true] at hc'
      rcases List.mem_cons.mp he with rfl | hmem
      · have hx := hxs e (List.mem_cons_self ..)
        have hempty := fvarLeaves_empty_of_zero (hx.fvarBound_eq ▸ Nat.eq_of_beq_eq_true hc'.1)
        rw [hempty] at hl; exact nomatch hl
      · exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hc'.2 hmem
  have hgoList : ∀ {allowed : List (Nat × HExpr md)},
      (∀ p ∈ allowed, (p.1, p.2.toExpr) ∈ target.toExpr.fvarLeaves) →
      ∀ {xs : List (HExpr md)} {sm : SubstMemo md}, (∀ e ∈ xs, e.Wf) →
      sm.OpOk (LeavesSubOp target.toExpr) →
      let r := hCheckFvarLeavesListMemoGo allowed xs sm
      (r.ok = true → ∀ e ∈ xs, ∀ l ∈ e.toExpr.fvarLeaves, l ∈ target.toExpr.fvarLeaves) ∧
      r.memo.OpOk (LeavesSubOp target.toExpr) := by
    intro allowed hall xs
    induction xs with
    | nil => intro sm _ hsm; exact ⟨(fun _ _ h => nomatch h), hsm⟩
    | cons x xs ih =>
      intro sm hxs hsm
      unfold hCheckFvarLeavesListMemoGo
      have hx := hxs x (List.mem_cons_self ..)
      have hrest := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      obtain ⟨ihx, hsm1⟩ := hCheckFvarLeavesInMemoGo_sound target.toExpr 0 hall hx hsm
      cases hr1 : hCheckFvarLeavesInMemoGo 0 allowed x sm with
      | mk ok1 sm1 =>
        rw [hr1] at ihx hsm1; dsimp only at ihx hsm1
        cases ok1 with
        | false => exact ⟨(fun h => nomatch h), hsm1⟩
        | true =>
          obtain ⟨ihxs, hsm2⟩ := ih hrest hsm1
          refine ⟨fun ht' e he => ?_, hsm2⟩
          rcases List.mem_cons.mp he with rfl | hmem
          · exact ihx rfl
          · exact ihxs ht' e hmem
  unfold hExprListFvarLeavesSubC hFVarBoundZero
  by_cases hcl : hExprListAllFvarClosed es = true
  · rw [ite_eq_left hcl]; exact ⟨fun _ => hallClosed hes hcl, hc⟩
  · rw [ite_eq_right hcl]
    by_cases ht0 : Nat.beq target.fvarBound 0 = true
    · rw [ite_eq_left ht0]; exact ⟨(fun h => nomatch h), hc⟩
    · rw [ite_eq_right ht0]
      rcases c with ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩
      have hsm0 : sm.bump.BaseInv := (sm.bump_opOk (P := fun _ _ _ _ => True) hc.substOk).1
      obtain ⟨hleaves, hsm1⟩ := hCollectFvarLeavesMemoGo_sound target.toExpr 0 (acc := []) ht
        (fun _ h => h) (fun _ h => nomatch h) hsm0
      obtain ⟨hok, hsm2⟩ := hgoList hleaves hes
        (SubstMemo.bump_opOk (LeavesSubOp target.toExpr) hsm1)
      exact ⟨hok, ⟨hc.whnfCoreOk, hc.whnfCoreCheapOk, hc.whnfOk, hc.inferOk, hc.inferIOOk, hc.annotOk, hc.defeqOk,
        hc.lvlEquivOk, hc.constTyOk, hc.constValOk, hc.ruleBodyOk, hsm2.1, hc.internOk⟩⟩

/-! ## Section 8: `HConstInfo.Wf`, `HEnvAgree`, `FinalHCapsMatch`, and `FinalHEnvAgree` -/

/-- Canonical `HExpr.Wf` lifted to `HRecRuleFire`, `HRecRule`, `HProjTable`, `HConstInfo`. -/
@[expose] def HRecRuleFire.Wf {md : Mode} : HRecRuleFire md → Prop
  | .inert | .plain => True
  | .nested _ pins => ∀ p ∈ pins, p.Wf

@[expose] def HRecRule.Wf {md : Mode} (r : HRecRule md) : Prop :=
  r.fire.Wf ∧ r.rhs.Wf

@[expose] def HProjTable.Wf {md : Mode} (tbl : HProjTable md) : Prop :=
  ∀ i, (tbl.bodies.getD i HExpr.dummy).Wf

@[expose] def HConstInfo.Wf {md : Mode} : HConstInfo md → Prop
  | .axiomInfo cv => cv.type.Wf
  | .defnInfo cv v _ => cv.type.Wf ∧ v.Wf
  | .thmInfo cv v => cv.type.Wf ∧ v.Wf
  | .indInfo cv _ => cv.type.Wf
  | .ctorInfo cv nP nF ind sn =>
    cv.type.Wf ∧ ind = hCtorInduct? cv.type ∧ sn = hSlotsNever cv.type (nP + nF)
  | .recInfo cv _ _ rs isK =>
    (cv.type.Wf ∧ ∀ r ∈ rs, r.Wf) ∧ isK = hRecRulesIsK rs
  | .projInfo tbl => tbl.Wf

@[expose] def HProjEntry.toProjEntry {md : Mode} (e : HProjEntry md) : ProjEntry md :=
  ⟨e.structName, e.idx, e.levelParams, e.numParams, e.ctor, e.numFields,
   e.body.toExpr, e.fieldSort, e.structSort, e.off⟩

theorem HProjTable.entry?_toProjEntry {md : Mode} (tbl : HProjTable md) (idx : Nat) :
    (tbl.entry? idx).map HProjEntry.toProjEntry =
      if idx < tbl.numFields then
        some ⟨tbl.structName, idx, tbl.levelParams, tbl.numParams, tbl.ctor, tbl.numFields,
          (tbl.bodies.getD idx HExpr.dummy).toExpr, tbl.guards.getD idx .zero,
          tbl.structSort, tbl.off⟩
      else none := by
  unfold HProjTable.entry?
  by_cases hlt : Nat.blt idx tbl.numFields = true
  · rw [ite_eq_left hlt, ite_eq_left (show idx < tbl.numFields from Nat.le_of_ble_eq_true hlt)]; rfl
  · rw [ite_eq_right hlt, ite_eq_right (fun (h : idx < tbl.numFields) => hlt (Nat.ble_eq_true_of_le h))]; rfl

theorem HConstInfo.Wf.toConstantVal {md : Mode} {ci : HConstInfo md} (h : ci.Wf) :
    ci.toConstantVal.type.Wf := by
  cases ci with
  | axiomInfo _ | indInfo _ _ => exact h
  | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ _ _ => exact h.1
  | recInfo _ _ _ _ _ => exact h.1.1
  | projInfo _ => exact .sort (.succ .zero)

theorem HConstInfo.toConstInfo_toConstantVal {md : Mode} (ci : HConstInfo md) :
    ci.toConstantVal.toConstantVal = ci.toConstInfo.toConstantVal := by
  cases ci <;> rfl

theorem HConstInfo.toConstInfo_isTowerEntry {md : Mode} (ci : HConstInfo md) :
    ci.isTowerEntry = ci.toConstInfo.isTowerEntry := by
  cases ci <;> rfl

/-- Prefix agreement between `FinalHEnv md` at visibility ceiling `limit` and `Env md`. -/
@[expose] def HEnvAgree {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (env : Env md) : Prop :=
  (∀ k, (ctx.indexedFind? limit k).map HConstInfo.toConstInfo = env.find? k) ∧
  (∀ k hci, ctx.find? k = some hci → hci.Wf)

/-- No future auxiliary projection/recursor entries exist past `limit` for keys already
installed at `≤ limit` (exact `FinalHEnv` twin of `NoLateAux`). -/
@[expose] def HNoLateAux {md : Mode} (ctx : FinalHEnv md) (limit : Nat) : Prop :=
  ∀ T : Key md, (ctx.indexedFind? limit T).isSome = true →
    (∀ p, ctx.findSlot? (projTableName T) = some p → p.1.toNat ≤ limit) ∧
    (∀ i p, ctx.findSlot? (projFnName T i) = some p → p.1.toNat ≤ limit)

/-- Capability-flag agreement between `FinalHEnv md` and `Env md`. -/
@[expose] def FinalHCapsMatch {md : Mode} (ctx : FinalHEnv md) (env : Env md) : Prop :=
  ctx.hasNat = natLitSupported env ∧
  ctx.hasStr = strLitSupported env ∧
  ctx.hasPUnit = punitReady env

/-- Limit-free read-only agreement between prefix `env` and immortal `FinalHEnv md`:
powers every core function (`whnfCoreCached`, `whnfCached`, `inferCached`, `inferIOCached`,
`defeqCached`, `annotateCached`) and parallel Phase-B `checkHDeclPairCached`. -/
structure FinalHEnvAgree {md : Mode} (env : Env md) (ctx : FinalHEnv md) : Prop where
  find_of_isSome : ∀ {k : Key md}, (env.find? k).isSome = true →
    ∃ hci : HConstInfo md, ctx.find? k = some hci ∧ hci.Wf ∧ hci.toConstInfo = (env.find? k).get!
  find_wf : ∀ {k : Key md} {hci : HConstInfo md},
    (env.find? k).isSome = true → ctx.find? k = some hci → hci.Wf
  findProj_of_isSome : ∀ {T : Key md} (i : Nat), (env.find? T).isSome = true →
    (ctx.findProj? T i).map HProjEntry.toProjEntry = env.findProj? T i
  findProj_wf : ∀ {T : Key md} {i : Nat} {e : HProjEntry md},
    (env.find? T).isSome = true → ctx.findProj? T i = some e → e.body.Wf
  projFn_of_isSome : ∀ {T : Key md} (j : Nat), (env.find? T).isSome = true →
    (ctx.find? (projFnName T j)).map HConstInfo.toConstInfo = env.find? (projFnName T j)
  caps : FinalHCapsMatch ctx env

theorem FinalHEnvAgree.find_some {md : Mode} {env : Env md} {ctx : FinalHEnv md}
    (hfa : FinalHEnvAgree env ctx) {k : Key md} {ci : ConstantInfo md}
    (hf : env.find? k = some ci) :
    ∃ hci : HConstInfo md, ctx.find? k = some hci ∧ hci.Wf ∧ hci.toConstInfo = ci := by
  have his : (env.find? k).isSome = true := by rw [hf]; rfl
  obtain ⟨hci, hcf, hwf, hto⟩ := hfa.find_of_isSome his
  rw [hf] at hto
  exact ⟨hci, hcf, hwf, hto⟩

theorem optHToCI_eq_map {md : Mode} (o : Option (HConstInfo md)) :
    FinalHEnv.optHToCI o = o.map HConstInfo.toConstInfo := by
  cases o <;> rfl

private theorem hIsSortOne_eq {md : Mode} (e : HExpr md) :
    FinalHEnv.hIsSortOne e = (e.toExpr == .sort (.succ .zero)) := by
  cases e with
  | sort _ _ u =>
    cases u with
    | succ u' => cases u' <;> rfl
    | _ => rfl
  | _ => rfl

private theorem hIsConstNil_eq {md : Mode} (n : Key md) (e : HExpr md) :
    FinalHEnv.hIsConstNil n e = (e.toExpr == .const n []) := by
  apply Bool.eq_iff_iff.mpr
  cases e with
  | const _ _ k us =>
    cases us with
    | nil => simp [FinalHEnv.hIsConstNil, HExpr.toExpr, keyEqFO_eq, beq_iff_eq]
    | cons _ _ => simp [FinalHEnv.hIsConstNil, HExpr.toExpr, beq_iff_eq]
  | _ => simp [FinalHEnv.hIsConstNil, HExpr.toExpr, beq_iff_eq]

private theorem hIsConstNil_match {md : Mode} (n : Key md) (e : HExpr md) :
    FinalHEnv.hIsConstNil n e = (match e.toExpr with | .const c [] => c == n | _ => false) := by
  cases e with
  | const _ _ k us =>
    cases us with
    | nil => simp [FinalHEnv.hIsConstNil, HExpr.toExpr, keyEqFO_eq]
    | cons _ _ => rfl
  | _ => rfl

private theorem hIsSortSuccParam_match {md : Mode} (p : LevelParam) (e : HExpr md) :
    FinalHEnv.hIsSortSuccParam p e =
      (match e.toExpr with | .sort u => u == .succ (.param p) | _ => false) := by
  cases e with
  | sort _ _ u => simp [FinalHEnv.hIsSortSuccParam, HExpr.toExpr, levelEqFO_eq]
  | _ => rfl

private theorem hIsBVarIdx_match {md : Mode} (idx : Nat) (e : HExpr md) :
    FinalHEnv.hIsBVarIdx idx e =
      (match e.toExpr with | .bvar i => i == idx | _ => false) := by
  cases e with
  | bvar _ _ i => simp [FinalHEnv.hIsBVarIdx, HExpr.toExpr, natBeq_eq_beq]
  | _ => rfl

private theorem hIsListParamBVar_eq {md : Mode} (p : LevelParam) (idx : Nat) (e : HExpr md) :
    FinalHEnv.hIsListParamBVar p idx e =
      match e.toExpr with
      | .app (.const l us) (.bvar j) => j == idx && l == listName && us == [.param p]
      | _ => false := by
  cases e with
  | app _ _ f a =>
    cases f with
    | const _ _ l us =>
      cases a with
      | bvar _ _ j =>
        simp [FinalHEnv.hIsListParamBVar, FinalHEnv.hIsBVarIdx, HExpr.toExpr,
          natBeq_eq_beq, keyEqFO_eq, levelListEqFO_eq]
      | _ => rfl
    | _ => rfl
  | _ => rfl

private theorem hNatIndOk_eq {md : Mode} (o : Option (HConstInfo md)) :
    FinalHEnv.hNatIndOk o = natIndOk (o.map HConstInfo.toConstInfo) := by
  cases o with
  | none => rfl
  | some ci =>
    cases ci with
    | indInfo cv _ => simp [FinalHEnv.hNatIndOk, natIndOk, HConstInfo.toConstInfo, HConstantVal.toConstantVal, hIsSortOne_eq]
    | _ => rfl

private theorem hNatZeroOk_eq {md : Mode} (o : Option (HConstInfo md)) :
    FinalHEnv.hNatZeroOk o = natZeroOk (o.map HConstInfo.toConstInfo) := by
  cases o with
  | none => rfl
  | some ci =>
    cases ci with
    | ctorInfo cv _ _ _ _ => simp [FinalHEnv.hNatZeroOk, natZeroOk, HConstInfo.toConstInfo, HConstantVal.toConstantVal, hIsConstNil_eq]
    | _ => rfl

private theorem hNatSuccOk_eq {md : Mode} (o : Option (HConstInfo md)) :
    FinalHEnv.hNatSuccOk o = natSuccOk (o.map HConstInfo.toConstInfo) := by
  cases o with
  | none => rfl
  | some ci =>
    cases ci with
    | ctorInfo cv _ _ _ _ =>
      simp only [FinalHEnv.hNatSuccOk, natSuccOk, Option.map_some, HConstInfo.toConstInfo, HConstantVal.toConstantVal]
      cases cv.type with
      | forallE _ _ dom body _ =>
        simp only [HExpr.toExpr, hIsConstNil_match]
        cases dom with
        | const _ _ c1 us1 =>
          cases us1 with
          | nil =>
            cases body with
            | const _ _ c2 us2 => cases us2 <;> simp [HExpr.toExpr]
            | _ => simp [HExpr.toExpr]
          | cons _ _ => simp [HExpr.toExpr]
        | _ => simp [HExpr.toExpr]
      | _ => simp [HExpr.toExpr]
    | _ => rfl

private theorem hSimpleTypeOneOk_eq_string {md : Mode} (o : Option (HConstInfo md)) :
    FinalHEnv.hSimpleTypeOneOk o = stringTyOk (o.map HConstInfo.toConstInfo) := by
  cases o with
  | none => rfl
  | some ci =>
    simp only [FinalHEnv.hSimpleTypeOneOk, stringTyOk, Option.map_some,
      ← HConstInfo.toConstInfo_toConstantVal, HConstantVal.toConstantVal, hIsSortOne_eq]

private theorem hSimpleTypeOneOk_eq_char {md : Mode} (o : Option (HConstInfo md)) :
    FinalHEnv.hSimpleTypeOneOk o = charTyOk (o.map HConstInfo.toConstInfo) := by
  cases o with
  | none => rfl
  | some ci =>
    simp only [FinalHEnv.hSimpleTypeOneOk, charTyOk, Option.map_some,
      ← HConstInfo.toConstInfo_toConstantVal, HConstantVal.toConstantVal, hIsSortOne_eq]

private theorem hListTyOk_eq {md : Mode} (o : Option (HConstInfo md)) :
    FinalHEnv.hListTyOk o = listTyOk (o.map HConstInfo.toConstInfo) := by
  cases o with
  | none => rfl
  | some ci =>
    simp only [FinalHEnv.hListTyOk, listTyOk, Option.map_some,
      ← HConstInfo.toConstInfo_toConstantVal, HConstantVal.toConstantVal]
    cases ci.toConstantVal.levelParams with
    | nil => rfl
    | cons p rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        cases ci.toConstantVal.type with
        | forallE _ _ dom body _ =>
          simp only [HExpr.toExpr, hIsSortSuccParam_match]
          cases dom <;> cases body <;> simp [HExpr.toExpr]
        | _ => simp [HExpr.toExpr]

private theorem hListNilTyOk_eq {md : Mode} (o : Option (HConstInfo md)) :
    FinalHEnv.hListNilTyOk o = listNilTyOk (o.map HConstInfo.toConstInfo) := by
  cases o with
  | none => rfl
  | some ci =>
    simp only [FinalHEnv.hListNilTyOk, listNilTyOk, Option.map_some,
      ← HConstInfo.toConstInfo_toConstantVal, HConstantVal.toConstantVal]
    cases ci.toConstantVal.levelParams with
    | nil => rfl
    | cons p rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        cases ci.toConstantVal.type with
        | forallE _ _ dom body _ =>
          simp only [HExpr.toExpr, hIsSortSuccParam_match, hIsListParamBVar_eq]
          cases dom with
          | sort _ _ u1 =>
            cases body with
            | app _ _ f a =>
              cases f with
              | const _ _ l us =>
                cases a with
                | bvar _ _ j =>
                  cases j <;> simp [HExpr.toExpr, Bool.and_assoc]
                | _ => simp [HExpr.toExpr]
              | _ => simp [HExpr.toExpr]
            | _ => simp [HExpr.toExpr]
          | _ => simp [HExpr.toExpr]
        | _ => simp [HExpr.toExpr]

private theorem hListConsTyOk_eq {md : Mode} (o : Option (HConstInfo md)) :
    FinalHEnv.hListConsTyOk o = listConsTyOk (o.map HConstInfo.toConstInfo) := by
  cases o with
  | none => rfl
  | some ci =>
    simp only [FinalHEnv.hListConsTyOk, listConsTyOk, Option.map_some,
      ← HConstInfo.toConstInfo_toConstantVal, HConstantVal.toConstantVal]
    cases ci.toConstantVal.levelParams with
    | nil => rfl
    | cons p rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        cases ci.toConstantVal.type with
        | forallE _ _ d1 b1 _ =>
          cases b1 with
          | forallE _ _ d2 b2 _ =>
            cases b2 with
            | forallE _ _ d3 b3 _ =>
              simp only [HExpr.toExpr, hIsSortSuccParam_match, hIsBVarIdx_match, hIsListParamBVar_eq]
              cases d1 with
              | sort _ _ u1 =>
                cases d2 with
                | bvar _ _ j0 =>
                  cases j0 with
                  | zero =>
                    cases d3 with
                    | app _ _ f1 a1 =>
                      cases f1 with
                      | const _ _ l1 us1 =>
                        cases a1 with
                        | bvar _ _ j1 =>
                          cases j1 with
                          | succ j1' =>
                            cases j1' with
                            | zero =>
                              cases b3 with
                              | app _ _ f2 a2 =>
                                cases f2 with
                                | const _ _ l2 us2 =>
                                  cases a2 with
                                  | bvar _ _ j2 =>
                                    cases j2 with
                                    | succ j2' =>
                                      cases j2' with
                                      | succ j2'' =>
                                        cases j2'' with
                                        | zero =>
                                          simp only [HExpr.toExpr, beq_self_eq_true, Bool.true_and, Bool.and_true]
                                          cases (u1 == Level.succ (Level.param p)) <;>
                                            cases (l1 == listName) <;>
                                            cases (l2 == listName) <;>
                                            cases (us1 == [Level.param p]) <;>
                                            cases (us2 == [Level.param p]) <;> rfl
                                        | succ _ => simp [HExpr.toExpr]
                                      | zero => simp [HExpr.toExpr]
                                    | zero => simp [HExpr.toExpr]
                                  | _ => simp [HExpr.toExpr]
                                | _ => simp [HExpr.toExpr]
                              | _ => simp [HExpr.toExpr]
                            | succ _ => simp [HExpr.toExpr]
                          | zero => simp [HExpr.toExpr]
                        | _ => simp [HExpr.toExpr]
                      | _ => simp [HExpr.toExpr]
                    | _ => simp [HExpr.toExpr]
                  | succ _ => simp [HExpr.toExpr]
                | _ => simp [HExpr.toExpr]
              | _ => simp [HExpr.toExpr]
            | _ => simp [HExpr.toExpr]
          | _ => simp [HExpr.toExpr]
        | _ => simp [HExpr.toExpr]

private theorem hCharOfNatTyOk_eq {md : Mode} (o : Option (HConstInfo md)) :
    FinalHEnv.hCharOfNatTyOk o = charOfNatTyOk (o.map HConstInfo.toConstInfo) := by
  cases o with
  | none => rfl
  | some ci =>
    simp only [FinalHEnv.hCharOfNatTyOk, charOfNatTyOk, Option.map_some,
      ← HConstInfo.toConstInfo_toConstantVal, HConstantVal.toConstantVal]
    cases ci.toConstantVal.type with
    | forallE _ _ dom body _ =>
      simp only [HExpr.toExpr, hIsConstNil_match]
      cases dom with
      | const _ _ c1 us1 =>
        cases us1 with
        | nil =>
          cases body with
          | const _ _ c2 us2 =>
            cases us2 <;> simp [HExpr.toExpr]
          | _ => simp [HExpr.toExpr]
        | cons _ _ => simp [HExpr.toExpr]
      | _ => simp [HExpr.toExpr]
    | _ => simp [HExpr.toExpr]

private theorem hStringOfListTyOk_eq {md : Mode} (o : Option (HConstInfo md)) :
    FinalHEnv.hStringOfListTyOk o = stringOfListTyOk (o.map HConstInfo.toConstInfo) := by
  cases o with
  | none => rfl
  | some ci =>
    simp only [FinalHEnv.hStringOfListTyOk, stringOfListTyOk, Option.map_some,
      ← HConstInfo.toConstInfo_toConstantVal, HConstantVal.toConstantVal]
    cases ci.toConstantVal.type with
    | forallE _ _ dom body _ =>
      cases dom with
      | app _ _ f arg =>
        cases f with
        | const _ _ l us =>
          simp only [HExpr.toExpr, hIsConstNil_match, keyEqFO_eq, levelListEqFO_eq]
          cases arg with
          | const _ _ c1 us1 =>
            cases us1 with
            | nil =>
              cases body with
              | const _ _ c2 us2 =>
                cases us2 with
                | nil =>
                  simp only [HExpr.toExpr]
                  cases ci.toConstantVal.levelParams.isEmpty <;>
                    cases (c2 == stringName) <;> cases (c1 == charName) <;>
                    cases (l == listName) <;> cases (us == [Level.zero]) <;> rfl
                | cons _ _ => simp [HExpr.toExpr]
              | _ => simp [HExpr.toExpr]
            | cons _ _ => simp [HExpr.toExpr]
          | _ => simp [HExpr.toExpr]
        | _ => simp [HExpr.toExpr]
      | _ => simp [HExpr.toExpr]
    | _ => simp [HExpr.toExpr]

theorem natLitSupportedAt_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) :
    ctx.natLitSupportedAt limit = natLitSupported env := by
  unfold FinalHEnv.natLitSupportedAt natLitSupported
  rw [hNatIndOk_eq, hNatZeroOk_eq, hNatSuccOk_eq, hag.1, hag.1, hag.1]

theorem strLitSupportedAt_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) :
    ctx.strLitSupportedAt limit = strLitSupported env := by
  unfold FinalHEnv.strLitSupportedAt strLitSupported
  rw [natLitSupportedAt_eq hag, hSimpleTypeOneOk_eq_string, hStringOfListTyOk_eq,
      hListTyOk_eq, hListNilTyOk_eq, hListConsTyOk_eq, hSimpleTypeOneOk_eq_char,
      hCharOfNatTyOk_eq, hag.1, hag.1, hag.1, hag.1, hag.1, hag.1, hag.1]

theorem punitReadyAt_eq {md : Mode} {ctx : FinalHEnv md} {limit : Nat} {env : Env md}
    (hag : HEnvAgree ctx limit env) :
    ctx.punitReadyAt limit = punitReady env := by
  unfold FinalHEnv.punitReadyAt punitReady
  have h1 := hag.1 punitName
  have h2 := hag.1 punitRecName
  rw [← h1, ← h2]
  cases ctx.indexedFind? limit punitName with
  | none => rfl
  | some hci1 =>
    cases hci1 <;> simp only [Option.map_some, HConstInfo.toConstInfo, Bool.false_and, Bool.true_and]
    cases ctx.indexedFind? limit punitRecName with
    | none => rfl
    | some hci2 =>
      cases hci2 with
      | recInfo cv mI rP rs _ =>
        simp only [Option.map_some, HConstInfo.toConstInfo]
        cases rs with
        | nil => rfl
        | cons r rest =>
          cases rest with
          | nil =>
            dsimp only [HRecRule.toList, HRecRule.toRecRule]
            congr 1 <;> (rw [Bool.eq_iff_iff]; simp only [natBeq_eq_true, beq_iff_eq])
          | cons _ _ => rfl
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | projInfo _ => rfl

theorem FinalHCapsMatch.refresh {md : Mode} {ctx : FinalHEnv md} {limit limit' : Nat}
    {env env' : Env md} (hext : EnvExt env env')
    (_hag : HEnvAgree ctx limit env) (hag' : HEnvAgree ctx limit' env')
    (hcaps : FinalHCapsMatch ctx env) :
    FinalHCapsMatch (ctx.refreshCaps limit') env' := by
  have hnatM : natLitSupported env = true → natLitSupported env' = true := by
    intro h
    unfold natLitSupported at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases hf : env.find? natName with
      | none => rw [hf] at h1; exact nomatch h1
      | some ci => rw [hext.find hf]; rw [hf] at h1; exact h1
    · cases hf : env.find? natZeroName with
      | none => rw [hf] at h2; exact nomatch h2
      | some ci => rw [hext.find hf]; rw [hf] at h2; exact h2
    · cases hf : env.find? natSuccName with
      | none => rw [hf] at h3; exact nomatch h3
      | some ci => rw [hext.find hf]; rw [hf] at h3; exact h3
  have hstrM : strLitSupported env = true → strLitSupported env' = true := by
    have hpin : ∀ (k : Key md) (p : Option (ConstantInfo md) → Bool),
        p none = false → p (env.find? k) = true → p (env'.find? k) = true := by
      intro k p hnone hp
      cases hf : env.find? k with
      | none => rw [hf, hnone] at hp; exact nomatch hp
      | some ci => rw [hext.find hf]; rw [hf] at hp; exact hp
    intro h
    unfold strLitSupported at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    exact ⟨⟨⟨⟨⟨⟨⟨hnatM h0,
      hpin stringName _ rfl h1⟩,
      hpin stringOfListName _ rfl h2⟩,
      hpin listName _ rfl h3⟩,
      hpin listNilName _ rfl h4⟩,
      hpin listConsName _ rfl h5⟩,
      hpin charName _ rfl h6⟩,
      hpin charOfNatName _ rfl h7⟩
  have hpuM : punitReady env = true → punitReady env' = true := by
    intro h
    unfold punitReady at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨?_, ?_⟩
    · cases hf : env.find? punitName with
      | none => rw [hf] at h; exact nomatch h.1
      | some ci => rw [hext.find hf]; rw [hf] at h; exact h.1
    · cases hf : env.find? punitRecName with
      | none => rw [hf] at h; exact nomatch h.2
      | some ci => rw [hext.find hf]; rw [hf] at h; exact h.2
  have hor : ∀ (a b : Bool), (a = true → b = true) → (a || b) = b := by
    intro a b hab; cases a <;> cases b <;> simp_all
  unfold FinalHEnv.refreshCaps
  by_cases hall : (ctx.hasNat && ctx.hasStr && ctx.hasPUnit) = true
  · rw [ite_eq_left hall]
    simp only [Bool.and_eq_true] at hall
    refine ⟨?_, ?_, ?_⟩
    · rw [hall.1.1, hnatM (hcaps.1 ▸ hall.1.1)]
    · rw [hall.1.2, hstrM (hcaps.2.1 ▸ hall.1.2)]
    · rw [hall.2, hpuM (hcaps.2.2 ▸ hall.2)]
  · rw [ite_eq_right hall]
    have hn : (ctx.hasNat || ctx.natLitSupportedAt limit') = natLitSupported env' := by
      rw [hcaps.1, natLitSupportedAt_eq hag']; exact hor _ _ hnatM
    have hs : (ctx.hasStr || ctx.strLitSupportedAt limit') = strLitSupported env' := by
      rw [hcaps.2.1, strLitSupportedAt_eq hag']; exact hor _ _ hstrM
    have hp : (ctx.hasPUnit || ctx.punitReadyAt limit') = punitReady env' := by
      rw [hcaps.2.2, punitReadyAt_eq hag']; exact hor _ _ hpuM
    dsimp only
    by_cases hsame : (boolEqFO (ctx.hasNat || ctx.natLitSupportedAt limit') ctx.hasNat &&
        boolEqFO (ctx.hasStr || ctx.strLitSupportedAt limit') ctx.hasStr &&
        boolEqFO (ctx.hasPUnit || ctx.punitReadyAt limit') ctx.hasPUnit) = true
    · rw [ite_eq_left hsame]
      simp only [Bool.and_eq_true, boolEqFO_eq, beq_iff_eq] at hsame
      exact ⟨hsame.1.1.symm.trans hn, hsame.1.2.symm.trans hs, hsame.2.symm.trans hp⟩
    · rw [ite_eq_right hsame]
      exact ⟨hn, hs, hp⟩

theorem KeyTable.probeInternLoop_eq {md : Mode} (hashes : Array UInt32) (keys : Array (Key md))
    (mask h : UInt32) (k : Key md) :
    ∀ (fuel : Nat) (idx : UInt32), KeyTable.probeInternLoop hashes keys mask h k fuel idx = k
  | 0, _ => rfl
  | fuel + 1, idx => by
    unfold KeyTable.probeInternLoop
    dsimp only
    split
    · rfl
    · split
      · rename_i _ hcond
        simp only [Bool.and_eq_true] at hcond
        exact keyEqArr_sound hcond.2
      · exact KeyTable.probeInternLoop_eq hashes keys mask h k fuel _

theorem KeyTable.internKey_eq {md : Mode} (t : KeyTable md) (k : Key md) :
    t.internKey k = k := by
  unfold KeyTable.internKey
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rename_i _ _ hcond
        simp only [Bool.and_eq_true] at hcond
        exact keyEqArr_sound hcond.2
      · exact KeyTable.probeInternLoop_eq _ _ _ _ _ _ _

theorem FinalHEnv.internKey_eq {md : Mode} (ctx : FinalHEnv md) (k : Key md) :
    ctx.internKey k = k := by
  cases k with
  | role _ => rfl
  | id _ => exact KeyTable.internKey_eq _ _
  | aux _ _ => exact KeyTable.internKey_eq _ _

/-! ## Section 6: Soundness, Erasure, and Overlay Monotonicity for `ArenaMap64` & `DualArena` -/

/-! ### `ArenaMap64` Soundness -/

def ArenaMap64.AllSat (P : UInt64 → UInt32 → Prop) (m : ArenaMap64) : Prop :=
  m.keys.size = m.vals.size ∧
  ∀ i : Nat, i < m.keys.size →
    m.keys.getD i emptyKey64 ≠ emptyKey64 →
    P (m.keys.getD i emptyKey64) (m.vals.getD i notFound32)

private theorem u64_or_zero (x : UInt64) : x ||| (0 : UInt64) = x := UInt64.or_zero
private theorem u32_or_zero (x : UInt32) : x ||| (0 : UInt32) = x := UInt32.or_zero

private theorem nat_lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  exact Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)

private theorem nat_blt_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true := by
  exact Nat.ble_eq_true_of_le (Nat.succ_le_of_lt h)

private theorem nat_ge_of_blt_false {a b : Nat} (h : ¬ Nat.blt a b = true) : b ≤ a :=
  match Nat.lt_or_ge a b with
  | .inl hlt => absurd (nat_blt_of_lt hlt) h
  | .inr hge => hge

private theorem arena_getD_eq_getElem?_getD {α : Type} [Inhabited α] (a : Array α)
    (i : Nat) (d : α) : a.getD i d = a[i]?.getD d :=
  Array.getD_eq_getD_getElem?

private theorem arena_lt_of_getD_ne {α : Type} [Inhabited α] {a : Array α} {i : Nat} {d : α}
    (h : a.getD i d ≠ d) : i < a.size :=
  match Nat.lt_or_ge i a.size with
  | .inl hlt => hlt
  | .inr hge => absurd (by
      rw [arena_getD_eq_getElem?_getD, Array.getElem?_eq_none hge, Option.getD_none]) h

private theorem arena_getD_setIfInBounds {α : Type} [Inhabited α] (a : Array α)
    (i j : Nat) (v d : α) :
    (a.setIfInBounds i v).getD j d = if j = i ∧ i < a.size then v else a.getD j d := by
  by_cases hji : j = i
  · subst hji
    by_cases hi : j < a.size
    · simp [hi, arena_getD_eq_getElem?_getD, Array.getElem?_setIfInBounds_self]
    · simp [hi, arena_getD_eq_getElem?_getD, Array.setIfInBounds]
  · simp [hji, arena_getD_eq_getElem?_getD, Array.getElem?_setIfInBounds_ne (Ne.symm hji)]

private theorem arena_getD_eq_of_lt {α : Type} [Inhabited α] {a : Array α} {i : Nat}
    (hi : i < a.size) (d₁ d₂ : α) : a.getD i d₁ = a.getD i d₂ := by
  rw [arena_getD_eq_getElem?_getD, arena_getD_eq_getElem?_getD, Array.getElem?_eq_getElem hi,
      Option.getD_some, Option.getD_some]

private theorem arena_getD_push_lt {α : Type} [Inhabited α] (a : Array α) (v d : α)
    {i : Nat} (hi : i < a.size) : (a.push v).getD i d = a.getD i d := by
  rw [arena_getD_eq_getElem?_getD, arena_getD_eq_getElem?_getD, Array.getElem?_push,
      if_neg (Nat.ne_of_lt hi)]

private theorem arena_getD_push_eq {α : Type} [Inhabited α] (a : Array α) (v d : α) :
    (a.push v).getD a.size d = v := by
  rw [arena_getD_eq_getElem?_getD, Array.getElem?_push, if_pos rfl, Option.getD_some]

private theorem arenaFillU64_getD (v : UInt64) :
    ∀ (n : Nat) (acc : Array UInt64) (i : Nat),
      (∀ j, acc.getD j v = v) → (cfMkFillU64Loop v n acc).getD i v = v
  | 0, _, _, h => h _
  | n + 1, acc, i, h => by
    apply arenaFillU64_getD v n (acc.push v) i
    intro j
    rw [arena_getD_eq_getElem?_getD, Array.getElem?_push]
    by_cases hj : j = acc.size
    · rw [if_pos hj, Option.getD_some]
    · rw [if_neg hj, ← arena_getD_eq_getElem?_getD]; exact h j

private theorem u32_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  change n % 2 ^ 32 = n
  exact Nat.mod_eq_of_lt h

private theorem u32_toNat_sub_of_le' (a b : UInt32) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  exact UInt32.toNat_sub_of_le a b (UInt32.le_iff_toNat_le.mpr h)

theorem ArenaMap64.allSat_empty (P : UInt64 → UInt32 → Prop) (cap : Nat) :
    ArenaMap64.AllSat P (ArenaMap64.empty cap) := by
  refine ⟨?_, ?_⟩
  · unfold ArenaMap64.empty cfMkFillU64 cfMkFillU32
    simp [cfMkFillU64Loop_size, cfMkFillU32Loop_size]
  · intro i _ hne
    exfalso; apply hne
    unfold ArenaMap64.empty cfMkFillU64
    exact arenaFillU64_getD emptyKey64 _ _ i (fun j => by simp [arena_getD_eq_getElem?_getD])

theorem ArenaMap64.probeGetLoop_mem (keys : Array UInt64) (vals : Array UInt32)
    (mask : UInt32) (k : UInt64) :
    ∀ (fuel : Nat) (idx : UInt32),
      ArenaMap64.probeGetLoop keys vals mask k fuel idx ≠ notFound32 →
      ∃ i : Nat, i < keys.size ∧ keys.getD i emptyKey64 = k ∧
        vals.getD i notFound32 = ArenaMap64.probeGetLoop keys vals mask k fuel idx
  | 0, _, h => (h rfl).elim
  | fuel + 1, idx, h => by
    unfold ArenaMap64.probeGetLoop at h ⊢
    simp only [u64_or_zero, u32_or_zero] at h ⊢
    by_cases h1 : (keys.getD idx.toNat emptyKey64 == emptyKey64) = true
    · rw [if_pos h1] at h; exact (h rfl).elim
    · rw [if_neg h1] at h ⊢
      by_cases h2 : (keys.getD idx.toNat emptyKey64 == k) = true
      · rw [if_pos h2] at h ⊢
        have hkeq : keys.getD idx.toNat emptyKey64 = k := beq_iff_eq.mp h2
        have hkne : keys.getD idx.toNat emptyKey64 ≠ emptyKey64 := fun heq =>
          h1 (beq_iff_eq.mpr heq)
        exact ⟨idx.toNat, arena_lt_of_getD_ne hkne, hkeq, rfl⟩
      · rw [if_neg h2] at h ⊢
        exact ArenaMap64.probeGetLoop_mem keys vals mask k fuel ((idx + 1) &&& mask) h

theorem ArenaMap64.getRaw_allSat {P : UInt64 → UInt32 → Prop} {m : ArenaMap64}
    (hsat : ArenaMap64.AllSat P m) {k : UInt64} (hne : m.getRaw k ≠ notFound32) :
    P k (m.getRaw k) := by
  unfold ArenaMap64.getRaw at hne ⊢
  by_cases hk : (k == emptyKey64) = true
  · rw [if_pos hk] at hne; exact (hne rfl).elim
  · rw [if_neg hk] at hne ⊢
    obtain ⟨i, hlt, hki, hvi⟩ := ArenaMap64.probeGetLoop_mem m.keys m.vals m.mask k m.cap.toNat
      (arenaHash64 k &&& m.mask) hne
    have hkne : m.keys.getD i emptyKey64 ≠ emptyKey64 := by
      rw [hki]; intro heq; exact hk (beq_iff_eq.mpr heq)
    have hp := hsat.2 i hlt hkne
    rwa [hki, hvi] at hp

theorem ArenaMap64.allSat_probeInsertLoop {P : UInt64 → UInt32 → Prop}
    {keys : Array UInt64} {vals : Array UInt32} {mask cap : UInt32}
    {k : UInt64} {v : UInt32}
    (hk : P k v)
    (hsz : keys.size = vals.size)
    (hcur : ∀ i : Nat, i < keys.size → keys.getD i emptyKey64 ≠ emptyKey64 →
      P (keys.getD i emptyKey64) (vals.getD i notFound32)) :
    ∀ (fuel : Nat) (idx len : UInt32),
      ArenaMap64.AllSat P (ArenaMap64.probeInsertLoop keys vals mask cap k v fuel idx len)
  | 0, _, _ => ⟨hsz, hcur⟩
  | fuel + 1, idx, len => by
    unfold ArenaMap64.probeInsertLoop
    simp only [u64_or_zero, u32_or_zero]
    by_cases h1 : (keys.getD idx.toNat emptyKey64 == emptyKey64) = true
    · rw [if_pos h1]
      refine ⟨by simp [Array.size_setIfInBounds, hsz], ?_⟩
      intro i hi hkne
      simp only [Array.size_setIfInBounds] at hi
      rw [arena_getD_setIfInBounds] at hkne ⊢
      rw [arena_getD_setIfInBounds]
      by_cases hm : i = idx.toNat ∧ idx.toNat < keys.size
      · have hmv : i = idx.toNat ∧ idx.toNat < vals.size := ⟨hm.1, hsz ▸ hm.2⟩
        rw [if_pos hm, if_pos hmv]; exact hk
      · have hmv : ¬ (i = idx.toNat ∧ idx.toNat < vals.size) := fun hx =>
          hm ⟨hx.1, hsz.symm ▸ hx.2⟩
        rw [if_neg hm] at hkne ⊢
        rw [if_neg hmv]
        exact hcur i hi hkne
    · rw [if_neg h1]
      by_cases h2 : (keys.getD idx.toNat emptyKey64 == k) = true
      · rw [if_pos h2]
        refine ⟨by simp [Array.size_setIfInBounds, hsz], ?_⟩
        intro i hi hkne
        rw [arena_getD_setIfInBounds]
        by_cases hm : i = idx.toNat ∧ idx.toNat < vals.size
        · rw [if_pos hm]
          have hkeq : keys.getD i emptyKey64 = k := by
            rw [hm.1]; exact beq_iff_eq.mp h2
          rw [hkeq]; exact hk
        · rw [if_neg hm]; exact hcur i hi hkne
      · rw [if_neg h2]
        exact ArenaMap64.allSat_probeInsertLoop hk hsz hcur fuel ((idx + 1) &&& mask) len

theorem ArenaMap64.allSat_rehashLoop {P : UInt64 → UInt32 → Prop}
    {oldKeys : Array UInt64} {oldVals : Array UInt32} {oldCap newCap newMask : UInt32}
    (hszOld : oldKeys.size = oldVals.size)
    (hold : ∀ i : Nat, i < oldKeys.size → oldKeys.getD i emptyKey64 ≠ emptyKey64 →
      P (oldKeys.getD i emptyKey64) (oldVals.getD i notFound32)) :
    ∀ (fuel i : Nat) (nkeys : Array UInt64) (nvals : Array UInt32) (nlen : UInt32),
      nkeys.size = nvals.size →
      (∀ j : Nat, j < nkeys.size → nkeys.getD j emptyKey64 ≠ emptyKey64 →
        P (nkeys.getD j emptyKey64) (nvals.getD j notFound32)) →
      ArenaMap64.AllSat P
        (ArenaMap64.rehashLoop oldKeys oldVals oldCap newCap newMask fuel i nkeys nvals nlen)
  | 0, _, _, _, _, hsz, hcur => ⟨hsz, hcur⟩
  | fuel + 1, i, nkeys, nvals, nlen, hsz, hcur => by
    unfold ArenaMap64.rehashLoop
    by_cases hdone : Nat.ble oldCap.toNat i = true
    · rw [if_pos hdone]; exact ⟨hsz, hcur⟩
    · rw [if_neg hdone]
      simp only [u64_or_zero, u32_or_zero]
      by_cases hemp : (oldKeys.getD i emptyKey64 == emptyKey64) = true
      · rw [if_pos hemp]
        exact ArenaMap64.allSat_rehashLoop hszOld hold fuel (i + 1) nkeys nvals nlen hsz hcur
      · rw [if_neg hemp]
        have hne : oldKeys.getD i emptyKey64 ≠ emptyKey64 := fun h => hemp (beq_iff_eq.mpr h)
        have hlt : i < oldKeys.size := arena_lt_of_getD_ne hne
        have hveq : oldVals.getD i (0 : UInt32) = oldVals.getD i notFound32 :=
          arena_getD_eq_of_lt (hszOld ▸ hlt) 0 notFound32
        have hp : P (oldKeys.getD i emptyKey64) (oldVals.getD i (0 : UInt32)) := by
          rw [hveq]; exact hold i hlt hne
        have hstep := ArenaMap64.allSat_probeInsertLoop (mask := newMask) (cap := newCap)
          hp hsz hcur newCap.toNat (arenaHash64 (oldKeys.getD i emptyKey64) &&& newMask) nlen
        exact ArenaMap64.allSat_rehashLoop hszOld hold fuel (i + 1) _ _ _ hstep.1 hstep.2

theorem ArenaMap64.allSat_rehash {P : UInt64 → UInt32 → Prop} {m : ArenaMap64}
    (hsat : ArenaMap64.AllSat P m) : ArenaMap64.AllSat P m.rehash := by
  unfold ArenaMap64.rehash
  by_cases hfit : (!Nat.blt m.cap.toNat 0x40000000) = true
  · rw [if_pos hfit]; exact hsat
  · rw [if_neg hfit]
    refine ArenaMap64.allSat_rehashLoop hsat.1 hsat.2 m.cap.toNat 0 _ _ 0 ?_ ?_
    · unfold cfMkFillU64 cfMkFillU32
      simp [cfMkFillU64Loop_size, cfMkFillU32Loop_size]
    · intro j _ hne
      exfalso; apply hne
      unfold cfMkFillU64
      exact arenaFillU64_getD emptyKey64 _ _ j (fun x => by simp [arena_getD_eq_getElem?_getD])

theorem ArenaMap64.allSat_insert {P : UInt64 → UInt32 → Prop} {m : ArenaMap64}
    (hsat : ArenaMap64.AllSat P m) {k : UInt64} {v : UInt32} (hk : P k v) :
    ArenaMap64.AllSat P (m.insert k v) := by
  unfold ArenaMap64.insert
  simp only [u64_or_zero, u32_or_zero]
  by_cases hemp : (k == emptyKey64) = true
  · rw [if_pos hemp]; exact hsat
  · rw [if_neg hemp]
    have h1 : ArenaMap64.AllSat P
        (if Nat.ble (m.cap.toNat * 5) ((m.len.toNat + 1) * 8) then m.rehash else m) := by
      split
      · exact ArenaMap64.allSat_rehash hsat
      · exact hsat
    exact ArenaMap64.allSat_probeInsertLoop hk h1.1 h1.2 _ _ _

/-! ### Append-Prefix Monotonicity Helper -/

def ArrayPrefix {α : Type} (a b : Array α) : Prop :=
  a.size ≤ b.size ∧ ∀ i : Nat, i < a.size → b[i]? = a[i]?

theorem ArrayPrefix.refl {α : Type} (a : Array α) : ArrayPrefix a a :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem ArrayPrefix.trans {α : Type} {a b c : Array α}
    (h1 : ArrayPrefix a b) (h2 : ArrayPrefix b c) : ArrayPrefix a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => (h2.2 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2 i hi)⟩

theorem ArrayPrefix.push {α : Type} (a : Array α) (v : α) : ArrayPrefix a (a.push v) :=
  ⟨by simp [Array.size_push], fun i hi => by simp [Array.getElem?_push, Nat.ne_of_lt hi]⟩

theorem ArrayPrefix.getD_eq {α : Type} [Inhabited α] {a b : Array α}
    (h : ArrayPrefix a b) {i : Nat} (hi : i < a.size) (d : α) :
    b.getD i d = a.getD i d := by
  rw [arena_getD_eq_getElem?_getD, arena_getD_eq_getElem?_getD, h.2 i hi]

/-! ### `LevelArena` Well-Formedness, Flag Soundness, and Exact Round-Trip -/

/-- Pure level-parameter presence predicate matching `Level.hasParam` without extra imports. -/
def levelHasParamSpec : Level → Bool
  | .param _ => true
  | .zero => false
  | .succ u => levelHasParamSpec u
  | .max u v | .imax u v => levelHasParamSpec u || levelHasParamSpec v

/-- Exact node predicate for `LevelArena.hc`. -/
def LevelArena.HcPred (a : LevelArena) (base : Nat) (k : UInt64) (id : UInt32) : Prop :=
  id ≠ notFound32 →
  base ≤ id.toNat ∧
  id.toNat - base < a.tags.size ∧
  LevelArena.isExactTagPair (a.tagAt (id.toNat - base))
    (a.arg0At (id.toNat - base)) (a.arg1At (id.toNat - base)) = true ∧
  packTagPair32 (a.tagAt (id.toNat - base))
    (a.arg0At (id.toNat - base)) (a.arg1At (id.toNat - base)) = k

/-- Full structural, acyclicity, and hash-consing invariant for `LevelArena`. -/
structure LevelArena.Wf (a : LevelArena) (base : Nat := 0) : Prop where
  sz_arg0   : a.arg0.size = a.tags.size
  sz_arg1   : a.arg1.size = a.tags.size
  sz_flags  : a.flags.size = a.tags.size
  bound     : base + a.tags.size ≤ 0x80000000
  tag_ok    : ∀ i < a.tags.size,
    let t := a.tagAt i
    t = ltagZero ∨ t = ltagSucc ∨ t = ltagMax ∨ t = ltagIMax ∨ t = ltagParam
  acyc_succ : ∀ i < a.tags.size, a.tagAt i = ltagSucc → (a.arg0At i).toNat < base + i
  acyc_bin  : ∀ i < a.tags.size, (a.tagAt i = ltagMax ∨ a.tagAt i = ltagIMax) →
    (a.arg0At i).toNat < base + i ∧ (a.arg1At i).toNat < base + i
  hc_ok     : ArenaMap64.AllSat (LevelArena.HcPred a base) a.hc

/-- Exact soundness of the packed 3-bit flag word stored in `LevelArena.flags`. -/
def LevelArena.FlagsOk (a : LevelArena) : Prop :=
  ∀ i < a.tags.size,
    let l := a.toLevel (i + 1) (UInt32.ofNat i)
    a.hasParamAt i = levelHasParamSpec l ∧
    a.isAlwaysZeroAt i = Level.isAlwaysZero l ∧
    a.isNeverZeroAt i = Level.isNeverZero l

/-- Append-only extension relation for `LevelArena`. -/
structure LevelArena.Ext (a b : LevelArena) : Prop where
  p_tags  : ArrayPrefix a.tags b.tags
  p_arg0  : ArrayPrefix a.arg0 b.arg0
  p_arg1  : ArrayPrefix a.arg1 b.arg1
  p_flags : ArrayPrefix a.flags b.flags

theorem LevelArena.Ext.refl (a : LevelArena) : LevelArena.Ext a a :=
  ⟨ArrayPrefix.refl _, ArrayPrefix.refl _, ArrayPrefix.refl _, ArrayPrefix.refl _⟩

theorem LevelArena.Ext.trans {a b c : LevelArena}
    (h1 : LevelArena.Ext a b) (h2 : LevelArena.Ext b c) : LevelArena.Ext a c :=
  ⟨h1.p_tags.trans h2.p_tags, h1.p_arg0.trans h2.p_arg0,
   h1.p_arg1.trans h2.p_arg1, h1.p_flags.trans h2.p_flags⟩

theorem LevelArena.wf_emptyLocal (cap : Nat) (base : Nat) (hbase : base < 0x80000000) :
    (LevelArena.emptyLocal cap).Wf base := by
  refine ⟨rfl, rfl, rfl, by simpa [LevelArena.emptyLocal] using Nat.le_of_lt hbase, ?_, ?_, ?_, ?_⟩
  · intro i hi; simp [LevelArena.emptyLocal] at hi
  · intro i hi; simp [LevelArena.emptyLocal] at hi
  · intro i hi; simp [LevelArena.emptyLocal] at hi
  · exact ArenaMap64.allSat_empty _ _

theorem LevelArena.wf_empty (cap : Nat) : (LevelArena.empty cap).Wf 0 := by
  refine ⟨by simp [LevelArena.empty], by simp [LevelArena.empty],
          by simp [LevelArena.empty], by simp [LevelArena.empty], ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by simp [LevelArena.empty] at hi; omega
    subst hi0; left; simp [LevelArena.empty, LevelArena.tagAt]
  · intro i hi ht
    have hi0 : i = 0 := by simp [LevelArena.empty] at hi; omega
    subst hi0; simp [LevelArena.empty, LevelArena.tagAt, ltagZero, ltagSucc] at ht
  · intro i hi ht
    have hi0 : i = 0 := by simp [LevelArena.empty] at hi; omega
    subst hi0; simp [LevelArena.empty, LevelArena.tagAt, ltagZero, ltagMax, ltagIMax] at ht
  · apply ArenaMap64.allSat_insert (ArenaMap64.allSat_empty _ _)
    intro _
    refine ⟨by decide, by simp [LevelArena.empty], ?_, ?_⟩
    · simp [LevelArena.empty, LevelArena.tagAt, LevelArena.arg0At, LevelArena.arg1At,
            LevelArena.isExactTagPair, ltagZero]
    · simp [LevelArena.empty, LevelArena.tagAt, LevelArena.arg0At, LevelArena.arg1At, ltagZero]

theorem LevelArena.flagsOk_empty (cap : Nat) : (LevelArena.empty cap).FlagsOk := by
  intro i hi
  have hi0 : i = 0 := by simp [LevelArena.empty] at hi; omega
  subst hi0
  simp [LevelArena.empty, LevelArena.hasParamAt, LevelArena.isAlwaysZeroAt,
        LevelArena.isNeverZeroAt, LevelArena.flagsAt, LevelArena.toLevel, LevelArena.tagAt,
        ltagZero, lflagHasParam, lflagAlwaysZero, lflagNeverZero,
        levelHasParamSpec, Level.isAlwaysZero, Level.isNeverZero]

theorem LevelArena.toLevel_empty_zero (fuel : Nat) (cap : Nat) :
    (LevelArena.empty cap).toLevel (fuel + 1) 0 = .zero := by
  unfold LevelArena.toLevel
  simp [LevelArena.empty, LevelArena.tagAt, ltagZero]

theorem LevelArena.toLevel_eq_of_ext {a b : LevelArena} (hwf : a.Wf 0) (hext : LevelArena.Ext a b) :
    ∀ (fuel : Nat) (id : ArenaLevelId), id.toNat < a.tags.size →
      b.toLevel fuel id = a.toLevel fuel id
  | 0, _, _ => rfl
  | fuel + 1, id, hlt => by
    unfold LevelArena.toLevel
    have ht : b.tagAt id.toNat = a.tagAt id.toNat := hext.p_tags.getD_eq hlt ltagZero
    have h0 : b.arg0At id.toNat = a.arg0At id.toNat := hext.p_arg0.getD_eq (hwf.sz_arg0 ▸ hlt) 0
    have h1 : b.arg1At id.toNat = a.arg1At id.toNat := hext.p_arg1.getD_eq (hwf.sz_arg1 ▸ hlt) 0
    dsimp only
    rw [ht, h0, h1]
    by_cases hz : (a.tagAt id.toNat == ltagZero) = true
    · rw [if_pos hz, if_pos hz]
    · rw [if_neg hz, if_neg hz]
      by_cases hs : (a.tagAt id.toNat == ltagSucc) = true
      · rw [if_pos hs, if_pos hs]
        have harg := hwf.acyc_succ id.toNat hlt (beq_iff_eq.mp hs)
        rw [LevelArena.toLevel_eq_of_ext hwf hext fuel (a.arg0At id.toNat) (by omega)]
      · rw [if_neg hs, if_neg hs]
        by_cases hm : (a.tagAt id.toNat == ltagMax) = true
        · rw [if_pos hm, if_pos hm]
          have harg := hwf.acyc_bin id.toNat hlt (Or.inl (beq_iff_eq.mp hm))
          rw [LevelArena.toLevel_eq_of_ext hwf hext fuel (a.arg0At id.toNat) (by omega),
              LevelArena.toLevel_eq_of_ext hwf hext fuel (a.arg1At id.toNat) (by omega)]
        · rw [if_neg hm, if_neg hm]
          by_cases hi : (a.tagAt id.toNat == ltagIMax) = true
          · rw [if_pos hi, if_pos hi]
            have harg := hwf.acyc_bin id.toNat hlt (Or.inr (beq_iff_eq.mp hi))
            rw [LevelArena.toLevel_eq_of_ext hwf hext fuel (a.arg0At id.toNat) (by omega),
                LevelArena.toLevel_eq_of_ext hwf hext fuel (a.arg1At id.toNat) (by omega)]
          · rw [if_neg hi, if_neg hi]

private theorem LevelArena.hcPred_push (a : LevelArena) (base : Nat) (hwf : a.Wf base)
    (tag : UInt8) (x y : UInt32) (fl : UInt8) (hc' : ArenaMap64) :
    ∀ k id, LevelArena.HcPred a base k id →
      LevelArena.HcPred ⟨a.tags.push tag, a.arg0.push x, a.arg1.push y, a.flags.push fl, hc'⟩ base k id := by
  intro k id hp hne
  obtain ⟨hge, hlt, hex, hpk⟩ := hp hne
  have ht : LevelArena.tagAt ⟨a.tags.push tag, a.arg0.push x, a.arg1.push y, a.flags.push fl, hc'⟩ (id.toNat - base) =
            a.tagAt (id.toNat - base) := arena_getD_push_lt a.tags tag ltagZero hlt
  have h0 : LevelArena.arg0At ⟨a.tags.push tag, a.arg0.push x, a.arg1.push y, a.flags.push fl, hc'⟩ (id.toNat - base) =
            a.arg0At (id.toNat - base) := arena_getD_push_lt a.arg0 x 0 (hwf.sz_arg0 ▸ hlt)
  have h1 : LevelArena.arg1At ⟨a.tags.push tag, a.arg0.push x, a.arg1.push y, a.flags.push fl, hc'⟩ (id.toNat - base) =
            a.arg1At (id.toNat - base) := arena_getD_push_lt a.arg1 y 0 (hwf.sz_arg1 ▸ hlt)
  exact ⟨hge, by simp [Array.size_push]; omega, by rwa [ht, h0, h1], by rwa [ht, h0, h1]⟩

private theorem LevelArena.hcAllSat_mono {a : LevelArena} {base : Nat} {hwf : a.Wf base}
    {tag : UInt8} {x y : UInt32} {fl : UInt8} {hc' : ArenaMap64}
    (hsat : ArenaMap64.AllSat (LevelArena.HcPred a base) hc') :
    ArenaMap64.AllSat
      (LevelArena.HcPred ⟨a.tags.push tag, a.arg0.push x, a.arg1.push y, a.flags.push fl, hc'⟩ base) hc' :=
  ⟨hsat.1, fun i hi hne => LevelArena.hcPred_push a base hwf tag x y fl hc' _ _ (hsat.2 i hi hne)⟩

theorem LevelArena.internRaw_ext (a : LevelArena) (base : Nat) (tag : UInt8)
    (x y : UInt32) (fl : UInt8) :
    LevelArena.Ext a (a.internRaw base tag x y fl).1 := by
  unfold LevelArena.internRaw
  simp only [UInt8.or_zero, u32_or_zero]
  by_cases h1 : LevelArena.isExactTagPair tag x y = true
  · rw [if_pos h1]
    split
    · exact LevelArena.Ext.refl _
    · split
      · exact LevelArena.Ext.refl _
      · exact ⟨ArrayPrefix.push _ _, ArrayPrefix.push _ _, ArrayPrefix.push _ _, ArrayPrefix.push _ _⟩
  · rw [if_neg h1]
    split
    · exact LevelArena.Ext.refl _
    · exact ⟨ArrayPrefix.push _ _, ArrayPrefix.push _ _, ArrayPrefix.push _ _, ArrayPrefix.push _ _⟩

theorem LevelArena.internRaw_wf {a : LevelArena} {base : Nat} (hwf : a.Wf base)
    (tag : UInt8) (x y : UInt32) (fl : UInt8)
    (htok : tag = ltagZero ∨ tag = ltagSucc ∨ tag = ltagMax ∨ tag = ltagIMax ∨ tag = ltagParam)
    (hs : tag = ltagSucc → x.toNat < base + a.tags.size)
    (hb : (tag = ltagMax ∨ tag = ltagIMax) → x.toNat < base + a.tags.size ∧ y.toNat < base + a.tags.size) :
    let r := a.internRaw base tag x y fl
    r.1.Wf base ∧
    (r.2 ≠ notFound32 →
      base ≤ r.2.toNat ∧
      r.2.toNat - base < r.1.tags.size ∧
      r.1.tagAt (r.2.toNat - base) = tag ∧
      r.1.arg0At (r.2.toNat - base) = x ∧
      r.1.arg1At (r.2.toNat - base) = y) := by
  have push_ok : ∀ (hc' : ArenaMap64),
      ArenaMap64.AllSat (LevelArena.HcPred ⟨a.tags.push tag, a.arg0.push x, a.arg1.push y, a.flags.push fl, hc'⟩ base) hc' →
      LevelArena.fitsU31Idx (base + a.tags.size) = true →
      (⟨a.tags.push tag, a.arg0.push x, a.arg1.push y, a.flags.push fl, hc'⟩ : LevelArena).Wf base ∧
      (UInt32.ofNat (base + a.tags.size) ≠ notFound32 →
        base ≤ (UInt32.ofNat (base + a.tags.size)).toNat ∧
        (UInt32.ofNat (base + a.tags.size)).toNat - base < (a.tags.push tag).size ∧
        LevelArena.tagAt ⟨a.tags.push tag, a.arg0.push x, a.arg1.push y, a.flags.push fl, hc'⟩
          ((UInt32.ofNat (base + a.tags.size)).toNat - base) = tag ∧
        LevelArena.arg0At ⟨a.tags.push tag, a.arg0.push x, a.arg1.push y, a.flags.push fl, hc'⟩
          ((UInt32.ofNat (base + a.tags.size)).toNat - base) = x ∧
        LevelArena.arg1At ⟨a.tags.push tag, a.arg0.push x, a.arg1.push y, a.flags.push fl, hc'⟩
          ((UInt32.ofNat (base + a.tags.size)).toNat - base) = y) := by
    intro hc' hhc hfit
    have hlt31 : base + a.tags.size < 0x80000000 := nat_lt_of_blt hfit
    have hid_val : (UInt32.ofNat (base + a.tags.size)).toNat = base + a.tags.size :=
      u32_toNat_ofNat_lt (by omega)
    refine ⟨⟨by simp [hwf.sz_arg0], by simp [hwf.sz_arg1], by simp [hwf.sz_flags],
             by simp [Array.size_push]; omega, ?_, ?_, ?_, hhc⟩, ?_⟩
    · intro i hi
      simp only [Array.size_push] at hi
      by_cases hlt : i < a.tags.size
      · dsimp only; unfold LevelArena.tagAt; dsimp only
        rw [arena_getD_push_lt a.tags tag ltagZero hlt]; exact hwf.tag_ok i hlt
      · have heq : i = a.tags.size := by omega
        subst heq
        dsimp only; unfold LevelArena.tagAt; dsimp only
        rw [arena_getD_push_eq a.tags tag ltagZero]; exact htok
    · intro i hi ht
      simp only [Array.size_push] at hi
      by_cases hlt : i < a.tags.size
      · change ((a.arg0.push x).getD i 0).toNat < base + i
        rw [arena_getD_push_lt a.arg0 x 0 (hwf.sz_arg0 ▸ hlt)]
        change (a.tags.push tag).getD i ltagZero = ltagSucc at ht
        rw [arena_getD_push_lt a.tags tag ltagZero hlt] at ht
        exact hwf.acyc_succ i hlt ht
      · have heq : i = a.tags.size := by omega
        subst heq
        change ((a.arg0.push x).getD a.tags.size 0).toNat < base + a.tags.size
        have hx : (a.arg0.push x).getD a.tags.size 0 = x := by
          rw [← hwf.sz_arg0]; exact arena_getD_push_eq a.arg0 x 0
        rw [hx]
        change (a.tags.push tag).getD a.tags.size ltagZero = ltagSucc at ht
        rw [arena_getD_push_eq] at ht
        exact hs ht
    · intro i hi ht
      simp only [Array.size_push] at hi
      by_cases hlt : i < a.tags.size
      · change ((a.arg0.push x).getD i 0).toNat < base + i ∧
               ((a.arg1.push y).getD i 0).toNat < base + i
        rw [arena_getD_push_lt a.arg0 x 0 (hwf.sz_arg0 ▸ hlt),
            arena_getD_push_lt a.arg1 y 0 (hwf.sz_arg1 ▸ hlt)]
        change (a.tags.push tag).getD i ltagZero = ltagMax ∨
               (a.tags.push tag).getD i ltagZero = ltagIMax at ht
        rw [arena_getD_push_lt a.tags tag ltagZero hlt] at ht
        exact hwf.acyc_bin i hlt ht
      · have heq : i = a.tags.size := by omega
        subst heq
        change ((a.arg0.push x).getD a.tags.size 0).toNat < base + a.tags.size ∧
               ((a.arg1.push y).getD a.tags.size 0).toNat < base + a.tags.size
        have hx : (a.arg0.push x).getD a.tags.size 0 = x := by
          rw [← hwf.sz_arg0]; exact arena_getD_push_eq a.arg0 x 0
        have hy : (a.arg1.push y).getD a.tags.size 0 = y := by
          rw [← hwf.sz_arg1]; exact arena_getD_push_eq a.arg1 y 0
        rw [hx, hy]
        change (a.tags.push tag).getD a.tags.size ltagZero = ltagMax ∨
               (a.tags.push tag).getD a.tags.size ltagZero = ltagIMax at ht
        rw [arena_getD_push_eq] at ht
        exact hb ht
    · intro _
      refine ⟨by omega, by simp [Array.size_push]; omega, ?_, ?_, ?_⟩
      · have hidx : (UInt32.ofNat (base + a.tags.size)).toNat - base = a.tags.size := by omega
        rw [hidx]; exact arena_getD_push_eq a.tags tag ltagZero
      · have hidx : (UInt32.ofNat (base + a.tags.size)).toNat - base = a.tags.size := by omega
        rw [hidx]; change (a.arg0.push x).getD a.tags.size 0 = x
        rw [← hwf.sz_arg0]; exact arena_getD_push_eq a.arg0 x 0
      · have hidx : (UInt32.ofNat (base + a.tags.size)).toNat - base = a.tags.size := by omega
        rw [hidx]; change (a.arg1.push y).getD a.tags.size 0 = y
        rw [← hwf.sz_arg1]; exact arena_getD_push_eq a.arg1 y 0
  unfold LevelArena.internRaw
  simp only [UInt8.or_zero, u32_or_zero]
  by_cases hex : LevelArena.isExactTagPair tag x y = true
  · rw [if_pos hex]
    by_cases hhit : (a.hc.getRaw (packTagPair32 tag x y) != notFound32 &&
        Nat.ble base (a.hc.getRaw (packTagPair32 tag x y)).toNat &&
        Nat.blt ((a.hc.getRaw (packTagPair32 tag x y)).toNat - base) a.tags.size &&
        a.tagAt ((a.hc.getRaw (packTagPair32 tag x y)).toNat - base) == tag &&
        a.arg0At ((a.hc.getRaw (packTagPair32 tag x y)).toNat - base) == x &&
        a.arg1At ((a.hc.getRaw (packTagPair32 tag x y)).toNat - base) == y) = true
    · rw [if_pos hhit]
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hhit
      refine ⟨hwf, fun _ => ⟨Nat.le_of_ble_eq_true hhit.1.1.1.1.2,
        nat_lt_of_blt hhit.1.1.1.2, hhit.1.1.2, hhit.1.2, hhit.2⟩⟩
    · rw [if_neg hhit]
      by_cases hfit : LevelArena.fitsU31Idx (base + a.tags.size) = true
      · have hnf : (!LevelArena.fitsU31Idx (base + a.tags.size)) = false := by rw [hfit]; rfl
        rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt31 : base + a.tags.size < 0x80000000 := nat_lt_of_blt hfit
        have hid_val : (UInt32.ofNat (base + a.tags.size)).toNat = base + a.tags.size :=
          u32_toNat_ofNat_lt (by omega)
        by_cases hnone : (a.hc.getRaw (packTagPair32 tag x y) == notFound32) = true
        · rw [if_pos hnone]
          have hsat' : ArenaMap64.AllSat
              (LevelArena.HcPred ⟨a.tags.push tag, a.arg0.push x, a.arg1.push y, a.flags.push fl,
                a.hc.insert (packTagPair32 tag x y) (UInt32.ofNat (base + a.tags.size))⟩ base)
              (a.hc.insert (packTagPair32 tag x y) (UInt32.ofNat (base + a.tags.size))) := by
            apply ArenaMap64.allSat_insert (LevelArena.hcAllSat_mono (hwf := hwf) (fl := fl) hwf.hc_ok)
            intro _
            have hidx : (UInt32.ofNat (base + a.tags.size)).toNat - base = a.tags.size := by omega
            have ht : (a.tags.push tag).getD a.tags.size ltagZero = tag :=
              arena_getD_push_eq a.tags tag ltagZero
            have h0 : (a.arg0.push x).getD a.tags.size 0 = x := by
              rw [← hwf.sz_arg0]; exact arena_getD_push_eq a.arg0 x 0
            have h1 : (a.arg1.push y).getD a.tags.size 0 = y := by
              rw [← hwf.sz_arg1]; exact arena_getD_push_eq a.arg1 y 0
            refine ⟨by omega, by simp [Array.size_push]; omega, ?_, ?_⟩
            · unfold LevelArena.tagAt LevelArena.arg0At LevelArena.arg1At; dsimp only
              rw [hidx, ht, h0, h1]; exact hex
            · unfold LevelArena.tagAt LevelArena.arg0At LevelArena.arg1At; dsimp only
              rw [hidx, ht, h0, h1]
          exact push_ok _ hsat' hfit
        · rw [if_neg hnone]
          exact push_ok a.hc (LevelArena.hcAllSat_mono (hwf := hwf) hwf.hc_ok) hfit
      · have hnf : (!LevelArena.fitsU31Idx (base + a.tags.size)) = true := by
          cases hb : LevelArena.fitsU31Idx (base + a.tags.size) <;> simp_all
        rw [hnf]; simp only [↓reduceIte]
        exact ⟨hwf, fun h => (h rfl).elim⟩
  · rw [if_neg hex]
    by_cases hfit : LevelArena.fitsU31Idx (base + a.tags.size) = true
    · have hnf : (!LevelArena.fitsU31Idx (base + a.tags.size)) = false := by rw [hfit]; rfl
      rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact push_ok a.hc (LevelArena.hcAllSat_mono (hwf := hwf) hwf.hc_ok) hfit
    · have hnf : (!LevelArena.fitsU31Idx (base + a.tags.size)) = true := by
        cases hb : LevelArena.fitsU31Idx (base + a.tags.size) <;> simp_all
      rw [hnf]; simp only [↓reduceIte]
      exact ⟨hwf, fun h => (h rfl).elim⟩

private theorem u8_bit_get {x : UInt8} (k : Nat) (hk : k < 8) :
    ((x &&& (UInt8.ofNat (2 ^ k))) != 0) = x.toBitVec.getLsbD k := by
  have hm : ∀ i : Nat, (UInt8.ofNat (2 ^ k)).toBitVec.getLsbD i = decide (i = k) := by
    intro i
    have hpow : (2 ^ k : Nat) < 256 := by
      match k with | 0 => decide | 1 => decide | 2 => decide | 3 => decide
                   | 4 => decide | 5 => decide | 6 => decide | 7 => decide
    match k with
    | 0 => match i with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide | 6 => decide | 7 => decide | n + 8 => simp
    | 1 => match i with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide | 6 => decide | 7 => decide | n + 8 => simp
    | 2 => match i with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide | 6 => decide | 7 => decide | n + 8 => simp
    | 3 => match i with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide | 6 => decide | 7 => decide | n + 8 => simp
    | 4 => match i with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide | 6 => decide | 7 => decide | n + 8 => simp
    | 5 => match i with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide | 6 => decide | 7 => decide | n + 8 => simp
    | 6 => match i with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide | 6 => decide | 7 => decide | n + 8 => simp
    | 7 => match i with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide | 6 => decide | 7 => decide | n + 8 => simp
  cases hg : x.toBitVec.getLsbD k
  · cases hb : ((x &&& UInt8.ofNat (2 ^ k)) != 0)
    · rfl
    · exfalso; apply bne_iff_ne.mp hb
      apply UInt8.eq_of_toBitVec_eq; ext i hi
      have h1 : (x &&& UInt8.ofNat (2 ^ k)).toBitVec.getLsbD i = false := by
        rw [UInt8.toBitVec_and, BitVec.getLsbD_and, hm i]
        by_cases hik : i = k
        · subst hik; rw [hg]; rfl
        · simp [hik]
      rw [BitVec.getLsbD_eq_getElem hi] at h1
      simpa using h1
  · cases hb : ((x &&& UInt8.ofNat (2 ^ k)) != 0)
    · exfalso
      have h0 : x &&& UInt8.ofNat (2 ^ k) = 0 := by
        cases hx : (x &&& UInt8.ofNat (2 ^ k) == 0)
        · simp [bne, hx] at hb
        · exact beq_iff_eq.mp hx
      have hbit := congrArg (fun v : UInt8 => v.toBitVec.getLsbD k) h0
      simp [UInt8.toBitVec_and, BitVec.getLsbD_and, hm k, hg] at hbit
    · rfl

private theorem LevelArena.toLevel_hc_irrel (tags : Array UInt8) (arg0 arg1 : Array UInt32)
    (flags : Array UInt8) (hc₁ hc₂ : ArenaMap64) :
    ∀ (f : Nat) (id : ArenaLevelId),
      LevelArena.toLevel f ⟨tags, arg0, arg1, flags, hc₁⟩ id =
      LevelArena.toLevel f ⟨tags, arg0, arg1, flags, hc₂⟩ id
  | 0, _ => rfl
  | f + 1, id => by
    unfold LevelArena.toLevel; dsimp only
    unfold LevelArena.tagAt LevelArena.arg0At LevelArena.arg1At; dsimp only
    by_cases hz : (tags.getD id.toNat ltagZero == ltagZero) = true
    · rw [if_pos hz, if_pos hz]
    · rw [if_neg hz, if_neg hz]
      by_cases hs : (tags.getD id.toNat ltagZero == ltagSucc) = true
      · rw [if_pos hs, if_pos hs, LevelArena.toLevel_hc_irrel tags arg0 arg1 flags hc₁ hc₂ f]
      · rw [if_neg hs, if_neg hs]
        by_cases hm : (tags.getD id.toNat ltagZero == ltagMax) = true
        · rw [if_pos hm, if_pos hm,
              LevelArena.toLevel_hc_irrel tags arg0 arg1 flags hc₁ hc₂ f (arg0.getD id.toNat 0),
              LevelArena.toLevel_hc_irrel tags arg0 arg1 flags hc₁ hc₂ f (arg1.getD id.toNat 0)]
        · rw [if_neg hm, if_neg hm]
          by_cases hi : (tags.getD id.toNat ltagZero == ltagIMax) = true
          · rw [if_pos hi, if_pos hi,
                LevelArena.toLevel_hc_irrel tags arg0 arg1 flags hc₁ hc₂ f (arg0.getD id.toNat 0),
                LevelArena.toLevel_hc_irrel tags arg0 arg1 flags hc₁ hc₂ f (arg1.getD id.toNat 0)]
          · rw [if_neg hi, if_neg hi]

private theorem LevelArena.internRaw_flags_ok {a : LevelArena} (hwf : a.Wf 0) (hfok : a.FlagsOk)
    (tag : UInt8) (x y : UInt32) (fl : UInt8)
    (hfl : let l := LevelArena.toLevel (a.tags.size + 1)
             ⟨a.tags.push tag, a.arg0.push x, a.arg1.push y, a.flags.push fl, a.hc⟩
             (UInt32.ofNat a.tags.size)
           ((fl &&& lflagHasParam) != 0) = levelHasParamSpec l ∧
           ((fl &&& lflagAlwaysZero) != 0) = Level.isAlwaysZero l ∧
           ((fl &&& lflagNeverZero) != 0) = Level.isNeverZero l) :
    (a.internRaw 0 tag x y fl).1.FlagsOk := by
  have hpush_ok : ∀ (hc' : ArenaMap64),
      (⟨a.tags.push tag, a.arg0.push x, a.arg1.push y, a.flags.push fl, hc'⟩ : LevelArena).FlagsOk := by
    intro hc' i hi
    simp only [Array.size_push] at hi
    let a' : LevelArena := ⟨a.tags.push tag, a.arg0.push x, a.arg1.push y, a.flags.push fl, hc'⟩
    have hext : LevelArena.Ext a a' :=
      ⟨ArrayPrefix.push _ _, ArrayPrefix.push _ _, ArrayPrefix.push _ _, ArrayPrefix.push _ _⟩
    by_cases hlt : i < a.tags.size
    · have hid : (UInt32.ofNat i).toNat = i := u32_toNat_ofNat_lt (by have := hwf.bound; omega)
      have hleq : a'.toLevel (i + 1) (UInt32.ofNat i) = a.toLevel (i + 1) (UInt32.ofNat i) :=
        LevelArena.toLevel_eq_of_ext hwf hext (i + 1) (UInt32.ofNat i) (by omega)
      have hfeq : a'.flagsAt i = a.flagsAt i := hext.p_flags.getD_eq (hwf.sz_flags ▸ hlt) lflagAlwaysZero
      have horig := hfok i hlt
      dsimp only at horig ⊢
      unfold LevelArena.hasParamAt LevelArena.isAlwaysZeroAt LevelArena.isNeverZeroAt at horig ⊢
      rw [hfeq, hleq]; exact horig
    · have heq : i = a.tags.size := by omega
      subst heq
      have hfeq : a'.flagsAt a.tags.size = fl := by
        change (a.flags.push fl).getD a.tags.size lflagAlwaysZero = fl
        rw [← hwf.sz_flags]; exact arena_getD_push_eq a.flags fl lflagAlwaysZero
      have hleq := LevelArena.toLevel_hc_irrel (a.tags.push tag) (a.arg0.push x) (a.arg1.push y)
        (a.flags.push fl) hc' a.hc (a.tags.size + 1) (UInt32.ofNat a.tags.size)
      dsimp only at hfl ⊢
      unfold LevelArena.hasParamAt LevelArena.isAlwaysZeroAt LevelArena.isNeverZeroAt
      rw [hfeq, hleq]; exact hfl
  unfold LevelArena.internRaw
  simp only [UInt8.or_zero, u32_or_zero]
  by_cases hex : LevelArena.isExactTagPair tag x y = true
  · rw [if_pos hex]
    split
    · exact hfok
    · split
      · exact hfok
      · exact hpush_ok _
  · rw [if_neg hex]
    split
    · exact hfok
    · exact hpush_ok _

private theorem u8_bit0 (x : UInt8) : ((x &&& 1) != 0) = x.toBitVec.getLsbD 0 := u8_bit_get 0 (by decide)
private theorem u8_bit1 (x : UInt8) : ((x &&& 2) != 0) = x.toBitVec.getLsbD 1 := u8_bit_get 1 (by decide)
private theorem u8_bit2 (x : UInt8) : ((x &&& 4) != 0) = x.toBitVec.getLsbD 2 := u8_bit_get 2 (by decide)

private theorem LevelArena.flags_succ_eq (fu : UInt8) (u : Level)
    (hhp : ((fu &&& 1) != 0) = levelHasParamSpec u) :
    let fl := (fu &&& lflagHasParam) ||| lflagNeverZero
    ((fl &&& lflagHasParam) != 0) = levelHasParamSpec (.succ u) ∧
    ((fl &&& lflagAlwaysZero) != 0) = Level.isAlwaysZero (.succ u) ∧
    ((fl &&& lflagNeverZero) != 0) = Level.isNeverZero (.succ u) := by
  refine ⟨?_, ?_, ?_⟩
  · change ((((fu &&& 1) ||| 4) &&& 1) != 0) = levelHasParamSpec u
    rw [u8_bit0, ← hhp, u8_bit0]
    simp [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  · change ((((fu &&& 1) ||| 4) &&& 2) != 0) = false
    rw [u8_bit1]
    simp [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  · change ((((fu &&& 1) ||| 4) &&& 4) != 0) = true
    rw [u8_bit2]
    simp [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]

private theorem LevelArena.flags_max_eq (fu fv : UInt8) (u v : Level)
    (h1 : ((fu &&& 1) != 0) = levelHasParamSpec u)
    (h2 : ((fu &&& 2) != 0) = Level.isAlwaysZero u)
    (h3 : ((fu &&& 4) != 0) = Level.isNeverZero u)
    (h4 : ((fv &&& 1) != 0) = levelHasParamSpec v)
    (h5 : ((fv &&& 2) != 0) = Level.isAlwaysZero v)
    (h6 : ((fv &&& 4) != 0) = Level.isNeverZero v) :
    let fl := ((fu ||| fv) &&& (5 : UInt8)) ||| ((fu &&& fv) &&& (2 : UInt8))
    ((fl &&& lflagHasParam) != 0) = levelHasParamSpec (.max u v) ∧
    ((fl &&& lflagAlwaysZero) != 0) = Level.isAlwaysZero (.max u v) ∧
    ((fl &&& lflagNeverZero) != 0) = Level.isNeverZero (.max u v) := by
  refine ⟨?_, ?_, ?_⟩
  · change (((((fu ||| fv) &&& 5) ||| ((fu &&& fv) &&& 2)) &&& 1) != 0) =
      (levelHasParamSpec u || levelHasParamSpec v)
    rw [u8_bit0, ← h1, ← h4, u8_bit0, u8_bit0]
    simp [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  · change (((((fu ||| fv) &&& 5) ||| ((fu &&& fv) &&& 2)) &&& 2) != 0) =
      (Level.isAlwaysZero u && Level.isAlwaysZero v)
    rw [u8_bit1, ← h2, ← h5, u8_bit1, u8_bit1]
    simp [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  · change (((((fu ||| fv) &&& 5) ||| ((fu &&& fv) &&& 2)) &&& 4) != 0) =
      (Level.isNeverZero u || Level.isNeverZero v)
    rw [u8_bit2, ← h3, ← h6, u8_bit2, u8_bit2]
    simp [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]

private theorem LevelArena.flags_imax_eq (fu fv : UInt8) (u v : Level)
    (h1 : ((fu &&& 1) != 0) = levelHasParamSpec u)
    (h4 : ((fv &&& 1) != 0) = levelHasParamSpec v)
    (h5 : ((fv &&& 2) != 0) = Level.isAlwaysZero v)
    (h6 : ((fv &&& 4) != 0) = Level.isNeverZero v) :
    let fl := ((fu ||| fv) &&& lflagHasParam) ||| (fv &&& (6 : UInt8))
    ((fl &&& lflagHasParam) != 0) = levelHasParamSpec (.imax u v) ∧
    ((fl &&& lflagAlwaysZero) != 0) = Level.isAlwaysZero (.imax u v) ∧
    ((fl &&& lflagNeverZero) != 0) = Level.isNeverZero (.imax u v) := by
  refine ⟨?_, ?_, ?_⟩
  · change (((((fu ||| fv) &&& 1) ||| (fv &&& 6)) &&& 1) != 0) =
      (levelHasParamSpec u || levelHasParamSpec v)
    rw [u8_bit0, ← h1, ← h4, u8_bit0, u8_bit0]
    simp [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  · change (((((fu ||| fv) &&& 1) ||| (fv &&& 6)) &&& 2) != 0) = Level.isAlwaysZero v
    rw [u8_bit1, ← h5, u8_bit1]
    simp [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  · change (((((fu ||| fv) &&& 1) ||| (fv &&& 6)) &&& 4) != 0) = Level.isNeverZero v
    rw [u8_bit2, ← h6, u8_bit2]
    simp [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]

theorem LevelArena.toLevel_internLevel_spec :
    ∀ (u : Level) (a : LevelArena), a.Wf 0 → a.FlagsOk →
      (a.internLevel u).1.Wf 0 ∧
      (a.internLevel u).1.FlagsOk ∧
      LevelArena.Ext a (a.internLevel u).1 ∧
      ((a.internLevel u).2 ≠ notFound32 →
        (a.internLevel u).2.toNat < (a.internLevel u).1.tags.size ∧
        ∀ fuel : Nat, (a.internLevel u).2.toNat < fuel →
          (a.internLevel u).1.toLevel fuel (a.internLevel u).2 = u)
  | .zero, a, hwf, hfok => by
    change (a.internRaw 0 ltagZero 0 0 lflagAlwaysZero).1.Wf 0 ∧ _
    have hok := LevelArena.internRaw_wf hwf ltagZero 0 0 lflagAlwaysZero (Or.inl rfl)
      (by intro h; simp [ltagZero, ltagSucc] at h)
      (by intro h; simp [ltagZero, ltagMax, ltagIMax] at h)
    have hfok' : (a.internRaw 0 ltagZero 0 0 lflagAlwaysZero).1.FlagsOk := by
      apply LevelArena.internRaw_flags_ok hwf hfok
      have hid : (UInt32.ofNat a.tags.size).toNat = a.tags.size :=
        u32_toNat_ofNat_lt (by have := hwf.bound; omega)
      have ht : (a.tags.push ltagZero).getD a.tags.size ltagZero = ltagZero := arena_getD_push_eq _ _ _
      dsimp only
      unfold LevelArena.toLevel LevelArena.tagAt; dsimp only
      rw [hid, ht]
      simp [ltagZero, lflagHasParam, lflagAlwaysZero, lflagNeverZero,
            levelHasParamSpec, Level.isAlwaysZero, Level.isNeverZero]
    refine ⟨hok.1, hfok', LevelArena.internRaw_ext a 0 ltagZero 0 0 lflagAlwaysZero, ?_⟩
    intro hne
    obtain ⟨_, hlt, ht, _, _⟩ := hok.2 hne
    simp only [Nat.sub_zero] at hlt ht
    refine ⟨hlt, ?_⟩
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      change LevelArena.toLevel (f + 1) (a.internRaw 0 ltagZero 0 0 lflagAlwaysZero).1
        (a.internRaw 0 ltagZero 0 0 lflagAlwaysZero).2 = .zero
      unfold LevelArena.toLevel; dsimp only; rw [ht]; rfl
  | .param p, a, hwf, hfok => by
    unfold LevelArena.internLevel
    by_cases hfit : (!Nat.blt p 0x100000000) = true
    · rw [if_pos hfit]
      exact ⟨hwf, hfok, LevelArena.Ext.refl _, fun h => (h rfl).elim⟩
    · rw [if_neg hfit]
      have hplt : p < 0x100000000 := nat_lt_of_blt (by cases hb : Nat.blt p 0x100000000 <;> simp_all)
      have hok := LevelArena.internRaw_wf hwf ltagParam (UInt32.ofNat p) 0 lflagHasParam
        (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        (by intro h; simp [ltagParam, ltagSucc] at h)
        (by intro h; simp [ltagParam, ltagMax, ltagIMax] at h)
      have hfok' : (a.internRaw 0 ltagParam (UInt32.ofNat p) 0 lflagHasParam).1.FlagsOk := by
        apply LevelArena.internRaw_flags_ok hwf hfok
        have hid : (UInt32.ofNat a.tags.size).toNat = a.tags.size :=
          u32_toNat_ofNat_lt (by have := hwf.bound; omega)
        have ht : (a.tags.push ltagParam).getD a.tags.size ltagZero = ltagParam := arena_getD_push_eq _ _ _
        dsimp only
        unfold LevelArena.toLevel LevelArena.tagAt; dsimp only
        rw [hid, ht]
        simp [ltagParam, ltagZero, ltagSucc, ltagMax, ltagIMax,
              lflagHasParam, lflagAlwaysZero, lflagNeverZero,
              levelHasParamSpec, Level.isAlwaysZero, Level.isNeverZero]
      refine ⟨hok.1, hfok', LevelArena.internRaw_ext a 0 ltagParam (UInt32.ofNat p) 0 lflagHasParam, ?_⟩
      intro hne
      obtain ⟨_, hlt, ht, h0, _⟩ := hok.2 hne
      simp only [Nat.sub_zero] at hlt ht h0
      refine ⟨hlt, ?_⟩
      intro fuel hf
      cases fuel with
      | zero => omega
      | succ f =>
        unfold LevelArena.toLevel; dsimp only
        have hpval : (UInt32.ofNat p).toNat = p := u32_toNat_ofNat_lt hplt
        rw [ht, h0, hpval]; rfl
  | .succ u, a, hwf, hfok => by
    have ih := LevelArena.toLevel_internLevel_spec u a hwf hfok
    let rstep : LevelArena × ArenaLevelId :=
      match a.internLevel u with
      | (a1, idU) =>
        if (idU == notFound32) = true then (a1, notFound32)
        else a1.internRaw 0 ltagSucc idU 0 ((a1.flagsAt idU.toNat &&& lflagHasParam) ||| lflagNeverZero)
    have heq_def : a.internLevel (.succ u) = rstep := rfl
    rw [heq_def]; dsimp only [rstep]
    rcases hr1 : a.internLevel u with ⟨a1, idU⟩
    rw [hr1] at ih
    dsimp only at ih ⊢
    by_cases hne1 : (idU == notFound32) = true
    · rw [if_pos hne1]
      exact ⟨ih.1, ih.2.1, ih.2.2.1, fun h => (h rfl).elim⟩
    · rw [if_neg hne1]
      have hne1' : idU ≠ notFound32 := fun h => hne1 (beq_iff_eq.mpr h)
      obtain ⟨hlt1, hden1⟩ := ih.2.2.2 hne1'
      have hok := LevelArena.internRaw_wf ih.1 ltagSucc idU 0
        ((a1.flagsAt idU.toNat &&& lflagHasParam) ||| lflagNeverZero) (Or.inr (Or.inl rfl))
        (fun _ => by simpa using hlt1)
        (by intro h; simp [ltagSucc, ltagMax, ltagIMax] at h)
      have hfok' : (a1.internRaw 0 ltagSucc idU 0
          ((a1.flagsAt idU.toNat &&& lflagHasParam) ||| lflagNeverZero)).1.FlagsOk := by
        apply LevelArena.internRaw_flags_ok ih.1 ih.2.1
        have hid : (UInt32.ofNat a1.tags.size).toNat = a1.tags.size :=
          u32_toNat_ofNat_lt (by have := ih.1.bound; omega)
        have ht : (a1.tags.push ltagSucc).getD a1.tags.size ltagZero = ltagSucc := arena_getD_push_eq _ _ _
        have h0 : (a1.arg0.push idU).getD a1.tags.size 0 = idU := by
          rw [← ih.1.sz_arg0]; exact arena_getD_push_eq _ _ _
        let a' : LevelArena := ⟨a1.tags.push ltagSucc, a1.arg0.push idU, a1.arg1.push 0,
          a1.flags.push ((a1.flagsAt idU.toNat &&& lflagHasParam) ||| lflagNeverZero), a1.hc⟩
        have hext' : LevelArena.Ext a1 a' :=
          ⟨ArrayPrefix.push _ _, ArrayPrefix.push _ _, ArrayPrefix.push _ _, ArrayPrefix.push _ _⟩
        have hu_eq : a'.toLevel a1.tags.size idU = u := by
          rw [LevelArena.toLevel_eq_of_ext ih.1 hext' a1.tags.size idU hlt1, hden1 _ hlt1]
        have hl_eq : a'.toLevel (a1.tags.size + 1) (UInt32.ofNat a1.tags.size) = .succ u := by
          unfold LevelArena.toLevel; dsimp only
          have hta : a'.tagAt (UInt32.ofNat a1.tags.size).toNat = ltagSucc := by rw [hid]; exact ht
          have ha0 : a'.arg0At (UInt32.ofNat a1.tags.size).toNat = idU := by rw [hid]; exact h0
          rw [hta, ha0]
          change Level.succ (a'.toLevel a1.tags.size idU) = Level.succ u
          rw [hu_eq]
        have hfu := ih.2.1 idU.toNat hlt1
        have hden_id : a1.toLevel (idU.toNat + 1) (UInt32.ofNat idU.toNat) = u := by
          have : UInt32.ofNat idU.toNat = idU := UInt32.ofNat_toNat
          rw [this]; exact hden1 _ (by omega)
        dsimp only at hfu
        rw [hden_id] at hfu
        have hhp : ((a1.flagsAt idU.toNat &&& 1) != 0) = levelHasParamSpec u := hfu.1
        dsimp only; rw [show LevelArena.toLevel (a1.tags.size + 1) _ _ = .succ u from hl_eq]
        exact LevelArena.flags_succ_eq _ u hhp
      refine ⟨hok.1, hfok', ih.2.2.1.trans (LevelArena.internRaw_ext _ _ _ _ _ _), ?_⟩
      intro hne2
      obtain ⟨_, hlt2, ht, h0, _⟩ := hok.2 hne2
      simp only [Nat.sub_zero] at hlt2 ht h0
      refine ⟨hlt2, ?_⟩
      intro fuel hf
      cases fuel with
      | zero => omega
      | succ f =>
        have harg := hok.1.acyc_succ _ hlt2 ht
        rw [Nat.zero_add, h0] at harg
        unfold LevelArena.toLevel; dsimp only
        rw [ht, h0]
        change Level.succ ((a1.internRaw 0 ltagSucc idU 0 _).1.toLevel f idU) = Level.succ u
        have hext2 := LevelArena.internRaw_ext a1 0 ltagSucc idU 0
          ((a1.flagsAt idU.toNat &&& lflagHasParam) ||| lflagNeverZero)
        rw [LevelArena.toLevel_eq_of_ext ih.1 hext2 f idU hlt1, hden1 f (by omega)]
  | .max u v, a, hwf, hfok => by
    have ihU := LevelArena.toLevel_internLevel_spec u a hwf hfok
    let rstep : LevelArena × ArenaLevelId :=
      match a.internLevel u with
      | (a1, idU) =>
        if (idU == notFound32) = true then (a1, notFound32)
        else match a1.internLevel v with
          | (a2, idV) =>
            if (idV == notFound32) = true then (a2, notFound32)
            else a2.internRaw 0 ltagMax idU idV
              (((a2.flagsAt idU.toNat ||| a2.flagsAt idV.toNat) &&& (5 : UInt8)) |||
               ((a2.flagsAt idU.toNat &&& a2.flagsAt idV.toNat) &&& (2 : UInt8)))
    have heq_def : a.internLevel (.max u v) = rstep := rfl
    rw [heq_def]; dsimp only [rstep]
    rcases hr1 : a.internLevel u with ⟨a1, idU⟩
    rw [hr1] at ihU
    dsimp only at ihU ⊢
    by_cases hne1 : (idU == notFound32) = true
    · rw [if_pos hne1]
      exact ⟨ihU.1, ihU.2.1, ihU.2.2.1, fun h => (h rfl).elim⟩
    · rw [if_neg hne1]
      have hne1' : idU ≠ notFound32 := fun h => hne1 (beq_iff_eq.mpr h)
      obtain ⟨hlt1, hden1⟩ := ihU.2.2.2 hne1'
      have ihV := LevelArena.toLevel_internLevel_spec v a1 ihU.1 ihU.2.1
      rcases hr2 : a1.internLevel v with ⟨a2, idV⟩
      rw [hr2] at ihV
      dsimp only at ihV ⊢
      by_cases hne2 : (idV == notFound32) = true
      · rw [if_pos hne2]
        exact ⟨ihV.1, ihV.2.1, ihU.2.2.1.trans ihV.2.2.1, fun h => (h rfl).elim⟩
      · rw [if_neg hne2]
        have hne2' : idV ≠ notFound32 := fun h => hne2 (beq_iff_eq.mpr h)
        obtain ⟨hlt2, hden2⟩ := ihV.2.2.2 hne2'
        have hlt1_2 : idU.toNat < a2.tags.size := Nat.lt_of_lt_of_le hlt1 ihV.2.2.1.p_tags.1
        have hok := LevelArena.internRaw_wf ihV.1 ltagMax idU idV
          (((a2.flagsAt idU.toNat ||| a2.flagsAt idV.toNat) &&& (5 : UInt8)) |||
           ((a2.flagsAt idU.toNat &&& a2.flagsAt idV.toNat) &&& (2 : UInt8)))
          (Or.inr (Or.inr (Or.inl rfl)))
          (by intro h; simp [ltagMax, ltagSucc] at h)
          (fun _ => ⟨by simpa using hlt1_2, by simpa using hlt2⟩)
        have hfok' : (a2.internRaw 0 ltagMax idU idV
            (((a2.flagsAt idU.toNat ||| a2.flagsAt idV.toNat) &&& (5 : UInt8)) |||
             ((a2.flagsAt idU.toNat &&& a2.flagsAt idV.toNat) &&& (2 : UInt8)))).1.FlagsOk := by
          apply LevelArena.internRaw_flags_ok ihV.1 ihV.2.1
          have hid : (UInt32.ofNat a2.tags.size).toNat = a2.tags.size :=
            u32_toNat_ofNat_lt (by have := ihV.1.bound; omega)
          have ht : (a2.tags.push ltagMax).getD a2.tags.size ltagZero = ltagMax := arena_getD_push_eq _ _ _
          have h0 : (a2.arg0.push idU).getD a2.tags.size 0 = idU := by
            rw [← ihV.1.sz_arg0]; exact arena_getD_push_eq _ _ _
          have h1 : (a2.arg1.push idV).getD a2.tags.size 0 = idV := by
            rw [← ihV.1.sz_arg1]; exact arena_getD_push_eq _ _ _
          let fl := ((a2.flagsAt idU.toNat ||| a2.flagsAt idV.toNat) &&& (5 : UInt8)) |||
            ((a2.flagsAt idU.toNat &&& a2.flagsAt idV.toNat) &&& (2 : UInt8))
          let a' : LevelArena := ⟨a2.tags.push ltagMax, a2.arg0.push idU, a2.arg1.push idV,
            a2.flags.push fl, a2.hc⟩
          have hext' : LevelArena.Ext a2 a' :=
            ⟨ArrayPrefix.push _ _, ArrayPrefix.push _ _, ArrayPrefix.push _ _, ArrayPrefix.push _ _⟩
          have hu_eq : a'.toLevel a2.tags.size idU = u := by
            rw [LevelArena.toLevel_eq_of_ext ihV.1 hext' _ _ hlt1_2,
                LevelArena.toLevel_eq_of_ext ihU.1 ihV.2.2.1 _ _ hlt1, hden1 _ hlt1_2]
          have hv_eq : a'.toLevel a2.tags.size idV = v := by
            rw [LevelArena.toLevel_eq_of_ext ihV.1 hext' _ _ hlt2, hden2 _ hlt2]
          have hl_eq : a'.toLevel (a2.tags.size + 1) (UInt32.ofNat a2.tags.size) = .max u v := by
            unfold LevelArena.toLevel; dsimp only
            have hta : a'.tagAt (UInt32.ofNat a2.tags.size).toNat = ltagMax := by rw [hid]; exact ht
            have ha0 : a'.arg0At (UInt32.ofNat a2.tags.size).toNat = idU := by rw [hid]; exact h0
            have ha1 : a'.arg1At (UInt32.ofNat a2.tags.size).toNat = idV := by rw [hid]; exact h1
            rw [hta, ha0, ha1]
            change Level.max (a'.toLevel a2.tags.size idU) (a'.toLevel a2.tags.size idV) = Level.max u v
            rw [hu_eq, hv_eq]
          have hdenU : a2.toLevel (idU.toNat + 1) (UInt32.ofNat idU.toNat) = u := by
            have : UInt32.ofNat idU.toNat = idU := UInt32.ofNat_toNat
            rw [this, LevelArena.toLevel_eq_of_ext ihU.1 ihV.2.2.1 _ _ hlt1]; exact hden1 _ (by omega)
          have hdenV : a2.toLevel (idV.toNat + 1) (UInt32.ofNat idV.toNat) = v := by
            have : UInt32.ofNat idV.toNat = idV := UInt32.ofNat_toNat
            rw [this]; exact hden2 _ (by omega)
          have hfu := ihV.2.1 idU.toNat hlt1_2
          have hfv := ihV.2.1 idV.toNat hlt2
          dsimp only at hfu hfv ⊢
          rw [hdenU] at hfu; rw [hdenV] at hfv
          rw [show LevelArena.toLevel (a2.tags.size + 1) _ _ = .max u v from hl_eq]
          exact LevelArena.flags_max_eq _ _ u v hfu.1 hfu.2.1 hfu.2.2 hfv.1 hfv.2.1 hfv.2.2
        refine ⟨hok.1, hfok', (ihU.2.2.1.trans ihV.2.2.1).trans (LevelArena.internRaw_ext _ _ _ _ _ _), ?_⟩
        intro hne3
        obtain ⟨_, hlt3, ht, h0, h1⟩ := hok.2 hne3
        simp only [Nat.sub_zero] at hlt3 ht h0 h1
        refine ⟨hlt3, ?_⟩
        intro fuel hf
        cases fuel with
        | zero => omega
        | succ f =>
          have harg := hok.1.acyc_bin _ hlt3 (Or.inl ht)
          rw [Nat.zero_add, h0, h1] at harg
          unfold LevelArena.toLevel; dsimp only
          rw [ht, h0, h1]
          change Level.max ((a2.internRaw 0 ltagMax idU idV _).1.toLevel f idU)
                           ((a2.internRaw 0 ltagMax idU idV _).1.toLevel f idV) = Level.max u v
          have hext3 := LevelArena.internRaw_ext a2 0 ltagMax idU idV
            (((a2.flagsAt idU.toNat ||| a2.flagsAt idV.toNat) &&& (5 : UInt8)) |||
             ((a2.flagsAt idU.toNat &&& a2.flagsAt idV.toNat) &&& (2 : UInt8)))
          rw [LevelArena.toLevel_eq_of_ext ihV.1 hext3 f idU hlt1_2,
              LevelArena.toLevel_eq_of_ext ihV.1 hext3 f idV hlt2,
              LevelArena.toLevel_eq_of_ext ihU.1 ihV.2.2.1 f idU hlt1,
              hden1 f (by omega), hden2 f (by omega)]
  | .imax u v, a, hwf, hfok => by
    have ihU := LevelArena.toLevel_internLevel_spec u a hwf hfok
    let rstep : LevelArena × ArenaLevelId :=
      match a.internLevel u with
      | (a1, idU) =>
        if (idU == notFound32) = true then (a1, notFound32)
        else match a1.internLevel v with
          | (a2, idV) =>
            if (idV == notFound32) = true then (a2, notFound32)
            else a2.internRaw 0 ltagIMax idU idV
              (((a2.flagsAt idU.toNat ||| a2.flagsAt idV.toNat) &&& lflagHasParam) |||
               (a2.flagsAt idV.toNat &&& (6 : UInt8)))
    have heq_def : a.internLevel (.imax u v) = rstep := rfl
    rw [heq_def]; dsimp only [rstep]
    rcases hr1 : a.internLevel u with ⟨a1, idU⟩
    rw [hr1] at ihU
    dsimp only at ihU ⊢
    by_cases hne1 : (idU == notFound32) = true
    · rw [if_pos hne1]
      exact ⟨ihU.1, ihU.2.1, ihU.2.2.1, fun h => (h rfl).elim⟩
    · rw [if_neg hne1]
      have hne1' : idU ≠ notFound32 := fun h => hne1 (beq_iff_eq.mpr h)
      obtain ⟨hlt1, hden1⟩ := ihU.2.2.2 hne1'
      have ihV := LevelArena.toLevel_internLevel_spec v a1 ihU.1 ihU.2.1
      rcases hr2 : a1.internLevel v with ⟨a2, idV⟩
      rw [hr2] at ihV
      dsimp only at ihV ⊢
      by_cases hne2 : (idV == notFound32) = true
      · rw [if_pos hne2]
        exact ⟨ihV.1, ihV.2.1, ihU.2.2.1.trans ihV.2.2.1, fun h => (h rfl).elim⟩
      · rw [if_neg hne2]
        have hne2' : idV ≠ notFound32 := fun h => hne2 (beq_iff_eq.mpr h)
        obtain ⟨hlt2, hden2⟩ := ihV.2.2.2 hne2'
        have hlt1_2 : idU.toNat < a2.tags.size := Nat.lt_of_lt_of_le hlt1 ihV.2.2.1.p_tags.1
        have hok := LevelArena.internRaw_wf ihV.1 ltagIMax idU idV
          (((a2.flagsAt idU.toNat ||| a2.flagsAt idV.toNat) &&& lflagHasParam) |||
           (a2.flagsAt idV.toNat &&& (6 : UInt8)))
          (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          (by intro h; simp [ltagIMax, ltagSucc] at h)
          (fun _ => ⟨by simpa using hlt1_2, by simpa using hlt2⟩)
        have hfok' : (a2.internRaw 0 ltagIMax idU idV
            (((a2.flagsAt idU.toNat ||| a2.flagsAt idV.toNat) &&& lflagHasParam) |||
             (a2.flagsAt idV.toNat &&& (6 : UInt8)))).1.FlagsOk := by
          apply LevelArena.internRaw_flags_ok ihV.1 ihV.2.1
          have hid : (UInt32.ofNat a2.tags.size).toNat = a2.tags.size :=
            u32_toNat_ofNat_lt (by have := ihV.1.bound; omega)
          have ht : (a2.tags.push ltagIMax).getD a2.tags.size ltagZero = ltagIMax := arena_getD_push_eq _ _ _
          have h0 : (a2.arg0.push idU).getD a2.tags.size 0 = idU := by
            rw [← ihV.1.sz_arg0]; exact arena_getD_push_eq _ _ _
          have h1 : (a2.arg1.push idV).getD a2.tags.size 0 = idV := by
            rw [← ihV.1.sz_arg1]; exact arena_getD_push_eq _ _ _
          let fl := ((a2.flagsAt idU.toNat ||| a2.flagsAt idV.toNat) &&& lflagHasParam) |||
            (a2.flagsAt idV.toNat &&& (6 : UInt8))
          let a' : LevelArena := ⟨a2.tags.push ltagIMax, a2.arg0.push idU, a2.arg1.push idV,
            a2.flags.push fl, a2.hc⟩
          have hext' : LevelArena.Ext a2 a' :=
            ⟨ArrayPrefix.push _ _, ArrayPrefix.push _ _, ArrayPrefix.push _ _, ArrayPrefix.push _ _⟩
          have hu_eq : a'.toLevel a2.tags.size idU = u := by
            rw [LevelArena.toLevel_eq_of_ext ihV.1 hext' _ _ hlt1_2,
                LevelArena.toLevel_eq_of_ext ihU.1 ihV.2.2.1 _ _ hlt1, hden1 _ hlt1_2]
          have hv_eq : a'.toLevel a2.tags.size idV = v := by
            rw [LevelArena.toLevel_eq_of_ext ihV.1 hext' _ _ hlt2, hden2 _ hlt2]
          have hl_eq : a'.toLevel (a2.tags.size + 1) (UInt32.ofNat a2.tags.size) = .imax u v := by
            unfold LevelArena.toLevel; dsimp only
            have hta : a'.tagAt (UInt32.ofNat a2.tags.size).toNat = ltagIMax := by rw [hid]; exact ht
            have ha0 : a'.arg0At (UInt32.ofNat a2.tags.size).toNat = idU := by rw [hid]; exact h0
            have ha1 : a'.arg1At (UInt32.ofNat a2.tags.size).toNat = idV := by rw [hid]; exact h1
            rw [hta, ha0, ha1]
            change Level.imax (a'.toLevel a2.tags.size idU) (a'.toLevel a2.tags.size idV) = Level.imax u v
            rw [hu_eq, hv_eq]
          have hdenU : a2.toLevel (idU.toNat + 1) (UInt32.ofNat idU.toNat) = u := by
            have : UInt32.ofNat idU.toNat = idU := UInt32.ofNat_toNat
            rw [this, LevelArena.toLevel_eq_of_ext ihU.1 ihV.2.2.1 _ _ hlt1]; exact hden1 _ (by omega)
          have hdenV : a2.toLevel (idV.toNat + 1) (UInt32.ofNat idV.toNat) = v := by
            have : UInt32.ofNat idV.toNat = idV := UInt32.ofNat_toNat
            rw [this]; exact hden2 _ (by omega)
          have hfu := ihV.2.1 idU.toNat hlt1_2
          have hfv := ihV.2.1 idV.toNat hlt2
          dsimp only at hfu hfv ⊢
          rw [hdenU] at hfu; rw [hdenV] at hfv
          rw [show LevelArena.toLevel (a2.tags.size + 1) _ _ = .imax u v from hl_eq]
          exact LevelArena.flags_imax_eq _ _ u v hfu.1 hfv.1 hfv.2.1 hfv.2.2
        refine ⟨hok.1, hfok', (ihU.2.2.1.trans ihV.2.2.1).trans (LevelArena.internRaw_ext _ _ _ _ _ _), ?_⟩
        intro hne3
        obtain ⟨_, hlt3, ht, h0, h1⟩ := hok.2 hne3
        simp only [Nat.sub_zero] at hlt3 ht h0 h1
        refine ⟨hlt3, ?_⟩
        intro fuel hf
        cases fuel with
        | zero => omega
        | succ f =>
          have harg := hok.1.acyc_bin _ hlt3 (Or.inr ht)
          rw [Nat.zero_add, h0, h1] at harg
          unfold LevelArena.toLevel; dsimp only
          rw [ht, h0, h1]
          change Level.imax ((a2.internRaw 0 ltagIMax idU idV _).1.toLevel f idU)
                            ((a2.internRaw 0 ltagIMax idU idV _).1.toLevel f idV) = Level.imax u v
          have hext3 := LevelArena.internRaw_ext a2 0 ltagIMax idU idV
            (((a2.flagsAt idU.toNat ||| a2.flagsAt idV.toNat) &&& lflagHasParam) |||
             (a2.flagsAt idV.toNat &&& (6 : UInt8)))
          rw [LevelArena.toLevel_eq_of_ext ihV.1 hext3 f idU hlt1_2,
              LevelArena.toLevel_eq_of_ext ihV.1 hext3 f idV hlt2,
              LevelArena.toLevel_eq_of_ext ihU.1 ihV.2.2.1 f idU hlt1,
              hden1 f (by omega), hden2 f (by omega)]

/-! ### `DualArena` Exact Erasure & Phase-B Overlay Isolation -/

/-- Exact erasure bridge: decoding an `ArenaExprId` to `HExpr` and erasing matches `toExpr`. -/
theorem DualArena.toHExpr_toExpr {md : Mode} (lvlFuel : Nat) :
    ∀ (fuel : Nat) (d : DualArena md) (e : ArenaExprId),
      (d.toHExpr lvlFuel fuel e).toExpr = d.toExpr lvlFuel fuel e
  | 0, _, _ => by simp [DualArena.toHExpr, DualArena.toExpr, HExpr.mkSort, HExpr.toExpr]
  | fuel + 1, d, e => by
    unfold DualArena.toHExpr DualArena.toExpr
    dsimp only
    have ih := DualArena.toHExpr_toExpr lvlFuel fuel d
    by_cases h0 : (d.exprTag e == etagBVar) = true
    · simp only [h0, ↓reduceIte, HExpr.mkBVar, HExpr.toExpr]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (d.exprTag e == etagFVar) = true
      · simp only [h1, ↓reduceIte, HExpr.mkFVar, HExpr.toExpr, ih]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (d.exprTag e == etagSort) = true
        · simp only [h2, ↓reduceIte, HExpr.mkSort, HExpr.toExpr]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : (d.exprTag e == etagConst) = true
          · simp only [h3, ↓reduceIte, HExpr.mkConst, HExpr.toExpr]
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]
            by_cases h4 : (d.exprTag e == etagApp) = true
            · simp only [h4, ↓reduceIte, HExpr.mkApp, HExpr.toExpr, ih]
            · simp only [h4, Bool.false_eq_true, ↓reduceIte]
              by_cases h5 : (d.exprTag e == etagLam) = true
              · simp only [h5, ↓reduceIte, HExpr.mkLam, HExpr.toExpr, ih]
              · simp only [h5, Bool.false_eq_true, ↓reduceIte]
                by_cases h6 : (d.exprTag e == etagForallE) = true
                · simp only [h6, ↓reduceIte, HExpr.mkForallE, HExpr.toExpr, ih]
                · simp only [h6, Bool.false_eq_true, ↓reduceIte]
                  by_cases h7 : (d.exprTag e == etagLetE) = true
                  · simp only [h7, ↓reduceIte, HExpr.mkLetE, HExpr.toExpr, ih]
                  · simp only [h7, Bool.false_eq_true, ↓reduceIte]
                    by_cases h8 : (d.exprTag e == etagNatLit) = true
                    · simp only [h8, ↓reduceIte, HExpr.mkLit, HExpr.toExpr]
                    · simp only [h8, Bool.false_eq_true, ↓reduceIte]
                      by_cases h9 : (d.exprTag e == etagStrLit) = true
                      · simp only [h9, ↓reduceIte, HExpr.mkLit, HExpr.toExpr]
                      · simp only [h9, Bool.false_eq_true, ↓reduceIte]
                        by_cases h10 : (d.exprTag e == etagProj) = true
                        · simp only [h10, ↓reduceIte, HExpr.mkProj, HExpr.toExpr, ih]
                        · simp only [h10, Bool.false_eq_true, ↓reduceIte, HExpr.mkSort, HExpr.toExpr]

/-- Append-only extension relation on `ExprArena md`. -/
structure ExprArena.Ext {md : Mode} (a b : ExprArena md) : Prop where
  p_tags      : ArrayPrefix a.tags b.tags
  p_arg0      : ArrayPrefix a.arg0 b.arg0
  p_arg1      : ArrayPrefix a.arg1 b.arg1
  p_metaLo    : ArrayPrefix a.metaLo b.metaLo
  p_metaHi    : ArrayPrefix a.metaHi b.metaHi
  p_lvlSlices : ArrayPrefix a.lvlSlices b.lvlSlices
  p_extra0    : ArrayPrefix a.extra0 b.extra0
  p_extra1    : ArrayPrefix a.extra1 b.extra1
  p_natPool   : ArrayPrefix a.natPool b.natPool
  p_strOff    : ArrayPrefix a.strOff b.strOff
  p_strBytes  : ArrayPrefix a.strBytes b.strBytes
  p_strLits   : ArrayPrefix a.strLits b.strLits
  p_keys      : ArrayPrefix a.keys b.keys
  p_bmetas    : ArrayPrefix a.bmetas b.bmetas
  p_lmetas    : ArrayPrefix a.lmetas b.lmetas

/-- Phase-B thread-local overlay extension: read-only base is identical; local overlay only grows. -/
structure DualArena.Ext {md : Mode} (d₁ d₂ : DualArena md) : Prop where
  eq_envLevels : d₂.envLevels = d₁.envLevels
  eq_envExprs  : d₂.envExprs = d₁.envExprs
  eq_lvlBase   : d₂.lvlBase32 = d₁.lvlBase32
  eq_exprBase  : d₂.exprBase32 = d₁.exprBase32
  ext_locLvls  : LevelArena.Ext d₁.locLevels d₂.locLevels
  ext_locExprs : ExprArena.Ext d₁.locExprs d₂.locExprs

/-- Dual-region structural well-formedness & acyclicity invariant for `DualArena.toLevel`. -/
structure DualArena.LvlWf {md : Mode} (d : DualArena md) : Prop where
  base_eq : d.lvlBase32.toNat = d.envLevels.tags.size
  env_wf  : d.envLevels.Wf 0
  loc_wf  : d.locLevels.Wf d.lvlBase32.toNat

theorem DualArena.lvlWf_ofEmpty {md : Mode} (capHint : Nat) :
    (DualArena.ofEmpty (md := md) capHint).LvlWf := by
  have he : (LevelArena.empty 16).Wf 0 := LevelArena.wf_empty 16
  have hsz : (LevelArena.empty 16).tags.size = 1 := rfl
  have hfit : LevelArena.fitsU31Idx (LevelArena.empty 16).size = true := by
    change Nat.blt (LevelArena.empty 16).tags.size 0x80000000 = true
    rw [hsz]; decide
  refine ⟨?_, he, ?_⟩
  · change (if LevelArena.fitsU31Idx (LevelArena.empty 16).size then
      UInt32.ofNat (LevelArena.empty 16).size else notFound32).toNat = (LevelArena.empty 16).tags.size
    rw [if_pos hfit]
    change (UInt32.ofNat (LevelArena.empty 16).tags.size).toNat = (LevelArena.empty 16).tags.size
    rw [hsz]; decide
  · change (LevelArena.emptyLocal 32).Wf
      (if LevelArena.fitsU31Idx (LevelArena.empty 16).size then
        UInt32.ofNat (LevelArena.empty 16).size else notFound32).toNat
    rw [if_pos hfit]
    change (LevelArena.emptyLocal 32).Wf (UInt32.ofNat (LevelArena.empty 16).tags.size).toNat
    rw [hsz]
    exact LevelArena.wf_emptyLocal 32 1 (by decide)

theorem DualArena.toLevel_eq_of_ext {md : Mode} {d₁ d₂ : DualArena md}
    (hwf : d₁.LvlWf) (hext : DualArena.Ext d₁ d₂) :
    ∀ (fuel : Nat) (u : ArenaLevelId),
      u.toNat < d₁.lvlBase32.toNat + d₁.locLevels.tags.size →
      d₂.toLevel fuel u = d₁.toLevel fuel u
  | 0, _, _ => rfl
  | fuel + 1, u, hlt => by
    have htag : d₂.lvlTag u = d₁.lvlTag u := by
      unfold DualArena.lvlTag
      rw [hext.eq_envLevels, hext.eq_lvlBase]
      by_cases hb : arenaU32Lt u d₁.lvlBase32 = true
      · rw [if_pos hb, if_pos hb]
      · rw [if_neg hb, if_neg hb]
        have hle : d₁.lvlBase32.toNat ≤ u.toNat := nat_ge_of_blt_false hb
        have hsub : (u - d₁.lvlBase32).toNat = u.toNat - d₁.lvlBase32.toNat :=
          u32_toNat_sub_of_le' u d₁.lvlBase32 hle
        exact hext.ext_locLvls.p_tags.getD_eq (by omega) ltagZero
    have h0 : d₂.lvlArg0 u = d₁.lvlArg0 u := by
      unfold DualArena.lvlArg0
      rw [hext.eq_envLevels, hext.eq_lvlBase]
      by_cases hb : arenaU32Lt u d₁.lvlBase32 = true
      · rw [if_pos hb, if_pos hb]
      · rw [if_neg hb, if_neg hb]
        have hle : d₁.lvlBase32.toNat ≤ u.toNat := nat_ge_of_blt_false hb
        have hsub : (u - d₁.lvlBase32).toNat = u.toNat - d₁.lvlBase32.toNat :=
          u32_toNat_sub_of_le' u d₁.lvlBase32 hle
        exact hext.ext_locLvls.p_arg0.getD_eq (by rw [hwf.loc_wf.sz_arg0]; omega) 0
    have h1 : d₂.lvlArg1 u = d₁.lvlArg1 u := by
      unfold DualArena.lvlArg1
      rw [hext.eq_envLevels, hext.eq_lvlBase]
      by_cases hb : arenaU32Lt u d₁.lvlBase32 = true
      · rw [if_pos hb, if_pos hb]
      · rw [if_neg hb, if_neg hb]
        have hle : d₁.lvlBase32.toNat ≤ u.toNat := nat_ge_of_blt_false hb
        have hsub : (u - d₁.lvlBase32).toNat = u.toNat - d₁.lvlBase32.toNat :=
          u32_toNat_sub_of_le' u d₁.lvlBase32 hle
        exact hext.ext_locLvls.p_arg1.getD_eq (by rw [hwf.loc_wf.sz_arg1]; omega) 0
    have hacyc_s : d₁.lvlTag u = ltagSucc → (d₁.lvlArg0 u).toNat < u.toNat := by
      intro hs
      unfold DualArena.lvlTag at hs; unfold DualArena.lvlArg0
      by_cases hlt_b : arenaU32Lt u d₁.lvlBase32 = true
      · rw [if_pos hlt_b] at hs ⊢
        have hlt_n : u.toNat < d₁.lvlBase32.toNat := nat_lt_of_blt hlt_b
        have := hwf.env_wf.acyc_succ u.toNat (hwf.base_eq ▸ hlt_n) hs; omega
      · rw [if_neg hlt_b] at hs ⊢
        have hle : d₁.lvlBase32.toNat ≤ u.toNat := nat_ge_of_blt_false hlt_b
        have hsub : (u - d₁.lvlBase32).toNat = u.toNat - d₁.lvlBase32.toNat :=
          u32_toNat_sub_of_le' u d₁.lvlBase32 hle
        have := hwf.loc_wf.acyc_succ _ (by omega) hs; omega
    have hacyc_b : (d₁.lvlTag u = ltagMax ∨ d₁.lvlTag u = ltagIMax) →
        (d₁.lvlArg0 u).toNat < u.toNat ∧ (d₁.lvlArg1 u).toNat < u.toNat := by
      intro hb
      unfold DualArena.lvlTag at hb; unfold DualArena.lvlArg0 DualArena.lvlArg1
      by_cases hlt_b : arenaU32Lt u d₁.lvlBase32 = true
      · rw [if_pos hlt_b] at hb
        have hlt_n : u.toNat < d₁.lvlBase32.toNat := nat_lt_of_blt hlt_b
        have h := hwf.env_wf.acyc_bin u.toNat (hwf.base_eq ▸ hlt_n) hb
        exact ⟨by rw [if_pos hlt_b]; omega, by rw [if_pos hlt_b]; omega⟩
      · rw [if_neg hlt_b] at hb
        have hle : d₁.lvlBase32.toNat ≤ u.toNat := nat_ge_of_blt_false hlt_b
        have hsub : (u - d₁.lvlBase32).toNat = u.toNat - d₁.lvlBase32.toNat :=
          u32_toNat_sub_of_le' u d₁.lvlBase32 hle
        have h := hwf.loc_wf.acyc_bin _ (by omega) hb
        exact ⟨by rw [if_neg hlt_b]; omega, by rw [if_neg hlt_b]; omega⟩
    unfold DualArena.toLevel
    dsimp only
    rw [htag, h0, h1]
    by_cases hz : (d₁.lvlTag u == ltagZero) = true
    · rw [if_pos hz, if_pos hz]
    · rw [if_neg hz, if_neg hz]
      by_cases hs : (d₁.lvlTag u == ltagSucc) = true
      · rw [if_pos hs, if_pos hs]
        have ha := hacyc_s (beq_iff_eq.mp hs)
        rw [DualArena.toLevel_eq_of_ext hwf hext fuel _ (by omega)]
      · rw [if_neg hs, if_neg hs]
        by_cases hm : (d₁.lvlTag u == ltagMax) = true
        · rw [if_pos hm, if_pos hm]
          have ha := hacyc_b (Or.inl (beq_iff_eq.mp hm))
          rw [DualArena.toLevel_eq_of_ext hwf hext fuel _ (by omega),
              DualArena.toLevel_eq_of_ext hwf hext fuel _ (by omega)]
        · rw [if_neg hm, if_neg hm]
          by_cases hi : (d₁.lvlTag u == ltagIMax) = true
          · rw [if_pos hi, if_pos hi]
            have ha := hacyc_b (Or.inr (beq_iff_eq.mp hi))
            rw [DualArena.toLevel_eq_of_ext hwf hext fuel _ (by omega),
                DualArena.toLevel_eq_of_ext hwf hext fuel _ (by omega)]
          · rw [if_neg hi, if_neg hi]

theorem DualArena.toLevel_ofEmpty_zero {md : Mode} (fuel capHint : Nat) :
    (DualArena.ofEmpty (md := md) capHint).toLevel (fuel + 1) 0 = .zero := by
  have htag : (DualArena.ofEmpty (md := md) capHint).lvlTag 0 = ltagZero := by
    unfold DualArena.lvlTag DualArena.ofEmpty DualArena.ofEnv
    have hbase : (if LevelArena.fitsU31Idx (LevelArena.empty 16).size then
        UInt32.ofNat (LevelArena.empty 16).size else notFound32) = (1 : UInt32) := by decide
    rw [hbase]
    have hlt : arenaU32Lt 0 1 = true := by decide
    rw [if_pos hlt]
    rfl
  unfold DualArena.toLevel
  rw [htag]
  rfl

/-! ### `DualArena.resetLocal`, `internHExprDirect`, and `hInstRALClosed` Proofs -/

theorem DualArena.resetLocal_envLevels {md : Mode} (d : DualArena md) (locCap : Nat := 128) :
    (d.resetLocal locCap).envLevels = d.envLevels := rfl

theorem DualArena.resetLocal_envExprs {md : Mode} (d : DualArena md) (locCap : Nat := 128) :
    (d.resetLocal locCap).envExprs = d.envExprs := rfl

theorem DualArena.resetLocal_lvlBase32 {md : Mode} (d : DualArena md) (locCap : Nat := 128) :
    (d.resetLocal locCap).lvlBase32 = d.lvlBase32 := rfl

theorem DualArena.resetLocal_exprBase32 {md : Mode} (d : DualArena md) (locCap : Nat := 128) :
    (d.resetLocal locCap).exprBase32 = d.exprBase32 := rfl

theorem DualArena.resetLocal_locLevels_size {md : Mode} (d : DualArena md) (locCap : Nat := 128) :
    (d.resetLocal locCap).locLevels.size = 0 := by
  simp [DualArena.resetLocal, LevelArena.size, LevelArena.emptyLocal]

theorem DualArena.resetLocal_locExprs_size {md : Mode} (d : DualArena md) (locCap : Nat := 128) :
    (d.resetLocal locCap).locExprs.size = 0 := by
  simp [DualArena.resetLocal, ExprArena.size, ExprArena.empty]

theorem DualArena.resetLocal_idem {md : Mode} (d : DualArena md) (locCap : Nat := 128) :
    (d.resetLocal locCap).resetLocal locCap = d.resetLocal locCap := rfl

theorem DualArena.resetLocal_lvlWf {md : Mode} {d : DualArena md}
    (hwf : d.LvlWf) (locCap : Nat := 128) :
    (d.resetLocal locCap).LvlWf := by
  have hle : d.lvlBase32.toNat ≤ 0x80000000 := by
    have := hwf.loc_wf.bound; omega
  refine ⟨hwf.base_eq, hwf.env_wf, ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ArenaMap64.allSat_empty _ _⟩⟩
  · change d.lvlBase32.toNat + 0 ≤ 0x80000000; omega
  · intro i hi; simp [DualArena.resetLocal, LevelArena.emptyLocal] at hi
  · intro i hi; simp [DualArena.resetLocal, LevelArena.emptyLocal] at hi
  · intro i hi; simp [DualArena.resetLocal, LevelArena.emptyLocal] at hi

theorem DualArena.toLevel_resetLocal_base {md : Mode} {d : DualArena md}
    (hwf : d.LvlWf) (locCap : Nat := 128) :
    ∀ (fuel : Nat) (u : ArenaLevelId),
      u.toNat < d.lvlBase32.toNat →
      (d.resetLocal locCap).toLevel fuel u = d.toLevel fuel u
  | 0, _, _ => rfl
  | fuel + 1, u, hlt => by
    have hblt : arenaU32Lt u d.lvlBase32 = true := Nat.ble_eq_true_of_le (by omega)
    have htag : (d.resetLocal locCap).lvlTag u = d.lvlTag u := by
      simp [DualArena.lvlTag, DualArena.resetLocal, hblt]
    have h0 : (d.resetLocal locCap).lvlArg0 u = d.lvlArg0 u := by
      simp [DualArena.lvlArg0, DualArena.resetLocal, hblt]
    have h1 : (d.resetLocal locCap).lvlArg1 u = d.lvlArg1 u := by
      simp [DualArena.lvlArg1, DualArena.resetLocal, hblt]
    have hlt_env : u.toNat < d.envLevels.tags.size := hwf.base_eq ▸ hlt
    unfold DualArena.toLevel
    dsimp only
    rw [htag, h0, h1]
    by_cases hz : (d.lvlTag u == ltagZero) = true
    · rw [if_pos hz, if_pos hz]
    · rw [if_neg hz, if_neg hz]
      by_cases hs : (d.lvlTag u == ltagSucc) = true
      · rw [if_pos hs, if_pos hs]
        have hs' : d.envLevels.tagAt u.toNat = ltagSucc := by
          have := beq_iff_eq.mp hs; simpa [DualArena.lvlTag, hblt] using this
        have ha := hwf.env_wf.acyc_succ u.toNat hlt_env hs'
        have ha' : (d.lvlArg0 u).toNat < d.lvlBase32.toNat := by
          simp only [DualArena.lvlArg0, hblt, ↓reduceIte]; omega
        rw [DualArena.toLevel_resetLocal_base hwf locCap fuel _ ha']
      · rw [if_neg hs, if_neg hs]
        by_cases hm : (d.lvlTag u == ltagMax) = true
        · rw [if_pos hm, if_pos hm]
          have hm' : d.envLevels.tagAt u.toNat = ltagMax := by
            have := beq_iff_eq.mp hm; simpa [DualArena.lvlTag, hblt] using this
          have ha := hwf.env_wf.acyc_bin u.toNat hlt_env (Or.inl hm')
          have ha0 : (d.lvlArg0 u).toNat < d.lvlBase32.toNat := by
            simp only [DualArena.lvlArg0, hblt, ↓reduceIte]; omega
          have ha1 : (d.lvlArg1 u).toNat < d.lvlBase32.toNat := by
            simp only [DualArena.lvlArg1, hblt, ↓reduceIte]; omega
          rw [DualArena.toLevel_resetLocal_base hwf locCap fuel _ ha0,
              DualArena.toLevel_resetLocal_base hwf locCap fuel _ ha1]
        · rw [if_neg hm, if_neg hm]
          by_cases hi : (d.lvlTag u == ltagIMax) = true
          · rw [if_pos hi, if_pos hi]
            have hi' : d.envLevels.tagAt u.toNat = ltagIMax := by
              have := beq_iff_eq.mp hi; simpa [DualArena.lvlTag, hblt] using this
            have ha := hwf.env_wf.acyc_bin u.toNat hlt_env (Or.inr hi')
            have ha0 : (d.lvlArg0 u).toNat < d.lvlBase32.toNat := by
              simp only [DualArena.lvlArg0, hblt, ↓reduceIte]; omega
            have ha1 : (d.lvlArg1 u).toNat < d.lvlBase32.toNat := by
              simp only [DualArena.lvlArg1, hblt, ↓reduceIte]; omega
            rw [DualArena.toLevel_resetLocal_base hwf locCap fuel _ ha0,
                DualArena.toLevel_resetLocal_base hwf locCap fuel _ ha1]
          · rw [if_neg hi, if_neg hi]

/-- Direct `HExpr` interning produces the exact same `DualArena` state and ID as
erasing to `Expr` and calling `DualArena.internExpr`. -/
theorem DualArena.internHExprDirect_eq_internExpr {md : Mode} :
    ∀ (e : HExpr md) (d : DualArena md),
      d.internHExprDirect e = d.internExpr e.toExpr
  | .bvar _ _ i, _ => rfl
  | .fvar _ _ idx ty, d => by
    simp only [DualArena.internHExprDirect, DualArena.internExpr, HExpr.toExpr,
      DualArena.internHExprDirect_eq_internExpr ty d]
  | .sort _ _ _, _ => rfl
  | .const _ _ _ _, _ => rfl
  | .app _ _ f a, d => by
    simp only [DualArena.internHExprDirect, DualArena.internExpr, HExpr.toExpr,
      DualArena.internHExprDirect_eq_internExpr f d]
    cases d.internExpr f.toExpr with
    | mk d1 idF =>
      by_cases h : (idF == notFound32) = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte,
          DualArena.internHExprDirect_eq_internExpr a d1]
  | .lam _ _ ty b bm, d => by
    simp only [DualArena.internHExprDirect, DualArena.internExpr, HExpr.toExpr,
      DualArena.internHExprDirect_eq_internExpr ty d]
    cases d.internExpr ty.toExpr with
    | mk d1 idTy =>
      by_cases h : (idTy == notFound32) = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte,
          DualArena.internHExprDirect_eq_internExpr b d1]
  | .forallE _ _ ty b bm, d => by
    simp only [DualArena.internHExprDirect, DualArena.internExpr, HExpr.toExpr,
      DualArena.internHExprDirect_eq_internExpr ty d]
    cases d.internExpr ty.toExpr with
    | mk d1 idTy =>
      by_cases h : (idTy == notFound32) = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte,
          DualArena.internHExprDirect_eq_internExpr b d1]
  | .letE _ _ ty v b lm, d => by
    simp only [DualArena.internHExprDirect, DualArena.internExpr, HExpr.toExpr,
      DualArena.internHExprDirect_eq_internExpr ty d]
    cases d.internExpr ty.toExpr with
    | mk d1 idTy =>
      by_cases h1 : (idTy == notFound32) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte,
          DualArena.internHExprDirect_eq_internExpr v d1]
        cases d1.internExpr v.toExpr with
        | mk d2 idV =>
          by_cases h2 : (idV == notFound32) = true
          · simp [h2]
          · simp only [h2, Bool.false_eq_true, ↓reduceIte,
              DualArena.internHExprDirect_eq_internExpr b d2]
  | .lit _ _ (.natVal _), _ => rfl
  | .lit _ _ (.strVal _), _ => rfl
  | .proj _ _ s i sub, d => by
    simp only [DualArena.internHExprDirect, DualArena.internExpr, HExpr.toExpr,
      DualArena.internHExprDirect_eq_internExpr sub d]

/-- Exact equivalence and well-formedness for `hInstRALClosedGo` against `Expr.instantiateList`. -/
theorem hInstRALClosedGo_spec {md : Mode} {vs : SubstRAL (HExpr md)}
    (hwf : vs.Wf) (hvsWf : ∀ v ∈ vs.toList, v.Wf)
    (hvsCl : ∀ v ∈ vs.toList, v.toExpr.bvarBound = 0) :
    ∀ (d : Nat) {e : Expr md} {h : HExpr md}, h.Wf → h.toExpr = e →
      (hInstRALClosedGo vs d h).Wf ∧
      (hInstRALClosedGo vs d h).toExpr = e.instantiateList (vs.toList.map HExpr.toExpr) d
  | d, _, h, hh, hto => by
    subst hto
    unfold hInstRALClosedGo hBVarBoundLe
    by_cases hle : Nat.ble (HExpr.bvarBound h) d = true
    · rw [if_pos hle]
      have hbb : h.toExpr.bvarBound ≤ d := by
        rw [← hh.bvarBound_eq]; exact Nat.le_of_ble_eq_true hle
      exact ⟨hh, (Expr.instantiateList_of_bvarBound_le h.toExpr _ d hbb).symm⟩
    · rw [if_neg hle]
      have hgt : d < h.toExpr.bvarBound := by
        have : ¬ (h.bvarBound ≤ d) := fun hle' => hle (Nat.ble_eq_true_of_le hle')
        rw [hh.bvarBound_eq] at this; omega
      cases h with
      | bvar _ _ i =>
        dsimp only [HExpr.toExpr, Expr.bvarBound] at hgt ⊢
        have hl : vs.data.lookup? (i - d) = vs.toList[i - d]? := hwf.lookup?_eq_getElem? (i - d)
        have hmapLen : (vs.toList.map HExpr.toExpr).length = vs.len := by
          simp [hwf.length_eq]
        rw [Expr.instantiateList, if_neg (by omega), hl]
        cases hopt : vs.toList[i - d]? with
        | some r =>
          have hlt : i - d < vs.toList.length := by
            cases Nat.lt_or_ge (i - d) vs.toList.length with
            | inl h => exact h
            | inr hge =>
              rw [List.getElem?_eq_none hge] at hopt
              exact nomatch hopt
          have hltM : i - d < (vs.toList.map HExpr.toExpr).length := by simpa using hlt
          rw [dif_pos hltM]
          have heqGet : vs.toList[i - d] = r := Option.some.inj (by rwa [List.getElem?_eq_getElem hlt] at hopt)
          have hmem : r ∈ vs.toList := heqGet ▸ List.getElem_mem hlt
          have hgetM : (vs.toList.map HExpr.toExpr)[i - d] = r.toExpr := by simp [heqGet]
          rw [hgetM]
          have hbbR : r.toExpr.bvarBound ≤ d := by rw [hvsCl r hmem]; omega
          exact ⟨hvsWf r hmem,
            (Expr.instantiateList_of_bvarBound_le r.toExpr ((vs.toList.map HExpr.toExpr).take (i - d)) d hbbR).symm⟩
        | none =>
          have hge : vs.toList.length ≤ i - d := by
            cases Nat.lt_or_ge (i - d) vs.toList.length with
            | inl hlt =>
              rw [List.getElem?_eq_getElem hlt] at hopt
              exact nomatch hopt
            | inr h => exact h
          have hgeM : ¬ (i - d < (vs.toList.map HExpr.toExpr).length) := by simp; omega
          rw [dif_neg hgeM]
          refine ⟨.bvar _, ?_⟩
          simp only [HExpr.toExpr_mkBVar, hmapLen, hwf.length_eq]
          congr 1; omega
      | fvar _ _ _ _ => dsimp only; exact ⟨hh, by rw [Expr.instantiateList.eq_def]; rfl⟩
      | sort _ _ _ => dsimp only; exact ⟨hh, by rw [Expr.instantiateList.eq_def]; rfl⟩
      | const _ _ _ _ => dsimp only; exact ⟨hh, by rw [Expr.instantiateList.eq_def]; rfl⟩
      | lit _ _ _ => dsimp only; exact ⟨hh, by rw [Expr.instantiateList.eq_def]; rfl⟩
      | app _ _ f a =>
        obtain ⟨hf, ha⟩ := hh.inv_app
        obtain ⟨hfw, hft⟩ := hInstRALClosedGo_spec hwf hvsWf hvsCl d hf rfl
        obtain ⟨haw, hat⟩ := hInstRALClosedGo_spec hwf hvsWf hvsCl d ha rfl
        exact ⟨.app hfw haw, by simp [HExpr.toExpr, Expr.instantiateList, hft, hat]⟩
      | lam _ _ ty b bm =>
        obtain ⟨hty, hb⟩ := hh.inv_lam
        obtain ⟨htw, htt⟩ := hInstRALClosedGo_spec hwf hvsWf hvsCl d hty rfl
        obtain ⟨hbw, hbt⟩ := hInstRALClosedGo_spec hwf hvsWf hvsCl (d + 1) hb rfl
        exact ⟨.lam bm htw hbw, by simp [HExpr.toExpr, Expr.instantiateList, htt, hbt]⟩
      | forallE _ _ ty b bm =>
        obtain ⟨hty, hb⟩ := hh.inv_forallE
        obtain ⟨htw, htt⟩ := hInstRALClosedGo_spec hwf hvsWf hvsCl d hty rfl
        obtain ⟨hbw, hbt⟩ := hInstRALClosedGo_spec hwf hvsWf hvsCl (d + 1) hb rfl
        exact ⟨.forallE bm htw hbw, by simp [HExpr.toExpr, Expr.instantiateList, htt, hbt]⟩
      | letE _ _ ty v b lm =>
        obtain ⟨hty, hv, hb⟩ := hh.inv_letE
        obtain ⟨htw, htt⟩ := hInstRALClosedGo_spec hwf hvsWf hvsCl d hty rfl
        obtain ⟨hvw, hvt⟩ := hInstRALClosedGo_spec hwf hvsWf hvsCl d hv rfl
        obtain ⟨hbw, hbt⟩ := hInstRALClosedGo_spec hwf hvsWf hvsCl (d + 1) hb rfl
        exact ⟨.letE lm htw hvw hbw,
          by simp [HExpr.toExpr, Expr.instantiateList, htt, hvt, hbt]⟩
      | proj _ _ s i sub =>
        obtain ⟨hsw, hst⟩ := hInstRALClosedGo_spec hwf hvsWf hvsCl d hh.inv_proj rfl
        exact ⟨.proj s i hsw, by simp [HExpr.toExpr, Expr.instantiateList, hst]⟩

theorem hInstRALClosedGo0_spec {md : Mode} {vs : SubstRAL (HExpr md)}
    (hwf : vs.Wf) (hvsWf : ∀ v ∈ vs.toList, v.Wf)
    (hvsCl : ∀ v ∈ vs.toList, v.toExpr.bvarBound = 0) :
    ∀ {e : Expr md} {h : HExpr md}, h.Wf → h.toExpr = e →
      (hInstRALClosedGo0 vs h).Wf ∧
      (hInstRALClosedGo0 vs h).toExpr = e.instantiateList (vs.toList.map HExpr.toExpr) 0
  | _, h, hh, hto => by
    subst hto
    unfold hInstRALClosedGo0 hBVarBoundZero
    by_cases hz : Nat.beq (HExpr.bvarBound h) 0 = true
    · rw [if_pos hz]
      have hbb : h.toExpr.bvarBound ≤ 0 := by
        rw [← hh.bvarBound_eq, Nat.eq_of_beq_eq_true hz]; exact Nat.le_refl 0
      exact ⟨hh, (Expr.instantiateList_of_bvarBound_le h.toExpr _ 0 hbb).symm⟩
    · rw [if_neg hz]
      cases h with
      | bvar _ _ i =>
        dsimp only [HExpr.toExpr]
        have hl : vs.data.lookup? i = vs.toList[i]? := hwf.lookup?_eq_getElem? i
        have hmapLen : (vs.toList.map HExpr.toExpr).length = vs.len := by simp [hwf.length_eq]
        rw [Expr.instantiateList, if_neg (Nat.not_lt_zero i), hl]
        simp only [Nat.sub_zero]
        cases hopt : vs.toList[i]? with
        | some r =>
          have hlt : i < vs.toList.length := by
            cases Nat.lt_or_ge i vs.toList.length with
            | inl h => exact h
            | inr hge =>
              rw [List.getElem?_eq_none hge] at hopt
              exact nomatch hopt
          have hltM : i < (vs.toList.map HExpr.toExpr).length := by simpa using hlt
          rw [dif_pos hltM]
          have heqGet : vs.toList[i] = r := Option.some.inj (by rwa [List.getElem?_eq_getElem hlt] at hopt)
          have hmem : r ∈ vs.toList := heqGet ▸ List.getElem_mem hlt
          have hgetM : (vs.toList.map HExpr.toExpr)[i] = r.toExpr := by simp [heqGet]
          rw [hgetM]
          have hbbR : r.toExpr.bvarBound ≤ 0 := by rw [hvsCl r hmem]; exact Nat.le_refl 0
          exact ⟨hvsWf r hmem,
            (Expr.instantiateList_of_bvarBound_le r.toExpr ((vs.toList.map HExpr.toExpr).take i) 0 hbbR).symm⟩
        | none =>
          have hge : vs.toList.length ≤ i := by
            cases Nat.lt_or_ge i vs.toList.length with
            | inl hlt =>
              rw [List.getElem?_eq_getElem hlt] at hopt
              exact nomatch hopt
            | inr h => exact h
          have hgeM : ¬ (i < (vs.toList.map HExpr.toExpr).length) := by simp; omega
          rw [dif_neg hgeM]
          exact ⟨.bvar _, by simp [HExpr.toExpr_mkBVar, hmapLen, hwf.length_eq]⟩
      | fvar _ _ _ _ => dsimp only; exact ⟨hh, by rw [Expr.instantiateList.eq_def]; rfl⟩
      | sort _ _ _ => dsimp only; exact ⟨hh, by rw [Expr.instantiateList.eq_def]; rfl⟩
      | const _ _ _ _ => dsimp only; exact ⟨hh, by rw [Expr.instantiateList.eq_def]; rfl⟩
      | lit _ _ _ => dsimp only; exact ⟨hh, by rw [Expr.instantiateList.eq_def]; rfl⟩
      | app _ _ f a =>
        obtain ⟨hf, ha⟩ := hh.inv_app
        obtain ⟨hfw, hft⟩ := hInstRALClosedGo0_spec hwf hvsWf hvsCl hf rfl
        obtain ⟨haw, hat⟩ := hInstRALClosedGo0_spec hwf hvsWf hvsCl ha rfl
        exact ⟨.app hfw haw, by simp [HExpr.toExpr, Expr.instantiateList, hft, hat]⟩
      | lam _ _ ty b bm =>
        obtain ⟨hty, hb⟩ := hh.inv_lam
        obtain ⟨htw, htt⟩ := hInstRALClosedGo0_spec hwf hvsWf hvsCl hty rfl
        obtain ⟨hbw, hbt⟩ := hInstRALClosedGo_spec hwf hvsWf hvsCl 1 hb rfl
        exact ⟨.lam bm htw hbw, by simp [HExpr.toExpr, Expr.instantiateList, htt, hbt]⟩
      | forallE _ _ ty b bm =>
        obtain ⟨hty, hb⟩ := hh.inv_forallE
        obtain ⟨htw, htt⟩ := hInstRALClosedGo0_spec hwf hvsWf hvsCl hty rfl
        obtain ⟨hbw, hbt⟩ := hInstRALClosedGo_spec hwf hvsWf hvsCl 1 hb rfl
        exact ⟨.forallE bm htw hbw, by simp [HExpr.toExpr, Expr.instantiateList, htt, hbt]⟩
      | letE _ _ ty v b lm =>
        obtain ⟨hty, hv, hb⟩ := hh.inv_letE
        obtain ⟨htw, htt⟩ := hInstRALClosedGo0_spec hwf hvsWf hvsCl hty rfl
        obtain ⟨hvw, hvt⟩ := hInstRALClosedGo0_spec hwf hvsWf hvsCl hv rfl
        obtain ⟨hbw, hbt⟩ := hInstRALClosedGo_spec hwf hvsWf hvsCl 1 hb rfl
        exact ⟨.letE lm htw hvw hbw,
          by simp [HExpr.toExpr, Expr.instantiateList, htt, hvt, hbt]⟩
      | proj _ _ s i sub =>
        obtain ⟨hsw, hst⟩ := hInstRALClosedGo0_spec hwf hvsWf hvsCl hh.inv_proj rfl
        exact ⟨.proj s i hsw, by simp [HExpr.toExpr, Expr.instantiateList, hst]⟩

theorem hInstRALClosed_spec {md : Mode} {vs : SubstRAL (HExpr md)}
    (hwf : vs.Wf) (hvsWf : ∀ v ∈ vs.toList, v.Wf)
    (hvsCl : ∀ v ∈ vs.toList, v.toExpr.bvarBound = 0)
    (d : Nat) {e : Expr md} {h : HExpr md} (hh : h.Wf) (hto : h.toExpr = e) :
    (hInstRALClosed h vs d).Wf ∧
    (hInstRALClosed h vs d).toExpr = e.instantiateList (vs.toList.map HExpr.toExpr) d := by
  subst hto
  unfold hInstRALClosed hBVarBoundZero hBVarBoundLe
  by_cases hem : Nat.beq vs.len 0 = true
  · rw [if_pos hem]
    have hnil : vs.toList = [] := List.eq_nil_of_length_eq_zero (hwf.length_eq.trans (Nat.eq_of_beq_eq_true hem))
    rw [hnil]; simp [Expr.instantiateList_nil]; exact hh
  · rw [if_neg hem]
    cases d with
    | zero =>
      by_cases hz : Nat.beq (HExpr.bvarBound h) 0 = true
      · rw [if_pos hz]
        have hbb : h.toExpr.bvarBound ≤ 0 := by
          rw [← hh.bvarBound_eq, Nat.eq_of_beq_eq_true hz]; exact Nat.le_refl 0
        exact ⟨hh, (Expr.instantiateList_of_bvarBound_le h.toExpr _ 0 hbb).symm⟩
      · rw [if_neg hz]
        exact hInstRALClosedGo0_spec hwf hvsWf hvsCl hh rfl
    | succ d' =>
      by_cases hle : Nat.ble (HExpr.bvarBound h) (d' + 1) = true
      · rw [if_pos hle]
        have hbb : h.toExpr.bvarBound ≤ d' + 1 := by
          rw [← hh.bvarBound_eq]; exact Nat.le_of_ble_eq_true hle
        exact ⟨hh, (Expr.instantiateList_of_bvarBound_le h.toExpr _ (d' + 1) hbb).symm⟩
      · rw [if_neg hle]
        exact hInstRALClosedGo_spec hwf hvsWf hvsCl (d' + 1) hh rfl

end Ix.Kernel
