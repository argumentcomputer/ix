import IxCK.ConIx.LazySpine
import IxCK.ConIx.Verify.MachineRed
import IxCK.Kernel.Audit.Axioms

/-!
# Soundness of Zero-Allocation Lazy Application-Spine Typing (`IxCK.ConIx.Verify.LazySpineSound`)

Machine-checked soundness proofs for `IxCK.ConIx.LazySpine` (`Ix 0.6.0` Wave 2):
1. **Exact Closedness (`isExactClosedArena_bvarBound_zero`):**
   - Proves `isExactClosedArena a e = true → E.bvarBound = 0` (covering BOTH the 64-bit
     mask fast-path AND depth-`≥ 64` closed terms where sticky bit 63 remained set!).
2. **`wmLiftBVar_sound`:**
   - Proves `wmLiftBVar delta epoch fuel a cutoff e` preserves `ArenaExt`, `ArenaInv`, and
     denotes `Ix.Kernel.Expr.liftLooseBVars delta.toNat cutoff.toNat E`!
3. **`wmInstEnvGeneral_sound` & `wmInst1General_sound`:**
   - Proves `wmInstEnvGeneral` and `wmInst1General` preserve `ArenaExt`, `ArenaInv`, and
     denote `E.instantiateList vs depth.toNat` / `body.instantiate1 arg` (strictly
     generalizing `wmInstEnv_sound` to depth-`≥ 64` terms!).
4. **`wmInstLvlAndEnv_sound`:**
   - Proves the fused single-pass `(lvlBuf + envExprs)` instantiator preserves `ArenaExt`,
     `ArenaInv`, and produces `E'` with:
     `LevelEquivExpr ((E.instantiateLevelParams (List.range us.length) us).instantiateList vs depth.toNat) E'`!
5. **`LazyTypeClo.Denotes`, `lazySpineStep_sound`, & `lazySpineWalk_infer_sound`:**
   - Defines `LazyTypeClo.Denotes a wm clo T` cleanly in terms of `WmLvlSliceDenotes` and
     `WmEnvSliceDenotes`.
   - Proves `lazySpineStep_sound` for all three active outcomes (`.needWhnf`, `.skipArg`,
     `.needArgCheck`), preserving `WmArea.WellFormed`, `ArenaExt`, and `ArenaInv`.
   - Proves `lazySpineWalk_infer_sound`: walking an application spine `f a_0 ... a_{k-1}`
     through `LazySpineCert` derives **`Ix.Kernel.Rules.Infer env g d (Expr.mkAppN f args) finalTy`**
     directly via `Infer.app` and `Infer.appSkip` with ZERO intermediate `Π`-types materialized!
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Env Expr Key Level LevelParam BinderMeta PropWhen)
open Ix.Kernel.Rules (Grade Red Infer DefEq)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## 1. `isExactClosedArena` & Bitwise Helpers -/

private theorem isSentinel32_fallback_ls : isSentinel32 fallbackSentinel32 = true := by decide

private theorem infoPwCode_lt_256 (w : UInt32) : (infoPwCode w).toNat < 256 := by
  unfold infoPwCode
  have h : ((w >>> (8 : UInt32)) &&& (0xFF : UInt32)).toNat =
      (w >>> (8 : UInt32)).toNat &&& (0xFF : UInt32).toNat := UInt32.toNat_and _ _
  rw [h, show (0xFF : UInt32).toNat = 255 from rfl]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

private theorem pwCodeValid_lt_256 {c : UInt32} (h : pwCodeValid c = true) : c.toNat < 256 := by
  unfold pwCodeValid at h
  have h2 := ((Bool.and_eq_true _ _).mp h).2
  have hlt := (u32Lt_eq_true _ _).mp h2
  have h251 : (251 : UInt32).toNat = 251 := rfl
  omega

private theorem bvarBound_zero_of_bvb_zero {a : ConIxArena} (hi : ArenaInv a)
    {e : ExprId} {E : Expr .anon} (hE : ExprDenotes a e E)
    (hbvb : a.exprBVarBound e = (0 : UInt32)) : E.bvarBound = 0 := by
  have hne : a.exprBVarBound e ≠ bvarSat16 := by rw [hbvb]; decide
  have hle := (hi.metaOk hE).bvb hne
  rw [hbvb] at hle
  exact Nat.le_zero.mp hle

/-- **Exact Closedness Soundness (`isExactClosedArena_bvarBound_zero`):**
Whenever `isExactClosedArena a e = true` on a live handle denoting `E`, `E.bvarBound = 0`
(even at binder depth `≥ 64` where `bvarMaskHi` sticky bit 63 remained set!). -/
theorem isExactClosedArena_bvarBound_zero {a : ConIxArena} (hi : ArenaInv a)
    {e : ExprId} {E : Expr .anon} (hE : ExprDenotes a e E)
    (hcl : isExactClosedArena a e = true) : E.bvarBound = 0 := by
  unfold isExactClosedArena at hcl
  rcases (Bool.or_eq_true _ _).mp hcl with hmask | hbvb
  · exact Nat.le_zero.mp ((looseBVarsBounded_iff_bvarBound_le E 0).mp
      (maskIsClosed_looseBVarsBounded (hi.metaOk hE).mask hmask))
  · exact bvarBound_zero_of_bvb_zero hi hE ((beqU32_eq_true _ _).mp hbvb)

theorem liftLooseBVars_zero : ∀ (e : Expr .anon) (c : Nat),
    Expr.liftLooseBVars 0 c e = e
  | .bvar i, c => by unfold Expr.liftLooseBVars; split <;> simp
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f x, c => by simp [Expr.liftLooseBVars, liftLooseBVars_zero f c, liftLooseBVars_zero x c]
  | .lam t b _, c => by simp [Expr.liftLooseBVars, liftLooseBVars_zero t c, liftLooseBVars_zero b (c + 1)]
  | .forallE t b _, c => by simp [Expr.liftLooseBVars, liftLooseBVars_zero t c, liftLooseBVars_zero b (c + 1)]
  | .letE t v b _, c => by
    simp [Expr.liftLooseBVars, liftLooseBVars_zero t c, liftLooseBVars_zero v c, liftLooseBVars_zero b (c + 1)]
  | .proj _ _ s, c => by simp [Expr.liftLooseBVars, liftLooseBVars_zero s c]

private theorem levelEquivExpr_refl_noLetE : ∀ {E : Expr .anon}, NoLetE E → LevelEquivExpr E E
  | .bvar _, _ => .bvar
  | .fvar _ _, h => .fvar (levelEquivExpr_refl_noLetE h)
  | .sort _, _ => .sort (fun _ => rfl)
  | .const _ us, _ => .const (levelEquivList_refl us)
  | .app _ _, ⟨h1, h2⟩ => .app (levelEquivExpr_refl_noLetE h1) (levelEquivExpr_refl_noLetE h2)
  | .lam _ _ _, ⟨h1, h2⟩ => .lam (levelEquivExpr_refl_noLetE h1) (levelEquivExpr_refl_noLetE h2)
  | .forallE _ _ _, ⟨h1, h2⟩ => .forallE (levelEquivExpr_refl_noLetE h1) (levelEquivExpr_refl_noLetE h2)
  | .letE _ _ _ _, h => False.elim h
  | .lit _, _ => .lit
  | .proj _ _ _, h => .proj (levelEquivExpr_refl_noLetE h)

private theorem instantiateLevelParams_nil_noLet : ∀ (E : Expr .anon),
    NoLetE E → E.instantiateLevelParams [] [] = E := by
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
  intro E; induction E with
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

/-! ## 2. `wmLiftBVar` Soundness -/

/-- **Soundness of `wmLiftBVar`:** preserves `ArenaExt` and `ArenaInv`, and whenever it
succeeds (non-sentinel), the output handle denotes `Expr.liftLooseBVars delta.toNat cutoff.toNat E`! -/
theorem wmLiftBVar_sound (delta epoch : UInt32) :
    ∀ (fuel : Nat) (a : ConIxArena) (cutoff : UInt32) (e : ExprId) {E : Expr .anon},
      ArenaInv a → ExprDenotes a e E → cutoff.toNat + fuel < 2 ^ 32 →
      let (a', r) := wmLiftBVar delta epoch fuel a cutoff e
      ArenaExt a a' ∧ ArenaInv a' ∧
      (isSentinel32 r = false → ExprDenotes a' r (Expr.liftLooseBVars delta.toNat cutoff.toNat E))
  | 0, a, _, _, _, hi, _, _ => by
    unfold wmLiftBVar; dsimp only
    exact ⟨ArenaExt.refl _, hi, fun h => by rw [isSentinel32_fallback_ls] at h; exact Bool.noConfusion h⟩
  | fuel + 1, a, cutoff, e, E, hi, hE, hcBound => by
    unfold wmLiftBVar
    cases hskip : (delta == (0 : UInt32) || isExactClosedArena a e) with
    | true =>
      simp only [↓reduceIte]
      refine ⟨ArenaExt.refl _, hi, fun _ => ?_⟩
      rcases (Bool.or_eq_true _ _).mp hskip with hd0 | hcl
      · have hdz : delta.toNat = 0 := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hd0)
        rw [hdz, liftLooseBVars_zero]; exact hE
      · have hbz := isExactClosedArena_bvarBound_zero hi hE hcl
        rw [Expr.liftLooseBVars_of_bvarBound_le E delta.toNat cutoff.toNat (by omega)]; exact hE
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hbvb : (infoBVarBound (a.exprInfo e) != bvarSat16 && u32Le (infoBVarBound (a.exprInfo e)) cutoff) with
      | true =>
        simp only [↓reduceIte]
        have ⟨hne, hle⟩ := (Bool.and_eq_true _ _).mp hbvb
        have hbd : E.bvarBound ≤ cutoff.toNat :=
          Nat.le_trans ((hi.metaOk hE).bvb ((bneU32_eq_true _ _).mp hne)) ((u32Le_eq_true _ _).mp hle)
        rw [Expr.liftLooseBVars_of_bvarBound_le E delta.toNat cutoff.toNat hbd]
        exact ⟨ArenaExt.refl _, hi, fun _ => hE⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcSucc : (cutoff + (1 : UInt32)).toNat = cutoff.toNat + 1 := by
          rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        cases hE with
        | @bvar _ idx hr ht ha0 =>
          have htag : infoTag (a.exprInfo e) = etagBVar := ht
          rw [htag, ha0]
          simp only [show (etagBVar == etagBVar) = true by decide, ↓reduceIte]
          cases hlt : u32Lt idx cutoff with
          | true =>
            simp only [↓reduceIte]
            have hltN := (u32Lt_eq_true _ _).mp hlt
            have hnotGe : ¬(cutoff.toNat ≤ idx.toNat) := by omega
            refine ⟨ArenaExt.refl _, hi, fun _ => ?_⟩
            simp only [Expr.liftLooseBVars, hnotGe, ↓reduceIte]
            exact .bvar hr ht ha0
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hgeN : cutoff.toNat ≤ idx.toNat := by
              by_cases h0 : idx.toNat < cutoff.toNat
              · exfalso; rw [(u32Lt_eq_true _ _).mpr h0] at hlt; exact Bool.noConfusion hlt
              · omega
            cases hlim : Nat.blt (idx.toNat + delta.toNat) 0x80000000 with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              exact ⟨ArenaExt.refl _, hi, fun h => by rw [isSentinel32_fallback_ls] at h; exact Bool.noConfusion h⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hltLim : idx.toNat + delta.toNat < 0x80000000 := (nat_blt_eq_true _ _).mp hlim
              have hadd : (idx + delta).toNat = idx.toNat + delta.toNat := by
                rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
              have hmk := mkBVar_spec a (idx + delta) epoch hi
              rcases hmb : a.mkBVar (idx + delta) epoch with ⟨a1, r⟩
              rw [hmb] at hmk; dsimp only at hmk ⊢
              refine ⟨hmk.1, hmk.2.1, fun hs => ?_⟩
              simp only [Expr.liftLooseBVars, hgeN, ↓reduceIte]
              rw [← hadd]
              exact hmk.2.2 hs
        | @app _ f0 x0 F0 X0 hr ht ha0 ha1 hF hX =>
          have htag : infoTag (a.exprInfo e) = etagApp := ht
          rw [htag, ha0, ha1]
          simp only [show (etagApp == etagBVar) = false by decide,
            show (etagApp == etagApp) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have ih1 := wmLiftBVar_sound delta epoch fuel a cutoff f0 hi hF (by omega)
          rcases hr1 : wmLiftBVar delta epoch fuel a cutoff f0 with ⟨a1, f'⟩
          rw [hr1] at ih1; dsimp only at ih1 ⊢
          cases hs1 : isSentinel32 f' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨ih1.1, ih1.2.1, fun h => by rw [hs1] at h; exact Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hf'D := ih1.2.2 hs1
            have ih2 := wmLiftBVar_sound delta epoch fuel a1 cutoff x0 ih1.2.1 (hX.mono ih1.1) (by omega)
            rcases hr2 : wmLiftBVar delta epoch fuel a1 cutoff x0 with ⟨a2, x'⟩
            rw [hr2] at ih2; dsimp only at ih2 ⊢
            cases hs2 : isSentinel32 x' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨ih1.1.trans ih2.1, ih2.2.1, fun h => by rw [hs2] at h; exact Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hx'D := ih2.2.2 hs2
              cases hsame : (f' == f0 && x' == x0) with
              | true =>
                simp only [↓reduceIte]
                have ⟨hfeq, hxeq⟩ := (Bool.and_eq_true _ _).mp hsame
                have hfe := (beqU32_eq_true _ _).mp hfeq
                have hxe := (beqU32_eq_true _ _).mp hxeq
                subst hfe; subst hxe
                have hFeq : Expr.liftLooseBVars delta.toNat cutoff.toNat F0 = F0 :=
                  ExprDenotes.det hf'D (hF.mono ih1.1)
                have hXeq : Expr.liftLooseBVars delta.toNat cutoff.toNat X0 = X0 :=
                  ExprDenotes.det hx'D (hX.mono (ih1.1.trans ih2.1))
                refine ⟨ih1.1.trans ih2.1, ih2.2.1, fun _ => ?_⟩
                rw [Expr.liftLooseBVars, hFeq, hXeq]
                exact (ExprDenotes.app hr ht ha0 ha1 hF hX).mono (ih1.1.trans ih2.1)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hmk := mkApp_spec a2 f' x' epoch ih2.2.1 (hf'D.mono ih2.1) hx'D
                rcases hma : a2.mkApp f' x' epoch with ⟨a3, r⟩
                rw [hma] at hmk; dsimp only at hmk ⊢
                exact ⟨(ih1.1.trans ih2.1).trans hmk.1, hmk.2.1, fun hs => by
                  rw [Expr.liftLooseBVars]; exact hmk.2.2 hs⟩
        | @lam _ d0 b0 D0 B0 hr ht ha0 ha1 hD hB =>
          have htag : infoTag (a.exprInfo e) = etagLam := ht
          rw [htag, ha0, ha1]
          simp only [show (etagLam == etagBVar) = false by decide,
            show (etagLam == etagApp) = false by decide,
            show (etagLam == etagLam) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have ih1 := wmLiftBVar_sound delta epoch fuel a cutoff d0 hi hD (by omega)
          rcases hr1 : wmLiftBVar delta epoch fuel a cutoff d0 with ⟨a1, ty'⟩
          rw [hr1] at ih1; dsimp only at ih1 ⊢
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨ih1.1, ih1.2.1, fun h => by rw [hs1] at h; exact Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hty'D := ih1.2.2 hs1
            have ih2 := wmLiftBVar_sound delta epoch fuel a1 (cutoff + (1 : UInt32)) b0 ih1.2.1 (hB.mono ih1.1) (by omega)
            rcases hr2 : wmLiftBVar delta epoch fuel a1 (cutoff + (1 : UInt32)) b0 with ⟨a2, b'⟩
            rw [hr2] at ih2; dsimp only at ih2 ⊢
            cases hs2 : isSentinel32 b' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨ih1.1.trans ih2.1, ih2.2.1, fun h => by rw [hs2] at h; exact Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hb'D := ih2.2.2 hs2
              rw [hcSucc] at hb'D
              cases hsame : (ty' == d0 && b' == b0) with
              | true =>
                simp only [↓reduceIte]
                have ⟨hteq, hbeq⟩ := (Bool.and_eq_true _ _).mp hsame
                have hte := (beqU32_eq_true _ _).mp hteq
                have hbe := (beqU32_eq_true _ _).mp hbeq
                subst hte; subst hbe
                have hDeq : Expr.liftLooseBVars delta.toNat cutoff.toNat D0 = D0 :=
                  ExprDenotes.det hty'D (hD.mono ih1.1)
                have hBeq : Expr.liftLooseBVars delta.toNat (cutoff.toNat + 1) B0 = B0 :=
                  ExprDenotes.det hb'D (hB.mono (ih1.1.trans ih2.1))
                refine ⟨ih1.1.trans ih2.1, ih2.2.1, fun _ => ?_⟩
                rw [Expr.liftLooseBVars, hDeq, hBeq]
                exact (ExprDenotes.lam hr ht ha0 ha1 hD hB).mono (ih1.1.trans ih2.1)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hmk := mkLam_spec a2 ty' b' (infoPwCode (a.exprInfo e)) epoch ih2.2.1
                  (hty'D.mono ih2.1) hb'D (infoPwCode_lt_256 _)
                rcases hma : a2.mkLam ty' b' (infoPwCode (a.exprInfo e)) epoch with ⟨a3, r⟩
                rw [hma] at hmk; dsimp only at hmk ⊢
                exact ⟨(ih1.1.trans ih2.1).trans hmk.1, hmk.2.1, fun hs => by
                  rw [Expr.liftLooseBVars]; exact hmk.2.2 hs⟩
        | @forallE _ d0 b0 D0 B0 hr ht ha0 ha1 hD hB =>
          have htag : infoTag (a.exprInfo e) = etagForallE := ht
          rw [htag, ha0, ha1]
          simp only [show (etagForallE == etagBVar) = false by decide,
            show (etagForallE == etagApp) = false by decide,
            show (etagForallE == etagLam) = false by decide,
            show (etagForallE == etagForallE) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have ih1 := wmLiftBVar_sound delta epoch fuel a cutoff d0 hi hD (by omega)
          rcases hr1 : wmLiftBVar delta epoch fuel a cutoff d0 with ⟨a1, ty'⟩
          rw [hr1] at ih1; dsimp only at ih1 ⊢
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨ih1.1, ih1.2.1, fun h => by rw [hs1] at h; exact Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hty'D := ih1.2.2 hs1
            have ih2 := wmLiftBVar_sound delta epoch fuel a1 (cutoff + (1 : UInt32)) b0 ih1.2.1 (hB.mono ih1.1) (by omega)
            rcases hr2 : wmLiftBVar delta epoch fuel a1 (cutoff + (1 : UInt32)) b0 with ⟨a2, b'⟩
            rw [hr2] at ih2; dsimp only at ih2 ⊢
            cases hs2 : isSentinel32 b' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨ih1.1.trans ih2.1, ih2.2.1, fun h => by rw [hs2] at h; exact Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hb'D := ih2.2.2 hs2
              rw [hcSucc] at hb'D
              cases hsame : (ty' == d0 && b' == b0) with
              | true =>
                simp only [↓reduceIte]
                have ⟨hteq, hbeq⟩ := (Bool.and_eq_true _ _).mp hsame
                have hte := (beqU32_eq_true _ _).mp hteq
                have hbe := (beqU32_eq_true _ _).mp hbeq
                subst hte; subst hbe
                have hDeq : Expr.liftLooseBVars delta.toNat cutoff.toNat D0 = D0 :=
                  ExprDenotes.det hty'D (hD.mono ih1.1)
                have hBeq : Expr.liftLooseBVars delta.toNat (cutoff.toNat + 1) B0 = B0 :=
                  ExprDenotes.det hb'D (hB.mono (ih1.1.trans ih2.1))
                refine ⟨ih1.1.trans ih2.1, ih2.2.1, fun _ => ?_⟩
                rw [Expr.liftLooseBVars, hDeq, hBeq]
                exact (ExprDenotes.forallE hr ht ha0 ha1 hD hB).mono (ih1.1.trans ih2.1)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hmk := mkForallE_spec a2 ty' b' (infoPwCode (a.exprInfo e)) epoch ih2.2.1
                  (hty'D.mono ih2.1) hb'D (infoPwCode_lt_256 _)
                rcases hma : a2.mkForallE ty' b' (infoPwCode (a.exprInfo e)) epoch with ⟨a3, r⟩
                rw [hma] at hmk; dsimp only at hmk ⊢
                exact ⟨(ih1.1.trans ih2.1).trans hmk.1, hmk.2.1, fun hs => by
                  rw [Expr.liftLooseBVars]; exact hmk.2.2 hs⟩
        | @letE _ t0 ex0 v0 b0 T0 V0 B0 hr ht ha0 ha1 hex hx0 hx1 hT hV hB =>
          have htag : infoTag (a.exprInfo e) = etagLetE := ht
          rw [htag, ha0, ha1, hx0, hx1]
          simp only [show (etagLetE == etagBVar) = false by decide,
            show (etagLetE == etagApp) = false by decide,
            show (etagLetE == etagLam) = false by decide,
            show (etagLetE == etagForallE) = false by decide,
            show (etagLetE == etagLetE) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have ih1 := wmLiftBVar_sound delta epoch fuel a cutoff t0 hi hT (by omega)
          rcases hr1 : wmLiftBVar delta epoch fuel a cutoff t0 with ⟨a1, ty'⟩
          rw [hr1] at ih1; dsimp only at ih1 ⊢
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨ih1.1, ih1.2.1, fun h => by rw [hs1] at h; exact Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hty'D := ih1.2.2 hs1
            have ih2 := wmLiftBVar_sound delta epoch fuel a1 cutoff v0 ih1.2.1 (hV.mono ih1.1) (by omega)
            rcases hr2 : wmLiftBVar delta epoch fuel a1 cutoff v0 with ⟨a2, v'⟩
            rw [hr2] at ih2; dsimp only at ih2 ⊢
            cases hs2 : isSentinel32 v' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨ih1.1.trans ih2.1, ih2.2.1, fun h => by rw [hs2] at h; exact Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hv'D := ih2.2.2 hs2
              have hext12 := ih1.1.trans ih2.1
              have ih3 := wmLiftBVar_sound delta epoch fuel a2 (cutoff + (1 : UInt32)) b0 ih2.2.1 (hB.mono hext12) (by omega)
              rcases hr3 : wmLiftBVar delta epoch fuel a2 (cutoff + (1 : UInt32)) b0 with ⟨a3, b'⟩
              rw [hr3] at ih3; dsimp only at ih3 ⊢
              cases hs3 : isSentinel32 b' with
              | true =>
                simp only [↓reduceIte]
                exact ⟨hext12.trans ih3.1, ih3.2.1, fun h => by rw [hs3] at h; exact Bool.noConfusion h⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hb'D := ih3.2.2 hs3
                rw [hcSucc] at hb'D
                have hext123 := hext12.trans ih3.1
                cases hsame : (ty' == t0 && v' == v0 && b' == b0) with
                | true =>
                  simp only [↓reduceIte]
                  rw [Bool.and_eq_true, Bool.and_eq_true] at hsame
                  have hte := (beqU32_eq_true _ _).mp hsame.1.1
                  have hve := (beqU32_eq_true _ _).mp hsame.1.2
                  have hbe := (beqU32_eq_true _ _).mp hsame.2
                  subst hte; subst hve; subst hbe
                  have hTeq : Expr.liftLooseBVars delta.toNat cutoff.toNat T0 = T0 :=
                    ExprDenotes.det hty'D (hT.mono ih1.1)
                  have hVeq : Expr.liftLooseBVars delta.toNat cutoff.toNat V0 = V0 :=
                    ExprDenotes.det hv'D (hV.mono hext12)
                  have hBeq : Expr.liftLooseBVars delta.toNat (cutoff.toNat + 1) B0 = B0 :=
                    ExprDenotes.det hb'D (hB.mono hext123)
                  refine ⟨hext123, ih3.2.1, fun _ => ?_⟩
                  rw [Expr.liftLooseBVars, hTeq, hVeq, hBeq]
                  exact (ExprDenotes.letE hr ht ha0 ha1 hex hx0 hx1 hT hV hB).mono hext123
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hmk := mkLetE_spec a3 ty' v' b' epoch ih3.2.1 (hty'D.mono (ih2.1.trans ih3.1)) (hv'D.mono ih3.1) hb'D
                  rcases hma : a3.mkLetE ty' v' b' epoch with ⟨a4, r⟩
                  rw [hma] at hmk; dsimp only at hmk ⊢
                  exact ⟨hext123.trans hmk.1, hmk.2.1, fun hs => by
                    rw [Expr.liftLooseBVars]; exact hmk.2.2 hs⟩
        | @proj _ sc0 ex0 fi0 s0 S0 hr ht ha0 ha1 hex hx0 hx1 hS =>
          have htag : infoTag (a.exprInfo e) = etagProj := ht
          rw [htag, ha0, ha1, hx0, hx1]
          simp only [show (etagProj == etagBVar) = false by decide,
            show (etagProj == etagApp) = false by decide,
            show (etagProj == etagLam) = false by decide,
            show (etagProj == etagForallE) = false by decide,
            show (etagProj == etagLetE) = false by decide,
            show (etagProj == etagProj) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have ih1 := wmLiftBVar_sound delta epoch fuel a cutoff s0 hi hS (by omega)
          rcases hr1 : wmLiftBVar delta epoch fuel a cutoff s0 with ⟨a1, sub'⟩
          rw [hr1] at ih1; dsimp only at ih1 ⊢
          cases hs1 : isSentinel32 sub' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨ih1.1, ih1.2.1, fun h => by rw [hs1] at h; exact Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hsub'D := ih1.2.2 hs1
            cases hsame : (sub' == s0) with
            | true =>
              simp only [↓reduceIte]
              have hse := (beqU32_eq_true _ _).mp hsame
              subst hse
              have hSeq : Expr.liftLooseBVars delta.toNat cutoff.toNat S0 = S0 :=
                ExprDenotes.det hsub'D (hS.mono ih1.1)
              refine ⟨ih1.1, ih1.2.1, fun _ => ?_⟩
              rw [Expr.liftLooseBVars, hSeq]
              exact (ExprDenotes.proj hr ht ha0 ha1 hex hx0 hx1 hS).mono ih1.1
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hmk := mkProj_spec a1 sc0 fi0 sub' epoch ih1.2.1 hsub'D
              rcases hma : a1.mkProj sc0 fi0 sub' epoch with ⟨a2, r⟩
              rw [hma] at hmk; dsimp only at hmk ⊢
              exact ⟨ih1.1.trans hmk.1, hmk.2.1, fun hs => by
                rw [Expr.liftLooseBVars, ← ih1.1.env_eq_get]; exact hmk.2.2 hs⟩
        | fvar hr ht ha0 ha1 hty =>
          have htag : infoTag (a.exprInfo e) = etagFVar := ht
          rw [htag]; simp only [show (etagFVar == etagBVar) = false by decide,
            show (etagFVar == etagApp) = false by decide, show (etagFVar == etagLam) = false by decide,
            show (etagFVar == etagForallE) = false by decide, show (etagFVar == etagLetE) = false by decide,
            show (etagFVar == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => .fvar hr ht ha0 ha1 hty⟩
        | sort hr ht ha0 hu =>
          have htag : infoTag (a.exprInfo e) = etagSort := ht
          rw [htag]; simp only [show (etagSort == etagBVar) = false by decide,
            show (etagSort == etagApp) = false by decide, show (etagSort == etagLam) = false by decide,
            show (etagSort == etagForallE) = false by decide, show (etagSort == etagLetE) = false by decide,
            show (etagSort == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => .sort hr ht ha0 hu⟩
        | const0 hr ht ha0 =>
          have htag : infoTag (a.exprInfo e) = etagConst0 := ht
          rw [htag]; simp only [show (etagConst0 == etagBVar) = false by decide,
            show (etagConst0 == etagApp) = false by decide, show (etagConst0 == etagLam) = false by decide,
            show (etagConst0 == etagForallE) = false by decide, show (etagConst0 == etagLetE) = false by decide,
            show (etagConst0 == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => .const0 hr ht ha0⟩
        | const1 hr ht ha0 ha1 hu =>
          have htag : infoTag (a.exprInfo e) = etagConst1 := ht
          rw [htag]; simp only [show (etagConst1 == etagBVar) = false by decide,
            show (etagConst1 == etagApp) = false by decide, show (etagConst1 == etagLam) = false by decide,
            show (etagConst1 == etagForallE) = false by decide, show (etagConst1 == etagLetE) = false by decide,
            show (etagConst1 == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => .const1 hr ht ha0 ha1 hu⟩
        | const hr ht ha0 ha1 hsl hlen hus =>
          have htag : infoTag (a.exprInfo e) = etagConst := ht
          rw [htag]; simp only [show (etagConst == etagBVar) = false by decide,
            show (etagConst == etagApp) = false by decide, show (etagConst == etagLam) = false by decide,
            show (etagConst == etagForallE) = false by decide, show (etagConst == etagLetE) = false by decide,
            show (etagConst == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => .const hr ht ha0 ha1 hsl hlen hus⟩
        | natImm hr ht ha0 ha1 =>
          have htag : infoTag (a.exprInfo e) = etagNatImm := ht
          rw [htag]; simp only [show (etagNatImm == etagBVar) = false by decide,
            show (etagNatImm == etagApp) = false by decide, show (etagNatImm == etagLam) = false by decide,
            show (etagNatImm == etagForallE) = false by decide, show (etagNatImm == etagLetE) = false by decide,
            show (etagNatImm == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => .natImm hr ht ha0 ha1⟩
        | natBig hr ht ha0 hnat =>
          have htag : infoTag (a.exprInfo e) = etagNatBig := ht
          rw [htag]; simp only [show (etagNatBig == etagBVar) = false by decide,
            show (etagNatBig == etagApp) = false by decide, show (etagNatBig == etagLam) = false by decide,
            show (etagNatBig == etagForallE) = false by decide, show (etagNatBig == etagLetE) = false by decide,
            show (etagNatBig == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => .natBig hr ht ha0 hnat⟩
        | strLit hr ht ha0 ha1 hstr =>
          have htag : infoTag (a.exprInfo e) = etagStrLit := ht
          rw [htag]; simp only [show (etagStrLit == etagBVar) = false by decide,
            show (etagStrLit == etagApp) = false by decide, show (etagStrLit == etagLam) = false by decide,
            show (etagStrLit == etagForallE) = false by decide, show (etagStrLit == etagLetE) = false by decide,
            show (etagStrLit == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => .strLit hr ht ha0 ha1 hstr⟩

/-! ## 3. `wmInstEnvGeneral`, `wmInst1General`, & Fused `wmInstLvlAndEnv` Soundness -/

private theorem instantiateList_nil_ls : ∀ (e : Expr .anon) (d : Nat), e.instantiateList [] d = e
  | .bvar i, d => by rw [Expr.instantiateList]; by_cases h : i < d <;> simp [h]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by rw [Expr.instantiateList]
  | .app f x, d => by rw [Expr.instantiateList, instantiateList_nil_ls f d, instantiateList_nil_ls x d]
  | .lam t b _, d => by rw [Expr.instantiateList, instantiateList_nil_ls t d, instantiateList_nil_ls b (d + 1)]
  | .forallE t b _, d => by rw [Expr.instantiateList, instantiateList_nil_ls t d, instantiateList_nil_ls b (d + 1)]
  | .letE t v b _, d => by
    rw [Expr.instantiateList, instantiateList_nil_ls t d, instantiateList_nil_ls v d, instantiateList_nil_ls b (d + 1)]
  | .proj _ _ s, d => by rw [Expr.instantiateList, instantiateList_nil_ls s d]

private theorem instantiateList_bvar_lt_ls {vs : List (Expr .anon)} {i d : Nat} (h : i < d) :
    (Expr.bvar i).instantiateList vs d = .bvar i := by
  simp [Expr.instantiateList, h]

private theorem instantiateList_bvar_ge_ls {vs : List (Expr .anon)} {i d : Nat}
    (hge : d ≤ i) (hout : vs.length ≤ i - d) :
    (Expr.bvar i).instantiateList vs d = .bvar (i - vs.length) := by
  have h1 : ¬ i < d := by omega
  have h2 : ¬ i - d < vs.length := by omega
  simp [Expr.instantiateList, h1, h2]

private theorem instantiateList_bvar_hit_closed_ls {vs : List (Expr .anon)} {i d : Nat}
    (hge : d ≤ i) (hin : i - d < vs.length)
    (hcl : vs[i - d].bvarBound = 0) :
    (Expr.bvar i).instantiateList vs d = vs[i - d] := by
  have h1 : ¬ i < d := by omega
  simp only [Expr.instantiateList, h1, ↓reduceIte, hin, ↓reduceDIte]
  exact Expr.instantiateList_of_bvarBound_le _ _ _ (by omega)

/-- **Soundness of `wmInstEnvGeneral`:** preserves `ArenaExt` and `ArenaInv`, and denotes
`E.instantiateList vs depth.toNat` (strictly handling depth-`≥ 64` closed terms too!). -/
theorem wmInstEnvGeneral_sound (wm : WmArea) (envBase envLen epoch : UInt32) {vs : List (Expr .anon)} :
    ∀ (fuel : Nat) (a : ConIxArena) (depth : UInt32) (e : ExprId) {E : Expr .anon},
      ArenaInv a → WmEnvSliceDenotes a wm envBase envLen vs →
      ExprDenotes a e E → depth.toNat + fuel < 2 ^ 32 →
      let (a', r) := wmInstEnvGeneral wm envBase envLen epoch fuel a depth e
      ArenaExt a a' ∧ ArenaInv a' ∧
      (isSentinel32 r = false → ExprDenotes a' r (E.instantiateList vs depth.toNat))
  | 0, a, _, _, _, hi, _, _, _ => by
    unfold wmInstEnvGeneral; dsimp only
    exact ⟨ArenaExt.refl _, hi, fun h => by rw [isSentinel32_fallback_ls] at h; exact Bool.noConfusion h⟩
  | fuel + 1, a, depth, e, E, hi, hvs, hE, hdBound => by
    unfold wmInstEnvGeneral
    cases hskip : (envLen == (0 : UInt32) || isExactClosedArena a e) with
    | true =>
      simp only [↓reduceIte]
      refine ⟨ArenaExt.refl _, hi, fun _ => ?_⟩
      rcases (Bool.or_eq_true _ _).mp hskip with h0 | hcl
      · have hlen0 : vs.length = 0 := by
          rw [hvs.1]; exact congrArg UInt32.toNat ((beqU32_eq_true _ _).mp h0)
        have hnil : vs = [] := List.eq_nil_of_length_eq_zero hlen0
        subst hnil; rw [instantiateList_nil_ls]; exact hE
      · have hbz := isExactClosedArena_bvarBound_zero hi hE hcl
        rw [Expr.instantiateList_of_bvarBound_le E vs depth.toNat (by omega)]; exact hE
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hbvb : (infoBVarBound (a.exprInfo e) != bvarSat16 && u32Le (infoBVarBound (a.exprInfo e)) depth) with
      | true =>
        simp only [↓reduceIte]
        have ⟨hne, hle⟩ := (Bool.and_eq_true _ _).mp hbvb
        have hbd : E.bvarBound ≤ depth.toNat :=
          Nat.le_trans ((hi.metaOk hE).bvb ((bneU32_eq_true _ _).mp hne)) ((u32Le_eq_true _ _).mp hle)
        rw [Expr.instantiateList_of_bvarBound_le E vs depth.toNat hbd]
        exact ⟨ArenaExt.refl _, hi, fun _ => hE⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hdSucc : (depth + (1 : UInt32)).toNat = depth.toNat + 1 := by
          rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        cases hE with
        | @bvar _ idx hr ht ha0 =>
          have htag : infoTag (a.exprInfo e) = etagBVar := ht
          rw [htag, ha0]
          simp only [show (etagBVar == etagBVar) = true by decide, ↓reduceIte]
          cases hlt : u32Lt idx depth with
          | true =>
            simp only [↓reduceIte]
            refine ⟨ArenaExt.refl _, hi, fun _ => ?_⟩
            rw [instantiateList_bvar_lt_ls ((u32Lt_eq_true _ _).mp hlt)]
            exact .bvar hr ht ha0
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hge : depth.toNat ≤ idx.toNat := by
              by_cases h0 : idx.toNat < depth.toNat
              · exfalso; rw [(u32Lt_eq_true _ _).mpr h0] at hlt; exact Bool.noConfusion hlt
              · omega
            have hsub : (idx - depth).toNat = idx.toNat - depth.toNat :=
              UInt32.toNat_sub_of_le idx depth (UInt32.le_iff_toNat_le.mpr hge)
            cases hrel : u32Lt (idx - depth) envLen with
            | true =>
              simp only [↓reduceIte]
              have hrelLt : idx.toNat - depth.toNat < vs.length := by
                rw [hvs.1, ← hsub]; exact (u32Lt_eq_true _ _).mp hrel
              have ⟨hrepD, hbv0⟩ := hvs.2.2 (idx.toNat - depth.toNat) hrelLt
              have hidx : UInt32.ofNat (idx.toNat - depth.toNat) = idx - depth := by
                rw [← hsub, UInt32.ofNat_toNat]
              have hrepDen : ExprDenotes a (wm.envAt (envBase + envLen - (1 : UInt32) - (idx - depth))) vs[idx.toNat - depth.toNat] :=
                hidx ▸ hrepD
              rw [instantiateList_bvar_hit_closed_ls hge hrelLt hbv0]
              cases hfast : (depth == (0 : UInt32) || isExactClosedArena a (wm.envAt (envBase + envLen - (1 : UInt32) - (idx - depth)))) with
              | true =>
                simp only [↓reduceIte]
                exact ⟨ArenaExt.refl _, hi, fun _ => hrepDen⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hlift := wmLiftBVar_sound depth epoch fuel a (0 : UInt32) _ hi hrepDen (by change 0 + fuel < 2 ^ 32; omega)
                rcases hlr : wmLiftBVar depth epoch fuel a (0 : UInt32) _ with ⟨a1, r⟩
                rw [hlr] at hlift; dsimp only at hlift ⊢
                refine ⟨hlift.1, hlift.2.1, fun hs => ?_⟩
                have hD1 : ExprDenotes a1 r (Expr.liftLooseBVars depth.toNat 0 vs[idx.toNat - depth.toNat]) := hlift.2.2 hs
                rwa [Expr.liftLooseBVars_of_bvarBound_le _ _ 0 (by omega)] at hD1
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hout : envLen.toNat ≤ idx.toNat - depth.toNat := by
                by_cases h0 : (idx - depth).toNat < envLen.toNat
                · exfalso; rw [(u32Lt_eq_true _ _).mpr h0] at hrel; exact Bool.noConfusion hrel
                · omega
              have houtV : vs.length ≤ idx.toNat - depth.toNat := by rw [hvs.1]; exact hout
              have hsub2 : (idx - envLen).toNat = idx.toNat - vs.length := by
                rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), hvs.1]
              have hmk := mkBVar_spec a (idx - envLen) epoch hi
              rcases hmb : a.mkBVar (idx - envLen) epoch with ⟨a1, r⟩
              rw [hmb] at hmk; dsimp only at hmk ⊢
              refine ⟨hmk.1, hmk.2.1, fun hs => ?_⟩
              rw [instantiateList_bvar_ge_ls hge houtV, ← hsub2]
              exact hmk.2.2 hs
        | @app _ f0 x0 F0 X0 hr ht ha0 ha1 hF hX =>
          have htag : infoTag (a.exprInfo e) = etagApp := ht
          rw [htag, ha0, ha1]
          simp only [show (etagApp == etagBVar) = false by decide,
            show (etagApp == etagApp) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have ih1 := wmInstEnvGeneral_sound wm envBase envLen epoch fuel a depth f0 hi hvs hF (by omega)
          rcases hr1 : wmInstEnvGeneral wm envBase envLen epoch fuel a depth f0 with ⟨a1, f'⟩
          rw [hr1] at ih1; dsimp only at ih1 ⊢
          cases hs1 : isSentinel32 f' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨ih1.1, ih1.2.1, fun h => by rw [hs1] at h; exact Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hf'D := ih1.2.2 hs1
            have ih2 := wmInstEnvGeneral_sound wm envBase envLen epoch fuel a1 depth x0 ih1.2.1
              (hvs.mono ih1.1) (hX.mono ih1.1) (by omega)
            rcases hr2 : wmInstEnvGeneral wm envBase envLen epoch fuel a1 depth x0 with ⟨a2, x'⟩
            rw [hr2] at ih2; dsimp only at ih2 ⊢
            cases hs2 : isSentinel32 x' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨ih1.1.trans ih2.1, ih2.2.1, fun h => by rw [hs2] at h; exact Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hx'D := ih2.2.2 hs2
              cases hsame : (f' == f0 && x' == x0) with
              | true =>
                simp only [↓reduceIte]
                have ⟨hfeq, hxeq⟩ := (Bool.and_eq_true _ _).mp hsame
                have hfe := (beqU32_eq_true _ _).mp hfeq
                have hxe := (beqU32_eq_true _ _).mp hxeq
                subst hfe; subst hxe
                have hFeq : F0.instantiateList vs depth.toNat = F0 := ExprDenotes.det hf'D (hF.mono ih1.1)
                have hXeq : X0.instantiateList vs depth.toNat = X0 := ExprDenotes.det hx'D (hX.mono (ih1.1.trans ih2.1))
                refine ⟨ih1.1.trans ih2.1, ih2.2.1, fun _ => ?_⟩
                rw [Expr.instantiateList, hFeq, hXeq]
                exact (ExprDenotes.app hr ht ha0 ha1 hF hX).mono (ih1.1.trans ih2.1)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hmk := mkApp_spec a2 f' x' epoch ih2.2.1 (hf'D.mono ih2.1) hx'D
                rcases hma : a2.mkApp f' x' epoch with ⟨a3, r⟩
                rw [hma] at hmk; dsimp only at hmk ⊢
                exact ⟨(ih1.1.trans ih2.1).trans hmk.1, hmk.2.1, fun hs => by
                  rw [Expr.instantiateList]; exact hmk.2.2 hs⟩
        | @lam _ d0 b0 D0 B0 hr ht ha0 ha1 hD hB =>
          have htag : infoTag (a.exprInfo e) = etagLam := ht
          rw [htag, ha0, ha1]
          simp only [show (etagLam == etagBVar) = false by decide,
            show (etagLam == etagApp) = false by decide,
            show (etagLam == etagLam) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have ih1 := wmInstEnvGeneral_sound wm envBase envLen epoch fuel a depth d0 hi hvs hD (by omega)
          rcases hr1 : wmInstEnvGeneral wm envBase envLen epoch fuel a depth d0 with ⟨a1, ty'⟩
          rw [hr1] at ih1; dsimp only at ih1 ⊢
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨ih1.1, ih1.2.1, fun h => by rw [hs1] at h; exact Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hty'D := ih1.2.2 hs1
            have ih2 := wmInstEnvGeneral_sound wm envBase envLen epoch fuel a1 (depth + (1 : UInt32)) b0 ih1.2.1
              (hvs.mono ih1.1) (hB.mono ih1.1) (by omega)
            rcases hr2 : wmInstEnvGeneral wm envBase envLen epoch fuel a1 (depth + (1 : UInt32)) b0 with ⟨a2, b'⟩
            rw [hr2] at ih2; dsimp only at ih2 ⊢
            cases hs2 : isSentinel32 b' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨ih1.1.trans ih2.1, ih2.2.1, fun h => by rw [hs2] at h; exact Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hb'D := ih2.2.2 hs2
              rw [hdSucc] at hb'D
              cases hsame : (ty' == d0 && b' == b0) with
              | true =>
                simp only [↓reduceIte]
                have ⟨hteq, hbeq⟩ := (Bool.and_eq_true _ _).mp hsame
                have hte := (beqU32_eq_true _ _).mp hteq
                have hbe := (beqU32_eq_true _ _).mp hbeq
                subst hte; subst hbe
                have hDeq : D0.instantiateList vs depth.toNat = D0 := ExprDenotes.det hty'D (hD.mono ih1.1)
                have hBeq : B0.instantiateList vs (depth.toNat + 1) = B0 := ExprDenotes.det hb'D (hB.mono (ih1.1.trans ih2.1))
                refine ⟨ih1.1.trans ih2.1, ih2.2.1, fun _ => ?_⟩
                rw [Expr.instantiateList, hDeq, hBeq]
                exact (ExprDenotes.lam hr ht ha0 ha1 hD hB).mono (ih1.1.trans ih2.1)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hmk := mkLam_spec a2 ty' b' (infoPwCode (a.exprInfo e)) epoch ih2.2.1
                  (hty'D.mono ih2.1) hb'D (infoPwCode_lt_256 _)
                rcases hma : a2.mkLam ty' b' (infoPwCode (a.exprInfo e)) epoch with ⟨a3, r⟩
                rw [hma] at hmk; dsimp only at hmk ⊢
                exact ⟨(ih1.1.trans ih2.1).trans hmk.1, hmk.2.1, fun hs => by
                  rw [Expr.instantiateList]; exact hmk.2.2 hs⟩
        | @forallE _ d0 b0 D0 B0 hr ht ha0 ha1 hD hB =>
          have htag : infoTag (a.exprInfo e) = etagForallE := ht
          rw [htag, ha0, ha1]
          simp only [show (etagForallE == etagBVar) = false by decide,
            show (etagForallE == etagApp) = false by decide,
            show (etagForallE == etagLam) = false by decide,
            show (etagForallE == etagForallE) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have ih1 := wmInstEnvGeneral_sound wm envBase envLen epoch fuel a depth d0 hi hvs hD (by omega)
          rcases hr1 : wmInstEnvGeneral wm envBase envLen epoch fuel a depth d0 with ⟨a1, ty'⟩
          rw [hr1] at ih1; dsimp only at ih1 ⊢
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨ih1.1, ih1.2.1, fun h => by rw [hs1] at h; exact Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hty'D := ih1.2.2 hs1
            have ih2 := wmInstEnvGeneral_sound wm envBase envLen epoch fuel a1 (depth + (1 : UInt32)) b0 ih1.2.1
              (hvs.mono ih1.1) (hB.mono ih1.1) (by omega)
            rcases hr2 : wmInstEnvGeneral wm envBase envLen epoch fuel a1 (depth + (1 : UInt32)) b0 with ⟨a2, b'⟩
            rw [hr2] at ih2; dsimp only at ih2 ⊢
            cases hs2 : isSentinel32 b' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨ih1.1.trans ih2.1, ih2.2.1, fun h => by rw [hs2] at h; exact Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hb'D := ih2.2.2 hs2
              rw [hdSucc] at hb'D
              cases hsame : (ty' == d0 && b' == b0) with
              | true =>
                simp only [↓reduceIte]
                have ⟨hteq, hbeq⟩ := (Bool.and_eq_true _ _).mp hsame
                have hte := (beqU32_eq_true _ _).mp hteq
                have hbe := (beqU32_eq_true _ _).mp hbeq
                subst hte; subst hbe
                have hDeq : D0.instantiateList vs depth.toNat = D0 := ExprDenotes.det hty'D (hD.mono ih1.1)
                have hBeq : B0.instantiateList vs (depth.toNat + 1) = B0 := ExprDenotes.det hb'D (hB.mono (ih1.1.trans ih2.1))
                refine ⟨ih1.1.trans ih2.1, ih2.2.1, fun _ => ?_⟩
                rw [Expr.instantiateList, hDeq, hBeq]
                exact (ExprDenotes.forallE hr ht ha0 ha1 hD hB).mono (ih1.1.trans ih2.1)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hmk := mkForallE_spec a2 ty' b' (infoPwCode (a.exprInfo e)) epoch ih2.2.1
                  (hty'D.mono ih2.1) hb'D (infoPwCode_lt_256 _)
                rcases hma : a2.mkForallE ty' b' (infoPwCode (a.exprInfo e)) epoch with ⟨a3, r⟩
                rw [hma] at hmk; dsimp only at hmk ⊢
                exact ⟨(ih1.1.trans ih2.1).trans hmk.1, hmk.2.1, fun hs => by
                  rw [Expr.instantiateList]; exact hmk.2.2 hs⟩
        | @letE _ t0 ex0 v0 b0 T0 V0 B0 hr ht ha0 ha1 hex hx0 hx1 hT hV hB =>
          have htag : infoTag (a.exprInfo e) = etagLetE := ht
          rw [htag, ha0, ha1, hx0, hx1]
          simp only [show (etagLetE == etagBVar) = false by decide,
            show (etagLetE == etagApp) = false by decide,
            show (etagLetE == etagLam) = false by decide,
            show (etagLetE == etagForallE) = false by decide,
            show (etagLetE == etagLetE) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have ih1 := wmInstEnvGeneral_sound wm envBase envLen epoch fuel a depth t0 hi hvs hT (by omega)
          rcases hr1 : wmInstEnvGeneral wm envBase envLen epoch fuel a depth t0 with ⟨a1, ty'⟩
          rw [hr1] at ih1; dsimp only at ih1 ⊢
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨ih1.1, ih1.2.1, fun h => by rw [hs1] at h; exact Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hty'D := ih1.2.2 hs1
            have ih2 := wmInstEnvGeneral_sound wm envBase envLen epoch fuel a1 depth v0 ih1.2.1
              (hvs.mono ih1.1) (hV.mono ih1.1) (by omega)
            rcases hr2 : wmInstEnvGeneral wm envBase envLen epoch fuel a1 depth v0 with ⟨a2, v'⟩
            rw [hr2] at ih2; dsimp only at ih2 ⊢
            cases hs2 : isSentinel32 v' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨ih1.1.trans ih2.1, ih2.2.1, fun h => by rw [hs2] at h; exact Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hv'D := ih2.2.2 hs2
              have hext12 := ih1.1.trans ih2.1
              have ih3 := wmInstEnvGeneral_sound wm envBase envLen epoch fuel a2 (depth + (1 : UInt32)) b0 ih2.2.1
                (hvs.mono hext12) (hB.mono hext12) (by omega)
              rcases hr3 : wmInstEnvGeneral wm envBase envLen epoch fuel a2 (depth + (1 : UInt32)) b0 with ⟨a3, b'⟩
              rw [hr3] at ih3; dsimp only at ih3 ⊢
              cases hs3 : isSentinel32 b' with
              | true =>
                simp only [↓reduceIte]
                exact ⟨hext12.trans ih3.1, ih3.2.1, fun h => by rw [hs3] at h; exact Bool.noConfusion h⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hb'D := ih3.2.2 hs3
                rw [hdSucc] at hb'D
                have hext123 := hext12.trans ih3.1
                cases hsame : (ty' == t0 && v' == v0 && b' == b0) with
                | true =>
                  simp only [↓reduceIte]
                  rw [Bool.and_eq_true, Bool.and_eq_true] at hsame
                  have hte := (beqU32_eq_true _ _).mp hsame.1.1
                  have hve := (beqU32_eq_true _ _).mp hsame.1.2
                  have hbe := (beqU32_eq_true _ _).mp hsame.2
                  subst hte; subst hve; subst hbe
                  have hTeq : T0.instantiateList vs depth.toNat = T0 := ExprDenotes.det hty'D (hT.mono ih1.1)
                  have hVeq : V0.instantiateList vs depth.toNat = V0 := ExprDenotes.det hv'D (hV.mono hext12)
                  have hBeq : B0.instantiateList vs (depth.toNat + 1) = B0 := ExprDenotes.det hb'D (hB.mono hext123)
                  refine ⟨hext123, ih3.2.1, fun _ => ?_⟩
                  rw [Expr.instantiateList, hTeq, hVeq, hBeq]
                  exact (ExprDenotes.letE hr ht ha0 ha1 hex hx0 hx1 hT hV hB).mono hext123
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hmk := mkLetE_spec a3 ty' v' b' epoch ih3.2.1 (hty'D.mono (ih2.1.trans ih3.1)) (hv'D.mono ih3.1) hb'D
                  rcases hma : a3.mkLetE ty' v' b' epoch with ⟨a4, r⟩
                  rw [hma] at hmk; dsimp only at hmk ⊢
                  exact ⟨hext123.trans hmk.1, hmk.2.1, fun hs => by
                    rw [Expr.instantiateList]; exact hmk.2.2 hs⟩
        | @proj _ sc0 ex0 fi0 s0 S0 hr ht ha0 ha1 hex hx0 hx1 hS =>
          have htag : infoTag (a.exprInfo e) = etagProj := ht
          rw [htag, ha0, ha1, hx0, hx1]
          simp only [show (etagProj == etagBVar) = false by decide,
            show (etagProj == etagApp) = false by decide,
            show (etagProj == etagLam) = false by decide,
            show (etagProj == etagForallE) = false by decide,
            show (etagProj == etagLetE) = false by decide,
            show (etagProj == etagProj) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have ih1 := wmInstEnvGeneral_sound wm envBase envLen epoch fuel a depth s0 hi hvs hS (by omega)
          rcases hr1 : wmInstEnvGeneral wm envBase envLen epoch fuel a depth s0 with ⟨a1, sub'⟩
          rw [hr1] at ih1; dsimp only at ih1 ⊢
          cases hs1 : isSentinel32 sub' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨ih1.1, ih1.2.1, fun h => by rw [hs1] at h; exact Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hsub'D := ih1.2.2 hs1
            cases hsame : (sub' == s0) with
            | true =>
              simp only [↓reduceIte]
              have hse := (beqU32_eq_true _ _).mp hsame
              subst hse
              have hSeq : S0.instantiateList vs depth.toNat = S0 := ExprDenotes.det hsub'D (hS.mono ih1.1)
              refine ⟨ih1.1, ih1.2.1, fun _ => ?_⟩
              rw [Expr.instantiateList, hSeq]
              exact (ExprDenotes.proj hr ht ha0 ha1 hex hx0 hx1 hS).mono ih1.1
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hmk := mkProj_spec a1 sc0 fi0 sub' epoch ih1.2.1 hsub'D
              rcases hma : a1.mkProj sc0 fi0 sub' epoch with ⟨a2, r⟩
              rw [hma] at hmk; dsimp only at hmk ⊢
              exact ⟨ih1.1.trans hmk.1, hmk.2.1, fun hs => by
                rw [Expr.instantiateList, ← ih1.1.env_eq_get]; exact hmk.2.2 hs⟩
        | fvar hr ht ha0 ha1 hty =>
          have htag : infoTag (a.exprInfo e) = etagFVar := ht
          rw [htag]; simp only [show (etagFVar == etagBVar) = false by decide,
            show (etagFVar == etagApp) = false by decide, show (etagFVar == etagLam) = false by decide,
            show (etagFVar == etagForallE) = false by decide, show (etagFVar == etagLetE) = false by decide,
            show (etagFVar == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => by rw [Expr.instantiateList]; exact .fvar hr ht ha0 ha1 hty⟩
        | sort hr ht ha0 hu =>
          have htag : infoTag (a.exprInfo e) = etagSort := ht
          rw [htag]; simp only [show (etagSort == etagBVar) = false by decide,
            show (etagSort == etagApp) = false by decide, show (etagSort == etagLam) = false by decide,
            show (etagSort == etagForallE) = false by decide, show (etagSort == etagLetE) = false by decide,
            show (etagSort == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => by rw [Expr.instantiateList]; exact .sort hr ht ha0 hu⟩
        | const0 hr ht ha0 =>
          have htag : infoTag (a.exprInfo e) = etagConst0 := ht
          rw [htag]; simp only [show (etagConst0 == etagBVar) = false by decide,
            show (etagConst0 == etagApp) = false by decide, show (etagConst0 == etagLam) = false by decide,
            show (etagConst0 == etagForallE) = false by decide, show (etagConst0 == etagLetE) = false by decide,
            show (etagConst0 == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => by rw [Expr.instantiateList]; exact .const0 hr ht ha0⟩
        | const1 hr ht ha0 ha1 hu =>
          have htag : infoTag (a.exprInfo e) = etagConst1 := ht
          rw [htag]; simp only [show (etagConst1 == etagBVar) = false by decide,
            show (etagConst1 == etagApp) = false by decide, show (etagConst1 == etagLam) = false by decide,
            show (etagConst1 == etagForallE) = false by decide, show (etagConst1 == etagLetE) = false by decide,
            show (etagConst1 == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => by rw [Expr.instantiateList]; exact .const1 hr ht ha0 ha1 hu⟩
        | const hr ht ha0 ha1 hsl hlen hus =>
          have htag : infoTag (a.exprInfo e) = etagConst := ht
          rw [htag]; simp only [show (etagConst == etagBVar) = false by decide,
            show (etagConst == etagApp) = false by decide, show (etagConst == etagLam) = false by decide,
            show (etagConst == etagForallE) = false by decide, show (etagConst == etagLetE) = false by decide,
            show (etagConst == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => by rw [Expr.instantiateList]; exact .const hr ht ha0 ha1 hsl hlen hus⟩
        | natImm hr ht ha0 ha1 =>
          have htag : infoTag (a.exprInfo e) = etagNatImm := ht
          rw [htag]; simp only [show (etagNatImm == etagBVar) = false by decide,
            show (etagNatImm == etagApp) = false by decide, show (etagNatImm == etagLam) = false by decide,
            show (etagNatImm == etagForallE) = false by decide, show (etagNatImm == etagLetE) = false by decide,
            show (etagNatImm == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => by rw [Expr.instantiateList]; exact .natImm hr ht ha0 ha1⟩
        | natBig hr ht ha0 hnat =>
          have htag : infoTag (a.exprInfo e) = etagNatBig := ht
          rw [htag]; simp only [show (etagNatBig == etagBVar) = false by decide,
            show (etagNatBig == etagApp) = false by decide, show (etagNatBig == etagLam) = false by decide,
            show (etagNatBig == etagForallE) = false by decide, show (etagNatBig == etagLetE) = false by decide,
            show (etagNatBig == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => by rw [Expr.instantiateList]; exact .natBig hr ht ha0 hnat⟩
        | strLit hr ht ha0 ha1 hstr =>
          have htag : infoTag (a.exprInfo e) = etagStrLit := ht
          rw [htag]; simp only [show (etagStrLit == etagBVar) = false by decide,
            show (etagStrLit == etagApp) = false by decide, show (etagStrLit == etagLam) = false by decide,
            show (etagStrLit == etagForallE) = false by decide, show (etagStrLit == etagLetE) = false by decide,
            show (etagStrLit == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => by rw [Expr.instantiateList]; exact .strLit hr ht ha0 ha1 hstr⟩

/-! ## 4. Fused `(lvlBuf + envExprs)` Instantiation Soundness -/

private theorem pwCodeSubstFromBuf_valid_in_ls (a : ConIxArena) (wm : WmArea)
    (lvlBase lvlLen pwCode : UInt32)
    (hv : pwCodeValid (pwCodeSubstFromBuf a wm lvlBase lvlLen pwCode) = true) :
    pwCodeValid pwCode = true := by
  unfold pwCodeSubstFromBuf at hv
  cases h1 : (pwCode == pwCodeNever) with
  | true => rw [(beqU32_eq_true _ _).mp h1]; decide
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hv
    cases h2 : (pwCode == pwCodeAlways) with
    | true => rw [(beqU32_eq_true _ _).mp h2]; decide
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hv
      cases h3 : pwCodeValid pwCode with
      | true => rfl
      | false => simp only [h3, Bool.not_false, ↓reduceIte] at hv; exact Bool.noConfusion hv

private theorem wmLvlSliceDenotes_mono {a a' : ConIxArena} (hext : ArenaExt a a')
    {wm : WmArea} {lvlBase lvlLen : UInt32} {us : List Level}
    (hus : WmLvlSliceDenotes a wm lvlBase lvlLen us) :
    WmLvlSliceDenotes a' wm lvlBase lvlLen us :=
  ⟨hus.1, hus.2.1, fun i hi => (hus.2.2 i hi).mono hext⟩

/-- Level-instantiation equivalence propagates across `instantiateList` on closed `vs`. -/
private theorem levelEquivExpr_instantiateList_ls :
    ∀ {E₁ E₂ : Expr .anon} (vs : List (Expr .anon)) (d : Nat),
      LevelEquivExpr E₁ E₂ →
      (∀ v ∈ vs, v.bvarBound = 0) →
      (∀ v ∈ vs, NoLetE v) →
      LevelEquivExpr (E₁.instantiateList vs d) (E₂.instantiateList vs d)
  | .bvar i, _, vs, d, .bvar, hcl, hnl => by
    by_cases hlt : i < d
    · rw [instantiateList_bvar_lt_ls hlt]; exact .bvar
    · by_cases hin : i - d < vs.length
      · rw [instantiateList_bvar_hit_closed_ls (by omega) hin (hcl _ (List.getElem_mem hin))]
        exact levelEquivExpr_refl_noLetE (hnl _ (List.getElem_mem hin))
      · rw [instantiateList_bvar_ge_ls (by omega) (by omega)]
        exact .bvar
  | _, _, _, _, .fvar hT, _, _ => by simp only [Expr.instantiateList]; exact .fvar hT
  | _, _, _, _, .sort hu, _, _ => by simp only [Expr.instantiateList]; exact .sort hu
  | _, _, _, _, .const hus, _, _ => by simp only [Expr.instantiateList]; exact .const hus
  | _, _, vs, d, .app hF hX, hcl, hnl => by
    simp only [Expr.instantiateList]
    exact .app (levelEquivExpr_instantiateList_ls vs d hF hcl hnl)
               (levelEquivExpr_instantiateList_ls vs d hX hcl hnl)
  | _, _, vs, d, .lam hD hB, hcl, hnl => by
    simp only [Expr.instantiateList]
    exact .lam (levelEquivExpr_instantiateList_ls vs d hD hcl hnl)
               (levelEquivExpr_instantiateList_ls vs (d + 1) hB hcl hnl)
  | _, _, vs, d, .forallE hD hB, hcl, hnl => by
    simp only [Expr.instantiateList]
    exact .forallE (levelEquivExpr_instantiateList_ls vs d hD hcl hnl)
                   (levelEquivExpr_instantiateList_ls vs (d + 1) hB hcl hnl)
  | _, _, _, _, .lit, _, _ => by simp only [Expr.instantiateList]; exact .lit
  | _, _, vs, d, .proj hS, hcl, hnl => by
    simp only [Expr.instantiateList]
    exact .proj (levelEquivExpr_instantiateList_ls vs d hS hcl hnl)

private theorem instantiateLevelParams_bvarBound :
    ∀ (e : Expr .anon) (ps : List LevelParam) (us : List Level),
      (e.instantiateLevelParams ps us).bvarBound = e.bvarBound
  | .bvar _, _, _ | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f x, ps, us => by
    simp [Expr.instantiateLevelParams, Expr.bvarBound,
      instantiateLevelParams_bvarBound f ps us, instantiateLevelParams_bvarBound x ps us]
  | .lam t b _, ps, us => by
    simp [Expr.instantiateLevelParams, Expr.bvarBound,
      instantiateLevelParams_bvarBound t ps us, instantiateLevelParams_bvarBound b ps us]
  | .forallE t b _, ps, us => by
    simp [Expr.instantiateLevelParams, Expr.bvarBound,
      instantiateLevelParams_bvarBound t ps us, instantiateLevelParams_bvarBound b ps us]
  | .letE t v b _, ps, us => by
    simp [Expr.instantiateLevelParams, Expr.bvarBound,
      instantiateLevelParams_bvarBound t ps us, instantiateLevelParams_bvarBound v ps us,
      instantiateLevelParams_bvarBound b ps us]
  | .proj _ _ s, ps, us => by
    simp [Expr.instantiateLevelParams, Expr.bvarBound, instantiateLevelParams_bvarBound s ps us]

/-- **Soundness of Fused Single-Pass `wmInstLvlAndEnv`:**
Preserves `ArenaExt` and `ArenaInv`, and whenever non-sentinel produces `E'` equivalent
(modulo `LevelEquivExpr`) to `(E.instantiateLevelParams (List.range us.length) us).instantiateList vs depth.toNat`! -/
theorem wmInstLvlAndEnv_sound (wm : WmArea) (lvlBase lvlLen envBase envLen epoch : UInt32)
    {us : List Level} {vs : List (Expr .anon)} :
    ∀ (fuel : Nat) (a : ConIxArena) (depth : UInt32) (e : ExprId) {E : Expr .anon},
      ArenaInv a →
      WmLvlSliceDenotes a wm lvlBase lvlLen us →
      WmEnvSliceDenotes a wm envBase envLen vs →
      (∀ v ∈ vs, NoLetE v) →
      ExprDenotes a e E → NoLetE E → depth.toNat + fuel < 2 ^ 32 →
      let (a', r) := wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel a depth e
      ArenaExt a a' ∧ ArenaInv a' ∧
      (isSentinel32 r = false →
        ∃ E', ExprDenotes a' r E' ∧
          LevelEquivExpr ((E.instantiateLevelParams (List.range us.length) us).instantiateList vs depth.toNat) E')
  | 0, a, _, _, _, hi, _, _, _, _, _, _ => by
    unfold wmInstLvlAndEnv; dsimp only
    exact ⟨ArenaExt.refl _, hi, fun h => by rw [isSentinel32_fallback_ls] at h; exact Bool.noConfusion h⟩
  | fuel + 1, a, depth, e, E, hi, hus, hvs, hvsNL, hE, hnl, hdBound => by
    unfold wmInstLvlAndEnv
    dsimp only
    have hvsCl : ∀ v ∈ vs, v.bvarBound = 0 := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      exact (hvs.2.2 k hk).2
    have hNoLP : (lvlLen != (0 : UInt32) && infoHasLP (a.exprInfo e)) = false →
        LevelEquivExpr (E.instantiateLevelParams (List.range us.length) us) E := by
      intro hf
      rw [Bool.and_eq_false_iff] at hf
      rcases hf with hl0 | hnlp
      · have hlen0 : us.length = 0 := by
          rw [hus.1]
          cases hbeq : (lvlLen == (0 : UInt32)) with
          | true => exact congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hbeq)
          | false => simp [bne, hbeq] at hl0
        have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen0
        subst hnil
        simp only [List.length_nil, List.range_zero, instantiateLevelParams_nil_noLet E hnl]
        exact levelEquivExpr_refl_noLetE hnl
      · exact exprNoLP_inst_levelEquiv hnl ((hi.metaOk hE).noLP hnlp) us
    have hNoBV : (envLen != (0 : UInt32) && !isExactClosedArena a e &&
        (infoBVarBound (a.exprInfo e) == bvarSat16 || u32Lt depth (infoBVarBound (a.exprInfo e)))) = false →
        (E.instantiateLevelParams (List.range us.length) us).instantiateList vs depth.toNat =
        E.instantiateLevelParams (List.range us.length) us := by
      intro hf
      rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff] at hf
      rcases hf with (he0 | hcl) | hbvb
      · have hlen0 : vs.length = 0 := by
          rw [hvs.1]
          cases hbeq : (envLen == (0 : UInt32)) with
          | true => exact congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hbeq)
          | false => simp [bne, hbeq] at he0
        have hnil : vs = [] := List.eq_nil_of_length_eq_zero hlen0
        subst hnil; exact instantiateList_nil_ls _ _
      · have hclT : isExactClosedArena a e = true := by
          cases hc : isExactClosedArena a e with
          | true => rfl
          | false => rw [hc] at hcl; exact Bool.noConfusion hcl
        have hbz := isExactClosedArena_bvarBound_zero hi hE hclT
        exact Expr.instantiateList_of_bvarBound_le _ _ _
          (by rw [instantiateLevelParams_bvarBound, hbz]; omega)
      · rw [Bool.or_eq_false_iff] at hbvb
        have hne : a.exprBVarBound e ≠ bvarSat16 := (beqU32_eq_false _ _).mp hbvb.1
        have hle : (a.exprBVarBound e).toNat ≤ depth.toNat := by
          by_cases h0 : depth.toNat < (a.exprBVarBound e).toNat
          · exfalso
            have hltT : u32Lt depth (infoBVarBound (a.exprInfo e)) = true :=
              (u32Lt_eq_true _ _).mpr h0
            rw [hltT] at hbvb
            exact Bool.noConfusion hbvb.2
          · omega
        have hbd : E.bvarBound ≤ depth.toNat := Nat.le_trans ((hi.metaOk hE).bvb hne) hle
        exact Expr.instantiateList_of_bvarBound_le _ _ _
          (by rw [instantiateLevelParams_bvarBound]; exact hbd)
    cases hLP : (lvlLen != (0 : UInt32) && infoHasLP (a.exprInfo e)) with
    | false =>
      cases hBV : (envLen != (0 : UInt32) && !isExactClosedArena a e &&
          (infoBVarBound (a.exprInfo e) == bvarSat16 || u32Lt depth (infoBVarBound (a.exprInfo e)))) with
      | false =>
        simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
        refine ⟨ArenaExt.refl _, hi, fun _ => ⟨E, hE, ?_⟩⟩
        rw [hNoBV hBV]; exact hNoLP hLP
      | true =>
        simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hge := wmInstEnvGeneral_sound wm envBase envLen epoch (fuel + 1) a depth e hi hvs hE hdBound
        rcases hgr : wmInstEnvGeneral wm envBase envLen epoch (fuel + 1) a depth e with ⟨a1, r⟩
        rw [hgr] at hge; dsimp only at hge ⊢
        exact ⟨hge.1, hge.2.1, fun hs => ⟨E.instantiateList vs depth.toNat, hge.2.2 hs,
          levelEquivExpr_instantiateList_ls vs depth.toNat (hNoLP hLP) hvsCl hvsNL⟩⟩
    | true =>
      cases hBV : (envLen != (0 : UInt32) && !isExactClosedArena a e &&
          (infoBVarBound (a.exprInfo e) == bvarSat16 || u32Lt depth (infoBVarBound (a.exprInfo e)))) with
      | false =>
        simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hli := exprInstLevels_sound wm lvlBase lvlLen epoch (fuel + 1) a e hi hus hE hnl
        rcases hlr : exprInstLevels wm lvlBase lvlLen epoch (fuel + 1) a e with ⟨a1, r⟩
        rw [hlr] at hli; dsimp only at hli ⊢
        refine ⟨hli.1, hli.2.1, fun hs => ?_⟩
        obtain ⟨E', hE'D, hEqv⟩ := hli.2.2 hs
        exact ⟨E', hE'D, by rw [hNoBV hBV]; exact hEqv⟩
      | true =>
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hdSucc : (depth + (1 : UInt32)).toNat = depth.toNat + 1 := by
          rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        cases hE with
        | @bvar _ idx hr ht ha0 =>
          have htag : infoTag (a.exprInfo e) = etagBVar := ht
          rw [htag, ha0]
          simp only [show (etagBVar == etagBVar) = true by decide, ↓reduceIte]
          cases hlt : u32Lt idx depth with
          | true =>
            simp only [↓reduceIte]
            refine ⟨ArenaExt.refl _, hi, fun _ => ⟨.bvar idx.toNat, .bvar hr ht ha0, ?_⟩⟩
            simp [Expr.instantiateLevelParams, instantiateList_bvar_lt_ls ((u32Lt_eq_true _ _).mp hlt)]
            exact .bvar
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hge : depth.toNat ≤ idx.toNat := by
              by_cases h0 : idx.toNat < depth.toNat
              · exfalso; rw [(u32Lt_eq_true _ _).mpr h0] at hlt; exact Bool.noConfusion hlt
              · omega
            have hsub : (idx - depth).toNat = idx.toNat - depth.toNat :=
              UInt32.toNat_sub_of_le idx depth (UInt32.le_iff_toNat_le.mpr hge)
            cases hrel : u32Lt (idx - depth) envLen with
            | true =>
              simp only [↓reduceIte]
              have hrelLt : idx.toNat - depth.toNat < vs.length := by
                rw [hvs.1, ← hsub]; exact (u32Lt_eq_true _ _).mp hrel
              have ⟨hrepD, hbv0⟩ := hvs.2.2 (idx.toNat - depth.toNat) hrelLt
              have hidx : UInt32.ofNat (idx.toNat - depth.toNat) = idx - depth := by
                rw [← hsub, UInt32.ofNat_toNat]
              have hrepDen : ExprDenotes a (wm.envAt (envBase + envLen - (1 : UInt32) - (idx - depth))) vs[idx.toNat - depth.toNat] :=
                hidx ▸ hrepD
              have hrepNL : NoLetE vs[idx.toNat - depth.toNat] := hvsNL _ (List.getElem_mem hrelLt)
              simp only [Expr.instantiateLevelParams, instantiateList_bvar_hit_closed_ls hge hrelLt hbv0]
              cases hfast : (depth == (0 : UInt32) || isExactClosedArena a (wm.envAt (envBase + envLen - (1 : UInt32) - (idx - depth)))) with
              | true =>
                simp only [↓reduceIte]
                exact ⟨ArenaExt.refl _, hi, fun _ => ⟨_, hrepDen, levelEquivExpr_refl_noLetE hrepNL⟩⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hlift := wmLiftBVar_sound depth epoch fuel a (0 : UInt32) _ hi hrepDen (by change 0 + fuel < 2 ^ 32; omega)
                rcases hlr : wmLiftBVar depth epoch fuel a (0 : UInt32) _ with ⟨a1, r⟩
                rw [hlr] at hlift; dsimp only at hlift ⊢
                refine ⟨hlift.1, hlift.2.1, fun hs => ⟨_, ?_, levelEquivExpr_refl_noLetE hrepNL⟩⟩
                have hD1 : ExprDenotes a1 r (Expr.liftLooseBVars depth.toNat 0 vs[idx.toNat - depth.toNat]) := hlift.2.2 hs
                rwa [Expr.liftLooseBVars_of_bvarBound_le _ _ 0 (by omega)] at hD1
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hout : envLen.toNat ≤ idx.toNat - depth.toNat := by
                by_cases h0 : (idx - depth).toNat < envLen.toNat
                · exfalso; rw [(u32Lt_eq_true _ _).mpr h0] at hrel; exact Bool.noConfusion hrel
                · omega
              have houtV : vs.length ≤ idx.toNat - depth.toNat := by rw [hvs.1]; exact hout
              have hsub2 : (idx - envLen).toNat = idx.toNat - vs.length := by
                rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), hvs.1]
              have hmk := mkBVar_spec a (idx - envLen) epoch hi
              rcases hmb : a.mkBVar (idx - envLen) epoch with ⟨a1, r⟩
              rw [hmb] at hmk; dsimp only at hmk ⊢
              refine ⟨hmk.1, hmk.2.1, fun hs => ⟨.bvar (idx.toNat - vs.length), ?_, ?_⟩⟩
              · rw [← hsub2]; exact hmk.2.2 hs
              · simp only [Expr.instantiateLevelParams, instantiateList_bvar_ge_ls hge houtV]
                exact .bvar
        | @app _ f0 x0 F0 X0 hr ht ha0 ha1 hF hX =>
          have htag : infoTag (a.exprInfo e) = etagApp := ht
          rw [htag, ha0, ha1]
          simp only [show (etagApp == etagBVar) = false by decide,
            show (etagApp == etagApp) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have ih1 := wmInstLvlAndEnv_sound wm lvlBase lvlLen envBase envLen epoch fuel a depth f0
            hi hus hvs hvsNL hF hnl.1 (by omega)
          rcases hr1 : wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel a depth f0 with ⟨a1, f'⟩
          rw [hr1] at ih1; dsimp only at ih1 ⊢
          cases hs1 : isSentinel32 f' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨ih1.1, ih1.2.1, fun h => by rw [hs1] at h; exact Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨F', hF'D, hF'Eq⟩ := ih1.2.2 hs1
            have ih2 := wmInstLvlAndEnv_sound wm lvlBase lvlLen envBase envLen epoch fuel a1 depth x0
              ih1.2.1 (wmLvlSliceDenotes_mono ih1.1 hus) (hvs.mono ih1.1) hvsNL (hX.mono ih1.1) hnl.2 (by omega)
            rcases hr2 : wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel a1 depth x0 with ⟨a2, x'⟩
            rw [hr2] at ih2; dsimp only at ih2 ⊢
            cases hs2 : isSentinel32 x' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨ih1.1.trans ih2.1, ih2.2.1, fun h => by rw [hs2] at h; exact Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨X', hX'D, hX'Eq⟩ := ih2.2.2 hs2
              cases hsame : (f' == f0 && x' == x0) with
              | true =>
                simp only [↓reduceIte]
                have ⟨hfeq, hxeq⟩ := (Bool.and_eq_true _ _).mp hsame
                have hfe := (beqU32_eq_true _ _).mp hfeq
                have hxe := (beqU32_eq_true _ _).mp hxeq
                subst hfe; subst hxe
                have hFeq : F' = F0 := ExprDenotes.det hF'D (hF.mono ih1.1)
                have hXeq : X' = X0 := ExprDenotes.det hX'D (hX.mono (ih1.1.trans ih2.1))
                subst hFeq; subst hXeq
                refine ⟨ih1.1.trans ih2.1, ih2.2.1, fun _ =>
                  ⟨.app F' X', (ExprDenotes.app hr ht ha0 ha1 hF hX).mono (ih1.1.trans ih2.1), ?_⟩⟩
                simp only [Expr.instantiateLevelParams, Expr.instantiateList]
                exact .app hF'Eq hX'Eq
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hmk := mkApp_spec a2 f' x' epoch ih2.2.1 (hF'D.mono ih2.1) hX'D
                rcases hma : a2.mkApp f' x' epoch with ⟨a3, r⟩
                rw [hma] at hmk; dsimp only at hmk ⊢
                refine ⟨(ih1.1.trans ih2.1).trans hmk.1, hmk.2.1, fun hs =>
                  ⟨.app F' X', hmk.2.2 hs, ?_⟩⟩
                simp only [Expr.instantiateLevelParams, Expr.instantiateList]
                exact .app hF'Eq hX'Eq
        | @lam _ d0 b0 D0 B0 hr ht ha0 ha1 hD hB =>
          have htag : infoTag (a.exprInfo e) = etagLam := ht
          rw [htag, ha0, ha1]
          simp only [show (etagLam == etagBVar) = false by decide,
            show (etagLam == etagApp) = false by decide, show (etagLam == etagLam) = true by decide,
            Bool.false_eq_true, ↓reduceIte]
          have ih1 := wmInstLvlAndEnv_sound wm lvlBase lvlLen envBase envLen epoch fuel a depth d0
            hi hus hvs hvsNL hD hnl.1 (by omega)
          rcases hr1 : wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel a depth d0 with ⟨a1, ty'⟩
          rw [hr1] at ih1; dsimp only at ih1 ⊢
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨ih1.1, ih1.2.1, fun h => by rw [hs1] at h; exact Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨D', hD'D, hD'Eq⟩ := ih1.2.2 hs1
            have ih2 := wmInstLvlAndEnv_sound wm lvlBase lvlLen envBase envLen epoch fuel a1 (depth + (1 : UInt32)) b0
              ih1.2.1 (wmLvlSliceDenotes_mono ih1.1 hus) (hvs.mono ih1.1) hvsNL (hB.mono ih1.1) hnl.2 (by omega)
            rcases hr2 : wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel a1 (depth + (1 : UInt32)) b0 with ⟨a2, b'⟩
            rw [hr2] at ih2; dsimp only at ih2 ⊢
            cases hs2 : isSentinel32 b' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨ih1.1.trans ih2.1, ih2.2.1, fun h => by rw [hs2] at h; exact Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨B', hB'D, hB'Eq⟩ := ih2.2.2 hs2
              rw [hdSucc] at hB'Eq
              let pw := infoPwCode (a.exprInfo e)
              let pw' := pwCodeSubstFromBuf a2 wm lvlBase lvlLen pw
              cases hval : pwCodeValid pw' with
              | false =>
                simp only [Bool.not_false, ↓reduceIte]
                exact ⟨ih1.1.trans ih2.1, ih2.2.1, fun h => by rw [isSentinel32_fallback_ls] at h; exact Bool.noConfusion h⟩
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hpwIn : pwCodeValid pw = true := pwCodeSubstFromBuf_valid_in_ls _ _ _ _ _ hval
                have hpwEq : decodePwCode8 pw' = Level.substPW (List.range us.length) us (decodePwCode8 pw) :=
                  pwCodeSubstFromBuf_sound a2 wm lvlBase lvlLen pw ih2.2.1.lvlInv (wmLvlSliceDenotes_mono (ih1.1.trans ih2.1) hus) hpwIn hval
                cases hsame : (ty' == d0 && b' == b0 && pw' == pw) with
                | true =>
                  simp only [↓reduceIte]
                  rw [Bool.and_eq_true, Bool.and_eq_true] at hsame
                  have hte := (beqU32_eq_true _ _).mp hsame.1.1
                  have hbe := (beqU32_eq_true _ _).mp hsame.1.2
                  have hpwe := (beqU32_eq_true _ _).mp hsame.2
                  subst hte; subst hbe
                  have hDeq : D' = D0 := ExprDenotes.det hD'D (hD.mono ih1.1)
                  have hBeq : B' = B0 := ExprDenotes.det hB'D (hB.mono (ih1.1.trans ih2.1))
                  subst hDeq; subst hBeq
                  have hpwSame : Level.substPW (List.range us.length) us (decodePwCode8 (a.exprPwCode e)) = decodePwCode8 pw := by
                    change Level.substPW (List.range us.length) us (decodePwCode8 pw) = decodePwCode8 pw
                    rw [← hpwEq, hpwe]
                  refine ⟨ih1.1.trans ih2.1, ih2.2.1, fun _ =>
                    ⟨.lam D' B' { pw := decodePwCode8 pw },
                     (ExprDenotes.lam hr ht ha0 ha1 hD hB).mono (ih1.1.trans ih2.1), ?_⟩⟩
                  simp only [Expr.instantiateLevelParams, Expr.instantiateList]
                  rw [hpwSame]
                  exact .lam hD'Eq hB'Eq
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hmk := mkLam_spec a2 ty' b' pw' epoch ih2.2.1 (hD'D.mono ih2.1) hB'D (pwCodeValid_lt_256 hval)
                  rcases hma : a2.mkLam ty' b' pw' epoch with ⟨a3, r⟩
                  rw [hma] at hmk; dsimp only at hmk ⊢
                  refine ⟨(ih1.1.trans ih2.1).trans hmk.1, hmk.2.1, fun hs =>
                    ⟨.lam D' B' { pw := decodePwCode8 pw' }, hmk.2.2 hs, ?_⟩⟩
                  simp only [Expr.instantiateLevelParams, Expr.instantiateList]
                  have hpwEq' : Level.substPW (List.range us.length) us (decodePwCode8 (a.exprPwCode e)) = decodePwCode8 pw' :=
                    hpwEq.symm
                  rw [hpwEq']
                  exact .lam hD'Eq hB'Eq
        | @forallE _ d0 b0 D0 B0 hr ht ha0 ha1 hD hB =>
          have htag : infoTag (a.exprInfo e) = etagForallE := ht
          rw [htag, ha0, ha1]
          simp only [show (etagForallE == etagBVar) = false by decide,
            show (etagForallE == etagApp) = false by decide,
            show (etagForallE == etagLam) = false by decide,
            show (etagForallE == etagForallE) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have ih1 := wmInstLvlAndEnv_sound wm lvlBase lvlLen envBase envLen epoch fuel a depth d0
            hi hus hvs hvsNL hD hnl.1 (by omega)
          rcases hr1 : wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel a depth d0 with ⟨a1, ty'⟩
          rw [hr1] at ih1; dsimp only at ih1 ⊢
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨ih1.1, ih1.2.1, fun h => by rw [hs1] at h; exact Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨D', hD'D, hD'Eq⟩ := ih1.2.2 hs1
            have ih2 := wmInstLvlAndEnv_sound wm lvlBase lvlLen envBase envLen epoch fuel a1 (depth + (1 : UInt32)) b0
              ih1.2.1 (wmLvlSliceDenotes_mono ih1.1 hus) (hvs.mono ih1.1) hvsNL (hB.mono ih1.1) hnl.2 (by omega)
            rcases hr2 : wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel a1 (depth + (1 : UInt32)) b0 with ⟨a2, b'⟩
            rw [hr2] at ih2; dsimp only at ih2 ⊢
            cases hs2 : isSentinel32 b' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨ih1.1.trans ih2.1, ih2.2.1, fun h => by rw [hs2] at h; exact Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨B', hB'D, hB'Eq⟩ := ih2.2.2 hs2
              rw [hdSucc] at hB'Eq
              let pw := infoPwCode (a.exprInfo e)
              let pw' := pwCodeSubstFromBuf a2 wm lvlBase lvlLen pw
              cases hval : pwCodeValid pw' with
              | false =>
                simp only [Bool.not_false, ↓reduceIte]
                exact ⟨ih1.1.trans ih2.1, ih2.2.1, fun h => by rw [isSentinel32_fallback_ls] at h; exact Bool.noConfusion h⟩
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hpwIn : pwCodeValid pw = true := pwCodeSubstFromBuf_valid_in_ls _ _ _ _ _ hval
                have hpwEq : decodePwCode8 pw' = Level.substPW (List.range us.length) us (decodePwCode8 pw) :=
                  pwCodeSubstFromBuf_sound a2 wm lvlBase lvlLen pw ih2.2.1.lvlInv (wmLvlSliceDenotes_mono (ih1.1.trans ih2.1) hus) hpwIn hval
                cases hsame : (ty' == d0 && b' == b0 && pw' == pw) with
                | true =>
                  simp only [↓reduceIte]
                  rw [Bool.and_eq_true, Bool.and_eq_true] at hsame
                  have hte := (beqU32_eq_true _ _).mp hsame.1.1
                  have hbe := (beqU32_eq_true _ _).mp hsame.1.2
                  have hpwe := (beqU32_eq_true _ _).mp hsame.2
                  subst hte; subst hbe
                  have hDeq : D' = D0 := ExprDenotes.det hD'D (hD.mono ih1.1)
                  have hBeq : B' = B0 := ExprDenotes.det hB'D (hB.mono (ih1.1.trans ih2.1))
                  subst hDeq; subst hBeq
                  have hpwSame : Level.substPW (List.range us.length) us (decodePwCode8 (a.exprPwCode e)) = decodePwCode8 pw := by
                    change Level.substPW (List.range us.length) us (decodePwCode8 pw) = decodePwCode8 pw
                    rw [← hpwEq, hpwe]
                  refine ⟨ih1.1.trans ih2.1, ih2.2.1, fun _ =>
                    ⟨.forallE D' B' { pw := decodePwCode8 pw },
                     (ExprDenotes.forallE hr ht ha0 ha1 hD hB).mono (ih1.1.trans ih2.1), ?_⟩⟩
                  simp only [Expr.instantiateLevelParams, Expr.instantiateList]
                  rw [hpwSame]
                  exact .forallE hD'Eq hB'Eq
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hmk := mkForallE_spec a2 ty' b' pw' epoch ih2.2.1 (hD'D.mono ih2.1) hB'D (pwCodeValid_lt_256 hval)
                  rcases hma : a2.mkForallE ty' b' pw' epoch with ⟨a3, r⟩
                  rw [hma] at hmk; dsimp only at hmk ⊢
                  refine ⟨(ih1.1.trans ih2.1).trans hmk.1, hmk.2.1, fun hs =>
                    ⟨.forallE D' B' { pw := decodePwCode8 pw' }, hmk.2.2 hs, ?_⟩⟩
                  simp only [Expr.instantiateLevelParams, Expr.instantiateList]
                  have hpwEq' : Level.substPW (List.range us.length) us (decodePwCode8 (a.exprPwCode e)) = decodePwCode8 pw' :=
                    hpwEq.symm
                  rw [hpwEq']
                  exact .forallE hD'Eq hB'Eq
        | @proj _ sc0 ex0 fi0 s0 S0 hr ht ha0 ha1 hex hx0 hx1 hS =>
          have htag : infoTag (a.exprInfo e) = etagProj := ht
          rw [htag, ha0, ha1, hx0, hx1]
          simp only [show (etagProj == etagBVar) = false by decide,
            show (etagProj == etagApp) = false by decide,
            show (etagProj == etagLam) = false by decide,
            show (etagProj == etagForallE) = false by decide,
            show (etagProj == etagLetE) = false by decide,
            show (etagProj == etagProj) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have ih1 := wmInstLvlAndEnv_sound wm lvlBase lvlLen envBase envLen epoch fuel a depth s0
            hi hus hvs hvsNL hS hnl (by omega)
          rcases hr1 : wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel a depth s0 with ⟨a1, sub'⟩
          rw [hr1] at ih1; dsimp only at ih1 ⊢
          cases hs1 : isSentinel32 sub' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨ih1.1, ih1.2.1, fun h => by rw [hs1] at h; exact Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨S', hS'D, hS'Eq⟩ := ih1.2.2 hs1
            cases hsame : (sub' == s0) with
            | true =>
              simp only [↓reduceIte]
              have hse := (beqU32_eq_true _ _).mp hsame
              subst hse
              have hSeq : S' = S0 := ExprDenotes.det hS'D (hS.mono ih1.1)
              subst hSeq
              refine ⟨ih1.1, ih1.2.1, fun _ =>
                ⟨.proj _ _ S', (ExprDenotes.proj hr ht ha0 ha1 hex hx0 hx1 hS).mono ih1.1, ?_⟩⟩
              simp only [Expr.instantiateLevelParams, Expr.instantiateList]
              exact .proj hS'Eq
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hmk := mkProj_spec a1 sc0 fi0 sub' epoch ih1.2.1 hS'D
              rcases hma : a1.mkProj sc0 fi0 sub' epoch with ⟨a2, r⟩
              rw [hma] at hmk; dsimp only at hmk ⊢
              refine ⟨ih1.1.trans hmk.1, hmk.2.1, fun hs =>
                ⟨.proj (a.env.keyOfCid sc0) fi0.toNat S', ?_, ?_⟩⟩
              · have hD := hmk.2.2 hs; rwa [ih1.1.env_eq_get] at hD
              · simp only [Expr.instantiateLevelParams, Expr.instantiateList]
                exact .proj hS'Eq
        | letE _ _ _ _ _ _ _ _ _ _ => exact False.elim hnl
        | fvar hr ht ha0 ha1 hty =>
          have htag : infoTag (a.exprInfo e) = etagFVar := ht
          rw [htag]
          simp only [show (etagFVar == etagBVar) = false by decide,
            show (etagFVar == etagApp) = false by decide, show (etagFVar == etagLam) = false by decide,
            show (etagFVar == etagForallE) = false by decide, show (etagFVar == etagLetE) = false by decide,
            show (etagFVar == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          simpa only [Expr.instantiateLevelParams, Expr.instantiateList] using
            exprInstLevels_sound wm lvlBase lvlLen epoch (fuel + 1) a e hi hus (.fvar hr ht ha0 ha1 hty) hnl
        | sort hr ht ha0 hu =>
          have htag : infoTag (a.exprInfo e) = etagSort := ht
          rw [htag]
          simp only [show (etagSort == etagBVar) = false by decide,
            show (etagSort == etagApp) = false by decide, show (etagSort == etagLam) = false by decide,
            show (etagSort == etagForallE) = false by decide, show (etagSort == etagLetE) = false by decide,
            show (etagSort == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          simpa only [Expr.instantiateLevelParams, Expr.instantiateList] using
            exprInstLevels_sound wm lvlBase lvlLen epoch (fuel + 1) a e hi hus (.sort hr ht ha0 hu) hnl
        | const0 hr ht ha0 =>
          have htag : infoTag (a.exprInfo e) = etagConst0 := ht
          rw [htag]
          simp only [show (etagConst0 == etagBVar) = false by decide,
            show (etagConst0 == etagApp) = false by decide, show (etagConst0 == etagLam) = false by decide,
            show (etagConst0 == etagForallE) = false by decide, show (etagConst0 == etagLetE) = false by decide,
            show (etagConst0 == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          simpa only [Expr.instantiateLevelParams, Expr.instantiateList] using
            exprInstLevels_sound wm lvlBase lvlLen epoch (fuel + 1) a e hi hus (.const0 hr ht ha0) hnl
        | const1 hr ht ha0 ha1 hu =>
          have htag : infoTag (a.exprInfo e) = etagConst1 := ht
          rw [htag]
          simp only [show (etagConst1 == etagBVar) = false by decide,
            show (etagConst1 == etagApp) = false by decide, show (etagConst1 == etagLam) = false by decide,
            show (etagConst1 == etagForallE) = false by decide, show (etagConst1 == etagLetE) = false by decide,
            show (etagConst1 == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          simpa only [Expr.instantiateLevelParams, Expr.instantiateList] using
            exprInstLevels_sound wm lvlBase lvlLen epoch (fuel + 1) a e hi hus (.const1 hr ht ha0 ha1 hu) hnl
        | const hr ht ha0 ha1 hsl hlen husE =>
          have htag : infoTag (a.exprInfo e) = etagConst := ht
          rw [htag]
          simp only [show (etagConst == etagBVar) = false by decide,
            show (etagConst == etagApp) = false by decide, show (etagConst == etagLam) = false by decide,
            show (etagConst == etagForallE) = false by decide, show (etagConst == etagLetE) = false by decide,
            show (etagConst == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          simpa only [Expr.instantiateLevelParams, Expr.instantiateList] using
            exprInstLevels_sound wm lvlBase lvlLen epoch (fuel + 1) a e hi hus (.const hr ht ha0 ha1 hsl hlen husE) hnl
        | natImm hr ht ha0 ha1 =>
          have htag : infoTag (a.exprInfo e) = etagNatImm := ht
          rw [htag]
          simp only [show (etagNatImm == etagBVar) = false by decide,
            show (etagNatImm == etagApp) = false by decide, show (etagNatImm == etagLam) = false by decide,
            show (etagNatImm == etagForallE) = false by decide, show (etagNatImm == etagLetE) = false by decide,
            show (etagNatImm == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          simpa only [Expr.instantiateLevelParams, Expr.instantiateList] using
            exprInstLevels_sound wm lvlBase lvlLen epoch (fuel + 1) a e hi hus (.natImm hr ht ha0 ha1) hnl
        | natBig hr ht ha0 hnat =>
          have htag : infoTag (a.exprInfo e) = etagNatBig := ht
          rw [htag]
          simp only [show (etagNatBig == etagBVar) = false by decide,
            show (etagNatBig == etagApp) = false by decide, show (etagNatBig == etagLam) = false by decide,
            show (etagNatBig == etagForallE) = false by decide, show (etagNatBig == etagLetE) = false by decide,
            show (etagNatBig == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          simpa only [Expr.instantiateLevelParams, Expr.instantiateList] using
            exprInstLevels_sound wm lvlBase lvlLen epoch (fuel + 1) a e hi hus (.natBig hr ht ha0 hnat) hnl
        | strLit hr ht ha0 ha1 hstr =>
          have htag : infoTag (a.exprInfo e) = etagStrLit := ht
          rw [htag]
          simp only [show (etagStrLit == etagBVar) = false by decide,
            show (etagStrLit == etagApp) = false by decide, show (etagStrLit == etagLam) = false by decide,
            show (etagStrLit == etagForallE) = false by decide, show (etagStrLit == etagLetE) = false by decide,
            show (etagStrLit == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          simpa only [Expr.instantiateLevelParams, Expr.instantiateList] using
            exprInstLevels_sound wm lvlBase lvlLen epoch (fuel + 1) a e hi hus (.strLit hr ht ha0 ha1 hstr) hnl

/-! ## 5. `LazyTypeClo` Denotation, `lazySpineStep_sound`, & `Ix.Kernel.Rules.Infer` Spine Soundness -/

/-- Denotation of a `LazyTypeClo` over `a` and `wm`:
`clo` represents the substituted type `T = (rawE.instantiateLevelParams (0..us.length-1) us).instantiateList vs 0`! -/
def LazyTypeClo.Denotes (a : ConIxArena) (wm : WmArea) (clo : LazyTypeClo)
    (T : Expr .anon) : Prop :=
  ∃ (rawE : Expr .anon) (us : List Level) (vs : List (Expr .anon)),
    ExprDenotes a clo.typeExpr rawE ∧
    NoLetE rawE ∧
    WmLvlSliceDenotes a wm clo.lvlBase clo.lvlLen us ∧
    WmEnvSliceDenotes a wm clo.envBase clo.envLen vs ∧
    (∀ v ∈ vs, NoLetE v) ∧
    T = (rawE.instantiateLevelParams (List.range us.length) us).instantiateList vs 0

theorem LazyTypeClo.Denotes.mono {a a' : ConIxArena} (hext : ArenaExt a a')
    {wm : WmArea} {clo : LazyTypeClo} {T : Expr .anon}
    (h : LazyTypeClo.Denotes a wm clo T) : LazyTypeClo.Denotes a' wm clo T := by
  obtain ⟨rawE, us, vs, hD, hNL, hus, hvs, hvsNL, hT⟩ := h
  exact ⟨rawE, us, vs, hD.mono hext, hNL, wmLvlSliceDenotes_mono hext hus, hvs.mono hext, hvsNL, hT⟩

/-- Soundness of `LazyTypeClo.materialize`: preserves `ArenaExt`, `ArenaInv`, and produces
`T'` with `LevelEquivExpr T T'`! -/
theorem LazyTypeClo.materialize_sound {a : ConIxArena} {wm : WmArea} {clo : LazyTypeClo}
    {T : Expr .anon} (epoch : UInt32) (fuel : Nat)
    (hi : ArenaInv a) (hclo : LazyTypeClo.Denotes a wm clo T) (hfuel : fuel < 2 ^ 32) :
    let (a', r) := clo.materialize a wm epoch fuel
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isSentinel32 r = false → ∃ T', ExprDenotes a' r T' ∧ LevelEquivExpr T T') := by
  obtain ⟨rawE, us, vs, hD, hNL, hus, hvs, hvsNL, hT⟩ := hclo
  unfold LazyTypeClo.materialize
  have h := wmInstLvlAndEnv_sound wm clo.lvlBase clo.lvlLen clo.envBase clo.envLen epoch
    fuel a (0 : UInt32) clo.typeExpr hi hus hvs hvsNL hD hNL (by simpa using hfuel)
  rcases hrun : wmInstLvlAndEnv wm clo.lvlBase clo.lvlLen clo.envBase clo.envLen epoch
      fuel a (0 : UInt32) clo.typeExpr with ⟨a', r⟩
  rw [hrun] at h; dsimp only at h ⊢
  refine ⟨h.1, h.2.1, fun hs => ?_⟩
  obtain ⟨T', hT'D, hEqv⟩ := h.2.2 hs
  rw [hT]; exact ⟨T', hT'D, hEqv⟩

/-- Exact codomain-advance algebraic identity (`Expr.instantiateList_cons`):
pushing `arg` onto `wm.envExprs` (replacing `codBody` with `envLen + 1`) represents the
**exact** substituted codomain `cod.instantiate1 arg 0` with ZERO intermediate `Π`-node allocation! -/
theorem lazySpine_advance_codomain_eq
    (rawBody : Expr .anon) (us : List Level) (vs : List (Expr .anon)) (arg : Expr .anon) :
    ((rawBody.instantiateLevelParams (List.range us.length) us).instantiateList vs 1).instantiate1 arg 0 =
    (rawBody.instantiateLevelParams (List.range us.length) us).instantiateList (arg :: vs) 0 :=
  (Expr.instantiateList_cons vs (rawBody.instantiateLevelParams (List.range us.length) us) arg 0).symm

/-- Pushing one closed argument onto `wm.envExprs` extends `WmEnvSliceDenotes` from `vs` to `Arg :: vs`! -/
private theorem wmEnvSliceDenotes_pushEnv {a : ConIxArena} {wm wm' : WmArea}
    {envBase envLen arg : UInt32} {vs : List (Expr .anon)} {Arg : Expr .anon}
    (hwm : wm.WellFormed)
    (hvs : WmEnvSliceDenotes a wm envBase envLen vs)
    (hSp : envBase.toNat + envLen.toNat = wm.envSp.toNat)
    (hArg : ExprDenotes a arg Arg) (hArgCl : Arg.bvarBound = 0)
    (hPush : wm.pushEnv arg = (wm', true)) :
    WmEnvSliceDenotes a wm' envBase (envLen + (1 : UInt32)) (Arg :: vs) := by
  have hps := WmArea.pushEnv_spec hwm arg
  rw [hPush] at hps; dsimp only at hps
  obtain ⟨hwm', _, _, _, hCapEq, _, _, _, _, _, _, _, _, _, hPushOk⟩ := hps
  obtain ⟨hSp', hAtTop, hAtOld⟩ := hPushOk rfl
  have h1Nat : (1 : UInt32).toNat = 1 := rfl
  have hLenVs : vs.length = envLen.toNat := hvs.1
  have hSpSuccLt : wm.envSp.toNat + 1 < 2 ^ 32 := by
    have hle := hwm'.2.2.1
    rw [hSp', hCapEq] at hle
    have := wm.envCap.toNat_lt
    omega
  have hLenAdd : (envLen + (1 : UInt32)).toNat = envLen.toNat + 1 := by
    rw [UInt32.toNat_add, h1Nat, Nat.mod_eq_of_lt (by omega)]
  have hBaseLen : (envBase + (envLen + (1 : UInt32)) - (1 : UInt32)).toNat = wm.envSp.toNat := by
    have h1 : (envBase + (envLen + (1 : UInt32))).toNat = wm.envSp.toNat + 1 := by
      rw [UInt32.toNat_add, hLenAdd, Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [h1, h1Nat]; omega)), h1, h1Nat]
    omega
  have hU32Eq : ∀ x y : UInt32, x.toNat = y.toNat → x = y := fun x y h => by
    cases x; cases y; congr; exact BitVec.eq_of_toNat_eq h
  refine ⟨by simp [hvs.1, hLenAdd], by omega, fun k hk => ?_⟩
  cases k with
  | zero =>
    have hIdx : envBase + (envLen + (1 : UInt32)) - (1 : UInt32) - UInt32.ofNat 0 = wm.envSp := by
      apply hU32Eq
      rw [show UInt32.ofNat 0 = (0 : UInt32) from rfl, UInt32.sub_zero, hBaseLen]
    rw [hIdx, hAtTop]
    exact ⟨hArg, hArgCl⟩
  | succ k' =>
    have hk' : k' < vs.length := by simp at hk; omega
    have h1 : (envBase + envLen).toNat = wm.envSp.toNat := by
      rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : (envBase + envLen - (1 : UInt32)).toNat = wm.envSp.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [h1, h1Nat]; omega)), h1, h1Nat]
    have hk'Lt : k' < 2 ^ 32 := by have := wm.envSp.toNat_lt; omega
    have hk1Lt : k' + 1 < 2 ^ 32 := by have := wm.envSp.toNat_lt; omega
    have hk1ToNat : (UInt32.ofNat (k' + 1)).toNat = k' + 1 := UInt32.toNat_ofNat_of_lt hk1Lt
    have hk'ToNat : (UInt32.ofNat k').toNat = k' := UInt32.toNat_ofNat_of_lt hk'Lt
    have hsubL : (envBase + (envLen + (1 : UInt32)) - (1 : UInt32) - UInt32.ofNat (k' + 1)).toNat =
        wm.envSp.toNat - (k' + 1) := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hBaseLen, hk1ToNat]; omega)),
        hBaseLen, hk1ToNat]
    have hsubR : (envBase + envLen - (1 : UInt32) - UInt32.ofNat k').toNat =
        wm.envSp.toNat - 1 - k' := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [h2, hk'ToNat]; omega)),
        h2, hk'ToNat]
    have hOldIdx : envBase + (envLen + (1 : UInt32)) - (1 : UInt32) - UInt32.ofNat (k' + 1) =
        envBase + envLen - (1 : UInt32) - UInt32.ofNat k' := by
      apply hU32Eq; rw [hsubL, hsubR]; omega
    have hLtSp : (envBase + envLen - (1 : UInt32) - UInt32.ofNat k').toNat < wm.envSp.toNat := by
      rw [hsubR]; omega
    rw [hOldIdx, hAtOld _ hLtSp]
    exact hvs.2.2 k' hk'

/-- **Single-Step Soundness of `lazySpineStep` (`lazySpineStep_sound`):**
Every non-fallback outcome of `lazySpineStep isIO epoch instFuel a wm clo arg` preserves
`ArenaExt`, `ArenaInv`, and `WmArea.WellFormed`, and satisfies:
* `.needWhnf matTy`: `matTy` denotes `T'` with `LevelEquivExpr T T'`;
* `.skipArg nextClo`: `isIO = true`, `T = .forallE dom cod bm`, `bm.pw = .never`, and
  `nextClo` denotes `cod.instantiate1 Arg 0`!
* `.needArgCheck domMat argOut nextClo`: `argOut = arg`, `T = .forallE dom cod bm`,
  `domMat` denotes `dom'` with `LevelEquivExpr dom dom'`, and `nextClo` denotes
  `cod.instantiate1 Arg 0`! -/
theorem lazySpineStep_sound (isIO : Bool) (epoch : UInt32) (instFuel : Nat)
    {a : ConIxArena} {wm : WmArea} {clo : LazyTypeClo} {arg : ExprId}
    {T Arg : Expr .anon}
    (hi : ArenaInv a) (hwm : wm.WellFormed)
    (hclo : LazyTypeClo.Denotes a wm clo T)
    (hSp : clo.envBase.toNat + clo.envLen.toNat = wm.envSp.toNat)
    (hLvlSp : clo.lvlBase.toNat ≤ wm.lvlSp.toNat)
    (hArg : ExprDenotes a arg Arg) (hArgCl : Arg.bvarBound = 0) (hArgNL : NoLetE Arg)
    (hfuel : instFuel < 2 ^ 32) :
    let (a', wm', res) := lazySpineStep isIO epoch instFuel a wm clo arg
    ArenaExt a a' ∧ ArenaInv a' ∧ wm'.WellFormed ∧
    match res with
    | .fallback => True
    | .needWhnf matTy => ∃ T', ExprDenotes a' matTy T' ∧ LevelEquivExpr T T'
    | .skipArg nextClo =>
        isIO = true ∧
        ∃ dom cod bm, T = .forallE dom cod bm ∧ bm.pw = .never ∧
          LazyTypeClo.Denotes a' wm' nextClo (cod.instantiate1 Arg 0)
    | .needArgCheck domMat argOut nextClo =>
        argOut = arg ∧
        ∃ dom cod bm dom', T = .forallE dom cod bm ∧
          ExprDenotes a' domMat dom' ∧ LevelEquivExpr dom dom' ∧
          LazyTypeClo.Denotes a' wm' nextClo (cod.instantiate1 Arg 0) := by
  unfold lazySpineStep
  cases hvalH : (!isValidHandle32 clo.typeExpr || !isValidHandle32 arg) with
  | true =>
    simp only [↓reduceIte]
    exact ⟨ArenaExt.refl _, hi, hwm, trivial⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hpi : (a.exprTag clo.typeExpr != etagForallE) with
    | true =>
      simp only [↓reduceIte]
      have hmat := LazyTypeClo.materialize_sound epoch instFuel hi hclo hfuel
      rcases hmr : clo.materialize a wm epoch instFuel with ⟨a1, matTy⟩
      rw [hmr] at hmat; dsimp only at hmat ⊢
      have hwm1 : (clo.restoreWm wm).WellFormed := by
        unfold LazyTypeClo.restoreWm WmArea.setEnvSp WmArea.setLvlSp
        unfold WmArea.WellFormed at hwm ⊢
        rcases hwm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        exact ⟨h1, h2, by dsimp only; omega, h4, h5, h6, h7, h8, by dsimp only; omega, h10⟩
      cases hs : isSentinel32 matTy with
      | true => simp only [↓reduceIte]; exact ⟨hmat.1, hmat.2.1, hwm1, trivial⟩
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hmat.1, hmat.2.1, hwm1, hmat.2.2 hs⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have htagPi : a.exprTag clo.typeExpr = etagForallE := by
        cases ht : (a.exprTag clo.typeExpr == etagForallE) with
        | true => exact (beqU32_eq_true _ _).mp ht
        | false => simp [bne, ht] at hpi
      obtain ⟨rawE, us, vs, hD, hNL, hus, hvs, hvsNL, hT⟩ := hclo
      cases hD with
      | @forallE _ domRaw codBody DomRaw CodBody hr ht ha0 ha1 hDomD hCodD =>
        rw [ha0, ha1]
        let pwRaw := a.exprPwCode clo.typeExpr
        let effPw := if clo.lvlLen == (0 : UInt32) then pwRaw
          else pwCodeSubstFromBuf a wm clo.lvlBase clo.lvlLen pwRaw
        cases hpwV : pwCodeValid effPw with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, hwm, trivial⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hpwEq : decodePwCode8 effPw =
              Level.substPW (List.range us.length) us (decodePwCode8 pwRaw) := by
            dsimp only [effPw] at hpwV ⊢
            cases hl0 : (clo.lvlLen == (0 : UInt32)) with
            | true =>
              simp only [hl0, ↓reduceIte] at hpwV ⊢
              have hlen0 : us.length = 0 := by rw [hus.1]; exact congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hl0)
              have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen0
              subst hnil
              rw [PropWhen.eq_iff_holds]; intro φ; rw [Level.holds_substPW]; rfl
            | false =>
              simp only [hl0, Bool.false_eq_true, ↓reduceIte] at hpwV ⊢
              exact pwCodeSubstFromBuf_sound a wm clo.lvlBase clo.lvlLen pwRaw hi.lvlInv hus
                (pwCodeSubstFromBuf_valid_in_ls _ _ _ _ _ hpwV) hpwV
          have hTForm : T = .forallE
              ((DomRaw.instantiateLevelParams (List.range us.length) us).instantiateList vs 0)
              ((CodBody.instantiateLevelParams (List.range us.length) us).instantiateList vs 1)
              { pw := decodePwCode8 effPw } := by
            rw [hT]; simp only [Expr.instantiateLevelParams, Expr.instantiateList, hpwEq]; rfl
          have hClosedNext : (clo.envLen == (0 : UInt32) && isExactClosedArena a codBody) = true →
              LazyTypeClo.Denotes a wm ⟨codBody, clo.envBase, (0 : UInt32), clo.lvlBase, clo.lvlLen⟩
                (((CodBody.instantiateLevelParams (List.range us.length) us).instantiateList vs 1).instantiate1 Arg 0) := by
            intro hclCod
            have ⟨he0, hcl⟩ := (Bool.and_eq_true _ _).mp hclCod
            have hlen0 : vs.length = 0 := by rw [hvs.1]; exact congrArg UInt32.toNat ((beqU32_eq_true _ _).mp he0)
            have hnil : vs = [] := List.eq_nil_of_length_eq_zero hlen0
            subst hnil
            have hbz := isExactClosedArena_bvarBound_zero hi hCodD hcl
            have he0' : clo.envLen = (0 : UInt32) := (beqU32_eq_true _ _).mp he0
            refine ⟨CodBody, us, [], hCodD, hNL.2, hus, he0' ▸ hvs, hvsNL, ?_⟩
            rw [lazySpine_advance_codomain_eq,
              Expr.instantiateList_of_bvarBound_le _ _ _ (by rw [instantiateLevelParams_bvarBound, hbz]; omega),
              instantiateList_nil_ls]
          have hPushNext : ∀ wmP, wm.pushEnv arg = (wmP, true) →
              wmP.WellFormed ∧
              LazyTypeClo.Denotes a wmP ⟨codBody, clo.envBase, clo.envLen + (1 : UInt32), clo.lvlBase, clo.lvlLen⟩
                (((CodBody.instantiateLevelParams (List.range us.length) us).instantiateList vs 1).instantiate1 Arg 0) := by
            intro wmP hpr
            have hps := WmArea.pushEnv_spec hwm arg
            rw [hpr] at hps; dsimp only at hps
            have hus' : WmLvlSliceDenotes a wmP clo.lvlBase clo.lvlLen us := by
              unfold WmLvlSliceDenotes WmArea.lvlAt at hus ⊢
              rw [hps.2.2.2.2.2.2.2.2.2.2.1]; exact hus
            have hvs' := wmEnvSliceDenotes_pushEnv hwm hvs hSp hArg hArgCl hpr
            have hvsNL' : ∀ v ∈ Arg :: vs, NoLetE v := fun v hv => by
              rcases List.mem_cons.mp hv with rfl | hmem
              · exact hArgNL
              · exact hvsNL v hmem
            refine ⟨hps.1, ⟨CodBody, us, Arg :: vs, hCodD, hNL.2, hus', hvs', hvsNL', ?_⟩⟩
            exact lazySpine_advance_codomain_eq CodBody us vs Arg
          cases hskip : (isIO && effPw == pwCodeNever) with
          | true =>
            simp only [↓reduceIte]
            have ⟨hio, hnev⟩ := (Bool.and_eq_true _ _).mp hskip
            have hnevEq : effPw = pwCodeNever := (beqU32_eq_true _ _).mp hnev
            cases hclCod : (clo.envLen == (0 : UInt32) && isExactClosedArena a codBody) with
            | true =>
              simp only [↓reduceIte]
              refine ⟨ArenaExt.refl _, hi, hwm, hio, _, _, _, hTForm, ?_, hClosedNext hclCod⟩
              rw [hnevEq]; rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hps := WmArea.pushEnv_spec hwm arg
              rcases hpr : wm.pushEnv arg with ⟨wmP, okP⟩
              rw [hpr] at hps; dsimp only at hps ⊢
              cases okP with
              | false =>
                simp only [Bool.not_false, ↓reduceIte]
                exact ⟨ArenaExt.refl _, hi, hps.1, trivial⟩
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have ⟨hwmP, hNextDen⟩ := hPushNext wmP hpr
                refine ⟨ArenaExt.refl _, hi, hwmP, hio, _, _, _, hTForm, ?_, hNextDen⟩
                rw [hnevEq]; rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hdom := wmInstLvlAndEnv_sound wm clo.lvlBase clo.lvlLen clo.envBase clo.envLen epoch
              instFuel a (0 : UInt32) domRaw hi hus hvs hvsNL hDomD hNL.1 (by simpa using hfuel)
            rcases hdmr : wmInstLvlAndEnv wm clo.lvlBase clo.lvlLen clo.envBase clo.envLen epoch
                instFuel a (0 : UInt32) domRaw with ⟨a1, domMat⟩
            rw [hdmr] at hdom; dsimp only at hdom ⊢
            cases hsd : isSentinel32 domMat with
            | true =>
              simp only [↓reduceIte]
              exact ⟨hdom.1, hdom.2.1, hwm, trivial⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨dom', hDom'D, hDom'Eq⟩ := hdom.2.2 hsd
              cases hclCod : (clo.envLen == (0 : UInt32) && isExactClosedArena a codBody) with
              | true =>
                simp only [↓reduceIte]
                exact ⟨hdom.1, hdom.2.1, hwm, trivial, _, _, _, dom', hTForm, hDom'D, hDom'Eq,
                  (hClosedNext hclCod).mono hdom.1⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hps := WmArea.pushEnv_spec hwm arg
                rcases hpr : wm.pushEnv arg with ⟨wmP, okP⟩
                rw [hpr] at hps; dsimp only at hps ⊢
                cases okP with
                | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  exact ⟨hdom.1, hdom.2.1, hps.1, trivial⟩
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have ⟨hwmP, hNextDen⟩ := hPushNext wmP hpr
                  exact ⟨hdom.1, hdom.2.1, hwmP, trivial, _, _, _, dom', hTForm, hDom'D, hDom'Eq,
                    hNextDen.mono hdom.1⟩
      | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _
      | const1 _ ht' _ _ _ | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _
      | lam _ ht' _ _ _ _ | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _
      | natBig _ ht' _ _ | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htagPi] at ht'; exact absurd ht' (by decide)

/-! ## 6. Inductive Lazy Telescope Certificate & `Ix.Kernel.Rules.Infer` Soundness -/

/-- Inductive certificate for a lazy application-spine walk over `args`:
* `nil`: spine exhausted, residual type is `ty`.
* `stepSkip`: `.io` grade with `Red env d ty (.forallE dom cod bm)` (either `Red.refl` for
  a syntactic `∀`, or WHNF reduction via `.needWhnf`) and `bm.pw.isNever = true`, skipping
  argument checking (`Infer.appSkip`)!
* `stepApp`: `Red env d ty (.forallE dom cod bm)` + `Infer env g d arg ta ∧ DefEq env d ta dom`
  (`Infer.app`)! -/
inductive LazySpineCert (env : Env .anon) :
    Grade → Nat → Expr .anon → List (Expr .anon) → Expr .anon → Prop where
  | nil {g : Grade} {d : Nat} {ty : Expr .anon} :
      LazySpineCert env g d ty [] ty
  | stepSkip {d : Nat} {ty dom cod arg finalTy : Expr .anon} {bm : BinderMeta}
      {rest : List (Expr .anon)} :
      Red env d ty (.forallE dom cod bm) →
      bm.pw.isNever = true →
      LazySpineCert env .io d (cod.instantiate1 arg 0) rest finalTy →
      LazySpineCert env .io d ty (arg :: rest) finalTy
  | stepApp {g : Grade} {d : Nat} {ty dom cod arg ta finalTy : Expr .anon} {bm : BinderMeta}
      {rest : List (Expr .anon)} :
      Red env d ty (.forallE dom cod bm) →
      Infer env g d arg ta →
      DefEq env d ta dom →
      LazySpineCert env g d (cod.instantiate1 arg 0) rest finalTy →
      LazySpineCert env g d ty (arg :: rest) finalTy

/-- **Multi-Argument Lazy Application-Spine Typing Soundness (`lazySpine_mkAppN_infer`):**
Starting from `Infer env g d fn fnTy`, ANY `LazySpineCert env g d fnTy args finalTy`
(generated by walking `LazyTypeClo` through `lazySpineStep` with ZERO intermediate `Π`-types
allocated!) directly derives **`Ix.Kernel.Rules.Infer env g d (Expr.mkAppN fn args) finalTy`**! -/
theorem lazySpine_mkAppN_infer {env : Env .anon} {g : Grade} {d : Nat}
    {fnTy finalTy : Expr .anon} {args : List (Expr .anon)}
    (hcert : LazySpineCert env g d fnTy args finalTy) :
    ∀ {fn : Expr .anon},
      Infer env g d fn fnTy →
      Infer env g d (Expr.mkAppN fn args) finalTy := by
  induction hcert with
  | nil => intro fn hInf; exact hInf
  | stepSkip hRed hNev _ ih =>
    intro fn hInf
    exact ih (.appSkip hInf hRed hNev)
  | stepApp hRed hArg hDefEq _ ih =>
    intro fn hInf
    exact ih (.app hInf hRed hArg hDefEq)

#guard_kernel_axioms Ix.ConIx.Verify.isExactClosedArena_bvarBound_zero [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.wmLiftBVar_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.wmInstEnvGeneral_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.wmInstLvlAndEnv_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.LazyTypeClo.materialize_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.lazySpineStep_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.lazySpine_mkAppN_infer [propext, Classical.choice, Quot.sound]

end Ix.ConIx.Verify
