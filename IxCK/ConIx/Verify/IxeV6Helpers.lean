module

public import IxCK.ConIx.Verify.EnvBuildExpr
public import IxCK.ConIx.Ingress.IxeV6
public import IxCK.ConIx.CfkFast
public import IxCK.Kernel.Verify.Cached.NativeABIRefCore
import all IxCK.Kernel.PropWhen
import all IxCK.ConIx.Verify.EnvBuildExt
import all IxCK.ConIx.Verify.FastSound

public section

/-!
# Shared Verification Helpers for `IxeV6Sound` and `CfkFastSound` (`IxCK.ConIx.Verify.IxeV6Helpers`)

Provides reusable, zero-`sorry` lemmas shared by `IxCK.ConIx.Verify.IxeV6Sound` and
`IxCK.ConIx.Verify.CfkFastSound`:
1. `rules_annot_noLetE` and `hNoBLP_props` (`HExpr.hasBLP = false → NoLetE ∧ Rules.Annot`).
2. Lossless `PropWhen` / `pwCode8` codecs: `decodePair16_encodePair16`, `encodeIxePwCode_decode`,
   `pwCodeParamsBounded_sound`, `pwCodeInter_paramsDefined`, `lvlZeronessPwCode_paramsDefined`,
   `cfkListIdxOf_spec`, and `cfkEncodePwCode_spec`.
3. Exact-syntax level constructors (`mkEnvMaxExact_spec`, `mkEnvIMaxExact_spec`,
   `mkArenaMaxExact_spec`, `mkArenaIMaxExact_spec`) yielding exact `=` `LvlDenotes`.
4. `allLevelParamsDefined_zeta`, `mkIxeLpListLoop_eq`, `mkLvlParamList_eq`, `levelParam_nodup_range`.
5. `installConstWithMasks_nullType_spec` (for fallback-flagged constants with `typeId = nullHandle`).
6. `checkValTaskFast_workerInv` (unconditional `WorkerInv` preservation even on fallback).
7. `ExprNoEmptyKeys` and exact `exprDenotes_of_envExt_noEmptyKeys` transport.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Env Expr HExpr Key Level LevelParam Literal BinderMeta ConstantInfo ConstantVal
  PropWhen EnvExt StoreClosed)
open Ix.Kernel.Rules (Annot)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

private theorem beq_self_u32 (x : UInt32) : (x == x) = true := (beqU32_eq_true x x).mpr rfl

private theorem packLvlInfo_decode_fin :
    ∀ t f : Fin 16,
      lvlInfoTag (packLvlInfo (UInt32.ofNat t.val) (UInt32.ofNat f.val)) = UInt32.ofNat t.val ∧
      lvlInfoFlags (packLvlInfo (UInt32.ofNat t.val) (UInt32.ofNat f.val)) = UInt32.ofNat f.val := by
  decide

private theorem packLvlInfo_decode_h (tag flags : UInt32) (ht : tag.toNat < 16) (hf : flags.toNat < 16) :
    lvlInfoTag (packLvlInfo tag flags) = tag ∧ lvlInfoFlags (packLvlInfo tag flags) = flags := by
  have h := packLvlInfo_decode_fin ⟨tag.toNat, ht⟩ ⟨flags.toNat, hf⟩
  simpa only [UInt32.ofNat_toNat] using h

private theorem isSentinel32_mkScratchHandle_h (idx : Nat) :
    isSentinel32 (mkScratchHandle idx) = false := by
  unfold isSentinel32 mkScratchHandle
  have hlt : (scratchFlag32 ||| (UInt32.ofNat idx &&& scratchIdxMask32)).toNat < falseSentinel32.toNat := by
    have h1 : (UInt32.ofNat idx &&& scratchIdxMask32).toNat < 2 ^ 29 := by
      have hle : (UInt32.ofNat idx &&& scratchIdxMask32).toNat ≤ scratchIdxMask32.toNat := Nat.and_le_right
      have hm : scratchIdxMask32.toNat = 2 ^ 29 - 1 := by decide
      omega
    have h2 : (scratchFlag32 ||| (UInt32.ofNat idx &&& scratchIdxMask32)).toNat < 2 ^ 30 := by
      rw [UInt32.toNat_or]
      exact Nat.or_lt_two_pow (by decide) (by omega)
    have h3 : 2 ^ 30 < falseSentinel32.toNat := by decide
    omega
  cases h : u32Le falseSentinel32 (scratchFlag32 ||| (UInt32.ofNat idx &&& scratchIdxMask32)) with
  | false => rfl
  | true => have := (u32Le_eq_true _ _).mp h; omega

/-! ## Section 1: `Rules.Annot → NoLetE` and `HExpr.hasBLP = false` -/

theorem noLetE_abstract1 : ∀ (e : Expr .anon) (idx depth : Nat),
    NoLetE e → NoLetE (e.abstract1 idx depth)
  | .bvar _, _, _, _ => trivial
  | .fvar i _, idx, _, h => by
    unfold Expr.abstract1
    by_cases heq : i = idx
    · simp [heq, NoLetE]
    · simp [heq, NoLetE]; exact h
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => trivial
  | .app f a, idx, depth, ⟨hf, ha⟩ =>
    ⟨noLetE_abstract1 f idx depth hf, noLetE_abstract1 a idx depth ha⟩
  | .lam t b _, idx, depth, ⟨ht, hb⟩ =>
    ⟨noLetE_abstract1 t idx depth ht, noLetE_abstract1 b idx (depth + 1) hb⟩
  | .forallE t b _, idx, depth, ⟨ht, hb⟩ =>
    ⟨noLetE_abstract1 t idx depth ht, noLetE_abstract1 b idx (depth + 1) hb⟩
  | .letE _ _ _ _, _, _, h => False.elim h
  | .proj _ _ s, idx, depth, hs => noLetE_abstract1 s idx depth hs

private def FVarTysNoLetE_h : Expr .anon → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar _ ty => NoLetE ty
  | .app f a | .lam f a _ | .forallE f a _ => FVarTysNoLetE_h f ∧ FVarTysNoLetE_h a
  | .letE t v b _ => FVarTysNoLetE_h t ∧ FVarTysNoLetE_h v ∧ FVarTysNoLetE_h b
  | .proj _ _ s => FVarTysNoLetE_h s

private theorem fvarTysNoLetE_h_of_noLetE : ∀ {e : Expr .anon}, NoLetE e → FVarTysNoLetE_h e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ _, h => h
  | .app f a, ⟨h1, h2⟩ => ⟨fvarTysNoLetE_h_of_noLetE (e := f) h1, fvarTysNoLetE_h_of_noLetE (e := a) h2⟩
  | .lam f a _, ⟨h1, h2⟩ => ⟨fvarTysNoLetE_h_of_noLetE (e := f) h1, fvarTysNoLetE_h_of_noLetE (e := a) h2⟩
  | .forallE f a _, ⟨h1, h2⟩ => ⟨fvarTysNoLetE_h_of_noLetE (e := f) h1, fvarTysNoLetE_h_of_noLetE (e := a) h2⟩
  | .letE _ _ _ _, h => False.elim h
  | .proj _ _ s, h => fvarTysNoLetE_h_of_noLetE (e := s) h

private theorem fvarTysNoLetE_h_of_hasFvar_false : ∀ {e : Expr .anon},
    e.hasFvar = false → FVarTysNoLetE_h e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ _, h => by simp [Expr.hasFvar] at h
  | .app f a, h | .lam f a _, h | .forallE f a _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨fvarTysNoLetE_h_of_hasFvar_false (e := f) h.1, fvarTysNoLetE_h_of_hasFvar_false (e := a) h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨fvarTysNoLetE_h_of_hasFvar_false (e := t) h.1.1,
           fvarTysNoLetE_h_of_hasFvar_false (e := v) h.1.2,
           fvarTysNoLetE_h_of_hasFvar_false (e := b) h.2⟩
  | .proj _ _ s, h => fvarTysNoLetE_h_of_hasFvar_false (e := s) h

private theorem fvarTysNoLetE_h_instantiate1 {v : Expr .anon} (hv : FVarTysNoLetE_h v) :
    ∀ {e : Expr .anon} (k : Nat), FVarTysNoLetE_h e → FVarTysNoLetE_h (e.instantiate1 v k)
  | .bvar _, _, _ => by
    unfold Expr.instantiate1; split; exact hv; split <;> trivial
  | .fvar _ _, _, h => h
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => trivial
  | .app f a, k, ⟨h1, h2⟩ =>
    ⟨fvarTysNoLetE_h_instantiate1 hv (e := f) k h1, fvarTysNoLetE_h_instantiate1 hv (e := a) k h2⟩
  | .lam t b _, k, ⟨h1, h2⟩ =>
    ⟨fvarTysNoLetE_h_instantiate1 hv (e := t) k h1, fvarTysNoLetE_h_instantiate1 hv (e := b) (k + 1) h2⟩
  | .forallE t b _, k, ⟨h1, h2⟩ =>
    ⟨fvarTysNoLetE_h_instantiate1 hv (e := t) k h1, fvarTysNoLetE_h_instantiate1 hv (e := b) (k + 1) h2⟩
  | .letE t x b _, k, ⟨h1, h2, h3⟩ =>
    ⟨fvarTysNoLetE_h_instantiate1 hv (e := t) k h1, fvarTysNoLetE_h_instantiate1 hv (e := x) k h2,
     fvarTysNoLetE_h_instantiate1 hv (e := b) (k + 1) h3⟩
  | .proj _ _ s, k, h => fvarTysNoLetE_h_instantiate1 hv (e := s) k h

private theorem rules_annot_noLetE_aux {d : Nat} {e e' : Expr .anon} (h : Annot d e e') :
    FVarTysNoLetE_h e → NoLetE e' := by
  induction h with
  | bvar | sort | const | lit => intro _; trivial
  | fvar _ => intro hfv; exact hfv
  | app _ _ ihf iha => intro ⟨hf, ha⟩; exact ⟨ihf hf, iha ha⟩
  | forallE _ _ iht ihb =>
    intro ⟨ht, hb⟩
    have ht' := iht ht
    exact ⟨ht', noLetE_abstract1 _ _ 0 (ihb (fvarTysNoLetE_h_instantiate1 (v := .fvar _ _) ht' 0 hb))⟩
  | lam _ _ iht ihb =>
    intro ⟨ht, hb⟩
    have ht' := iht ht
    exact ⟨ht', noLetE_abstract1 _ _ 0 (ihb (fvarTysNoLetE_h_instantiate1 (v := .fvar _ _) ht' 0 hb))⟩
  | proj _ ih => intro h; exact ih h
  | letE _ ih =>
    intro ⟨_, hv, hb⟩
    exact ih (fvarTysNoLetE_h_instantiate1 hv 0 hb)
  | letE' _ _ ihv ihb =>
    intro ⟨_, hv, hb⟩
    exact ihb (fvarTysNoLetE_h_instantiate1 (fvarTysNoLetE_h_of_noLetE (ihv hv)) 0 hb)

/-- Every `Annot 0 e e'` output from an fvar-free `e` is `letE`-free (`NoLetE e'`). -/
theorem rules_annot_noLetE {e e' : Expr .anon} (hfv : e.hasFvar = false) (h : Annot 0 e e') :
    NoLetE e' :=
  rules_annot_noLetE_aux h (fvarTysNoLetE_h_of_hasFvar_false hfv)

/-- Any well-formed `HExpr` with `hasBLP = false` and `hasFvar = false` has `NoLetE` and
satisfies `Rules.Annot 0 e.toExpr e.toExpr` directly. -/
theorem hNoBLP_props {e : HExpr .anon} (hw : e.Wf) (hblp : HExpr.hasBLP e = false)
    (hfv : e.toExpr.hasFvar = false) :
    NoLetE e.toExpr ∧ Annot 0 e.toExpr e.toExpr := by
  have hblpE : Ix.Kernel.exprHasBLP e.toExpr = false := by
    rw [← hw.hasBLP_eq]; exact hblp
  have hgo : ∀ (E : Expr .anon), Ix.Kernel.exprHasBLP E = false → E.hasFvar = false →
      NoLetE E ∧ Annot 0 E E := by
    intro E
    induction E with
    | bvar _ => intro _ _; exact ⟨trivial, .bvar⟩
    | fvar _ _ => intro _ hf; simp [Expr.hasFvar] at hf
    | sort _ => intro _ _; exact ⟨trivial, .sort⟩
    | const _ _ => intro _ _; exact ⟨trivial, .const⟩
    | lit _ => intro _ _; exact ⟨trivial, .lit⟩
    | app f a ihf iha =>
      intro hb hf
      simp only [Ix.Kernel.exprHasBLP, Expr.hasFvar, Bool.or_eq_false_iff] at hb hf
      have ⟨h1, h2⟩ := ihf hb.1 hf.1
      have ⟨h3, h4⟩ := iha hb.2 hf.2
      exact ⟨⟨h1, h3⟩, .app h2 h4⟩
    | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ =>
      intro hb _; simp [Ix.Kernel.exprHasBLP] at hb
  exact hgo e.toExpr hblpE hfv

/-! ## Section 2: Lossless `PropWhen` & `pwCode8` Codecs -/

private theorem pair16_roundtrip_fin :
    ∀ p q : Fin 16, p.val < q.val →
      (encodePair16 (UInt32.ofNat p.val) (UInt32.ofNat q.val)).toNat < 120 ∧
      decodePair16 (encodePair16 (UInt32.ofNat p.val) (UInt32.ofNat q.val)) =
        (UInt32.ofNat p.val, UInt32.ofNat q.val) := by
  decide

theorem decodePair16_encodePair16 {p q : UInt32} (hpq : p.toNat < q.toNat) (hq : q.toNat < 16) :
    (encodePair16 p q).toNat < 120 ∧ decodePair16 (encodePair16 p q) = (p, q) := by
  have hp : p.toNat < 16 := by omega
  have h := pair16_roundtrip_fin ⟨p.toNat, hp⟩ ⟨q.toNat, hq⟩ hpq
  simpa only [UInt32.ofNat_toNat] using h

private theorem u32_and_0xff_of_lt {x : UInt32} (hx : x.toNat < 256) :
    (x &&& (0xFF : UInt32)) = x := by
  apply u32_eq_of_toNat_eq_fs
  rw [UInt32.toNat_and, show (0xFF : UInt32).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

private theorem decodePwCode8_never_const : decodePwCode8 (pwCodeNever &&& (0xFF : UInt32)) = .never := by decide
private theorem decodePwCode8_always_const : decodePwCode8 (pwCodeAlways &&& (0xFF : UInt32)) = .ifAllZero [] := by decide
private theorem decodePwCode8_overflow_const : decodePwCode8 (pwCodeOverflow &&& (0xFF : UInt32)) = .never := by decide
private theorem decodePwCode8_zero_const : decodePwCode8 ((0 : UInt32) &&& (0xFF : UInt32)) = .never := by decide

private theorem pw_paramsDefined_never (n : Nat) :
    (decodePwCode8 (pwCodeNever &&& (0xFF : UInt32))).paramsDefined (List.range n) = true := by
  rw [decodePwCode8_never_const]; exact PropWhen.paramsDefined_never _

private theorem pw_paramsDefined_always (n : Nat) :
    (decodePwCode8 (pwCodeAlways &&& (0xFF : UInt32))).paramsDefined (List.range n) = true := by
  rw [decodePwCode8_always_const, PropWhen.paramsDefined_ifAllZero]; rfl

private theorem pw_paramsDefined_overflow (n : Nat) :
    (decodePwCode8 (pwCodeOverflow &&& (0xFF : UInt32))).paramsDefined (List.range n) = true := by
  rw [decodePwCode8_overflow_const]; exact PropWhen.paramsDefined_never _

theorem pwCodeValid_lt_251 {c : UInt32} (h : pwCodeValid c = true) :
    c ≠ (0 : UInt32) ∧ c.toNat < 251 := by
  unfold pwCodeValid at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have hlt : c.toNat < 251 := (u32Lt_eq_true _ _).mp h2
  have hne : c ≠ (0 : UInt32) := by
    intro heq; subst heq; exact absurd h1 (by decide)
  exact ⟨hne, hlt⟩

theorem decodePwCode8_pwCodeOfOne {p : UInt32} (hp : p.toNat < 128) :
    decodePwCode8 (pwCodeOfOne p &&& (0xFF : UInt32)) = PropWhen.ifAllZero [p.toNat] := by
  have hlt : u32Lt p (128 : UInt32) = true := (u32Lt_eq_true _ _).mpr hp
  unfold pwCodeOfOne; simp only [hlt, ↓reduceIte]
  have hadd : (pwCodeOneBase + p).toNat = 3 + p.toNat := by
    rw [u32_add_toNat_fs (by show 3 + p.toNat < 2 ^ 32; omega)]; rfl
  rw [u32_and_0xff_of_lt (by omega)]
  unfold decodePwCode8
  have hne1 : (pwCodeOneBase + p == pwCodeNever) = false := by
    cases hb : (pwCodeOneBase + p == pwCodeNever) with
    | false => rfl
    | true =>
      have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb)
      change (pwCodeOneBase + p).toNat = 1 at this; omega
  have hne2 : (pwCodeOneBase + p == pwCodeAlways) = false := by
    cases hb : (pwCodeOneBase + p == pwCodeAlways) with
    | false => rfl
    | true =>
      have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb)
      change (pwCodeOneBase + p).toNat = 2 at this; omega
  have hle3 : u32Le pwCodeOneBase (pwCodeOneBase + p) = true :=
    (u32Le_eq_true _ _).mpr (by show 3 ≤ (pwCodeOneBase + p).toNat; omega)
  have hlt131 : u32Lt (pwCodeOneBase + p) pwCodeTwoBase = true :=
    (u32Lt_eq_true _ _).mpr (by show (pwCodeOneBase + p).toNat < 131; omega)
  simp only [hne1, hne2, hle3, hlt131, Bool.false_eq_true, Bool.and_true, ↓reduceIte]
  have hsub : (pwCodeOneBase + p - pwCodeOneBase).toNat = p.toNat := by
    rw [u32_sub_toNat_fs (by show 3 ≤ (pwCodeOneBase + p).toNat; omega)]
    show (pwCodeOneBase + p).toNat - 3 = p.toNat; omega
  rw [hsub]

theorem decodePwCode8_pwCodeOfTwo {p q : UInt32} (hp : p.toNat < 16) (hq : q.toNat < 16) :
    decodePwCode8 (pwCodeOfTwo p q &&& (0xFF : UInt32)) = PropWhen.ifAllZero [p.toNat, q.toNat] := by
  unfold pwCodeOfTwo
  cases heq : (p == q) with
  | true =>
    simp only [↓reduceIte]
    have hpq := (beqU32_eq_true _ _).mp heq; subst hpq
    rw [decodePwCode8_pwCodeOfOne (by omega)]
    rw [PropWhen.eq_iff_holds]; intro φ
    simp [PropWhen.holds_ifAllZero]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpne : p.toNat ≠ q.toNat := fun h => by
      have h' : p = q := u32_eq_of_toNat_eq_fs h
      subst h'; rw [beq_self_u32] at heq; exact Bool.noConfusion heq
    have hloHi : (u32Min p q).toNat < (u32Max p q).toNat ∧ (u32Max p q).toNat < 16 ∧
        ((u32Min p q = p ∧ u32Max p q = q) ∨ (u32Min p q = q ∧ u32Max p q = p)) := by
      unfold u32Min u32Max
      cases hle : u32Le p q with
      | true =>
        have h := (u32Le_eq_true _ _).mp hle
        exact ⟨by simp; omega, by simp; exact hq, Or.inl ⟨by simp, by simp⟩⟩
      | false =>
        have h : q.toNat < p.toNat := by
          by_cases h0 : q.toNat < p.toNat
          · exact h0
          · exfalso; rw [(u32Le_eq_true _ _).mpr (by omega)] at hle; exact Bool.noConfusion hle
        exact ⟨by simp; exact h, by simp; exact hp, Or.inr ⟨by simp, by simp⟩⟩
    obtain ⟨hlh, hhiLt, hcases⟩ := hloHi
    have hhiB : u32Lt (u32Max p q) (16 : UInt32) = true := (u32Lt_eq_true _ _).mpr hhiLt
    simp only [hhiB, ↓reduceIte]
    have ⟨hencLt, hdecEq⟩ := decodePair16_encodePair16 hlh hhiLt
    have hadd : (pwCodeTwoBase + encodePair16 (u32Min p q) (u32Max p q)).toNat =
        131 + (encodePair16 (u32Min p q) (u32Max p q)).toNat := by
      rw [u32_add_toNat_fs (by show 131 + (encodePair16 (u32Min p q) (u32Max p q)).toNat < 2 ^ 32; omega)]; rfl
    rw [u32_and_0xff_of_lt (by omega)]
    unfold decodePwCode8
    have hne1 : (pwCodeTwoBase + encodePair16 (u32Min p q) (u32Max p q) == pwCodeNever) = false := by
      cases hb : (_ == pwCodeNever) with
      | false => rfl
      | true =>
        have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb)
        change (pwCodeTwoBase + _).toNat = 1 at this; omega
    have hne2 : (pwCodeTwoBase + encodePair16 (u32Min p q) (u32Max p q) == pwCodeAlways) = false := by
      cases hb : (_ == pwCodeAlways) with
      | false => rfl
      | true =>
        have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb)
        change (pwCodeTwoBase + _).toNat = 2 at this; omega
    have hlt131 : u32Lt (pwCodeTwoBase + encodePair16 (u32Min p q) (u32Max p q)) pwCodeTwoBase = false := by
      cases hb : u32Lt _ pwCodeTwoBase with
      | false => rfl
      | true => have := (u32Lt_eq_true _ _).mp hb; change (pwCodeTwoBase + _).toNat < 131 at this; omega
    have hle131 : u32Le pwCodeTwoBase (pwCodeTwoBase + encodePair16 (u32Min p q) (u32Max p q)) = true :=
      (u32Le_eq_true _ _).mpr (by show 131 ≤ (pwCodeTwoBase + _).toNat; omega)
    have hlt251 : u32Lt (pwCodeTwoBase + encodePair16 (u32Min p q) (u32Max p q)) (251 : UInt32) = true :=
      (u32Lt_eq_true _ _).mpr (by show (pwCodeTwoBase + _).toNat < 251; omega)
    simp only [hne1, hne2, hlt131, hle131, hlt251, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    have hsub : pwCodeTwoBase + encodePair16 (u32Min p q) (u32Max p q) - pwCodeTwoBase =
        encodePair16 (u32Min p q) (u32Max p q) := by
      apply u32_eq_of_toNat_eq_fs
      rw [u32_sub_toNat_fs (by show 131 ≤ (pwCodeTwoBase + _).toNat; omega)]
      show (pwCodeTwoBase + _).toNat - 131 = _; omega
    rw [hsub, hdecEq]
    dsimp only
    rw [PropWhen.eq_iff_holds]; intro φ
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; simp only [PropWhen.holds_ifAllZero, List.all_cons, List.all_nil, Bool.and_true]; exact Bool.and_comm _ _

theorem encodeIxePwCode_decode {numLvls : Nat} {pw : PropWhen}
    (hv : pwCodeValid (encodeIxePwCode numLvls pw) = true) :
    decodePwCode8 (encodeIxePwCode numLvls pw &&& (0xFF : UInt32)) = pw := by
  have hvalidOv : pwCodeValid pwCodeOverflow = false := by decide
  unfold encodeIxePwCode at hv ⊢
  cases htl : pw.toList? with
  | none =>
    have hnev : pw = .never := by
      cases pw with
      | never => rfl
      | ifAllZero qs => simp [PropWhen.toList?_ifAllZero] at htl
    rw [hnev, decodePwCode8_never_const]
  | some qs =>
    rw [htl] at hv
    have hpwNe : pw ≠ .never := fun h => by rw [h, PropWhen.toList?_never] at htl; cases htl
    have hpwEq : pw = PropWhen.ifAllZero qs := by
      have h1 : pw.toList = qs := by
        cases pw with
        | never => exact absurd rfl hpwNe
        | ifAllZero ps =>
          rw [PropWhen.toList?_ifAllZero] at htl
          rw [← Option.some.inj htl, PropWhen.toList_ifAllZero]
      rw [← h1, PropWhen.ifAllZero_toList hpwNe]
    rcases qs with _ | ⟨p, _ | ⟨q, _ | _⟩⟩
    · rw [hpwEq, decodePwCode8_always_const]
    · dsimp only at hv ⊢
      cases hbd : (Nat.blt p numLvls && Nat.blt p 65536) with
      | false => simp only [hbd, Bool.false_eq_true, ↓reduceIte, hvalidOv] at hv
      | true =>
        simp only [hbd, ↓reduceIte] at hv ⊢
        have hpLt128 : (UInt32.ofNat p).toNat < 128 := by
          unfold pwCodeOfOne at hv
          cases hlt : u32Lt (UInt32.ofNat p) (128 : UInt32) with
          | true => exact (u32Lt_eq_true _ _).mp hlt
          | false => rw [hlt, ite_false_fs, hvalidOv] at hv; exact Bool.noConfusion hv
        have hp65 : p < 65536 := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using (Bool.and_eq_true_iff.mp hbd).2)
        have hp32 : (p : Nat) < 2 ^ 32 := Nat.lt_trans hp65 (by decide)
        rw [decodePwCode8_pwCodeOfOne hpLt128, u32_ofNat_toNat_fs hp32, hpwEq]
    · dsimp only at hv ⊢
      cases hbd : (Nat.blt p numLvls && Nat.blt q numLvls && Nat.blt p 65536 && Nat.blt q 65536) with
      | false => simp only [hbd, Bool.false_eq_true, ↓reduceIte, hvalidOv] at hv
      | true =>
        simp only [hbd, ↓reduceIte] at hv ⊢
        have hp65 : p < 65536 := Nat.le_of_ble_eq_true (by
          simpa [Nat.blt] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hbd).1).2)
        have hq65 : q < 65536 := Nat.le_of_ble_eq_true (by
          simpa [Nat.blt] using (Bool.and_eq_true_iff.mp hbd).2)
        have hpTo : (UInt32.ofNat p).toNat = p := u32_ofNat_toNat_fs (Nat.lt_trans hp65 (by decide))
        have hqTo : (UInt32.ofNat q).toNat = q := u32_ofNat_toNat_fs (Nat.lt_trans hq65 (by decide))
        by_cases hpq : UInt32.ofNat p = UInt32.ofNat q
        · have hpeq : p = q := by rw [← hpTo, ← hqTo, hpq]
          subst hpeq
          have h128 : (UInt32.ofNat p).toNat < 128 := by
            unfold pwCodeOfTwo pwCodeOfOne at hv
            simp only [beq_self_u32, ↓reduceIte] at hv
            cases hlt : u32Lt (UInt32.ofNat p) (128 : UInt32) with
            | true => exact (u32Lt_eq_true _ _).mp hlt
            | false => rw [hlt, ite_false_fs, hvalidOv] at hv; exact Bool.noConfusion hv
          unfold pwCodeOfTwo; simp only [beq_self_u32, ↓reduceIte]
          rw [decodePwCode8_pwCodeOfOne h128, hpTo, hpwEq, PropWhen.eq_iff_holds]
          intro φ; simp [PropWhen.holds_ifAllZero]
        · have hneB : (UInt32.ofNat p == UInt32.ofNat q) = false := by
            cases hb : (UInt32.ofNat p == UInt32.ofNat q) with
            | false => rfl | true => exact absurd ((beqU32_eq_true _ _).mp hb) hpq
          have hhi16 : (u32Max (UInt32.ofNat p) (UInt32.ofNat q)).toNat < 16 := by
            unfold pwCodeOfTwo at hv; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hv
            cases hlt : u32Lt (u32Max (UInt32.ofNat p) (UInt32.ofNat q)) (16 : UInt32) with
            | true => exact (u32Lt_eq_true _ _).mp hlt
            | false => rw [hlt, ite_false_fs, hvalidOv] at hv; exact Bool.noConfusion hv
          have ⟨hpLe, hqLe, _⟩ := u32Max_spec_fs (UInt32.ofNat p) (UInt32.ofNat q)
          rw [decodePwCode8_pwCodeOfTwo (by omega) (by omega), hpTo, hqTo, hpwEq]
    · dsimp only at hv; rw [hvalidOv] at hv; exact Bool.noConfusion hv

theorem list_contains_range_iff {n p : Nat} : (List.range n).contains p = true ↔ p < n := by
  simp [List.mem_range]

theorem pwCodeParamsBounded_sound {pw : UInt32} {n : Nat} (hn : n < 2 ^ 32)
    (hb : pwCodeParamsBounded pw (UInt32.ofNat n) = true) :
    (decodePwCode8 (pw &&& (0xFF : UInt32))).paramsDefined (List.range n) = true := by
  unfold pwCodeParamsBounded at hb
  cases hna : (pw == pwCodeNever || pw == pwCodeAlways) with
  | true =>
    rcases Bool.or_eq_true_iff.mp hna with h1 | h2
    · rw [(beqU32_eq_true _ _).mp h1]; exact pw_paramsDefined_never n
    · rw [(beqU32_eq_true _ _).mp h2]; exact pw_paramsDefined_always n
  | false =>
    rw [hna, ite_false_fs] at hb
    cases hv : pwCodeValid pw with
    | false => rw [hv] at hb; exact Bool.noConfusion hb
    | true =>
      rw [hv] at hb; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
      have ⟨hne0, hlt251⟩ := pwCodeValid_lt_251 hv
      rw [u32_and_0xff_of_lt (by omega)]
      have hne1 : (pw == pwCodeNever) = false := (Bool.or_eq_false_iff.mp hna).1
      have hne2 : (pw == pwCodeAlways) = false := (Bool.or_eq_false_iff.mp hna).2
      have hge3 : 3 ≤ pw.toNat := by
        have hne1' : pw.toNat ≠ 1 := fun h => by
          have h' : pw = pwCodeNever := u32_eq_of_toNat_eq_fs h
          subst h'; rw [beq_self_u32] at hne1; exact Bool.noConfusion hne1
        have hne2' : pw.toNat ≠ 2 := fun h => by
          have h' : pw = pwCodeAlways := u32_eq_of_toNat_eq_fs h
          subst h'; rw [beq_self_u32] at hne2; exact Bool.noConfusion hne2
        have hne0' : pw.toNat ≠ 0 := fun h => hne0 (u32_eq_of_toNat_eq_fs h)
        omega
      unfold decodePwCode8
      simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
      cases h12 : u32Lt pw pwCodeTwoBase with
      | true =>
        rw [h12, ite_true_fs] at hb
        have hle3 : u32Le pwCodeOneBase pw = true := (u32Le_eq_true _ _).mpr hge3
        simp only [hle3, Bool.and_true, ↓reduceIte]
        have hpLt : (pw - pwCodeOneBase).toNat < n := by
          have := (u32Lt_eq_true _ _).mp hb; rwa [u32_ofNat_toNat_fs hn] at this
        rw [PropWhen.paramsDefined_ifAllZero]
        simp only [List.all_cons, List.all_nil, Bool.and_true]
        exact list_contains_range_iff.mpr hpLt
      | false =>
        rw [h12, ite_false_fs] at hb
        have hge131 : 131 ≤ pw.toNat := by
          by_cases h : pw.toNat < 131
          · exfalso; rw [(u32Lt_eq_true _ _).mpr h] at h12; exact Bool.noConfusion h12
          · omega
        have hle131 : u32Le pwCodeTwoBase pw = true := (u32Le_eq_true _ _).mpr hge131
        have hlt251B : u32Lt pw (251 : UInt32) = true := (u32Lt_eq_true _ _).mpr hlt251
        simp only [Bool.and_false, hle131, hlt251B, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        rcases hd : decodePair16 (pw - pwCodeTwoBase) with ⟨p, q⟩
        rw [hd] at hb; dsimp only at hb ⊢
        obtain ⟨hpB, hqB⟩ := Bool.and_eq_true_iff.mp hb
        have hpLt : p.toNat < n := by have := (u32Lt_eq_true _ _).mp hpB; rwa [u32_ofNat_toNat_fs hn] at this
        have hqLt : q.toNat < n := by have := (u32Lt_eq_true _ _).mp hqB; rwa [u32_ofNat_toNat_fs hn] at this
        rw [PropWhen.paramsDefined_ifAllZero]
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        exact ⟨list_contains_range_iff.mpr hpLt, list_contains_range_iff.mpr hqLt⟩

theorem pwCodeInter_paramsDefined {a b : UInt32} {n : Nat}
    (ha : (decodePwCode8 (a &&& (0xFF : UInt32))).paramsDefined (List.range n) = true)
    (hb : (decodePwCode8 (b &&& (0xFF : UInt32))).paramsDefined (List.range n) = true) :
    (decodePwCode8 (pwCodeInter a b &&& (0xFF : UInt32))).paramsDefined (List.range n) = true := by
  unfold pwCodeInter
  cases h1 : (a == pwCodeNever || b == pwCodeNever) with
  | true => simp only [↓reduceIte]; exact pw_paramsDefined_never n
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h2 : (a == pwCodeAlways) with
    | true => simp only [↓reduceIte]; exact hb
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h3 : (b == pwCodeAlways) with
      | true => simp only [↓reduceIte]; exact ha
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases h4 : (a == b) with
        | true => simp only [↓reduceIte]; exact ha
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h5 : (!pwCodeValid a || !pwCodeValid b) with
          | true => simp only [↓reduceIte]; exact pw_paramsDefined_overflow n
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have ⟨hv1, hv2⟩ := Bool.or_eq_false_iff.mp h5
            have hva : pwCodeValid a = true := by cases h : pwCodeValid a <;> simp_all
            have hvb : pwCodeValid b = true := by cases h : pwCodeValid b <;> simp_all
            have ⟨ha0, ha251⟩ := pwCodeValid_lt_251 hva
            have ⟨hb0, hb251⟩ := pwCodeValid_lt_251 hvb
            have ⟨hne1a, hne1b⟩ := Bool.or_eq_false_iff.mp h1
            cases hboth : (u32Lt a pwCodeTwoBase && u32Lt b pwCodeTwoBase) with
            | true =>
              simp only [↓reduceIte]
              obtain ⟨ha1, hb1⟩ := Bool.and_eq_true_iff.mp hboth
              have haLt131 : a.toNat < 131 := (u32Lt_eq_true _ _).mp ha1
              have hbLt131 : b.toNat < 131 := (u32Lt_eq_true _ _).mp hb1
              have haGe3 : 3 ≤ a.toNat := by
                have hc1 : a.toNat ≠ 1 := fun h => by
                  have h' : a = pwCodeNever := u32_eq_of_toNat_eq_fs h; subst h'; rw [beq_self_u32] at hne1a; exact Bool.noConfusion hne1a
                have hc2 : a.toNat ≠ 2 := fun h => by
                  have h' : a = pwCodeAlways := u32_eq_of_toNat_eq_fs h; subst h'; rw [beq_self_u32] at h2; exact Bool.noConfusion h2
                have hc0 : a.toNat ≠ 0 := fun h => ha0 (u32_eq_of_toNat_eq_fs h)
                omega
              have hbGe3 : 3 ≤ b.toNat := by
                have hc1 : b.toNat ≠ 1 := fun h => by
                  have h' : b = pwCodeNever := u32_eq_of_toNat_eq_fs h; subst h'; rw [beq_self_u32] at hne1b; exact Bool.noConfusion hne1b
                have hc2 : b.toNat ≠ 2 := fun h => by
                  have h' : b = pwCodeAlways := u32_eq_of_toNat_eq_fs h; subst h'; rw [beq_self_u32] at h3; exact Bool.noConfusion h3
                have hc0 : b.toNat ≠ 0 := fun h => hb0 (u32_eq_of_toNat_eq_fs h)
                omega
              rw [u32_and_0xff_of_lt (by omega)] at ha
              rw [u32_and_0xff_of_lt (by omega)] at hb
              have hpa : (a - pwCodeOneBase).toNat < n := by
                unfold decodePwCode8 at ha
                have hle3 : u32Le pwCodeOneBase a = true := (u32Le_eq_true _ _).mpr haGe3
                simp only [hne1a, h2, hle3, ha1, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at ha
                rw [PropWhen.paramsDefined_ifAllZero] at ha
                simp only [List.all_cons, List.all_nil, Bool.and_true] at ha
                exact list_contains_range_iff.mp ha
              have hpb : (b - pwCodeOneBase).toNat < n := by
                unfold decodePwCode8 at hb
                have hle3 : u32Le pwCodeOneBase b = true := (u32Le_eq_true _ _).mpr hbGe3
                simp only [hne1b, h3, hle3, hb1, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hb
                rw [PropWhen.paramsDefined_ifAllZero] at hb
                simp only [List.all_cons, List.all_nil, Bool.and_true] at hb
                exact list_contains_range_iff.mp hb
              by_cases h16 : (a - pwCodeOneBase).toNat < 16 ∧ (b - pwCodeOneBase).toNat < 16
              · rw [decodePwCode8_pwCodeOfTwo h16.1 h16.2, PropWhen.paramsDefined_ifAllZero]
                simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
                exact ⟨list_contains_range_iff.mpr hpa, list_contains_range_iff.mpr hpb⟩
              · unfold pwCodeOfTwo
                split
                · rw [decodePwCode8_pwCodeOfOne (by
                    rw [u32_sub_toNat_fs (show pwCodeOneBase.toNat ≤ a.toNat by show 3 ≤ a.toNat; omega)]
                    show a.toNat - 3 < 128; omega),
                    PropWhen.paramsDefined_ifAllZero]
                  simp only [List.all_cons, List.all_nil, Bool.and_true]
                  exact list_contains_range_iff.mpr hpa
                · have hge16 : u32Lt (u32Max (a - pwCodeOneBase) (b - pwCodeOneBase)) (16 : UInt32) = false := by
                    have ⟨hm1, hm2, _⟩ := u32Max_spec_fs (a - pwCodeOneBase) (b - pwCodeOneBase)
                    cases hlt : u32Lt (u32Max (a - pwCodeOneBase) (b - pwCodeOneBase)) (16 : UInt32) with
                    | false => rfl
                    | true =>
                      have hlt' : (u32Max (a - pwCodeOneBase) (b - pwCodeOneBase)).toNat < 16 :=
                        (u32Lt_eq_true _ _).mp hlt
                      omega
                  simp only [hge16, Bool.false_eq_true, ↓reduceIte]; exact pw_paramsDefined_overflow n
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases h6 : (u32Lt a pwCodeTwoBase && !u32Lt b pwCodeTwoBase) with
              | true =>
                simp only [↓reduceIte]
                split
                · exact hb
                · exact pw_paramsDefined_overflow n
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases h7 : (!u32Lt a pwCodeTwoBase && u32Lt b pwCodeTwoBase) with
                | true =>
                  simp only [↓reduceIte]
                  split
                  · exact ha
                  · exact pw_paramsDefined_overflow n
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]; exact pw_paramsDefined_overflow n

theorem lvlZeronessPwCode_paramsDefined {a : ConIxArena} (hi : ArenaLvlInv a) {n : Nat} :
    ∀ (fuel : Nat) {u : LevelId} {L : Level},
      LvlDenotes a u L → L.allParamsDefined (List.range n) = true →
      (decodePwCode8 (ConIxArena.lvlZeronessPwCodeGo a fuel u &&& (0xFF : UInt32))).paramsDefined (List.range n) = true
  | 0, _, _, _, _ => by unfold ConIxArena.lvlZeronessPwCodeGo; exact pw_paramsDefined_overflow n
  | fuel + 1, u, L, hd, hdef => by
    unfold ConIxArena.lvlZeronessPwCodeGo
    cases haz : a.lvlIsAlwaysZero u with
    | true => simp only [↓reduceIte]; exact pw_paramsDefined_always n
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hnz : a.lvlIsNeverZero u with
      | true => simp only [↓reduceIte]; exact pw_paramsDefined_never n
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hd with
        | zero _ ht =>
          rw [ht]; simp only [show (ltagZero == ltagParam) = false by decide,
            show (ltagZero == ltagIMax) = false by decide,
            show (ltagZero == ltagMax) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact pw_paramsDefined_overflow n
        | succ _ ht _ _ =>
          rw [ht]; simp only [show (ltagSucc == ltagParam) = false by decide,
            show (ltagSucc == ltagIMax) = false by decide,
            show (ltagSucc == ltagMax) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact pw_paramsDefined_overflow n
        | param _ ht ha0 =>
          rw [ht]
          simp only [show (ltagParam == ltagParam) = true by decide, ↓reduceIte]
          simp only [Level.allParamsDefined] at hdef
          have hpLt : (a.lvlArg0 u).toNat < n := by rw [ha0]; exact list_contains_range_iff.mp hdef
          cases hlt : u32Lt (a.lvlArg0 u) (128 : UInt32) with
          | false =>
            unfold pwCodeOfOne; simp only [hlt, Bool.false_eq_true, ↓reduceIte]; exact pw_paramsDefined_overflow n
          | true =>
            have h128 : (a.lvlArg0 u).toNat < 128 := (u32Lt_eq_true _ _).mp hlt
            rw [decodePwCode8_pwCodeOfOne h128, PropWhen.paramsDefined_ifAllZero]
            simp only [List.all_cons, List.all_nil, Bool.and_true]
            exact list_contains_range_iff.mpr hpLt
        | imax _ ht _ ha1 _ hv =>
          rw [ht, ha1]
          simp only [show (ltagIMax == ltagParam) = false by decide,
            show (ltagIMax == ltagIMax) = true by decide, Bool.false_eq_true, ↓reduceIte]
          simp only [Level.allParamsDefined, Bool.and_eq_true] at hdef
          exact lvlZeronessPwCode_paramsDefined hi fuel hv hdef.2
        | max _ ht ha0 ha1 hu hv =>
          rw [ht, ha0, ha1]
          simp only [show (ltagMax == ltagParam) = false by decide,
            show (ltagMax == ltagIMax) = false by decide,
            show (ltagMax == ltagMax) = true by decide, Bool.false_eq_true, ↓reduceIte]
          simp only [Level.allParamsDefined, Bool.and_eq_true] at hdef
          have h1 := lvlZeronessPwCode_paramsDefined hi fuel hu hdef.1
          have h2 := lvlZeronessPwCode_paramsDefined hi fuel hv hdef.2
          split
          · exact pw_paramsDefined_never n
          · exact pwCodeInter_paramsDefined h1 h2

theorem cfkListIdxOf_spec : ∀ (lps : List Nat) (target start : Nat) (res : UInt32),
    start + lps.length < 2 ^ 32 →
    cfkListIdxOf lps target start = res →
    res ≠ notFound32 →
    ∃ (h1 : start ≤ res.toNat) (h2 : res.toNat < start + lps.length),
      lps[res.toNat - start]'(by omega) = target
  | [], _, _, _, _, h, hne => by unfold cfkListIdxOf at h; exact absurd h.symm hne
  | x :: xs, target, start, res, hlt, h, hne => by
    unfold cfkListIdxOf at h
    simp only [List.length_cons] at hlt
    cases hb : Nat.beq x target with
    | true =>
      simp only [hb, ↓reduceIte] at h
      subst h
      have hst : (UInt32.ofNat start).toNat = start := u32_ofNat_toNat_fs (by omega)
      have hxt : x = target := Nat.eq_of_beq_eq_true hb
      refine ⟨by omega, by simp; omega, ?_⟩
      simp [hst, hxt]
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2, h3⟩ := cfkListIdxOf_spec xs target (start + 1) res (by omega) h hne
      refine ⟨by omega, by simp; omega, ?_⟩
      have hsub : res.toNat - start = (res.toNat - (start + 1)) + 1 := by omega
      simp only [hsub, List.getElem_cons_succ]; exact h3

theorem cfkListIdxOf_zero_spec {lps : List Nat} {target : Nat} {res : UInt32}
    (hlt : lps.length < 2 ^ 32) (h : cfkListIdxOf lps target 0 = res) (hne : res ≠ notFound32) :
    ∃ (h2 : res.toNat < lps.length), lps[res.toNat]'h2 = target := by
  obtain ⟨_, h2, h3⟩ := cfkListIdxOf_spec lps target 0 res (by omega) h hne
  exact ⟨by omega, by simpa using h3⟩

theorem substFn_range_eq_of_nodup {lps : List LevelParam} {us : List Level} {φ : LevelParam → Nat}
    (hnd : LevelParam.nodup lps = true) (hlen : us.length = lps.length)
    {i : Nat} (hi : i < lps.length) :
    Level.substFn φ (List.range us.length) us i = Level.substFn φ lps us lps[i] := by
  have h1 : Level.substFn φ (List.range us.length) us i = Level.eval φ (us[i]'(by omega)) := by
    have hgo : ∀ (k : Nat) (vs : List Level) (j : Nat) (hj : j < vs.length),
        Level.substFn φ (List.range' k vs.length) vs (k + j) = Level.eval φ vs[j] := by
      intro k vs; induction vs generalizing k with
      | nil => intro _ hj; simp at hj
      | cons v vs ih =>
        intro j hj; simp only [List.length_cons, List.range'_succ, Level.substFn]
        cases j with
        | zero => simp
        | succ j' =>
          have hadd : k + (j' + 1) = (k + 1) + j' := by omega
          have hne : ¬ (k = (k + 1) + j') := by omega
          rw [hadd]
          simp only [hne, ↓reduceIte]
          exact ih (k + 1) j' (by simp at hj; omega)
    rw [List.range_eq_range']
    simpa using hgo 0 us i (by omega)
  have h2 : Level.substFn φ lps us lps[i] = Level.eval φ (us[i]'(by omega)) := by
    have hgo : ∀ (ps : List LevelParam) (vs : List Level) (j : Nat)
        (_hndP : LevelParam.nodup ps = true) (hlenP : vs.length = ps.length) (hj : j < ps.length),
        Level.substFn φ ps vs ps[j] = Level.eval φ (vs[j]'(by omega)) := by
      intro ps; induction ps with
      | nil => intro _ _ _ _ hj; simp at hj
      | cons p ps ih =>
        intro vs j hndP hlenP hj
        cases vs with
        | nil => simp at hlenP
        | cons v vs =>
          simp only [LevelParam.nodup, Bool.and_eq_true] at hndP
          cases j with
          | zero => simp [Level.substFn]
          | succ j' =>
            simp only [List.length_cons] at hlenP hj
            simp only [List.getElem_cons_succ, Level.substFn]
            have hne : p ≠ ps[j']'(by omega) := by
              intro heq
              have hmem : p ∈ ps := heq ▸ List.getElem_mem (by omega)
              have hc : ps.contains p = true := List.contains_iff_mem.mpr hmem
              rw [hc] at hndP; exact Bool.noConfusion hndP.1
            simp only [hne, ↓reduceIte]
            exact ih vs j' hndP.2 (by omega) (by omega)
    exact hgo lps us i hnd hlen hi
  exact h1.trans h2.symm

theorem cfkEncodePwCode_spec {lps : List LevelParam} {pw : PropWhen}
    (hlt : lps.length < 2 ^ 32) (hnd : LevelParam.nodup lps = true)
    (hv : pwCodeValid (cfkEncodePwCode lps pw) = true) :
    let pw' := decodePwCode8 (cfkEncodePwCode lps pw &&& (0xFF : UInt32))
    pw'.paramsDefined (List.range lps.length) = true ∧
    ∀ us : List Level, us.length = lps.length →
      Level.substPW (List.range us.length) us pw' = Level.substPW lps us pw := by
  have hvalidOv : pwCodeValid pwCodeOverflow = false := by decide
  unfold cfkEncodePwCode at hv ⊢
  cases htl : pw.toList? with
  | none =>
    rw [htl] at hv; dsimp only at hv ⊢
    have hnev : pw = .never := by
      cases pw with
      | never => rfl
      | ifAllZero qs => simp [PropWhen.toList?_ifAllZero] at htl
    rw [hnev]
    refine ⟨pw_paramsDefined_never _, fun us _ => ?_⟩
    rw [decodePwCode8_never_const, PropWhen.eq_iff_holds]; intro φ
    simp
  | some qs =>
    rw [htl] at hv; dsimp only at hv ⊢
    have hpwNe : pw ≠ .never := fun h => by rw [h, PropWhen.toList?_never] at htl; cases htl
    have hpwEq : pw = PropWhen.ifAllZero qs := by
      have h1 : pw.toList = qs := by
        cases pw with
        | never => exact absurd rfl hpwNe
        | ifAllZero ps =>
          rw [PropWhen.toList?_ifAllZero] at htl
          rw [← Option.some.inj htl, PropWhen.toList_ifAllZero]
      rw [← h1, PropWhen.ifAllZero_toList hpwNe]
    rcases qs with _ | ⟨p, _ | ⟨q, _ | _⟩⟩
    · rw [hpwEq]
      refine ⟨pw_paramsDefined_always _, fun us _ => ?_⟩
      rw [decodePwCode8_always_const, PropWhen.eq_iff_holds]; intro φ
      simp [Level.holds_substPW, PropWhen.holds_ifAllZero]
    · dsimp only at hv ⊢
      cases hnf : (cfkListIdxOf lps p 0 == notFound32) with
      | true => simp only [hnf, ↓reduceIte, hvalidOv] at hv; exact Bool.noConfusion hv
      | false =>
        simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        have hne : cfkListIdxOf lps p 0 ≠ notFound32 := fun h => by
          rw [h, beq_self_u32] at hnf; exact Bool.noConfusion hnf
        obtain ⟨hidxLt, hget⟩ := cfkListIdxOf_zero_spec hlt rfl hne
        have h128 : (cfkListIdxOf lps p 0).toNat < 128 := by
          unfold pwCodeOfOne at hv
          cases hlt1 : u32Lt (cfkListIdxOf lps p 0) (128 : UInt32) with
          | true => exact (u32Lt_eq_true _ _).mp hlt1
          | false => rw [hlt1, ite_false_fs, hvalidOv] at hv; exact Bool.noConfusion hv
        rw [decodePwCode8_pwCodeOfOne h128]
        refine ⟨by rw [PropWhen.paramsDefined_ifAllZero]
                   simp only [List.all_cons, List.all_nil, Bool.and_true]
                   exact list_contains_range_iff.mpr hidxLt,
                fun us hus => ?_⟩
        rw [hpwEq, PropWhen.eq_iff_holds]; intro φ
        simp only [Level.holds_substPW, PropWhen.holds_ifAllZero, List.all_cons, List.all_nil, Bool.and_true]
        rw [substFn_range_eq_of_nodup hnd hus hidxLt, hget]
    · dsimp only at hv ⊢
      cases hnf : (cfkListIdxOf lps p 0 == notFound32 || cfkListIdxOf lps q 0 == notFound32) with
      | true => simp only [hnf, ↓reduceIte, hvalidOv] at hv; exact Bool.noConfusion hv
      | false =>
        simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        obtain ⟨hnf1, hnf2⟩ := Bool.or_eq_false_iff.mp hnf
        have hne1 : cfkListIdxOf lps p 0 ≠ notFound32 := fun h => by
          rw [h, beq_self_u32] at hnf1; exact Bool.noConfusion hnf1
        have hne2 : cfkListIdxOf lps q 0 ≠ notFound32 := fun h => by
          rw [h, beq_self_u32] at hnf2; exact Bool.noConfusion hnf2
        obtain ⟨hi1, hg1⟩ := cfkListIdxOf_zero_spec hlt rfl hne1
        obtain ⟨hi2, hg2⟩ := cfkListIdxOf_zero_spec hlt rfl hne2
        have hdec : decodePwCode8 (pwCodeOfTwo (cfkListIdxOf lps p 0) (cfkListIdxOf lps q 0) &&& (0xFF : UInt32)) =
            PropWhen.ifAllZero [(cfkListIdxOf lps p 0).toNat, (cfkListIdxOf lps q 0).toNat] := by
          by_cases heq : cfkListIdxOf lps p 0 = cfkListIdxOf lps q 0
          · have h128 : (cfkListIdxOf lps p 0).toNat < 128 := by
              unfold pwCodeOfTwo pwCodeOfOne at hv
              rw [heq, beq_self_u32, ite_true_fs] at hv
              cases hlt1 : u32Lt (cfkListIdxOf lps q 0) (128 : UInt32) with
              | true => rw [heq]; exact (u32Lt_eq_true _ _).mp hlt1
              | false => rw [hlt1, ite_false_fs, hvalidOv] at hv; exact Bool.noConfusion hv
            unfold pwCodeOfTwo; rw [heq, beq_self_u32, ite_true_fs]
            rw [decodePwCode8_pwCodeOfOne (heq ▸ h128), PropWhen.eq_iff_holds]
            intro φ; simp [PropWhen.holds_ifAllZero]
          · have hneB : (cfkListIdxOf lps p 0 == cfkListIdxOf lps q 0) = false := by
              cases hb : (cfkListIdxOf lps p 0 == cfkListIdxOf lps q 0) with | false => rfl | true => exact absurd ((beqU32_eq_true _ _).mp hb) heq
            have hhi16 : (u32Max (cfkListIdxOf lps p 0) (cfkListIdxOf lps q 0)).toNat < 16 := by
              unfold pwCodeOfTwo at hv; rw [hneB, ite_false_fs] at hv; dsimp only at hv
              cases hlt1 : u32Lt (u32Max _ _) (16 : UInt32) with
              | true => exact (u32Lt_eq_true _ _).mp hlt1
              | false => rw [hlt1, ite_false_fs, hvalidOv] at hv; exact Bool.noConfusion hv
            have ⟨h1, h2, _⟩ := u32Max_spec_fs (cfkListIdxOf lps p 0) (cfkListIdxOf lps q 0)
            exact decodePwCode8_pwCodeOfTwo (by omega) (by omega)
        rw [hdec]
        refine ⟨by rw [PropWhen.paramsDefined_ifAllZero]
                   simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
                   exact ⟨list_contains_range_iff.mpr hi1, list_contains_range_iff.mpr hi2⟩,
                fun us hus => ?_⟩
        rw [hpwEq, PropWhen.eq_iff_holds]; intro φ
        simp only [Level.holds_substPW, PropWhen.holds_ifAllZero, List.all_cons, List.all_nil, Bool.and_true]
        rw [substFn_range_eq_of_nodup hnd hus hi1, hg1,
            substFn_range_eq_of_nodup hnd hus hi2, hg2]
    · dsimp only at hv; rw [hvalidOv] at hv; exact Bool.noConfusion hv

/-! ## Section 3: Exact-Syntax Level Constructors (`EnvLevelSoA` & `ConIxArena`) -/

private theorem u32_lt_16_of_mask_h {x : UInt32} (h : ∀ k, 4 ≤ k → Nat.testBit x.toNat k = false) :
    x.toNat < 16 := by
  by_cases hlt : x.toNat < 16
  · exact hlt
  · exfalso
    have hne : x.toNat / 16 ≠ 0 := by omega
    have h1 : ∀ m, m ≠ 0 → ∃ j, Nat.testBit m j = true := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm
        by_cases hodd : m % 2 = 1
        · exact ⟨0, by simp [Nat.testBit, Nat.shiftRight_zero, hodd]⟩
        · have hdiv : m / 2 ≠ 0 := by omega
          obtain ⟨j, hj⟩ := ih (m / 2) (by omega) hdiv
          exact ⟨j + 1, by rw [Nat.testBit_succ]; exact hj⟩
    obtain ⟨j, hj⟩ := h1 _ hne
    have hbit : Nat.testBit x.toNat (j + 4) = true := by
      rw [show x.toNat / 16 = x.toNat >>> 4 by rw [Nat.shiftRight_eq_div_pow]] at hj
      rw [Nat.testBit_shiftRight, Nat.add_comm] at hj; exact hj
    rw [h (j + 4) (by omega)] at hbit; exact Bool.noConfusion hbit

private theorem u32_and_bit_ne0_h (x m : UInt32) (k : Nat) (_hk : k < 32)
    (hm : m.toNat = 2 ^ k) : ((x &&& m) != (0 : UInt32)) = Nat.testBit x.toNat k := by
  have h1 : (x &&& m).toNat = if Nat.testBit x.toNat k then 2 ^ k else 0 := by
    rw [UInt32.toNat_and, hm]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    cases hb : Nat.testBit x.toNat k <;> by_cases hkj : k = j
    · subst hkj; simp [hb]
    · simp [hkj]
    · subst hkj; simp [hb]
    · simp [hkj]
  have hne : ((x &&& m) != (0 : UInt32)) = !beqU32 (x &&& m) (0 : UInt32) := rfl
  rw [hne]
  cases hb : Nat.testBit x.toNat k with
  | true =>
    simp only [hb, ↓reduceIte] at h1
    cases hbe : beqU32 (x &&& m) (0 : UInt32) with
    | false => rfl
    | true =>
      have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hbe)
      rw [h1] at this; exact absurd this (Nat.ne_of_gt (Nat.two_pow_pos k))
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1
    have h0 : (x &&& m) = (0 : UInt32) := u32_eq_of_toNat_eq_fs h1
    rw [h0, (beqU32_eq_true _ _).mpr rfl]; rfl

private theorem fl_max_lt_16 (fu fv : UInt32) :
    (((fu ||| fv) &&& (lflagHasParam ||| lflagNeverZero)) ||| ((fu &&& fv) &&& lflagAlwaysZero)).toNat < 16 :=
  u32_lt_16_of_mask_h fun k hk => by
    have hp1 : 16 ≤ 2 ^ k := Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hk)
    have h1 : Nat.testBit lflagHasParam.toNat k = false := by
      have : lflagHasParam.toNat < 16 := by decide
      exact Nat.testBit_lt_two_pow (by omega)
    have h2 : Nat.testBit lflagNeverZero.toNat k = false := by
      have : lflagNeverZero.toNat < 16 := by decide
      exact Nat.testBit_lt_two_pow (by omega)
    have h3 : Nat.testBit lflagAlwaysZero.toNat k = false := by
      have : lflagAlwaysZero.toNat < 16 := by decide
      exact Nat.testBit_lt_two_pow (by omega)
    simp [UInt32.toNat_or, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]

private theorem fl_imax_lt_16 (fu fv : UInt32) :
    (((fu ||| fv) &&& lflagHasParam) ||| (fv &&& (lflagAlwaysZero ||| lflagNeverZero))).toNat < 16 :=
  u32_lt_16_of_mask_h fun k hk => by
    have hp1 : 16 ≤ 2 ^ k := Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hk)
    have h1 : Nat.testBit lflagHasParam.toNat k = false := by
      have : lflagHasParam.toNat < 16 := by decide
      exact Nat.testBit_lt_two_pow (by omega)
    have h2 : Nat.testBit lflagNeverZero.toNat k = false := by
      have : lflagNeverZero.toNat < 16 := by decide
      exact Nat.testBit_lt_two_pow (by omega)
    have h3 : Nat.testBit lflagAlwaysZero.toNat k = false := by
      have : lflagAlwaysZero.toNat < 16 := by decide
      exact Nat.testBit_lt_two_pow (by omega)
    simp [UInt32.toNat_or, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]

/-- Exact-syntax `EnvLevelSoA` `ltagMax` constructor spec (shared by `mkEnvMaxExactIxe` & `mkEnvMaxExactCfk`). -/
theorem mkEnvMaxExact_spec {ce : ConIxEnv} (hce : EnvSoAInv ce)
    {u v : LevelId} {Lu Lv : Level}
    (hu : LvlDenotes (ConIxArena.ofEnv ce 64 64) u Lu)
    (hv : LvlDenotes (ConIxArena.ofEnv ce 64 64) v Lv) :
    let fu := ce.levels.flagsAt u.toNat
    let fv := ce.levels.flagsAt v.toNat
    let fl := ((fu ||| fv) &&& (lflagHasParam ||| lflagNeverZero)) ||| ((fu &&& fv) &&& lflagAlwaysZero)
    let (el', id) := ce.levels.internRaw ltagMax u v fl
    let ce' := { ce with levels := el' }
    ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false → LvlDenotes (ConIxArena.ofEnv ce' 64 64) id (.max Lu Lv)) := by
  have hsp := EnvLevelSoA.mkMaxCore_spec 0 hce hu hv
  dsimp only [EnvLevelSoA.mkMaxCore] at hsp ⊢
  have hraw := EnvLevelSoA.internRaw_spec ce.levels ltagMax u v
    (((ce.levels.flagsAt u.toNat ||| ce.levels.flagsAt v.toNat) &&& (lflagHasParam ||| lflagNeverZero)) |||
     ((ce.levels.flagsAt u.toNat &&& ce.levels.flagsAt v.toNat) &&& lflagAlwaysZero))
    hce.wf.2.1 hce.wf.2.2.1 hce.lvlsMax
  rcases h : ce.levels.internRaw ltagMax u v
      (((ce.levels.flagsAt u.toNat ||| ce.levels.flagsAt v.toNat) &&& (lflagHasParam ||| lflagNeverZero)) |||
       ((ce.levels.flagsAt u.toNat &&& ce.levels.flagsAt v.toNat) &&& lflagAlwaysZero)) with ⟨el', id⟩
  rw [h] at hsp hraw; dsimp only at hsp hraw ⊢
  refine ⟨hsp.1, hsp.2.1, fun hns => ?_⟩
  rcases hraw with ⟨_, rfl⟩ | ⟨rfl, hlt, hnsI, htag, ha0, ha1⟩ |
    ⟨hsz, _, _, _, rfl, hnsI, _, hinfNew, ha0New, ha1New⟩
  · rw [isSentinel32_fallback] at hns; exact Bool.noConfusion hns
  · exact .max ((ofEnv_liveLvl_iff 64 64 id).mpr ⟨hnsI, hlt⟩)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hnsI]; exact htag.trans (by decide))
      (by unfold ConIxArena.lvlArg0; simp [hnsI]; exact ha0)
      (by unfold ConIxArena.lvlArg1; simp [hnsI]; exact ha1) hu hv
  · have hu' := lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64)
      (a₂ := ConIxArena.ofEnv { ce with levels := el' } 64 64) (by simpa [env_ofEnv] using hsp.1) rfl hu
    have hv' := lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64)
      (a₂ := ConIxArena.ofEnv { ce with levels := el' } 64 64) (by simpa [env_ofEnv] using hsp.1) rfl hv
    have hidNat : (UInt32.ofNat ce.levels.info.size).toNat = ce.levels.info.size :=
      u32_ofNat_toNat_fs (by have := hce.lvlsMax; omega)
    let fl := ((ce.levels.flagsAt u.toNat ||| ce.levels.flagsAt v.toNat) &&& (lflagHasParam ||| lflagNeverZero)) |||
              ((ce.levels.flagsAt u.toNat &&& ce.levels.flagsAt v.toNat) &&& lflagAlwaysZero)
    have hflLt : fl.toNat < 16 := fl_max_lt_16 _ _
    have hflEq : (fl &&& (0x0F : UInt32)) = fl := u32_eq_of_toNat_eq_fs (by
      rw [UInt32.toNat_and, show (0x0F : UInt32).toNat = 2 ^ 4 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hflLt])
    have hdec := packLvlInfo_decode_h ltagMax fl (by decide) hflLt
    change el'.infoAt ce.levels.info.size = packLvlInfo (ltagMax &&& 15) (fl &&& 15) at hinfNew
    rw [show (ltagMax &&& (0x0F : UInt32)) = ltagMax by decide, hflEq] at hinfNew
    exact .max ((ofEnv_liveLvl_iff 64 64 _).mpr ⟨hnsI, by rw [hidNat]; dsimp; omega⟩)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hnsI, hidNat, hinfNew]; exact hdec.1)
      (by unfold ConIxArena.lvlArg0; simp [hnsI, hidNat, ha0New])
      (by unfold ConIxArena.lvlArg1; simp [hnsI, hidNat, ha1New]) hu' hv'

private theorem envLvl_extend_one_h {ce : ConIxEnv} {el' : EnvLevelSoA}
    (hce : EnvSoAInv ce)
    (hsz : el'.info.size = ce.levels.info.size + 1)
    (hmax : el'.info.size < 2 ^ 29)
    (ha0sz : el'.arg0.size = el'.info.size) (ha1sz : el'.arg1.size = el'.info.size)
    (hagree : ∀ i, i < ce.levels.info.size →
      el'.infoAt i = ce.levels.infoAt i ∧ el'.arg0At i = ce.levels.arg0At i ∧ el'.arg1At i = ce.levels.arg1At i)
    {Lnew : Level}
    (hdenNew : LvlDenotes (ConIxArena.ofEnv { ce with levels := el' } 64 64) (UInt32.ofNat ce.levels.info.size) Lnew)
    (hclosedNew :
      (el'.tagAt ce.levels.info.size = ltagSucc →
        LiveLvlHandle (ConIxArena.ofEnv { ce with levels := el' } 64 64) (el'.arg0At ce.levels.info.size)) ∧
      ((el'.tagAt ce.levels.info.size = ltagMax ∨ el'.tagAt ce.levels.info.size = ltagIMax) →
        LiveLvlHandle (ConIxArena.ofEnv { ce with levels := el' } 64 64) (el'.arg0At ce.levels.info.size) ∧
        LiveLvlHandle (ConIxArena.ofEnv { ce with levels := el' } 64 64) (el'.arg1At ce.levels.info.size)))
    (hflagsNew :
      (el'.isAlwaysZeroAt ce.levels.info.size = true → ∀ φ, Level.eval φ Lnew = 0) ∧
      (el'.isNeverZeroAt ce.levels.info.size = true → ∀ φ, 0 < Level.eval φ Lnew) ∧
      (el'.hasParamAt ce.levels.info.size = false → ∀ φ₁ φ₂, Level.eval φ₁ Lnew = Level.eval φ₂ Lnew)) :
    let ce' := { ce with levels := el' }
    ConIxEnvExt ce ce' ∧ EnvSoAInv ce' := by
  let ce' : ConIxEnv := { ce with levels := el' }
  let a1 := ConIxArena.ofEnv ce 64 64
  let a2 := ConIxArena.ofEnv ce' 64 64
  have hext : ConIxEnvExt ce ce' :=
    { ConIxEnvExt.refl ce with lvlsLe := by dsimp [ce']; omega, lvlsAgree := hagree }
  have hextA : ConIxEnvExt a1.env a2.env := by simpa [a1, a2, env_ofEnv] using hext
  have hscrL : a2.scratchLvls = a1.scratchLvls := rfl
  have hscrE : a2.scratchExprs = a1.scratchExprs := rfl
  have htag0 : el'.tagAt 0 = ltagZero := by
    unfold EnvLevelSoA.tagAt; rw [(hagree 0 hce.wf.1).1]; exact hce.wf.2.2.2.1
  have hwf' : ce'.wellFormed :=
    ⟨by dsimp [ce']; have := hce.wf.1; omega, ha0sz, ha1sz, htag0,
     hce.wf.2.2.2.2.1, hce.wf.2.2.2.2.2.1, hce.wf.2.2.2.2.2.2.1, hce.wf.2.2.2.2.2.2.2⟩
  have hlc' : ArenaLvlClosed a2 := by
    intro u hu
    have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hu
    by_cases hold : u.toNat < ce.levels.info.size
    · have hu0 : LiveLvlHandle a1 u := (ofEnv_liveLvl_iff 64 64 u).mpr ⟨hns, hold⟩
      have hcl0 := hce.lvlClosed u hu0
      have ag := lvlInfo_of_envExt hextA hscrL hu0
      have ht : a2.lvlTag u = a1.lvlTag u := by unfold ConIxArena.lvlTag; rw [ag.1]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [ag.2.1]; exact liveLvl_of_envExt hextA hscrL (hcl0.1 (ht ▸ h))
      · rw [ag.2.1, ag.2.2]
        have ⟨c0, c1⟩ := hcl0.2 (ht ▸ h)
        exact ⟨liveLvl_of_envExt hextA hscrL c0, liveLvl_of_envExt hextA hscrL c1⟩
    · have huEq : u.toNat = ce.levels.info.size := by dsimp [ce'] at hlt; omega
      have ht : a2.lvlTag u = el'.tagAt ce.levels.info.size := by
        unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [a2, hns, ce', huEq]; rfl
      have ha0 : a2.lvlArg0 u = el'.arg0At ce.levels.info.size := by
        unfold ConIxArena.lvlArg0; simp [a2, hns, ce', huEq]
      have ha1 : a2.lvlArg1 u = el'.arg1At ce.levels.info.size := by
        unfold ConIxArena.lvlArg1; simp [a2, hns, ce', huEq]
      rw [ht, ha0, ha1]; exact hclosedNew
  have hrestrict : ∀ {u : LevelId} {L : Level}, LvlDenotes a2 u L → LiveLvlHandle a1 u → LvlDenotes a1 u L := by
    intro u L hd
    induction hd with
    | @zero u _ ht =>
      intro hu0; have ag := lvlInfo_of_envExt hextA hscrL hu0
      exact .zero hu0 (by unfold ConIxArena.lvlTag at ht ⊢; rw [← ag.1]; exact ht)
    | @succ u x _ _ ht ha0 _ ih =>
      intro hu0; have ag := lvlInfo_of_envExt hextA hscrL hu0
      have ht0 : a1.lvlTag u = ltagSucc := by unfold ConIxArena.lvlTag at ht ⊢; rw [← ag.1]; exact ht
      have ha00 : a1.lvlArg0 u = x := by rw [← ag.2.1]; exact ha0
      exact .succ hu0 ht0 ha00 (ih (ha00 ▸ (hce.lvlClosed u hu0).1 ht0))
    | @max u x y _ _ _ ht ha0 ha1 _ _ ih0 ih1 =>
      intro hu0; have ag := lvlInfo_of_envExt hextA hscrL hu0
      have ht0 : a1.lvlTag u = ltagMax := by unfold ConIxArena.lvlTag at ht ⊢; rw [← ag.1]; exact ht
      have ha00 : a1.lvlArg0 u = x := by rw [← ag.2.1]; exact ha0
      have ha10 : a1.lvlArg1 u = y := by rw [← ag.2.2]; exact ha1
      have ⟨c0, c1⟩ := (hce.lvlClosed u hu0).2 (Or.inl ht0)
      exact .max hu0 ht0 ha00 ha10 (ih0 (ha00 ▸ c0)) (ih1 (ha10 ▸ c1))
    | @imax u x y _ _ _ ht ha0 ha1 _ _ ih0 ih1 =>
      intro hu0; have ag := lvlInfo_of_envExt hextA hscrL hu0
      have ht0 : a1.lvlTag u = ltagIMax := by unfold ConIxArena.lvlTag at ht ⊢; rw [← ag.1]; exact ht
      have ha00 : a1.lvlArg0 u = x := by rw [← ag.2.1]; exact ha0
      have ha10 : a1.lvlArg1 u = y := by rw [← ag.2.2]; exact ha1
      have ⟨c0, c1⟩ := (hce.lvlClosed u hu0).2 (Or.inr ht0)
      exact .imax hu0 ht0 ha00 ha10 (ih0 (ha00 ▸ c0)) (ih1 (ha10 ▸ c1))
    | @param u p _ ht ha0 =>
      intro hu0; have ag := lvlInfo_of_envExt hextA hscrL hu0
      exact .param hu0 (by unfold ConIxArena.lvlTag at ht ⊢; rw [← ag.1]; exact ht) (by rw [← ag.2.1]; exact ha0)
  have hlf' : LvlFlagsSound a2 := by
    intro u L hd
    have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hd.live
    by_cases hold : u.toNat < ce.levels.info.size
    · have hu0 : LiveLvlHandle a1 u := (ofEnv_liveLvl_iff 64 64 u).mpr ⟨hns, hold⟩
      have hd0 := hrestrict hd hu0
      have ag := lvlInfo_of_envExt hextA hscrL hu0
      have hf := hce.lvlFlags hd0
      unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlIsNeverZero ConIxArena.lvlHasParam ConIxArena.lvlFlags at hf ⊢
      rw [ag.1]; exact hf
    · have huEq : u = UInt32.ofNat ce.levels.info.size := u32_eq_of_toNat_eq_fs (by
        rw [u32_ofNat_toNat_fs (by have := hce.lvlsMax; omega)]; dsimp [ce'] at hlt; omega)
      subst huEq
      have hLeq : L = Lnew := hd.det hdenNew
      subst hLeq
      have hto : (UInt32.ofNat ce.levels.info.size).toNat = ce.levels.info.size :=
        u32_ofNat_toNat_fs (by have := hce.lvlsMax; omega)
      have hflEq : a2.lvlFlags (UInt32.ofNat ce.levels.info.size) = el'.flagsAt ce.levels.info.size := by
        unfold ConIxArena.lvlFlags ConIxArena.lvlInfo
        simp only [a2, hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, ce', hto, u32_or_zero]; rfl
      refine ⟨fun haz => hflagsNew.1 (by unfold EnvLevelSoA.isAlwaysZeroAt; unfold ConIxArena.lvlIsAlwaysZero at haz; rw [← hflEq]; exact haz),
              fun hnz => hflagsNew.2.1 (by unfold EnvLevelSoA.isNeverZeroAt; unfold ConIxArena.lvlIsNeverZero at hnz; rw [← hflEq]; exact hnz),
              fun hnp => hflagsNew.2.2 (by unfold EnvLevelSoA.hasParamAt; unfold ConIxArena.lvlHasParam at hnp; rw [← hflEq]; exact hnp)⟩
  have haEnv1 : a1.env = ce := env_ofEnv ce 64 64
  have haEnv2 : a2.env = ce' := env_ofEnv ce' 64 64
  have hExprsEq : a2.env.exprs = a1.env.exprs := by rw [haEnv1, haEnv2]
  have hRealEq : ∀ e, RealExprHandle a2 e ↔ RealExprHandle a1 e := fun e => by
    unfold RealExprHandle; rw [hExprsEq, hscrE]
  have hInfoEq : ∀ e, a2.exprInfo e = a1.exprInfo e := fun e => by
    unfold ConIxArena.exprInfo; rw [hExprsEq, hscrE]
  have hTagEq : ∀ e, a2.exprTag e = a1.exprTag e := fun e => by
    unfold ConIxArena.exprTag; rw [hInfoEq]
  have hA0Eq : ∀ e, a2.exprArg0 e = a1.exprArg0 e := fun e => by
    unfold ConIxArena.exprArg0; rw [hExprsEq, hscrE]
  have hA1Eq : ∀ e, a2.exprArg1 e = a1.exprArg1 e := fun e => by
    unfold ConIxArena.exprArg1; rw [hExprsEq, hscrE]
  have hPwEq : ∀ e, a2.exprPwCode e = a1.exprPwCode e := fun e => by
    unfold ConIxArena.exprPwCode; rw [hInfoEq]
  have hMaskLoEq : ∀ e, a2.exprMaskLo e = a1.exprMaskLo e := fun e => by
    unfold ConIxArena.exprMaskLo; rw [hExprsEq, hscrE]
  have hMaskHiEq : ∀ e, a2.exprMaskHi e = a1.exprMaskHi e := fun e => by
    unfold ConIxArena.exprMaskHi; rw [hExprsEq, hscrE]
  have hKeyEq : ∀ c, a2.env.keyOfCid c = a1.env.keyOfCid c := fun c => by
    rw [haEnv1, haEnv2]; rfl
  have hSlEq : ∀ p, LiveLvlSlice a2 p ↔ LiveLvlSlice a1 p := fun p => by
    unfold LiveLvlSlice; rw [hExprsEq, hscrE]
  have hSlElEq : ∀ p i, a2.lvlSliceElemAt p i = a1.lvlSliceElemAt p i := fun p i => by
    unfold ConIxArena.lvlSliceElemAt; rw [hExprsEq, hscrE]
  have hExEq : ∀ x, LiveExtraHandle a2 x ↔ LiveExtraHandle a1 x := fun x => by
    unfold LiveExtraHandle; rw [hExprsEq, hscrE]
  have hEx0Eq : ∀ x, a2.extra0At x = a1.extra0At x := fun x => by
    unfold ConIxArena.extra0At; rw [hExprsEq, hscrE]
  have hEx1Eq : ∀ x, a2.extra1At x = a1.extra1At x := fun x => by
    unfold ConIxArena.extra1At; rw [hExprsEq, hscrE]
  have hNatEq : ∀ x, LiveNatHandle a2 x ↔ LiveNatHandle a1 x := fun x => by
    unfold LiveNatHandle; rw [hExprsEq, hscrE]
  have hNatPEq : ∀ x, a2.natPoolAt x = a1.natPoolAt x := fun x => by
    unfold ConIxArena.natPoolAt; rw [hExprsEq, hscrE]
  have hStrOffEq : ∀ s, a2.strOffAt s = a1.strOffAt s := fun s => by
    unfold ConIxArena.strOffAt; rw [hExprsEq, hscrE]
  have hStrByteEq : ∀ s i, a2.strByteAt s i = a1.strByteAt s i := fun s i => by
    unfold ConIxArena.strByteAt; rw [hExprsEq, hscrE]
  have hStrEq : ∀ s l, LiveStrHandle a2 s l ↔ LiveStrHandle a1 s l := fun s l => by
    unfold LiveStrHandle; rw [hStrOffEq, hExprsEq, hscrE]
  have hStrSEq : ∀ e, a2.strLitToString e = a1.strLitToString e := fun e => by
    unfold ConIxArena.strLitToString; dsimp only
    have hloop : ∀ isScr off len r k acc,
        ConIxArena.strLitBytesLoop a2 isScr off len r k acc =
        ConIxArena.strLitBytesLoop a1 isScr off len r k acc := by
      intro isScr off len r; induction r with
      | zero => intro _ _; rfl
      | succ r ih =>
        intro k acc; unfold ConIxArena.strLitBytesLoop; split
        · rfl
        · rw [hStrByteEq]; exact ih (k + 1) _
    rw [hA0Eq, hA1Eq, hStrOffEq, hloop]
  have hecl' : ArenaExprClosed a2 := by
    intro e hr
    have hcl0 := hce.exprClosed e ((hRealEq e).mp hr)
    refine ⟨fun h => (hRealEq _).mpr (by rw [hA1Eq]; exact hcl0.1 (hTagEq e ▸ h)),
            fun h => by rw [hA0Eq]; exact liveLvl_of_envExt hextA hscrL (hcl0.2.1 (hTagEq e ▸ h)),
            fun h => by rw [hA1Eq]; exact liveLvl_of_envExt hextA hscrL (hcl0.2.2.1 (hTagEq e ▸ h)),
            fun h => let ⟨hsl, hel⟩ := hcl0.2.2.2.1 (hTagEq e ▸ h)
              ⟨by rw [hA1Eq]; exact (hSlEq _).mpr hsl, fun i hi => by
                rw [hA1Eq, hSlElEq]; exact liveLvl_of_envExt hextA hscrL (hel i (by rw [← hA1Eq]; exact hi))⟩,
            fun h => let ⟨c0, c1⟩ := hcl0.2.2.2.2.1 (by rwa [← hTagEq e])
              ⟨by rw [hA0Eq]; exact (hRealEq _).mpr c0, by rw [hA1Eq]; exact (hRealEq _).mpr c1⟩,
            fun h => let ⟨c0, cx, cx0, cx1⟩ := hcl0.2.2.2.2.2.1 (hTagEq e ▸ h)
              ⟨by rw [hA0Eq]; exact (hRealEq _).mpr c0,
               by rw [hA1Eq]; exact (hExEq _).mpr cx,
               by rw [hA1Eq, hEx0Eq]; exact (hRealEq _).mpr cx0,
               by rw [hA1Eq, hEx1Eq]; exact (hRealEq _).mpr cx1⟩,
            fun h => by rw [hA0Eq]; exact (hNatEq _).mpr (hcl0.2.2.2.2.2.2.1 (hTagEq e ▸ h)),
            fun h => by rw [hA0Eq, hA1Eq]; exact (hStrEq _ _).mpr (hcl0.2.2.2.2.2.2.2.1 (hTagEq e ▸ h)),
            fun h => let ⟨cx, cx1⟩ := hcl0.2.2.2.2.2.2.2.2 (hTagEq e ▸ h)
              ⟨by rw [hA1Eq]; exact (hExEq _).mpr cx,
               by rw [hA1Eq, hEx1Eq]; exact (hRealEq _).mpr cx1⟩⟩
  have hER : ∀ {e E}, ExprDenotes a2 e E → ExprDenotes a1 e E := by
    intro e E hd
    induction hd with
    | @bvar e idx hr ht ha0 => exact .bvar ((hRealEq e).mp hr) (hTagEq e ▸ ht) (hA0Eq e ▸ ha0)
    | @fvar e fid ty Ty hr ht ha0 ha1 _ ih =>
      exact .fvar ((hRealEq e).mp hr) (hTagEq e ▸ ht) (hA0Eq e ▸ ha0) (hA1Eq e ▸ ha1) ih
    | @sort e u L hr ht ha0 hu =>
      have hr0 := (hRealEq e).mp hr
      have ht0 : a1.exprTag e = etagSort := hTagEq e ▸ ht
      have ha00 : a1.exprArg0 e = u := hA0Eq e ▸ ha0
      exact .sort hr0 ht0 ha00 (hrestrict hu (ha00 ▸ (hce.exprClosed e hr0).2.1 ht0))
    | @const0 e cid hr ht ha0 =>
      rw [hKeyEq cid]; exact .const0 ((hRealEq e).mp hr) (hTagEq e ▸ ht) (hA0Eq e ▸ ha0)
    | @const1 e cid u L hr ht ha0 ha1 hu =>
      have hr0 := (hRealEq e).mp hr
      have ht0 : a1.exprTag e = etagConst1 := hTagEq e ▸ ht
      have ha10 : a1.exprArg1 e = u := hA1Eq e ▸ ha1
      rw [hKeyEq cid]
      exact .const1 hr0 ht0 (hA0Eq e ▸ ha0) ha10 (hrestrict hu (ha10 ▸ (hce.exprClosed e hr0).2.2.1 ht0))
    | @const e cid p us hr ht ha0 ha1 hsl hlen hus =>
      have hr0 := (hRealEq e).mp hr
      have ht0 : a1.exprTag e = etagConst := hTagEq e ▸ ht
      have ha10 : a1.exprArg1 e = p := hA1Eq e ▸ ha1
      have ⟨hsl0, hel0⟩ := (hce.exprClosed e hr0).2.2.2.1 ht0
      rw [ha10] at hsl0 hel0; rw [hKeyEq cid]
      exact .const hr0 ht0 (hA0Eq e ▸ ha0) ha10 hsl0 hlen
        (fun i hi => hrestrict (hSlElEq p i ▸ hus i hi) (hel0 i (hlen ▸ hi)))
    | @app e f x F X hr ht ha0 ha1 _ _ ih0 ih1 =>
      exact .app ((hRealEq e).mp hr) (hTagEq e ▸ ht) (hA0Eq e ▸ ha0) (hA1Eq e ▸ ha1) ih0 ih1
    | @lam e d b D B hr ht ha0 ha1 _ _ ih0 ih1 =>
      rw [hPwEq e]
      exact .lam ((hRealEq e).mp hr) (hTagEq e ▸ ht) (hA0Eq e ▸ ha0) (hA1Eq e ▸ ha1) ih0 ih1
    | @forallE e d b D B hr ht ha0 ha1 _ _ ih0 ih1 =>
      rw [hPwEq e]
      exact .forallE ((hRealEq e).mp hr) (hTagEq e ▸ ht) (hA0Eq e ▸ ha0) (hA1Eq e ▸ ha1) ih0 ih1
    | @letE e ty ex v b Ty V B hr ht ha0 ha1 hex hx0 hx1 _ _ _ iht ihv ihb =>
      exact .letE ((hRealEq e).mp hr) (hTagEq e ▸ ht) (hA0Eq e ▸ ha0) (hA1Eq e ▸ ha1)
        ((hExEq ex).mp hex) (hEx0Eq ex ▸ hx0) (hEx1Eq ex ▸ hx1) iht ihv ihb
    | @natImm e lo hi hr ht ha0 ha1 =>
      exact .natImm ((hRealEq e).mp hr) (hTagEq e ▸ ht) (hA0Eq e ▸ ha0) (hA1Eq e ▸ ha1)
    | @natBig e nh hr ht ha0 hnat =>
      rw [hNatPEq nh]
      exact .natBig ((hRealEq e).mp hr) (hTagEq e ▸ ht) (hA0Eq e ▸ ha0) ((hNatEq nh).mp hnat)
    | @strLit e sh len hr ht ha0 ha1 hstr =>
      rw [hStrSEq e]
      exact .strLit ((hRealEq e).mp hr) (hTagEq e ▸ ht) (hA0Eq e ▸ ha0) (hA1Eq e ▸ ha1) ((hStrEq sh len.toNat).mp hstr)
    | @proj e scid ex fidx sub Sub hr ht ha0 ha1 hex hx0 hx1 _ ih =>
      rw [hKeyEq scid]
      exact .proj ((hRealEq e).mp hr) (hTagEq e ▸ ht) (hA0Eq e ▸ ha0) (hA1Eq e ▸ ha1)
        ((hExEq ex).mp hex) (hEx0Eq ex ▸ hx0) (hEx1Eq ex ▸ hx1) ih
  have hmo' : ∀ {e E}, ExprDenotes a2 e E → ExprMetaOk a2 e E := fun {e E} hd => by
    have hm := hce.metaOk (hER hd)
    refine ⟨by rw [hMaskLoEq, hMaskHiEq]; exact hm.mask,
            by unfold ConIxArena.exprBVarBound; rw [hInfoEq]; exact hm.bvb,
            by unfold ConIxArena.exprHasFVar; rw [hInfoEq]; exact hm.noFVar,
            by unfold ConIxArena.exprHasLP; rw [hInfoEq]; exact hm.noLP,
            fun hpf => proofFastSpec_of_same_consts_keys (ce₁ := a1.env) (ce₂ := a2.env)
              (by rw [haEnv1, haEnv2]) (by rw [haEnv1, haEnv2])
              (hm.proofFast (by unfold ConIxArena.exprIsProofFast at hpf ⊢; rw [← hInfoEq]; exact hpf))⟩
  exact ⟨hext, ⟨hwf', hmax, hce.pagesInv, hlc', hlf', hecl', hmo'⟩⟩

/-- Exact-syntax `EnvLevelSoA` `ltagIMax` constructor spec (shared by `mkEnvIMaxExactIxe` & `mkEnvIMaxExactCfk`). -/
theorem mkEnvIMaxExact_spec {ce : ConIxEnv} (hce : EnvSoAInv ce)
    {u v : LevelId} {Lu Lv : Level}
    (hu : LvlDenotes (ConIxArena.ofEnv ce 64 64) u Lu)
    (hv : LvlDenotes (ConIxArena.ofEnv ce 64 64) v Lv) :
    let fu := ce.levels.flagsAt u.toNat
    let fv := ce.levels.flagsAt v.toNat
    let fl := ((fu ||| fv) &&& lflagHasParam) ||| (fv &&& (lflagAlwaysZero ||| lflagNeverZero))
    let (el', id) := ce.levels.internRaw ltagIMax u v fl
    let ce' := { ce with levels := el' }
    ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false → LvlDenotes (ConIxArena.ofEnv ce' 64 64) id (.imax Lu Lv)) := by
  dsimp only
  let fl := ((ce.levels.flagsAt u.toNat ||| ce.levels.flagsAt v.toNat) &&& lflagHasParam) |||
            (ce.levels.flagsAt v.toNat &&& (lflagAlwaysZero ||| lflagNeverZero))
  have hflLt : fl.toNat < 16 := fl_imax_lt_16 _ _
  have hraw := EnvLevelSoA.internRaw_spec ce.levels ltagIMax u v fl hce.wf.2.1 hce.wf.2.2.1 hce.lvlsMax
  change let (el', id) := ce.levels.internRaw ltagIMax u v fl; _
  rcases h : ce.levels.internRaw ltagIMax u v fl with ⟨el', id⟩
  rw [h] at hraw; dsimp only at hraw ⊢
  rcases hraw with ⟨rfl, rfl⟩ | ⟨rfl, hlt, hns, htag, ha0, ha1⟩ |
    ⟨hsz, hmax, ha0sz, ha1sz, rfl, hns, hagree, hinfNew, ha0New, ha1New⟩
  · exact ⟨ConIxEnvExt.refl _, hce, fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
  · refine ⟨ConIxEnvExt.refl _, hce, fun _ => ?_⟩
    exact .imax ((ofEnv_liveLvl_iff 64 64 id).mpr ⟨hns, hlt⟩)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hns]; exact htag.trans (by decide))
      (by unfold ConIxArena.lvlArg0; simp [hns]; exact ha0)
      (by unfold ConIxArena.lvlArg1; simp [hns]; exact ha1) hu hv
  · let ce' : ConIxEnv := { ce with levels := el' }
    have hflEq : (fl &&& (0x0F : UInt32)) = fl := u32_eq_of_toNat_eq_fs (by
      rw [UInt32.toNat_and, show (0x0F : UInt32).toNat = 2 ^ 4 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hflLt])
    rw [show (ltagIMax &&& (0x0F : UInt32)) = ltagIMax by decide, hflEq] at hinfNew
    have hdec := packLvlInfo_decode_h ltagIMax fl (by decide) hflLt
    have hext0 : ConIxEnvExt ce ce' :=
      { ConIxEnvExt.refl ce with lvlsLe := by dsimp [ce']; omega, lvlsAgree := hagree }
    have hu' := lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
      (by simpa [env_ofEnv] using hext0) rfl hu
    have hv' := lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
      (by simpa [env_ofEnv] using hext0) rfl hv
    have hidNat : (UInt32.ofNat ce.levels.info.size).toNat = ce.levels.info.size :=
      u32_ofNat_toNat_fs (by have := hce.lvlsMax; omega)
    have hdenNew : LvlDenotes (ConIxArena.ofEnv ce' 64 64) (UInt32.ofNat ce.levels.info.size) (.imax Lu Lv) :=
      .imax ((ofEnv_liveLvl_iff 64 64 _).mpr ⟨hns, by rw [hidNat]; dsimp [ce']; omega⟩)
        (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hns, ce', hidNat, hinfNew]; exact hdec.1)
        (by unfold ConIxArena.lvlArg0; simp [hns, ce', hidNat, ha0New])
        (by unfold ConIxArena.lvlArg1; simp [hns, ce', hidNat, ha1New]) hu' hv'
    have ⟨hnsU, _⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hu.live
    have ⟨hnsV, _⟩ := (ofEnv_liveLvl_iff 64 64 v).mp hv.live
    have hAzV : ce.levels.isAlwaysZeroAt v.toNat = true → ∀ φ, Level.eval φ Lv = 0 := fun hz =>
      (hce.lvlFlags hv).1 (by
        unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlFlags ConIxArena.lvlInfo
        simp only [hnsV, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]; exact hz)
    have hNzV : ce.levels.isNeverZeroAt v.toNat = true → ∀ φ, 0 < Level.eval φ Lv := fun hnz =>
      (hce.lvlFlags hv).2.1 (by
        unfold ConIxArena.lvlIsNeverZero ConIxArena.lvlFlags ConIxArena.lvlInfo
        simp only [hnsV, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]; exact hnz)
    have hNpU : ce.levels.hasParamAt u.toNat = false → ∀ φ₁ φ₂, Level.eval φ₁ Lu = Level.eval φ₂ Lu := fun hnp =>
      (hce.lvlFlags hu).2.2 (by
        unfold ConIxArena.lvlHasParam ConIxArena.lvlFlags ConIxArena.lvlInfo
        simp only [hnsU, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]; exact hnp)
    have hNpV : ce.levels.hasParamAt v.toNat = false → ∀ φ₁ φ₂, Level.eval φ₁ Lv = Level.eval φ₂ Lv := fun hnp =>
      (hce.lvlFlags hv).2.2 (by
        unfold ConIxArena.lvlHasParam ConIxArena.lvlFlags ConIxArena.lvlInfo
        simp only [hnsV, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]; exact hnp)
    have ⟨hext, hce'⟩ := envLvl_extend_one_h hce hsz hmax ha0sz ha1sz hagree hdenNew
      ⟨fun ht => by unfold EnvLevelSoA.tagAt at ht; rw [hinfNew, hdec.1] at ht; exact absurd ht (by decide),
       fun _ => by rw [ha0New, ha1New]; exact ⟨hu'.live, hv'.live⟩⟩
      ⟨fun haz φ => by
        unfold EnvLevelSoA.isAlwaysZeroAt EnvLevelSoA.flagsAt at haz
        rw [hinfNew, hdec.2, u32_and_bit_ne0_h _ lflagAlwaysZero 1 (by omega) (by decide)] at haz
        simp only [fl, UInt32.toNat_or, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_and,
          show Nat.testBit lflagHasParam.toNat 1 = false by decide,
          show Nat.testBit lflagAlwaysZero.toNat 1 = true by decide,
          show Nat.testBit lflagNeverZero.toNat 1 = false by decide,
          Bool.and_false, Bool.false_or, Bool.or_false, Bool.and_true] at haz
        have hvz : ce.levels.isAlwaysZeroAt v.toNat = true := by
          unfold EnvLevelSoA.isAlwaysZeroAt; rw [u32_and_bit_ne0_h _ lflagAlwaysZero 1 (by omega) (by decide)]; exact haz
        simp [Level.eval, hAzV hvz φ],
       fun hnz φ => by
        unfold EnvLevelSoA.isNeverZeroAt EnvLevelSoA.flagsAt at hnz
        rw [hinfNew, hdec.2, u32_and_bit_ne0_h _ lflagNeverZero 2 (by omega) (by decide)] at hnz
        simp only [fl, UInt32.toNat_or, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_and,
          show Nat.testBit lflagHasParam.toNat 2 = false by decide,
          show Nat.testBit lflagAlwaysZero.toNat 2 = false by decide,
          show Nat.testBit lflagNeverZero.toNat 2 = true by decide,
          Bool.and_false, Bool.false_or, Bool.and_true] at hnz
        have hvnz : ce.levels.isNeverZeroAt v.toNat = true := by
          unfold EnvLevelSoA.isNeverZeroAt; rw [u32_and_bit_ne0_h _ lflagNeverZero 2 (by omega) (by decide)]; exact hnz
        have hpos := hNzV hvnz φ
        simp only [Level.eval, show ¬ (Level.eval φ Lv = 0) by omega, ↓reduceIte]; omega,
       fun hnp φ₁ φ₂ => by
        unfold EnvLevelSoA.hasParamAt EnvLevelSoA.flagsAt at hnp
        rw [hinfNew, hdec.2, u32_and_bit_ne0_h _ lflagHasParam 0 (by omega) (by decide)] at hnp
        simp only [fl, UInt32.toNat_or, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_and,
          show Nat.testBit lflagHasParam.toNat 0 = true by decide,
          show Nat.testBit lflagAlwaysZero.toNat 0 = false by decide,
          show Nat.testBit lflagNeverZero.toNat 0 = false by decide,
          Bool.and_true, Bool.or_false, Bool.and_false] at hnp
        obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hnp
        have hnpu : ce.levels.hasParamAt u.toNat = false := by
          unfold EnvLevelSoA.hasParamAt; rw [u32_and_bit_ne0_h _ lflagHasParam 0 (by omega) (by decide)]; exact h1
        have hnpv : ce.levels.hasParamAt v.toNat = false := by
          unfold EnvLevelSoA.hasParamAt; rw [u32_and_bit_ne0_h _ lflagHasParam 0 (by omega) (by decide)]; exact h2
        simp [Level.eval, hNpU hnpu φ₁ φ₂, hNpV hnpv φ₁ φ₂]⟩
    exact ⟨hext, hce', fun _ => hdenNew⟩

private theorem mkLvlRaw_sentinel_eq (a : ConIxArena) (tag x y flags epoch : UInt32) :
    let (a', id) := a.mkLvlRaw tag x y flags epoch
    isSentinel32 id = true → a' = a := by
  have hScr : ∀ (s : ScratchLevelSoA),
      isSentinel32 (s.internRaw tag x y flags epoch).2 = true →
      (s.internRaw tag x y flags epoch).1 = s := by
    intro s
    unfold ScratchLevelSoA.internRaw; dsimp only
    split
    · split
      · intro _; rfl
      · split
        · intro _; rfl
        · intro hs; rw [isSentinel32_mkScratchHandle_h] at hs; exact Bool.noConfusion hs
    · split
      · intro _; rfl
      · intro hs; rw [isSentinel32_mkScratchHandle_h] at hs; exact Bool.noConfusion hs
  unfold ConIxArena.mkLvlRaw; dsimp only
  split
  · split
    · intro _; rfl
    · intro hs; rcases a with ⟨eb, sl, se⟩; dsimp only at hs ⊢; rw [hScr sl hs]
  · intro hs; rcases a with ⟨eb, sl, se⟩; dsimp only at hs ⊢; rw [hScr sl hs]

private theorem arenaLvlInv_extend_h {a a' : ConIxArena} {id : LevelId} {Lnew : Level}
    (hi : ArenaLvlInv a) (hext : ArenaExt a a') (hsz : ScratchLvlSizesOk a'.scratchLvls)
    (hid : id = mkScratchHandle a.scratchLvls.count.toNat)
    (hcnt : a'.scratchLvls.count.toNat = a.scratchLvls.count.toNat + 1)
    (hden : LvlDenotes a' id Lnew)
    (hnewSucc : a'.lvlTag id = ltagSucc → LiveLvlHandle a' (a'.lvlArg0 id))
    (hnewBin : (a'.lvlTag id = ltagMax ∨ a'.lvlTag id = ltagIMax) →
      LiveLvlHandle a' (a'.lvlArg0 id) ∧ LiveLvlHandle a' (a'.lvlArg1 id))
    (hnewAZ : a'.lvlIsAlwaysZero id = true → ∀ φ, Level.eval φ Lnew = 0)
    (hnewNZ : a'.lvlIsNeverZero id = true → ∀ φ, 0 < Level.eval φ Lnew)
    (hnewNP : a'.lvlHasParam id = false → ∀ φ₁ φ₂, Level.eval φ₁ Lnew = Level.eval φ₂ Lnew) :
    ArenaLvlInv a' := by
  have hsiId : scratchIndex id = a.scratchLvls.count.toNat :=
    hid ▸ scratchIndex_mkScratchHandle (by have := hi.sizesOk.1; have := hi.sizesOk.2.1; omega)
  have hscrId : isScratchHandle id = true := hid ▸ isScratchHandle_mkScratchHandle _
  have hSplit : ∀ u, LiveLvlHandle a' u → LiveLvlHandle a u ∨
      (isScratchHandle u = true ∧ scratchIndex u = scratchIndex id) := by
    intro u hu; unfold LiveLvlHandle at hu ⊢
    cases hs : isScratchHandle u with
    | false => simp only [hs, Bool.false_eq_true, ↓reduceIte, hext.env_eq_get] at hu ⊢; exact Or.inl hu
    | true =>
      simp only [hs, ↓reduceIte] at hu ⊢
      by_cases hlt : scratchIndex u < a.scratchLvls.count.toNat
      · exact Or.inl hlt
      · exact Or.inr ⟨trivial, by omega⟩
  refine ⟨hext.env_eq_get ▸ hi.envZeroPos, hext.env_eq_get ▸ hi.envMax,
          hext.env_eq_get ▸ hi.envTag0, hsz, ?_, ?_⟩
  · intro u hu
    rcases hSplit u hu with hu0 | ⟨hsu, hsiu⟩
    · have hcl := hi.closed u hu0
      rw [hext.lvlTag_eq hu0, hext.lvlArg0_eq hu0, hext.lvlArg1_eq hu0]
      exact ⟨fun h => hext.liveLvl_mono (hcl.1 h),
             fun h => let ⟨c0, c1⟩ := hcl.2 h; ⟨hext.liveLvl_mono c0, hext.liveLvl_mono c1⟩⟩
    · have hinf : a'.lvlInfo u = a'.lvlInfo id := by unfold ConIxArena.lvlInfo; simp [hsu, hscrId, hsiu]
      have ht : a'.lvlTag u = a'.lvlTag id := by unfold ConIxArena.lvlTag; rw [hinf]
      have ha0 : a'.lvlArg0 u = a'.lvlArg0 id := by unfold ConIxArena.lvlArg0; simp [hsu, hscrId, hsiu]
      have ha1 : a'.lvlArg1 u = a'.lvlArg1 id := by unfold ConIxArena.lvlArg1; simp [hsu, hscrId, hsiu]
      rw [ht, ha0, ha1]; exact ⟨hnewSucc, hnewBin⟩
  · intro u L hdu
    rcases hSplit u hdu.live with hu0 | ⟨hsu, hsiu⟩
    · have hd0 := lvlDenotes_restrict hext hi.closed hdu hu0
      have hf := hi.flagsSound hd0
      unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlIsNeverZero ConIxArena.lvlHasParam ConIxArena.lvlFlags at hf ⊢
      rw [hext.lvlInfo_eq hu0]; exact hf
    · have hinf : a'.lvlInfo u = a'.lvlInfo id := by unfold ConIxArena.lvlInfo; simp [hsu, hscrId, hsiu]
      have ha0 : a'.lvlArg0 u = a'.lvlArg0 id := by unfold ConIxArena.lvlArg0; simp [hsu, hscrId, hsiu]
      have ha1 : a'.lvlArg1 u = a'.lvlArg1 id := by unfold ConIxArena.lvlArg1; simp [hsu, hscrId, hsiu]
      have hdenU : LvlDenotes a' u Lnew := by
        have ht : a'.lvlTag u = a'.lvlTag id := by unfold ConIxArena.lvlTag; rw [hinf]
        cases hden with
        | zero _ ht' => exact .zero hdu.live (ht.trans ht')
        | succ _ ht' ha0' hx => exact .succ hdu.live (ht.trans ht') (ha0.trans ha0') hx
        | max _ ht' ha0' ha1' hx hy => exact .max hdu.live (ht.trans ht') (ha0.trans ha0') (ha1.trans ha1') hx hy
        | imax _ ht' ha0' ha1' hx hy => exact .imax hdu.live (ht.trans ht') (ha0.trans ha0') (ha1.trans ha1') hx hy
        | param _ ht' ha0' => exact .param hdu.live (ht.trans ht') (ha0.trans ha0')
      have hLeq : L = Lnew := hdu.det hdenU
      subst hLeq
      have hfl : a'.lvlFlags u = a'.lvlFlags id := by unfold ConIxArena.lvlFlags; rw [hinf]
      unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlIsNeverZero ConIxArena.lvlHasParam
      rw [hfl]; exact ⟨hnewAZ, hnewNZ, hnewNP⟩

/-- Exact-syntax `ConIxArena` `ltagMax` constructor spec (`mkArenaMaxExactCfk`). -/
theorem mkArenaMaxExact_spec (a : ConIxArena) (u v epoch : UInt32) {Lu Lv : Level}
    (hi : ArenaInv a) (hu : LvlDenotes a u Lu) (hv : LvlDenotes a v Lv) :
    let (a', r) := mkArenaMaxExactCfk a u v epoch
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isSentinel32 r = false → LvlDenotes a' r (.max Lu Lv)) := by
  unfold mkArenaMaxExactCfk
  let fu := a.lvlFlags u
  let fv := a.lvlFlags v
  let fl := ((fu ||| fv) &&& (lflagHasParam ||| lflagNeverZero)) ||| ((fu &&& fv) &&& lflagAlwaysZero)
  have hflLt : fl.toNat < 16 := fl_max_lt_16 fu fv
  have hflMask : fl &&& (0x0F : UInt32) = fl := u32_eq_of_toNat_eq_fs (by
    rw [UInt32.toNat_and, show (0x0F : UInt32).toNat = 2 ^ 4 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hflLt])
  have hfail := mkLvlRaw_sentinel_eq a ltagMax u v fl epoch
  have hsp := mkLvlRaw_spec a ltagMax u v fl epoch hi.lvlInv
  rcases h : a.mkLvlRaw ltagMax u v fl epoch with ⟨a', r⟩
  simp only [h] at hfail hsp ⊢
  cases hsent : isSentinel32 r with
  | true =>
    rw [hfail hsent]; exact ⟨ArenaExt.refl _, hi, fun hc => Bool.noConfusion hc⟩
  | false =>
    obtain ⟨hext, hexpr, hsz', hlive, htg, ha0, ha1, hdisj⟩ := hsp hsent
    have htg' : a'.lvlTag r = ltagMax := htg.trans (by decide)
    have hden : LvlDenotes a' r (.max Lu Lv) := .max hlive htg' ha0 ha1 (hu.mono hext) (hv.mono hext)
    have hlInv' : ArenaLvlInv a' := by
      rcases hdisj with ⟨haeq, _⟩ | ⟨hfl, hid, hcnt⟩
      · rw [haeq]; exact hi.lvlInv
      · rw [hflMask] at hfl
        refine arenaLvlInv_extend_h hi.lvlInv hext hsz' hid hcnt hden
          (fun h => by rw [htg'] at h; exact absurd h (by decide))
          (fun _ => ⟨by rw [ha0]; exact (hu.mono hext).live, by rw [ha1]; exact (hv.mono hext).live⟩)
          (fun haz φ => by
            unfold ConIxArena.lvlIsAlwaysZero at haz
            rw [hfl, u32_and_bit_ne0_h _ lflagAlwaysZero 1 (by omega) (by decide)] at haz
            simp only [fl, UInt32.toNat_or, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_and,
              show Nat.testBit lflagHasParam.toNat 1 = false by decide,
              show Nat.testBit lflagNeverZero.toNat 1 = false by decide,
              show Nat.testBit lflagAlwaysZero.toNat 1 = true by decide,
              Bool.or_false, Bool.and_false, Bool.false_or, Bool.and_true] at haz
            obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp haz
            have hzu : a.lvlIsAlwaysZero u = true := by
              unfold ConIxArena.lvlIsAlwaysZero; rw [u32_and_bit_ne0_h _ lflagAlwaysZero 1 (by omega) (by decide)]; exact h1
            have hzv : a.lvlIsAlwaysZero v = true := by
              unfold ConIxArena.lvlIsAlwaysZero; rw [u32_and_bit_ne0_h _ lflagAlwaysZero 1 (by omega) (by decide)]; exact h2
            simp [Level.eval, (hi.lvlInv.flagsSound hu).1 hzu φ, (hi.lvlInv.flagsSound hv).1 hzv φ])
          (fun hnz φ => by
            unfold ConIxArena.lvlIsNeverZero at hnz
            rw [hfl, u32_and_bit_ne0_h _ lflagNeverZero 2 (by omega) (by decide)] at hnz
            simp only [fl, UInt32.toNat_or, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_and,
              show Nat.testBit lflagHasParam.toNat 2 = false by decide,
              show Nat.testBit lflagNeverZero.toNat 2 = true by decide,
              show Nat.testBit lflagAlwaysZero.toNat 2 = false by decide,
              Bool.false_or, Bool.and_true, Bool.and_false, Bool.or_false] at hnz
            simp only [Level.eval]
            rcases Bool.or_eq_true_iff.mp hnz with h1 | h2
            · have hnzu : a.lvlIsNeverZero u = true := by
                unfold ConIxArena.lvlIsNeverZero; rw [u32_and_bit_ne0_h _ lflagNeverZero 2 (by omega) (by decide)]; exact h1
              have := (hi.lvlInv.flagsSound hu).2.1 hnzu φ; omega
            · have hnzv : a.lvlIsNeverZero v = true := by
                unfold ConIxArena.lvlIsNeverZero; rw [u32_and_bit_ne0_h _ lflagNeverZero 2 (by omega) (by decide)]; exact h2
              have := (hi.lvlInv.flagsSound hv).2.1 hnzv φ; omega)
          (fun hnp φ₁ φ₂ => by
            unfold ConIxArena.lvlHasParam at hnp
            rw [hfl, u32_and_bit_ne0_h _ lflagHasParam 0 (by omega) (by decide)] at hnp
            simp only [fl, UInt32.toNat_or, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_and,
              show Nat.testBit lflagHasParam.toNat 0 = true by decide,
              show Nat.testBit lflagNeverZero.toNat 0 = false by decide,
              show Nat.testBit lflagAlwaysZero.toNat 0 = false by decide,
              Bool.or_false, Bool.and_true, Bool.and_false] at hnp
            obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hnp
            have hnpu : a.lvlHasParam u = false := by
              unfold ConIxArena.lvlHasParam; rw [u32_and_bit_ne0_h _ lflagHasParam 0 (by omega) (by decide)]; exact h1
            have hnpv : a.lvlHasParam v = false := by
              unfold ConIxArena.lvlHasParam; rw [u32_and_bit_ne0_h _ lflagHasParam 0 (by omega) (by decide)]; exact h2
            simp [Level.eval, (hi.lvlInv.flagsSound hu).2.2 hnpu φ₁ φ₂, (hi.lvlInv.flagsSound hv).2.2 hnpv φ₁ φ₂])
    have hi' : ArenaInv a' := arenaInv_of_same_exprCount hi hext hlInv' (hexpr ▸ hi.sizesOk) (by rw [hexpr])
    exact ⟨hext, hi', fun _ => hden⟩

/-- Exact-syntax `ConIxArena` `ltagIMax` constructor spec (`mkArenaIMaxExactCfk`). -/
theorem mkArenaIMaxExact_spec (a : ConIxArena) (u v epoch : UInt32) {Lu Lv : Level}
    (hi : ArenaInv a) (hu : LvlDenotes a u Lu) (hv : LvlDenotes a v Lv) :
    let (a', r) := mkArenaIMaxExactCfk a u v epoch
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isSentinel32 r = false → LvlDenotes a' r (.imax Lu Lv)) := by
  unfold mkArenaIMaxExactCfk
  let fu := a.lvlFlags u
  let fv := a.lvlFlags v
  let fl := ((fu ||| fv) &&& lflagHasParam) ||| (fv &&& (lflagAlwaysZero ||| lflagNeverZero))
  have hflLt : fl.toNat < 16 := fl_imax_lt_16 fu fv
  have hflMask : fl &&& (0x0F : UInt32) = fl := u32_eq_of_toNat_eq_fs (by
    rw [UInt32.toNat_and, show (0x0F : UInt32).toNat = 2 ^ 4 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hflLt])
  have hfail := mkLvlRaw_sentinel_eq a ltagIMax u v fl epoch
  have hsp := mkLvlRaw_spec a ltagIMax u v fl epoch hi.lvlInv
  rcases h : a.mkLvlRaw ltagIMax u v fl epoch with ⟨a', r⟩
  simp only [h] at hfail hsp ⊢
  cases hsent : isSentinel32 r with
  | true =>
    rw [hfail hsent]; exact ⟨ArenaExt.refl _, hi, fun hc => Bool.noConfusion hc⟩
  | false =>
    obtain ⟨hext, hexpr, hsz', hlive, htg, ha0, ha1, hdisj⟩ := hsp hsent
    have htg' : a'.lvlTag r = ltagIMax := htg.trans (by decide)
    have hden : LvlDenotes a' r (.imax Lu Lv) := .imax hlive htg' ha0 ha1 (hu.mono hext) (hv.mono hext)
    have hlInv' : ArenaLvlInv a' := by
      rcases hdisj with ⟨haeq, _⟩ | ⟨hfl, hid, hcnt⟩
      · rw [haeq]; exact hi.lvlInv
      · rw [hflMask] at hfl
        refine arenaLvlInv_extend_h hi.lvlInv hext hsz' hid hcnt hden
          (fun h => by rw [htg'] at h; exact absurd h (by decide))
          (fun _ => ⟨by rw [ha0]; exact (hu.mono hext).live, by rw [ha1]; exact (hv.mono hext).live⟩)
          (fun haz φ => by
            unfold ConIxArena.lvlIsAlwaysZero at haz
            rw [hfl, u32_and_bit_ne0_h _ lflagAlwaysZero 1 (by omega) (by decide)] at haz
            simp only [fl, UInt32.toNat_or, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_and,
              show Nat.testBit lflagHasParam.toNat 1 = false by decide,
              show Nat.testBit lflagAlwaysZero.toNat 1 = true by decide,
              show Nat.testBit lflagNeverZero.toNat 1 = false by decide,
              Bool.and_false, Bool.false_or, Bool.or_false, Bool.and_true] at haz
            have hzv : a.lvlIsAlwaysZero v = true := by
              unfold ConIxArena.lvlIsAlwaysZero; rw [u32_and_bit_ne0_h _ lflagAlwaysZero 1 (by omega) (by decide)]; exact haz
            simp [Level.eval, (hi.lvlInv.flagsSound hv).1 hzv φ])
          (fun hnz φ => by
            unfold ConIxArena.lvlIsNeverZero at hnz
            rw [hfl, u32_and_bit_ne0_h _ lflagNeverZero 2 (by omega) (by decide)] at hnz
            simp only [fl, UInt32.toNat_or, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_and,
              show Nat.testBit lflagHasParam.toNat 2 = false by decide,
              show Nat.testBit lflagAlwaysZero.toNat 2 = false by decide,
              show Nat.testBit lflagNeverZero.toNat 2 = true by decide,
              Bool.and_false, Bool.false_or, Bool.and_true] at hnz
            have hnzv : a.lvlIsNeverZero v = true := by
              unfold ConIxArena.lvlIsNeverZero; rw [u32_and_bit_ne0_h _ lflagNeverZero 2 (by omega) (by decide)]; exact hnz
            have hpos := (hi.lvlInv.flagsSound hv).2.1 hnzv φ
            simp only [Level.eval, show ¬ (Level.eval φ Lv = 0) by omega, ↓reduceIte]; omega)
          (fun hnp φ₁ φ₂ => by
            unfold ConIxArena.lvlHasParam at hnp
            rw [hfl, u32_and_bit_ne0_h _ lflagHasParam 0 (by omega) (by decide)] at hnp
            simp only [fl, UInt32.toNat_or, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_and,
              show Nat.testBit lflagHasParam.toNat 0 = true by decide,
              show Nat.testBit lflagAlwaysZero.toNat 0 = false by decide,
              show Nat.testBit lflagNeverZero.toNat 0 = false by decide,
              Bool.and_true, Bool.or_false, Bool.and_false] at hnp
            obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hnp
            have hnpu : a.lvlHasParam u = false := by
              unfold ConIxArena.lvlHasParam; rw [u32_and_bit_ne0_h _ lflagHasParam 0 (by omega) (by decide)]; exact h1
            have hnpv : a.lvlHasParam v = false := by
              unfold ConIxArena.lvlHasParam; rw [u32_and_bit_ne0_h _ lflagHasParam 0 (by omega) (by decide)]; exact h2
            simp [Level.eval, (hi.lvlInv.flagsSound hu).2.2 hnpu φ₁ φ₂, (hi.lvlInv.flagsSound hv).2.2 hnpv φ₁ φ₂])
    have hi' : ArenaInv a' := arenaInv_of_same_exprCount hi hext hlInv' (hexpr ▸ hi.sizesOk) (by rw [hexpr])
    exact ⟨hext, hi', fun _ => hden⟩

/-! ## Section 4: `allLevelParamsDefined_zeta` & Level-Parameter List Helpers -/

private theorem allLevelParamsDefined_liftLooseBVars (ps : List LevelParam) (amt : Nat) :
    ∀ (e : Expr .anon) (c : Nat),
      e.allLevelParamsDefined ps = true →
      (Expr.liftLooseBVars amt c e).allLevelParamsDefined ps = true
  | .bvar _, _, _ => by unfold Expr.liftLooseBVars; split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true, Expr.liftLooseBVars] at h ⊢
    exact ⟨allLevelParamsDefined_liftLooseBVars ps amt f c h.1,
           allLevelParamsDefined_liftLooseBVars ps amt a c h.2⟩
  | .lam t b _, c, h | .forallE t b _, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true, Expr.liftLooseBVars] at h ⊢
    exact ⟨⟨allLevelParamsDefined_liftLooseBVars ps amt t c h.1.1,
            allLevelParamsDefined_liftLooseBVars ps amt b (c + 1) h.1.2⟩, h.2⟩
  | .letE t v b _, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true, Expr.liftLooseBVars] at h ⊢
    exact ⟨⟨allLevelParamsDefined_liftLooseBVars ps amt t c h.1.1,
            allLevelParamsDefined_liftLooseBVars ps amt v c h.1.2⟩,
           allLevelParamsDefined_liftLooseBVars ps amt b (c + 1) h.2⟩
  | .proj _ _ s, c, h => allLevelParamsDefined_liftLooseBVars ps amt s c h

private theorem allLevelParamsDefined_instantiate1Lift (ps : List LevelParam) :
    ∀ (e v : Expr .anon) (d : Nat),
      e.allLevelParamsDefined ps = true → v.allLevelParamsDefined ps = true →
      (e.instantiate1Lift v d).allLevelParamsDefined ps = true
  | .bvar i, v, d, _, hv => by
    unfold Expr.instantiate1Lift; split
    · exact allLevelParamsDefined_liftLooseBVars ps d v 0 hv
    · split <;> rfl
  | .fvar _ _, _, _, h, _ | .sort _, _, _, h, _ | .const _ _, _, _, h, _ | .lit _, _, _, h, _ => h
  | .app f a, v, d, h, hv => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true, Expr.instantiate1Lift] at h ⊢
    exact ⟨allLevelParamsDefined_instantiate1Lift ps f v d h.1 hv,
           allLevelParamsDefined_instantiate1Lift ps a v d h.2 hv⟩
  | .lam t b _, v, d, h, hv | .forallE t b _, v, d, h, hv => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true, Expr.instantiate1Lift] at h ⊢
    exact ⟨⟨allLevelParamsDefined_instantiate1Lift ps t v d h.1.1 hv,
            allLevelParamsDefined_instantiate1Lift ps b v (d + 1) h.1.2 hv⟩, h.2⟩
  | .letE t x b _, v, d, h, hv => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true, Expr.instantiate1Lift] at h ⊢
    exact ⟨⟨allLevelParamsDefined_instantiate1Lift ps t v d h.1.1 hv,
            allLevelParamsDefined_instantiate1Lift ps x v d h.1.2 hv⟩,
           allLevelParamsDefined_instantiate1Lift ps b v (d + 1) h.2 hv⟩
  | .proj _ _ s, v, d, h, hv => allLevelParamsDefined_instantiate1Lift ps s v d h hv

theorem allLevelParamsDefined_zeta (ps : List LevelParam) :
    ∀ {e : Expr .anon}, e.allLevelParamsDefined ps = true → (zeta e).allLevelParamsDefined ps = true
  | .bvar _, h | .sort _, h | .const _ _, h | .lit _, h => by simpa [zeta] using h
  | .fvar _ ty, h => allLevelParamsDefined_zeta ps (e := ty) h
  | .app f a, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true, zeta] at h ⊢
    exact ⟨allLevelParamsDefined_zeta ps h.1, allLevelParamsDefined_zeta ps h.2⟩
  | .lam t b _, h | .forallE t b _, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true, zeta] at h ⊢
    exact ⟨⟨allLevelParamsDefined_zeta ps h.1.1, allLevelParamsDefined_zeta ps h.1.2⟩, h.2⟩
  | .letE _ v b _, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true, zeta] at h ⊢
    exact allLevelParamsDefined_instantiate1Lift ps _ _ 0
      (allLevelParamsDefined_zeta ps h.2) (allLevelParamsDefined_zeta ps h.1.2)
  | .proj _ _ s, h => allLevelParamsDefined_zeta ps (e := s) h

theorem mkIxeLpListLoop_eq : ∀ (rem i : Nat) (acc : List Nat),
    mkIxeLpListLoop rem i acc = acc.reverse ++ List.range' i rem
  | 0, _, acc => by simp [mkIxeLpListLoop]
  | rem + 1, i, acc => by
    unfold mkIxeLpListLoop
    rw [mkIxeLpListLoop_eq rem (i + 1) (i :: acc), List.reverse_cons, List.range'_succ, List.append_assoc]
    rfl

theorem mkLvlParamListLoop_eq : ∀ (rem i : Nat) (acc : List Nat),
    mkLvlParamListLoop rem i acc = acc.reverse ++ List.range' i rem
  | 0, _, acc => by simp [mkLvlParamListLoop]
  | rem + 1, i, acc => by
    unfold mkLvlParamListLoop
    rw [mkLvlParamListLoop_eq rem (i + 1) (i :: acc), List.reverse_cons, List.range'_succ, List.append_assoc]
    rfl

theorem mkIxeLpList_eq_range (n : Nat) : mkIxeLpListLoop n 0 [] = List.range n := by
  rw [mkIxeLpListLoop_eq, List.reverse_nil, List.nil_append, ← List.range_eq_range']

theorem mkLvlParamList_eq_range (n : Nat) : mkLvlParamList n = List.range n := by
  unfold mkLvlParamList
  rw [mkLvlParamListLoop_eq, List.reverse_nil, List.nil_append, ← List.range_eq_range']

theorem levelParam_nodup_range' : ∀ (s n : Nat), LevelParam.nodup (List.range' s n) = true
  | _, 0 => rfl
  | s, n + 1 => by
    simp only [List.range'_succ, LevelParam.nodup, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, levelParam_nodup_range' (s + 1) n⟩
    cases hc : (List.range' (s + 1) n).contains s with
    | false => rfl
    | true =>
      have hmem := List.contains_iff_mem.mp hc
      rw [List.mem_range'] at hmem; omega

theorem levelParam_nodup_range (n : Nat) : LevelParam.nodup (List.range n) = true := by
  rw [List.range_eq_range']; exact levelParam_nodup_range' 0 n

/-! ## Section 5: `installConstWithMasks_nullType_spec` (Fallback-Flagged `typeId = nullHandle`) -/

private theorem peelEnvNeverPisLoop_null (es : EnvExprSoA) (hnull : es.infoAt nullHandle = (0 : UInt32)) :
    ∀ (fuel acc : Nat), peelEnvNeverPisLoop es fuel nullHandle acc = (nullHandle, acc)
  | 0, _ => rfl
  | fuel + 1, acc => by
    unfold peelEnvNeverPisLoop; dsimp only
    rw [hnull]; simp only [show infoTag (0 : UInt32) = (0 : UInt32) by decide,
      show ((0 : UInt32) == etagForallE) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem unwindEnvAppLoop_null (es : EnvExprSoA) (hnull : es.infoAt nullHandle = (0 : UInt32)) :
    ∀ (fuel acc : Nat), unwindEnvAppLoop es fuel nullHandle acc = (nullHandle, acc)
  | 0, _ => rfl
  | fuel + 1, acc => by
    unfold unwindEnvAppLoop
    rw [hnull]; simp only [show infoTag (0 : UInt32) = (0 : UInt32) by decide,
      show ((0 : UInt32) == etagApp) = false by decide, Bool.false_eq_true, ↓reduceIte]

theorem computePropFlagsForConst_null (ce : ConIxEnv) (kind resSort : UInt32)
    (hce : EnvSoAInv ce) (hNotInd : kind ≠ ckindInd) :
    computePropFlagsForConst ce kind nullHandle resSort = (0, 0xFFFF) := by
  have hnull : ce.exprs.infoAt nullHandle = (0 : UInt32) := hce.pagesInv.nullZero
  have his : isTypeSortPropEnv ce nullHandle = false := by
    unfold isTypeSortPropEnv; dsimp only
    rw [hnull, show infoTag (0 : UInt32) = (0 : UInt32) by decide,
        show ((0 : UInt32) == etagForallE) = false by decide,
        show ((0 : UInt32) == etagSort) = false by decide,
        unwindEnvAppLoop_null ce.exprs hnull 256 0, hnull,
        show infoTag (0 : UInt32) = (0 : UInt32) by decide,
        show isConstTag (0 : UInt32) = false by decide]
    simp
  unfold computePropFlagsForConst
  cases hk0 : (kind == ckindEmpty) with
  | true => simp only [↓reduceIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, his,
      peelEnvNeverPisLoop_null ce.exprs hnull 256 0, hnull,
      show infoTag (0 : UInt32) = (0 : UInt32) by decide,
      show ((0 : UInt32) == etagSort) = false by decide,
      unwindEnvAppLoop_null ce.exprs hnull 256 0,
      show isConstTag (0 : UInt32) = false by decide]
    have hki : (kind == ckindInd) = false := by
      cases hb : (kind == ckindInd) with
      | false => rfl | true => exact absurd ((beqU32_eq_true _ _).mp hb) hNotInd
    simp [hki]

theorem installConstWithMasks_nullType_spec (ce : ConIxEnv) (cid : ConstId) (key : Key .anon)
    (kind hintKind : UInt32) (canUnfold : Bool) (numLvls : UInt32)
    (valId aux0 aux1 declLimit maxDepKey capsSnap resSort : UInt32)
    (hce : EnvSoAInv ce) (hclean : ConIxEnvKeysClean ce) (hem0 : ConIxEnvEmptyMetaZero ce)
    (hkNonEmpty : ¬ isConIxEmptyKey key)
    (hSlotKeyOk : isConIxEmptyKey (ce.keyOfCid cid) ∨ ce.keyOfCid cid = key)
    (hRoleOk : ∀ r, cidToRole? cid = some r → key = .role r)
    (hSlotEmpty : cmetaKind (ce.consts.meta0At cid) = ckindEmpty)
    (hKindLt : kind.toNat < 8) (hKindNe0 : kind ≠ ckindEmpty) (hNotInd : kind ≠ ckindInd)
    (hNumLvlsLt : numLvls.toNat < 64) :
    let ce' := installConstWithMasks ce cid key kind hintKind canUnfold numLvls
      nullHandle valId aux0 aux1 declLimit maxDepKey capsSnap resSort
    ce'.levels = ce.levels ∧ ce'.exprs = ce.exprs ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.failed = ce.failed ∧
    ce.consts.size ≤ ce'.consts.size ∧ cid.toNat < ce'.consts.size ∧
    ce'.keyOfCid cid = key ∧
    (∀ c : ConstId, c ≠ cid → ce'.keyOfCid c = ce.keyOfCid c) ∧
    cmetaKind (ce'.consts.meta0At cid) = kind ∧
    cmetaCanUnfold (ce'.consts.meta0At cid) = (kind == ckindDefn && canUnfold) ∧
    cmetaPropFlags (ce'.consts.meta0At cid) = (0 : UInt32) ∧
    cmetaNumLvls (ce'.consts.meta0At cid) = numLvls ∧
    cmetaTypeArity (ce'.consts.meta0At cid) = (0xFFFF : UInt32) ∧
    ce'.consts.typeIdAt cid = nullHandle ∧
    ce'.consts.valAt cid = (if (kind == ckindDefn && canUnfold) then valId else nullHandle) ∧
    ce'.consts.aux0At cid = aux0 ∧ ce'.consts.aux1At cid = aux1 ∧
    ce'.consts.declLimitAt cid = declLimit ∧ ce'.consts.capsSnapAt cid = capsSnap ∧
    (∀ c : ConstId, c ≠ cid → c.toNat < ce.consts.size →
      ce'.consts.meta0At c = ce.consts.meta0At c ∧ ce'.consts.typeIdAt c = ce.consts.typeIdAt c ∧
      ce'.consts.valAt c = ce.consts.valAt c ∧ ce'.consts.aux0At c = ce.consts.aux0At c ∧
      ce'.consts.aux1At c = ce.consts.aux1At c ∧ ce'.consts.declLimitAt c = ce.consts.declLimitAt c ∧
      ce'.consts.capsSnapAt c = ce.consts.capsSnapAt c) ∧
    (∀ c : ConstId, c ≠ cid → ce.consts.size ≤ c.toNat → ce'.consts.meta0At c = 0) ∧
    ConIxEnvExt ce ce' ∧ ConIxEnvKeysClean ce' ∧ ConIxEnvEmptyMetaZero ce' ∧ EnvSoAInv ce' := by
  unfold installConstWithMasks
  rw [computePropFlagsForConst_null ce kind resSort hce hNotInd]
  dsimp only
  rcases hnpEq : computeNonProofMask ce nullHandle with ⟨npLo, npHi⟩
  let m0 := packConstMeta0 kind hintKind canUnfold 0 numLvls 0xFFFF
  have hdec := packConstMeta0_decode kind hintKind canUnfold 0 numLvls 0xFFFF
  dsimp only at hdec
  have hKindMask : (kind &&& (0x07 : UInt32)) = kind := u32_eq_of_toNat_eq_fs (by
    rw [UInt32.toNat_and, show (0x07 : UInt32).toNat = 2 ^ 3 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hKindLt])
  have hNlMask : (numLvls &&& (0x3F : UInt32)) = numLvls := u32_eq_of_toNat_eq_fs (by
    rw [UInt32.toNat_and, show (0x3F : UInt32).toNat = 2 ^ 6 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hNumLvlsLt])
  have hmKind : cmetaKind m0 = kind := hdec.1.trans hKindMask
  have hmUnf : cmetaCanUnfold m0 = canUnfold := hdec.2.1
  have hmPf : cmetaPropFlags m0 = 0 := hdec.2.2.1.trans (by decide)
  have hmNl : cmetaNumLvls m0 = numLvls := hdec.2.2.2.1.trans hNlMask
  have hmTar : cmetaTypeArity m0 = 0xFFFF := hdec.2.2.2.2.trans (by decide)
  have hsk := ConIxEnv.setConstKey_spec ce cid key hce hclean hem0 hkNonEmpty hSlotKeyOk hRoleOk
  dsimp only at hsk
  rcases hskEq : ce.setConstKey cid key with ⟨lv1, ex1, cs1, rr1, pt1, tk1, ks1, fl1⟩
  rw [hskEq] at hsk; dsimp only at hsk ⊢
  obtain ⟨hlv1, hex1, hcs1, hrr1, hpt1, htk1, hfl1, hkeyCid1, hkeyOth1, hext1, hclean1, hem01, hce1⟩ := hsk
  have hse := ConstSoA.setEntry_spec cs1 cid m0 nullHandle valId aux0 aux1 declLimit npLo npHi maxDepKey capsSnap
    hce1.wf.2.2.2.2.2.2.2
  dsimp only at hse
  let cs' := cs1.setEntry cid m0 nullHandle valId aux0 aux1 declLimit npLo npHi maxDepKey capsSnap
  let ce' : ConIxEnv := ⟨lv1, ex1, cs', rr1, pt1, tk1, ks1, fl1⟩
  have hMeta0Cid : ce'.consts.meta0At cid = if (kind == ckindDefn && canUnfold) then m0 else m0 &&& 0xFFFFFFDF := by
    change cs'.meta0At cid = _; rw [hse.2.2.2.1, hmKind, hmUnf]; rfl
  have hClr := cmeta_clearCanUnfold m0; dsimp only at hClr
  have hKindCid : cmetaKind (ce'.consts.meta0At cid) = kind := by
    rw [hMeta0Cid]; cases (kind == ckindDefn && canUnfold) <;> simp [hClr.1, hmKind]
  have hUnfCid : cmetaCanUnfold (ce'.consts.meta0At cid) = (kind == ckindDefn && canUnfold) := by
    rw [hMeta0Cid]
    cases hkd : (kind == ckindDefn) with
    | false => simp [hClr.2.1]
    | true => cases canUnfold with
      | true => simp [hmUnf]
      | false => simp [hClr.2.1]
  have hPfCid : cmetaPropFlags (ce'.consts.meta0At cid) = 0 := by
    rw [hMeta0Cid]; cases (kind == ckindDefn && canUnfold) <;> simp [hClr.2.2.1, hmPf]
  have hNlCid : cmetaNumLvls (ce'.consts.meta0At cid) = numLvls := by
    rw [hMeta0Cid]; cases (kind == ckindDefn && canUnfold) <;> simp [hClr.2.2.2.1, hmNl]
  have hTarCid : cmetaTypeArity (ce'.consts.meta0At cid) = 0xFFFF := by
    rw [hMeta0Cid]; cases (kind == ckindDefn && canUnfold) <;> simp [hClr.2.2.2.2, hmTar]
  have hValCid : ce'.consts.valAt cid = (if (kind == ckindDefn && canUnfold) then valId else nullHandle) := by
    change cs'.valAt cid = _; rw [hse.2.2.2.2.2.1, hmKind, hmUnf]; rfl
  have hext12 : ConIxEnvExt ⟨lv1, ex1, cs1, rr1, pt1, tk1, ks1, fl1⟩ ce' :=
    { ConIxEnvExt.refl _ with
      constsLe := hse.2.1
      constsAgree := fun c hlt hne => by
        by_cases hcc : c = cid
        · subst c; rw [hcs1] at hne; exact absurd hSlotEmpty hne
        · have ha := hse.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c hcc hlt
          exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1⟩ }
  have hclean' : ConIxEnvKeysClean ce' := by
    refine ⟨fun c hem => hclean1.emptyIdx c hem, fun c r hr => hclean1.roles c r hr,
            fun c r hr => hclean1.rolesInBounds c r hr, fun c hlt hne => ?_⟩
    by_cases hcc : c = cid
    · subst c; change ¬ isConIxEmptyKey ((ConIxEnv.mk lv1 ex1 cs1 rr1 pt1 tk1 ks1 fl1).keyOfCid cid)
      rw [hkeyCid1]; exact hkNonEmpty
    · by_cases hlt1 : c.toNat < cs1.size
      · have ha := hse.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c hcc hlt1
        rw [ha.1] at hne; exact hclean1.instNonEmpty c hlt1 hne
      · have hz := hse.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c hcc (by omega)
        change cmetaKind (cs'.meta0At c) ≠ ckindEmpty at hne
        rw [hz] at hne; exact absurd rfl hne
  have hem0' : ConIxEnvEmptyMetaZero ce' := by
    unfold ConIxEnvEmptyMetaZero; intro c hk
    by_cases hcc : c = cid
    · subst c; rw [hKindCid] at hk; exact absurd hk hKindNe0
    · by_cases hlt1 : c.toNat < cs1.size
      · have ha := hse.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c hcc hlt1
        change cs'.meta0At c = 0; rw [ha.1] at hk ⊢; exact hem01 c hk
      · exact hse.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c hcc (by omega)
  have hce' : EnvSoAInv ce' := envSoAInv_of_same_lvls_exprs hce1 hext12 hclean1 hem01 rfl rfl hse.1
  exact ⟨hlv1, hex1, hrr1, hpt1, htk1, hfl1, hcs1 ▸ hse.2.1, hse.2.2.1,
         hkeyCid1, hkeyOth1, hKindCid, hUnfCid, hPfCid, hNlCid, hTarCid,
         hse.2.2.2.2.1, hValCid, hse.2.2.2.2.2.2.1, hse.2.2.2.2.2.2.2.1,
         hse.2.2.2.2.2.2.2.2.1, hse.2.2.2.2.2.2.2.2.2.2.2.2.1,
         fun c hcc hlt0 => by
           have ha := hse.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c hcc (hcs1 ▸ hlt0)
           exact ⟨ha.1.trans (hcs1 ▸ rfl), ha.2.1.trans (hcs1 ▸ rfl), ha.2.2.1.trans (hcs1 ▸ rfl),
                  ha.2.2.2.1.trans (hcs1 ▸ rfl), ha.2.2.2.2.1.trans (hcs1 ▸ rfl),
                  ha.2.2.2.2.2.1.trans (hcs1 ▸ rfl), ha.2.2.2.2.2.2.2.2.2.trans (hcs1 ▸ rfl)⟩,
         fun c hcc hge0 => hse.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c hcc (hcs1 ▸ hge0),
         hext1.trans hext12, hclean', hem0', hce'⟩

/-! ## Section 6: Unconditional `WorkerInv` Preservation Across `checkValTaskFast` -/

/-- `checkValTaskFast` preserves `WorkerInv envAt` UNCONDITIONALLY (both on accept and on fallback),
as well as keeping `w'.arena.env = w.arena.env`! -/
theorem checkValTaskFast_workerInv {envAt : UInt32 → Env .anon}
    {w : ConIxWorker} {declLimit capsSnap : UInt32} {isThm : Bool}
    {tyId valId : ExprId} {fuel : Nat} {Ty Val : Expr .anon}
    (hw : WorkerInv envAt w)
    (hcs : CapsSound w.arena.env envAt declLimit capsSnap)
    (hTy : ExprDenotes w.arena tyId Ty)
    (hVal : ExprDenotes w.arena valId Val)
    (hLiveTy : isScratchHandle tyId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false))
    (hLiveVal : isScratchHandle valId = false ∨ (w.arena.needsReset = false ∧ w.fvars.needsReset = false)) :
    let (w', _) := checkValTaskFast w declLimit capsSnap isThm tyId valId fuel
    WorkerInv envAt w' ∧ w'.arena.env = w.arena.env := by
  have hbt := beginTask_workerInv hw hcs
  obtain ⟨hw0, henv0, _, _, _, _, hden0⟩ := hbt
  have hTy0 := hden0 tyId Ty hLiveTy hTy
  have hVal0 := hden0 valId Val hLiveVal hVal
  unfold checkValTaskFast
  dsimp only
  generalize hw0Eq : w.beginTask declLimit capsSnap = w0 at hw0 henv0 hTy0 hVal0 ⊢
  cases hguard : (!isValidHandle32 tyId || !isValidHandle32 valId ||
      !exprMaskClosed w0.arena tyId || w0.arena.exprHasFVar tyId ||
      !exprMaskClosed w0.arena valId || w0.arena.exprHasFVar valId) with
  | true => simp only [↓reduceIte]; exact ⟨hw0, henv0⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ⟨hg5, hfvValF⟩ := Bool.or_eq_false_iff.mp hguard
    have ⟨hg4, _⟩ := Bool.or_eq_false_iff.mp hg5
    have ⟨_, hfvTyF⟩ := Bool.or_eq_false_iff.mp hg4
    have hTyNoFV : Ty.hasFvar = false := (hw0.arenaInv.metaOk hTy0).noFVar hfvTyF
    have hValNoFV : Val.hasFvar = false := (hw0.arenaInv.metaOk hVal0).noFVar hfvValF
    have hInfTy := (fastMutual_sound envAt fuel).hInfer false w0 tyId Ty hw0 hTy0 (fVarsOrdered_of_not_hasFvar _ hTyNoFV)
    rcases hrITy : inferKhm fuel false w0 tyId with ⟨w1, st⟩
    rw [hrITy] at hInfTy; dsimp only at hInfTy ⊢
    obtain ⟨hpb1, hInfTyOk⟩ := hInfTy
    cases hns1 : isSentinel32 st with
    | true => simp only [↓reduceIte]; exact ⟨hpb1.inv', hpb1.arenaExt.env_eq_get.trans henv0⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨St, hStD, _, _, hActSt, _⟩ := hInfTyOk hns1
      have hES := (fastMutual_sound envAt fuel).hEnsureSort w1 st St hpb1.inv' hStD hActSt
      rcases hrES : ensureSortKhm fuel w1 st with ⟨w2, uLvl⟩
      rw [hrES] at hES; dsimp only at hES ⊢
      obtain ⟨hpb2, _⟩ := hES
      have hpb12 := hpb1.trans hpb2
      cases hns2 : isSentinel32 uLvl with
      | true => simp only [↓reduceIte]; exact ⟨hpb2.inv', hpb12.arenaExt.env_eq_get.trans henv0⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hthm : (isThm && !w2.arena.lvlIsAlwaysZero uLvl) with
        | true => simp only [↓reduceIte]; exact ⟨hpb2.inv', hpb12.arenaExt.env_eq_get.trans henv0⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hInfVal := (fastMutual_sound envAt fuel).hInfer false w2 valId Val hpb2.inv'
            (hVal0.mono hpb12.arenaExt) (fVarsOrdered_of_not_hasFvar _ hValNoFV)
          rcases hrIVal : inferKhm fuel false w2 valId with ⟨w3, tv⟩
          rw [hrIVal] at hInfVal; dsimp only at hInfVal ⊢
          obtain ⟨hpb3, hInfValOk⟩ := hInfVal
          have hpb13 := hpb12.trans hpb3
          cases hns3 : isSentinel32 tv with
          | true => simp only [↓reduceIte]; exact ⟨hpb3.inv', hpb13.arenaExt.env_eq_get.trans henv0⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨Tv, hTvD, _, _, hActTv, _⟩ := hInfValOk hns3
            have hDE := (fastMutual_sound envAt fuel).hDefEq w3 tv tyId Tv Ty hpb3.inv' hTvD
              (hTy0.mono hpb13.arenaExt) hActTv (fVarsOrdered_of_not_hasFvar _ hTyNoFV)
            rcases hrDE : defEqKhm fuel w3 tv tyId with ⟨w4, ok⟩
            rw [hrDE] at hDE; dsimp only at hDE ⊢
            exact ⟨hDE.1.inv', (hpb13.trans hDE.1).arenaExt.env_eq_get.trans henv0⟩

/-! ## Section 7: `ExprNoEmptyKeys` & Key-Preserving `ConIxEnvExt` Transport -/

/-- Every constant/projection key occurring in `E` is a real (non-sentinel) key. -/
def ExprNoEmptyKeys : Expr .anon → Prop
  | .bvar _ | .sort _ | .lit _ => True
  | .fvar _ ty => ExprNoEmptyKeys ty
  | .const k _ => ¬ isConIxEmptyKey k
  | .app f x | .lam f x _ | .forallE f x _ => ExprNoEmptyKeys f ∧ ExprNoEmptyKeys x
  | .letE t v b _ => ExprNoEmptyKeys t ∧ ExprNoEmptyKeys v ∧ ExprNoEmptyKeys b
  | .proj sn _ s => ¬ isConIxEmptyKey sn ∧ ExprNoEmptyKeys s

theorem exprMapKeys_eq_self_of_noEmptyKeys (ce₂ : ConIxEnv) :
    ∀ {E : Expr .anon}, ExprNoEmptyKeys E → exprMapKeys (ceMapKey ce₂) E = E
  | .bvar _, _ | .sort _, _ | .lit _, _ => rfl
  | .fvar i _, h => by unfold exprMapKeys; exact congrArg (Expr.fvar i) (exprMapKeys_eq_self_of_noEmptyKeys ce₂ h)
  | .const k us, h => by simp [exprMapKeys, ceMapKey_eq_self h]
  | .app _ _, ⟨h1, h2⟩ => by
    simp [exprMapKeys, exprMapKeys_eq_self_of_noEmptyKeys ce₂ h1, exprMapKeys_eq_self_of_noEmptyKeys ce₂ h2]
  | .lam _ _ _, ⟨h1, h2⟩ => by
    simp [exprMapKeys, exprMapKeys_eq_self_of_noEmptyKeys ce₂ h1, exprMapKeys_eq_self_of_noEmptyKeys ce₂ h2]
  | .forallE _ _ _, ⟨h1, h2⟩ => by
    simp [exprMapKeys, exprMapKeys_eq_self_of_noEmptyKeys ce₂ h1, exprMapKeys_eq_self_of_noEmptyKeys ce₂ h2]
  | .letE _ _ _ _, ⟨h1, h2, h3⟩ => by
    simp [exprMapKeys, exprMapKeys_eq_self_of_noEmptyKeys ce₂ h1,
          exprMapKeys_eq_self_of_noEmptyKeys ce₂ h2, exprMapKeys_eq_self_of_noEmptyKeys ce₂ h3]
  | .proj sn i _, ⟨h1, h2⟩ => by
    simp [exprMapKeys, ceMapKey_eq_self h1, exprMapKeys_eq_self_of_noEmptyKeys ce₂ h2]

theorem exprDenotes_of_envExt_noEmptyKeys {a₁ a₂ : ConIxArena} (hext : ConIxEnvExt a₁.env a₂.env)
    (hclean : ConIxEnvKeysClean a₁.env)
    (hscrL : a₂.scratchLvls = a₁.scratchLvls) (hscrE : a₂.scratchExprs = a₁.scratchExprs)
    {e : ExprId} {E : Expr .anon} (hd : ExprDenotes a₁ e E) (hne : ExprNoEmptyKeys E) :
    ExprDenotes a₂ e E := by
  have h := exprDenotes_of_envExt hext hclean hscrL hscrE hd
  rwa [exprMapKeys_eq_self_of_noEmptyKeys a₂.env hne] at h

end Ix.ConIx.Verify
