import IxCC.Lir.Opt.Check
import IxCC.Lir.Proof.Opt.Arith
import IxCC.Lir.Proof.Opt.Lin
import IxCC.Lir.Proof.Opt.Mem
import IxCC.Lir.Proof.Steps
import IxCC.Src.Proof.NatMap

/-!
# Segment and invariant soundness for `Lir.Opt.check`

Proves the straight-line verification lemmas used by `IxCC.Lir.Proof.Opt.Sim`:
- `SymExpr.eval_isMemFree`, `SymExpr.eval_isTotal`, `SymExpr.eval_subst`,
  `SymExpr.norm_snapsLt`.
- `BlockInv.Holds` and `SegInv` (relating source and target register maps,
  symbolic write logs, snapshot tables, and collected safety facts).
- `stepSrcList_sound`, `stepTgtList_sound`, `stepTotalTgtList_sound`, `checkSeg_sound`
  (showing `execList` of `seg2` succeeds with **exact** `mem₁` whenever `seg1` succeeds).
- `checkArgEquiv_sound`, `checkArgsEquiv_sound`, `checkEntails_sound`,
  `checkAfterCall_sound`.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (VReg Label FunId Width Ext Base Addr Arg Cond BinOp Ovf LimbOp
  Rhs Stmt Edge Term Block Func Word Env evalArgs bindParams execList loadWord
  dispWord sext sarWord shiftMask env_insert_self env_insert_ne env_insert_get env_empty)

/-! ## Basic `SymExpr` structural properties -/

theorem SymExpr.eval_isMemFree {ρ : Env} {ctx : Word} {snaps1 snaps2 : MemSnaps} :
    ∀ {e : SymExpr}, e.isMemFree = true → e.eval ρ ctx snaps1 = e.eval ρ ctx snaps2
  | .reg _, _ | .imm _, _ | .ctx, _ => rfl
  | .bin _ _ a b, h | .test _ _ a b, h | .mulHi a b, h => by
      simp only [SymExpr.isMemFree, Bool.and_eq_true] at h
      simp only [SymExpr.eval, eval_isMemFree (snaps1 := snaps1) (snaps2 := snaps2) h.1,
        eval_isMemFree (snaps1 := snaps1) (snaps2 := snaps2) h.2]
  | .select _ _ a b t f, h => by
      simp only [SymExpr.isMemFree, Bool.and_eq_true] at h
      simp only [SymExpr.eval, eval_isMemFree (snaps1 := snaps1) (snaps2 := snaps2) h.1.1.1,
        eval_isMemFree (snaps1 := snaps1) (snaps2 := snaps2) h.1.1.2,
        eval_isMemFree (snaps1 := snaps1) (snaps2 := snaps2) h.1.2,
        eval_isMemFree (snaps1 := snaps1) (snaps2 := snaps2) h.2]
  | .bsr64 a, h => by simp only [SymExpr.eval, eval_isMemFree (e := a) (snaps1 := snaps1) (snaps2 := snaps2) h]
  | .divQ a b c, h | .divR a b c, h | .addCLo a b c, h | .addCHi a b c, h
  | .subBLo a b c, h | .subBHi a b c, h => by
      simp only [SymExpr.isMemFree, Bool.and_eq_true] at h
      simp only [SymExpr.eval, eval_isMemFree (snaps1 := snaps1) (snaps2 := snaps2) h.1.1,
        eval_isMemFree (snaps1 := snaps1) (snaps2 := snaps2) h.1.2,
        eval_isMemFree (snaps1 := snaps1) (snaps2 := snaps2) h.2]
  | .load .., h => by simp [SymExpr.isMemFree] at h

theorem PFact.holds_snaps_congr {ρ : Env} {ctx : Word} {snaps1 snaps2 : MemSnaps} {f : PFact}
    (hm : f.isMemFree = true) (h : f.Holds ρ ctx snaps1) : f.Holds ρ ctx snaps2 := by
  simp only [PFact.isMemFree, Bool.and_eq_true] at hm
  obtain ⟨v1, v2, h1, h2, hc⟩ := h
  rw [SymExpr.eval_isMemFree (snaps2 := snaps2) hm.1] at h1
  rw [SymExpr.eval_isMemFree (snaps2 := snaps2) hm.2] at h2
  exact ⟨v1, v2, h1, h2, hc⟩

theorem SymExpr.eval_isTotal {ρ : Env} {ctx : Word} {snaps : MemSnaps} :
    ∀ {e : SymExpr}, e.isTotal = true → (∀ x ∈ e.vars, ρ[x]?.isSome = true) →
      ∃ v, e.eval ρ ctx snaps = some v
  | .reg x, _, hdef => by
      have hx : ρ[x]?.isSome = true := hdef x (by simp [SymExpr.vars])
      cases hg : ρ[x]? with
      | none => simp [hg] at hx
      | some v => exact ⟨v, hg⟩
  | .imm w, _, _ => ⟨w, rfl⟩
  | .ctx, _, _ => ⟨ctx, rfl⟩
  | .bin o w a b, ht, hdef => by
      simp only [SymExpr.isTotal, Bool.and_eq_true] at ht
      obtain ⟨⟨hta, htb⟩, hop⟩ := ht
      obtain ⟨va, ha⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) hta (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      obtain ⟨vb, hb⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) htb (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      rw [Bool.or_eq_true] at hop
      rcases hop with htot | hnz
      · cases o <;> simp [binOpIsTotal] at htot <;>
          exact ⟨_, by simp only [SymExpr.eval, Option.bind_eq_bind, ha, hb, Option.bind_some, BinOp.eval]; rfl⟩
      · cases b with
        | imm k =>
            have hne : (w.truncate k == 0) = false := by simpa [bne] using hnz
            simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
            cases o <;>
              exact ⟨_, by simp only [SymExpr.eval, Option.bind_eq_bind, ha, Option.bind_some, BinOp.eval, hne,
                Bool.false_eq_true, ↓reduceIte]; rfl⟩
        | _ => cases hnz
  | .select c w a b t f, ht, hdef => by
      simp only [SymExpr.isTotal, Bool.and_eq_true] at ht
      obtain ⟨⟨⟨hta, htb⟩, htt⟩, htf⟩ := ht
      obtain ⟨va, ha⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) hta (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      obtain ⟨vb, hb⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) htb (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      obtain ⟨vt, ht'⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) htt (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      obtain ⟨vf, hf'⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) htf (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      exact ⟨if c.holds w va vb then vt else vf,
        by simp only [SymExpr.eval, Option.bind_eq_bind, ha, hb, ht', hf', Option.bind_some]⟩
  | .test c w a b, ht, hdef => by
      simp only [SymExpr.isTotal, Bool.and_eq_true] at ht
      obtain ⟨va, ha⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.1 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      obtain ⟨vb, hb⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.2 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      exact ⟨if c.holds w va vb then 1 else 0,
        by simp only [SymExpr.eval, Option.bind_eq_bind, ha, hb, Option.bind_some]⟩
  | .bsr64 a, ht, _ => by
      cases a with
      | imm k =>
          have hne : (k == 0) = false := by simpa [SymExpr.isTotal, bne] using ht
          exact ⟨UInt64.ofNat k.toNat.log2,
            by simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_some, hne, Bool.false_eq_true, ↓reduceIte]⟩
      | _ => simp [SymExpr.isTotal] at ht
  | .mulHi a b, ht, hdef => by
      simp only [SymExpr.isTotal, Bool.and_eq_true] at ht
      obtain ⟨va, ha⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.1 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      obtain ⟨vb, hb⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.2 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      exact ⟨UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64),
        by simp only [SymExpr.eval, Option.bind_eq_bind, ha, hb, Option.bind_some]⟩
  | .addCLo a b c, ht, hdef => by
      simp only [SymExpr.isTotal, Bool.and_eq_true] at ht
      obtain ⟨va, ha⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.1.1 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      obtain ⟨vb, hb⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.1.2 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      obtain ⟨vc, hc⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.2 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      exact ⟨_, by simp only [SymExpr.eval, Option.bind_eq_bind, ha, hb, hc, Option.bind_some]; rfl⟩
  | .addCHi a b c, ht, hdef => by
      simp only [SymExpr.isTotal, Bool.and_eq_true] at ht
      obtain ⟨va, ha⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.1.1 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      obtain ⟨vb, hb⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.1.2 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      obtain ⟨vc, hc⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.2 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      exact ⟨_, by simp only [SymExpr.eval, Option.bind_eq_bind, ha, hb, hc, Option.bind_some]; rfl⟩
  | .subBLo a b c, ht, hdef => by
      simp only [SymExpr.isTotal, Bool.and_eq_true] at ht
      obtain ⟨va, ha⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.1.1 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      obtain ⟨vb, hb⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.1.2 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      obtain ⟨vc, hc⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.2 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      exact ⟨_, by simp only [SymExpr.eval, Option.bind_eq_bind, ha, hb, hc, Option.bind_some]; rfl⟩
  | .subBHi a b c, ht, hdef => by
      simp only [SymExpr.isTotal, Bool.and_eq_true] at ht
      obtain ⟨va, ha⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.1.1 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      obtain ⟨vb, hb⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.1.2 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      obtain ⟨vc, hc⟩ := eval_isTotal (ctx := ctx) (snaps := snaps) ht.2 (fun x hx => hdef x (by simp [SymExpr.vars, hx]))
      exact ⟨_, by simp only [SymExpr.eval, Option.bind_eq_bind, ha, hb, hc, Option.bind_some]; rfl⟩
  | .divQ .., ht, _ | .divR .., ht, _ | .load .., ht, _ => by simp [SymExpr.isTotal] at ht

theorem SymExpr.eval_subst {ρ₁ ρ₀ : Env} {ctx : Word} {snaps : MemSnaps} {f : VReg → SymExpr}
    (hsub : ∀ x v, ρ₁[x]? = some v → (f x).eval ρ₀ ctx snaps = some v) :
    ∀ {e : SymExpr} {v : Word}, e.eval ρ₁ ctx snaps = some v →
      (e.subst f).eval ρ₀ ctx snaps = some v
  | .reg x, v, h => hsub x v h
  | .imm _, _, h => h
  | .ctx, _, h => h
  | .bin o w a b, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, ho⟩ := h
      simp only [SymExpr.subst, SymExpr.eval, Option.bind_eq_bind,
        eval_subst hsub ha, eval_subst hsub hb, Option.bind_some, ho]
  | .select c w a b t e, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, vt, ht, ve, he, hres⟩ := h
      simp only [SymExpr.subst, SymExpr.eval, Option.bind_eq_bind,
        eval_subst hsub ha, eval_subst hsub hb, eval_subst hsub ht, eval_subst hsub he,
        Option.bind_some, hres]
  | .test c w a b, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, hres⟩ := h
      simp only [SymExpr.subst, SymExpr.eval, Option.bind_eq_bind,
        eval_subst hsub ha, eval_subst hsub hb, Option.bind_some, hres]
  | .bsr64 a, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, hres⟩ := h
      simp only [SymExpr.subst, SymExpr.eval, Option.bind_eq_bind,
        eval_subst hsub ha, Option.bind_some, hres]
  | .mulHi a b, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, hres⟩ := h
      simp only [SymExpr.subst, SymExpr.eval, Option.bind_eq_bind,
        eval_subst hsub ha, eval_subst hsub hb, Option.bind_some, hres]
  | .divQ a b c, v, h | .divR a b c, v, h | .addCLo a b c, v, h | .addCHi a b c, v, h
  | .subBLo a b c, v, h | .subBHi a b c, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, vc, hc, hres⟩ := h
      simp only [SymExpr.subst, SymExpr.eval, Option.bind_eq_bind,
        eval_subst hsub ha, eval_subst hsub hb, eval_subst hsub hc, Option.bind_some, hres]
  | .load s w e a, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, hld⟩ := h
      simp only [SymExpr.subst, SymExpr.eval, Option.bind_eq_bind,
        eval_subst hsub ha, Option.bind_some, hld]

theorem SymExpr.eval_subst_vars {ρ₁ ρ₀ : Env} {ctx : Word} {snaps : MemSnaps} {f : VReg → SymExpr} :
    ∀ {e : SymExpr} {v : Word},
      (∀ x ∈ e.vars, ∀ vx, ρ₁[x]? = some vx → (f x).eval ρ₀ ctx snaps = some vx) →
      e.eval ρ₁ ctx snaps = some v → (e.subst f).eval ρ₀ ctx snaps = some v
  | .reg x, v, hsub, h => hsub x (by simp [SymExpr.vars]) v h
  | .imm _, _, _, h => h
  | .ctx, _, _, h => h
  | .bin o w a b, v, hsub, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, ho⟩ := h
      have ha' := eval_subst_vars (fun x hx => hsub x (by simp [SymExpr.vars, hx])) ha
      have hb' := eval_subst_vars (fun x hx => hsub x (by simp [SymExpr.vars, hx])) hb
      simp only [SymExpr.subst, SymExpr.eval, Option.bind_eq_bind, ha', hb', Option.bind_some, ho]
  | .select c w a b t e, v, hsub, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, vt, ht, ve, he, hres⟩ := h
      have ha' := eval_subst_vars (fun x hx => hsub x (by simp [SymExpr.vars, hx])) ha
      have hb' := eval_subst_vars (fun x hx => hsub x (by simp [SymExpr.vars, hx])) hb
      have ht' := eval_subst_vars (fun x hx => hsub x (by simp [SymExpr.vars, hx])) ht
      have he' := eval_subst_vars (fun x hx => hsub x (by simp [SymExpr.vars, hx])) he
      simp only [SymExpr.subst, SymExpr.eval, Option.bind_eq_bind, ha', hb', ht', he', Option.bind_some, hres]
  | .test c w a b, v, hsub, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, hres⟩ := h
      have ha' := eval_subst_vars (fun x hx => hsub x (by simp [SymExpr.vars, hx])) ha
      have hb' := eval_subst_vars (fun x hx => hsub x (by simp [SymExpr.vars, hx])) hb
      simp only [SymExpr.subst, SymExpr.eval, Option.bind_eq_bind, ha', hb', Option.bind_some, hres]
  | .bsr64 a, v, hsub, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, hres⟩ := h
      have ha' := eval_subst_vars (fun x hx => hsub x (by simp [SymExpr.vars, hx])) ha
      simp only [SymExpr.subst, SymExpr.eval, Option.bind_eq_bind, ha', Option.bind_some, hres]
  | .mulHi a b, v, hsub, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, hres⟩ := h
      have ha' := eval_subst_vars (fun x hx => hsub x (by simp [SymExpr.vars, hx])) ha
      have hb' := eval_subst_vars (fun x hx => hsub x (by simp [SymExpr.vars, hx])) hb
      simp only [SymExpr.subst, SymExpr.eval, Option.bind_eq_bind, ha', hb', Option.bind_some, hres]
  | .divQ a b c, v, hsub, h | .divR a b c, v, hsub, h | .addCLo a b c, v, hsub, h
  | .addCHi a b c, v, hsub, h | .subBLo a b c, v, hsub, h | .subBHi a b c, v, hsub, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, vc, hc, hres⟩ := h
      have ha' := eval_subst_vars (fun x hx => hsub x (by simp [SymExpr.vars, hx])) ha
      have hb' := eval_subst_vars (fun x hx => hsub x (by simp [SymExpr.vars, hx])) hb
      have hc' := eval_subst_vars (fun x hx => hsub x (by simp [SymExpr.vars, hx])) hc
      simp only [SymExpr.subst, SymExpr.eval, Option.bind_eq_bind, ha', hb', hc', Option.bind_some, hres]
  | .load s w e a, v, hsub, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, hld⟩ := h
      have ha' := eval_subst_vars (fun x hx => hsub x (by simp [SymExpr.vars, hx])) ha
      simp only [SymExpr.subst, SymExpr.eval, Option.bind_eq_bind, ha', Option.bind_some, hld]

/-! ## `snapsLt` preservation across `mkBin` and `SymExpr.norm` -/

theorem matchAddShlSelf_snapsLt {bound : Nat} {a b r : SymExpr}
    (hm : matchAddShlSelf a b = some r)
    (ha : a.snapsLt bound) (hb : b.snapsLt bound) : r.snapsLt bound := by
  unfold matchAddShlSelf at hm
  split at hm
  · split at hm <;> (try cases hm); exact ⟨ha, trivial⟩
  · split at hm <;> (try cases hm); exact ⟨hb, trivial⟩
  · split at hm <;> (try cases hm); exact ⟨ha, trivial⟩
  · split at hm <;> (try cases hm); exact ⟨hb, trivial⟩
  · split at hm <;> (try cases hm); exact ⟨ha, trivial⟩
  · split at hm <;> (try cases hm); exact ⟨hb, trivial⟩
  · cases hm

theorem mkAdd64Core_snapsLt {bound : Nat} {a b : SymExpr}
    (ha : a.snapsLt bound) (hb : b.snapsLt bound) : (mkAdd64Core a b).snapsLt bound := by
  unfold mkAdd64Core
  split
  · exact ⟨ha, trivial⟩
  · cases hm : matchAddShlSelf a b with
    | some r => dsimp only; exact matchAddShlSelf_snapsLt hm ha hb
    | none => dsimp only; split <;> first | exact ⟨hb, ha⟩ | exact ⟨ha, hb⟩

theorem mkAdd64_snapsLt {bound : Nat} {a b : SymExpr}
    (ha : a.snapsLt bound) (hb : b.snapsLt bound) : (mkAdd64 a b).snapsLt bound := by
  unfold mkAdd64
  split
  · trivial
  · exact ha
  · exact hb
  · dsimp only; split
    · exact ha.1
    · exact ⟨ha.1, trivial⟩
  · dsimp only; split
    · exact hb.1
    · exact ⟨hb.1, trivial⟩
  · dsimp only; split
    · exact mkAdd64Core_snapsLt ha.1 hb.1
    · exact ⟨mkAdd64Core_snapsLt ha.1 hb.1, trivial⟩
  · exact ⟨mkAdd64Core_snapsLt ha.1 hb, trivial⟩
  · exact ⟨mkAdd64Core_snapsLt ha hb.1, trivial⟩
  · exact mkAdd64Core_snapsLt ha hb

theorem matchRotateShrShl_snapsLt {bound : Nat} {w rw : Width} {s1 s2 x : SymExpr} {r : Word}
    (hm : matchRotateShrShl w s1 s2 = some (rw, x, r))
    (h1 : s1.snapsLt bound) (h2 : s2.snapsLt bound) : x.snapsLt bound := by
  unfold matchRotateShrShl at hm
  split at hm
  · split at hm
    · dsimp only at hm; split at hm
      · cases hm; exact h1.1
      · cases hm
    · split at hm
      · dsimp only at hm; split at hm
        · cases hm; exact h1.1
        · cases hm
      · cases hm
  · split at hm
    · dsimp only at hm; split at hm
      · cases hm; exact h1.1.1
      · cases hm
    · cases hm
  · cases hm

theorem matchRotateOr_snapsLt {bound : Nat} {w rw : Width} {a b x : SymExpr} {r : Word}
    (hm : matchRotateOr w a b = some (rw, x, r))
    (ha : a.snapsLt bound) (hb : b.snapsLt bound) : x.snapsLt bound := by
  unfold matchRotateOr at hm
  cases h1 : matchRotateShrShl w a b with
  | some res => rw [h1] at hm; cases hm; exact matchRotateShrShl_snapsLt h1 ha hb
  | none => rw [h1] at hm; exact matchRotateShrShl_snapsLt hm hb ha

theorem matchRotateMasked32Pair_snapsLt {bound : Nat} {s1 s2 x : SymExpr} {r : Word}
    (hm : matchRotateMasked32Pair s1 s2 = some (x, r))
    (h1 : s1.snapsLt bound) (h2 : s2.snapsLt bound) : x.snapsLt bound := by
  unfold matchRotateMasked32Pair at hm
  split at hm
  · split at hm
    · dsimp only at hm; split at hm
      · cases hm; exact h1.1.1
      · cases hm
    · cases hm
  · cases hm

theorem matchRotateMasked32_snapsLt {bound : Nat} {a x : SymExpr} {r : Word}
    (hm : matchRotateMasked32 a = some (x, r))
    (ha : a.snapsLt bound) : x.snapsLt bound := by
  unfold matchRotateMasked32 at hm
  split at hm
  · cases h1 : matchRotateMasked32Pair _ _ with
    | some res => rw [h1] at hm; cases hm; exact matchRotateMasked32Pair_snapsLt h1 ha.1 ha.2
    | none => rw [h1] at hm; exact matchRotateMasked32Pair_snapsLt hm ha.2 ha.1
  · cases hm

theorem stripLowMask_snapsLt {bound : Nat} {k : Word} :
    ∀ {e : SymExpr}, e.snapsLt bound → (stripLowMask k e).snapsLt bound := by
  intro e
  induction e with
  | bin o w a b iha ihb =>
      intro ⟨ha, hb⟩
      have ha' := iha ha
      have hb' := ihb hb
      cases w with
      | w8 | w16 | w32 => simp [stripLowMask, SymExpr.snapsLt, ha, hb]
      | w64 =>
          cases o with
          | add => exact mkAdd64_snapsLt ha' hb'
          | sub =>
              cases b with
              | imm c =>
                  unfold stripLowMask; split
                  · exact ha'
                  · exact mkAdd64_snapsLt ha' trivial
              | _ => exact ⟨ha', hb'⟩
          | mul | or | xor =>
              unfold stripLowMask; dsimp only; split
              · exact ⟨hb', ha'⟩
              · exact ⟨ha', hb'⟩
          | and =>
              cases b with
              | imm m =>
                  unfold stripLowMask; split
                  · exact ha'
                  · exact ⟨ha', trivial⟩
              | _ =>
                  cases a with
                  | imm m =>
                      unfold stripLowMask; split
                      · exact hb'
                      · exact ⟨hb', trivial⟩
                  | _ =>
                      unfold stripLowMask; dsimp only; split
                      · exact ⟨hb', ha'⟩
                      · exact ⟨ha', hb'⟩
          | shl | shr | sar | rol | ror | udiv | urem => exact ⟨ha, hb⟩
  | _ => intro he; exact he

theorem foldOrCover_snapsLt {bound : Nat} {e : SymExpr} (he : e.snapsLt bound) :
    (foldOrCover e).snapsLt bound := by
  unfold foldOrCover
  split
  · split
    · trivial
    · exact he
  · exact he

theorem mkBinOrdered_snapsLt {bound : Nat} {o : BinOp} {w : Width} {a b : SymExpr}
    (ha : a.snapsLt bound) (hb : b.snapsLt bound) : (mkBinOrdered o w a b).snapsLt bound := by
  unfold mkBinOrdered
  split
  · split
    · trivial
    · exact ⟨ha, hb⟩
  · cases o with
    | add =>
        dsimp only
        cases w with
        | w64 => exact mkAdd64_snapsLt ha hb
        | w8 | w16 | w32 => dsimp only; split <;> exact ⟨ha, by first | trivial | exact hb⟩
    | sub =>
        dsimp only; split
        · trivial
        · split
          · split
            · exact ha
            · exact mkAdd64_snapsLt ha trivial
          · exact ⟨ha, hb⟩
    | mul =>
        dsimp only; split
        · trivial
        · split
          · exact ha
          · exact ⟨ha, trivial⟩
        · split
          · exact ⟨ha, trivial⟩
          · exact ⟨ha, trivial⟩
        · exact ⟨ha, hb⟩
    | and =>
        dsimp only; split
        · trivial
        · refine foldOrCover_snapsLt ?_
          split
          · exact ha
          · split
            · cases hm : matchRotateMasked32 a with
              | none => exact ⟨stripLowMask_snapsLt ha, trivial⟩
              | some xr => exact ⟨matchRotateMasked32_snapsLt hm ha, trivial⟩
            · split
              · exact ⟨stripLowMask_snapsLt ha, trivial⟩
              · split
                · split
                  · trivial
                  · split
                    · split
                      · rename_i rx r hm
                        exact ⟨matchRotateMasked32_snapsLt hm ha.1, trivial⟩
                      · exact ⟨stripLowMask_snapsLt ha.1, trivial⟩
                    · split
                      · exact ⟨stripLowMask_snapsLt ha.1, trivial⟩
                      · exact ⟨ha.1, trivial⟩
                · exact ⟨ha, trivial⟩
        · split
          · exact ha
          · exact ⟨ha, hb⟩
    | or =>
        dsimp only; split
        · split
          · exact ha
          · exact ⟨ha, trivial⟩
        · split
          · trivial
          · split
            · split
              · split
                · exact mkAdd64_snapsLt ha trivial
                · exact ⟨ha, trivial⟩
              · exact ⟨ha, trivial⟩
            · exact ⟨ha, trivial⟩
        · split
          · exact ha
          · cases hm : matchRotateOr w a b with
            | none => exact ⟨ha, hb⟩
            | some res => exact ⟨matchRotateOr_snapsLt hm ha hb, trivial⟩
    | xor =>
        dsimp only; split
        · trivial
        · split
          · split
            · exact ha
            · exact ⟨ha, trivial⟩
          · exact ⟨ha, hb⟩
    | shr =>
        dsimp only; split
        · trivial
        · split
          · exact ha
          · split
            · split
              · exact ⟨ha.1, trivial⟩
              · exact ⟨ha, trivial⟩
            · exact ⟨ha, trivial⟩
        · exact ⟨ha, hb⟩
    | shl =>
        dsimp only; split
        · trivial
        · split
          · exact ha
          · split
            · split
              · exact mkAdd64_snapsLt ⟨ha.1, trivial⟩ trivial
              · exact ⟨ha, trivial⟩
            · exact ⟨ha, trivial⟩
        · exact ⟨ha, hb⟩
    | sar | rol | ror =>
        dsimp only; split
        · trivial
        · split
          · exact ha
          · exact ⟨ha, trivial⟩
        · exact ⟨ha, hb⟩
    | udiv =>
        dsimp only; split
        · split
          · split
            · exact ha
            · exact ⟨ha, trivial⟩
          · split
            · exact ⟨ha, trivial⟩
            · exact ⟨ha, trivial⟩
        · exact ⟨ha, hb⟩
    | urem =>
        dsimp only; split
        · split
          · trivial
          · split
            · exact ⟨ha, trivial⟩
            · exact ⟨ha, trivial⟩
        · exact ⟨ha, hb⟩

theorem mkBin_snapsLt {bound : Nat} {o : BinOp} {w : Width} {a b : SymExpr}
    (ha : a.snapsLt bound) (hb : b.snapsLt bound) : (mkBin o w a b).snapsLt bound := by
  unfold mkBin
  split
  · exact mkBinOrdered_snapsLt hb ha
  · exact mkBinOrdered_snapsLt ha hb

private theorem unwrapSelectCond_snapsLt {bound : Nat}
    {c c' : Cond} {w w' : Width} {a b a' b' : SymExpr}
    (hu : unwrapSelectCond c w a b = some (c', w', a', b'))
    (ha : a.snapsLt bound) (hb : b.snapsLt bound) :
    a'.snapsLt bound ∧ b'.snapsLt bound := by
  unfold unwrapSelectCond at hu
  split at hu
  · cases hu
  · have hcheck : ∀ (e : SymExpr) (k : Word), e.snapsLt bound →
        (match e with
         | .select sc sw sa sb (.imm kt) (.imm kf) =>
             if w == .w64 && kt == k && kf != k then
               some (if c == .eq then sc else condNegate sc, sw, sa, sb)
             else if w == .w64 && kf == k && kt != k then
               some (if c == .eq then condNegate sc else sc, sw, sa, sb)
             else none
         | .test sc sw sa sb =>
             if w == .w64 && k == 1 then
               some (if c == .eq then sc else condNegate sc, sw, sa, sb)
             else if w == .w64 && k == 0 then
               some (if c == .eq then condNegate sc else sc, sw, sa, sb)
             else none
         | .bin .and bw sa sb =>
             if k == 0 && (w == .w64 || w == bw) then
               some (if c == .eq then .tz else .tnz, bw, sa, sb)
             else none
         | _ => none) = some (c', w', a', b') →
        a'.snapsLt bound ∧ b'.snapsLt bound := by
      intro e k he hck
      cases e with
      | select sc sw sa sb et ef =>
          cases et <;> cases ef <;> try cases hck
          dsimp only at hck
          split at hck
          · cases hck; exact ⟨he.1, he.2.1⟩
          · split at hck
            · cases hck; exact ⟨he.1, he.2.1⟩
            · cases hck
      | test sc sw sa sb =>
          dsimp only at hck
          split at hck
          · cases hck; exact ⟨he.1, he.2⟩
          · split at hck
            · cases hck; exact ⟨he.1, he.2⟩
            · cases hck
      | bin o bw sa sb =>
          cases o <;> try cases hck
          dsimp only at hck
          split at hck
          · cases hck; exact ⟨he.1, he.2⟩
          · cases hck
      | _ => cases hck
    dsimp only at hu
    cases b with
    | imm k => exact hcheck a k ha hu
    | _ =>
        cases a with
        | imm k => exact hcheck _ k hb hu
        | _ => cases hu

theorem SymExpr.norm_snapsLt {bound : Nat} :
    ∀ {e : SymExpr}, e.snapsLt bound → e.norm.snapsLt bound
  | .reg _, h | .imm _, h | .ctx, h => h
  | .bin _ _ a b, ⟨ha, hb⟩ => mkBin_snapsLt (norm_snapsLt ha) (norm_snapsLt hb)
  | .select c w a b t f, ⟨ha, hb, ht, hf⟩ => by
      have ha' := norm_snapsLt ha; have hb' := norm_snapsLt hb
      have ht' := norm_snapsLt ht; have hf' := norm_snapsLt hf
      simp only [SymExpr.norm]
      have hbody : ∀ (c1 : Cond) (w1 : Width) (a1 b1 : SymExpr), a1.snapsLt bound → b1.snapsLt bound →
          (let (c', a', b') := if SymExpr.cmp b1 a1 == Ordering.lt then (condSwap c1, b1, a1) else (c1, a1, b1)
           if t.norm == f.norm then t.norm
           else match condStatic c' w1 a' b' with
           | some true => t.norm | some false => f.norm
           | none => .select c' w1 a' b' t.norm f.norm).snapsLt bound := by
        intro c1 w1 a1 b1 h1 h2
        have hcore : ∀ (c2 : Cond) (a2 b2 : SymExpr), a2.snapsLt bound → b2.snapsLt bound →
            (if t.norm == f.norm then t.norm
             else match condStatic c2 w1 a2 b2 with
             | some true => t.norm | some false => f.norm
             | none => .select c2 w1 a2 b2 t.norm f.norm).snapsLt bound := by
          intro c2 a2 b2 ha2 hb2
          split
          · exact ht'
          · split
            · exact ht'
            · exact hf'
            · exact ⟨ha2, hb2, ht', hf'⟩
        dsimp only
        by_cases hcmp : (SymExpr.cmp b1 a1 == Ordering.lt) = true
        · simp only [hcmp, ↓reduceIte]; exact hcore _ _ _ h2 h1
        · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]; exact hcore _ _ _ h1 h2
      cases hu : unwrapSelectCond c w a.norm b.norm with
      | none => exact hbody c w a.norm b.norm ha' hb'
      | some res =>
          rcases res with ⟨c0, w0, a1, b1⟩
          obtain ⟨h1, h2⟩ := unwrapSelectCond_snapsLt hu ha' hb'
          exact hbody c0 w0 a1 b1 h1 h2
  | .test c w a b, ⟨ha, hb⟩ => by
      have ha' := norm_snapsLt ha; have hb' := norm_snapsLt hb
      simp only [SymExpr.norm]
      have hbody : ∀ (c1 : Cond) (w1 : Width) (a1 b1 : SymExpr), a1.snapsLt bound → b1.snapsLt bound →
          (let (c', a', b') := if SymExpr.cmp b1 a1 == Ordering.lt then (condSwap c1, b1, a1) else (c1, a1, b1)
           match condStatic c' w1 a' b' with
           | some true => SymExpr.imm 1 | some false => .imm 0
           | none => .test c' w1 a' b').snapsLt bound := by
        intro c1 w1 a1 b1 h1 h2
        have hcore : ∀ (c2 : Cond) (a2 b2 : SymExpr), a2.snapsLt bound → b2.snapsLt bound →
            (match condStatic c2 w1 a2 b2 with
             | some true => SymExpr.imm 1 | some false => .imm 0
             | none => .test c2 w1 a2 b2).snapsLt bound := by
          intro c2 a2 b2 ha2 hb2
          split
          · trivial
          · trivial
          · exact ⟨ha2, hb2⟩
        dsimp only
        by_cases hcmp : (SymExpr.cmp b1 a1 == Ordering.lt) = true
        · simp only [hcmp, ↓reduceIte]; exact hcore _ _ _ h2 h1
        · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]; exact hcore _ _ _ h1 h2
      cases hu : unwrapSelectCond c w a.norm b.norm with
      | none => exact hbody c w a.norm b.norm ha' hb'
      | some res =>
          rcases res with ⟨c0, w0, a1, b1⟩
          obtain ⟨h1, h2⟩ := unwrapSelectCond_snapsLt hu ha' hb'
          exact hbody c0 w0 a1 b1 h1 h2
  | .bsr64 a, ha => by
      have ha' := norm_snapsLt (e := a) ha
      simp only [SymExpr.norm]
      split
      · split <;> trivial
      · exact ha'
  | .mulHi a b, ⟨ha, hb⟩ => by
      have ha' := norm_snapsLt ha; have hb' := norm_snapsLt hb
      simp only [SymExpr.norm]
      have hbody : ∀ (a1 b1 : SymExpr), a1.snapsLt bound → b1.snapsLt bound →
          (match a1, b1 with
           | .imm xa, .imm xb => SymExpr.imm (UInt64.ofNat ((xa.toNat * xb.toNat) / 2 ^ 64))
           | _, .imm 0 => .imm 0 | _, .imm 1 => .imm 0
           | _, _ => .mulHi a1 b1).snapsLt bound := by
        intro a1 b1 h1 h2
        split <;> first | trivial | exact ⟨h1, h2⟩
      by_cases hcmp : (b.norm.cmp a.norm == .lt) = true
      · simp only [hcmp, ↓reduceIte]; exact hbody _ _ hb' ha'
      · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]; exact hbody _ _ ha' hb'
  | .divQ a b c, ⟨ha, hb, hc⟩ => by
      have ha' := norm_snapsLt ha; have hb' := norm_snapsLt hb; have hc' := norm_snapsLt hc
      simp only [SymExpr.norm]
      split
      · split
        · exact ⟨ha', hb', hc'⟩
        · trivial
      · exact ⟨ha', hb', hc'⟩
  | .divR a b c, ⟨ha, hb, hc⟩ => by
      have ha' := norm_snapsLt ha; have hb' := norm_snapsLt hb; have hc' := norm_snapsLt hc
      simp only [SymExpr.norm]
      split
      · split
        · exact ⟨ha', hb', hc'⟩
        · trivial
      · exact ⟨ha', hb', hc'⟩
  | .addCLo a b c, ⟨ha, hb, hc⟩ | .addCHi a b c, ⟨ha, hb, hc⟩
  | .subBLo a b c, ⟨ha, hb, hc⟩ | .subBHi a b c, ⟨ha, hb, hc⟩ => by
      have ha' := norm_snapsLt ha; have hb' := norm_snapsLt hb; have hc' := norm_snapsLt hc
      simp only [SymExpr.norm]
      split
      · trivial
      · exact ⟨ha', hb', hc'⟩
  | .load snap w e a, ⟨hs, ha⟩ => ⟨hs, norm_snapsLt ha⟩

theorem SymExpr.normFactsFuel_snapsLt {bound : Nat} (facts : List PFact) :
    ∀ (fuel : Nat) {e : SymExpr}, e.snapsLt bound → (e.normFactsFuel fuel facts).snapsLt bound
  | 0, _, h => h
  | fuel + 1, .reg _, h | fuel + 1, .imm _, h | fuel + 1, .ctx, h => h
  | fuel + 1, .bin o w a b, ⟨ha, hb⟩ => by
      have ha' := normFactsFuel_snapsLt facts fuel ha
      have hb' := normFactsFuel_snapsLt facts fuel hb
      have hres : (mkBin o w (a.normFactsFuel fuel facts) (b.normFactsFuel fuel facts)).snapsLt bound :=
        mkBin_snapsLt ha' hb'
      simp only [SymExpr.normFactsFuel]
      generalize mkBin o w (a.normFactsFuel fuel facts) (b.normFactsFuel fuel facts) = res at hres ⊢
      split
      · split
        · exact hres.1.1.1
        · exact hres
      · split
        · exact hres.1.1
        · exact hres
      · split
        · exact mkAdd64_snapsLt hres.1 trivial
        · exact hres
      · repeat (first | trivial | exact hres | exact hres.1 | exact mkBin_snapsLt hres.1 trivial | split)
      · split
        · exact hres
        · split
          · trivial
          · split
            · split
              · split
                · exact hres.1.1.1
                · exact hres
              · exact mkBin_snapsLt ⟨hres.1.1.1, trivial⟩ trivial
            · split
              · exact mkBin_snapsLt hres.1.1 trivial
              · split
                · split
                  · exact mkAdd64_snapsLt (mkBin_snapsLt hres.1.1 trivial) trivial
                  · exact hres
                · split
                  · split
                    · exact mkAdd64_snapsLt (mkBin_snapsLt hres.1.1 trivial) trivial
                    · exact hres
                  · split
                    · exact mkBin_snapsLt (mkAdd64_snapsLt hres.1.1 trivial) trivial
                    · exact hres
            · exact hres
      · split
        · trivial
        · exact hres
      · split
        · exact hres.1
        · exact hres
      · split
        · split
          · exact hres.1
          · exact hres
        · exact hres
      · split
        · split
          · exact hres.1
          · exact hres
        · exact hres
      · exact hres
  | fuel + 1, .select c w a b t f, ⟨ha, hb, ht, hf⟩ => by
      have ha' := normFactsFuel_snapsLt facts fuel ha
      have hb' := normFactsFuel_snapsLt facts fuel hb
      have ht' := normFactsFuel_snapsLt facts fuel ht
      have hf' := normFactsFuel_snapsLt facts fuel hf
      simp only [SymExpr.normFactsFuel]
      split
      · exact ht'
      · exact hf'
      · exact SymExpr.norm_snapsLt ⟨ha', hb', ht', hf'⟩
  | fuel + 1, .test c w a b, ⟨ha, hb⟩ => by
      have ha' := normFactsFuel_snapsLt facts fuel ha
      have hb' := normFactsFuel_snapsLt facts fuel hb
      simp only [SymExpr.normFactsFuel]
      split
      · simp [SymExpr.snapsLt]
      · simp [SymExpr.snapsLt]
      · exact SymExpr.norm_snapsLt ⟨ha', hb'⟩
  | fuel + 1, .bsr64 a, ha =>
      SymExpr.norm_snapsLt (normFactsFuel_snapsLt facts fuel ha)
  | fuel + 1, .mulHi .., h | fuel + 1, .divQ .., h | fuel + 1, .divR .., h
  | fuel + 1, .addCLo .., h | fuel + 1, .addCHi .., h | fuel + 1, .subBLo .., h | fuel + 1, .subBHi .., h => h
  | fuel + 1, .load _ _ _ _, ⟨hs, ha⟩ => ⟨hs, normFactsFuel_snapsLt facts fuel ha⟩

theorem SymExpr.normFacts_snapsLt {bound : Nat} (facts : List PFact) {e : SymExpr}
    (h : e.snapsLt bound) : (e.normFacts facts).snapsLt bound := by
  exact SymExpr.normFactsFuel_snapsLt facts 6 h

/-! ## `NatMap`, `NatSet`, and `bindParams` helper lemmas -/

/-- Pointwise relation on equal-length lists (avoiding non-core `List.Forall₂`). -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem ListRel.length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, ListRel R as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.length_eq]

theorem natMap_ofList_inv {α : Type} {P : Nat → α → Prop} :
    ∀ (xs : List (Nat × α)) (m : Src.NatMap α),
      (∀ k v, m.get? k = some v → P k v) →
      (∀ p ∈ xs, P p.1 p.2) →
      ∀ k v, (xs.foldl (fun acc (k, x) => acc.insert k x) m).get? k = some v → P k v
  | [], m, hm, _, k, v, hg => hm k v hg
  | (k0, v0) :: rest, m, hm, hxs, k, v, hg => by
      simp only [List.foldl_cons] at hg
      apply natMap_ofList_inv rest (m.insert k0 v0) ?_ (fun p hp => hxs p (by simp [hp])) k v hg
      intro k' v' hg'
      rw [Src.NatMap.get?_insert] at hg'
      split at hg'
      · rename_i heq; subst heq; cases hg'; exact hxs (k', v0) (by simp)
      · exact hm k' v' hg'

theorem natMap_ofList_holds {α : Type} {P : Nat → α → Prop} {xs : List (Nat × α)}
    (hxs : ∀ p ∈ xs, P p.1 p.2) {k : Nat} {v : α}
    (hg : (Src.NatMap.ofList xs).get? k = some v) : P k v :=
  natMap_ofList_inv xs .leaf (fun _ _ h => by simp [Src.NatMap.get?] at h) hxs k v hg

theorem natSet_contains_insert (s : Src.NatSet) (k k' : Nat) :
    (s.insert k).contains k' = (k' == k || s.contains k') := by
  simp only [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
  by_cases h : k' = k <;> simp [h]

theorem natSet_contains_ofList {xs : List Nat} {k : Nat}
    (h : (Src.NatSet.ofList xs).contains k = true) : k ∈ xs := by
  simp only [Src.NatSet.ofList, Src.NatMap.contains, Option.isSome_iff_exists] at h
  obtain ⟨u, hu⟩ := h
  have hmem : k ∈ xs := natMap_ofList_holds (P := fun n _ => n ∈ xs)
    (fun p hp => by simp only [List.mem_map] at hp; obtain ⟨x, hx, rfl⟩ := hp; exact hx) hu
  exact hmem

theorem bindParams_exists :
    ∀ {ρ : Env} {ps : List VReg} {vs : List Word}, ps.length = vs.length → ∃ ρ', bindParams ρ ps vs = some ρ'
  | ρ, [], [], _ => ⟨ρ, rfl⟩
  | ρ, x :: ps, v :: vs, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [bindParams]
      exact bindParams_exists (ρ := ρ.insert x v) hlen
  | _, [], _ :: _, hlen | _, _ :: _, [], hlen => by simp at hlen

theorem bindParams_src_inv {ρ₀ : Env} {ctx : Word} {snaps : MemSnaps} :
    ∀ {ps : List VReg} {vs : List Word} {es : List SymExpr}
      {ρ ρ' : Env} {m : Src.NatMap SymExpr} {s : Src.NatSet},
      bindParams ρ ps vs = some ρ' →
      ListRel (fun e v => e.eval ρ₀ ctx snaps = some v) es vs →
      (∀ x v, ρ[x]? = some v → (srcLookup m x).eval ρ₀ ctx snaps = some v) →
      (∀ x, s.contains x = true → ρ[x]?.isSome = true) →
      (∀ x v, ρ'[x]? = some v → (srcLookup (bindNatMap m ps es) x).eval ρ₀ ctx snaps = some v) ∧
      (∀ x, (insertDefs s ps).contains x = true → ρ'[x]?.isSome = true)
  | [], [], [], ρ, ρ', m, s, hbp, _, hm, hs => by
      simp only [bindParams, Option.some.injEq] at hbp; subst hbp
      exact ⟨hm, hs⟩
  | p :: ps, v :: vs, e :: es, ρ, ρ', m, s, hbp, hfa, hm, hs => by
      simp only [bindParams] at hbp
      cases hfa with
      | cons he hrest =>
          simp only [bindNatMap, insertDefs]
          apply bindParams_src_inv hbp hrest
          · intro x vx hx
            rw [env_insert_get] at hx
            unfold srcLookup Src.NatMap.getD
            rw [Src.NatMap.get?_insert]
            by_cases hxp : x = p
            · subst hxp; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx
              simp only [↓reduceIte, Option.getD_some]; exact he
            · have hpx : p ≠ x := Ne.symm hxp
              simp only [hpx, ↓reduceIte] at hx
              simp only [hxp, ↓reduceIte]
              exact hm x vx hx
          · intro x hx
            rw [natSet_contains_insert, Bool.or_eq_true, beq_iff_eq] at hx
            rw [env_insert_get]
            rcases hx with rfl | hx
            · simp
            · split
              · rfl
              · exact hs x hx
  | [], [], _ :: _, _, _, _, _, _, hfa, _, _ | [], _ :: _, _, _, _, _, _, hbp, _, _, _
  | _ :: _, [], _, _, _, _, _, hbp, _, _, _ | _ :: _, _ :: _, [], _, _, _, _, _, hfa, _, _ => by
      first | cases hbp | cases hfa

theorem bindParams_tgt_inv {ρ₀ : Env} {ctx : Word} {snaps : MemSnaps} :
    ∀ {ps : List VReg} {vs : List Word} {es : List SymExpr}
      {ρ₂ ρ₂' : Env} {m : Src.NatMap SymExpr},
      bindParams ρ₂ ps vs = some ρ₂' →
      ListRel (fun e v => e.eval ρ₀ ctx snaps = some v) es vs →
      (∀ y ey, m.get? y = some ey → ∃ vy, ρ₂[y]? = some vy ∧ ey.eval ρ₀ ctx snaps = some vy) →
      (∀ y ey, (bindNatMap m ps es).get? y = some ey →
        ∃ vy, ρ₂'[y]? = some vy ∧ ey.eval ρ₀ ctx snaps = some vy)
  | [], [], [], ρ₂, ρ₂', m, hbp, _, hm => by
      simp only [bindParams, Option.some.injEq] at hbp; subst hbp; exact hm
  | p :: ps, v :: vs, e :: es, ρ₂, ρ₂', m, hbp, hfa, hm => by
      simp only [bindParams] at hbp
      cases hfa with
      | cons he hrest =>
          simp only [bindNatMap]
          apply bindParams_tgt_inv hbp hrest
          intro y ey hy
          rw [Src.NatMap.get?_insert] at hy
          rw [env_insert_get]
          by_cases hyp : y = p
          · subst hyp; simp only [↓reduceIte, Option.some.injEq] at hy; subst hy
            exact ⟨v, by simp, he⟩
          · simp only [hyp, ↓reduceIte] at hy
            have hpy : p ≠ y := Ne.symm hyp
            simp only [hpy, ↓reduceIte]
            exact hm y ey hy
  | [], [], _ :: _, _, _, _, _, hfa, _ | [], _ :: _, _, _, _, _, hbp, _, _
  | _ :: _, [], _, _, _, _, hbp, _, _ | _ :: _, _ :: _, [], _, _, _, _, hfa, _ => by
      first | cases hbp | cases hfa

theorem bindParams_not_mem :
    ∀ {ρ ρ' : Env} {ps : List VReg} {vs : List Word},
      bindParams ρ ps vs = some ρ' →
      ∀ x, x ∉ ps → ρ'[x]? = ρ[x]?
  | _, _, [], [], hbp, x, _ => by simp only [bindParams, Option.some.injEq] at hbp; subst hbp; rfl
  | ρ, _, p :: ps, v :: vs, hbp, x, hnot => by
      simp only [List.mem_cons, not_or] at hnot
      simp only [bindParams] at hbp
      rw [bindParams_not_mem (ρ := ρ.insert p v) hbp x hnot.2, env_insert_ne _ _ (Ne.symm hnot.1)]
  | _, _, [], _ :: _, hbp, _, _ | _, _, _ :: _, [], hbp, _, _ => by cases hbp

theorem bindParams_mem_eq :
    ∀ {ρ₁ ρ₂ ρ₁' ρ₂' : Env} {ps : List VReg} {vs : List Word},
      bindParams ρ₁ ps vs = some ρ₁' →
      bindParams ρ₂ ps vs = some ρ₂' →
      ∀ x ∈ ps, ∃ v, ρ₁'[x]? = some v ∧ ρ₂'[x]? = some v
  | _, _, _, _, [], [], _, _, _, hx => by cases hx
  | ρ₁, ρ₂, _, _, p :: ps, v :: vs, h1, h2, x, hx => by
      simp only [bindParams] at h1 h2
      by_cases htail : x ∈ ps
      · exact bindParams_mem_eq h1 h2 x htail
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · rw [bindParams_not_mem h1 x htail, bindParams_not_mem h2 x htail,
            env_insert_self, env_insert_self]
          exact ⟨v, rfl, rfl⟩
        · exact absurd hmem htail
  | _, _, _, _, [], _ :: _, h1, _, _, _ | _, _, _, _, _ :: _, [], h1, _, _, _ => by cases h1

/-! ## `argToSym`, `addrToSym`, `ovfToSym`, `evalTgtArg`, `evalTgtAddr` -/

theorem argToSym_eval {ρ₁ ρ₀ : Env} {ctx : Word} {snaps : MemSnaps} {lookup : VReg → SymExpr}
    (hlk : ∀ x v, ρ₁[x]? = some v → (lookup x).eval ρ₀ ctx snaps = some v)
    {a : Arg} {v : Word} (ha : a.eval ρ₁ = some v) :
    (argToSym lookup a).eval ρ₀ ctx snaps = some v := by
  cases a with
  | v x => exact hlk x v ha
  | imm w => exact ha

theorem argToSym_snapsLt {bound : Nat} {lookup : VReg → SymExpr}
    (hlk : ∀ x, (lookup x).snapsLt bound) (a : Arg) : (argToSym lookup a).snapsLt bound := by
  cases a with
  | v x => exact hlk x
  | imm _ => trivial

theorem addrToSym_eval {ρ₁ ρ₀ : Env} {ctx : Word} {snaps : MemSnaps} {lookup : VReg → SymExpr}
    (hlk : ∀ x v, ρ₁[x]? = some v → (lookup x).eval ρ₀ ctx snaps = some v)
    {m : Addr} {va : Word} (hm : m.eval ρ₁ ctx = some va) :
    (addrToSym lookup m).eval ρ₀ ctx snaps = some va := by
  rcases m with ⟨mb, mi, disp⟩
  unfold Addr.eval at hm
  unfold addrToSym
  have finish : ∀ (be ie : SymExpr) (vb vi : Word),
      be.eval ρ₀ ctx snaps = some vb → ie.eval ρ₀ ctx snaps = some vi →
      vb + vi + dispWord disp = va →
      (mkBin .add .w64 (mkBin .add .w64 be ie) (.imm (dispWord disp))).eval ρ₀ ctx snaps = some va := by
    intro be ie vb vi hbe hie hsum
    rw [← hsum]
    exact mkBin_sound (mkBin_sound hbe hie (o := .add) (w := .w64) (v := vb + vi) (by simp [BinOp.eval, X86.Encode.truncate64]))
      (b := .imm (dispWord disp)) (vb := dispWord disp) rfl (o := .add) (w := .w64) (v := vb + vi + dispWord disp)
      (by simp [BinOp.eval, X86.Encode.truncate64])
  cases mb with
  | none =>
      cases mi with
      | none =>
          simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hm
          exact finish (.imm 0) (.imm 0) 0 0 rfl rfl hm
      | some xs =>
          obtain ⟨x, s⟩ := xs
          simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
            Option.map_eq_map, Option.map_eq_some_iff, Option.some.injEq] at hm
          obtain ⟨vi, ⟨vx, hvx, rfl⟩, hsum⟩ := hm
          exact finish (.imm 0) _ 0 (vx * s.word) rfl
            (mkBin_sound (hlk x vx hvx) (b := .imm s.word) (vb := s.word) rfl (o := .mul) (w := .w64) (v := vx * s.word)
              (by simp [BinOp.eval, X86.Encode.truncate64])) hsum
  | some b => cases b with
    | ctx =>
        cases mi with
        | none =>
            simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hm
            exact finish .ctx (.imm 0) ctx 0 rfl rfl hm
        | some xs =>
            obtain ⟨x, s⟩ := xs
            simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
              Option.map_eq_map, Option.map_eq_some_iff, Option.some.injEq] at hm
            obtain ⟨vi, ⟨vx, hvx, rfl⟩, hsum⟩ := hm
            exact finish .ctx _ ctx (vx * s.word) rfl
              (mkBin_sound (hlk x vx hvx) (b := .imm s.word) (vb := s.word) rfl (o := .mul) (w := .w64) (v := vx * s.word)
                (by simp [BinOp.eval, X86.Encode.truncate64])) hsum
    | v bx =>
        cases mi with
        | none =>
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_some, Option.some.injEq] at hm
            obtain ⟨vb, hvb, hsum⟩ := hm
            exact finish (lookup bx) (.imm 0) vb 0 (hlk bx vb hvb) rfl hsum
        | some xs =>
            obtain ⟨x, s⟩ := xs
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.map_eq_map, Option.map_eq_some_iff, Option.some.injEq] at hm
            obtain ⟨vb, hvb, vi, ⟨vx, hvx, rfl⟩, hsum⟩ := hm
            exact finish (lookup bx) _ vb (vx * s.word) (hlk bx vb hvb)
              (mkBin_sound (hlk x vx hvx) (b := .imm s.word) (vb := s.word) rfl (o := .mul) (w := .w64) (v := vx * s.word)
                (by simp [BinOp.eval, X86.Encode.truncate64])) hsum

theorem addrToSym_snapsLt {bound : Nat} {lookup : VReg → SymExpr}
    (hlk : ∀ x, (lookup x).snapsLt bound) (m : Addr) : (addrToSym lookup m).snapsLt bound := by
  unfold addrToSym
  have hb : (match m.base with | none => SymExpr.imm 0 | some (.v x) => lookup x | some .ctx => .ctx).snapsLt bound := by
    cases m.base with
    | none => trivial
    | some b => cases b with | v x => exact hlk x | ctx => trivial
  have hi : (match m.index with | none => SymExpr.imm 0 | some (x, s) => mkBin .mul .w64 (lookup x) (.imm s.word)).snapsLt bound := by
    cases m.index with
    | none => trivial
    | some xs => exact mkBin_snapsLt (hlk xs.1) trivial
  exact mkBin_snapsLt (mkBin_snapsLt hb hi) trivial

theorem toConstAddr_eval_src {ρ₁ ρ₀ : Env} {ctx : Word} {snaps : MemSnaps} {lookup : VReg → SymExpr}
    (hlk : ∀ x v, ρ₁[x]? = some v → (lookup x).eval ρ₀ ctx snaps = some v)
    {m : Addr} {va : Word} (hm : m.eval ρ₁ ctx = some va)
    {ca : ConstAddr} (hca : toConstAddr lookup m = some ca) :
    ca.eval ρ₀ ctx snaps = some va := by
  unfold toConstAddr at hca
  split at hca
  · cases hca
  · rename_i hok
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hok
    have hidx_none : m.index = none := by cases hi : m.index with | none => rfl | some _ => simp [hi] at hok
    simp only [Option.some.injEq] at hca; subst hca
    unfold Addr.eval at hm; rw [hidx_none] at hm
    cases hb : m.base with
    | none =>
        rw [hb] at hm; simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hm
        subst hm; rw [UInt64.add_zero]; simp [ConstAddr.eval, MemBase.eval]
    | some b => cases b with
      | ctx =>
          rw [hb] at hm; simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hm
          subst hm; rw [UInt64.add_zero]; simp [ConstAddr.eval, MemBase.eval]
      | v x =>
          rw [hb] at hm; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_some, Option.some.injEq] at hm
          obtain ⟨vb, hvb, rfl⟩ := hm
          rw [UInt64.add_zero]
          have hx := SymExpr.norm_sound (hlk x vb hvb)
          simp [ConstAddr.eval, MemBase.eval, hx]

theorem ovfToSym_eval {ρ₀ : Env} {ctx : Word} {snaps : MemSnaps} {o : Ovf} {a b : SymExpr} {va vb : Word}
    (ha : a.eval ρ₀ ctx snaps = some va) (hb : b.eval ρ₀ ctx snaps = some vb) :
    (ovfToSym o a b).eval ρ₀ ctx snaps = some (o.eval va vb).1 := by
  cases o <;> exact mkBin_sound ha hb (by simp [BinOp.eval, Ovf.eval, X86.Encode.truncate64])

theorem evalTgtArg_sound {ρ₀ ρ₂ : Env} {ctx : Word} {snaps : MemSnaps} {tgtEnv : Src.NatMap SymExpr}
    (htgt : ∀ y ey, tgtEnv.get? y = some ey → ∃ vy, ρ₂[y]? = some vy ∧ ey.eval ρ₀ ctx snaps = some vy)
    {a : Arg} {e : SymExpr} (h : evalTgtArg tgtEnv a = some e) :
    ∃ v, a.eval ρ₂ = some v ∧ e.eval ρ₀ ctx snaps = some v := by
  cases a with
  | imm w => simp only [evalTgtArg, Option.some.injEq] at h; subst h; exact ⟨w, rfl, rfl⟩
  | v y => exact htgt y e h

theorem evalTgtArg_snapsLt {bound : Nat} {tgtEnv : Src.NatMap SymExpr}
    (hlt : ∀ y ey, tgtEnv.get? y = some ey → ey.snapsLt bound)
    {a : Arg} {e : SymExpr} (h : evalTgtArg tgtEnv a = some e) : e.snapsLt bound := by
  cases a with
  | imm _ => simp only [evalTgtArg, Option.some.injEq] at h; subst h; trivial
  | v y => exact hlt y e h

theorem evalTgtArgs_sound {ρ₀ ρ₂ : Env} {ctx : Word} {snaps : MemSnaps} {tgtEnv : Src.NatMap SymExpr}
    (htgt : ∀ y ey, tgtEnv.get? y = some ey → ∃ vy, ρ₂[y]? = some vy ∧ ey.eval ρ₀ ctx snaps = some vy) :
    ∀ {as : List Arg} {es : List SymExpr}, evalTgtArgs tgtEnv as = some es →
      ∃ vs, evalArgs ρ₂ as = some vs ∧ ListRel (fun e v => e.eval ρ₀ ctx snaps = some v) es vs
  | [], _, h => by simp only [evalTgtArgs, Option.some.injEq] at h; subst h; exact ⟨[], rfl, .nil⟩
  | a :: rest, _, h => by
      simp only [evalTgtArgs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨e, he, es', hes', rfl⟩ := h
      obtain ⟨v, hv, hev⟩ := evalTgtArg_sound htgt he
      obtain ⟨vs, hvs, hfa⟩ := evalTgtArgs_sound htgt hes'
      rw [evalArgs] at hvs
      exact ⟨v :: vs, by simp only [evalArgs, List.mapM_cons, Option.bind_eq_bind, hv, hvs, Option.bind_some, Option.pure_def], .cons hev hfa⟩

theorem evalTgtAddr_sound {ρ₀ ρ₂ : Env} {ctx : Word} {snaps : MemSnaps} {tgtEnv : Src.NatMap SymExpr}
    (htgt : ∀ y ey, tgtEnv.get? y = some ey → ∃ vy, ρ₂[y]? = some vy ∧ ey.eval ρ₀ ctx snaps = some vy)
    {m : Addr} {addr : SymExpr} {ca : Option ConstAddr}
    (h : evalTgtAddr tgtEnv m = some (addr, ca)) :
    ∃ va, m.eval ρ₂ ctx = some va ∧ addr.eval ρ₀ ctx snaps = some va ∧
      (∀ c, ca = some c → c.eval ρ₀ ctx snaps = some va) := by
  rcases m with ⟨mb, mi, disp⟩
  unfold evalTgtAddr at h
  revert h
  have finish : ∀ (be ie : SymExpr) (vb vi : Word),
      (match mb with | none => some 0 | some (.v x) => ρ₂[x]? | some .ctx => some ctx) = some vb →
      (match mi with | none => some 0 | some (x, s) => (· * s.word) <$> ρ₂[x]?) = some vi →
      be.eval ρ₀ ctx snaps = some vb → ie.eval ρ₀ ctx snaps = some vi →
      (match mb with | none => MemBase.zero | some .ctx => .ctx | some (.v _) => .expr be.norm).eval ρ₀ ctx snaps = some vb →
      (mi = none → vi = 0) →
      addr = (mkBin .add .w64 (mkBin .add .w64 be ie) (.imm (dispWord disp))).norm →
      ca = (if mi.isSome || !decide (-2147483648 ≤ disp ∧ disp < 2147483648) then none
            else some ⟨match mb with | none => .zero | some .ctx => .ctx | some (.v _) => .expr be.norm, disp⟩) →
      ∃ va, Addr.eval ρ₂ ctx ⟨mb, mi, disp⟩ = some va ∧ addr.eval ρ₀ ctx snaps = some va ∧
        (∀ c, ca = some c → c.eval ρ₀ ctx snaps = some va) := by
    intro be ie vb vi hbv hiv hbe hie hmbe hvi0 rfl hca_eq
    have hsum := mkBin_sound hbe hie (o := .add) (w := .w64) (v := vb + vi)
      (by simp [BinOp.eval, X86.Encode.truncate64])
    have haddr := SymExpr.norm_sound (mkBin_sound hsum (b := .imm (dispWord disp)) (vb := dispWord disp) rfl
      (o := .add) (w := .w64) (v := vb + vi + dispWord disp)
      (by simp [BinOp.eval, X86.Encode.truncate64]))
    refine ⟨vb + vi + dispWord disp, ?_, haddr, ?_⟩
    · cases mb with
      | none =>
          cases hbv; cases mi with
          | none => cases hiv; rfl
          | some xs => simp only [Addr.eval, Option.bind_eq_bind, Option.bind_some, hiv]
      | some b => cases b with
        | ctx =>
            cases hbv; cases mi with
            | none => cases hiv; rfl
            | some xs => simp only [Addr.eval, Option.bind_eq_bind, Option.bind_some, hiv]
        | v bx =>
            cases mi with
            | none => cases hiv; simp only [Addr.eval, Option.bind_eq_bind, hbv, Option.bind_some]
            | some xs => simp only [Addr.eval, Option.bind_eq_bind, hbv, hiv, Option.bind_some]
    · intro c hc
      rw [hca_eq] at hc
      cases mi with
      | some _ => simp at hc
      | none =>
          have hvi := hvi0 rfl; subst hvi
          rw [UInt64.add_zero]
          split at hc
          · cases hc
          · simp only [Option.some.injEq] at hc; subst hc
            simp only [ConstAddr.eval, Option.bind_eq_bind, hmbe, Option.bind_some]
  intro h
  cases mb with
  | none =>
      cases mi with
      | none =>
          simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          exact finish (.imm 0) (.imm 0) 0 0 rfl rfl rfl rfl rfl (fun _ => rfl) h.1.symm h.2.symm
      | some xs =>
          obtain ⟨y, s⟩ := xs
          simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨ey, hey, ha, hc⟩ := h
          obtain ⟨vy, hvy, heyv⟩ := htgt y ey hey
          exact finish (.imm 0) (mkBin .mul .w64 ey (.imm s.word)) 0 (vy * s.word) rfl (by simp [hvy]) rfl
            (mkBin_sound heyv (b := .imm s.word) (vb := s.word) rfl (o := .mul) (w := .w64) (v := vy * s.word)
              (by simp [BinOp.eval, X86.Encode.truncate64]))
            rfl (fun h => by cases h) ha.symm hc.symm
  | some b => cases b with
    | ctx =>
        cases mi with
        | none =>
            simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            exact finish .ctx (.imm 0) ctx 0 rfl rfl rfl rfl rfl (fun _ => rfl) h.1.symm h.2.symm
        | some xs =>
            obtain ⟨y, s⟩ := xs
            simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨ey, hey, ha, hc⟩ := h
            obtain ⟨vy, hvy, heyv⟩ := htgt y ey hey
            exact finish .ctx (mkBin .mul .w64 ey (.imm s.word)) ctx (vy * s.word) rfl (by simp [hvy]) rfl
              (mkBin_sound heyv (b := .imm s.word) (vb := s.word) rfl (o := .mul) (w := .w64) (v := vy * s.word)
                (by simp [BinOp.eval, X86.Encode.truncate64]))
              rfl (fun h => by cases h) ha.symm hc.symm
    | v bx =>
        cases mi with
        | none =>
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨be, hbe, ha, hc⟩ := h
            obtain ⟨vb, hvb, hbev⟩ := htgt bx be hbe
            exact finish be (.imm 0) vb 0 hvb rfl hbev rfl (SymExpr.norm_sound hbev) (fun _ => rfl) ha.symm hc.symm
        | some xs =>
            obtain ⟨y, s⟩ := xs
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨be, hbe, ey, hey, ha, hc⟩ := h
            obtain ⟨vb, hvb, hbev⟩ := htgt bx be hbe
            obtain ⟨vy, hvy, heyv⟩ := htgt y ey hey
            exact finish be (mkBin .mul .w64 ey (.imm s.word)) vb (vy * s.word) hvb (by simp [hvy]) hbev
              (mkBin_sound heyv (b := .imm s.word) (vb := s.word) rfl (o := .mul) (w := .w64) (v := vy * s.word)
                (by simp [BinOp.eval, X86.Encode.truncate64]))
              (SymExpr.norm_sound hbev) (fun h => by cases h) ha.symm hc.symm

theorem evalTgtAddr_snapsLt {bound : Nat} {tgtEnv : Src.NatMap SymExpr}
    (hlt : ∀ y ey, tgtEnv.get? y = some ey → ey.snapsLt bound)
    {m : Addr} {addr : SymExpr} {ca : Option ConstAddr}
    (h : evalTgtAddr tgtEnv m = some (addr, ca)) :
    addr.snapsLt bound ∧
    (∀ c, ca = some c → match c.base with | .expr e => e.snapsLt bound | _ => True) := by
  rcases m with ⟨mb, mi, disp⟩
  unfold evalTgtAddr at h
  revert h
  have finish : ∀ (be ie : SymExpr), be.snapsLt bound → ie.snapsLt bound →
      addr = (mkBin .add .w64 (mkBin .add .w64 be ie) (.imm (dispWord disp))).norm →
      ca = (if mi.isSome || !decide (-2147483648 ≤ disp ∧ disp < 2147483648) then none
            else some ⟨match mb with | none => .zero | some .ctx => .ctx | some (.v _) => .expr be.norm, disp⟩) →
      addr.snapsLt bound ∧
      (∀ c, ca = some c → match c.base with | .expr e => e.snapsLt bound | _ => True) := by
    intro be ie hblt hilt rfl hca_eq
    refine ⟨SymExpr.norm_snapsLt (mkBin_snapsLt (mkBin_snapsLt hblt hilt) trivial), ?_⟩
    intro c hc
    rw [hca_eq] at hc
    split at hc
    · cases hc
    · simp only [Option.some.injEq] at hc; subst hc
      cases mb with
      | none => trivial
      | some b => cases b with | ctx => trivial | v _ => exact SymExpr.norm_snapsLt hblt
  intro h
  cases mb with
  | none =>
      cases mi with
      | none =>
          simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          exact finish (.imm 0) (.imm 0) trivial trivial h.1.symm h.2.symm
      | some xs =>
          obtain ⟨y, s⟩ := xs
          simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨ey, hey, ha, hc⟩ := h
          exact finish (.imm 0) (mkBin .mul .w64 ey (.imm s.word)) trivial (mkBin_snapsLt (hlt y ey hey) trivial) ha.symm hc.symm
  | some b => cases b with
    | ctx =>
        cases mi with
        | none =>
            simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            exact finish .ctx (.imm 0) trivial trivial h.1.symm h.2.symm
        | some xs =>
            obtain ⟨y, s⟩ := xs
            simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨ey, hey, ha, hc⟩ := h
            exact finish .ctx (mkBin .mul .w64 ey (.imm s.word)) trivial (mkBin_snapsLt (hlt y ey hey) trivial) ha.symm hc.symm
    | v bx =>
        cases mi with
        | none =>
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨be, hbe, ha, hc⟩ := h
            exact finish be (.imm 0) (hlt bx be hbe) trivial ha.symm hc.symm
        | some xs =>
            obtain ⟨y, s⟩ := xs
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨be, hbe, ey, hey, ha, hc⟩ := h
            exact finish be (mkBin .mul .w64 ey (.imm s.word)) (hlt bx be hbe) (mkBin_snapsLt (hlt y ey hey) trivial) ha.symm hc.symm

/-! ## `MemWrite` snapshot bounds and `BlockInv.Holds` -/

def ConstAddr.snapsLt (bound : Nat) (ca : ConstAddr) : Prop :=
  match ca.base with | .expr e => e.snapsLt bound | _ => True

def MemWrite.snapsLt (bound : Nat) (wr : MemWrite) : Prop :=
  wr.addr.snapsLt bound ∧ wr.val.snapsLt bound ∧ (∀ ca, wr.caddr = some ca → ca.snapsLt bound)

theorem ConstAddr.snapsLt_mono {b1 b2 : Nat} (hle : b1 ≤ b2) {ca : ConstAddr}
    (h : ca.snapsLt b1) : ca.snapsLt b2 := by
  cases hb : ca.base with
  | zero | ctx => simp [ConstAddr.snapsLt, hb]
  | expr e => simp only [ConstAddr.snapsLt, hb] at h ⊢; exact SymExpr.snapsLt_mono hle h

theorem MemWrite.snapsLt_mono {b1 b2 : Nat} (hle : b1 ≤ b2) {wr : MemWrite}
    (h : wr.snapsLt b1) : wr.snapsLt b2 :=
  ⟨SymExpr.snapsLt_mono hle h.1, SymExpr.snapsLt_mono hle h.2.1,
   fun ca hca => ConstAddr.snapsLt_mono hle (h.2.2 ca hca)⟩

theorem MemWrite.valid_snaps_congr {ρ : Env} {ctx : Word} {snaps1 snaps2 : MemSnaps} {bound : Nat}
    (hagree : ∀ id < bound, snaps1 id = snaps2 id) {wr : MemWrite}
    (hlt : wr.snapsLt bound) (hv : wr.Valid ρ ctx snaps1) : wr.Valid ρ ctx snaps2 := by
  obtain ⟨va, vv, ha, hval, hca⟩ := hv
  refine ⟨va, vv, ?_, ?_, ?_⟩
  · rw [← SymExpr.eval_snaps_congr hagree hlt.1]; exact ha
  · rw [← SymExpr.eval_snaps_congr hagree hlt.2.1]; exact hval
  · intro ca hceq
    have hc := hca ca hceq
    have hclt := hlt.2.2 ca hceq
    cases hb : ca.base with
    | zero | ctx => simpa [ConstAddr.eval, MemBase.eval, hb] using hc
    | expr e =>
        simp only [ConstAddr.snapsLt, hb] at hclt
        simpa [ConstAddr.eval, MemBase.eval, hb, SymExpr.eval_snaps_congr hagree hclt] using hc

theorem dropShadowed_snapsLt {bound : Nat} {w : Width} {ca : Option ConstAddr} :
    ∀ {ws : List MemWrite}, (∀ wr ∈ ws, wr.snapsLt bound) →
      ∀ wr ∈ dropShadowed w ca ws, wr.snapsLt bound
  | [], _, _, h => by simp [dropShadowed] at h
  | u :: rest, hlt, wr, hmem => by
      unfold dropShadowed at hmem
      split at hmem
      · exact hlt wr (by simp [hmem])
      · split at hmem
        · simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact hlt _ (by simp)
          · exact dropShadowed_snapsLt (fun x hx => hlt x (by simp [hx])) wr hmem
        · exact hlt wr hmem

theorem readAux_suffix_snapsLt {bound : Nat} {w : Width} {e : Ext} {ca : Option ConstAddr} :
    ∀ {ws : List MemWrite}, (∀ wr ∈ ws, wr.snapsLt bound) →
      match SymMem.readAux w e ca ws with
      | .inl fe => fe.snapsLt bound
      | .inr ws' => ∀ wr ∈ ws', wr.snapsLt bound
  | [], _ => fun _ h => by cases h
  | wr :: rest, hlt => by
      unfold SymMem.readAux
      have hwr := hlt wr (by simp)
      by_cases hsame : constAddrSame w ca wr.width wr.caddr = true
      · simp only [hsame, ↓reduceIte]
        cases hfw : forwardVal w e wr.val with
        | none => exact hlt
        | some fe =>
            unfold forwardVal at hfw
            cases w with
            | w64 => simp only [Option.some.injEq] at hfw; subst hfw; exact hwr.2.1
            | w8 | w16 | w32 =>
                cases e with
                | zero =>
                    simp only [Option.some.injEq] at hfw; subst hfw
                    exact mkBin_snapsLt hwr.2.1 (b := .imm _) trivial
                | sign =>
                    cases hv : wr.val with
                    | imm k => rw [hv] at hfw; simp only [Option.some.injEq] at hfw; subst hfw; trivial
                    | _ => rw [hv] at hfw; cases hfw
      · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
        by_cases hdisj : constAddrDisjoint w ca wr.width wr.caddr = true
        · simp only [hdisj, ↓reduceIte]
          exact readAux_suffix_snapsLt (fun x hx => hlt x (by simp [hx]))
        · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]
          exact hlt

/-! ## Extended transfer-function soundness (`condFromFactsEx`, `exprEquivFactsEx`, `symAddrDisjointEx`, `memFactFromWrites`) -/

private theorem asUltPair_eval {ρ : Env} {ctx : Word} {snaps : MemSnaps} {f : PFact}
    {lo hi : SymExpr}
    (hf : f.Holds ρ ctx snaps) (hp : asUltPair f = some (lo, hi)) :
    ∃ vlo vhi, lo.eval ρ ctx snaps = some vlo ∧ hi.eval ρ ctx snaps = some vhi ∧
      vlo.toNat < vhi.toNat := by
  unfold asUltPair at hp
  split at hp
  · cases hp
  · rename_i hw
    have hw64 : f.width = .w64 := by simpa [bne] using hw
    obtain ⟨v1, v2, h1, h2, hc⟩ := hf
    rw [hw64] at hc
    cases hc' : f.cond <;> cases hr' : f.result <;> simp only [hc', hr'] at hp <;>
      try (cases hp; done)
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp only [hc', hr', Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, decide_eq_false_iff_not] at hc
    · exact ⟨v1, v2, h1, h2, UInt64.lt_iff_toNat_lt.mp hc⟩
    · exact ⟨v2, v1, h2, h1, by have := mt UInt64.le_iff_toNat_le.mpr hc; omega⟩
    · exact ⟨v2, v1, h2, h1, UInt64.lt_iff_toNat_lt.mp hc⟩
    · exact ⟨v1, v2, h1, h2, by have := mt UInt64.le_iff_toNat_le.mpr hc; omega⟩

private theorem asUlePair_eval' {ρ : Env} {ctx : Word} {snaps : MemSnaps} {f : PFact}
    {lo hi : SymExpr}
    (hf : f.Holds ρ ctx snaps) (hp : asUlePair f = some (lo, hi)) :
    ∃ vlo vhi, lo.eval ρ ctx snaps = some vlo ∧ hi.eval ρ ctx snaps = some vhi ∧
      vlo.toNat ≤ vhi.toNat := by
  unfold asUlePair at hp
  split at hp
  · cases hp
  · rename_i hw
    have hw64 : f.width = .w64 := by simpa [bne] using hw
    obtain ⟨v1, v2, h1, h2, hc⟩ := hf
    rw [hw64] at hc
    cases hc' : f.cond <;> cases hr' : f.result <;> simp only [hc', hr'] at hp <;>
      try (cases hp; done)
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp only [hc', hr', Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, decide_eq_false_iff_not] at hc
    · exact ⟨v2, v1, h2, h1, by have := mt UInt64.lt_iff_toNat_lt.mpr hc; omega⟩
    · exact ⟨v1, v2, h1, h2, UInt64.le_iff_toNat_le.mp hc⟩
    · exact ⟨v1, v2, h1, h2, by have := mt UInt64.lt_iff_toNat_lt.mpr hc; omega⟩
    · exact ⟨v2, v1, h2, h1, UInt64.le_iff_toNat_le.mp hc⟩

private theorem asUltPair_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {f : PFact}
    {lo hi : SymExpr} {vlo : Word}
    (hf : f.Holds ρ ctx snaps) (hp : asUltPair f = some (lo, hi))
    (hlo : lo.eval ρ ctx snaps = some vlo) :
    ∃ vhi, hi.eval ρ ctx snaps = some vhi ∧ vlo.toNat < vhi.toNat := by
  unfold asUltPair at hp
  split at hp
  · cases hp
  · rename_i hw
    have hw64 : f.width = .w64 := by simpa [bne] using hw
    obtain ⟨v1, v2, h1, h2, hc⟩ := hf
    rw [hw64] at hc
    cases hc' : f.cond <;> cases hr' : f.result <;> simp only [hc', hr'] at hp <;>
      try (cases hp; done)
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp only [hc', hr', Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, decide_eq_false_iff_not] at hc
    · rw [h1] at hlo; cases hlo; exact ⟨v2, h2, UInt64.lt_iff_toNat_lt.mp hc⟩
    · rw [h2] at hlo; cases hlo; exact ⟨v1, h1, by have := mt UInt64.le_iff_toNat_le.mpr hc; omega⟩
    · rw [h2] at hlo; cases hlo; exact ⟨v1, h1, UInt64.lt_iff_toNat_lt.mp hc⟩
    · rw [h1] at hlo; cases hlo; exact ⟨v2, h2, by have := mt UInt64.le_iff_toNat_le.mpr hc; omega⟩

private theorem asUlePair_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {f : PFact}
    {lo hi : SymExpr} {vlo : Word}
    (hf : f.Holds ρ ctx snaps) (hp : asUlePair f = some (lo, hi))
    (hlo : lo.eval ρ ctx snaps = some vlo) :
    ∃ vhi, hi.eval ρ ctx snaps = some vhi ∧ vlo.toNat ≤ vhi.toNat := by
  unfold asUlePair at hp
  split at hp
  · cases hp
  · rename_i hw
    have hw64 : f.width = .w64 := by simpa [bne] using hw
    obtain ⟨v1, v2, h1, h2, hc⟩ := hf
    rw [hw64] at hc
    cases hc' : f.cond <;> cases hr' : f.result <;> simp only [hc', hr'] at hp <;>
      try (cases hp; done)
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp only [hc', hr', Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, decide_eq_false_iff_not] at hc
    · rw [h2] at hlo; cases hlo; exact ⟨v1, h1, by have := mt UInt64.lt_iff_toNat_lt.mpr hc; omega⟩
    · rw [h1] at hlo; cases hlo; exact ⟨v2, h2, UInt64.le_iff_toNat_le.mp hc⟩
    · rw [h1] at hlo; cases hlo; exact ⟨v2, h2, by have := mt UInt64.lt_iff_toNat_lt.mpr hc; omega⟩
    · rw [h2] at hlo; cases hlo; exact ⟨v1, h1, UInt64.le_iff_toNat_le.mp hc⟩

private theorem asUltPair_sound_right {ρ : Env} {ctx : Word} {snaps : MemSnaps} {f : PFact}
    {lo hi : SymExpr} {vhi : Word}
    (hf : f.Holds ρ ctx snaps) (hp : asUltPair f = some (lo, hi))
    (hhi : hi.eval ρ ctx snaps = some vhi) :
    ∃ vlo, lo.eval ρ ctx snaps = some vlo ∧ vlo.toNat < vhi.toNat := by
  unfold asUltPair at hp
  split at hp
  · cases hp
  · rename_i hw
    have hw64 : f.width = .w64 := by simpa [bne] using hw
    obtain ⟨v1, v2, h1, h2, hc⟩ := hf
    rw [hw64] at hc
    cases hc' : f.cond <;> cases hr' : f.result <;> simp only [hc', hr'] at hp <;>
      try (cases hp; done)
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp only [hc', hr', Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, decide_eq_false_iff_not] at hc
    · rw [h2] at hhi; cases hhi; exact ⟨v1, h1, UInt64.lt_iff_toNat_lt.mp hc⟩
    · rw [h1] at hhi; cases hhi; exact ⟨v2, h2, by have := mt UInt64.le_iff_toNat_le.mpr hc; omega⟩
    · rw [h1] at hhi; cases hhi; exact ⟨v2, h2, UInt64.lt_iff_toNat_lt.mp hc⟩
    · rw [h2] at hhi; cases hhi; exact ⟨v1, h1, by have := mt UInt64.le_iff_toNat_le.mpr hc; omega⟩

private theorem asUlePair_sound_right {ρ : Env} {ctx : Word} {snaps : MemSnaps} {f : PFact}
    {lo hi : SymExpr} {vhi : Word}
    (hf : f.Holds ρ ctx snaps) (hp : asUlePair f = some (lo, hi))
    (hhi : hi.eval ρ ctx snaps = some vhi) :
    ∃ vlo, lo.eval ρ ctx snaps = some vlo ∧ vlo.toNat ≤ vhi.toNat := by
  unfold asUlePair at hp
  split at hp
  · cases hp
  · rename_i hw
    have hw64 : f.width = .w64 := by simpa [bne] using hw
    obtain ⟨v1, v2, h1, h2, hc⟩ := hf
    rw [hw64] at hc
    cases hc' : f.cond <;> cases hr' : f.result <;> simp only [hc', hr'] at hp <;>
      try (cases hp; done)
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp only [hc', hr', Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, decide_eq_false_iff_not] at hc
    · rw [h1] at hhi; cases hhi; exact ⟨v2, h2, by have := mt UInt64.lt_iff_toNat_lt.mpr hc; omega⟩
    · rw [h2] at hhi; cases hhi; exact ⟨v1, h1, UInt64.le_iff_toNat_le.mp hc⟩
    · rw [h2] at hhi; cases hhi; exact ⟨v1, h1, by have := mt UInt64.lt_iff_toNat_lt.mpr hc; omega⟩
    · rw [h1] at hhi; cases hhi; exact ⟨v2, h2, UInt64.le_iff_toNat_le.mp hc⟩

private theorem shr1_toNat (v : Word) : (v >>> (1 : Word)).toNat = v.toNat / 2 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem truncate_toNat_le_mask (w : Width) (v : Word) :
    (w.truncate v).toNat ≤ w.mask.toNat := by
  cases w <;>
    simpa [X86.Width.truncate, X86.Width.mask, UInt64.toNat_and] using Nat.and_le_right

private theorem narrowMask?_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {e : SymExpr} {m v : Word}
    (hn : narrowMask? e = some m) (he : e.eval ρ ctx snaps = some v) :
    v.toNat ≤ m.toNat := by
  unfold narrowMask? at hn
  cases e with
  | bin o bw a b =>
      dsimp only at hn
      split at hn
      · cases hn
        simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
        obtain ⟨va, _, vb, _, hob⟩ := he
        cases o <;> simp only [Lir.BinOp.eval, Lir.rolWord, Lir.rorWord] at hob
        · cases hob; exact truncate_toNat_le_mask bw _
        · cases hob; exact truncate_toNat_le_mask bw _
        · cases hob; exact truncate_toNat_le_mask bw _
        · cases hob; exact truncate_toNat_le_mask bw _
        · cases hob; exact truncate_toNat_le_mask bw _
        · cases hob; exact truncate_toNat_le_mask bw _
        · cases hob; exact truncate_toNat_le_mask bw _
        · cases hob; exact truncate_toNat_le_mask bw _
        · cases hob; exact truncate_toNat_le_mask bw _
        · split at hob <;> (cases hob; exact truncate_toNat_le_mask bw _)
        · split at hob <;> (cases hob; exact truncate_toNat_le_mask bw _)
        · split at hob
          · cases hob
          · cases hob
            have h1 : (bw.truncate va / bw.truncate vb).toNat ≤ (bw.truncate va).toNat := by
              rw [UInt64.toNat_div]; exact Nat.div_le_self _ _
            exact Nat.le_trans h1 (truncate_toNat_le_mask bw va)
        · split at hob
          · cases hob
          · cases hob
            have h1 : (bw.truncate va % bw.truncate vb).toNat ≤ (bw.truncate va).toNat := by
              rw [UInt64.toNat_mod]; exact Nat.mod_le _ _
            exact Nat.le_trans h1 (truncate_toNat_le_mask bw va)
      · cases hn
  | load snap bw ext addr =>
      cases ext with
      | zero =>
          dsimp only at hn
          split at hn
          · cases hn
            simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
            obtain ⟨va, _, hld⟩ := he
            exact loadWord_zero_le_mask hld
          · cases hn
      | sign => cases hn
  | _ => cases hn

private theorem splitAdd2_eval {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {e a b : SymExpr} {k v : Word}
    (hs : splitAdd2 e = some (a, b, k)) (he : e.eval ρ ctx snaps = some v) :
    ∃ va vb, a.eval ρ ctx snaps = some va ∧ b.eval ρ ctx snaps = some vb ∧ v = va + vb + k := by
  unfold splitAdd2 at hs
  cases e with
  | bin o w x y =>
      cases o <;> cases w <;> try (simp at hs; done)
      cases y with
      | imm kw =>
          cases x with
          | bin o2 w2 a' b' =>
              cases o2 <;> cases w2 <;> try (simp at hs; done)
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨rfl, rfl, rfl⟩ := hs
              simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at he
              obtain ⟨vab, ⟨va, ha, vb, hb, rfl⟩, _, rfl, rfl⟩ := he
              exact ⟨va, vb, ha, hb, rfl⟩
          | _ => simp at hs
      | _ =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl, rfl⟩ := hs
          rw [SymExpr.eval] at he
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at he
          obtain ⟨va, ha, vb, hb, rfl⟩ := he
          exact ⟨va, vb, ha, hb, by rw [UInt64.add_zero]⟩
  | _ => simp at hs

private theorem offsetNoUnderflow_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {facts : List PFact} {a b : SymExpr} {k va vb : Word}
    (hfacts : FactsHold ρ ctx snaps facts)
    (hnu : offsetNoUnderflow facts a b k = true)
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb) :
    k.toNat ≤ 4 ∨ (2 ^ 64 - k.toNat ≤ 4 ∧ 2 ^ 64 - k.toNat ≤ va.toNat + vb.toNat) := by
  unfold offsetNoUnderflow at hnu
  split at hnu
  · rename_i hk4; exact Or.inl hk4
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hnu
    obtain ⟨hneg4, hge⟩ := hnu
    refine Or.inr ⟨hneg4, ?_⟩
    rcases hge with ⟨hneg1, hpar⟩ | ⟨⟨_, _⟩, hlo⟩
    · rcases hpar with hpa | hpb
      · have hp := parityOf_sound hfacts ha; rw [hpa] at hp; simp [Parity.Holds] at hp
        have := congrArg UInt64.toNat hp; simp [UInt64.toNat_and] at this; omega
      · have hp := parityOf_sound hfacts hb; rw [hpb] at hp; simp [Parity.Holds] at hp
        have := congrArg UInt64.toNat hp; simp [UInt64.toNat_and] at this; omega
    · have hra := (rangeOf_sound hfacts ha).1
      have hrb := (rangeOf_sound hfacts hb).1
      omega

private theorem offsetAdd_lt_of_bound {k voff vx vlim : Word}
    (hnu : k.toNat ≤ 4 ∨ (2 ^ 64 - k.toNat ≤ 4 ∧ 2 ^ 64 - k.toNat ≤ voff.toNat + vx.toNat))
    (hoff58 : voff.toNat < 2 ^ 58) (hlim58 : vlim.toNat < 2 ^ 58) (hlt : vx.toNat < vlim.toNat) :
    (voff + vx + k).toNat < (voff + vlim + k).toNat := by
  have hklt := k.toNat_lt
  rcases hnu with hk4 | ⟨hneg4, hneg_ge⟩
  · have h1 : (voff + vx + k).toNat = voff.toNat + vx.toNat + k.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2 : (voff + vlim + k).toNat = voff.toNat + vlim.toNat + k.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (voff + vx + k).toNat = voff.toNat + vx.toNat - (2 ^ 64 - k.toNat) := by
      rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : voff.toNat + vx.toNat < 2 ^ 64)]
      omega
    have h2 : (voff + vlim + k).toNat = voff.toNat + vlim.toNat - (2 ^ 64 - k.toNat) := by
      rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : voff.toNat + vlim.toNat < 2 ^ 64)]
      omega
    omega

private theorem ultOffsetCore_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {facts : List PFact} {loRaw a b hi : SymExpr} {k vlo vhi : Word} {shr1 : Bool}
    (hfacts : FactsHold ρ ctx snaps facts)
    (hcore : ultOffsetCore facts loRaw a b k hi shr1 = true)
    (hlo : loRaw.eval ρ ctx snaps = some vlo)
    (hs : splitAdd2 loRaw = some (a, b, k))
    (hhi : hi.eval ρ ctx snaps = some vhi) :
    (if shr1 then vlo.toNat / 2 else vlo.toNat) < vhi.toNat := by
  obtain ⟨va, vb, ha, hb, hveq⟩ := splitAdd2_eval hs hlo
  unfold ultOffsetCore at hcore
  split at hcore
  · cases hcore
  · rename_i hpar_not
    have hpair : ∀ (off x : SymExpr) (k' voff vx : Word),
        off.eval ρ ctx snaps = some voff → x.eval ρ ctx snaps = some vx →
        vlo = voff + vx + k' →
        (offsetNoUnderflow facts off x k' &&
         condFromFacts facts .ult .w64 off (.imm (UInt64.ofNat (2 ^ 58))) == some true &&
         facts.any fun f =>
           match asUltPair f with
           | some (x', lim) =>
               x' == x &&
               condFromFacts facts .ult .w64 lim (.imm (UInt64.ofNat (2 ^ 58))) == some true &&
               let hiLim := mkAdd64 (mkAdd64 off lim) (.imm k')
               if !shr1 then
                 condFromFacts facts .ule .w64 hiLim hi == some true
               else
                 condFromFacts facts .ule .w64 (mkBin .shr .w64 hiLim (.imm 1)) hi == some true ||
                 condFromFacts facts .ule .w64 hiLim (mkAdd64 (mkBin .shl .w64 hi (.imm 1)) (.imm 1)) == some true
           | none => false) = true →
        (if shr1 then vlo.toNat / 2 else vlo.toNat) < vhi.toNat := by
      intro off x k' voff vx hoff hx hvloeq htry
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at htry
      obtain ⟨⟨hnu, hoff58⟩, f, hfMem, hfCond⟩ := htry
      have hnu' := offsetNoUnderflow_sound hfacts hnu hoff hx
      have h58_off : voff.toNat < 2 ^ 58 := by
        have hc := condFromFacts_sound hfacts hoff58 hoff rfl
        simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
        exact UInt64.lt_iff_toNat_lt.mp hc
      cases hp : asUltPair f with
      | none => rw [hp] at hfCond; cases hfCond
      | some pr =>
          rw [hp] at hfCond; rcases pr with ⟨x', lim⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hfCond
          obtain ⟨⟨rfl, hlim58⟩, hbound⟩ := hfCond
          obtain ⟨vlim, hlim, hxlt⟩ := asUltPair_sound (hfacts f hfMem) hp hx
          have h58_lim : vlim.toNat < 2 ^ 58 := by
            have hc := condFromFacts_sound hfacts hlim58 hlim rfl
            simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
            exact UInt64.lt_iff_toNat_lt.mp hc
          have hhiLim : (mkAdd64 (mkAdd64 off lim) (.imm k')).eval ρ ctx snaps = some (voff + vlim + k') :=
            mkAdd64_sound (mkAdd64_sound hoff hlim) rfl
          have hlt_nat : vlo.toNat < (voff + vlim + k').toNat := by
            rw [hvloeq]
            exact offsetAdd_lt_of_bound hnu' h58_off h58_lim hxlt
          cases shr1 with
          | false =>
              simp only [Bool.not_false, ↓reduceIte, beq_iff_eq] at hbound
              have h2 := condFromFacts_sound hfacts hbound hhiLim hhi
              simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at h2
              simp only [Bool.false_eq_true, ↓reduceIte]
              omega
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hbound
              have hpar_eq : parityOf facts loRaw = .odd := by
                cases h : parityOf facts loRaw <;> simp_all
              have hodd := parityOf_sound hfacts hlo
              rw [hpar_eq] at hodd; simp only [Parity.Holds] at hodd
              have hoddN : vlo.toNat % 2 = 1 := by
                have := congrArg UInt64.toNat hodd
                simpa [UInt64.toNat_and] using this
              simp only [↓reduceIte]
              rcases hbound with hle1 | hle2
              · have hmShr : (mkBin .shr .w64 (mkAdd64 (mkAdd64 off lim) (.imm k')) (.imm 1)).eval ρ ctx snaps =
                    some ((voff + vlim + k') >>> (1 : Word)) :=
                  mkBin_sound hhiLim (o := .shr) (w := .w64) (b := .imm 1) (vb := 1) rfl
                    (by simp only [Lir.BinOp.eval, X86.Encode.truncate64, shiftMask]; rfl)
                have h2 := condFromFacts_sound hfacts hle1 hmShr hhi
                simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le, shr1_toNat] at h2
                omega
              · have hshl : (mkBin .shl .w64 hi (.imm 1)).eval ρ ctx snaps = some (vhi <<< (1 : Word)) :=
                  mkBin_sound hhi (o := .shl) (w := .w64) (b := .imm 1) (vb := 1) rfl
                    (by simp only [Lir.BinOp.eval, X86.Encode.truncate64, shiftMask]; rfl)
                have htag : (mkAdd64 (mkBin .shl .w64 hi (.imm 1)) (.imm 1)).eval ρ ctx snaps =
                    some ((vhi <<< (1 : Word)) + 1) :=
                  mkAdd64_sound hshl rfl
                have h2 := condFromFacts_sound hfacts hle2 hhiLim htag
                simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at h2
                have hvlo_lt : vlo.toNat < 2 ^ 64 := vlo.toNat_lt_size
                by_cases h63 : vhi.toNat < 2 ^ 63
                · have htag_nat : ((vhi <<< (1 : Word)) + 1).toNat = 2 * vhi.toNat + 1 := by
                    rw [UInt64.toNat_add, toNat_shl_word (by decide : (1 : Word).toNat < 64)]
                    simp only [UInt64.toNat_one, Nat.pow_one]
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                    omega
                  rw [htag_nat] at h2
                  omega
                · omega
    have hshift : ∀ (u v w d : Word), u + v + w = u + (v + d) + (w - d) := by
      intro u v w d
      rw [UInt64.add_assoc u (v + d), UInt64.add_assoc v d (w - d), UInt64.add_comm d (w - d),
        UInt64.sub_add_cancel, ← UInt64.add_assoc]
    have hboth : ∀ (off x : SymExpr) (voff vx : Word),
        off.eval ρ ctx snaps = some voff → x.eval ρ ctx snaps = some vx →
        vlo = voff + vx + k →
        (let tryPair (off x : SymExpr) (k' : Word) : Bool :=
           offsetNoUnderflow facts off x k' &&
           condFromFacts facts .ult .w64 off (.imm (UInt64.ofNat (2 ^ 58))) == some true &&
           facts.any fun f =>
             match asUltPair f with
             | some (x', lim) =>
                 x' == x &&
                 condFromFacts facts .ult .w64 lim (.imm (UInt64.ofNat (2 ^ 58))) == some true &&
                 let hiLim := mkAdd64 (mkAdd64 off lim) (.imm k')
                 if !shr1 then
                   condFromFacts facts .ule .w64 hiLim hi == some true
                 else
                   condFromFacts facts .ule .w64 (mkBin .shr .w64 hiLim (.imm 1)) hi == some true ||
                   condFromFacts facts .ule .w64 hiLim (mkAdd64 (mkBin .shl .w64 hi (.imm 1)) (.imm 1)) == some true
             | none => false
         tryPair off x k || tryPair off (mkAdd64 x (.imm 1)) (k - 1) || tryPair off (mkAdd64 x (.imm 2)) (k - 2)) = true →
        (if shr1 then vlo.toNat / 2 else vlo.toNat) < vhi.toNat := by
      intro off x voff vx hoff hx hvloeq hb'
      rcases Bool.or_eq_true_iff.mp hb' with h01 | h2
      · rcases Bool.or_eq_true_iff.mp h01 with h0 | h1
        · exact hpair off x k voff vx hoff hx hvloeq h0
        · exact hpair off (mkAdd64 x (.imm 1)) (k - 1) voff (vx + 1) hoff (mkAdd64_sound hx rfl)
            (by rw [hvloeq, hshift voff vx k 1]) h1
      · exact hpair off (mkAdd64 x (.imm 2)) (k - 2) voff (vx + 2) hoff (mkAdd64_sound hx rfl)
          (by rw [hvloeq, hshift voff vx k 2]) h2
    rcases Bool.or_eq_true_iff.mp hcore with h1 | h2
    · exact hboth a b va vb ha hb hveq h1
    · exact hboth b a vb va hb ha (by rw [hveq, UInt64.add_comm va vb]) h2

private theorem uleSubBound_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {m hi : SymExpr} {c : Nat} {vm vhi : Word}
    (hfacts : FactsHold ρ ctx snaps facts) (hu : uleSubBound facts m hi c = true)
    (hm : m.eval ρ ctx snaps = some vm) (hhi : hi.eval ρ ctx snaps = some vhi) :
    vm.toNat + c ≤ vhi.toNat := by
  unfold uleSubBound at hu
  cases m with
  | bin o w h0 k =>
      cases o <;> cases w <;> try cases hu
      cases k with
      | imm negD =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hu
          obtain ⟨⟨⟨rfl, hcd⟩, hd16⟩, _, hdlo⟩ := hu
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hm
          obtain ⟨vh, hvh, _, rfl, rfl⟩ := hm
          rw [hhi] at hvh; cases hvh
          have hrh := (rangeOf_sound hfacts hhi).1
          have hneg : negD.toNat < 2 ^ 64 := negD.toNat_lt
          have hvhlt : vhi.toNat < 2 ^ 64 := vhi.toNat_lt
          have hvm : (vhi + negD).toNat = vhi.toNat - (2 ^ 64 - negD.toNat) := by
            rw [UInt64.toNat_add]; omega
          omega
      | _ => cases hu
  | _ => cases hu

private theorem uleShl1_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {m hi : SymExpr} {vm vhi : Word}
    (hu : uleShl1 m hi = true)
    (hm : m.eval ρ ctx snaps = some vm) (hhi : hi.eval ρ ctx snaps = some vhi) :
    vm.toNat ≤ vhi.toNat := by
  unfold uleShl1 at hu
  split at hu
  · rename_i h0
    have heq : h0 = hi := beq_iff_eq.mp hu; subst heq
    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64, Lir.shiftMask, hhi] at hm
    obtain ⟨w1, ⟨w0, ⟨_, rfl, _, rfl, rfl⟩, _, rfl, rfl⟩, _, rfl, rfl⟩ := hm
    have hsh1 : (vhi <<< (1 : Word)).toNat = (vhi.toNat * 2) % 2 ^ 64 := by
      simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hadd : (vhi <<< (1 : Word) + (1 : Word)).toNat = ((vhi.toNat * 2) % 2 ^ 64 + 1) % 2 ^ 64 := by
      rw [UInt64.toNat_add, hsh1]; rfl
    have hshr : ((vhi <<< (1 : Word) + (1 : Word)) >>> (1 : Word)).toNat =
        ((vhi.toNat * 2) % 2 ^ 64 + 1) % 2 ^ 64 / 2 := by
      rw [UInt64.toNat_shiftRight, hadd]; simp [Nat.shiftRight_eq_div_pow]
    have h1 : (1 : Word) &&& (63 : Word) = (1 : Word) := by decide
    rw [h1, hshr]
    have hlt := vhi.toNat_lt
    omega
  · rename_i h0
    have heq : h0 = hi := beq_iff_eq.mp hu; subst heq
    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64, Lir.shiftMask, hhi] at hm
    obtain ⟨w0, ⟨_, rfl, _, rfl, rfl⟩, _, rfl, rfl⟩ := hm
    have hsh1 : (vhi <<< (1 : Word)).toNat = (vhi.toNat * 2) % 2 ^ 64 := by
      simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hshr : ((vhi <<< (1 : Word)) >>> (1 : Word)).toNat =
        (vhi.toNat * 2) % 2 ^ 64 / 2 := by
      rw [UInt64.toNat_shiftRight, hsh1]; simp [Nat.shiftRight_eq_div_pow]
    have h1 : (1 : Word) &&& (63 : Word) = (1 : Word) := by decide
    rw [h1, hshr]
    have hlt := vhi.toNat_lt
    omega
  · rename_i h0 _
    have heq : h0 = hi := beq_iff_eq.mp hu; subst heq
    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64, hhi] at hm
    obtain ⟨_, rfl, vm2, _, rfl⟩ := hm
    rw [UInt64.toNat_and]
    exact Nat.and_le_left
  · cases hu

private theorem ultTrans_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {lo hi : SymExpr} {vlo vhi : Word}
    (hfacts : FactsHold ρ ctx snaps facts) (ht : ultTrans facts lo hi = true)
    (hlo : lo.eval ρ ctx snaps = some vlo) (hhi : hi.eval ρ ctx snaps = some vhi) :
    vlo.toNat < vhi.toNat := by
  unfold ultTrans at ht
  rcases Bool.or_eq_true_iff.mp ht with ht1 | hsh
  rcases Bool.or_eq_true_iff.mp ht1 with ht0 | hoff
  rcases Bool.or_eq_true_iff.mp ht0 with hnar | hraw
  · cases hnm : narrowMask? lo with
    | none => rw [hnm] at hnar; cases hnar
    | some m =>
        rw [hnm] at hnar
        have hle := narrowMask?_sound hnm hlo
        have hlt := condFromFacts_sound hfacts (beq_iff_eq.mp hnar) rfl hhi
        simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hlt
        omega
  · rw [List.any_eq_true] at hraw
    obtain ⟨f, hfMem, hfCond⟩ := hraw
    have hfH := hfacts f hfMem
    cases hp : asUltPair f with
    | some p =>
        rw [hp] at hfCond; rcases p with ⟨x, m⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hfCond
        rcases hfCond with (⟨rfl, (hle | hsub) | hsh1⟩ | ⟨rfl, hle⟩) | haddUlt
        · obtain ⟨vm, hm, h1⟩ := asUltPair_sound hfH hp hlo
          have h2 := condFromFacts_sound hfacts hle hm hhi
          simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at h2
          omega
        · obtain ⟨vm, hm, h1⟩ := asUltPair_sound hfH hp hlo
          have h2 := uleSubBound_sound hfacts hsub hm hhi
          omega
        · obtain ⟨vm, hm, h1⟩ := asUltPair_sound hfH hp hlo
          have h2 := uleShl1_sound hsh1 hm hhi
          omega
        · obtain ⟨vx, hx, h2⟩ := asUltPair_sound_right hfH hp hhi
          have h1 := condFromFacts_sound hfacts hle hlo hx
          simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at h1
          omega
        · split at haddUlt
          · rename_i a b
            obtain ⟨vsum, vm, hsum, hm, hlt_sum⟩ := asUltPair_eval hfH hp
            simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hsum
            obtain ⟨va, ha, vb, hb, rfl⟩ := hsum
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at haddUlt
            obtain ⟨⟨heq_ab, hm_hi⟩, hnowrap⟩ := haddUlt
            have hm_le : vm.toNat ≤ vhi.toNat := by
              rcases hm_hi with rfl | hle
              · rw [hhi] at hm; cases hm; exact Nat.le_refl _
              · have hc := condFromFacts_sound hfacts hle hm hhi
                simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hc
                exact hc
            have hlo_le_sum : vlo.toNat ≤ (va + vb).toNat := by
              rcases hnowrap with hge | ⟨ha58, hb58⟩
              · have hsum' : (SymExpr.bin .add .w64 a b).eval ρ ctx snaps = some (va + vb) := by
                  simp [SymExpr.eval, ha, hb, Lir.BinOp.eval, X86.Encode.truncate64]
                have hc := condFromFacts_sound hfacts hge hsum' hlo
                simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hc
                exact hc
              · have hc1 := condFromFacts_sound hfacts ha58 ha rfl
                have hc2 := condFromFacts_sound hfacts hb58 hb rfl
                simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hc1 hc2
                have h58 : (UInt64.ofNat (2 ^ 58)).toNat = 2 ^ 58 := by decide
                have hadd_nat : (va + vb).toNat = va.toNat + vb.toNat := by
                  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                rcases heq_ab with rfl | rfl
                · rw [hlo] at ha; cases ha; omega
                · rw [hlo] at hb; cases hb; omega
            omega
          · cases haddUlt
    | none =>
        rw [hp] at hfCond
        cases hp2 : asUlePair f with
        | none => rw [hp2] at hfCond; cases hfCond
        | some p =>
            rw [hp2] at hfCond; rcases p with ⟨x, m⟩
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hfCond
            rcases hfCond with (⟨rfl, hlt⟩ | ⟨rfl, hlt⟩) | haddUle
            · obtain ⟨vm, hm, h1⟩ := asUlePair_sound hfH hp2 hlo
              have h2 := condFromFacts_sound hfacts hlt hm hhi
              simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h2
              omega
            · obtain ⟨vx, hx, h2⟩ := asUlePair_sound_right hfH hp2 hhi
              have h1 := condFromFacts_sound hfacts hlt hlo hx
              simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h1
              omega
            · split at haddUle
              · rename_i a b
                obtain ⟨vsum, vm, hsum, hm, hle_sum⟩ := asUlePair_eval' hfH hp2
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hsum
                obtain ⟨va, ha, vb, hb, rfl⟩ := hsum
                have hsum' : (SymExpr.bin .add .w64 a b).eval ρ ctx snaps = some (va + vb) := by
                  simp [SymExpr.eval, ha, hb, Lir.BinOp.eval, X86.Encode.truncate64]
                have hcheck : ∀ {other : SymExpr} {vother : Word},
                    other.eval ρ ctx snaps = some vother →
                    vlo + vother = va + vb →
                    (vlo = va ∨ vlo = vb) →
                    ((m == hi || condFromFacts facts .ule .w64 m hi == some true) &&
                     (condFromFacts facts .ugt .w64 other (.imm 0) == some true ||
                      match other with | .imm k => k != 0 | _ => false) &&
                     (condFromFacts facts .uge .w64 (.bin .add .w64 a b) lo == some true ||
                      (condFromFacts facts .ult .w64 a (.imm (UInt64.ofNat (2 ^ 58))) == some true &&
                       condFromFacts facts .ult .w64 b (.imm (UInt64.ofNat (2 ^ 58))) == some true))) = true →
                    vlo.toNat < vhi.toNat := by
                  intro other vother hother hpeq hlo_in hc
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
                  obtain ⟨⟨hm_hi, hpos⟩, hnowrap⟩ := hc
                  have hm_le : vm.toNat ≤ vhi.toNat := by
                    rcases hm_hi with rfl | hle
                    · rw [hhi] at hm; cases hm; exact Nat.le_refl _
                    · have hle' := condFromFacts_sound hfacts hle hm hhi
                      simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hle'
                      exact hle'
                  have hother_pos : 0 < vother.toNat := by
                    rcases hpos with hgt | himm
                    · have hgt' := condFromFacts_sound hfacts hgt hother rfl
                      simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hgt'
                      exact hgt'
                    · split at himm
                      · rename_i k
                        simp only [SymExpr.eval, Option.some.injEq] at hother
                        subst hother
                        have hne : k ≠ 0 := by simpa using himm
                        have : k.toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp hz)
                        omega
                      · cases himm
                  have hle_hi : (vlo + vother).toNat ≤ vhi.toNat := by rw [hpeq]; omega
                  rcases hnowrap with hge | ⟨ha58, hb58⟩
                  · have hge' := condFromFacts_sound hfacts hge hsum' hlo
                    simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hge'
                    rw [← hpeq] at hge'
                    exact ultAddBound_word hother_pos hge' hle_hi
                  · have hc1 := condFromFacts_sound hfacts ha58 ha rfl
                    have hc2 := condFromFacts_sound hfacts hb58 hb rfl
                    simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hc1 hc2
                    have h58 : (UInt64.ofNat (2 ^ 58)).toNat = 2 ^ 58 := by decide
                    have hsum_nat : (va + vb).toNat = va.toNat + vb.toNat := by
                      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                    have hlo_ge : vlo.toNat ≤ (vlo + vother).toNat := by
                      rw [hpeq, hsum_nat]
                      rcases hlo_in with rfl | rfl <;> omega
                    exact ultAddBound_word hother_pos hlo_ge hle_hi
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at haddUle
                rcases haddUle with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
                · rw [hlo] at ha; cases ha
                  exact hcheck hb rfl (Or.inl rfl) (by
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
                    exact hc)
                · rw [hlo] at hb; cases hb
                  exact hcheck ha (UInt64.add_comm _ _) (Or.inr rfl) (by
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
                    exact hc)
              · cases haddUle
  · cases hsp : splitAdd2 lo with
    | none => rw [hsp] at hoff; cases hoff
    | some t =>
        rcases t with ⟨a, b, k⟩
        rw [hsp] at hoff
        have h := ultOffsetCore_sound hfacts hoff hlo hsp hhi
        simpa using h
  · cases lo with
    | imm a =>
        simp only [SymExpr.eval, Option.some.injEq] at hlo; subst hlo
        simp only [List.any_eq_true] at hsh
        obtain ⟨f, hfMem, hfCond⟩ := hsh
        have hfH := hfacts f hfMem
        cases hp : asUltPair f with
        | none => rw [hp] at hfCond; cases hfCond
        | some p =>
            rw [hp] at hfCond; rcases p with ⟨xb, m⟩
            cases xb with
            | imm b =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hfCond
                obtain ⟨⟨hble, _⟩, hsub⟩ := hfCond
                obtain ⟨vm, hm, hltm⟩ := asUltPair_sound hfH hp rfl
                have hsb := uleSubBound_sound hfacts hsub hm hhi
                omega
            | _ => simp at hfCond
    | bin o w x k =>
        cases o <;> cases w <;> try (simp at hsh; done)
        · -- `.add .w64 x (.imm kw)` via small subtraction `x - neg < x ≤ hi` or `prev = x + (kw - 2) < m`
          cases k with
          | imm kw =>
              dsimp only at hsh
              rcases Bool.or_eq_true_iff.mp hsh with hsubAdd | hsh
              · rcases Bool.or_eq_true_iff.mp hsubAdd with hsubPair | hadd
                · rcases Bool.or_eq_true_iff.mp hsubPair with hsub | hsubFact
                  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsub
                    obtain ⟨⟨⟨hneg1, hneg4⟩, ⟨_, hlo_ge⟩⟩, hxhi⟩ := hsub
                    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                      Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hlo
                    obtain ⟨vx, hvx, _, rfl, rfl⟩ := hlo
                    have hrx := (rangeOf_sound hfacts hvx).1
                    have hc := condFromFacts_sound hfacts hxhi hvx hhi
                    simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hc
                    have hkwlt := kw.toNat_lt
                    have hvxlt := vx.toNat_lt
                    have hv_nat : (vx + kw).toNat = vx.toNat - (2 ^ 64 - kw.toNat) := by
                      rw [UInt64.toNat_add]; omega
                    omega
                  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsubFact
                    obtain ⟨⟨⟨hneg1, hneg31⟩, hxge⟩, hxhi⟩ := hsubFact
                    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                      Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hlo
                    obtain ⟨vx, hvx, _, rfl, rfl⟩ := hlo
                    have hge := condFromFacts_sound hfacts hxge hvx rfl
                    have hc := condFromFacts_sound hfacts hxhi hvx hhi
                    simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hge hc
                    have hkwlt := kw.toNat_lt
                    have hvxlt := vx.toNat_lt
                    have hnegn : (UInt64.ofNat (2 ^ 64 - kw.toNat)).toNat = 2 ^ 64 - kw.toNat := by
                      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                    rw [hnegn] at hge
                    have hv_nat : (vx + kw).toNat = vx.toNat - (2 ^ 64 - kw.toNat) := by
                      rw [UInt64.toNat_add]; omega
                    omega
                · simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hadd
                  obtain ⟨hkw8, f, hfMem, hfCond⟩ := hadd
                  have hfH := hfacts f hfMem
                  simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                    Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hlo
                  obtain ⟨vx, hvx, _, rfl, rfl⟩ := hlo
                  cases hp : asUltPair f with
                  | none => rw [hp] at hfCond; cases hfCond
                  | some p =>
                      rw [hp] at hfCond; rcases p with ⟨x', m⟩
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hfCond
                      obtain ⟨rfl, hsb | ⟨hm58, hmkw⟩⟩ := hfCond
                      · obtain ⟨vm, hm, hltm⟩ := asUltPair_sound hfH hp hvx
                        have hsub := uleSubBound_sound hfacts hsb hm hhi
                        have hvhi_lt := vhi.toNat_lt
                        have hv_nat : (vx + kw).toNat = vx.toNat + kw.toNat := by
                          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                        omega
                      · obtain ⟨vm, hm, hltm⟩ := asUltPair_sound hfH hp hvx
                        have h58 := condFromFacts_sound hfacts hm58 hm rfl
                        simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h58
                        have h58n : vm.toNat < 2 ^ 58 := by
                          have : (UInt64.ofNat (2 ^ 58)).toNat = 2 ^ 58 := by decide
                          omega
                        have hmkwE : (mkAdd64 m (.imm kw)).eval ρ ctx snaps = some (vm + kw) :=
                          mkAdd64_sound hm rfl
                        have hle := condFromFacts_sound hfacts hmkw hmkwE hhi
                        simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hle
                        have hvm_nat : (vm + kw).toNat = vm.toNat + kw.toNat := by
                          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                        have hvx_nat : (vx + kw).toNat = vx.toNat + kw.toNat := by
                          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                        omega
              · simp only [List.any_eq_true] at hsh
                obtain ⟨f, hfMem, hfCond⟩ := hsh
                have hfH := hfacts f hfMem
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hlo
                obtain ⟨vx, hx, _, rfl, rfl⟩ := hlo
                cases hp : asUltPair f with
                | none => rw [hp] at hfCond; cases hfCond
                | some p =>
                    rw [hp] at hfCond; rcases p with ⟨x', m⟩
                    simp only [Bool.and_eq_true, beq_iff_eq] at hfCond
                    obtain ⟨⟨rfl, hm58⟩, hm1hi⟩ := hfCond
                    have hprev : (mkAdd64 x (.imm (kw - 2))).eval ρ ctx snaps = some (vx + (kw - 2)) :=
                      mkAdd64_sound hx rfl
                    obtain ⟨vm, hm, hltm⟩ := asUltPair_sound hfH hp hprev
                    have h58 := condFromFacts_sound hfacts hm58 hm rfl
                    simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h58
                    have hm1 : (mkAdd64 m (.imm 1)).eval ρ ctx snaps = some (vm + 1) :=
                      mkAdd64_sound hm rfl
                    have hhi' := condFromFacts_sound hfacts hm1hi hm1 hhi
                    simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hhi'
                    have h58n : vm.toNat < 2 ^ 58 := by
                      have : (UInt64.ofNat (2 ^ 58)).toNat = 2 ^ 58 := by decide
                      omega
                    have hvm1 : (vm + 1).toNat = vm.toNat + 1 := by
                      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
                    have hkw : vx + kw = (vx + (kw - 2)) + 2 := by
                      rw [UInt64.add_assoc, UInt64.sub_add_cancel]
                    rw [hkw]
                    have hvx2 : ((vx + (kw - 2)) + 2).toNat = (vx + (kw - 2)).toNat + 2 := by
                      rw [UInt64.toNat_add, show (2 : Word).toNat = 2 by decide, Nat.mod_eq_of_lt (by omega)]
                    omega
          | _ => simp at hsh
        · -- `.sub .w64 x k` (`ultSubBound`)
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hlo
          obtain ⟨vx, hx, vk, hk, rfl⟩ := hlo
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsh
          obtain ⟨hba, hlt_or_le⟩ := hsh
          have hba' := condFromFacts_sound hfacts hba hk hx
          simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hba'
          rcases hlt_or_le with hlt | ⟨hpos, hle⟩
          · have hlt' := condFromFacts_sound hfacts hlt hx hhi
            simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hlt'
            exact ultSubBound_lt_word hba' hlt'
          · have hle' := condFromFacts_sound hfacts hle hx hhi
            simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hle'
            have hk_pos : 0 < vk.toNat := by
              rcases hpos with hgt | himm
              · have hgt' := condFromFacts_sound hfacts hgt hk rfl
                simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hgt'
                exact hgt'
              · split at himm
                · rename_i kv
                  simp only [SymExpr.eval, Option.some.injEq] at hk
                  subst hk
                  have hne : kv ≠ 0 := by simpa using himm
                  have : kv.toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp hz)
                  omega
                · cases himm
            exact ultSubBound_word hk_pos hba' hle'
        · -- `.and .w64 x k` (`and_ult_trans`)
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hlo
          obtain ⟨vx, hx, vk, hk, rfl⟩ := hlo
          simp only [Bool.or_eq_true, beq_iff_eq] at hsh
          rcases hsh with hmhi | hxhi
          · have hc := condFromFacts_sound hfacts hmhi hk hhi
            simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hc
            exact and_ult_trans_right hc
          · have hc := condFromFacts_sound hfacts hxhi hx hhi
            simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hc
            exact and_ult_trans_left hc
        · -- `.shr .w64 x (.imm 1)`
          cases k with
        | imm kw =>
            by_cases hk1 : kw = 1
            · subst hk1
              simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64, shiftMask] at hlo
              obtain ⟨vx, hx, _, rfl, rfl⟩ := hlo
              have hvlo : (vx >>> ((1 : Word) &&& 63)).toNat = vx.toNat / 2 := by
                change (vx >>> (1 : Word)).toNat = vx.toNat / 2; exact shr1_toNat vx
              rw [hvlo]
              dsimp only at hsh
              rcases Bool.or_eq_true_iff.mp hsh with handOff | hsh
              · rcases Bool.or_eq_true_iff.mp handOff with handShr | hoff
                · split at handShr
                  · rename_i a m
                    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                      Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hx
                    obtain ⟨va, ha, vm, hm, rfl⟩ := hx
                    simp only [Bool.or_eq_true, beq_iff_eq] at handShr
                    rcases handShr with hmhi | hahi
                    · have hmShr : (mkBin .shr .w64 m (.imm 1)).eval ρ ctx snaps = some (vm >>> (1 : Word)) :=
                        mkBin_sound hm (o := .shr) (w := .w64) (b := .imm 1) (vb := 1) rfl
                          (by simp only [Lir.BinOp.eval, X86.Encode.truncate64, shiftMask]; rfl)
                      have hc := condFromFacts_sound hfacts hmhi hmShr hhi
                      simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hc
                      have h := and_shr1_ult_trans_right (a := va) hc
                      simpa [shr1_toNat, Nat.shiftRight_eq_div_pow] using h
                    · have haShr : (mkBin .shr .w64 a (.imm 1)).eval ρ ctx snaps = some (va >>> (1 : Word)) :=
                        mkBin_sound ha (o := .shr) (w := .w64) (b := .imm 1) (vb := 1) rfl
                          (by simp only [Lir.BinOp.eval, X86.Encode.truncate64, shiftMask]; rfl)
                      have hc := condFromFacts_sound hfacts hahi haShr hhi
                      simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hc
                      have h := and_shr1_ult_trans_left (b := vm) hc
                      simpa [shr1_toNat, Nat.shiftRight_eq_div_pow] using h
                  · cases handShr
                · cases hsp : splitAdd2 x with
                  | none => rw [hsp] at hoff; cases hoff
                  | some t =>
                      rcases t with ⟨a, b, k'⟩
                      rw [hsp] at hoff
                      have h := ultOffsetCore_sound hfacts hoff hx hsp hhi
                      simpa using h
              · simp only [List.any_eq_true] at hsh
                obtain ⟨f, hfMem, hfCond⟩ := hsh
                have hfH := hfacts f hfMem
                cases hp : asUltPair f with
                | some p =>
                    rw [hp] at hfCond; rcases p with ⟨x', m⟩
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hfCond
                    obtain ⟨⟨rfl, hpar⟩, hle⟩ := hfCond
                    obtain ⟨vm, hm, hlt⟩ := asUltPair_sound hfH hp hx
                    have hpar_cases : vx.toNat % 2 = 1 ∨ vm.toNat % 2 = 0 := by
                      rcases hpar with hpx | hpm
                      · left
                        have hodd := parityOf_sound hfacts hx
                        rw [hpx] at hodd
                        simp [Parity.Holds] at hodd
                        have := congrArg UInt64.toNat hodd
                        simpa [UInt64.toNat_and] using this
                      · right
                        have heven := parityOf_sound hfacts hm
                        rw [hpm] at heven
                        simp [Parity.Holds] at heven
                        have := congrArg UInt64.toNat heven
                        simpa [UInt64.toNat_and] using this
                    rcases hle with hle1 | hle2
                    · have hmShr : (mkBin .shr .w64 m (.imm 1)).eval ρ ctx snaps = some (vm >>> (1 : Word)) :=
                        mkBin_sound hm (o := .shr) (w := .w64) (b := .imm 1) (vb := 1) rfl
                          (by simp only [Lir.BinOp.eval, X86.Encode.truncate64, shiftMask]; rfl)
                      have h2 := condFromFacts_sound hfacts hle1 hmShr hhi
                      simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le, shr1_toNat] at h2
                      rcases hpar_cases with hodd | heven <;> omega
                    · have hshl : (mkBin .shl .w64 hi (.imm 1)).eval ρ ctx snaps = some (vhi <<< (1 : Word)) :=
                        mkBin_sound hhi (o := .shl) (w := .w64) (b := .imm 1) (vb := 1) rfl
                          (by simp only [Lir.BinOp.eval, X86.Encode.truncate64, shiftMask]; rfl)
                      have htag : (mkAdd64 (mkBin .shl .w64 hi (.imm 1)) (.imm 1)).eval ρ ctx snaps = some ((vhi <<< (1 : Word)) + 1) :=
                        mkAdd64_sound hshl rfl
                      have h2 := condFromFacts_sound hfacts hle2 hm htag
                      simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at h2
                      have hvx_lt : vx.toNat < 2 ^ 64 := vx.toNat_lt_size
                      by_cases h63 : vhi.toNat < 2 ^ 63
                      · have htag_nat : ((vhi <<< (1 : Word)) + 1).toNat = 2 * vhi.toNat + 1 := by
                          rw [UInt64.toNat_add, toNat_shl_word (by decide : (1 : Word).toNat < 64)]
                          simp only [UInt64.toNat_one, Nat.pow_one]
                          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                          omega
                        rw [htag_nat] at h2
                        rcases hpar_cases with hodd | heven <;> omega
                      · omega
                | none =>
                    rw [hp] at hfCond
                    cases hp2 : asUlePair f with
                    | none => rw [hp2] at hfCond; cases hfCond
                    | some p =>
                        rw [hp2] at hfCond; rcases p with ⟨x', m⟩
                        simp only [Bool.and_eq_true, beq_iff_eq] at hfCond
                        obtain ⟨rfl, hlt⟩ := hfCond
                        obtain ⟨vm, hm, hle⟩ := asUlePair_sound hfH hp2 hx
                        have hmShr : (mkBin .shr .w64 m (.imm 1)).eval ρ ctx snaps = some (vm >>> (1 : Word)) :=
                          mkBin_sound hm (o := .shr) (w := .w64) (b := .imm 1) (vb := 1) rfl
                            (by simp only [Lir.BinOp.eval, X86.Encode.truncate64, shiftMask]; rfl)
                        have h2 := condFromFacts_sound hfacts hlt hmShr hhi
                        simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, shr1_toNat] at h2
                        omega
            · simp [hk1] at hsh
        | _ => simp at hsh
    | _ => simp at hsh

private theorem narrowBinLe_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {e : SymExpr} {k v : Word}
    (hn : narrowBinLe e k = true) (he : e.eval ρ ctx snaps = some v) :
    v.toNat ≤ k.toNat := by
  unfold narrowBinLe at hn
  cases hnm : narrowMask? e with
  | none => rw [hnm] at hn; cases hn
  | some m =>
      rw [hnm] at hn
      have hle := narrowMask?_sound hnm he
      have hmk := of_decide_eq_true hn
      omega

private theorem ultTransFacts_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {lo hi : SymExpr} {vlo vhi : Word}
    (hfacts : FactsHold ρ ctx snaps facts) (ht : ultTransFacts facts lo hi = true)
    (hlo : lo.eval ρ ctx snaps = some vlo) (hhi : hi.eval ρ ctx snaps = some vhi) :
    vlo.toNat < vhi.toNat := by
  unfold ultTransFacts at ht
  rw [Bool.or_eq_true] at ht
  rcases ht with h1 | h2
  · exact ultTrans_sound hfacts h1 hlo hhi
  · simp only [Bool.and_eq_true] at h2
    exact ultTrans_sound hfacts h2.2.2
      (SymExpr.normFacts_sound hfacts hlo) (SymExpr.normFacts_sound hfacts hhi)

private theorem condFromFactsExCore_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {c : Cond} {w : Width} {a b : SymExpr} {va vb : Word} {r : Bool}
    (hfacts : FactsHold ρ ctx snaps facts)
    (hcf : condFromFactsExCore facts c w a b = some r)
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb) :
    c.holds w va vb = r := by
  unfold condFromFactsExCore at hcf
  cases h0 : condFromFacts facts c w a b with
  | some r0 =>
      rw [h0] at hcf; cases hcf
      exact condFromFacts_sound hfacts h0 ha hb
  | none =>
      rw [h0] at hcf
      by_cases hw : w = .w64
      · subst hw
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcf
        have ha' := SymExpr.norm_sound ha
        have hb' := SymExpr.norm_sound hb
        cases c with
        | ule =>
            cases hb_eq : b.norm with
            | imm k =>
                rw [hb_eq] at hcf hb'
                simp only [SymExpr.eval, Option.some.injEq] at hb'; subst hb'
                by_cases hn1 : narrowBinLe a.norm k = true
                · simp only [hn1, ↓reduceIte, Option.some.injEq] at hcf; subst hcf
                  have hle := narrowBinLe_sound hn1 ha'
                  simp only [Cond.holds, X86.Encode.truncate64, UInt64.le_iff_toNat_le, hle, decide_true]
                · simp only [hn1, Bool.false_eq_true, ↓reduceIte] at hcf
                  by_cases hn2 : (!facts.isEmpty && narrowBinLe (a.norm.normFacts facts) k) = true
                  · simp only [hn2, ↓reduceIte, Option.some.injEq] at hcf; subst hcf
                    rw [Bool.and_eq_true] at hn2
                    have hle := narrowBinLe_sound hn2.2 (SymExpr.normFacts_sound hfacts ha')
                    simp only [Cond.holds, X86.Encode.truncate64, UInt64.le_iff_toNat_le, hle, decide_true]
                  · simp only [hn2, Bool.false_eq_true, ↓reduceIte] at hcf
                    by_cases hu : ultTransFacts facts (.imm k) a.norm = true
                    · simp only [hu, ↓reduceIte, Option.some.injEq] at hcf; subst hcf
                      have hlt := ultTransFacts_sound hfacts hu rfl ha'
                      simp only [Cond.holds, X86.Encode.truncate64, UInt64.le_iff_toNat_le, decide_eq_false_iff_not]
                      omega
                    · simp [hu] at hcf
            | _ =>
                rw [hb_eq] at hcf
                by_cases hodd : (a.norm == .imm 1 && parityOf facts b.norm == .odd) = true
                · rw [hb_eq] at hodd; simp only [hodd, ↓reduceIte, Option.some.injEq] at hcf; subst hcf
                  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hodd
                  rw [hodd.1] at ha'; simp only [SymExpr.eval, Option.some.injEq] at ha'; subst ha'
                  rw [← hb_eq] at hodd
                  have hp := parityOf_sound hfacts hb'
                  rw [hodd.2] at hp; simp only [Parity.Holds] at hp
                  have hge : 1 ≤ vb.toNat := by
                    have h1 : (vb &&& 1).toNat = 1 := by rw [hp]; rfl
                    rw [UInt64.toNat_and] at h1
                    have : vb.toNat % 2 = 1 := by
                      simpa [Nat.and_one_is_mod] using h1
                    omega
                  simp only [Cond.holds, X86.Encode.truncate64, UInt64.le_iff_toNat_le, decide_eq_true_eq]
                  exact hge
                · rw [hb_eq] at hodd; simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hcf
                  by_cases hu : ultTransFacts facts b.norm a.norm = true
                  · rw [hb_eq] at hu; simp only [hu, ↓reduceIte, Option.some.injEq] at hcf; subst hcf
                    rw [← hb_eq] at hu
                    have hlt := ultTransFacts_sound hfacts hu hb' ha'
                    simp only [Cond.holds, X86.Encode.truncate64, UInt64.le_iff_toNat_le, decide_eq_false_iff_not]
                    omega
                  · rw [hb_eq] at hu; simp [hu] at hcf
        | ult =>
            dsimp only at hcf
            by_cases hodd : (b.norm == .imm 1 && parityOf facts a.norm == .odd) = true
            · simp only [hodd, ↓reduceIte, Option.some.injEq] at hcf; subst hcf
              rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hodd
              rw [hodd.1] at hb'; simp only [SymExpr.eval, Option.some.injEq] at hb'; subst hb'
              have hp := parityOf_sound hfacts ha'
              rw [hodd.2] at hp; simp only [Parity.Holds] at hp
              have hge : 1 ≤ va.toNat := by
                have h1 : (va &&& 1).toNat = 1 := by rw [hp]; rfl
                rw [UInt64.toNat_and] at h1
                have : va.toNat % 2 = 1 := by simpa [Nat.and_one_is_mod] using h1
                omega
              simp only [Cond.holds, X86.Encode.truncate64, UInt64.lt_iff_toNat_lt, decide_eq_false_iff_not, UInt64.toNat_one]
              omega
            · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hcf
              by_cases hu : ultTransFacts facts a.norm b.norm = true
              · simp only [hu, ↓reduceIte, Option.some.injEq] at hcf; subst hcf
                have hlt := ultTransFacts_sound hfacts hu ha' hb'
                simp only [Cond.holds, X86.Encode.truncate64, UInt64.lt_iff_toNat_lt, hlt, decide_true]
              · simp [hu] at hcf
        | uge =>
            dsimp only at hcf
            by_cases hodd : (b.norm == .imm 1 && parityOf facts a.norm == .odd) = true
            · simp only [hodd, ↓reduceIte, Option.some.injEq] at hcf; subst hcf
              rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hodd
              rw [hodd.1] at hb'; simp only [SymExpr.eval, Option.some.injEq] at hb'; subst hb'
              have hp := parityOf_sound hfacts ha'
              rw [hodd.2] at hp; simp only [Parity.Holds] at hp
              have hge : 1 ≤ va.toNat := by
                have h1 : (va &&& 1).toNat = 1 := by rw [hp]; rfl
                rw [UInt64.toNat_and] at h1
                have : va.toNat % 2 = 1 := by simpa [Nat.and_one_is_mod] using h1
                omega
              simp only [Cond.holds, X86.Encode.truncate64, UInt64.le_iff_toNat_le, decide_eq_true_eq]
              exact hge
            · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hcf
              by_cases hu : ultTransFacts facts a.norm b.norm = true
              · simp only [hu, ↓reduceIte, Option.some.injEq] at hcf; subst hcf
                have hlt := ultTransFacts_sound hfacts hu ha' hb'
                simp only [Cond.holds, X86.Encode.truncate64, UInt64.le_iff_toNat_le, decide_eq_false_iff_not]
                omega
              · simp [hu] at hcf
        | ugt =>
            dsimp only at hcf
            by_cases hodd : (a.norm == .imm 1 && parityOf facts b.norm == .odd) = true
            · simp only [hodd, ↓reduceIte, Option.some.injEq] at hcf; subst hcf
              rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hodd
              rw [hodd.1] at ha'; simp only [SymExpr.eval, Option.some.injEq] at ha'; subst ha'
              have hp := parityOf_sound hfacts hb'
              rw [hodd.2] at hp; simp only [Parity.Holds] at hp
              have hge : 1 ≤ vb.toNat := by
                have h1 : (vb &&& 1).toNat = 1 := by rw [hp]; rfl
                rw [UInt64.toNat_and] at h1
                have : vb.toNat % 2 = 1 := by simpa [Nat.and_one_is_mod] using h1
                omega
              simp only [Cond.holds, X86.Encode.truncate64, UInt64.lt_iff_toNat_lt, decide_eq_false_iff_not, UInt64.toNat_one]
              omega
            · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hcf
              by_cases hu : ultTransFacts facts b.norm a.norm = true
              · simp only [hu, ↓reduceIte, Option.some.injEq] at hcf; subst hcf
                have hlt := ultTransFacts_sound hfacts hu hb' ha'
                simp only [Cond.holds, X86.Encode.truncate64, UInt64.lt_iff_toNat_lt, hlt, decide_true]
              · simp [hu] at hcf
        | _ => simp at hcf
      · have hw' : (w != .w64) = true := by simpa [bne] using hw
        simp [hw'] at hcf

theorem condFromFactsEx_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {c : Cond} {w : Width} {a b : SymExpr} {va vb : Word} {r : Bool}
    (hfacts : FactsHold ρ ctx snaps facts)
    (hcf : condFromFactsEx facts c w a b = some r)
    (ha : a.eval ρ ctx snaps = some va) (hb : b.eval ρ ctx snaps = some vb) :
    c.holds w va vb = r := by
  unfold condFromFactsEx at hcf
  cases h0 : condFromFactsExCore facts c w a b with
  | some r0 =>
      rw [h0] at hcf; cases hcf
      exact condFromFactsExCore_sound hfacts h0 ha hb
  | none =>
      rw [h0] at hcf
      dsimp only at hcf
      split at hcf
      · rename_i hw
        have hw' : w = .w64 := by simpa using hw
        subst hw'
        exact linCond_sound hfacts hcf (SymExpr.norm_sound ha) (SymExpr.norm_sound hb)
      · cases hcf

private theorem and_mask_eq_of_le {v k : Word}
    (hk : k = 0xff ∨ k = 0xffff ∨ k = 0xffffffff)
    (hle : v.toNat ≤ k.toNat) : v &&& k = v := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
  have hbit : ∀ (bits : Nat), k = UInt64.ofNat (2 ^ bits - 1) → bits ≤ 32 →
      (v.toBitVec.getLsbD i && k.toBitVec.getLsbD i) = v.toBitVec.getLsbD i := by
    intro bits hkeq hbits
    by_cases hlt : i < bits
    · have hk1 : k.toBitVec.getLsbD i = true := by
        rw [hkeq]
        have : (UInt64.ofNat (2 ^ bits - 1)).toNat = 2 ^ bits - 1 := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
          have : 2 ^ bits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hbits
          omega
        rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_getElem hi]
        simp only [Option.getD_some, BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec, this]
        simp [Nat.testBit_two_pow_sub_one, hlt]
      simp [hk1]
    · have hv0 : v.toBitVec.getLsbD i = false := by
        rw [hkeq] at hle
        have hkn : (UInt64.ofNat (2 ^ bits - 1)).toNat = 2 ^ bits - 1 := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
          have : 2 ^ bits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hbits
          omega
        rw [hkn] at hle
        have hpos : 0 < 2 ^ bits := Nat.pow_pos (by omega)
        have hvlt : v.toNat < 2 ^ i := by
          have : 2 ^ bits ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_getElem hi]
        simp only [Option.getD_some, BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec]
        exact Nat.testBit_lt_two_pow hvlt
      simp [hv0]
  rcases hk with rfl | rfl | rfl
  · exact hbit 8 rfl (by omega)
  · exact hbit 16 rfl (by omega)
  · exact hbit 32 rfl (by omega)

theorem exprEquivWide_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} :
    ∀ {e2 e1 : SymExpr} {v1 v2 : Word},
      exprEquivWide e1 e2 = true →
      e1.eval ρ ctx snaps = some v1 →
      e2.eval ρ ctx snaps = some v2 →
      v1 = v2
  | e2, e1, v1, v2, heq, h1, h2 => by
      unfold exprEquivWide at heq
      split at heq
      · rename_i hbase
        exact exprEquiv_sound hbase h1 h2
      · cases e2 with
        | load snap w ex base =>
            cases ex with
            | zero =>
                simp only [Bool.or_eq_true] at heq
                rcases heq with hwide | hsame
                · exact isWideLoadMatch_sound hwide h1 h2
                · cases e1 with
                  | load s1 w1 ex1 a1 =>
                      cases ex1 with
                      | zero =>
                          simp only [Bool.and_eq_true, beq_iff_eq] at hsame
                          obtain ⟨⟨rfl, rfl⟩, haeq⟩ := hsame
                          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
                          obtain ⟨va1, ha1, hl1⟩ := h1
                          obtain ⟨va2, ha2, hl2⟩ := h2
                          have hva := exprEquivWide_sound haeq ha1 ha2
                          subst hva
                          rw [hl1] at hl2; exact Option.some.inj hl2
                      | sign => cases hsame
                  | _ => cases hsame
            | sign =>
                cases e1 with
                | load s1 w1 ex1 a1 =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at heq
                    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, haeq⟩ := heq
                    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
                    obtain ⟨va1, ha1, hl1⟩ := h1
                    obtain ⟨va2, ha2, hl2⟩ := h2
                    have hva := exprEquivWide_sound haeq ha1 ha2
                    subst hva
                    rw [hl1] at hl2; exact Option.some.inj hl2
                | _ => cases heq
        | bin o2 w2 a2 b2 =>
            cases e1 with
            | bin o1 w1 a1 b1 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at heq
                obtain ⟨⟨⟨rfl, rfl⟩, haeq⟩, hbeq⟩ := heq
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
                obtain ⟨va1, ha1, vb1, hb1, hv1⟩ := h1
                obtain ⟨va2, ha2, vb2, hb2, hv2⟩ := h2
                rw [exprEquivWide_sound haeq ha1 ha2, exprEquivWide_sound hbeq hb1 hb2] at hv1
                rw [hv1] at hv2; exact Option.some.inj hv2
            | _ => cases heq
        | select c2 w2 a2 b2 t2 f2 =>
            cases e1 with
            | select c1 w1 a1 b1 t1 f1 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at heq
                obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, haeq⟩, hbeq⟩, hteq⟩, hfeq⟩ := heq
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
                obtain ⟨va1, ha1, vb1, hb1, vt1, ht1, vf1, hf1, rfl⟩ := h1
                obtain ⟨va2, ha2, vb2, hb2, vt2, ht2, vf2, hf2, rfl⟩ := h2
                rw [exprEquivWide_sound haeq ha1 ha2, exprEquivWide_sound hbeq hb1 hb2,
                    exprEquivWide_sound hteq ht1 ht2, exprEquivWide_sound hfeq hf1 hf2]
            | _ => cases heq
        | test c2 w2 a2 b2 =>
            cases e1 with
            | test c1 w1 a1 b1 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at heq
                obtain ⟨⟨⟨rfl, rfl⟩, haeq⟩, hbeq⟩ := heq
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
                obtain ⟨va1, ha1, vb1, hb1, rfl⟩ := h1
                obtain ⟨va2, ha2, vb2, hb2, rfl⟩ := h2
                rw [exprEquivWide_sound haeq ha1 ha2, exprEquivWide_sound hbeq hb1 hb2]
            | _ => cases heq
        | bsr64 a2 =>
            cases e1 with
            | bsr64 a1 =>
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
                obtain ⟨va1, ha1, hv1⟩ := h1
                obtain ⟨va2, ha2, hv2⟩ := h2
                rw [exprEquivWide_sound heq ha1 ha2] at hv1
                rw [hv1] at hv2; exact Option.some.inj hv2
            | _ => cases heq
        | mulHi a2 b2 =>
            cases e1 with
            | mulHi a1 b1 =>
                simp only [Bool.and_eq_true] at heq
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
                obtain ⟨va1, ha1, vb1, hb1, rfl⟩ := h1
                obtain ⟨va2, ha2, vb2, hb2, rfl⟩ := h2
                rw [exprEquivWide_sound heq.1 ha1 ha2, exprEquivWide_sound heq.2 hb1 hb2]
            | _ => cases heq
        | divQ a2 b2 c2 =>
            cases e1 with
            | divQ a1 b1 c1 =>
                simp only [Bool.and_eq_true] at heq
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
                obtain ⟨va1, ha1, vb1, hb1, vc1, hc1, hv1⟩ := h1
                obtain ⟨va2, ha2, vb2, hb2, vc2, hc2, hv2⟩ := h2
                rw [exprEquivWide_sound heq.1.1 ha1 ha2, exprEquivWide_sound heq.1.2 hb1 hb2,
                    exprEquivWide_sound heq.2 hc1 hc2] at hv1
                rw [hv1] at hv2; exact Option.some.inj hv2
            | _ => cases heq
        | divR a2 b2 c2 =>
            cases e1 with
            | divR a1 b1 c1 =>
                simp only [Bool.and_eq_true] at heq
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
                obtain ⟨va1, ha1, vb1, hb1, vc1, hc1, hv1⟩ := h1
                obtain ⟨va2, ha2, vb2, hb2, vc2, hc2, hv2⟩ := h2
                rw [exprEquivWide_sound heq.1.1 ha1 ha2, exprEquivWide_sound heq.1.2 hb1 hb2,
                    exprEquivWide_sound heq.2 hc1 hc2] at hv1
                rw [hv1] at hv2; exact Option.some.inj hv2
            | _ => cases heq
        | addCLo a2 b2 c2 =>
            cases e1 with
            | addCLo a1 b1 c1 =>
                simp only [Bool.and_eq_true] at heq
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
                obtain ⟨va1, ha1, vb1, hb1, vc1, hc1, rfl⟩ := h1
                obtain ⟨va2, ha2, vb2, hb2, vc2, hc2, rfl⟩ := h2
                rw [exprEquivWide_sound heq.1.1 ha1 ha2, exprEquivWide_sound heq.1.2 hb1 hb2,
                    exprEquivWide_sound heq.2 hc1 hc2]
            | _ => cases heq
        | addCHi a2 b2 c2 =>
            cases e1 with
            | addCHi a1 b1 c1 =>
                simp only [Bool.and_eq_true] at heq
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
                obtain ⟨va1, ha1, vb1, hb1, vc1, hc1, rfl⟩ := h1
                obtain ⟨va2, ha2, vb2, hb2, vc2, hc2, rfl⟩ := h2
                rw [exprEquivWide_sound heq.1.1 ha1 ha2, exprEquivWide_sound heq.1.2 hb1 hb2,
                    exprEquivWide_sound heq.2 hc1 hc2]
            | _ => cases heq
        | subBLo a2 b2 c2 =>
            cases e1 with
            | subBLo a1 b1 c1 =>
                simp only [Bool.and_eq_true] at heq
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
                obtain ⟨va1, ha1, vb1, hb1, vc1, hc1, rfl⟩ := h1
                obtain ⟨va2, ha2, vb2, hb2, vc2, hc2, rfl⟩ := h2
                rw [exprEquivWide_sound heq.1.1 ha1 ha2, exprEquivWide_sound heq.1.2 hb1 hb2,
                    exprEquivWide_sound heq.2 hc1 hc2]
            | _ => cases heq
        | subBHi a2 b2 c2 =>
            cases e1 with
            | subBHi a1 b1 c1 =>
                simp only [Bool.and_eq_true] at heq
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
                obtain ⟨va1, ha1, vb1, hb1, vc1, hc1, rfl⟩ := h1
                obtain ⟨va2, ha2, vb2, hb2, vc2, hc2, rfl⟩ := h2
                rw [exprEquivWide_sound heq.1.1 ha1 ha2, exprEquivWide_sound heq.1.2 hb1 hb2,
                    exprEquivWide_sound heq.2 hc1 hc2]
            | _ => cases heq
        | reg _ | imm _ | ctx => cases heq

theorem exprEquivFactsEx_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {e1 e2 : SymExpr} {v1 v2 : Word}
    (hfacts : FactsHold ρ ctx snaps facts)
    (heq : exprEquivFactsEx facts e1 e2 = true)
    (h1 : e1.eval ρ ctx snaps = some v1) (h2 : e2.eval ρ ctx snaps = some v2) :
    v1 = v2 := by
  unfold exprEquivFactsEx at heq
  by_cases h0 : (exprEquivFacts facts e1 e2 || exprEquivWide e1.norm e2.norm) = true
  · rw [Bool.or_eq_true] at h0
    rcases h0 with hf | hw
    · exact exprEquivFacts_sound hfacts hf h1 h2
    · exact exprEquivWide_sound hw (SymExpr.norm_sound h1) (SymExpr.norm_sound h2)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at heq
    have hstrip : ∀ (e x : SymExpr) (ve : Word),
        (match e.norm with
         | .bin .and .w64 x' (.imm k) =>
             if (k == 0xff || k == 0xffff || k == 0xffffffff) &&
                condFromFactsEx facts .ule .w64 x' (.imm k) == some true then some x'
             else none
         | .bin .or w x' (.imm k) | .bin .xor w x' (.imm k) =>
             if k == 0 && w != .w64 &&
                condFromFactsEx facts .ule .w64 x' (.imm w.mask) == some true then some x'
             else none
         | _ => none) = some x →
        e.eval ρ ctx snaps = some ve → x.eval ρ ctx snaps = some ve := by
      intro e x ve hs he
      have hen := SymExpr.norm_sound he
      cases hn : e.norm with
      | bin o w x' y =>
          rw [hn] at hs hen
          cases o with
          | and =>
              cases w <;> try cases hs
              cases y with
              | imm k =>
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
                  split at hs
                  · rename_i hcond
                    cases hs
                    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                      Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hen
                    obtain ⟨vx, hx, _, rfl, rfl⟩ := hen
                    have hle := condFromFactsEx_sound hfacts hcond.2 hx rfl
                    simp [Cond.holds, X86.Encode.truncate64] at hle
                    have hkm : k = 0xff ∨ k = 0xffff ∨ k = 0xffffffff := by
                      rcases hcond.1 with (h | h) | h <;> simp [h]
                    rw [and_mask_eq_of_le hkm hle]; exact hx
                  · cases hs
              | _ => cases hs
          | or =>
              cases y with
              | imm k =>
                  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hs
                  split at hs
                  · rename_i hcond
                    cases hs
                    obtain ⟨⟨rfl, hne⟩, hule⟩ := hcond
                    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                      Option.some.injEq, Lir.BinOp.eval, X86.Width.truncate] at hen
                    obtain ⟨vx, hx, _, rfl, rfl⟩ := hen
                    have hle := condFromFactsEx_sound hfacts hule hx rfl
                    simp [Cond.holds, X86.Encode.truncate64] at hle
                    have hwm : w.mask = 0xff ∨ w.mask = 0xffff ∨ w.mask = 0xffffffff := by
                      cases w <;> simp_all [X86.Width.mask]
                    rw [UInt64.or_zero, and_mask_eq_of_le hwm hle]; exact hx
                  · cases hs
              | _ => cases hs
          | xor =>
              cases y with
              | imm k =>
                  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hs
                  split at hs
                  · rename_i hcond
                    cases hs
                    obtain ⟨⟨rfl, hne⟩, hule⟩ := hcond
                    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                      Option.some.injEq, Lir.BinOp.eval, X86.Width.truncate] at hen
                    obtain ⟨vx, hx, _, rfl, rfl⟩ := hen
                    have hle := condFromFactsEx_sound hfacts hule hx rfl
                    simp [Cond.holds, X86.Encode.truncate64] at hle
                    have hwm : w.mask = 0xff ∨ w.mask = 0xffff ∨ w.mask = 0xffffffff := by
                      cases w <;> simp_all [X86.Width.mask]
                    rw [UInt64.xor_zero, and_mask_eq_of_le hwm hle]; exact hx
                  · cases hs
              | _ => cases hs
          | _ => cases hs
      | _ => rw [hn] at hs; cases hs
    split at heq
    · rename_i x1 hs1
      have hx1 := hstrip e1 x1 v1 hs1 h1
      rw [Bool.or_eq_true] at heq
      rcases heq with hdirect | hboth
      · exact exprEquivFacts_sound hfacts hdirect hx1 h2
      · split at hboth
        · rename_i x2 hs2
          exact exprEquivFacts_sound hfacts hboth hx1 (hstrip e2 x2 v2 hs2 h2)
        · cases hboth
    · split at heq
      · rename_i x2 hs2
        exact exprEquivFacts_sound hfacts heq h1 (hstrip e2 x2 v2 hs2 h2)
      · cases heq

private theorem diffBaseScaled_k_lt {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {x lim : SymExpr} {vx vlim : Word} {k : Nat}
    (hfacts : FactsHold ρ ctx snaps facts)
    (hvx : x.eval ρ ctx snaps = some vx) (hvlim : lim.eval ρ ctx snaps = some vlim)
    (hlim58 : vlim.toNat < 2 ^ 58) (hxlt : vx.toNat < vlim.toNat) (hkle : k ≤ 16)
    (hok : (condFromFactsEx facts .ult .w64 (mkAdd64 x (.imm (UInt64.ofNat k))) lim == some true ||
      match x, lim with
      | .bin .shr .w64 y (.imm 1), .bin .shr .w64 m (.imm 1) =>
          (parityOf facts y == .odd || parityOf facts m == .even) &&
          condFromFactsEx facts .ult .w64 (mkAdd64 y (.imm (UInt64.ofNat (2 * k)))) m == some true
      | _, _ => false) = true) :
    vx.toNat + k < vlim.toNat := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hok
  rcases hok with hadd | hshr
  · have hevAdd : (mkAdd64 x (.imm (UInt64.ofNat k))).eval ρ ctx snaps = some (vx + UInt64.ofNat k) :=
      mkAdd64_sound hvx rfl
    have hc := condFromFactsEx_sound hfacts hadd hevAdd hvlim
    simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
    have hlt := UInt64.lt_iff_toNat_lt.mp hc
    rw [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : vx.toNat + k < 2 ^ 64)] at hlt
    exact hlt
  · split at hshr
    · rename_i y m
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hshr
      obtain ⟨hpar, hultY⟩ := hshr
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
        BinOp.eval, X86.Encode.truncate64, shiftMask, Option.some.injEq] at hvx hvlim
      obtain ⟨vy, hvy, _, h1y, rfl⟩ := hvx
      obtain ⟨vm, hvm, _, h1m, rfl⟩ := hvlim
      cases h1y; cases h1m
      have hvxN : (vy >>> (1 &&& 63)).toNat = vy.toNat / 2 := by
        rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
      have hvlN : (vm >>> (1 &&& 63)).toNat = vm.toNat / 2 := by
        rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
      rw [hvxN, hvlN] at hxlt ⊢
      rw [hvlN] at hlim58
      have hevY : (mkAdd64 y (.imm (UInt64.ofNat (2 * k)))).eval ρ ctx snaps =
          some (vy + UInt64.ofNat (2 * k)) := mkAdd64_sound hvy rfl
      have hc := condFromFactsEx_sound hfacts hultY hevY hvm
      simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
      have hlt := UInt64.lt_iff_toNat_lt.mp hc
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : 2 * k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : vy.toNat + 2 * k < 2 ^ 64)] at hlt
      have hparBit : vy.toNat % 2 = 1 ∨ vm.toNat % 2 = 0 := by
        rcases hpar with hodd | heven
        · left
          have hp := parityOf_sound hfacts hvy
          rw [hodd] at hp; simp only [Parity.Holds] at hp
          have := congrArg UInt64.toNat hp
          rw [UInt64.toNat_and] at this; simp at this; omega
        · right
          have hp := parityOf_sound hfacts hvm
          rw [heven] at hp; simp only [Parity.Holds] at hp
          have := congrArg UInt64.toNat hp
          rw [UInt64.toNat_and] at this; simp at this; omega
      omega
    · cases hshr

private theorem diffBaseScaled_leEnd {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {x lim : SymExpr} {vx vlim : Word} {sh d2 ed w2bytes : Nat}
    (hfacts : FactsHold ρ ctx snaps facts)
    (hvx : x.eval ρ ctx snaps = some vx) (hvlim : lim.eval ρ ctx snaps = some vlim)
    (hlim58 : vlim.toNat < 2 ^ 58) (hxlt : vx.toNat < vlim.toNat) (hw2 : w2bytes ≤ 2 ^ sh)
    (hkOk : (let k := if d2 ≤ ed then 0 else (d2 - ed + 2 ^ sh - 1) / 2 ^ sh
      if k = 0 then true
      else
        k ≤ 16 &&
        (condFromFactsEx facts .ult .w64 (mkAdd64 x (.imm (UInt64.ofNat k))) lim == some true ||
         match x, lim with
         | .bin .shr .w64 y (.imm 1), .bin .shr .w64 m (.imm 1) =>
             (parityOf facts y == .odd || parityOf facts m == .even) &&
             condFromFactsEx facts .ult .w64 (mkAdd64 y (.imm (UInt64.ofNat (2 * k)))) m == some true
         | _, _ => false)) = true) :
    vx.toNat * 2 ^ sh + d2 + w2bytes ≤ vlim.toNat * 2 ^ sh + ed := by
  generalize hkDef : (if d2 ≤ ed then 0 else (d2 - ed + 2 ^ sh - 1) / 2 ^ sh) = k at hkOk
  by_cases hk0 : k = 0
  · have hd2_le : d2 ≤ ed := by
      by_cases hle : d2 ≤ ed
      · exact hle
      · have hpos : 0 < 2 ^ sh := Nat.two_pow_pos sh
        have : (d2 - ed + 2 ^ sh - 1) / 2 ^ sh ≥ 1 := Nat.div_pos (by omega) hpos
        simp [hle] at hkDef; omega
    have hmul_step : (vx.toNat + 1) * 2 ^ sh ≤ vlim.toNat * 2 ^ sh :=
      Nat.mul_le_mul_right _ (by omega)
    have hstep : vx.toNat * 2 ^ sh + 2 ^ sh ≤ vlim.toNat * 2 ^ sh := by
      rw [← Nat.succ_mul]; exact hmul_step
    omega
  · simp only [hk0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hkOk
    have hxk_lt := diffBaseScaled_k_lt hfacts hvx hvlim hlim58 hxlt hkOk.1 hkOk.2
    have hd2_le_edk : d2 ≤ ed + k * 2 ^ sh := by
      by_cases hle : d2 ≤ ed
      · omega
      · simp only [hle, ↓reduceIte] at hkDef
        have hpos : 0 < 2 ^ sh := Nat.two_pow_pos sh
        have hmod : (d2 - ed + 2 ^ sh - 1) % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ hpos
        have hdiv : 2 ^ sh * ((d2 - ed + 2 ^ sh - 1) / 2 ^ sh) +
            (d2 - ed + 2 ^ sh - 1) % 2 ^ sh = d2 - ed + 2 ^ sh - 1 :=
          Nat.div_add_mod _ _
        rw [hkDef, Nat.mul_comm] at hdiv; omega
    have hmul_step : (vx.toNat + k + 1) * 2 ^ sh ≤ vlim.toNat * 2 ^ sh :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : (vx.toNat + k + 1) * 2 ^ sh = vx.toNat * 2 ^ sh + k * 2 ^ sh + 2 ^ sh := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

private theorem diffBaseDisjoint_bytes {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {w1 w2 : Width} {b1 b2 : SymExpr} {d1 d2 : Nat} {vb1 vb2 : Word}
    (hfacts : FactsHold ρ ctx snaps facts)
    (hdisj : diffBaseDisjoint facts w1 b1 d1 w2 b2 d2 = true)
    (hb1 : b1.eval ρ ctx snaps = some vb1) (hb2 : b2.eval ρ ctx snaps = some vb2) :
    BytesDisjoint (vb1 + UInt64.ofNat d1) w1.bytes (vb2 + UInt64.ofNat d2) w2.bytes := by
  unfold diffBaseDisjoint at hdisj
  split at hdisj
  · cases hdisj
  · rename_i hok
    have hrange : d1 + w1.bytes ≤ 24 ∧ 24 ≤ d2 ∧ d2 + w2.bytes < 2 ^ 60 := by
      have hok' : (decide (d1 + w1.bytes ≤ 24) && decide (24 ≤ d2) && decide (d2 + w2.bytes < 2 ^ 60)) = true := by
        cases h : (decide (d1 + w1.bytes ≤ 24) && decide (24 ≤ d2) && decide (d2 + w2.bytes < 2 ^ 60)) <;> simp_all
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
      exact ⟨hok'.1.1, hok'.1.2, hok'.2⟩
    have hdiff_eval : ∀ {base2 : SymExpr} {vbase2 : Word},
        base2.eval ρ ctx snaps = some vbase2 →
        (mkBin .sub .w64 b1 base2).eval ρ ctx snaps = some (vb1 - vbase2) := fun {base2 vbase2} hbase2 =>
      mkBin_sound hb1 hbase2 (by simp [BinOp.eval, X86.Encode.truncate64])
    have hhi24_bound : ∀ {base2 : SymExpr} {vbase2 : Word},
        base2.eval ρ ctx snaps = some vbase2 →
        condFromFactsEx facts .ule .w64 (mkBin .sub .w64 b1 base2) (.imm (UInt64.ofNat (2 ^ 64 - 24))) = some true →
        (vb1 - vbase2).toNat ≤ 2 ^ 64 - 24 := by
      intro base2 vbase2 hbase2 hle
      have hc := condFromFactsEx_sound hfacts hle (hdiff_eval hbase2) rfl
      simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
      have hle' := UInt64.le_iff_toNat_le.mp hc
      simpa [UInt64.toNat_ofNat'] using hle'
    have hsub_add : ∀ (x y : Word), y + (x - y) = x := fun x y => by
      apply UInt64.toNat_inj.mp
      have hx := x.toNat_lt; have hy := y.toNat_lt
      rw [UInt64.toNat_add, UInt64.toNat_sub]
      omega
    let unscale : SymExpr → SymExpr × Nat
      | .bin .shl .w64 x (.imm s) => (x, (s &&& 63).toNat)
      | e => (e, 0)
    have hunscale : ∀ {e x : SymExpr} {sh : Nat} {v : Word},
        unscale e = (x, sh) → e.eval ρ ctx snaps = some v → sh ≤ 3 →
        ∃ vx, x.eval ρ ctx snaps = some vx ∧ (vx.toNat < 2 ^ 58 → v.toNat = vx.toNat * 2 ^ sh) := by
      intro e x sh v hu he hsh
      cases e with
      | bin o w a b =>
          cases o <;> cases w <;> try (simp only [unscale, Prod.mk.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu; exact ⟨v, he, fun _ => by simp⟩)
          cases b with
          | imm s =>
              simp only [unscale, Prod.mk.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
              simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64, shiftMask] at he
              obtain ⟨vx, hvx, _, rfl, rfl⟩ := he
              refine ⟨vx, hvx, fun hvx58 => ?_⟩
              have hpow_le : 2 ^ (s &&& 63).toNat ≤ 8 := by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hsh; omega
              have hsh_mod : (s &&& 63).toNat % 64 = (s &&& 63).toNat := by omega
              rw [UInt64.toNat_shiftLeft, hsh_mod, Nat.shiftLeft_eq]
              exact Nat.mod_eq_of_lt (by have := Nat.mul_le_mul_left vx.toNat hpow_le; omega)
          | _ =>
              simp only [unscale, Prod.mk.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
              exact ⟨v, he, fun _ => by simp⟩
      | _ =>
          simp only [unscale, Prod.mk.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
          exact ⟨v, he, fun _ => by simp⟩
    have hscaled_bytes : ∀ {base2 idx : SymExpr} {vbase2 vidx : Word},
        base2.eval ρ ctx snaps = some vbase2 → idx.eval ρ ctx snaps = some vidx →
        vb2 = vbase2 + vidx →
        (let (x, sh) := unscale idx
         if !(sh ≤ 3 && w2.bytes ≤ 2 ^ sh) then false
         else
           let diff := mkBin .sub .w64 b1 base2
           condFromFactsEx facts .ule .w64 diff (.imm (UInt64.ofNat (2 ^ 64 - 24))) == some true &&
           facts.any fun f =>
             match asUlePair f with
             | some (endOff, diff') =>
                 diff' == diff &&
                 match endOff with
                 | .imm eW =>
                     d2 ≤ eW.toNat && eW.toNat < 2 ^ 60 &&
                     let limC := (eW.toNat - d2) / 2 ^ sh
                     limC < 2 ^ 58 &&
                     condFromFactsEx facts .ult .w64 x (.imm (UInt64.ofNat limC)) == some true
                 | _ =>
                     let (eb, ed) := splitAddrOff endOff
                     ed < 2 ^ 60 &&
                     let (lim, sh') := unscale eb
                     sh' == sh &&
                     condFromFactsEx facts .ult .w64 lim (.imm (UInt64.ofNat (2 ^ 58))) == some true &&
                     condFromFactsEx facts .ult .w64 x lim == some true &&
                     let k := if d2 ≤ ed then 0 else (d2 - ed + 2 ^ sh - 1) / 2 ^ sh
                     if k == 0 then true
                     else
                       k ≤ 16 &&
                       (condFromFactsEx facts .ult .w64 (mkAdd64 x (.imm (UInt64.ofNat k))) lim == some true ||
                        match x, lim with
                        | .bin .shr .w64 y (.imm 1), .bin .shr .w64 m (.imm 1) =>
                            (parityOf facts y == .odd || parityOf facts m == .even) &&
                            condFromFactsEx facts .ult .w64 (mkAdd64 y (.imm (UInt64.ofNat (2 * k)))) m == some true
                        | _, _ => false)
             | none => false) = true →
        BytesDisjoint (vb1 + UInt64.ofNat d1) w1.bytes (vb2 + UInt64.ofNat d2) w2.bytes := by
      intro base2 idx vbase2 vidx hbase2 hvidx hvb2eq hsc
      generalize huIdx : unscale idx = pIdx at hsc
      rcases pIdx with ⟨x, sh⟩
      dsimp only at hsc
      split at hsc
      · cases hsc
      · rename_i hshok
        have hsh : sh ≤ 3 ∧ w2.bytes ≤ 2 ^ sh := by
          have hsh' : (decide (sh ≤ 3) && decide (w2.bytes ≤ 2 ^ sh)) = true := by
            cases h : (decide (sh ≤ 3) && decide (w2.bytes ≤ 2 ^ sh)) <;> simp_all
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh'
          exact hsh'
        obtain ⟨vx, hvx, hvidx_fn⟩ := hunscale huIdx hvidx hsh.1
        simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hsc
        obtain ⟨hhi, f, hfmem, hfok⟩ := hsc
        have hdiff_le := hhi24_bound hbase2 hhi
        cases hpair : asUlePair f with
        | none => simp [hpair] at hfok
        | some pr =>
            rcases pr with ⟨endOff, diff'⟩
            simp only [hpair, Bool.and_eq_true, beq_iff_eq] at hfok
            obtain ⟨rfl, hEnd⟩ := hfok
            obtain ⟨vEnd, hvEnd, hvEnd_le⟩ :=
              asUlePair_sound_right (hfacts f hfmem) hpair (hdiff_eval hbase2)
            have hpow_le : 2 ^ sh ≤ 8 := by
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hsh.1; omega
            have hfinish : ∀ (vlimNat edNat : Nat),
                vlimNat < 2 ^ 58 → vx.toNat < vlimNat →
                edNat < 2 ^ 60 →
                vx.toNat * 2 ^ sh + d2 + w2.bytes ≤ vlimNat * 2 ^ sh + edNat →
                vlimNat * 2 ^ sh + edNat ≤ (vb1 - vbase2).toNat →
                BytesDisjoint (vb1 + UInt64.ofNat d1) w1.bytes (vb2 + UInt64.ofNat d2) w2.bytes := by
              intro vlimNat edNat hlim58N hxltN hedLt hleEnd hbound
              have hvidx_nat : vidx.toNat = vx.toNat * 2 ^ sh := hvidx_fn (by omega)
              have hmul_lim : vlimNat * 2 ^ sh ≤ vlimNat * 8 :=
                Nat.mul_le_mul_left _ hpow_le
              subst hvb2eq
              intro i hi j hj
              have h1eq : vb1 + UInt64.ofNat d1 + UInt64.ofNat i =
                  vbase2 + UInt64.ofNat ((vb1 - vbase2).toNat + d1 + i) := by
                calc vb1 + UInt64.ofNat d1 + UInt64.ofNat i
                    = (vbase2 + (vb1 - vbase2)) + UInt64.ofNat d1 + UInt64.ofNat i := by rw [hsub_add]
                  _ = vbase2 + UInt64.ofNat ((vb1 - vbase2).toNat + d1 + i) := by
                      rw [UInt64.add_assoc, UInt64.add_assoc,
                        UInt64.ofNat_add, UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
              have h2eq : vbase2 + vidx + UInt64.ofNat d2 + UInt64.ofNat j =
                  vbase2 + UInt64.ofNat (vx.toNat * 2 ^ sh + d2 + j) := by
                rw [← hvidx_nat, UInt64.add_assoc, UInt64.add_assoc,
                  UInt64.ofNat_add, UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
              rw [h1eq, h2eq]
              exact add_offset_ne_of_nat_ne (by omega) (by omega) (by omega)
            cases endOff with
            | imm eW =>
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hEnd
                obtain ⟨⟨hd2le, hewlt⟩, hlim58, hxlim⟩ := hEnd
                simp only [SymExpr.eval, Option.some.injEq] at hvEnd; subst hvEnd
                have hx_nat : vx.toNat < (eW.toNat - d2) / 2 ^ sh := by
                  have hc := condFromFactsEx_sound hfacts hxlim hvx rfl
                  simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
                  have hlt := UInt64.lt_iff_toNat_lt.mp hc
                  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hlt
                  exact hlt
                have hdiv_le : (eW.toNat - d2) / 2 ^ sh * 2 ^ sh ≤ eW.toNat - d2 :=
                  Nat.div_mul_le_self _ _
                have hmul_step : (vx.toNat + 1) * 2 ^ sh ≤ (eW.toNat - d2) / 2 ^ sh * 2 ^ sh :=
                  Nat.mul_le_mul_right _ (by omega)
                have hstep : vx.toNat * 2 ^ sh + 2 ^ sh ≤ (eW.toNat - d2) / 2 ^ sh * 2 ^ sh := by
                  rw [← Nat.succ_mul]; exact hmul_step
                exact hfinish ((eW.toNat - d2) / 2 ^ sh) d2 hlim58 hx_nat (by omega) (by omega) (by omega)
            | _ =>
                have hsEnd := splitAddrOff_eval hvEnd
                generalize hspEnd : splitAddrOff _ = pEnd at hsEnd hEnd
                rcases pEnd with ⟨eb, ed⟩
                dsimp only at hsEnd hEnd
                obtain ⟨veb, hveb, rfl, _⟩ := hsEnd
                generalize huEb : unscale eb = pEb at hEnd
                rcases pEb with ⟨lim, sh'⟩
                dsimp only at hEnd
                rcases Bool.and_eq_true_iff.mp hEnd with ⟨hed_lt_b, heb⟩
                have hed_lt : ed < 2 ^ 60 := of_decide_eq_true hed_lt_b
                rcases Bool.and_eq_true_iff.mp heb with ⟨hsh_lim_x, hkOk⟩
                rcases Bool.and_eq_true_iff.mp hsh_lim_x with ⟨hsh_lim, hxlim_b⟩
                rcases Bool.and_eq_true_iff.mp hsh_lim with ⟨hshEq_b, hlim58_b⟩
                have hshEq : sh' = sh := beq_iff_eq.mp hshEq_b
                subst hshEq
                have hlim58 := beq_iff_eq.mp hlim58_b
                have hxlim := beq_iff_eq.mp hxlim_b
                obtain ⟨vlim, hvlim, hveb_fn⟩ := hunscale huEb hveb hsh.1
                have hlim_nat : vlim.toNat < 2 ^ 58 := by
                  have hc := condFromFactsEx_sound hfacts hlim58 hvlim rfl
                  simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
                  exact UInt64.lt_iff_toNat_lt.mp hc
                have hx_nat : vx.toNat < vlim.toNat := by
                  have hc := condFromFactsEx_sound hfacts hxlim hvx hvlim
                  simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
                  exact UInt64.lt_iff_toNat_lt.mp hc
                have hveb_nat : veb.toNat = vlim.toNat * 2 ^ sh' := hveb_fn hlim_nat
                have hvEnd_nat : (veb + UInt64.ofNat ed).toNat = vlim.toNat * 2 ^ sh' + ed := by
                  rw [UInt64.toNat_add, hveb_nat, UInt64.toNat_ofNat']
                  have := Nat.mul_le_mul_left vlim.toNat hpow_le
                  rw [Nat.mod_eq_of_lt (by omega : ed < 2 ^ 64)]
                  exact Nat.mod_eq_of_lt (by omega)
                rw [hvEnd_nat] at hvEnd_le
                exact hfinish vlim.toNat ed hlim_nat hx_nat hed_lt
                  (diffBaseScaled_leEnd hfacts hvx hvlim hlim_nat hx_nat hsh.2 hkOk) hvEnd_le
    dsimp only at hdisj
    rcases Bool.or_eq_true_iff.mp hdisj with hconst | hadd
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hconst
      have hdiff_le := hhi24_bound hb2 hconst.1
      have hdiff_ge : d2 + w2.bytes ≤ (vb1 - vb2).toNat := by
        rcases hconst.2 with hge | ⟨f, hfmem, hfok⟩
        · have hc := condFromFactsEx_sound hfacts hge (hdiff_eval hb2) rfl
          simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
          have h := UInt64.le_iff_toNat_le.mp hc
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d2 + w2.bytes < 2 ^ 64)] at h
          exact h
        · cases hpair : asUlePair f with
          | none => simp [hpair] at hfok
          | some pr =>
              rcases pr with ⟨endOff, diff'⟩
              simp only [hpair, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfok
              obtain ⟨rfl, hEnd⟩ := hfok
              obtain ⟨vEnd, hvEnd, hvEnd_le⟩ :=
                asUlePair_sound_right (hfacts f hfmem) hpair (hdiff_eval hb2)
              have hsEnd := splitAddrOff_eval hvEnd
              generalize hspEnd : splitAddrOff endOff = pEnd at hsEnd hEnd
              rcases pEnd with ⟨eb, ed⟩
              dsimp only at hsEnd hEnd
              obtain ⟨hed_lt, heb⟩ := hEnd
              obtain ⟨veb, hveb, rfl, _⟩ := hsEnd
              have heb' :
                  (let (lim, sh') := unscale eb
                   let k := if d2 ≤ ed then 0 else (d2 - ed + 2 ^ sh' - 1) / 2 ^ sh'
                   (sh' ≤ 3 ∧ w2.bytes ≤ 2 ^ sh') ∧
                   ((k < 2 ^ 58 ∧
                     condFromFactsEx facts .ult .w64 lim (.imm (UInt64.ofNat (2 ^ 58))) = some true) ∧
                    (condFromFactsEx facts .ult .w64 (.imm (UInt64.ofNat k)) lim == some true ||
                     match lim with
                     | .bin .shr .w64 m (.imm 1) =>
                         condFromFactsEx facts .ult .w64 (.imm (UInt64.ofNat (2 * k + 1))) m == some true
                     | _ => false) = true)) := heb
              rcases huEb : unscale eb with ⟨lim, sh'⟩
              rw [huEb] at heb'
              dsimp only at heb'
              let k := if d2 ≤ ed then 0 else (d2 - ed + 2 ^ sh' - 1) / 2 ^ sh'
              obtain ⟨⟨hsh3, hw2le⟩, ⟨hk58, hlim58⟩, hpos⟩ := heb'
              obtain ⟨vlim, hvlim, hveb_fn⟩ := hunscale huEb hveb hsh3
              have hlim_nat : vlim.toNat < 2 ^ 58 := by
                have hc := condFromFactsEx_sound hfacts hlim58 hvlim rfl
                simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
                exact UInt64.lt_iff_toNat_lt.mp hc
              have hk_lt_lim : k < vlim.toNat := by
                rcases Bool.or_eq_true_iff.mp hpos with hgtk | hshr
                · have hgtk' : condFromFactsEx facts .ult .w64 (.imm (UInt64.ofNat k)) lim = some true := by
                    simpa using hgtk
                  have hc := condFromFactsEx_sound hfacts hgtk' rfl hvlim
                  simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
                  have hlt := UInt64.lt_iff_toNat_lt.mp hc
                  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hlt
                  exact hlt
                · split at hshr
                  · rename_i m
                    have hshr' : condFromFactsEx facts .ult .w64 (.imm (UInt64.ofNat (2 * k + 1))) m = some true := by
                      simpa using hshr
                    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                      Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64, shiftMask] at hvlim
                    obtain ⟨vm, hvm, _, rfl, rfl⟩ := hvlim
                    have hc := condFromFactsEx_sound hfacts hshr' rfl hvm
                    simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
                    have hlt := UInt64.lt_iff_toNat_lt.mp hc
                    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hlt
                    change k < (vm >>> (1 : Word)).toNat
                    rw [UInt64.toNat_shiftRight]
                    have h1m : (1 : Word).toNat % 64 = 1 := by decide
                    rw [h1m, Nat.shiftRight_eq_div_pow, Nat.pow_one]
                    omega
                  · cases hshr
              have hpow_pos : 0 < 2 ^ sh' := Nat.two_pow_pos sh'
              have hpow_le : 2 ^ sh' ≤ 8 := by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hsh3; omega
              have hd2_le : d2 ≤ ed + k * 2 ^ sh' := by
                by_cases hle : d2 ≤ ed
                · omega
                · have hkeq : k = (d2 - ed + 2 ^ sh' - 1) / 2 ^ sh' := by simp [k, hle]
                  have hdm := Nat.div_add_mod (d2 - ed + 2 ^ sh' - 1) (2 ^ sh')
                  have hml := Nat.mod_lt (d2 - ed + 2 ^ sh' - 1) hpow_pos
                  rw [← hkeq, Nat.mul_comm] at hdm
                  omega
              have hveb_nat : veb.toNat = vlim.toNat * 2 ^ sh' := hveb_fn hlim_nat
              have hvEnd_nat : (veb + UInt64.ofNat ed).toNat = vlim.toNat * 2 ^ sh' + ed := by
                rw [UInt64.toNat_add, hveb_nat, UInt64.toNat_ofNat']
                have := Nat.mul_le_mul_left vlim.toNat hpow_le
                rw [Nat.mod_eq_of_lt (by omega : ed < 2 ^ 64)]
                exact Nat.mod_eq_of_lt (by omega)
              rw [hvEnd_nat] at hvEnd_le
              have hkmul : (k + 1) * 2 ^ sh' ≤ vlim.toNat * 2 ^ sh' := Nat.mul_le_mul_right _ hk_lt_lim
              rw [Nat.add_mul, Nat.one_mul] at hkmul
              omega
      intro i hi j hj
      have h1eq : vb1 + UInt64.ofNat d1 + UInt64.ofNat i =
          vb2 + UInt64.ofNat ((vb1 - vb2).toNat + d1 + i) := by
        calc vb1 + UInt64.ofNat d1 + UInt64.ofNat i
            = (vb2 + (vb1 - vb2)) + UInt64.ofNat d1 + UInt64.ofNat i := by rw [hsub_add]
          _ = vb2 + UInt64.ofNat ((vb1 - vb2).toNat + d1 + i) := by
              rw [UInt64.add_assoc, UInt64.add_assoc,
                UInt64.ofNat_add, UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
      have h2eq : vb2 + UInt64.ofNat d2 + UInt64.ofNat j = vb2 + UInt64.ofNat (d2 + j) := by
        rw [UInt64.add_assoc, ← UInt64.ofNat_add]
      rw [h1eq, h2eq]
      exact add_offset_ne_of_nat_ne (by omega) (by omega) (by omega)
    · cases b2 with
      | bin o w x y =>
          cases o <;> cases w <;> try (simp at hadd; done)
          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hb2
          obtain ⟨vx, hx, vy, hy, rfl⟩ := hb2
          rcases Bool.or_eq_true_iff.mp hadd with hxy | hyx
          · exact hscaled_bytes hx hy rfl hxy
          · exact hscaled_bytes hy hx (UInt64.add_comm vx vy) hyx
      | _ => simp at hadd

/-! ### Ring-gap disjointness of different bases (`ringGapDisjoint`) -/

/-- Both sides of a fact `asUlePair` reads evaluate, the first at most the second. -/
private theorem asUlePair_eval {ρ : Env} {ctx : Word} {snaps : MemSnaps} {f : PFact}
    {lo hi : SymExpr} (hf : f.Holds ρ ctx snaps) (hp : asUlePair f = some (lo, hi)) :
    ∃ vlo vhi, lo.eval ρ ctx snaps = some vlo ∧ hi.eval ρ ctx snaps = some vhi ∧
      vlo.toNat ≤ vhi.toNat := by
  unfold asUlePair at hp
  split at hp
  · cases hp
  · rename_i hw
    have hw64 : f.width = .w64 := by simpa [bne] using hw
    obtain ⟨v1, v2, h1, h2, hc⟩ := hf
    rw [hw64] at hc
    cases hc' : f.cond <;> cases hr' : f.result <;> simp only [hc', hr'] at hp <;>
      try (cases hp; done)
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp only [hc', hr', Cond.holds, X86.Encode.truncate64, decide_eq_true_eq,
        decide_eq_false_iff_not] at hc
    all_goals first
      | exact ⟨_, _, h1, h2, UInt64.le_iff_toNat_le.mp hc⟩
      | exact ⟨_, _, h2, h1, UInt64.le_iff_toNat_le.mp hc⟩
      | exact ⟨_, _, h1, h2, by have := mt UInt64.lt_iff_toNat_lt.mpr hc; omega⟩
      | exact ⟨_, _, h2, h1, by have := mt UInt64.lt_iff_toNat_lt.mpr hc; omega⟩

/-- `scaledIdx8` reads an eight-byte element offset: its value is `8·x` on the ring. -/
private theorem scaledIdx8_eval {ρ : Env} {ctx : Word} {snaps : MemSnaps} {e x : SymExpr} {v : Word}
    (hs : scaledIdx8 e = some x) (hv : e.eval ρ ctx snaps = some v) :
    ∃ vx, x.eval ρ ctx snaps = some vx ∧ v.toNat = vx.toNat * 8 % 2 ^ 64 := by
  unfold scaledIdx8 at hs
  split at hs
  · rename_i y s
    split at hs
    · rename_i h3
      simp only [beq_iff_eq] at h3
      simp only [Option.some.injEq] at hs
      subst hs
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64, shiftMask] at hv
      obtain ⟨vx, hx, vs, hvs, rfl⟩ := hv
      refine ⟨vx, hx, ?_⟩
      have hsh : (vs &&& 63).toNat % 64 = 3 := by subst h3; subst hvs; decide
      rw [UInt64.toNat_shiftLeft, hsh]
      try simp only [Nat.shiftLeft_eq]
      all_goals omega
    · cases hs
  · rename_i y s
    split at hs
    · rename_i hs8
      simp only [beq_iff_eq] at hs8
      simp only [Option.some.injEq] at hs
      subst hs
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hv
      obtain ⟨vx, hx, vs, hvs, rfl⟩ := hv
      have h8 : vs.toNat = 8 := by subst hs8; subst hvs; decide
      exact ⟨vx, hx, by rw [UInt64.toNat_mul, h8]⟩
    · cases hs
  · cases hs

/-- `baseScaled8` reads `D + x·8`. -/
private theorem baseScaled8_eval {ρ : Env} {ctx : Word} {snaps : MemSnaps} {b D x : SymExpr} {v : Word}
    (hb : baseScaled8 b = some (D, x)) (hv : b.eval ρ ctx snaps = some v) :
    ∃ vD vx, D.eval ρ ctx snaps = some vD ∧ x.eval ρ ctx snaps = some vx ∧
      v.toNat = (vD.toNat + vx.toNat * 8 % 2 ^ 64) % 2 ^ 64 := by
  unfold baseScaled8 at hb
  split at hb
  · rename_i p q
    simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hv
    obtain ⟨vp, hp, vq, hq, rfl⟩ := hv
    split at hb
    · rename_i x' hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨vx, hx, hvq⟩ := scaledIdx8_eval hq' hq
      exact ⟨vp, vx, hp, hx, by rw [UInt64.toNat_add, hvq]⟩
    · cases hp' : scaledIdx8 p with
      | none => simp [hp'] at hb
      | some x' =>
        simp [hp'] at hb
        obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨vx, hx, hvp⟩ := scaledIdx8_eval hp' hp
        exact ⟨vq, vx, hq, hx, by rw [UInt64.toNat_add, hvp]; omega⟩
  · cases hb

/-- `ringGapElem` reads an element access: its address is `(D + dY) + 8·x` on the ring. -/
private theorem ringGapElem_eval {ρ : Env} {ctx : Word} {snaps : MemSnaps} {a2 D x : SymExpr} {dY : Nat}
    {va2 : Word} (he : ringGapElem a2 = some (D, x, dY)) (h2 : a2.eval ρ ctx snaps = some va2) :
    ∃ vD vx, D.eval ρ ctx snaps = some vD ∧ x.eval ρ ctx snaps = some vx ∧ dY < 2 ^ 31 ∧
      va2.toNat = (vD.toNat + vx.toNat * 8 % 2 ^ 64 + dY) % 2 ^ 64 := by
  obtain ⟨vb2, hb2, hva2, hd2⟩ := splitAddrOff_eval h2
  unfold ringGapElem at he
  split at he
  · rename_i base x' hbs
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨vD, vx, hD, hx, hvb2⟩ := baseScaled8_eval hbs hb2
    refine ⟨vD, vx, hD, hx, hd2, ?_⟩
    rw [hva2, UInt64.toNat_add, UInt64.toNat_ofNat', hvb2,
      Nat.mod_eq_of_lt (show (splitAddrOff a2).2 < 2 ^ 64 by omega)]
    omega
  · split at he
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      refine ⟨vb2, UInt64.ofNat (((splitAddrOff a2).2 - 24) / 8), hb2, rfl, by omega, ?_⟩
      rw [hva2, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show (splitAddrOff a2).2 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show ((splitAddrOff a2).2 - 24) / 8 < 2 ^ 64 by omega)]
      omega
    · cases he

/-- Ring-gap arithmetic: `[x, x + w1)` and `[z, z + w2)` with `z = y + 8k` on the ring are disjoint
when `8L ≤ x - y`, `w1 ≤ y - x`, `k < L` and `w2 ≤ 8`. -/
private theorem ringGap_bytes {x y z : Word} {L k w1 w2 : Nat}
    (hz : z.toNat = (y.toNat + 8 * k) % 2 ^ 64)
    (hL : 8 * L ≤ (x - y).toNat) (hw1 : w1 ≤ (y - x).toNat) (hk : k < L) (hw2 : w2 ≤ 8) :
    BytesDisjoint x w1 z w2 := by
  intro i hi j hj heq
  have hx : x.toNat < 2 ^ 64 := x.toNat_lt_size
  have hy : y.toNat < 2 ^ 64 := y.toNat_lt_size
  have h := congrArg UInt64.toNat heq
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', hz] at h
  rw [UInt64.toNat_sub] at hL hw1
  omega

/-- **`ringGapDisjoint` is sound**: the two accesses are byte-disjoint. -/
theorem ringGapDisjoint_bytes {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {w1 w2 : Width} {a1 a2 : SymExpr} {va1 va2 : Word}
    (hfacts : FactsHold ρ ctx snaps facts)
    (hdisj : ringGapDisjoint facts w1 a1 w2 a2 = true)
    (h1 : a1.eval ρ ctx snaps = some va1) (h2 : a2.eval ρ ctx snaps = some va2) :
    BytesDisjoint va1 w1.bytes va2 w2.bytes := by
  unfold ringGapDisjoint at hdisj
  split at hdisj
  · cases hdisj
  · rename_i base x d2 hrg
    obtain ⟨vD, vx, hD, hx, hd2, hva2⟩ := ringGapElem_eval hrg h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true] at hdisj
    obtain ⟨⟨hw2, f, hf, hfm⟩, hw1c⟩ := hdisj
    have hYa : (SymExpr.bin .sub .w64 (.bin .add .w64 base (.imm (UInt64.ofNat d2))) a1).eval
        ρ ctx snaps = some (vD + UInt64.ofNat d2 - va1) := by
      simp [SymExpr.eval, hD, h1, Lir.BinOp.eval, X86.Encode.truncate64]
    have haY : (SymExpr.bin .sub .w64 a1 (.bin .add .w64 base (.imm (UInt64.ofNat d2)))).eval
        ρ ctx snaps = some (va1 - (vD + UInt64.ofNat d2)) := by
      simp [SymExpr.eval, hD, h1, Lir.BinOp.eval, X86.Encode.truncate64]
    have hw1v := condFromFactsEx_sound hfacts hw1c rfl hYa
    simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hw1v
    have hw1n : w1.bytes ≤ (vD + UInt64.ofNat d2 - va1).toNat := by
      have := UInt64.le_iff_toNat_le.mp hw1v
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show w1.bytes < 2 ^ 64 by have := width_bytes_le_8 w1; omega)] at this
      exact this
    split at hfm
    · rename_i l s g hpair
      simp only [Bool.and_eq_true, beq_iff_eq] at hfm
      obtain ⟨⟨⟨hs3, heqv⟩, hxl⟩, hl58⟩ := hfm
      obtain ⟨vlo, vg, hlo, hg, hle⟩ := asUlePair_eval (hfacts f hf) hpair
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64, shiftMask] at hlo
      obtain ⟨vl, hl, vs, hvs, rfl⟩ := hlo
      have hxlv := condFromFactsEx_sound hfacts hxl hx hl
      simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hxlv
      have hl58v := condFromFactsEx_sound hfacts hl58 hl rfl
      simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hl58v
      have hvxl : vx.toNat < vl.toNat := UInt64.lt_iff_toNat_lt.mp hxlv
      have hvl58 : vl.toNat < 2 ^ 58 := UInt64.lt_iff_toNat_lt.mp hl58v
      have hg' : vg = va1 - (vD + UInt64.ofNat d2) := exprEquivFacts_sound hfacts heqv hg haY
      have h3 : (vs &&& 63).toNat % 64 = 3 := by subst hs3; subst hvs; decide
      have hvlo : (vl <<< (vs &&& 63)).toNat = 8 * vl.toNat := by
        rw [UInt64.toNat_shiftLeft, h3]
        try simp only [Nat.shiftLeft_eq]
        all_goals omega
      rw [hvlo, hg'] at hle
      have hYn : (vD + UInt64.ofNat d2).toNat = (vD.toNat + d2) % 2 ^ 64 := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show d2 < 2 ^ 64 by omega)]
      apply ringGap_bytes (y := vD + UInt64.ofNat d2) (L := vl.toNat) (k := vx.toNat)
        _ hle hw1n hvxl (width_bytes_le_8 w2)
      rw [hva2, hYn]
      omega
    · cases hfm

theorem symAddrDisjointEx_bytes {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {w1 w2 : Width} {a1 a2 : SymExpr} {va1 va2 : Word}
    (hfacts : FactsHold ρ ctx snaps facts)
    (hdisj : symAddrDisjointEx facts w1 a1 w2 a2 = true)
    (h1 : a1.eval ρ ctx snaps = some va1) (h2 : a2.eval ρ ctx snaps = some va2) :
    BytesDisjoint va1 w1.bytes va2 w2.bytes := by
  unfold symAddrDisjointEx at hdisj
  by_cases h0 : symAddrDisjoint facts w1 a1 w2 a2 = true
  · exact symAddrDisjoint_bytes hfacts h0 h1 h2
  · by_cases hr : ringGapDisjoint facts w1 a1 w2 a2 = true
    · exact ringGapDisjoint_bytes hfacts hr h1 h2
    simp only [h0, hr, Bool.false_eq_true, ↓reduceIte] at hdisj
    have hs1 := splitAddrOff_eval h1
    have hs2 := splitAddrOff_eval h2
    generalize hsp1 : splitAddrOff a1 = p1 at hs1 hdisj
    generalize hsp2 : splitAddrOff a2 = p2 at hs2 hdisj
    rcases p1 with ⟨b1, d1⟩; rcases p2 with ⟨b2, d2⟩
    dsimp only at hs1 hs2 hdisj
    obtain ⟨vb1, hb1, rfl, hd1⟩ := hs1
    obtain ⟨vb2, hb2, rfl, hd2⟩ := hs2
    have hw1 := width_bytes_le_8 w1
    have hw2 := width_bytes_le_8 w2
    split at hdisj
    · rename_i hrange
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
      rcases Bool.or_eq_true_iff.mp hdisj with hsame | hdiff
      · split at hsame
        · cases hsame
        · rename_i idx hidx
          have hvb2 : ∃ vidx, idx.eval ρ ctx snaps = some vidx ∧ vb2 = vb1 + vidx := by
            cases b2 with
            | bin o w x y =>
                cases o <;> cases w <;> try simp at hidx
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hb2
                obtain ⟨vx, hx, vy, hy, rfl⟩ := hb2
                by_cases hxb : x = b1
                · simp only [hxb, ↓reduceIte, Option.some.injEq] at hidx
                  subst hxb; subst hidx; rw [hb1] at hx; cases hx; exact ⟨vy, hy, rfl⟩
                · simp only [hxb, ↓reduceIte] at hidx
                  by_cases hyb : y = b1
                  · simp only [hyb, ↓reduceIte, Option.some.injEq] at hidx
                    subst hyb; subst hidx; rw [hb1] at hy; cases hy; exact ⟨vx, hx, UInt64.add_comm vx vb1⟩
                  · simp [hyb] at hidx
            | _ => simp at hidx
          obtain ⟨vidx, hvidx, rfl⟩ := hvb2
          have hvidx_lt : vidx.toNat < 2 ^ 61 := by
            rw [Bool.or_eq_true] at hsame
            rcases hsame with hdirect | hscaled
            · rw [beq_iff_eq] at hdirect
              have hc := condFromFactsEx_sound hfacts hdirect hvidx rfl
              simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
              exact UInt64.lt_iff_toNat_lt.mp hc
            · split at hscaled
              · rename_i x s
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hscaled
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64, shiftMask] at hvidx
                obtain ⟨vx, hx, _, rfl, rfl⟩ := hvidx
                have hc := condFromFactsEx_sound hfacts hscaled.2 hx rfl
                simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
                have hvx : vx.toNat < 2 ^ 58 := UInt64.lt_iff_toNat_lt.mp hc
                have hsh : (s &&& 63).toNat % 64 = (s &&& 63).toNat := by omega
                have hpow : 2 ^ (s &&& 63).toNat ≤ 8 := by
                  have hle : 2 ^ (s &&& 63).toNat ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hscaled.1
                  omega
                have hmul : vx.toNat * 2 ^ (s &&& 63).toNat ≤ vx.toNat * 8 := Nat.mul_le_mul_left _ hpow
                rw [UInt64.toNat_shiftLeft, hsh, Nat.mod_eq_of_lt (by omega)]
                omega
              · rename_i x s
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hscaled
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hvidx
                obtain ⟨vx, hx, _, rfl, rfl⟩ := hvidx
                have hc := condFromFactsEx_sound hfacts hscaled.2 hx rfl
                simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
                have hvx : vx.toNat < 2 ^ 58 := UInt64.lt_iff_toNat_lt.mp hc
                have hmul : vx.toNat * s.toNat ≤ vx.toNat * 8 := Nat.mul_le_mul_left _ hscaled.1
                rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
                omega
              · rename_i s x _
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hscaled
                simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.some.injEq, Lir.BinOp.eval, X86.Encode.truncate64] at hvidx
                obtain ⟨_, rfl, vx, hx, rfl⟩ := hvidx
                have hc := condFromFactsEx_sound hfacts hscaled.2 hx rfl
                simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq] at hc
                have hvx : vx.toNat < 2 ^ 58 := UInt64.lt_iff_toNat_lt.mp hc
                have hmul : s.toNat * vx.toNat ≤ 8 * vx.toNat := Nat.mul_le_mul_right _ hscaled.1
                rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
                omega
              · cases hscaled
          intro i hi j hj
          have h1eq : vb1 + UInt64.ofNat d1 + UInt64.ofNat i = vb1 + UInt64.ofNat (d1 + i) := by
            rw [UInt64.add_assoc, ← UInt64.ofNat_add]
          have h2eq : vb1 + vidx + UInt64.ofNat d2 + UInt64.ofNat j =
              vb1 + UInt64.ofNat (vidx.toNat + d2 + j) := by
            rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.ofNat_add, UInt64.ofNat_add,
              UInt64.ofNat_toNat, UInt64.add_assoc]
          rw [h1eq, h2eq]
          exact add_offset_ne_of_nat_ne (by omega) (by omega) (by omega)
      · exact diffBaseDisjoint_bytes hfacts hdiff hb1 hb2
    · cases hdisj

theorem memFactSurvivesEx_read {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {mem₀ mem₁ : X86.Memory} {sm : SymMem} {w : Width} {addr : SymExpr} {va : Word}
    (hfacts : FactsHold ρ ctx snaps facts)
    (hsurv : memFactSurvivesEx facts sm w addr = true)
    (haddr : addr.eval ρ ctx snaps = some va)
    (hap : applyWrites ρ ctx snaps mem₀ sm = some mem₁) :
    mem₁.read w va = mem₀.read w va := by
  induction sm generalizing mem₁ with
  | nil => simp only [applyWrites, Option.some.injEq] at hap; subst hap; rfl
  | cons wr rest ih =>
      unfold memFactSurvivesEx at hsurv
      simp only [List.all_cons, Bool.and_eq_true] at hsurv
      obtain ⟨hd, hrest⟩ := hsurv
      simp only [applyWrites, Option.bind_eq_bind, Option.bind_eq_some_iff] at hap
      obtain ⟨mRest, hmRest, wa, hwa, wv, hwv, hwr⟩ := hap
      have hdisj := symAddrDisjointEx_bytes hfacts hd haddr hwa
      cases hwr
      rw [read_write_disjoint mRest hdisj, ih hrest hmRest]

theorem memFactFromWrites_read {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {mem₀ mem₁ : X86.Memory} {w : Width} {addr val : SymExpr} {va vv : Word}
    (hfacts : FactsHold ρ ctx snaps facts)
    (haddr : addr.eval ρ ctx snaps = some va)
    (hval : val.eval ρ ctx snaps = some vv) :
    ∀ {sm : SymMem},
      memFactFromWrites facts w addr val sm = true →
      applyWrites ρ ctx snaps mem₀ sm = some mem₁ →
      mem₁.read w va = vv
  | [], hfw, _ => by simp [memFactFromWrites] at hfw
  | wr :: rest, hfw, hap => by
      simp only [applyWrites, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hap
      obtain ⟨mRest, hmRest, wa, hwa, wv, hwv, rfl⟩ := hap
      unfold memFactFromWrites at hfw
      by_cases hmatch : (wr.width == w && exprEquivFacts facts wr.addr addr) = true
      · simp only [hmatch, ↓reduceIte] at hfw
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨hwEq, haEq⟩ := hmatch
        have hvaEq := exprEquivFacts_sound hfacts haEq hwa haddr
        subst hwEq; subst hvaEq
        cases hf : forwardVal wr.width .zero wr.val with
        | none => rw [hf] at hfw; cases hfw
        | some fv =>
            rw [hf] at hfw
            have hfv := read_forwardVal_zero (mem := mRest) (addr := wa) hf hwv
            exact exprEquivFactsEx_sound hfacts hfw hfv hval
      · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hfw
        by_cases hdisj : symAddrDisjointEx facts w addr wr.width wr.addr = true
        · simp only [hdisj, ↓reduceIte] at hfw
          have hbd := symAddrDisjointEx_bytes hfacts hdisj haddr hwa
          rw [read_write_disjoint mRest hbd]
          exact memFactFromWrites_read hfacts haddr hval hfw hmRest
        · simp [hdisj] at hfw

/-- Dummy memory used for memory-free expressions in `BlockInv.Holds`. -/
def emptyMem : X86.Memory :=
  { bytes := fun _ => 0, readable := fun _ => false, writable := fun _ => false }

/-- Semantic meaning of a block-entry (or post-call) relational invariant `inv`. -/
def BlockInv.Holds (inv : BlockInv) (ρ₁ ρ₂ : Env) (mem : X86.Memory) (ctx : Word) : Prop :=
  inv.isMemFree = true ∧
  (∀ x ∈ inv.srcDef, ρ₁[x]?.isSome = true) ∧
  (∀ p ∈ inv.tgtOf, ∃ v, ρ₂[p.1]? = some v ∧ p.2.eval ρ₁ ctx (fun _ => emptyMem) = some v) ∧
  (∀ p ∈ inv.srcEq, ∃ v, ρ₁[p.1]? = some v ∧ p.2.eval ρ₁ ctx (fun _ => emptyMem) = some v) ∧
  FactsHold ρ₁ ctx (fun _ => emptyMem) inv.facts ∧
  (∀ mf ∈ inv.memEq, ∃ va vv,
    mf.addr.eval ρ₁ ctx (fun _ => emptyMem) = some va ∧
    mf.val.eval ρ₁ ctx (fun _ => emptyMem) = some vv ∧
    mem.read mf.width va = vv)

/-! ## Segment symbolic invariants (`SegInv`) -/

/-- Full relational invariant connecting segment-entry `(ρ₁₀, mem₀)` with current
source `(ρ₁, mem₁)`, target `(ρ₂, mem₂)`, symbolic state `st`, and concrete `snaps`. -/
structure SegInv (st : SegState) (ρ₁₀ : Env) (mem₀ : X86.Memory)
    (ρ₁ : Env) (mem₁ : X86.Memory) (ρ₂ : Env) (mem₂ : X86.Memory)
    (ctx : Word) (snaps : MemSnaps) : Prop where
  snapsCons : SnapsConsistent ρ₁₀ ctx mem₀ st.snaps snaps
  snapsPos : 0 < st.snaps.size
  snaps0 : snaps 0 = mem₀
  snapsLtTab : ∀ (id : Nat) (u : List MemWrite), st.snaps[id]? = some u →
      ∀ wr ∈ u, wr.addr.snapsLt st.snaps.size ∧ wr.val.snapsLt st.snaps.size
  srcEnvEval : ∀ x v, ρ₁[x]? = some v → (srcLookup st.srcEnv x).eval ρ₁₀ ctx snaps = some v
  srcEnvLt : ∀ x, (srcLookup st.srcEnv x).snapsLt st.snaps.size
  srcDefOk : ∀ x, st.srcDef.contains x = true → ρ₁[x]?.isSome = true
  tgtEnvEval : ∀ y ey, st.tgtEnv.get? y = some ey →
      ∃ v, ρ₂[y]? = some v ∧ ey.eval ρ₁₀ ctx snaps = some v
  tgtEnvLt : ∀ y ey, st.tgtEnv.get? y = some ey → ey.snapsLt st.snaps.size
  factsHold : FactsHold ρ₁₀ ctx snaps st.facts
  factsMemFree : ∀ f ∈ st.facts, f.isMemFree = true
  memEq0Ok : ∀ mf ∈ st.memEq0, ∃ va vv,
      mf.addr.eval ρ₁₀ ctx snaps = some va ∧ mf.val.eval ρ₁₀ ctx snaps = some vv ∧
      mem₀.read mf.width va = vv
  memEq0MemFree : ∀ mf ∈ st.memEq0, mf.isMemFree = true
  smem1Ok : applyWrites ρ₁₀ ctx snaps mem₀ st.smem1 = some mem₁
  smem1Valid : ∀ wr ∈ st.smem1, wr.Valid ρ₁₀ ctx snaps
  smem1Lt : ∀ wr ∈ st.smem1, wr.snapsLt st.snaps.size
  smem2Ok : applyWrites ρ₁₀ ctx snaps mem₀ st.smem2 = some mem₂
  smem2Valid : ∀ wr ∈ st.smem2, wr.Valid ρ₁₀ ctx snaps
  smem2Lt : ∀ wr ∈ st.smem2, wr.snapsLt st.snaps.size
  safeReadsOk : ∀ p ∈ st.safeReads, ∃ va, p.2.eval ρ₁₀ ctx snaps = some va ∧
      p.2.snapsLt st.snaps.size ∧ X86.Memory.rangeAllowed mem₀.readable va p.1.bytes = true
  safeWritesOk : ∀ p ∈ st.safeWrites, ∃ va, p.2.eval ρ₁₀ ctx snaps = some va ∧
      p.2.snapsLt st.snaps.size ∧ X86.Memory.rangeAllowed mem₀.writable va p.1.bytes = true
  safeDivsOk : ∀ p ∈ st.safeDivs, ∃ vd, p.2.eval ρ₁₀ ctx snaps = some vd ∧
      p.2.snapsLt st.snaps.size ∧ p.1.truncate vd ≠ 0
  safeBsrsOk : ∀ a ∈ st.safeBsrs, ∃ va, a.eval ρ₁₀ ctx snaps = some va ∧
      a.snapsLt st.snaps.size ∧ va ≠ 0
  safeDivWidesOk : ∀ p ∈ st.safeDivWides, ∃ vhi vd,
      p.1.eval ρ₁₀ ctx snaps = some vhi ∧ p.2.eval ρ₁₀ ctx snaps = some vd ∧
      p.1.snapsLt st.snaps.size ∧ p.2.snapsLt st.snaps.size ∧
      vd.toNat ≠ 0 ∧ vhi.toNat < vd.toNat
  valsOk : ∀ (id : Nat) (e : SymExpr), st.vals[id]? = some e → ∃ v, ρ₁₀[st.valOff + id]? = some v ∧ e.eval ρ₁₀ ctx snaps = some v
  valsLt : ∀ (id : Nat) (e : SymExpr), st.vals[id]? = some e → e.snapsLt st.snaps.size
  valFresh : ∀ u, st.valOff > 0 → st.valOff + st.vals.size ≤ u → ρ₁₀[u]? = none

/-- Monotonicity of `SymExpr.eval` when binding a previously unbound virtual register `u`. -/
theorem SymExpr.eval_insert_none {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {u : VReg} {w : Word} (hnone : ρ[u]? = none) :
    ∀ {e : SymExpr} {v : Word},
      e.eval ρ ctx snaps = some v →
      e.eval (ρ.insert u w) ctx snaps = some v
  | .reg x, v, h => by
      simp only [SymExpr.eval] at h ⊢
      have hne : u ≠ x := by intro heq; subst heq; rw [hnone] at h; cases h
      rw [env_insert_ne _ _ hne]; exact h
  | .imm _, _, h => h
  | .ctx, _, h => h
  | .bin o wd a b, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨va, ha, vb, hb, hr⟩ := h
      exact ⟨va, eval_insert_none hnone ha, vb, eval_insert_none hnone hb, hr⟩
  | .select c wd a b t f, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨va, ha, vb, hb, vt, ht, vf, hf, hr⟩ := h
      exact ⟨va, eval_insert_none hnone ha, vb, eval_insert_none hnone hb,
        vt, eval_insert_none hnone ht, vf, eval_insert_none hnone hf, hr⟩
  | .test c wd a b, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨va, ha, vb, hb, hr⟩ := h
      exact ⟨va, eval_insert_none hnone ha, vb, eval_insert_none hnone hb, hr⟩
  | .bsr64 a, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨va, ha, hr⟩ := h
      exact ⟨va, eval_insert_none hnone ha, hr⟩
  | .mulHi a b, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨va, ha, vb, hb, hr⟩ := h
      exact ⟨va, eval_insert_none hnone ha, vb, eval_insert_none hnone hb, hr⟩
  | .divQ a b c, v, h | .divR a b c, v, h | .addCLo a b c, v, h
  | .addCHi a b c, v, h | .subBLo a b c, v, h | .subBHi a b c, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨va, ha, vb, hb, vc, hc, hr⟩ := h
      exact ⟨va, eval_insert_none hnone ha, vb, eval_insert_none hnone hb, vc, eval_insert_none hnone hc, hr⟩
  | .load s wd ext a, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨va, ha, hld⟩ := h
      exact ⟨va, eval_insert_none hnone ha, hld⟩

private theorem constAddr_eval_insert_none {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {u : VReg} {w : Word} (hnone : ρ[u]? = none) {ca : ConstAddr} {va : Word}
    (h : ca.eval ρ ctx snaps = some va) : ca.eval (ρ.insert u w) ctx snaps = some va := by
  cases hmb : ca.base with
  | zero => simpa [ConstAddr.eval, MemBase.eval, hmb] using h
  | ctx => simpa [ConstAddr.eval, MemBase.eval, hmb] using h
  | expr e =>
      simp only [ConstAddr.eval, MemBase.eval, hmb, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨vb, hvb, hr⟩ := h
      exact ⟨vb, SymExpr.eval_insert_none hnone hvb, hr⟩

private theorem applyWrites_insert_none {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {u : VReg} {w : Word} (hnone : ρ[u]? = none) {mem₀ : X86.Memory} :
    ∀ {ws : List MemWrite} {mem' : X86.Memory},
      applyWrites ρ ctx snaps mem₀ ws = some mem' →
      applyWrites (ρ.insert u w) ctx snaps mem₀ ws = some mem'
  | [], _, h => h
  | wr :: rest, mem', h => by
      simp only [applyWrites, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨m1, hm1, va, hva, vv, hvv, heq⟩ := h
      exact ⟨m1, applyWrites_insert_none hnone hm1, va, SymExpr.eval_insert_none hnone hva,
        vv, SymExpr.eval_insert_none hnone hvv, heq⟩

private theorem memWrite_valid_insert_none {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {u : VReg} {w : Word} (hnone : ρ[u]? = none) {wr : MemWrite}
    (h : wr.Valid ρ ctx snaps) : wr.Valid (ρ.insert u w) ctx snaps := by
  obtain ⟨va, vv, hva, hvv, hca⟩ := h
  exact ⟨va, vv, SymExpr.eval_insert_none hnone hva, SymExpr.eval_insert_none hnone hvv,
    fun c hc => constAddr_eval_insert_none hnone (hca c hc)⟩

/-- Extending `snaps` via `SnapTable.intern` preserves every field of `SegInv`. -/
theorem SegInv.liftSnaps {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps snaps' : MemSnaps} {snapsTab' : SnapTable}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (hle : st.snaps.size ≤ snapsTab'.size)
    (hagree : ∀ k < st.snaps.size, snaps' k = snaps k)
    (hcons' : SnapsConsistent ρ₁₀ ctx mem₀ snapsTab' snaps')
    (hltTab' : ∀ (id : Nat) (u : List MemWrite), snapsTab'[id]? = some u →
      ∀ wr ∈ u, wr.addr.snapsLt snapsTab'.size ∧ wr.val.snapsLt snapsTab'.size) :
    SegInv { st with snaps := snapsTab' } ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps' where
  snapsCons := hcons'
  snapsPos := Nat.lt_of_lt_of_le h.snapsPos hle
  snaps0 := (hagree 0 h.snapsPos).trans h.snaps0
  snapsLtTab := hltTab'
  srcEnvEval x v hx := by
    rw [SymExpr.eval_snaps_congr hagree (h.srcEnvLt x)]; exact h.srcEnvEval x v hx
  srcEnvLt x := SymExpr.snapsLt_mono hle (h.srcEnvLt x)
  srcDefOk := h.srcDefOk
  tgtEnvEval y ey hy := by
    obtain ⟨v, hv, hev⟩ := h.tgtEnvEval y ey hy
    exact ⟨v, hv, by rw [SymExpr.eval_snaps_congr hagree (h.tgtEnvLt y ey hy)]; exact hev⟩
  tgtEnvLt y ey hy := SymExpr.snapsLt_mono hle (h.tgtEnvLt y ey hy)
  factsHold f hf := PFact.holds_snaps_congr (h.factsMemFree f hf) (h.factsHold f hf)
  factsMemFree := h.factsMemFree
  memEq0Ok mf hmf := by
    have hmff := h.memEq0MemFree mf hmf
    simp only [MemFact.isMemFree, Bool.and_eq_true] at hmff
    obtain ⟨va, vv, ha, hv, hld⟩ := h.memEq0Ok mf hmf
    rw [SymExpr.eval_isMemFree (snaps2 := snaps') hmff.1] at ha
    rw [SymExpr.eval_isMemFree (snaps2 := snaps') hmff.2] at hv
    exact ⟨va, vv, ha, hv, hld⟩
  memEq0MemFree := h.memEq0MemFree
  smem1Ok := by
    rw [applyWrites_snaps_congr hagree (fun wr hwr => ⟨(h.smem1Lt wr hwr).1, (h.smem1Lt wr hwr).2.1⟩)]
    exact h.smem1Ok
  smem1Valid wr hwr := MemWrite.valid_snaps_congr (fun k hk => (hagree k hk).symm) (h.smem1Lt wr hwr) (h.smem1Valid wr hwr)
  smem1Lt wr hwr := MemWrite.snapsLt_mono hle (h.smem1Lt wr hwr)
  smem2Ok := by
    rw [applyWrites_snaps_congr hagree (fun wr hwr => ⟨(h.smem2Lt wr hwr).1, (h.smem2Lt wr hwr).2.1⟩)]
    exact h.smem2Ok
  smem2Valid wr hwr := MemWrite.valid_snaps_congr (fun k hk => (hagree k hk).symm) (h.smem2Lt wr hwr) (h.smem2Valid wr hwr)
  smem2Lt wr hwr := MemWrite.snapsLt_mono hle (h.smem2Lt wr hwr)
  safeReadsOk p hp := by
    obtain ⟨va, hva, hlt, hr⟩ := h.safeReadsOk p hp
    exact ⟨va, by rw [SymExpr.eval_snaps_congr hagree hlt]; exact hva, SymExpr.snapsLt_mono hle hlt, hr⟩
  safeWritesOk p hp := by
    obtain ⟨va, hva, hlt, hw⟩ := h.safeWritesOk p hp
    exact ⟨va, by rw [SymExpr.eval_snaps_congr hagree hlt]; exact hva, SymExpr.snapsLt_mono hle hlt, hw⟩
  safeDivsOk p hp := by
    obtain ⟨vd, hvd, hlt, hnz⟩ := h.safeDivsOk p hp
    exact ⟨vd, by rw [SymExpr.eval_snaps_congr hagree hlt]; exact hvd, SymExpr.snapsLt_mono hle hlt, hnz⟩
  safeBsrsOk a ha := by
    obtain ⟨va, hva, hlt, hnz⟩ := h.safeBsrsOk a ha
    exact ⟨va, by rw [SymExpr.eval_snaps_congr hagree hlt]; exact hva, SymExpr.snapsLt_mono hle hlt, hnz⟩
  safeDivWidesOk p hp := by
    obtain ⟨vhi, vd, hhi, hd, hlt1, hlt2, hnz, hlt⟩ := h.safeDivWidesOk p hp
    exact ⟨vhi, vd,
      by rw [SymExpr.eval_snaps_congr hagree hlt1]; exact hhi,
      by rw [SymExpr.eval_snaps_congr hagree hlt2]; exact hd,
      SymExpr.snapsLt_mono hle hlt1, SymExpr.snapsLt_mono hle hlt2, hnz, hlt⟩
  valsOk id e hget := by
    obtain ⟨v, hv, hev⟩ := h.valsOk id e hget
    exact ⟨v, hv, by rw [SymExpr.eval_snaps_congr hagree (h.valsLt id e hget)]; exact hev⟩
  valsLt id e hget := SymExpr.snapsLt_mono hle (h.valsLt id e hget)
  valFresh := h.valFresh

theorem SegState.internExpr_snaps (st : SegState) (e : SymExpr) :
    (st.internExpr e).2.snaps = st.snaps := by
  unfold SegState.internExpr
  split
  · rfl
  · split <;> rfl

/-- Soundness of hash-consing an expression `e` via `SegState.internExpr`. -/
theorem segInv_internExpr {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} {e : SymExpr} {v : Word}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (he : e.eval ρ₁₀ ctx snaps = some v) (hlt : e.snapsLt st.snaps.size) :
    ∃ ρ₁₀',
      SegInv (st.internExpr e).2 ρ₁₀' mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps ∧
      (st.internExpr e).1.eval ρ₁₀' ctx snaps = some v ∧
      (st.internExpr e).1.snapsLt (st.internExpr e).2.snaps.size ∧
      (∀ (ex : SymExpr) (w : Word), ex.eval ρ₁₀ ctx snaps = some w → ex.eval ρ₁₀' ctx snaps = some w) := by
  unfold SegState.internExpr
  by_cases hskip : (e.fitsSize checkMaxSymSize || st.valOff == 0) = true
  · simp only [hskip, ↓reduceIte]
    exact ⟨ρ₁₀, h, he, hlt, fun _ _ hx => hx⟩
  · have hpos : st.valOff > 0 := Nat.pos_of_ne_zero (fun h0 => hskip (by simp [h0]))
    have hskipF : (e.fitsSize checkMaxSymSize || st.valOff == 0) = false := Bool.eq_false_iff.mpr hskip
    simp only [hskipF, Bool.false_eq_true, ↓reduceIte]
    cases hfind : st.vals.findIdx? (· == e) with
    | some idx =>
        have hidx_lt : idx < st.vals.size := (Array.findIdx?_eq_some_iff_findIdx_eq.mp hfind).1
        have hpred : (st.vals[idx] == e) = true := (Array.findIdx?_eq_some_iff_getElem.mp hfind).2.1
        have hget : st.vals[idx]? = some e := by
          rw [Array.getElem?_eq_getElem hidx_lt, beq_iff_eq.mp hpred]
        obtain ⟨v', hv', hev'⟩ := h.valsOk idx e hget
        rw [he] at hev'; cases hev'
        exact ⟨ρ₁₀, h, hv', trivial, fun _ _ hx => hx⟩
    | none =>
        let u := st.valOff + st.vals.size
        have hnone : ρ₁₀[u]? = none := h.valFresh u hpos (Nat.le_refl _)
        let ρ₁₀' := ρ₁₀.insert u v
        have hmono : ∀ (ex : SymExpr) (w : Word), ex.eval ρ₁₀ ctx snaps = some w → ex.eval ρ₁₀' ctx snaps = some w :=
          fun _ _ hx => SymExpr.eval_insert_none hnone hx
        refine ⟨ρ₁₀', ?_, env_insert_self _ _ _, trivial, hmono⟩
        exact
          { snapsCons := fun id ws hget => applyWrites_insert_none hnone (h.snapsCons id ws hget)
            snapsPos := h.snapsPos
            snaps0 := h.snaps0
            snapsLtTab := h.snapsLtTab
            srcEnvEval := fun x vx hx => hmono _ _ (h.srcEnvEval x vx hx)
            srcEnvLt := h.srcEnvLt
            srcDefOk := h.srcDefOk
            tgtEnvEval := fun y ey hy => by
              obtain ⟨vy, hvy, hey⟩ := h.tgtEnvEval y ey hy
              exact ⟨vy, hvy, hmono _ _ hey⟩
            tgtEnvLt := h.tgtEnvLt
            factsHold := fun f hf => by
              obtain ⟨v1, v2, h1, h2, hc⟩ := h.factsHold f hf
              exact ⟨v1, v2, hmono _ _ h1, hmono _ _ h2, hc⟩
            factsMemFree := h.factsMemFree
            memEq0Ok := fun mf hmf => by
              obtain ⟨va, vv, ha, hv, hr⟩ := h.memEq0Ok mf hmf
              exact ⟨va, vv, hmono _ _ ha, hmono _ _ hv, hr⟩
            memEq0MemFree := h.memEq0MemFree
            smem1Ok := applyWrites_insert_none hnone h.smem1Ok
            smem1Valid := fun wr hwr => memWrite_valid_insert_none hnone (h.smem1Valid wr hwr)
            smem1Lt := h.smem1Lt
            smem2Ok := applyWrites_insert_none hnone h.smem2Ok
            smem2Valid := fun wr hwr => memWrite_valid_insert_none hnone (h.smem2Valid wr hwr)
            smem2Lt := h.smem2Lt
            safeReadsOk := fun p hp => by
              obtain ⟨va, hva, hl, hr⟩ := h.safeReadsOk p hp
              exact ⟨va, hmono _ _ hva, hl, hr⟩
            safeWritesOk := fun p hp => by
              obtain ⟨va, hva, hl, hw⟩ := h.safeWritesOk p hp
              exact ⟨va, hmono _ _ hva, hl, hw⟩
            safeDivsOk := fun p hp => by
              obtain ⟨vd, hvd, hl, hnz⟩ := h.safeDivsOk p hp
              exact ⟨vd, hmono _ _ hvd, hl, hnz⟩
            safeBsrsOk := fun a ha => by
              obtain ⟨va, hva, hl, hnz⟩ := h.safeBsrsOk a ha
              exact ⟨va, hmono _ _ hva, hl, hnz⟩
            safeDivWidesOk := fun p hp => by
              obtain ⟨vhi, vd, hhi, hd, hl1, hl2, hnz, hlt'⟩ := h.safeDivWidesOk p hp
              exact ⟨vhi, vd, hmono _ _ hhi, hmono _ _ hd, hl1, hl2, hnz, hlt'⟩
            valsOk := fun id e0 hget => by
              by_cases hid : id < st.vals.size
              · rw [Array.getElem?_push_lt hid] at hget
                have hget' : st.vals[id]? = some e0 := by rw [Array.getElem?_eq_getElem hid]; exact hget
                obtain ⟨v0, hv0, hev0⟩ := h.valsOk id e0 hget'
                have hne : u ≠ st.valOff + id := Nat.ne_of_gt (Nat.add_lt_add_left hid st.valOff)
                exact ⟨v0, by rw [env_insert_ne _ _ hne]; exact hv0, hmono _ _ hev0⟩
              · by_cases heq : id = st.vals.size
                · subst heq
                  rw [Array.getElem?_push_size] at hget
                  simp only [Option.some.injEq] at hget; subst hget
                  exact ⟨v, env_insert_self _ _ _, hmono _ _ he⟩
                · rw [Array.getElem?_eq_none (by simp; omega)] at hget
                  cases hget
            valsLt := fun id e0 hget => by
              by_cases hid : id < st.vals.size
              · rw [Array.getElem?_push_lt hid] at hget
                have hget' : st.vals[id]? = some e0 := by rw [Array.getElem?_eq_getElem hid]; exact hget
                exact h.valsLt id e0 hget'
              · by_cases heq : id = st.vals.size
                · subst heq
                  rw [Array.getElem?_push_size] at hget
                  simp only [Option.some.injEq] at hget; subst hget; exact hlt
                · rw [Array.getElem?_eq_none (by simp; omega)] at hget
                  cases hget
            valFresh := fun z hpos' hge => by
              simp only [Array.size_push] at hge
              have hne : u ≠ z := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self u) hge)
              rw [env_insert_ne _ _ hne]
              exact h.valFresh z hpos' (Nat.le_of_succ_le hge) }

theorem SymExpr.isMemFree_of_snapsLt_zero :
    ∀ {e : SymExpr}, e.snapsLt 0 → e.isMemFree = true
  | .reg _, _ | .imm _, _ | .ctx, _ => rfl
  | .bin _ _ a b, ⟨ha, hb⟩ | .test _ _ a b, ⟨ha, hb⟩ | .mulHi a b, ⟨ha, hb⟩ => by
      simp [SymExpr.isMemFree, isMemFree_of_snapsLt_zero ha, isMemFree_of_snapsLt_zero hb]
  | .select _ _ a b t f, ⟨ha, hb, ht, hf⟩ => by
      simp [SymExpr.isMemFree, isMemFree_of_snapsLt_zero ha, isMemFree_of_snapsLt_zero hb,
        isMemFree_of_snapsLt_zero ht, isMemFree_of_snapsLt_zero hf]
  | .bsr64 a, ha => by simp [SymExpr.isMemFree, isMemFree_of_snapsLt_zero (e := a) ha]
  | .divQ a b c, ⟨ha, hb, hc⟩ | .divR a b c, ⟨ha, hb, hc⟩ | .addCLo a b c, ⟨ha, hb, hc⟩
  | .addCHi a b c, ⟨ha, hb, hc⟩ | .subBLo a b c, ⟨ha, hb, hc⟩ | .subBHi a b c, ⟨ha, hb, hc⟩ => by
      simp [SymExpr.isMemFree, isMemFree_of_snapsLt_zero ha, isMemFree_of_snapsLt_zero hb,
        isMemFree_of_snapsLt_zero hc]
  | .load snap _ _ _, ⟨hs, _⟩ => absurd hs (Nat.not_lt_zero snap)

theorem SymExpr.isMemFree_subst {f : VReg → SymExpr}
    (hf : ∀ x, (f x).isMemFree = true) :
    ∀ {e : SymExpr}, e.isMemFree = true → (e.subst f).isMemFree = true
  | .reg x, _ => hf x
  | .imm _, _ | .ctx, _ => rfl
  | .bin _ _ a b, h | .test _ _ a b, h | .mulHi a b, h => by
      simp only [SymExpr.isMemFree, Bool.and_eq_true] at h
      simp [SymExpr.subst, SymExpr.isMemFree, isMemFree_subst hf h.1, isMemFree_subst hf h.2]
  | .select _ _ a b t e, h => by
      simp only [SymExpr.isMemFree, Bool.and_eq_true] at h
      simp [SymExpr.subst, SymExpr.isMemFree, isMemFree_subst hf h.1.1.1, isMemFree_subst hf h.1.1.2,
        isMemFree_subst hf h.1.2, isMemFree_subst hf h.2]
  | .bsr64 a, h => by simp [SymExpr.subst, SymExpr.isMemFree, isMemFree_subst hf (e := a) h]
  | .divQ a b c, h | .divR a b c, h | .addCLo a b c, h | .addCHi a b c, h
  | .subBLo a b c, h | .subBHi a b c, h => by
      simp only [SymExpr.isMemFree, Bool.and_eq_true] at h
      simp [SymExpr.subst, SymExpr.isMemFree, isMemFree_subst hf h.1.1, isMemFree_subst hf h.1.2,
        isMemFree_subst hf h.2]
  | .load .., h => by simp [SymExpr.isMemFree] at h

theorem SymExpr.eval_subst_eq {ρ : Env} {ctx : Word} {snaps : MemSnaps} {f : VReg → SymExpr}
    (hsub : ∀ x, (f x).eval ρ ctx snaps = ρ[x]?) :
    ∀ (e : SymExpr), (e.subst f).eval ρ ctx snaps = e.eval ρ ctx snaps
  | .reg x => hsub x
  | .imm _ | .ctx => rfl
  | .bin o w a b => by simp only [SymExpr.subst, SymExpr.eval, eval_subst_eq hsub a, eval_subst_eq hsub b]
  | .select c w a b t e => by
      simp only [SymExpr.subst, SymExpr.eval, eval_subst_eq hsub a, eval_subst_eq hsub b,
        eval_subst_eq hsub t, eval_subst_eq hsub e]
  | .test c w a b => by simp only [SymExpr.subst, SymExpr.eval, eval_subst_eq hsub a, eval_subst_eq hsub b]
  | .bsr64 a => by simp only [SymExpr.subst, SymExpr.eval, eval_subst_eq hsub a]
  | .mulHi a b => by simp only [SymExpr.subst, SymExpr.eval, eval_subst_eq hsub a, eval_subst_eq hsub b]
  | .divQ a b c | .divR a b c | .addCLo a b c | .addCHi a b c | .subBLo a b c | .subBHi a b c => by
      simp only [SymExpr.subst, SymExpr.eval, eval_subst_eq hsub a, eval_subst_eq hsub b, eval_subst_eq hsub c]
  | .load s w e a => by simp only [SymExpr.subst, SymExpr.eval, eval_subst_eq hsub a]

/-- Initialization of `SegInv` from `BlockInv.Holds`. -/
theorem segInv_ofInv {inv : BlockInv} {ρ₁₀ ρ₂₀ : Env} {mem₀ : X86.Memory} {ctx : Word}
    (hinv : inv.Holds ρ₁₀ ρ₂₀ mem₀ ctx) :
    SegInv (SegState.ofInv inv) ρ₁₀ mem₀ ρ₁₀ mem₀ ρ₂₀ mem₀ ctx (fun _ => mem₀) := by
  obtain ⟨hmf, hdef, htgt, hseq, hfacts, hmemEq⟩ := hinv
  simp only [BlockInv.isMemFree, Bool.and_eq_true, List.all_eq_true] at hmf
  obtain ⟨⟨⟨hmfTgt, hmfSrc⟩, hmfFacts⟩, hmfMem⟩ := hmf
  let srcEnv0 := Src.NatMap.ofList (inv.srcEq.map fun (x, e) => (x, e.norm))
  have hsub_exact : ∀ x, (srcLookup srcEnv0 x).eval ρ₁₀ ctx (fun _ => mem₀) = ρ₁₀[x]? := by
    intro x
    unfold srcLookup Src.NatMap.getD
    cases hg : srcEnv0.get? x with
    | none => rfl
    | some e =>
        have hp : ∃ e0, (x, e0) ∈ inv.srcEq ∧ e = e0.norm :=
          natMap_ofList_holds (P := fun k val => ∃ e0, (k, e0) ∈ inv.srcEq ∧ val = e0.norm)
            (fun p hp => by
              simp only [List.mem_map] at hp
              obtain ⟨⟨k0, e0⟩, hmem, rfl⟩ := hp
              exact ⟨e0, hmem, rfl⟩) hg
        obtain ⟨e0, hmem, rfl⟩ := hp
        obtain ⟨v0, hv0, he0⟩ := hseq (x, e0) hmem
        rw [SymExpr.eval_isMemFree (snaps2 := fun _ => mem₀) (hmfSrc (x, e0) hmem)] at he0
        simp only [Option.getD_some]
        rw [SymExpr.norm_sound he0, hv0]
  have hsub_mf : ∀ x, (srcLookup srcEnv0 x).isMemFree = true := by
    intro x
    unfold srcLookup Src.NatMap.getD
    cases hg : srcEnv0.get? x with
    | none => rfl
    | some e =>
        have hp : ∃ e0, (x, e0) ∈ inv.srcEq ∧ e = e0.norm :=
          natMap_ofList_holds (P := fun k val => ∃ e0, (k, e0) ∈ inv.srcEq ∧ val = e0.norm)
            (fun p hp => by
              simp only [List.mem_map] at hp
              obtain ⟨⟨k0, e0⟩, hmem, rfl⟩ := hp
              exact ⟨e0, hmem, rfl⟩) hg
        obtain ⟨e0, hmem, rfl⟩ := hp
        exact SymExpr.isMemFree_of_snapsLt_zero
          (SymExpr.norm_snapsLt (SymExpr.snapsLt_of_isMemFree (hmfSrc (x, e0) hmem) 0))
  refine
    { snapsCons := fun id ws hget => by
        cases id with
        | zero => simp [SegState.ofInv, SnapTable.init] at hget; subst hget; rfl
        | succ _ => simp [SegState.ofInv, SnapTable.init] at hget
      snapsPos := by simp [SegState.ofInv, SnapTable.init]
      snaps0 := rfl
      snapsLtTab := fun id u hget wr hwr => by
        cases id with
        | zero => simp [SegState.ofInv, SnapTable.init] at hget; subst hget; cases hwr
        | succ _ => simp [SegState.ofInv, SnapTable.init] at hget
      srcEnvEval := fun x v hx => by
        change (srcLookup srcEnv0 x).eval ρ₁₀ ctx (fun _ => mem₀) = some v
        rw [hsub_exact x, hx]
      srcEnvLt := fun x =>
        SymExpr.snapsLt_of_isMemFree (hsub_mf x) _
      srcDefOk := fun x hx => hdef x (natSet_contains_ofList hx)
      tgtEnvEval := fun y ey hy => by
        have hp : ∃ e0, (y, e0) ∈ inv.tgtOf ∧ ey = (e0.subst (srcLookup srcEnv0)).norm :=
          natMap_ofList_holds
            (P := fun k val => ∃ e0, (k, e0) ∈ inv.tgtOf ∧ val = (e0.subst (srcLookup srcEnv0)).norm)
            (fun p hp => by
              simp only [List.mem_map] at hp
              obtain ⟨⟨k0, e0⟩, hmem, rfl⟩ := hp
              exact ⟨e0, hmem, rfl⟩) hy
        obtain ⟨e0, hmem, rfl⟩ := hp
        obtain ⟨v, hv, he0⟩ := htgt (y, e0) hmem
        rw [SymExpr.eval_isMemFree (snaps2 := fun _ => mem₀) (hmfTgt (y, e0) hmem)] at he0
        have he1 : (e0.subst (srcLookup srcEnv0)).eval ρ₁₀ ctx (fun _ => mem₀) = some v := by
          rw [SymExpr.eval_subst_eq hsub_exact]; exact he0
        exact ⟨v, hv, SymExpr.norm_sound he1⟩
      tgtEnvLt := fun y ey hy => by
        have hp : ∃ e0, (y, e0) ∈ inv.tgtOf ∧ ey = (e0.subst (srcLookup srcEnv0)).norm :=
          natMap_ofList_holds
            (P := fun k val => ∃ e0, (k, e0) ∈ inv.tgtOf ∧ val = (e0.subst (srcLookup srcEnv0)).norm)
            (fun p hp => by
              simp only [List.mem_map] at hp
              obtain ⟨⟨k0, e0⟩, hmem, rfl⟩ := hp
              exact ⟨e0, hmem, rfl⟩) hy
        obtain ⟨e0, hmem, rfl⟩ := hp
        exact SymExpr.norm_snapsLt
          (SymExpr.snapsLt_of_isMemFree (SymExpr.isMemFree_subst hsub_mf (hmfTgt (y, e0) hmem)) _)
      factsHold := fun f hf => by
        simp only [SegState.ofInv, List.mem_map] at hf
        obtain ⟨f0, hf0, rfl⟩ := hf
        obtain ⟨v1, v2, h1, h2, hc⟩ := PFact.holds_snaps_congr (hmfFacts f0 hf0) (hfacts f0 hf0)
        exact ⟨v1, v2, by rw [SymExpr.eval_subst_eq hsub_exact]; exact h1,
          by rw [SymExpr.eval_subst_eq hsub_exact]; exact h2, hc⟩
      factsMemFree := fun f hf => by
        simp only [SegState.ofInv, List.mem_map] at hf
        obtain ⟨f0, hf0, rfl⟩ := hf
        have hmf0 := hmfFacts f0 hf0
        simp only [PFact.isMemFree, Bool.and_eq_true] at hmf0 ⊢
        exact ⟨SymExpr.isMemFree_subst hsub_mf hmf0.1, SymExpr.isMemFree_subst hsub_mf hmf0.2⟩
      memEq0Ok := fun mf hmf' => by
        simp only [SegState.ofInv, List.mem_map] at hmf'
        obtain ⟨m0, hm0, rfl⟩ := hmf'
        have hm0f := hmfMem m0 hm0
        simp only [MemFact.isMemFree, Bool.and_eq_true] at hm0f
        obtain ⟨va, vv, ha, hv, hld⟩ := hmemEq m0 hm0
        rw [SymExpr.eval_isMemFree (snaps2 := fun _ => mem₀) hm0f.1] at ha
        rw [SymExpr.eval_isMemFree (snaps2 := fun _ => mem₀) hm0f.2] at hv
        refine ⟨va, vv, ?_, ?_, hld⟩
        · exact SymExpr.norm_sound (by rw [SymExpr.eval_subst_eq hsub_exact]; exact ha)
        · exact SymExpr.norm_sound (by rw [SymExpr.eval_subst_eq hsub_exact]; exact hv)
      memEq0MemFree := fun mf hmf' => by
        simp only [SegState.ofInv, List.mem_map] at hmf'
        obtain ⟨m0, hm0, rfl⟩ := hmf'
        have hm0f := hmfMem m0 hm0
        simp only [MemFact.isMemFree, Bool.and_eq_true] at hm0f ⊢
        exact ⟨SymExpr.isMemFree_of_snapsLt_zero (SymExpr.norm_snapsLt
                (SymExpr.snapsLt_of_isMemFree (SymExpr.isMemFree_subst hsub_mf hm0f.1) 0)),
               SymExpr.isMemFree_of_snapsLt_zero (SymExpr.norm_snapsLt
                (SymExpr.snapsLt_of_isMemFree (SymExpr.isMemFree_subst hsub_mf hm0f.2) 0))⟩
      smem1Ok := rfl
      smem1Valid := fun _ h => by cases h
      smem1Lt := fun _ h => by cases h
      smem2Ok := rfl
      smem2Valid := fun _ h => by cases h
      smem2Lt := fun _ h => by cases h
      safeReadsOk := fun _ h => by cases h
      safeWritesOk := fun _ h => by cases h
      safeDivsOk := fun _ h => by cases h
      safeBsrsOk := fun _ h => by cases h
      safeDivWidesOk := fun _ h => by cases h
      valsOk := fun _ _ h => by simp [SegState.ofInv] at h
      valsLt := fun _ _ h => by simp [SegState.ofInv] at h
      valFresh := fun _ h => by simp [SegState.ofInv] at h }

theorem segInv_ofInvWith {valOff : VReg} {inv : BlockInv} {ρ₁₀ ρ₂₀ : Env} {mem₀ : X86.Memory} {ctx : Word}
    (hfresh : ∀ u, valOff > 0 → valOff ≤ u → ρ₁₀[u]? = none)
    (h : inv.Holds ρ₁₀ ρ₂₀ mem₀ ctx) :
    SegInv { SegState.ofInv inv with valOff } ρ₁₀ mem₀ ρ₁₀ mem₀ ρ₂₀ mem₀ ctx (fun _ => mem₀) :=
  { segInv_ofInv h with
    valsOk := fun _ _ hg => by simp [SegState.ofInv] at hg
    valsLt := fun _ _ hg => by simp [SegState.ofInv] at hg
    valFresh := fun u hpos hge => by
      simp only [SegState.ofInv, Array.size_empty, Nat.add_zero] at hge
      exact hfresh u hpos hge }

/-! ## Stepping source statements (`stepSrcStmt_sound`, `stepSrcList_sound`) -/

private theorem toConstAddr_snapsLt {bound : Nat} {lookup : VReg → SymExpr}
    (hlk : ∀ x, (lookup x).snapsLt bound) (m : Addr) {ca : ConstAddr}
    (hca : toConstAddr lookup m = some ca) : ca.snapsLt bound := by
  unfold toConstAddr at hca
  split at hca
  · cases hca
  · simp only [Option.some.injEq] at hca; subst hca
    cases m.base with
    | none => trivial
    | some b => cases b with
      | ctx => trivial
      | v x => exact SymExpr.norm_snapsLt (hlk x)

theorem stepSrcRhs_sound {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} {r : Rhs} {v : Word}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (hr : r.eval ρ₁ mem₁ ctx = some v) :
    let (e, st') := stepSrcRhs st r
    ∃ snaps',
      SegInv st' ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps' ∧
      e.eval ρ₁₀ ctx snaps' = some v ∧
      e.snapsLt st'.snaps.size := by
  cases r with
  | arg a =>
      simp only [Rhs.eval] at hr
      have he := SymExpr.norm_sound (argToSym_eval h.srcEnvEval hr)
      have hlt := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt a)
      exact ⟨snaps, h, he, hlt⟩
  | bin o w a b =>
      simp only [Rhs.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨va, ha, vb, hb, ho⟩ := hr
      have hea := SymExpr.norm_sound (argToSym_eval h.srcEnvEval ha)
      have heb := SymExpr.norm_sound (argToSym_eval h.srcEnvEval hb)
      have hlta := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt a)
      have hltb := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt b)
      refine ⟨snaps, ?_, mkBin_sound hea heb ho, mkBin_snapsLt hlta hltb⟩
      refine { h with safeDivsOk := fun p hp => ?_ }
      dsimp only at hp
      split at hp
      · rename_i hdiv
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · refine ⟨vb, heb, hltb, ?_⟩
          rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hdiv
          rcases hdiv with rfl | rfl <;>
          · simp only [BinOp.eval] at ho
            split at ho
            · cases ho
            · rename_i hnz; simpa using hnz
        · exact h.safeDivsOk p hp
      · exact h.safeDivsOk p hp
  | load w ext m =>
      simp only [Rhs.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨va, hm, hld⟩ := hr
      have haddr := SymExpr.normFacts_sound h.factsHold (SymExpr.norm_sound (addrToSym_eval h.srcEnvEval hm))
      have haddr_lt := SymExpr.normFacts_snapsLt st.facts (SymExpr.norm_snapsLt (addrToSym_snapsLt h.srcEnvLt m))
      have hca : ∀ c, toConstAddr (srcLookup st.srcEnv) m = some c → c.eval ρ₁₀ ctx snaps = some va :=
        fun c hc => toConstAddr_eval_src h.srcEnvEval hm hc
      have hread_ok : X86.Memory.rangeAllowed mem₀.readable va w.bytes = true := by
        have hperms := applyWrites_perms h.smem1Ok
        unfold loadWord X86.Memory.read? at hld
        by_cases hra : X86.Memory.rangeAllowed mem₁.readable va w.bytes = true
        · rw [← hperms.1]; exact hra
        · simp [hra] at hld
      have haux := SymMem.readAux_sound hca h.smem1Valid h.smem1Ok hld
      have haux_lt := readAux_suffix_snapsLt (w := w) (e := ext) (ca := toConstAddr (srcLookup st.srcEnv) m) h.smem1Lt
      simp only [stepSrcRhs]
      cases hhit : (if ext == .zero && memFactSurvivesEx st.facts st.smem1 w ((addrToSym (srcLookup st.srcEnv) m).norm.normFacts st.facts) then
          (st.memEq0.find? fun mf => mf.width == w && exprEquivFacts st.facts mf.addr ((addrToSym (srcLookup st.srcEnv) m).norm.normFacts st.facts)).map
            fun mf => mf.val.norm
        else none) with
      | some vExpr =>
          dsimp only
          by_cases hcond : (ext == .zero && memFactSurvivesEx st.facts st.smem1 w ((addrToSym (srcLookup st.srcEnv) m).norm.normFacts st.facts)) = true
          · simp only [hcond, ↓reduceIte, Option.map_eq_some_iff] at hhit
            obtain ⟨mf, hfind, rfl⟩ := hhit
            have hmfMem := List.mem_of_find?_eq_some hfind
            have hmfPred := List.find?_some hfind
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond hmfPred
            obtain ⟨rfl, hsurv⟩ := hcond
            obtain ⟨hwEq, haEq⟩ := hmfPred
            obtain ⟨va0, vv0, hva0, hvv0, hr0⟩ := h.memEq0Ok mf hmfMem
            have hva_eq := exprEquivFacts_sound h.factsHold haEq hva0 haddr
            have hr_eq := memFactSurvivesEx_read h.factsHold hsurv haddr h.smem1Ok
            have hv_eq : v = vv0 := by
              have hrv := loadWord_zero_read hld
              rw [hr_eq, ← hwEq, ← hva_eq, hr0] at hrv
              exact hrv.symm
            subst hv_eq
            have hmff := h.memEq0MemFree mf hmfMem
            simp only [MemFact.isMemFree, Bool.and_eq_true] at hmff
            refine ⟨snaps, { h with safeReadsOk := fun p hp => ?_ },
              SymExpr.norm_sound hvv0, SymExpr.norm_snapsLt (SymExpr.snapsLt_of_isMemFree hmff.2 st.snaps.size)⟩
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact ⟨va, haddr, haddr_lt, hread_ok⟩
            · exact h.safeReadsOk p hp
          · simp [hcond] at hhit
      | none =>
          dsimp only
          simp only [SymMem.read]
          cases hraw : SymMem.readAux w ext (toConstAddr (srcLookup st.srcEnv) m) st.smem1 with
          | inl fe =>
              rw [hraw] at haux haux_lt
              refine ⟨snaps, { h with safeReadsOk := fun p hp => ?_ }, SymExpr.norm_sound haux, SymExpr.norm_snapsLt haux_lt⟩
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp
              · exact ⟨va, haddr, haddr_lt, hread_ok⟩
              · exact h.safeReadsOk p hp
          | inr ws =>
              rw [hraw] at haux haux_lt
              dsimp only
              obtain ⟨mws, hmws, hld_ws⟩ := haux
              cases hfw : forwardWideBytes w ext ((addrToSym (srcLookup st.srcEnv) m).norm.normFacts st.facts).norm ws with
              | some fe =>
                  have hfe := forwardWideBytes_sound hfw hmws (SymExpr.norm_sound haddr) hld_ws
                  obtain ⟨vWide, hvw_lt, hfv⟩ := forwardWideBytes_extract hfw (fun wr hwr => (haux_lt wr hwr).2.1)
                  have hfe_lt : fe.snapsLt st.snaps.size := by
                    unfold forwardVal at hfv
                    cases w with
                    | w64 => simp only [Option.some.injEq] at hfv; subst hfv; exact hvw_lt
                    | w8 | w16 | w32 => simp only [Option.some.injEq] at hfv; subst hfv; exact mkBin_snapsLt hvw_lt trivial
                  refine ⟨snaps, { h with safeReadsOk := fun p hp => ?_ }, SymExpr.norm_sound hfe, SymExpr.norm_snapsLt hfe_lt⟩
                  simp only [List.mem_cons] at hp
                  rcases hp with rfl | hp
                  · exact ⟨va, haddr, haddr_lt, hread_ok⟩
                  · exact h.safeReadsOk p hp
              | none =>
                  have hin := SnapTable.intern_sound h.snapsCons h.snapsLtTab
                    (fun wr hwr => ⟨(haux_lt wr hwr).1, (haux_lt wr hwr).2.1⟩) hmws
                  generalize hint_eq : st.snaps.intern ws = pair at hin ⊢
                  obtain ⟨id, snapsTab'⟩ := pair
                  dsimp only at hin ⊢
                  obtain ⟨snaps', hid, hle, hagree, hsid, hcons', hltTab'⟩ := hin
                  have hlift := h.liftSnaps hle hagree hcons' hltTab'
                  have haddr' : ((addrToSym (srcLookup st.srcEnv) m).norm.normFacts st.facts).eval ρ₁₀ ctx snaps' = some va := by
                    rw [SymExpr.eval_snaps_congr hagree haddr_lt]; exact haddr
                  have heval : (SymExpr.load id w ext ((addrToSym (srcLookup st.srcEnv) m).norm.normFacts st.facts).norm).eval ρ₁₀ ctx snaps' = some v := by
                    simp only [SymExpr.eval, Option.bind_eq_bind, SymExpr.norm_sound haddr', Option.bind_some, hsid, hld_ws]
                  refine ⟨snaps', { hlift with safeReadsOk := fun p hp => ?_ },
                    SymExpr.norm_sound heval,
                    SymExpr.norm_snapsLt ⟨hid, SymExpr.norm_snapsLt (SymExpr.snapsLt_mono hle haddr_lt)⟩⟩
                  simp only [List.mem_cons] at hp
                  rcases hp with rfl | hp
                  · exact ⟨va, haddr', SymExpr.snapsLt_mono hle haddr_lt, hread_ok⟩
                  · exact hlift.safeReadsOk p hp
  | addr m =>
      simp only [Rhs.eval] at hr
      have he := SymExpr.norm_sound (addrToSym_eval h.srcEnvEval hr)
      have hlt := SymExpr.norm_snapsLt (addrToSym_snapsLt h.srcEnvLt m)
      exact ⟨snaps, h, he, hlt⟩
  | select c w a b t f =>
      simp only [Rhs.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hr
      obtain ⟨va, ha, vb, hb, vt, ht, vf, hf, rfl⟩ := hr
      have he : (SymExpr.select c w (argToSym (srcLookup st.srcEnv) a) (argToSym (srcLookup st.srcEnv) b)
          (argToSym (srcLookup st.srcEnv) t) (argToSym (srcLookup st.srcEnv) f)).eval ρ₁₀ ctx snaps =
          some (if c.holds w va vb then vt else vf) := by
        simp only [SymExpr.eval, Option.bind_eq_bind, argToSym_eval h.srcEnvEval ha,
          argToSym_eval h.srcEnvEval hb, argToSym_eval h.srcEnvEval ht,
          argToSym_eval h.srcEnvEval hf, Option.bind_some]
      exact ⟨snaps, h, SymExpr.norm_sound he, SymExpr.norm_snapsLt
        ⟨argToSym_snapsLt h.srcEnvLt a, argToSym_snapsLt h.srcEnvLt b,
         argToSym_snapsLt h.srcEnvLt t, argToSym_snapsLt h.srcEnvLt f⟩⟩
  | test c w a b =>
      simp only [Rhs.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hr
      obtain ⟨va, ha, vb, hb, rfl⟩ := hr
      have he : (SymExpr.test c w (argToSym (srcLookup st.srcEnv) a) (argToSym (srcLookup st.srcEnv) b)).eval ρ₁₀ ctx snaps =
          some (if c.holds w va vb then 1 else 0) := by
        simp only [SymExpr.eval, Option.bind_eq_bind, argToSym_eval h.srcEnvEval ha,
          argToSym_eval h.srcEnvEval hb, Option.bind_some]
      exact ⟨snaps, h, SymExpr.norm_sound he, SymExpr.norm_snapsLt
        ⟨argToSym_snapsLt h.srcEnvLt a, argToSym_snapsLt h.srcEnvLt b⟩⟩
  | bsr64 a =>
      simp only [Rhs.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨va, ha, hres⟩ := hr
      have hea := SymExpr.norm_sound (argToSym_eval h.srcEnvEval ha)
      have hlta := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt a)
      have hnz : va ≠ 0 := by
        split at hres
        · cases hres
        · rename_i hne; simpa using hne
      have he : (SymExpr.bsr64 (argToSym (srcLookup st.srcEnv) a).norm).eval ρ₁₀ ctx snaps = some v := by
        simp only [SymExpr.eval, Option.bind_eq_bind, hea, Option.bind_some, hres]
      refine ⟨snaps, { h with safeBsrsOk := fun e' he' => ?_ }, SymExpr.norm_sound he, SymExpr.norm_snapsLt hlta⟩
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · exact ⟨va, hea, hlta, hnz⟩
      · exact h.safeBsrsOk e' he'

private theorem mulAddCarry64_lo_hi (va vb vacc vcarry : Word) :
    let total := va.toNat * vb.toNat + vacc.toNat + vcarry.toNat
    let pLo := va * vb
    let pHi := UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64)
    let s1 := pLo + vacc
    let c1 : Word := if 2 ^ 64 ≤ pLo.toNat + vacc.toNat then 1 else 0
    let lo := s1 + vcarry
    let c2 : Word := if 2 ^ 64 ≤ s1.toNat + vcarry.toNat then 1 else 0
    lo = UInt64.ofNat total ∧ pHi + c1 + c2 = UInt64.ofNat (total / 2 ^ 64) := by
  intro total pLo pHi s1 c1 lo c2
  have hva : va.toNat < 2 ^ 64 := va.toBitVec.isLt
  have hvb : vb.toNat < 2 ^ 64 := vb.toBitVec.isLt
  have hvacc : vacc.toNat < 2 ^ 64 := vacc.toBitVec.isLt
  have hvcarry : vcarry.toNat < 2 ^ 64 := vcarry.toBitVec.isLt
  have hpLo : pLo.toNat = (va.toNat * vb.toNat) % 2 ^ 64 := by
    simp [pLo, UInt64.toNat_mul]
  have hprod : va.toNat * vb.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hpHi_lt : (va.toNat * vb.toNat) / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)]
    omega
  have hpHi : pHi.toNat = (va.toNat * vb.toNat) / 2 ^ 64 := by
    simp [pHi, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hpHi_lt]
  have hmul : pLo.toNat + pHi.toNat * 2 ^ 64 = va.toNat * vb.toNat := by
    rw [hpLo, hpHi]
    have hdm := Nat.div_add_mod (va.toNat * vb.toNat) (2 ^ 64)
    have hcomm : (va.toNat * vb.toNat) / 2 ^ 64 * 2 ^ 64 = 2 ^ 64 * ((va.toNat * vb.toNat) / 2 ^ 64) :=
      Nat.mul_comm _ _
    omega
  have hs1_eq : s1.toNat + c1.toNat * 2 ^ 64 = pLo.toNat + vacc.toNat := by
    have hlt : pLo.toNat < 2 ^ 64 := pLo.toBitVec.isLt
    simp only [s1, c1, UInt64.toNat_add]
    split <;> rename_i h
    · have hmod : (pLo.toNat + vacc.toNat) % 2 ^ 64 = pLo.toNat + vacc.toNat - 2 ^ 64 := by omega
      simp [hmod]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; simp
  have hlo_eq : lo.toNat + c2.toNat * 2 ^ 64 = s1.toNat + vcarry.toNat := by
    have hlt : s1.toNat < 2 ^ 64 := s1.toBitVec.isLt
    simp only [lo, c2, UInt64.toNat_add]
    split <;> rename_i h
    · have hmod : (s1.toNat + vcarry.toNat) % 2 ^ 64 = s1.toNat + vcarry.toNat - 2 ^ 64 := by omega
      simp [hmod]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; simp
  have htot : lo.toNat + (pHi.toNat + c1.toNat + c2.toNat) * 2 ^ 64 = total := by
    have hdist : (pHi.toNat + c1.toNat + c2.toNat) * 2 ^ 64 =
        pHi.toNat * 2 ^ 64 + c1.toNat * 2 ^ 64 + c2.toNat * 2 ^ 64 := by
      rw [Nat.add_mul, Nat.add_mul]
    rw [hdist]
    have h1 : lo.toNat + (pHi.toNat * 2 ^ 64 + c1.toNat * 2 ^ 64 + c2.toNat * 2 ^ 64) =
        (lo.toNat + c2.toNat * 2 ^ 64) + c1.toNat * 2 ^ 64 + pHi.toNat * 2 ^ 64 := by
      rw [Nat.add_comm (pHi.toNat * 2 ^ 64) (c1.toNat * 2 ^ 64),
          Nat.add_assoc (c1.toNat * 2 ^ 64) (pHi.toNat * 2 ^ 64),
          Nat.add_comm (pHi.toNat * 2 ^ 64) (c2.toNat * 2 ^ 64),
          ← Nat.add_assoc (c1.toNat * 2 ^ 64) (c2.toNat * 2 ^ 64),
          Nat.add_comm (c1.toNat * 2 ^ 64) (c2.toNat * 2 ^ 64),
          Nat.add_assoc (c2.toNat * 2 ^ 64) (c1.toNat * 2 ^ 64),
          ← Nat.add_assoc lo.toNat (c2.toNat * 2 ^ 64),
          ← Nat.add_assoc (lo.toNat + c2.toNat * 2 ^ 64)]
    have h2 : (s1.toNat + vcarry.toNat) + c1.toNat * 2 ^ 64 + pHi.toNat * 2 ^ 64 =
        (s1.toNat + c1.toNat * 2 ^ 64) + pHi.toNat * 2 ^ 64 + vcarry.toNat := by
      rw [Nat.add_right_comm s1.toNat vcarry.toNat (c1.toNat * 2 ^ 64),
          Nat.add_right_comm (s1.toNat + c1.toNat * 2 ^ 64) vcarry.toNat (pHi.toNat * 2 ^ 64)]
    have h3 : (pLo.toNat + vacc.toNat) + pHi.toNat * 2 ^ 64 + vcarry.toNat =
        (pLo.toNat + pHi.toNat * 2 ^ 64) + vacc.toNat + vcarry.toNat := by
      rw [Nat.add_right_comm pLo.toNat vacc.toNat (pHi.toNat * 2 ^ 64)]
    rw [h1, hlo_eq, h2, hs1_eq, h3, hmul]
  have hbound : total < 2 ^ 64 * 2 ^ 64 := by
    change va.toNat * vb.toNat + vacc.toNat + vcarry.toNat < 2 ^ 64 * 2 ^ 64
    omega
  have hhi_lt : pHi.toNat + c1.toNat + c2.toNat < 2 ^ 64 := by
    match Nat.lt_or_ge (pHi.toNat + c1.toNat + c2.toNat) (2 ^ 64) with
    | .inl h => exact h
    | .inr h =>
      have hge := Nat.mul_le_mul_right (2 ^ 64) h
      omega
  have hlo_lt : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
  have hlo_mod : total % 2 ^ 64 = lo.toNat := by
    rw [← htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt]
  have hhi_div : total / 2 ^ 64 = pHi.toNat + c1.toNat + c2.toNat := by
    rw [← htot, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 64), Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
  constructor
  · apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_ofNat', hlo_mod]
  · apply UInt64.toNat_inj.mp
    have h1 : (pHi + c1).toNat = pHi.toNat + c1.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have h2 : (pHi + c1 + c2).toNat = pHi.toNat + c1.toNat + c2.toNat := by
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt hhi_lt]
    rw [h2, hhi_div]
    exact (Nat.mod_eq_of_lt hhi_lt).symm.trans UInt64.toNat_ofNat'.symm

private theorem mulAddCarrySym_eval {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {ea eb eacc ecarry : SymExpr} {va vb vacc vcarry : Word}
    (hea : ea.eval ρ ctx snaps = some va) (heb : eb.eval ρ ctx snaps = some vb)
    (heacc : eacc.eval ρ ctx snaps = some vacc) (hec : ecarry.eval ρ ctx snaps = some vcarry) :
    let total := va.toNat * vb.toNat + vacc.toNat + vcarry.toNat
    (mulAddCarrySym ea eb eacc ecarry).1.eval ρ ctx snaps = some (UInt64.ofNat total) ∧
    (mulAddCarrySym ea eb eacc ecarry).2.eval ρ ctx snaps = some (UInt64.ofNat (total / 2 ^ 64)) := by
  dsimp only
  have ⟨hlo, hhi⟩ := mulAddCarry64_lo_hi va vb vacc vcarry
  have hpLo : (mkBin .mul .w64 ea eb).eval ρ ctx snaps = some (va * vb) :=
    mkBin_sound (o := .mul) (w := .w64) (v := va * vb) hea heb
      (by simp [BinOp.eval, X86.Encode.truncate64])
  have hpHi : (SymExpr.mulHi ea eb).norm.eval ρ ctx snaps =
      some (UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64)) :=
    SymExpr.norm_sound (by simp [SymExpr.eval, hea, heb])
  have hs1 : (SymExpr.addCLo (mkBin .mul .w64 ea eb) eacc (.imm 0)).norm.eval ρ ctx snaps =
      some (va * vb + vacc) :=
    SymExpr.norm_sound (by simp [SymExpr.eval, hpLo, heacc])
  have hc1 : (SymExpr.addCHi (mkBin .mul .w64 ea eb) eacc (.imm 0)).norm.eval ρ ctx snaps =
      some (if 2 ^ 64 ≤ (va * vb).toNat + vacc.toNat then 1 else 0) :=
    SymExpr.norm_sound (by simp [SymExpr.eval, hpLo, heacc])
  unfold mulAddCarrySym
  split
  · rename_i hz
    have hzeq : ecarry = .imm 0 := by simpa [beq_iff_eq] using hz
    subst hzeq
    simp only [SymExpr.eval, Option.some.injEq] at hec
    subst hec
    have hlo0 : va * vb + vacc = UInt64.ofNat (va.toNat * vb.toNat + vacc.toNat + (0 : Word).toNat) := by
      rw [← UInt64.add_zero (va * vb + vacc)]; exact hlo
    have hhi0 : UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64) +
        (if 2 ^ 64 ≤ (va * vb).toNat + vacc.toNat then 1 else 0) =
        UInt64.ofNat ((va.toNat * vb.toNat + vacc.toNat + (0 : Word).toNat) / 2 ^ 64) := by
      have hltS : (va * vb + vacc).toNat < 2 ^ 64 := (va * vb + vacc).toBitVec.isLt
      have hc2z : (if 2 ^ 64 ≤ (va * vb + vacc).toNat + (0 : Word).toNat then (1 : Word) else 0) = 0 := by
        simp only [UInt64.toNat_zero, Nat.add_zero]
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
      rw [hc2z, UInt64.add_zero] at hhi
      exact hhi
    have hsum := mkBin_sound (o := .add) (w := .w64)
      (v := UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64) +
        (if 2 ^ 64 ≤ (va * vb).toNat + vacc.toNat then 1 else 0))
      hpHi hc1 (by simp [BinOp.eval, X86.Encode.truncate64])
    refine ⟨?_, ?_⟩
    · rw [← hlo0]; exact hs1
    · rw [← hhi0]; exact hsum
  · have hloS : (SymExpr.addCLo (SymExpr.addCLo (mkBin .mul .w64 ea eb) eacc (.imm 0)).norm ecarry (.imm 0)).norm.eval ρ ctx snaps =
        some (va * vb + vacc + vcarry) :=
      SymExpr.norm_sound (by simp [SymExpr.eval, hs1, hec])
    have hc2S : (SymExpr.addCHi (SymExpr.addCLo (mkBin .mul .w64 ea eb) eacc (.imm 0)).norm ecarry (.imm 0)).norm.eval ρ ctx snaps =
        some (if 2 ^ 64 ≤ (va * vb + vacc).toNat + vcarry.toNat then 1 else 0) :=
      SymExpr.norm_sound (by simp [SymExpr.eval, hs1, hec])
    have hsum1 := mkBin_sound (o := .add) (w := .w64)
      (v := UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64) +
        (if 2 ^ 64 ≤ (va * vb).toNat + vacc.toNat then 1 else 0))
      hpHi hc1 (by simp [BinOp.eval, X86.Encode.truncate64])
    have hsum2 := mkBin_sound (o := .add) (w := .w64)
      (v := (UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64) +
        (if 2 ^ 64 ≤ (va * vb).toNat + vacc.toNat then 1 else 0)) +
        (if 2 ^ 64 ≤ (va * vb + vacc).toNat + vcarry.toNat then 1 else 0))
      hsum1 hc2S (by simp [BinOp.eval, X86.Encode.truncate64])
    refine ⟨?_, ?_⟩
    · rw [← hlo]; exact hloS
    · rw [← hhi]; exact hsum2

private theorem mulAddCarrySym_snapsLt {n : Nat} {ea eb eacc ecarry : SymExpr}
    (hlta : ea.snapsLt n) (hltb : eb.snapsLt n) (hltacc : eacc.snapsLt n) (hltc : ecarry.snapsLt n) :
    (mulAddCarrySym ea eb eacc ecarry).1.snapsLt n ∧
    (mulAddCarrySym ea eb eacc ecarry).2.snapsLt n := by
  have hltLo := mkBin_snapsLt (o := .mul) (w := .w64) hlta hltb
  have hltHi := SymExpr.norm_snapsLt (e := .mulHi ea eb) ⟨hlta, hltb⟩
  have hlts1 := SymExpr.norm_snapsLt (e := .addCLo (mkBin .mul .w64 ea eb) eacc (.imm 0))
    ⟨hltLo, hltacc, trivial⟩
  have hltc1 := SymExpr.norm_snapsLt (e := .addCHi (mkBin .mul .w64 ea eb) eacc (.imm 0))
    ⟨hltLo, hltacc, trivial⟩
  unfold mulAddCarrySym
  split
  · exact ⟨hlts1, mkBin_snapsLt (o := .add) (w := .w64) hltHi hltc1⟩
  · have hltLoS := SymExpr.norm_snapsLt
      (e := .addCLo (SymExpr.addCLo (mkBin .mul .w64 ea eb) eacc (.imm 0)).norm ecarry (.imm 0))
      ⟨hlts1, hltc, trivial⟩
    have hltc2S := SymExpr.norm_snapsLt
      (e := .addCHi (SymExpr.addCLo (mkBin .mul .w64 ea eb) eacc (.imm 0)).norm ecarry (.imm 0))
      ⟨hlts1, hltc, trivial⟩
    exact ⟨hltLoS, mkBin_snapsLt (o := .add) (w := .w64) (mkBin_snapsLt (o := .add) (w := .w64) hltHi hltc1) hltc2S⟩

private theorem mulAddCarrySym_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {n : Nat}
    {ea eb eacc ecarry : SymExpr} {va vb vacc vcarry : Word}
    (hea : ea.eval ρ ctx snaps = some va) (heb : eb.eval ρ ctx snaps = some vb)
    (heacc : eacc.eval ρ ctx snaps = some vacc) (hec : ecarry.eval ρ ctx snaps = some vcarry)
    (hlta : ea.snapsLt n) (hltb : eb.snapsLt n) (hltacc : eacc.snapsLt n) (hltc : ecarry.snapsLt n) :
    let total := va.toNat * vb.toNat + vacc.toNat + vcarry.toNat
    (mulAddCarrySym ea eb eacc ecarry).1.eval ρ ctx snaps = some (UInt64.ofNat total) ∧
    (mulAddCarrySym ea eb eacc ecarry).2.eval ρ ctx snaps = some (UInt64.ofNat (total / 2 ^ 64)) ∧
    (mulAddCarrySym ea eb eacc ecarry).1.snapsLt n ∧
    (mulAddCarrySym ea eb eacc ecarry).2.snapsLt n :=
  let ⟨h1, h2⟩ := mulAddCarrySym_eval hea heb heacc hec
  let ⟨h3, h4⟩ := mulAddCarrySym_snapsLt hlta hltb hltacc hltc
  ⟨h1, h2, h3, h4⟩

theorem stepSrcLimb_sound {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} {op : LimbOp} {v1 v2 : Word}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (hop : op.eval ρ₁ = some (v1, v2)) :
    let (e1, e2, st') := stepSrcLimb st op
    SegInv st' ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps ∧
    e1.eval ρ₁₀ ctx snaps = some v1 ∧ e2.eval ρ₁₀ ctx snaps = some v2 ∧
    e1.snapsLt st'.snaps.size ∧ e2.snapsLt st'.snaps.size := by
  cases op with
  | mulWide64 a b =>
      simp only [LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨va, ha, vb, hb, rfl, rfl⟩ := hop
      have hea := SymExpr.norm_sound (argToSym_eval h.srcEnvEval ha)
      have heb := SymExpr.norm_sound (argToSym_eval h.srcEnvEval hb)
      have hlta := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt a)
      have hltb := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt b)
      exact ⟨h,
        mkBin_sound hea heb (by simp [BinOp.eval, X86.Encode.truncate64]),
        SymExpr.norm_sound (by simp [SymExpr.eval, hea, heb]),
        mkBin_snapsLt hlta hltb, SymExpr.norm_snapsLt ⟨hlta, hltb⟩⟩
  | divWide64 hi lo d =>
      simp only [LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hop
      obtain ⟨vhi, hhi, vlo, hlo, vd, hd, hres⟩ := hop
      split at hres
      · cases hres
      · rename_i hok
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl⟩ := hres
        have hehi := SymExpr.norm_sound (argToSym_eval h.srcEnvEval hhi)
        have helo := SymExpr.norm_sound (argToSym_eval h.srcEnvEval hlo)
        have hed := SymExpr.norm_sound (argToSym_eval h.srcEnvEval hd)
        have hlthi := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt hi)
        have hltlo := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt lo)
        have hltd := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt d)
        have hlt_ok : vhi.toNat < vd.toNat := Nat.lt_of_not_le hok.2
        refine ⟨{ h with safeDivWidesOk := fun p hp => ?_ },
          SymExpr.norm_sound (by simp [SymExpr.eval, hehi, helo, hed]; exact ⟨hok.1, hlt_ok⟩),
          SymExpr.norm_sound (by simp [SymExpr.eval, hehi, helo, hed]; exact ⟨hok.1, hlt_ok⟩),
          SymExpr.norm_snapsLt ⟨hlthi, hltlo, hltd⟩, SymExpr.norm_snapsLt ⟨hlthi, hltlo, hltd⟩⟩
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨vhi, vd, hehi, hed, hlthi, hltd, hok.1, hlt_ok⟩
        · exact h.safeDivWidesOk p hp
  | addCarry64 a b c =>
      simp only [LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨va, ha, vb, hb, vc, hc, rfl, rfl⟩ := hop
      have hea := SymExpr.norm_sound (argToSym_eval h.srcEnvEval ha)
      have heb := SymExpr.norm_sound (argToSym_eval h.srcEnvEval hb)
      have hec := SymExpr.norm_sound (argToSym_eval h.srcEnvEval hc)
      have hlta := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt a)
      have hltb := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt b)
      have hltc := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt c)
      exact ⟨h,
        SymExpr.norm_sound (by simp [SymExpr.eval, hea, heb, hec]),
        SymExpr.norm_sound (by simp [SymExpr.eval, hea, heb, hec]),
        SymExpr.norm_snapsLt ⟨hlta, hltb, hltc⟩, SymExpr.norm_snapsLt ⟨hlta, hltb, hltc⟩⟩
  | subBorrow64 a b c =>
      simp only [LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨va, ha, vb, hb, vc, hc, rfl, rfl⟩ := hop
      have hea := SymExpr.norm_sound (argToSym_eval h.srcEnvEval ha)
      have heb := SymExpr.norm_sound (argToSym_eval h.srcEnvEval hb)
      have hec := SymExpr.norm_sound (argToSym_eval h.srcEnvEval hc)
      have hlta := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt a)
      have hltb := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt b)
      have hltc := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt c)
      exact ⟨h,
        SymExpr.norm_sound (by simp [SymExpr.eval, hea, heb, hec]),
        SymExpr.norm_sound (by simp [SymExpr.eval, hea, heb, hec]),
        SymExpr.norm_snapsLt ⟨hlta, hltb, hltc⟩, SymExpr.norm_snapsLt ⟨hlta, hltb, hltc⟩⟩
  | mulAddCarry64 a b acc carry =>
      simp only [LimbOp.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨va, ha, vb, hb, vacc, hacc, vc, hc, rfl, rfl⟩ := hop
      have hea := SymExpr.norm_sound (argToSym_eval h.srcEnvEval ha)
      have heb := SymExpr.norm_sound (argToSym_eval h.srcEnvEval hb)
      have heacc := SymExpr.norm_sound (argToSym_eval h.srcEnvEval hacc)
      have hec := SymExpr.norm_sound (argToSym_eval h.srcEnvEval hc)
      have hlta := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt a)
      have hltb := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt b)
      have hltacc := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt acc)
      have hltc := SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt carry)
      have ⟨h1, h2, h3, h4⟩ := mulAddCarrySym_sound hea heb heacc hec hlta hltb hltacc hltc
      exact ⟨h, h1, h2, h3, h4⟩

theorem stepSrcStmt_sound {st : SegState} {ρ₁₀ ρ₁ ρ₁' ρ₂ : Env} {mem₀ mem₁ mem₁' mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} {s : Stmt}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (hx : s.exec ρ₁ mem₁ ctx = some (ρ₁', mem₁')) :
    ∃ ρ₁₀' snaps', SegInv (stepSrcStmt st s) ρ₁₀' mem₀ ρ₁' mem₁' ρ₂ mem₂ ctx snaps' := by
  cases s with
  | assign x r =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨v, hr, rfl, rfl⟩ := hx
      have hstep := stepSrcRhs_sound h hr
      simp only [stepSrcStmt]
      generalize hsr : stepSrcRhs st r = pair at hstep ⊢
      obtain ⟨e, st1⟩ := pair
      obtain ⟨snaps', hinv1, he, hlt⟩ := hstep
      obtain ⟨ρ₁₀', hinv2, he', hlt', _⟩ := segInv_internExpr hinv1 he hlt
      refine ⟨ρ₁₀', snaps', { hinv2 with
        srcEnvEval := fun y vy hy => by
          rw [env_insert_get] at hy
          unfold srcLookup Src.NatMap.getD
          rw [Src.NatMap.get?_insert]
          by_cases hyx : y = x
          · subst hyx; simp only [↓reduceIte, Option.some.injEq] at hy; subst hy
            simp only [↓reduceIte, Option.getD_some]; exact he'
          · have hxy : x ≠ y := Ne.symm hyx
            simp only [hxy, ↓reduceIte] at hy
            simp only [hyx, ↓reduceIte]
            exact hinv2.srcEnvEval y vy hy
        srcEnvLt := fun y => by
          unfold srcLookup Src.NatMap.getD
          rw [Src.NatMap.get?_insert]
          by_cases hyx : y = x
          · subst hyx; simpa using hlt'
          · simp only [hyx, ↓reduceIte]; exact hinv2.srcEnvLt y
        srcDefOk := fun y hy => by
          rw [natSet_contains_insert, Bool.or_eq_true, beq_iff_eq] at hy
          rw [env_insert_get]
          rcases hy with rfl | hy
          · simp
          · split
            · rfl
            · exact hinv2.srcDefOk y hy }⟩
  | limb r1 r2 op =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨⟨v1, v2⟩, hop, rfl, rfl⟩ := hx
      have hstep := stepSrcLimb_sound h hop
      simp only [stepSrcStmt]
      generalize hsl : stepSrcLimb st op = triple at hstep ⊢
      obtain ⟨e1, e2, st1⟩ := triple
      obtain ⟨hinv1, he1, he2, hlt1, hlt2⟩ := hstep
      obtain ⟨ρ1, hinv2, he1', hlt1', hmono1⟩ := segInv_internExpr hinv1 he1 hlt1
      have hsnaps12 : (st1.internExpr e1).2.snaps.size = st1.snaps.size :=
        congrArg Array.size (SegState.internExpr_snaps st1 e1)
      have hlt2' : e2.snapsLt (st1.internExpr e1).2.snaps.size := hsnaps12 ▸ hlt2
      obtain ⟨ρ2, hinv3, he2', hlt2'', hmono2⟩ := segInv_internExpr hinv2 (hmono1 _ _ he2) hlt2'
      have hsnaps23 : ((st1.internExpr e1).2.internExpr e2).2.snaps.size = (st1.internExpr e1).2.snaps.size :=
        congrArg Array.size (SegState.internExpr_snaps _ e2)
      refine ⟨ρ2, snaps, { hinv3 with
        srcEnvEval := fun y vy hy => by
          rw [env_insert_get] at hy
          unfold srcLookup Src.NatMap.getD
          rw [Src.NatMap.get?_insert]
          by_cases hy2 : y = r2
          · subst hy2; simp only [↓reduceIte, Option.some.injEq] at hy; subst hy
            simp only [↓reduceIte, Option.getD_some]; exact he2'
          · have h2y : r2 ≠ y := Ne.symm hy2
            simp only [h2y, ↓reduceIte] at hy
            simp only [hy2, ↓reduceIte]
            rw [env_insert_get] at hy
            rw [Src.NatMap.get?_insert]
            by_cases hy1 : y = r1
            · subst hy1; simp only [↓reduceIte, Option.some.injEq] at hy; subst hy
              simp only [↓reduceIte, Option.getD_some]; exact hmono2 _ _ he1'
            · have h1y : r1 ≠ y := Ne.symm hy1
              simp only [h1y, ↓reduceIte] at hy
              simp only [hy1, ↓reduceIte]
              exact hinv3.srcEnvEval y vy hy
        srcEnvLt := fun y => by
          unfold srcLookup Src.NatMap.getD
          rw [Src.NatMap.get?_insert]
          by_cases hy2 : y = r2
          · subst hy2; simpa using hlt2''
          · simp only [hy2, ↓reduceIte]
            rw [Src.NatMap.get?_insert]
            by_cases hy1 : y = r1
            · subst hy1; simpa [hsnaps23] using hlt1'
            · simp only [hy1, ↓reduceIte]; exact hinv3.srcEnvLt y
        srcDefOk := fun y hy => by
          rw [natSet_contains_insert, natSet_contains_insert, Bool.or_eq_true, Bool.or_eq_true,
            beq_iff_eq, beq_iff_eq] at hy
          rw [env_insert_get, env_insert_get]
          rcases hy with rfl | rfl | hy
          · simp
          · split <;> simp
          · split
            · rfl
            · split
              · rfl
              · exact hinv3.srcDefOk y hy }⟩
  | store w m a =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
      obtain ⟨va, hm, vv, ha, hwr⟩ := hx
      by_cases hwa : X86.Memory.rangeAllowed mem₁.writable va w.bytes = true
      · simp only [X86.Memory.write?, hwa, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hwr
        obtain ⟨rfl, rfl⟩ := hwr
        have hperms := applyWrites_perms h.smem1Ok
        have hwa0 : X86.Memory.rangeAllowed mem₀.writable va w.bytes = true := by
          rw [← hperms.2]; exact hwa
        have haddr := SymExpr.norm_sound (addrToSym_eval h.srcEnvEval hm)
        have haddr_lt := SymExpr.norm_snapsLt (addrToSym_snapsLt h.srcEnvLt m)
        have hval := SymExpr.normFacts_sound h.factsHold (SymExpr.norm_sound (argToSym_eval h.srcEnvEval ha))
        have hval_lt := SymExpr.normFacts_snapsLt st.facts (SymExpr.norm_snapsLt (argToSym_snapsLt h.srcEnvLt a))
        have hca : ∀ c, toConstAddr (srcLookup st.srcEnv) m = some c → c.eval ρ₁₀ ctx snaps = some va :=
          fun c hc => toConstAddr_eval_src h.srcEnvEval hm hc
        by_cases hself : isSelfStore st.facts st.memEq0
            (dropShadowed w (toConstAddr (srcLookup st.srcEnv) m) st.smem1) w
            (addrToSym (srcLookup st.srcEnv) m).norm (toConstAddr (srcLookup st.srcEnv) m)
            ((argToSym (srcLookup st.srcEnv) a).norm.normFacts st.facts) = true
        · have hself' := hself
          unfold isSelfStore at hself'
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hself'
          obtain ⟨hdisj, hmatch⟩ := hself'
          have hr0 : mem₀.read w va = vv := by
            rcases hmatch with hdirect | ⟨mf, hmfMem, ⟨rfl, haEq⟩, hvEq⟩
            · cases hvalEq : (argToSym (srcLookup st.srcEnv) a).norm.normFacts st.facts with
              | load s w' ext a' =>
                  rw [hvalEq] at hdirect hval
                  cases s with
                  | zero =>
                      cases ext with
                      | zero =>
                          simp only [Bool.and_eq_true, beq_iff_eq] at hdirect
                          obtain ⟨rfl, haEq⟩ := hdirect
                          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hval
                          obtain ⟨va0, hva0, hld⟩ := hval
                          rw [h.snaps0] at hld
                          have hvaEq : va0 = va := exprEquivFacts_sound h.factsHold haEq hva0 haddr
                          rw [hvaEq] at hld; exact loadWord_zero_read hld
                      | sign => simp at hdirect
                  | succ _ => simp at hdirect
              | _ => rw [hvalEq] at hdirect; simp at hdirect
            · obtain ⟨va0, vv0, hva0, hvv0, hr0⟩ := h.memEq0Ok mf hmfMem
              have hvaEq : va0 = va := exprEquivFacts_sound h.factsHold haEq hva0 haddr
              have hvvEq : vv0 = vv := exprEquivFacts_sound h.factsHold hvEq hvv0 hval
              rw [hvaEq, hvvEq] at hr0; exact hr0
          obtain ⟨m', hm', hweq⟩ := dropShadowed_sound (w := w) (vv := vv) hca h.smem1Valid h.smem1Ok
          have hnoop : m'.write w va vv = m' :=
            applyWrites_self_store_read_disjoint hca hr0 (dropShadowed_valid h.smem1Valid) hdisj hm'
          refine ⟨ρ₁₀, snaps, { h with
            smem1Ok := by simp only [stepSrcStmt, hself, ↓reduceIte, ← hweq, hnoop]; exact hm'
            smem1Valid := by simp only [stepSrcStmt, hself, ↓reduceIte]; exact dropShadowed_valid h.smem1Valid
            smem1Lt := by simp only [stepSrcStmt, hself, ↓reduceIte]; exact dropShadowed_snapsLt h.smem1Lt
            safeWritesOk := fun p hp => by
              simp only [stepSrcStmt, List.mem_cons] at hp
              rcases hp with rfl | hp
              · exact ⟨va, haddr, haddr_lt, hwa0⟩
              · exact h.safeWritesOk p hp }⟩
        · obtain ⟨m', hm', hweq⟩ := dropShadowed_sound (w := w) (vv := vv) hca h.smem1Valid h.smem1Ok
          refine ⟨ρ₁₀, snaps, { h with
            smem1Ok := by
              simp only [stepSrcStmt, hself, Bool.false_eq_true, ↓reduceIte, SymMem.write, applyWrites,
                Option.bind_eq_bind, hm', SymExpr.norm_sound haddr, SymExpr.norm_sound hval,
                Option.bind_some, hweq]
            smem1Valid := fun wr hmem => by
              simp only [stepSrcStmt, hself, Bool.false_eq_true, ↓reduceIte, SymMem.write, List.mem_cons] at hmem
              rcases hmem with rfl | hmem
              · exact ⟨va, vv, SymExpr.norm_sound haddr, SymExpr.norm_sound hval, hca⟩
              · exact dropShadowed_valid h.smem1Valid wr hmem
            smem1Lt := fun wr hmem => by
              simp only [stepSrcStmt, hself, Bool.false_eq_true, ↓reduceIte, SymMem.write, List.mem_cons] at hmem
              rcases hmem with rfl | hmem
              · exact ⟨SymExpr.norm_snapsLt haddr_lt, SymExpr.norm_snapsLt hval_lt,
                  fun c hc => toConstAddr_snapsLt h.srcEnvLt m hc⟩
              · exact dropShadowed_snapsLt h.smem1Lt wr hmem
            safeWritesOk := fun p hp => by
              simp only [stepSrcStmt, List.mem_cons] at hp
              rcases hp with rfl | hp
              · exact ⟨va, haddr, haddr_lt, hwa0⟩
              · exact h.safeWritesOk p hp }⟩
      · simp [X86.Memory.write?, hwa] at hwr
  | call _ _ _ => simp [Stmt.exec] at hx

theorem stepSrcList_sound {ρ₂ : Env} {mem₀ mem₂ : X86.Memory} {ctx : Word}
    {seg : List Stmt} {st : SegState} {ρ₁₀ ρ₁ ρ₁' : Env} {mem₁ mem₁' : X86.Memory} {snaps : MemSnaps}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (hx : execList ρ₁ mem₁ ctx seg = some (ρ₁', mem₁')) :
    ∃ ρ₁₀' snaps', SegInv (stepSrcList st seg) ρ₁₀' mem₀ ρ₁' mem₁' ρ₂ mem₂ ctx snaps' := by
  induction seg generalizing st ρ₁₀ ρ₁ mem₁ snaps with
  | nil =>
      simp only [execList, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx; exact ⟨ρ₁₀, snaps, h⟩
  | cons s rest ih =>
      simp only [execList] at hx
      cases hs : s.exec ρ₁ mem₁ ctx with
      | none => rw [hs] at hx; cases hx
      | some p =>
          rw [hs] at hx
          obtain ⟨ρ₁₀1, snaps1, h1⟩ := stepSrcStmt_sound h hs
          exact ih h1 hx

/-! ## Stepping target statements (`stepTgtStmt_sound`, `stepTgtList_sound`, `stepTotalTgtList_sound`) -/

private theorem isSafeDiv_sound {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} {w : Width} {eb : SymExpr} {vb : Word}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (hsafe : isSafeDiv st w eb = true) (heb : eb.eval ρ₁₀ ctx snaps = some vb) :
    w.truncate vb ≠ 0 := by
  unfold isSafeDiv at hsafe
  rw [Bool.or_eq_true, Bool.or_eq_true] at hsafe
  rcases hsafe with (himm | hlist) | hrng
  · cases eb with
    | imm k =>
        simp only [SymExpr.eval, Option.some.injEq] at heb; subst heb
        simpa [bne] using himm
    | _ => cases himm
  · rw [List.any_eq_true] at hlist
    obtain ⟨⟨w', d'⟩, hmem, hchk⟩ := hlist
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨hw, heq⟩ := hchk
    obtain ⟨vd, hvd, _, hnz⟩ := h.safeDivsOk (w', d') hmem
    rw [hw] at hnz
    have := exprEquiv_sound heq hvd heb
    rw [← this]; exact hnz
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrng
    obtain ⟨rfl, hpos⟩ := hrng
    have hr := rangeOf_sound h.factsHold heb
    simp only [URange.Contains] at hr
    rw [X86.Encode.truncate64]
    intro h0; have := congrArg UInt64.toNat h0; simp at this; omega

private theorem isSafeBsr_sound {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} {ea : SymExpr} {va : Word}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (hsafe : isSafeBsr st ea = true) (hea : ea.eval ρ₁₀ ctx snaps = some va) :
    va ≠ 0 := by
  unfold isSafeBsr at hsafe
  rw [Bool.or_eq_true, Bool.or_eq_true] at hsafe
  rcases hsafe with (himm | hlist) | hrng
  · cases ea with
    | imm k =>
        simp only [SymExpr.eval, Option.some.injEq] at hea; subst hea
        simpa [bne] using himm
    | _ => cases himm
  · rw [List.any_eq_true] at hlist
    obtain ⟨a', hmem, heq⟩ := hlist
    obtain ⟨va', hva', _, hnz⟩ := h.safeBsrsOk a' hmem
    have := exprEquiv_sound heq hva' hea
    rw [← this]; exact hnz
  · simp only [decide_eq_true_eq] at hrng
    have hr := rangeOf_sound h.factsHold hea
    simp only [URange.Contains] at hr
    intro h0; have := congrArg UInt64.toNat h0; simp at this; omega

private theorem isSafeDivWide_sound {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} {ehi ed : SymExpr} {vhi vd : Word}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (hsafe : isSafeDivWide st ehi ed = true)
    (hhi : ehi.eval ρ₁₀ ctx snaps = some vhi) (hd : ed.eval ρ₁₀ ctx snaps = some vd) :
    vd.toNat ≠ 0 ∧ vhi.toNat < vd.toNat := by
  unfold isSafeDivWide at hsafe
  rw [Bool.or_eq_true] at hsafe
  rcases hsafe with himm | hlist
  · cases ehi with
    | imm k1 =>
        cases ed with
        | imm k2 =>
            simp only [SymExpr.eval, Option.some.injEq] at hhi hd; subst hhi hd
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at himm
            exact himm
        | _ => cases himm
    | _ => cases himm
  · rw [List.any_eq_true] at hlist
    obtain ⟨⟨hi', d'⟩, hmem, hchk⟩ := hlist
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨vhi', vd', hhi', hd', _, _, hnz, hlt⟩ := h.safeDivWidesOk (hi', d') hmem
    rw [← exprEquiv_sound hchk.1 hhi' hhi, ← exprEquiv_sound hchk.2 hd' hd]
    exact ⟨hnz, hlt⟩

private theorem allByteOffsetsSafe_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps}
    {facts : List PFact} {safeList : List (Width × SymExpr)} {perm : Word → Bool}
    {w : Width} {addr : SymExpr} {va : Word}
    (hfacts : FactsHold ρ ctx snaps facts)
    (hsafeOk : ∀ p ∈ safeList, ∃ va', p.2.eval ρ ctx snaps = some va' ∧
      X86.Memory.rangeAllowed perm va' p.1.bytes = true)
    (hall : allByteOffsetsSafe safeList facts w addr = true)
    (haddr : addr.eval ρ ctx snaps = some va) :
    X86.Memory.rangeAllowed perm va w.bytes = true := by
  unfold allByteOffsetsSafe at hall
  simp only [Bool.and_eq_true, List.all_eq_true] at hall
  apply rangeAllowed_of_bytes
  intro k hk
  have hkMem : k ∈ List.range w.bytes := List.mem_range.mpr hk
  have hkSafe := hall.2 k hkMem
  have hak : (mkAdd64 addr (.imm (UInt64.ofNat k))).eval ρ ctx snaps = some (va + UInt64.ofNat k) :=
    mkAdd64_sound haddr rfl
  rw [Bool.or_eq_true] at hkSafe
  rcases hkSafe with hfast | hslow
  · rw [List.any_eq_true] at hfast
    obtain ⟨⟨w', a'⟩, hmem, hchk⟩ := hfast
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨hw8, heq⟩ := hchk
    obtain ⟨va', hva', hok⟩ := hsafeOk (w', a') hmem
    rw [hw8] at hok
    have hveq := exprEquiv_sound heq hva' hak
    rw [← hveq]; exact hok
  · rw [Bool.and_eq_true, List.any_eq_true] at hslow
    obtain ⟨_, ⟨w', a'⟩, hmem, hchk⟩ := hslow
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨hw8, heq⟩ := hchk
    obtain ⟨va', hva', hok⟩ := hsafeOk (w', a') hmem
    rw [hw8] at hok
    have hveq := exprEquiv_sound heq (SymExpr.normFacts_sound hfacts hva')
      (SymExpr.normFacts_sound hfacts hak)
    rw [← hveq]; exact hok

private theorem isSafeLoad_sound {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} {w : Width} {addr : SymExpr} {va : Word}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (hsafe : isSafeLoad st w addr = true) (haddr : addr.eval ρ₁₀ ctx snaps = some va) :
    X86.Memory.rangeAllowed mem₂.readable va w.bytes = true := by
  unfold isSafeLoad at hsafe
  have hperms := applyWrites_perms h.smem2Ok
  rw [Bool.or_eq_true] at hsafe
  rcases hsafe with hsafe | hdef
  case inr =>
    rw [Bool.and_eq_true] at hdef
    obtain ⟨_, hany⟩ := hdef
    rw [List.any_eq_true] at hany
    obtain ⟨⟨w', a'⟩, hmem, hchk⟩ := hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨hw, heq⟩ := hchk
    obtain ⟨va', hva', _, hok⟩ := h.safeReadsOk (w', a') hmem
    rw [hw] at hok
    have hveq := exprEquivFacts_sound h.factsHold heq hva' haddr
    rw [hperms.1, ← hveq]; exact hok
  rw [Bool.or_eq_true] at hsafe
  rcases hsafe with hdirect | hwide
  · rw [Bool.or_eq_true] at hdirect
    rcases hdirect with hfast | hslow
    · rw [List.any_eq_true] at hfast
      obtain ⟨⟨w', a'⟩, hmem, hchk⟩ := hfast
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨hw, heq⟩ := hchk
      obtain ⟨va', hva', _, hok⟩ := h.safeReadsOk (w', a') hmem
      rw [hw] at hok
      have hveq := exprEquiv_sound heq hva' haddr
      rw [hperms.1, ← hveq]; exact hok
    · rw [Bool.and_eq_true, List.any_eq_true] at hslow
      obtain ⟨_, ⟨w', a'⟩, hmem, hchk⟩ := hslow
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨hw, heq⟩ := hchk
      obtain ⟨va', hva', _, hok⟩ := h.safeReadsOk (w', a') hmem
      rw [hw] at hok
      have hveq := exprEquiv_sound heq (SymExpr.normFacts_sound h.factsHold hva')
        (SymExpr.normFacts_sound h.factsHold haddr)
      rw [hperms.1, ← hveq]; exact hok
  · rw [hperms.1]
    exact allByteOffsetsSafe_sound h.factsHold
      (fun p hp => let ⟨va', hva', _, hok⟩ := h.safeReadsOk p hp; ⟨va', hva', hok⟩) hwide haddr

private theorem isSafeStore_sound {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} {w : Width} {addr : SymExpr} {va : Word}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (hsafe : isSafeStore st w addr = true) (haddr : addr.eval ρ₁₀ ctx snaps = some va) :
    X86.Memory.rangeAllowed mem₂.writable va w.bytes = true := by
  unfold isSafeStore at hsafe
  have hperms := applyWrites_perms h.smem2Ok
  rw [Bool.or_eq_true] at hsafe
  rcases hsafe with hsafe | hdef
  case inr =>
    rw [Bool.and_eq_true] at hdef
    obtain ⟨_, hany⟩ := hdef
    rw [List.any_eq_true] at hany
    obtain ⟨⟨w', a'⟩, hmem, hchk⟩ := hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨hw, heq⟩ := hchk
    obtain ⟨va', hva', _, hok⟩ := h.safeWritesOk (w', a') hmem
    rw [hw] at hok
    have hveq := exprEquivFacts_sound h.factsHold heq hva' haddr
    rw [hperms.2, ← hveq]; exact hok
  rw [Bool.or_eq_true] at hsafe
  rcases hsafe with hdirect | hwide
  · rw [Bool.or_eq_true] at hdirect
    rcases hdirect with hfast | hslow
    · rw [List.any_eq_true] at hfast
      obtain ⟨⟨w', a'⟩, hmem, hchk⟩ := hfast
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨hw, heq⟩ := hchk
      obtain ⟨va', hva', _, hok⟩ := h.safeWritesOk (w', a') hmem
      rw [hw] at hok
      have hveq := exprEquiv_sound heq hva' haddr
      rw [hperms.2, ← hveq]; exact hok
    · rw [Bool.and_eq_true, List.any_eq_true] at hslow
      obtain ⟨_, ⟨w', a'⟩, hmem, hchk⟩ := hslow
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨hw, heq⟩ := hchk
      obtain ⟨va', hva', _, hok⟩ := h.safeWritesOk (w', a') hmem
      rw [hw] at hok
      have hveq := exprEquiv_sound heq (SymExpr.normFacts_sound h.factsHold hva')
        (SymExpr.normFacts_sound h.factsHold haddr)
      rw [hperms.2, ← hveq]; exact hok
  · rw [hperms.2]
    exact allByteOffsetsSafe_sound h.factsHold
      (fun p hp => let ⟨va', hva', _, hok⟩ := h.safeWritesOk p hp; ⟨va', hva', hok⟩) hwide haddr

private theorem segInv_insert_tgt {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} {y : VReg} {v : Word} {e : SymExpr}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (he : e.eval ρ₁₀ ctx snaps = some v) (hlt : e.snapsLt st.snaps.size) :
    SegInv { st with tgtEnv := st.tgtEnv.insert y e } ρ₁₀ mem₀ ρ₁ mem₁ (ρ₂.insert y v) mem₂ ctx snaps :=
  { h with
    tgtEnvEval := fun z ez hz => by
      rw [Src.NatMap.get?_insert] at hz
      rw [env_insert_get]
      by_cases hzy : z = y
      · subst hzy; simp only [↓reduceIte, Option.some.injEq] at hz; subst hz; exact ⟨v, by simp, he⟩
      · simp only [hzy, ↓reduceIte] at hz
        have hyz : y ≠ z := Ne.symm hzy
        simp only [hyz, ↓reduceIte]
        exact h.tgtEnvEval z ez hz
    tgtEnvLt := fun z ez hz => by
      rw [Src.NatMap.get?_insert] at hz
      by_cases hzy : z = y
      · subst hzy; simp only [↓reduceIte, Option.some.injEq] at hz; subst hz; exact hlt
      · simp only [hzy, ↓reduceIte] at hz; exact h.tgtEnvLt z ez hz }

private theorem segInv_bindTgt {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} {y : VReg} {v : Word} {e : SymExpr}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (he : e.eval ρ₁₀ ctx snaps = some v) (hlt : e.snapsLt st.snaps.size) :
    ∃ ρ₁₀',
      SegInv (st.bindTgt y e) ρ₁₀' mem₀ ρ₁ mem₁ (ρ₂.insert y v) mem₂ ctx snaps ∧
      (st.bindTgt y e).snaps.size = st.snaps.size ∧
      (∀ (ex : SymExpr) (w : Word), ex.eval ρ₁₀ ctx snaps = some w → ex.eval ρ₁₀' ctx snaps = some w) := by
  obtain ⟨ρ₁₀', h1, he', hlt', hmono⟩ := segInv_internExpr h he hlt
  have hsn : (st.bindTgt y e).snaps.size = st.snaps.size := by
    unfold SegState.bindTgt
    exact congrArg Array.size (SegState.internExpr_snaps st e)
  exact ⟨ρ₁₀', segInv_insert_tgt h1 he' hlt', hsn, hmono⟩

theorem stepTgtStmt_sound {st st' : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} {s : Stmt}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (hstep : stepTgtStmt st s = some st') :
    ∃ ρ₁₀' ρ₂' mem₂' snaps',
      s.exec ρ₂ mem₂ ctx = some (ρ₂', mem₂') ∧
      SegInv st' ρ₁₀' mem₀ ρ₁ mem₁ ρ₂' mem₂' ctx snaps' := by
  cases s with
  | assign y r =>
      cases r with
      | arg a =>
          simp only [stepTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨ea, hea, rfl⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound h.tgtEnvEval hea
          have hlta := evalTgtArg_snapsLt h.tgtEnvLt hea
          obtain ⟨ρ₁₀', h1, _, _⟩ := segInv_bindTgt (y := y) h (SymExpr.norm_sound heva) (SymExpr.norm_snapsLt hlta)
          exact ⟨ρ₁₀', ρ₂.insert y va, mem₂, snaps, by simp [Stmt.exec, Rhs.eval, hva], h1⟩
      | bin o w a b =>
          simp only [stepTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
          obtain ⟨ea, hea, eb, heb, hrest⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound h.tgtEnvEval hea
          obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound h.tgtEnvEval heb
          have hlta := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt hea)
          have hltb := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt heb)
          split at hrest
          · cases hrest
          · rename_i hok
            simp only [Option.some.injEq] at hrest; subst hrest
            have heval_bin : ∃ v, o.eval w va vb = some v := by
              cases o with
              | udiv | urem =>
                  cases hsafe : isSafeDiv st w eb.norm with
                  | false => simp [hsafe] at hok
                  | true =>
                      have hnz := isSafeDiv_sound h hsafe (SymExpr.norm_sound hevb)
                      have hnzb : (w.truncate vb == 0) = false := beq_false_of_ne hnz
                      exact ⟨_, by simp [BinOp.eval, hnzb]; rfl⟩
              | add | sub | and | or | xor | mul | shl | shr | sar | rol | ror =>
                  exact ⟨_, by simp [BinOp.eval]; rfl⟩
            obtain ⟨v, hv⟩ := heval_bin
            obtain ⟨ρ₁₀', h1, _, _⟩ := segInv_bindTgt (y := y) h
              (mkBin_sound (SymExpr.norm_sound heva) (SymExpr.norm_sound hevb) hv) (mkBin_snapsLt hlta hltb)
            exact ⟨ρ₁₀', ρ₂.insert y v, mem₂, snaps, by simp [Stmt.exec, Rhs.eval, hva, hvb, hv], h1⟩
      | load w ext m =>
          simp only [stepTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
          obtain ⟨⟨addr0, ca⟩, haddr_eq, hrest⟩ := hstep
          obtain ⟨va, hm, haddr0_ev, hca⟩ := evalTgtAddr_sound h.tgtEnvEval haddr_eq
          obtain ⟨haddr0_lt, _⟩ := evalTgtAddr_snapsLt h.tgtEnvLt haddr_eq
          dsimp only at hrest
          have haddr_ev := SymExpr.normFacts_sound h.factsHold haddr0_ev
          have haddr_lt := SymExpr.normFacts_snapsLt st.facts haddr0_lt
          generalize addr0.normFacts st.facts = addr at hrest haddr_ev haddr_lt
          split at hrest
          · cases hrest
          · rename_i hnsafe
            have hsafe : isSafeLoad st w addr = true := by simpa using hnsafe
            have hra := isSafeLoad_sound h hsafe haddr_ev
            obtain ⟨v, hld⟩ : ∃ v, loadWord mem₂ w ext va = some v := by
              cases ext <;> exact ⟨_, by simp [loadWord, X86.Memory.read?, hra]; rfl⟩
            have haux := SymMem.readAux_sound hca h.smem2Valid h.smem2Ok hld
            have haux_lt := readAux_suffix_snapsLt (w := w) (e := ext) (ca := ca) h.smem2Lt
            cases hhit : (if ext == .zero && memFactSurvivesEx st.facts st.smem2 w addr then
                (st.memEq0.find? fun mf => mf.width == w && exprEquivFacts st.facts mf.addr addr).map
                  fun mf => mf.val.norm
              else none) with
            | some vExpr =>
                rw [hhit] at hrest
                simp only [Option.some.injEq] at hrest; subst hrest
                by_cases hcond : (ext == .zero && memFactSurvivesEx st.facts st.smem2 w addr) = true
                · simp only [hcond, ↓reduceIte, Option.map_eq_some_iff] at hhit
                  obtain ⟨mf, hfind, rfl⟩ := hhit
                  have hmfMem := List.mem_of_find?_eq_some hfind
                  have hmfPred := List.find?_some hfind
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond hmfPred
                  obtain ⟨rfl, hsurv⟩ := hcond
                  obtain ⟨hwEq, haEq⟩ := hmfPred
                  obtain ⟨va0, vv0, hva0, hvv0, hr0⟩ := h.memEq0Ok mf hmfMem
                  have hva_eq := exprEquivFacts_sound h.factsHold haEq hva0 haddr_ev
                  have hr_eq := memFactSurvivesEx_read h.factsHold hsurv haddr_ev h.smem2Ok
                  have hv_eq : v = vv0 := by
                    have hrv := loadWord_zero_read hld
                    rw [hr_eq, ← hwEq, ← hva_eq, hr0] at hrv
                    exact hrv.symm
                  subst hv_eq
                  have hmff := h.memEq0MemFree mf hmfMem
                  simp only [MemFact.isMemFree, Bool.and_eq_true] at hmff
                  obtain ⟨ρ₁₀', h1, _, _⟩ := segInv_bindTgt (y := y) h
                    (SymExpr.norm_sound hvv0)
                    (SymExpr.norm_snapsLt (SymExpr.snapsLt_of_isMemFree hmff.2 st.snaps.size))
                  exact ⟨ρ₁₀', ρ₂.insert y v, mem₂, snaps, by simp [Stmt.exec, Rhs.eval, hm, hld], h1⟩
                · simp [hcond] at hhit
            | none =>
                rw [hhit] at hrest
                simp only [SymMem.read] at hrest
                cases hraw : SymMem.readAux w ext ca st.smem2 with
                | inl fe =>
                    rw [hraw] at haux haux_lt hrest
                    simp only [Option.some.injEq] at hrest; subst hrest
                    obtain ⟨ρ₁₀', h1, _, _⟩ := segInv_bindTgt (y := y) h (SymExpr.norm_sound haux) (SymExpr.norm_snapsLt haux_lt)
                    exact ⟨ρ₁₀', ρ₂.insert y v, mem₂, snaps, by simp [Stmt.exec, Rhs.eval, hm, hld], h1⟩
                | inr ws =>
                    rw [hraw] at haux haux_lt hrest
                    dsimp only at hrest
                    obtain ⟨mws, hmws, hld_ws⟩ := haux
                    cases hfw : forwardWideBytes w ext addr.norm ws with
                    | some fe =>
                        rw [hfw] at hrest
                        simp only [Option.some.injEq] at hrest; subst hrest
                        have hfe := forwardWideBytes_sound hfw hmws (SymExpr.norm_sound haddr_ev) hld_ws
                        obtain ⟨vWide, hvw_lt, hfv⟩ := forwardWideBytes_extract hfw (fun wr hwr => (haux_lt wr hwr).2.1)
                        have hfe_lt : fe.snapsLt st.snaps.size := by
                          unfold forwardVal at hfv
                          cases w with
                          | w64 => simp only [Option.some.injEq] at hfv; subst hfv; exact hvw_lt
                          | w8 | w16 | w32 => simp only [Option.some.injEq] at hfv; subst hfv; exact mkBin_snapsLt hvw_lt trivial
                        obtain ⟨ρ₁₀', h1, _, _⟩ := segInv_bindTgt (y := y) h (SymExpr.norm_sound hfe) (SymExpr.norm_snapsLt hfe_lt)
                        exact ⟨ρ₁₀', ρ₂.insert y v, mem₂, snaps, by simp [Stmt.exec, Rhs.eval, hm, hld], h1⟩
                    | none =>
                        rw [hfw] at hrest
                        have hin := SnapTable.intern_sound h.snapsCons h.snapsLtTab
                          (fun wr hwr => ⟨(haux_lt wr hwr).1, (haux_lt wr hwr).2.1⟩) hmws
                        generalize hint_eq : st.snaps.intern ws = pair at hin hrest
                        obtain ⟨id, snapsTab'⟩ := pair
                        dsimp only at hin hrest
                        obtain ⟨snaps', hid, hle, hagree, hsid, hcons', hltTab'⟩ := hin
                        simp only [Option.some.injEq] at hrest; subst hrest
                        have hlift := h.liftSnaps hle hagree hcons' hltTab'
                        have haddr' : addr.eval ρ₁₀ ctx snaps' = some va := by
                          rw [SymExpr.eval_snaps_congr hagree haddr_lt]; exact haddr_ev
                        have heval : (SymExpr.load id w ext addr.norm).eval ρ₁₀ ctx snaps' = some v := by
                          simp only [SymExpr.eval, Option.bind_eq_bind, SymExpr.norm_sound haddr', Option.bind_some, hsid, hld_ws]
                        obtain ⟨ρ₁₀', h1, _, _⟩ := segInv_bindTgt (y := y) hlift (SymExpr.norm_sound heval)
                          (SymExpr.norm_snapsLt ⟨hid, SymExpr.norm_snapsLt (SymExpr.snapsLt_mono hle haddr_lt)⟩)
                        exact ⟨ρ₁₀', ρ₂.insert y v, mem₂, snaps', by simp [Stmt.exec, Rhs.eval, hm, hld], h1⟩
      | addr m =>
          simp only [stepTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨⟨addr, ca⟩, haddr_eq, rfl⟩ := hstep
          obtain ⟨va, hm, haddr_ev, _⟩ := evalTgtAddr_sound h.tgtEnvEval haddr_eq
          obtain ⟨haddr_lt, _⟩ := evalTgtAddr_snapsLt h.tgtEnvLt haddr_eq
          obtain ⟨ρ₁₀', h1, _, _⟩ := segInv_bindTgt (y := y) h haddr_ev haddr_lt
          exact ⟨ρ₁₀', ρ₂.insert y va, mem₂, snaps, by simp [Stmt.exec, Rhs.eval, hm], h1⟩
      | select c w a b t f =>
          simp only [stepTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨ea, hea, eb, heb, et, het, ef, hef, rfl⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound h.tgtEnvEval hea
          obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound h.tgtEnvEval heb
          obtain ⟨vt, hvt, hevt⟩ := evalTgtArg_sound h.tgtEnvEval het
          obtain ⟨vf, hvf, hevf⟩ := evalTgtArg_sound h.tgtEnvEval hef
          have he : (SymExpr.select c w ea eb et ef).eval ρ₁₀ ctx snaps = some (if c.holds w va vb then vt else vf) := by
            simp [SymExpr.eval, heva, hevb, hevt, hevf]
          obtain ⟨ρ₁₀', h1, _, _⟩ := segInv_bindTgt (y := y) h (SymExpr.norm_sound he)
            (SymExpr.norm_snapsLt ⟨evalTgtArg_snapsLt h.tgtEnvLt hea, evalTgtArg_snapsLt h.tgtEnvLt heb,
              evalTgtArg_snapsLt h.tgtEnvLt het, evalTgtArg_snapsLt h.tgtEnvLt hef⟩)
          exact ⟨ρ₁₀', ρ₂.insert y (if c.holds w va vb then vt else vf), mem₂, snaps,
            by simp [Stmt.exec, Rhs.eval, hva, hvb, hvt, hvf], h1⟩
      | test c w a b =>
          simp only [stepTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨ea, hea, eb, heb, rfl⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound h.tgtEnvEval hea
          obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound h.tgtEnvEval heb
          have he : (SymExpr.test c w ea eb).eval ρ₁₀ ctx snaps = some (if c.holds w va vb then 1 else 0) := by
            simp [SymExpr.eval, heva, hevb]
          obtain ⟨ρ₁₀', h1, _, _⟩ := segInv_bindTgt (y := y) h (SymExpr.norm_sound he)
            (SymExpr.norm_snapsLt ⟨evalTgtArg_snapsLt h.tgtEnvLt hea, evalTgtArg_snapsLt h.tgtEnvLt heb⟩)
          exact ⟨ρ₁₀', ρ₂.insert y (if c.holds w va vb then 1 else 0), mem₂, snaps,
            by simp [Stmt.exec, Rhs.eval, hva, hvb], h1⟩
      | bsr64 a =>
          simp only [stepTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
          obtain ⟨ea, hea, hrest⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound h.tgtEnvEval hea
          have hlta := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt hea)
          split at hrest
          · cases hrest
          · rename_i hnsafe
            have hsafe : isSafeBsr st ea.norm = true := by simpa using hnsafe
            simp only [Option.some.injEq] at hrest; subst hrest
            have hnz := isSafeBsr_sound h hsafe (SymExpr.norm_sound heva)
            have he : (SymExpr.bsr64 ea.norm).eval ρ₁₀ ctx snaps = some (UInt64.ofNat va.toNat.log2) := by
              simp [SymExpr.eval, SymExpr.norm_sound heva, hnz]
            obtain ⟨ρ₁₀', h1, _, _⟩ := segInv_bindTgt (y := y) h (SymExpr.norm_sound he) (SymExpr.norm_snapsLt hlta)
            exact ⟨ρ₁₀', ρ₂.insert y (UInt64.ofNat va.toNat.log2), mem₂, snaps,
              by simp [Stmt.exec, Rhs.eval, hva, hnz], h1⟩
  | limb r1 r2 op =>
      cases op with
      | mulWide64 a b =>
          simp only [stepTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨ea, hea, eb, heb, rfl⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound h.tgtEnvEval hea
          obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound h.tgtEnvEval heb
          have hlta := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt hea)
          have hltb := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt heb)
          obtain ⟨ρ1, h1, hsn1, hmono1⟩ := segInv_bindTgt (y := r1) (v := va * vb) h
            (mkBin_sound (o := .mul) (w := .w64) (SymExpr.norm_sound heva) (SymExpr.norm_sound hevb)
              (by simp [BinOp.eval, X86.Encode.truncate64]))
            (mkBin_snapsLt hlta hltb)
          obtain ⟨ρ2, h2, _, _⟩ := segInv_bindTgt (y := r2) (v := UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64)) h1
            (hmono1 _ _ (SymExpr.norm_sound (e := .mulHi ea.norm eb.norm)
              (by simp [SymExpr.eval, SymExpr.norm_sound heva, SymExpr.norm_sound hevb])))
            (hsn1.symm ▸ SymExpr.norm_snapsLt ⟨hlta, hltb⟩)
          exact ⟨ρ2, _, mem₂, snaps, by simp [Stmt.exec, LimbOp.eval, hva, hvb], h2⟩
      | divWide64 hi lo d =>
          simp only [stepTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
          obtain ⟨ehi, hhi, elo, hlo, ed, hd, hrest⟩ := hstep
          obtain ⟨vhi, hvhi, hevhi⟩ := evalTgtArg_sound h.tgtEnvEval hhi
          obtain ⟨vlo, hvlo, hevlo⟩ := evalTgtArg_sound h.tgtEnvEval hlo
          obtain ⟨vd, hvd, hevd⟩ := evalTgtArg_sound h.tgtEnvEval hd
          have hlthi := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt hhi)
          have hltlo := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt hlo)
          have hltd := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt hd)
          split at hrest
          · cases hrest
          · rename_i hnsafe
            have hsafe : isSafeDivWide st ehi.norm ed.norm = true := by simpa using hnsafe
            simp only [Option.some.injEq] at hrest; subst hrest
            obtain ⟨hnz, hlt⟩ := isSafeDivWide_sound h hsafe (SymExpr.norm_sound hevhi) (SymExpr.norm_sound hevd)
            let qv := UInt64.ofNat ((vhi.toNat * 2 ^ 64 + vlo.toNat) / vd.toNat)
            let rv := UInt64.ofNat ((vhi.toNat * 2 ^ 64 + vlo.toNat) % vd.toNat)
            obtain ⟨ρ1, h1, hsn1, hmono1⟩ := segInv_bindTgt (y := r1) (v := qv) h
              (SymExpr.norm_sound (e := .divQ ehi.norm elo.norm ed.norm)
                (by simp [SymExpr.eval, SymExpr.norm_sound hevhi, SymExpr.norm_sound hevlo, SymExpr.norm_sound hevd, qv]; exact ⟨hnz, hlt⟩))
              (SymExpr.norm_snapsLt ⟨hlthi, hltlo, hltd⟩)
            obtain ⟨ρ2, h2, _, _⟩ := segInv_bindTgt (y := r2) (v := rv) h1
              (hmono1 _ _ (SymExpr.norm_sound (e := .divR ehi.norm elo.norm ed.norm)
                (by simp [SymExpr.eval, SymExpr.norm_sound hevhi, SymExpr.norm_sound hevlo, SymExpr.norm_sound hevd, rv]; exact ⟨hnz, hlt⟩)))
              (hsn1.symm ▸ SymExpr.norm_snapsLt ⟨hlthi, hltlo, hltd⟩)
            have hexec : Stmt.exec ρ₂ mem₂ ctx (.limb r1 r2 (.divWide64 hi lo d)) = some ((ρ₂.insert r1 qv).insert r2 rv, mem₂) := by
              simp [Stmt.exec, LimbOp.eval, hvhi, hvlo, hvd, qv, rv, hnz, Nat.not_le.mpr hlt]
            exact ⟨ρ2, _, mem₂, snaps, hexec, h2⟩
      | addCarry64 a b c =>
          simp only [stepTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨ea, hea, eb, heb, ec, hec, rfl⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound h.tgtEnvEval hea
          obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound h.tgtEnvEval heb
          obtain ⟨vc, hvc, hevc⟩ := evalTgtArg_sound h.tgtEnvEval hec
          have hlta := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt hea)
          have hltb := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt heb)
          have hltc := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt hec)
          let cin : Nat := if vc == 0 then 0 else 1
          obtain ⟨ρ1, h1, hsn1, hmono1⟩ := segInv_bindTgt (y := r1) (v := va + vb + UInt64.ofNat cin) h
            (SymExpr.norm_sound (e := .addCLo ea.norm eb.norm ec.norm)
              (by simp [SymExpr.eval, SymExpr.norm_sound heva, SymExpr.norm_sound hevb, SymExpr.norm_sound hevc, cin]))
            (SymExpr.norm_snapsLt ⟨hlta, hltb, hltc⟩)
          obtain ⟨ρ2, h2, _, _⟩ := segInv_bindTgt (y := r2) (v := if 2 ^ 64 ≤ va.toNat + vb.toNat + cin then 1 else 0) h1
            (hmono1 _ _ (SymExpr.norm_sound (e := .addCHi ea.norm eb.norm ec.norm)
              (by simp [SymExpr.eval, SymExpr.norm_sound heva, SymExpr.norm_sound hevb, SymExpr.norm_sound hevc, cin])))
            (hsn1.symm ▸ SymExpr.norm_snapsLt ⟨hlta, hltb, hltc⟩)
          exact ⟨ρ2, _, mem₂, snaps, by simp [Stmt.exec, LimbOp.eval, hva, hvb, hvc, cin], h2⟩
      | subBorrow64 a b c =>
          simp only [stepTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨ea, hea, eb, heb, ec, hec, rfl⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound h.tgtEnvEval hea
          obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound h.tgtEnvEval heb
          obtain ⟨vc, hvc, hevc⟩ := evalTgtArg_sound h.tgtEnvEval hec
          have hlta := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt hea)
          have hltb := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt heb)
          have hltc := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt hec)
          let bin : Nat := if vc == 0 then 0 else 1
          obtain ⟨ρ1, h1, hsn1, hmono1⟩ := segInv_bindTgt (y := r1) (v := va - vb - UInt64.ofNat bin) h
            (SymExpr.norm_sound (e := .subBLo ea.norm eb.norm ec.norm)
              (by simp [SymExpr.eval, SymExpr.norm_sound heva, SymExpr.norm_sound hevb, SymExpr.norm_sound hevc, bin]))
            (SymExpr.norm_snapsLt ⟨hlta, hltb, hltc⟩)
          obtain ⟨ρ2, h2, _, _⟩ := segInv_bindTgt (y := r2) (v := if va.toNat < vb.toNat + bin then 1 else 0) h1
            (hmono1 _ _ (SymExpr.norm_sound (e := .subBHi ea.norm eb.norm ec.norm)
              (by simp [SymExpr.eval, SymExpr.norm_sound heva, SymExpr.norm_sound hevb, SymExpr.norm_sound hevc, bin])))
            (hsn1.symm ▸ SymExpr.norm_snapsLt ⟨hlta, hltb, hltc⟩)
          exact ⟨ρ2, _, mem₂, snaps, by simp [Stmt.exec, LimbOp.eval, hva, hvb, hvc, bin], h2⟩
      | mulAddCarry64 a b acc carry =>
          simp only [stepTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨ea, hea, eb, heb, eacc, heacc, ec, hec, rfl⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound h.tgtEnvEval hea
          obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound h.tgtEnvEval heb
          obtain ⟨vacc, hvacc, hevacc⟩ := evalTgtArg_sound h.tgtEnvEval heacc
          obtain ⟨vc, hvc, hevc⟩ := evalTgtArg_sound h.tgtEnvEval hec
          have hlta := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt hea)
          have hltb := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt heb)
          have hltacc := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt heacc)
          have hltc := SymExpr.norm_snapsLt (evalTgtArg_snapsLt h.tgtEnvLt hec)
          have ⟨hs1, hs2, hlt1, hlt2⟩ := mulAddCarrySym_sound (SymExpr.norm_sound heva)
            (SymExpr.norm_sound hevb) (SymExpr.norm_sound hevacc) (SymExpr.norm_sound hevc)
            hlta hltb hltacc hltc
          let total := va.toNat * vb.toNat + vacc.toNat + vc.toNat
          obtain ⟨ρ1, h1, hsn1, hmono1⟩ := segInv_bindTgt (y := r1) (v := UInt64.ofNat total) h hs1 hlt1
          obtain ⟨ρ2, h2, _, _⟩ := segInv_bindTgt (y := r2) (v := UInt64.ofNat (total / 2 ^ 64)) h1
            (hmono1 _ _ hs2) (hsn1.symm ▸ hlt2)
          exact ⟨ρ2, _, mem₂, snaps, by simp [Stmt.exec, LimbOp.eval, hva, hvb, hvacc, hvc, total], h2⟩
  | store w m a =>
      simp only [stepTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
      obtain ⟨⟨addr, ca⟩, haddr_eq, val, hval_eq, hrest⟩ := hstep
      obtain ⟨va, hm, haddr_ev, hca⟩ := evalTgtAddr_sound h.tgtEnvEval haddr_eq
      obtain ⟨haddr_lt, hca_lt⟩ := evalTgtAddr_snapsLt h.tgtEnvLt haddr_eq
      obtain ⟨vv, ha, hval_ev⟩ := evalTgtArg_sound h.tgtEnvEval hval_eq
      have hval_lt := evalTgtArg_snapsLt h.tgtEnvLt hval_eq
      have hvalN := SymExpr.normFacts_sound h.factsHold (SymExpr.norm_sound hval_ev)
      have hvalN_lt := SymExpr.normFacts_snapsLt st.facts (SymExpr.norm_snapsLt hval_lt)
      split at hrest
      · cases hrest
      · rename_i hnsafe
        have hsafe : isSafeStore st w addr = true := by simpa using hnsafe
        simp only [Option.some.injEq] at hrest; subst hrest
        have hwa := isSafeStore_sound h hsafe haddr_ev
        by_cases hself : isSelfStore st.facts st.memEq0 (dropShadowed w ca st.smem2) w addr ca
            (val.norm.normFacts st.facts) = true
        · have hself' := hself
          unfold isSelfStore at hself'
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hself'
          obtain ⟨hdisj, hmatch⟩ := hself'
          have hr0 : mem₀.read w va = vv := by
            rcases hmatch with hdirect | ⟨mf, hmfMem, ⟨rfl, haEq⟩, hvEq⟩
            · cases hvalEq : val.norm.normFacts st.facts with
              | load s w' ext a' =>
                  rw [hvalEq] at hdirect hvalN
                  cases s with
                  | zero =>
                      cases ext with
                      | zero =>
                          simp only [Bool.and_eq_true, beq_iff_eq] at hdirect
                          obtain ⟨rfl, haEq⟩ := hdirect
                          simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvalN
                          obtain ⟨va0, hva0, hld⟩ := hvalN
                          rw [h.snaps0] at hld
                          have hvaEq : va0 = va := exprEquivFacts_sound h.factsHold haEq hva0 haddr_ev
                          rw [hvaEq] at hld; exact loadWord_zero_read hld
                      | sign => simp at hdirect
                  | succ _ => simp at hdirect
              | _ => rw [hvalEq] at hdirect; simp at hdirect
            · obtain ⟨va0, vv0, hva0, hvv0, hr0⟩ := h.memEq0Ok mf hmfMem
              have hvaEq : va0 = va := exprEquivFacts_sound h.factsHold haEq hva0 haddr_ev
              have hvvEq : vv0 = vv := exprEquivFacts_sound h.factsHold hvEq hvv0 hvalN
              rw [hvaEq, hvvEq] at hr0; exact hr0
          obtain ⟨m', hm', hweq⟩ := dropShadowed_sound (w := w) (vv := vv) hca h.smem2Valid h.smem2Ok
          have hnoop : m'.write w va vv = m' :=
            applyWrites_self_store_read_disjoint hca hr0 (dropShadowed_valid h.smem2Valid) hdisj hm'
          refine ⟨ρ₁₀, ρ₂, mem₂.write w va vv, snaps, by simp [Stmt.exec, hm, ha, X86.Memory.write?, hwa],
            { h with
              smem2Ok := by simp only [hself, ↓reduceIte, ← hweq, hnoop]; exact hm'
              smem2Valid := by simp only [hself, ↓reduceIte]; exact dropShadowed_valid h.smem2Valid
              smem2Lt := by simp only [hself, ↓reduceIte]; exact dropShadowed_snapsLt h.smem2Lt }⟩
        · obtain ⟨m', hm', hweq⟩ := dropShadowed_sound (w := w) (vv := vv) hca h.smem2Valid h.smem2Ok
          refine ⟨ρ₁₀, ρ₂, mem₂.write w va vv, snaps, by simp [Stmt.exec, hm, ha, X86.Memory.write?, hwa],
            { h with
              smem2Ok := by
                simp only [hself, Bool.false_eq_true, ↓reduceIte, SymMem.write, applyWrites, Option.bind_eq_bind, hm',
                  SymExpr.norm_sound haddr_ev, SymExpr.norm_sound hvalN,
                  Option.bind_some, hweq]
              smem2Valid := fun wr hmem => by
                simp only [hself, Bool.false_eq_true, ↓reduceIte, SymMem.write, List.mem_cons] at hmem
                rcases hmem with rfl | hmem
                · exact ⟨va, vv, SymExpr.norm_sound haddr_ev, SymExpr.norm_sound hvalN, hca⟩
                · exact dropShadowed_valid h.smem2Valid wr hmem
              smem2Lt := fun wr hmem => by
                simp only [hself, Bool.false_eq_true, ↓reduceIte, SymMem.write, List.mem_cons] at hmem
                rcases hmem with rfl | hmem
                · exact ⟨SymExpr.norm_snapsLt haddr_lt, SymExpr.norm_snapsLt hvalN_lt, hca_lt⟩
                · exact dropShadowed_snapsLt h.smem2Lt wr hmem }⟩
  | call _ _ _ => simp [stepTgtStmt] at hstep

theorem stepTgtList_sound {ρ₁ : Env} {mem₀ mem₁ : X86.Memory} {ctx : Word} :
    ∀ {seg : List Stmt} {st st' : SegState} {ρ₁₀ ρ₂ : Env} {mem₂ : X86.Memory} {snaps : MemSnaps},
      SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps →
      stepTgtList st seg = some st' →
      ∃ ρ₁₀' ρ₂' mem₂' snaps',
        execList ρ₂ mem₂ ctx seg = some (ρ₂', mem₂') ∧
        SegInv st' ρ₁₀' mem₀ ρ₁ mem₁ ρ₂' mem₂' ctx snaps'
  | [], st, st', ρ₁₀, ρ₂, mem₂, snaps, h, hstep => by
      simp only [stepTgtList, Option.some.injEq] at hstep; subst hstep
      exact ⟨ρ₁₀, ρ₂, mem₂, snaps, rfl, h⟩
  | s :: rest, st, st', ρ₁₀, ρ₂, mem₂, snaps, h, hstep => by
      simp only [stepTgtList, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
      obtain ⟨st1, h1, h2⟩ := hstep
      obtain ⟨ρ₁₀1, ρ₂1, mem₂1, snaps1, hx1, hinv1⟩ := stepTgtStmt_sound h h1
      obtain ⟨ρ₁₀', ρ₂', mem₂', snaps', hx2, hinv'⟩ := stepTgtList_sound hinv1 h2
      exact ⟨ρ₁₀', ρ₂', mem₂', snaps', by simp [execList, hx1, hx2], hinv'⟩

/-- Stepping a pure total preheader statement succeeds without modifying memory. -/
theorem stepTotalTgtStmt_sound {ρ₁₀ ρ₂ : Env} {mem : X86.Memory} {ctx : Word} {snaps : MemSnaps}
    {tgtEnv tgtEnv' : Src.NatMap SymExpr} {s : Stmt}
    (htgt : ∀ y ey, tgtEnv.get? y = some ey → ∃ v, ρ₂[y]? = some v ∧ ey.eval ρ₁₀ ctx snaps = some v)
    (hstep : stepTotalTgtStmt tgtEnv s = some tgtEnv') :
    s.isCall = false ∧
    ∃ ρ₂', s.exec ρ₂ mem ctx = some (ρ₂', mem) ∧
      ∀ y ey, tgtEnv'.get? y = some ey → ∃ v, ρ₂'[y]? = some v ∧ ey.eval ρ₁₀ ctx snaps = some v := by
  have hins : ∀ (m : Src.NatMap SymExpr) (ρ : Env) (z : VReg) (v : Word) (e : SymExpr),
      (∀ y ey, m.get? y = some ey → ∃ vy, ρ[y]? = some vy ∧ ey.eval ρ₁₀ ctx snaps = some vy) →
      e.eval ρ₁₀ ctx snaps = some v →
      ∀ y ey, (m.insert z e).get? y = some ey →
        ∃ vy, (ρ.insert z v)[y]? = some vy ∧ ey.eval ρ₁₀ ctx snaps = some vy := by
    intro m ρ z v e hm he y ey hy
    rw [Src.NatMap.get?_insert] at hy
    rw [env_insert_get]
    by_cases hyz : y = z
    · subst hyz; simp only [↓reduceIte, Option.some.injEq] at hy; subst hy; exact ⟨v, by simp, he⟩
    · simp only [hyz, ↓reduceIte] at hy
      have hzy : z ≠ y := Ne.symm hyz
      simp only [hzy, ↓reduceIte]
      exact hm y ey hy
  cases s with
  | assign y r =>
      refine ⟨rfl, ?_⟩
      cases r with
      | arg a =>
          simp only [stepTotalTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨ea, hea, rfl⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound htgt hea
          exact ⟨ρ₂.insert y va, by simp [Stmt.exec, Rhs.eval, hva], hins _ _ _ _ _ htgt (SymExpr.norm_sound heva)⟩
      | bin o w a b =>
          simp only [stepTotalTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
          obtain ⟨ea, hea, eb, heb, hrest⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound htgt hea
          obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound htgt heb
          have hbin_ok : (∃ v, o.eval w va vb = some v) ∧ tgtEnv.insert y (mkBin o w ea.norm eb.norm) = tgtEnv' := by
            cases hnb : eb.norm with
            | imm k =>
                rw [hnb] at hrest; dsimp only at hrest
                cases hok : (binOpIsTotal o || w.truncate k != 0) with
                | false => rw [hok] at hrest; cases hrest
                | true =>
                    rw [hok] at hrest
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrest
                    refine ⟨?_, hrest⟩
                    rw [Bool.or_eq_true] at hok
                    rcases hok with htot | hnz
                    · cases o <;> simp [binOpIsTotal] at htot <;> simp [BinOp.eval]
                    · have heb' := SymExpr.norm_sound hevb
                      rw [hnb] at heb'; simp only [SymExpr.eval, Option.some.injEq] at heb'; subst heb'
                      have hne : w.truncate k ≠ 0 := by simpa [bne] using hnz
                      cases o <;> simp [BinOp.eval, hne]
            | _ =>
                rw [hnb] at hrest; dsimp only at hrest
                cases hok : binOpIsTotal o with
                | false => rw [hok] at hrest; cases hrest
                | true =>
                    rw [hok] at hrest
                    simp only [Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrest
                    refine ⟨?_, hrest⟩
                    cases o <;> simp [binOpIsTotal] at hok <;> simp [BinOp.eval]
          obtain ⟨⟨v, hv⟩, rfl⟩ := hbin_ok
          exact ⟨ρ₂.insert y v, by simp [Stmt.exec, Rhs.eval, hva, hvb, hv],
            hins _ _ _ _ _ htgt (mkBin_sound (SymExpr.norm_sound heva) (SymExpr.norm_sound hevb) hv)⟩
      | addr m =>
          simp only [stepTotalTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨⟨addr, _⟩, haddr_eq, rfl⟩ := hstep
          obtain ⟨va, hm, haddr_ev, _⟩ := evalTgtAddr_sound htgt haddr_eq
          exact ⟨ρ₂.insert y va, by simp [Stmt.exec, Rhs.eval, hm], hins _ _ _ _ _ htgt haddr_ev⟩
      | select c w a b t f =>
          simp only [stepTotalTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨ea, hea, eb, heb, et, het, ef, hef, rfl⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound htgt hea
          obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound htgt heb
          obtain ⟨vt, hvt, hevt⟩ := evalTgtArg_sound htgt het
          obtain ⟨vf, hvf, hevf⟩ := evalTgtArg_sound htgt hef
          exact ⟨ρ₂.insert y (if c.holds w va vb then vt else vf),
            by simp [Stmt.exec, Rhs.eval, hva, hvb, hvt, hvf],
            hins _ _ _ _ _ htgt (SymExpr.norm_sound (by simp [SymExpr.eval, heva, hevb, hevt, hevf]))⟩
      | test c w a b =>
          simp only [stepTotalTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨ea, hea, eb, heb, rfl⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound htgt hea
          obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound htgt heb
          exact ⟨ρ₂.insert y (if c.holds w va vb then 1 else 0),
            by simp [Stmt.exec, Rhs.eval, hva, hvb],
            hins _ _ _ _ _ htgt (SymExpr.norm_sound (by simp [SymExpr.eval, heva, hevb]))⟩
      | bsr64 a =>
          simp only [stepTotalTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
          obtain ⟨ea, hea, hrest⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound htgt hea
          cases hna : ea.norm with
          | imm k =>
              rw [hna] at hrest; dsimp only at hrest
              have hea' := SymExpr.norm_sound heva
              rw [hna] at hea'; simp only [SymExpr.eval, Option.some.injEq] at hea'; subst hea'
              cases hnz : (k != 0) with
              | false => rw [hnz] at hrest; cases hrest
              | true =>
                  rw [hnz] at hrest; simp only [↓reduceIte, Option.some.injEq] at hrest; subst hrest
                  have hne : k ≠ 0 := by simpa [bne] using hnz
                  exact ⟨ρ₂.insert y (UInt64.ofNat k.toNat.log2),
                    by simp [Stmt.exec, Rhs.eval, hva, hne],
                    hins _ _ _ _ _ htgt rfl⟩
          | _ => rw [hna] at hrest; cases hrest
      | load _ _ _ => simp [stepTotalTgtStmt] at hstep
  | limb r1 r2 op =>
      refine ⟨rfl, ?_⟩
      cases op with
      | mulWide64 a b =>
          simp only [stepTotalTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨ea, hea, eb, heb, rfl⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound htgt hea
          obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound htgt heb
          have h1 := hins _ _ r1 (va * vb) _ htgt
            (mkBin_sound (o := .mul) (w := .w64) (SymExpr.norm_sound heva) (SymExpr.norm_sound hevb)
              (by simp [BinOp.eval, X86.Encode.truncate64]))
          have h2 := hins _ _ r2 (UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64)) _ h1
            (SymExpr.norm_sound (e := .mulHi ea.norm eb.norm)
              (by simp [SymExpr.eval, SymExpr.norm_sound heva, SymExpr.norm_sound hevb]))
          exact ⟨_, by simp [Stmt.exec, LimbOp.eval, hva, hvb], h2⟩
      | addCarry64 a b c =>
          simp only [stepTotalTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨ea, hea, eb, heb, ec, hec, rfl⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound htgt hea
          obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound htgt heb
          obtain ⟨vc, hvc, hevc⟩ := evalTgtArg_sound htgt hec
          let cin : Nat := if vc == 0 then 0 else 1
          have h1 := hins _ _ r1 (va + vb + UInt64.ofNat cin) _ htgt
            (SymExpr.norm_sound (e := .addCLo ea.norm eb.norm ec.norm)
              (by simp [SymExpr.eval, SymExpr.norm_sound heva, SymExpr.norm_sound hevb, SymExpr.norm_sound hevc, cin]))
          have h2 := hins _ _ r2 (if 2 ^ 64 ≤ va.toNat + vb.toNat + cin then 1 else 0) _ h1
            (SymExpr.norm_sound (e := .addCHi ea.norm eb.norm ec.norm)
              (by simp [SymExpr.eval, SymExpr.norm_sound heva, SymExpr.norm_sound hevb, SymExpr.norm_sound hevc, cin]))
          exact ⟨_, by simp [Stmt.exec, LimbOp.eval, hva, hvb, hvc, cin], h2⟩
      | subBorrow64 a b c =>
          simp only [stepTotalTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨ea, hea, eb, heb, ec, hec, rfl⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound htgt hea
          obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound htgt heb
          obtain ⟨vc, hvc, hevc⟩ := evalTgtArg_sound htgt hec
          let bin : Nat := if vc == 0 then 0 else 1
          have h1 := hins _ _ r1 (va - vb - UInt64.ofNat bin) _ htgt
            (SymExpr.norm_sound (e := .subBLo ea.norm eb.norm ec.norm)
              (by simp [SymExpr.eval, SymExpr.norm_sound heva, SymExpr.norm_sound hevb, SymExpr.norm_sound hevc, bin]))
          have h2 := hins _ _ r2 (if va.toNat < vb.toNat + bin then 1 else 0) _ h1
            (SymExpr.norm_sound (e := .subBHi ea.norm eb.norm ec.norm)
              (by simp [SymExpr.eval, SymExpr.norm_sound heva, SymExpr.norm_sound hevb, SymExpr.norm_sound hevc, bin]))
          exact ⟨_, by simp [Stmt.exec, LimbOp.eval, hva, hvb, hvc, bin], h2⟩
      | mulAddCarry64 a b acc carry =>
          simp only [stepTotalTgtStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hstep
          obtain ⟨ea, hea, eb, heb, eacc, heacc, ec, hec, rfl⟩ := hstep
          obtain ⟨va, hva, heva⟩ := evalTgtArg_sound htgt hea
          obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound htgt heb
          obtain ⟨vacc, hvacc, hevacc⟩ := evalTgtArg_sound htgt heacc
          obtain ⟨vc, hvc, hevc⟩ := evalTgtArg_sound htgt hec
          have ⟨hs1, hs2⟩ := mulAddCarrySym_eval (SymExpr.norm_sound heva)
            (SymExpr.norm_sound hevb) (SymExpr.norm_sound hevacc) (SymExpr.norm_sound hevc)
          let total := va.toNat * vb.toNat + vacc.toNat + vc.toNat
          have h1 := hins _ _ r1 (UInt64.ofNat total) _ htgt hs1
          have h2 := hins _ _ r2 (UInt64.ofNat (total / 2 ^ 64)) _ h1 hs2
          exact ⟨_, by simp [Stmt.exec, LimbOp.eval, hva, hvb, hvacc, hvc, total], h2⟩
      | divWide64 _ _ _ => simp [stepTotalTgtStmt] at hstep
  | store _ _ _ => simp [stepTotalTgtStmt] at hstep
  | call _ _ _ => simp [stepTotalTgtStmt] at hstep

theorem stepTotalTgtList_sound {ρ₁₀ : Env} {mem : X86.Memory} {ctx : Word} {snaps : MemSnaps} :
    ∀ {ss : List Stmt} {tgtEnv tgtEnv' : Src.NatMap SymExpr} {ρ₂ : Env},
      (∀ y ey, tgtEnv.get? y = some ey → ∃ v, ρ₂[y]? = some v ∧ ey.eval ρ₁₀ ctx snaps = some v) →
      stepTotalTgtList tgtEnv ss = some tgtEnv' →
      (∀ s ∈ ss, s.isCall = false) ∧
      ∃ ρ₂', execList ρ₂ mem ctx ss = some (ρ₂', mem) ∧
        ∀ y ey, tgtEnv'.get? y = some ey → ∃ v, ρ₂'[y]? = some v ∧ ey.eval ρ₁₀ ctx snaps = some v
  | [], tgtEnv, tgtEnv', ρ₂, htgt, hstep => by
      simp only [stepTotalTgtList, Option.some.injEq] at hstep; subst hstep
      exact ⟨(fun _ h => by cases h), ρ₂, rfl, htgt⟩
  | s :: rest, tgtEnv, tgtEnv', ρ₂, htgt, hstep => by
      simp only [stepTotalTgtList, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
      obtain ⟨t1, h1, h2⟩ := hstep
      obtain ⟨hnc1, ρ₂1, hx1, htgt1⟩ := stepTotalTgtStmt_sound (mem := mem) htgt h1
      obtain ⟨hnc2, ρ₂', hx2, htgt'⟩ := stepTotalTgtList_sound (mem := mem) htgt1 h2
      refine ⟨fun s' hs' => ?_, ρ₂', by simp [execList, hx1, hx2], htgt'⟩
      simp only [List.mem_cons] at hs'
      rcases hs' with rfl | hs'
      · exact hnc1
      · exact hnc2 s' hs'

/-- Replacing the registers `facts` pin to one value by that value keeps a defined value. -/
theorem SymExpr.pinRegs_eval {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    (hfacts : FactsHold ρ ctx snaps facts) :
    ∀ {e : SymExpr} {v : Word}, e.eval ρ ctx snaps = some v →
      (e.pinRegs facts).eval ρ ctx snaps = some v
  | .reg x, v, h => by
      have hr := rangeOf_sound hfacts h
      simp only [SymExpr.pinRegs]
      split
      · rename_i heq
        simp only [beq_iff_eq] at heq
        obtain ⟨hlo, hhi⟩ := hr
        have hv : v.toNat = (rangeOf facts (.reg x)).lo := by omega
        simp only [SymExpr.eval, Option.some.injEq]
        rw [← hv, UInt64.ofNat_toNat]
      · exact h
  | .bin o w a b, v, h => by
      simp only [SymExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, ho⟩ := h
      simp only [SymExpr.pinRegs, SymExpr.eval, Option.bind_eq_bind,
        pinRegs_eval hfacts ha, pinRegs_eval hfacts hb, Option.bind_some, ho]
  | .imm _, _, h | .ctx, _, h | .select .., _, h | .test .., _, h | .bsr64 _, _, h
  | .mulHi .., _, h | .divQ .., _, h | .divR .., _, h | .addCLo .., _, h | .addCHi .., _, h
  | .subBLo .., _, h | .subBHi .., _, h | .load .., _, h => h

/-- `exprEquivPinned` soundness: two values it relates under facts that hold are equal. -/
theorem exprEquivPinned_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {facts : List PFact}
    {e1 e2 : SymExpr} {v1 v2 : Word}
    (hfacts : FactsHold ρ ctx snaps facts)
    (heq : exprEquivPinned facts e1 e2 = true)
    (h1 : e1.eval ρ ctx snaps = some v1) (h2 : e2.eval ρ ctx snaps = some v2) :
    v1 = v2 := by
  unfold exprEquivPinned at heq
  simp only [Bool.or_eq_true, Bool.and_eq_true] at heq
  rcases heq with heq | ⟨_, heq⟩
  · exact exprEquivFactsEx_sound hfacts heq h1 h2
  · exact exprEquiv_sound heq
      (SymExpr.normFacts_sound hfacts (SymExpr.pinRegs_eval hfacts h1))
      (SymExpr.normFacts_sound hfacts (SymExpr.pinRegs_eval hfacts h2))

/-- `writesEquivFacts` soundness: under facts that hold, two write logs it relates produce the same
memory (same widths, equal addresses and equal stored words, entry by entry). -/
theorem writesEquivFacts_sound {ρ : Env} {ctx : Word} {snaps : MemSnaps} {mem₀ : X86.Memory}
    {facts : List PFact} (hfacts : FactsHold ρ ctx snaps facts) :
    ∀ {ws1 ws2 : List MemWrite} {m1 m2 : X86.Memory},
      writesEquivFacts facts ws1 ws2 = true →
      applyWrites ρ ctx snaps mem₀ ws1 = some m1 →
      applyWrites ρ ctx snaps mem₀ ws2 = some m2 →
      m1 = m2
  | [], [], m1, m2, _, h1, h2 => by
      simp only [applyWrites, Option.some.injEq] at h1 h2; rw [← h1, ← h2]
  | w1 :: r1, w2 :: r2, m1, m2, heq, h1, h2 => by
      unfold writesEquivFacts at heq
      split at heq
      · rename_i hsame
        simp only [Bool.and_eq_true, beq_iff_eq] at hsame
        obtain ⟨⟨hw, ha⟩, hv⟩ := hsame
        simp only [applyWrites, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
        obtain ⟨m1', hm1', a1, ha1, v1, hv1, rfl⟩ := h1
        obtain ⟨m2', hm2', a2, ha2, v2, hv2, rfl⟩ := h2
        have hm := writesEquivFacts_sound hfacts heq hm1' hm2'
        have ha_eq := exprEquivFacts_sound hfacts ha ha1 ha2
        have hv_eq := exprEquivPinned_sound hfacts hv hv1 hv2
        rw [hm, hw, ha_eq, hv_eq]
      · cases hmw : matchWideStoreBytes w2.width w2.addr w2.val (w1 :: r1) with
        | none => rw [hmw] at heq; cases heq
        | some r1' =>
            rw [hmw] at heq
            simp only [applyWrites, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h2
            obtain ⟨m2', hm2', a2, ha2, v2, hv2, rfl⟩ := h2
            have hr1'_def := matchWideStoreBytes_drop hmw
            have hsplit : w1 :: r1 = (w1 :: r1).take w2.width.bytes ++ r1' := by
              rw [hr1'_def]; exact (List.take_append_drop _ _).symm
            have h1_split := h1
            rw [hsplit, applyWrites_append] at h1_split
            simp only [Option.bind_eq_some_iff] at h1_split
            obtain ⟨m1', hm1', _⟩ := h1_split
            have hm_rest := writesEquivFacts_sound hfacts heq hm1' hm2'
            subst hm_rest
            exact matchWideStoreBytes_sound hmw h1 hm1' ha2 hv2
  | [], _ :: _, _, _, heq, _, _ => by cases heq
  | _ :: _, [], _, _, heq, _, _ => by cases heq

/-! ## Master segment theorem (`checkSeg_sound`) -/

theorem valFactsAux_holds {ρ : Env} {ctx : Word} {snaps : MemSnaps} (off : VReg) :
    ∀ (es : List SymExpr) (i : Nat),
      (∀ j e, es[j]? = some e → ∃ v, ρ[off + (i + j)]? = some v ∧ e.eval ρ ctx snaps = some v) →
      FactsHold ρ ctx snaps (valFactsAux off i es)
  | [], _, _ => by intro f hf; simp [valFactsAux] at hf
  | e :: es, i, h => by
      have hrest : FactsHold ρ ctx snaps (valFactsAux off (i + 1) es) :=
        valFactsAux_holds off es (i + 1) fun j e' hj => by
          obtain ⟨v, hv, hev⟩ := h (j + 1) e' (by simpa using hj)
          exact ⟨v, by rw [show i + 1 + j = i + (j + 1) by omega]; exact hv, hev⟩
      unfold valFactsAux
      split
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · obtain ⟨v, hv, hev⟩ := h 0 e rfl
          exact ⟨v, v, by simpa [SymExpr.eval] using hv, hev, by simp [Cond.holds]⟩
        · exact hrest f hf
      · exact hrest

theorem valFactsAux_memFree (off : VReg) :
    ∀ (es : List SymExpr) (i : Nat), ∀ f ∈ valFactsAux off i es, f.isMemFree = true
  | [], _ => by intro f hf; simp [valFactsAux] at hf
  | e :: es, i => by
      unfold valFactsAux
      split
      · rename_i he
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · simp [PFact.isMemFree, SymExpr.isMemFree, he]
        · exact valFactsAux_memFree off es (i + 1) f hf
      · exact valFactsAux_memFree off es (i + 1)

/-- Adding the definitions of the memory-free hash-consed values preserves `SegInv`. -/
theorem segInv_withValFacts {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps) :
    SegInv st.withValFacts ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps := by
  unfold SegState.withValFacts
  split
  · exact h
  · have hv : FactsHold ρ₁₀ ctx snaps (valFactsAux st.valOff 0 st.vals.toList) :=
      valFactsAux_holds st.valOff st.vals.toList 0 fun j e hj => by
        rw [Nat.zero_add]
        exact h.valsOk j e (by simpa using hj)
    exact { h with
      factsHold := fun f hf => by
        rcases List.mem_append.mp hf with hf | hf
        · exact h.factsHold f hf
        · exact hv f hf
      factsMemFree := fun f hf => by
        rcases List.mem_append.mp hf with hf | hf
        · exact h.factsMemFree f hf
        · exact valFactsAux_memFree st.valOff st.vals.toList 0 f hf }


/-- **Segment soundness:** if `checkSeg inv seg1 seg2 = some st` and `seg1` runs from
`(ρ₁₀, mem₀)` to `(ρ₁', mem₁)`, then `seg2` runs from `(ρ₂₀, mem₀)` to `(ρ₂', mem₁)`
with the **exact same final memory `mem₁`** and satisfies `SegInv`. -/
theorem checkSeg_sound {valOff : VReg} {inv : BlockInv} {seg1 seg2 : List Stmt} {st : SegState}
    {ρ₁₀ ρ₁' ρ₂₀ : Env} {mem₀ mem₁ : X86.Memory} {ctx : Word}
    (hfresh : ∀ u, valOff > 0 → valOff ≤ u → ρ₁₀[u]? = none)
    (hinv : inv.Holds ρ₁₀ ρ₂₀ mem₀ ctx)
    (hchk : checkSeg valOff inv seg1 seg2 = some st)
    (hx1 : execList ρ₁₀ mem₀ ctx seg1 = some (ρ₁', mem₁)) :
    ∃ ρ_sym ρ₂' snaps,
      execList ρ₂₀ mem₀ ctx seg2 = some (ρ₂', mem₁) ∧
      SegInv st ρ_sym mem₀ ρ₁' mem₁ ρ₂' mem₁ ctx snaps := by
  unfold checkSeg at hchk
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hchk
  obtain ⟨st2, htgt, hmem⟩ := hchk
  split at hmem
  · rename_i hmeq
    simp only [Option.some.injEq] at hmem; subst hmem
    have h0 := segInv_ofInvWith hfresh hinv
    obtain ⟨ρ₁₀1, snaps1, h1⟩ := stepSrcList_sound h0 hx1
    obtain ⟨ρ_sym, ρ₂', mem₂', snaps2, hx2, h2'⟩ := stepTgtList_sound h1 htgt
    have h2 := segInv_withValFacts h2'
    have heq_mem : mem₁ = mem₂' := by
      rcases Bool.or_eq_true_iff.mp hmeq with h | h
      · exact writesEquiv_sound h h2.smem1Ok h2.smem2Ok
      · exact writesEquivFacts_sound h2.factsHold h h2.smem1Ok h2.smem2Ok
    subst heq_mem
    exact ⟨ρ_sym, ρ₂', snaps2, hx2, h2⟩
  · cases hmem

/-! ## Arguments, entailment, post-call, and entry invariant soundness -/

theorem checkArgEquiv_sound {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} {a1 a2 : Arg} {v : Word}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (hchk : checkArgEquiv st a1 a2 = true) (ha1 : a1.eval ρ₁ = some v) :
    a2.eval ρ₂ = some v := by
  unfold checkArgEquiv at hchk
  cases hg : evalTgtArg st.tgtEnv a2 with
  | none => rw [hg] at hchk; cases hchk
  | some e2 =>
      rw [hg] at hchk
      obtain ⟨v2, hv2, hev2⟩ := evalTgtArg_sound h.tgtEnvEval hg
      have hev1 := argToSym_eval h.srcEnvEval ha1
      have heq := exprEquivFactsEx_sound h.factsHold hchk hev1 hev2
      rw [← heq] at hv2; exact hv2

theorem checkArgsEquiv_sound {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps) :
    ∀ {as1 as2 : List Arg} {vs : List Word},
      checkArgsEquiv st as1 as2 = true → evalArgs ρ₁ as1 = some vs → evalArgs ρ₂ as2 = some vs
  | [], [], _, _, h1 => by simp only [evalArgs_nil, Option.some.injEq] at h1; subst h1; rfl
  | a1 :: r1, a2 :: r2, _, hchk, h1 => by
      simp only [checkArgsEquiv, Bool.and_eq_true] at hchk
      simp only [evalArgs_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1
      obtain ⟨v, hv, vs, hvs, rfl⟩ := h1
      have hv2 := checkArgEquiv_sound h hchk.1 hv
      have hvs2 := checkArgsEquiv_sound h hchk.2 hvs
      simp [evalArgs_cons, hv2, hvs2]
  | [], _ :: _, _, hchk, _ | _ :: _, [], _, hchk, _ => by cases hchk

theorem checkEntails_sound {ρ₁₀ ρ₁ ρ₂ : Env} {mem : X86.Memory} {ctx : Word} {snaps : MemSnaps}
    {srcEnv1 tgtEnv1 : Src.NatMap SymExpr} {srcDef1 : Src.NatSet}
    {allFacts : List PFact} {smem : SymMem} {memEq0 : List MemFact} {tgtInv : BlockInv}
    (hsrc : ∀ x v, ρ₁[x]? = some v → (srcLookup srcEnv1 x).eval ρ₁₀ ctx snaps = some v)
    (hdef : ∀ x, srcDef1.contains x = true → ρ₁[x]?.isSome = true)
    (htgt : ∀ y ey, tgtEnv1.get? y = some ey → ∃ v, ρ₂[y]? = some v ∧ ey.eval ρ₁₀ ctx snaps = some v)
    (hfacts : FactsHold ρ₁₀ ctx snaps allFacts)
    (hsmem : applyWrites ρ₁₀ ctx snaps (snaps 0) smem = some mem)
    (hmemEq0 : ∀ m0 ∈ memEq0, ∃ va vv,
      m0.addr.eval ρ₁₀ ctx snaps = some va ∧ m0.val.eval ρ₁₀ ctx snaps = some vv ∧
      (snaps 0).read m0.width va = vv)
    (hent : checkEntails srcEnv1 srcDef1 tgtEnv1 allFacts smem memEq0 tgtInv = true) :
    tgtInv.Holds ρ₁ ρ₂ mem ctx := by
  unfold checkEntails at hent
  simp only [Bool.and_eq_true, List.all_eq_true] at hent
  obtain ⟨⟨⟨⟨⟨hmf, hdefChk⟩, htgtChk⟩, hsrcChk⟩, hfactsChk⟩, hmemChk⟩ := hent
  have hmf' := hmf
  simp only [BlockInv.isMemFree, Bool.and_eq_true, List.all_eq_true] at hmf'
  obtain ⟨⟨⟨hmfTgt, hmfSrc⟩, hmfFacts⟩, hmfMem⟩ := hmf'
  refine ⟨hmf, fun x hx => hdef x (hdefChk x hx), ?_, ?_, ?_, ?_⟩
  · intro ⟨y, expr⟩ hmem
    have hck := htgtChk (y, expr) hmem
    obtain ⟨⟨htot, hvars⟩, hmatch⟩ := hck
    cases hg : tgtEnv1.get? y with
    | none => rw [hg] at hmatch; cases hmatch
    | some ty =>
        rw [hg] at hmatch
        obtain ⟨v2, hv2, hty⟩ := htgt y ty hg
        obtain ⟨v1, hv1⟩ := SymExpr.eval_isTotal (snaps := snaps) htot (fun v hv => hdef v (hvars v hv))
        have hsub := SymExpr.eval_subst hsrc hv1
        have heq := exprEquivFactsEx_sound hfacts hmatch hsub hty
        rw [SymExpr.eval_isMemFree (snaps2 := fun _ => emptyMem) (hmfTgt (y, expr) hmem)] at hv1
        exact ⟨v2, hv2, by rw [← heq]; exact hv1⟩
  · intro ⟨x, expr⟩ hmem
    have hck := hsrcChk (x, expr) hmem
    obtain ⟨⟨⟨htot, hxdef⟩, hvars⟩, heqChk⟩ := hck
    have hx_is : ρ₁[x]?.isSome = true := hdef x hxdef
    cases hrx : ρ₁[x]? with
    | none => simp [hrx] at hx_is
    | some vx =>
        obtain ⟨v1, hv1⟩ := SymExpr.eval_isTotal (snaps := snaps) htot (fun v hv => hdef v (hvars v hv))
        have hsub := SymExpr.eval_subst hsrc hv1
        have heq := exprEquivFactsEx_sound hfacts heqChk (hsrc x vx hrx) hsub
        rw [SymExpr.eval_isMemFree (snaps2 := fun _ => emptyMem) (hmfSrc (x, expr) hmem)] at hv1
        exact ⟨vx, rfl, by rw [heq]; exact hv1⟩
  · intro f hf
    have hck := hfactsChk f hf
    obtain ⟨⟨⟨⟨hl_tot, hr_tot⟩, hl_vars⟩, hr_vars⟩, hcf⟩ := hck
    have hmf_f := hmfFacts f hf
    simp only [PFact.isMemFree, Bool.and_eq_true] at hmf_f
    obtain ⟨v1, hl⟩ := SymExpr.eval_isTotal (snaps := snaps) hl_tot (fun v hv => hdef v (hl_vars v hv))
    obtain ⟨v2, hr⟩ := SymExpr.eval_isTotal (snaps := snaps) hr_tot (fun v hv => hdef v (hr_vars v hv))
    have hc : f.cond.holds f.width v1 v2 = f.result := by
      rcases Bool.or_eq_true_iff.mp hcf with hcf | hcf
      · rw [beq_iff_eq] at hcf
        exact condFromFactsEx_sound hfacts hcf (SymExpr.eval_subst hsrc hl) (SymExpr.eval_subst hsrc hr)
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcf
        obtain ⟨⟨⟨hcond, hwidth⟩, hres⟩, hequiv⟩ := hcf
        have hv := exprEquivFactsEx_sound hfacts hequiv (SymExpr.eval_subst hsrc hl) (SymExpr.eval_subst hsrc hr)
        rw [hcond, hwidth, hres, hv]
        simp [Cond.holds]
    rw [SymExpr.eval_isMemFree (snaps2 := fun _ => emptyMem) hmf_f.1] at hl
    rw [SymExpr.eval_isMemFree (snaps2 := fun _ => emptyMem) hmf_f.2] at hr
    exact ⟨v1, v2, hl, hr, hc⟩
  · intro mf hmem
    have hck := hmemChk mf hmem
    obtain ⟨⟨⟨⟨ha_tot, hv_tot⟩, ha_vars⟩, hv_vars⟩, hmemOk⟩ := hck
    have hmf_m := hmfMem mf hmem
    simp only [MemFact.isMemFree, Bool.and_eq_true] at hmf_m
    obtain ⟨va, hva⟩ := SymExpr.eval_isTotal (snaps := snaps) ha_tot (fun v hv => hdef v (ha_vars v hv))
    obtain ⟨vv, hvv⟩ := SymExpr.eval_isTotal (snaps := snaps) hv_tot (fun v hv => hdef v (hv_vars v hv))
    have ha1 : (mf.addr.subst (srcLookup srcEnv1)).norm.eval ρ₁₀ ctx snaps = some va :=
      SymExpr.norm_sound (SymExpr.eval_subst hsrc hva)
    have hv1 : (mf.val.subst (srcLookup srcEnv1)).norm.eval ρ₁₀ ctx snaps = some vv :=
      SymExpr.norm_sound (SymExpr.eval_subst hsrc hvv)
    have hrd : mem.read mf.width va = vv := by
      rw [Bool.or_eq_true] at hmemOk
      rcases hmemOk with hprev | hfromW
      · simp only [Bool.and_eq_true] at hprev
        obtain ⟨hsurv, hor⟩ := hprev
        have hrd_surv := memFactSurvivesEx_read hfacts hsurv ha1 hsmem
        rw [hrd_surv]
        rw [Bool.or_eq_true] at hor
        rcases hor with hany | hldEq
        · rw [List.any_eq_true] at hany
          obtain ⟨m0, hm0, hmc⟩ := hany
          simp only [Bool.and_eq_true, beq_iff_eq] at hmc
          obtain ⟨⟨hwEq, haEq⟩, hvEq⟩ := hmc
          obtain ⟨va0, vv0, hva0, hvv0, hr0⟩ := hmemEq0 m0 hm0
          have hva_eq := exprEquivFacts_sound hfacts haEq hva0 ha1
          have hvv_eq := exprEquivFactsEx_sound hfacts hvEq hvv0 hv1
          rw [← hwEq, ← hva_eq, ← hvv_eq]
          exact hr0
        · rw [beq_iff_eq] at hldEq
          rw [hldEq] at hv1
          simp only [SymExpr.eval, Option.bind_eq_bind, ha1, Option.bind_some] at hv1
          exact loadWord_zero_read hv1
      · exact memFactFromWrites_read hfacts ha1 hv1 hfromW hsmem
    rw [SymExpr.eval_isMemFree (snaps2 := fun _ => emptyMem) hmf_m.1] at hva
    rw [SymExpr.eval_isMemFree (snaps2 := fun _ => emptyMem) hmf_m.2] at hvv
    exact ⟨va, vv, hva, hvv, hrd⟩

private theorem bindParams_mem_some {ρ ρ' : Env} {rs : List VReg} {vals : List Word}
    (hb : bindParams ρ rs vals = some ρ') {x : VReg} (hx : x ∈ rs) :
    ∃ v, ρ'[x]? = some v := by
  induction rs generalizing ρ vals with
  | nil => cases hx
  | cons r rs ih =>
      cases vals with
      | nil => simp [bindParams] at hb
      | cons v vs =>
          simp only [bindParams] at hb
          by_cases hxt : x ∈ rs
          · exact ih hb hxt
          · have hxr : x = r := by
              rcases List.mem_cons.mp hx with rfl | h
              · exact rfl
              · exact absurd h hxt
            subst hxr
            rw [bindParams_not_mem hb x hxt]
            exact ⟨v, by simp⟩

private theorem bindParams_zip_eq {ρ₁ ρ₂ ρ₁' ρ₂' : Env} {rs1 rs2 : List VReg} {vals : List Word}
    (hb1 : bindParams ρ₁ rs1 vals = some ρ₁') (hb2 : bindParams ρ₂ rs2 vals = some ρ₂')
    (hnd1 : noDupVRegs rs1 = true) (hnd2 : noDupVRegs rs2 = true)
    {x y : VReg} (hxy : (x, y) ∈ rs1.zip rs2) :
    ∃ v, ρ₁'[x]? = some v ∧ ρ₂'[y]? = some v := by
  induction rs1 generalizing rs2 ρ₁ ρ₂ vals with
  | nil => simp at hxy
  | cons r1 rs1 ih =>
      cases rs2 with
      | nil => simp at hxy
      | cons r2 rs2 =>
          cases vals with
          | nil => simp [bindParams] at hb1
          | cons v vs =>
              simp only [bindParams] at hb1 hb2
              simp only [noDupVRegs, Bool.and_eq_true, Bool.not_eq_true'] at hnd1 hnd2
              simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hxy
              rcases hxy with ⟨rfl, rfl⟩ | htail
              · have hx1 : x ∉ rs1 := by simpa using hnd1.1
                have hy2 : y ∉ rs2 := by simpa using hnd2.1
                rw [bindParams_not_mem hb1 x hx1, bindParams_not_mem hb2 y hy2]
                exact ⟨v, by simp, by simp⟩
              · exact ih hb1 hb2 hnd1.2 hnd2.2 htail

/-! ## Odd words and call summaries -/

/-- `v` is odd: the fact `tnz v 1` holds of it. -/
def OddWord (v : Word) : Prop := Cond.holds .tnz .w64 v 1 = true

/-- Every value of `vals` at an index of `odd` exists and is odd. -/
def OddAt (odd : List Nat) (vals : List Word) : Prop :=
  ∀ i ∈ odd, ∃ v, vals[i]? = some v ∧ OddWord v

theorem evalArgs_getElem? {ρ : Env} :
    ∀ {as : List Arg} {vals : List Word}, evalArgs ρ as = some vals →
      ∀ {i : Nat} {a : Arg}, as[i]? = some a → ∃ v, vals[i]? = some v ∧ a.eval ρ = some v
  | [], _, _, _, _, ha => by simp at ha
  | _ :: _, _, h, i, a, ha => by
      simp only [IxCC.Lir.evalArgs_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨v, hv, vs, hvs, rfl⟩ := h
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
          subst ha
          exact ⟨v, rfl, hv⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at ha ⊢
          exact evalArgs_getElem? hvs ha

theorem bindParams_mem_val :
    ∀ {ρ ρ' : Env} {ps : List VReg} {vs : List Word}, bindParams ρ ps vs = some ρ' →
      ∀ x ∈ ps, ∃ v ∈ vs, ρ'[x]? = some v
  | _, _, [], [], _, _, hx => by cases hx
  | ρ, _, p :: ps, v :: vs, h, x, hx => by
      simp only [bindParams] at h
      by_cases ht : x ∈ ps
      · obtain ⟨w, hw, hxw⟩ := bindParams_mem_val h x ht
        exact ⟨w, List.mem_cons_of_mem _ hw, hxw⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · rw [bindParams_not_mem h x ht, env_insert_self]
          exact ⟨v, by simp, rfl⟩
        · exact absurd hx' ht
  | _, _, [], _ :: _, h, _, _ | _, _, _ :: _, [], h, _, _ => by cases h

theorem argOddIn_sound {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} {a : Arg} {v : Word}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (hodd : argOddIn st a = true) (ha : a.eval ρ₁ = some v) : OddWord v := by
  unfold argOddIn at hodd
  rw [beq_iff_eq] at hodd
  exact condFromFactsEx_sound h.factsHold hodd
    (SymExpr.norm_sound (argToSym_eval h.srcEnvEval ha)) rfl

theorem summaryArgsOdd_sound {st : SegState} {ρ₁₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : X86.Memory}
    {ctx : Word} {snaps : MemSnaps} {sums : Array (Option CallSummary)} {g : FunId}
    {as : List Arg} {vals : List Word}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (hodd : summaryArgsOdd sums st g as = true) (hev : evalArgs ρ₁ as = some vals) :
    ∃ s, sums[g]? = some (some s) ∧ OddAt s.odd vals := by
  unfold summaryArgsOdd at hodd
  cases hg : sums[g]? with
  | none => rw [hg] at hodd; cases hodd
  | some o =>
      cases o with
      | none => rw [hg] at hodd; cases hodd
      | some s =>
          rw [hg] at hodd
          refine ⟨s, rfl, fun i hi => ?_⟩
          have hc := List.all_eq_true.1 hodd i hi
          cases hai : as[i]? with
          | none => rw [hai] at hc; cases hc
          | some a =>
              rw [hai] at hc
              obtain ⟨v, hv, hav⟩ := evalArgs_getElem? hev hai
              exact ⟨v, hv, argOddIn_sound h hc hav⟩

theorem isOddResultFact_spec {rs : List VReg} {f : PFact} (h : isOddResultFact rs f = true) :
    ∃ x, x ∈ rs ∧ f = oddFact (.reg x) := by
  unfold isOddResultFact at h
  cases hl : f.lhs <;> rw [hl] at h <;>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
  exact ⟨_, by simpa using h.1, h.2⟩

/-- Soundness of `checkAfterCall`: `postInv` holds after the call `.call rs1 g args` of the source
and `.call rs2 g _` of the target return `vals`, provided `vals` are odd whenever `sums`
summarises `g` and the summary's arguments `argVals` of the call are odd. -/
theorem checkAfterCall_sound {st : SegState} {ρ₁₀ ρ₁ ρ₂ ρ₁' ρ₂' : Env}
    {mem₀ mem₁ mem₂ mem' : X86.Memory} {ctx : Word} {snaps : MemSnaps}
    {sums : Array (Option CallSummary)} {g : FunId} {args : List Arg} {argVals : List Word}
    {rs1 rs2 : List VReg} {vals : List Word} {postInv : BlockInv}
    (h : SegInv st ρ₁₀ mem₀ ρ₁ mem₁ ρ₂ mem₂ ctx snaps)
    (hchk : checkAfterCall sums st g args rs1 rs2 postInv = true)
    (hargs : evalArgs ρ₁ args = some argVals)
    (hres : ∀ s, sums[g]? = some (some s) → OddAt s.odd argVals → ∀ v ∈ vals, OddWord v)
    (hb1 : bindParams ρ₁ rs1 vals = some ρ₁')
    (hb2 : bindParams ρ₂ rs2 vals = some ρ₂') :
    postInv.Holds ρ₁' ρ₂' mem' ctx := by
  unfold checkAfterCall at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hnd1⟩, hnd2⟩, hmf⟩, hmemNil⟩, hdefChk⟩, htgtChk⟩, hsrcChk⟩, hfactsChk⟩ := hchk
  have hmf' := hmf
  simp only [BlockInv.isMemFree, Bool.and_eq_true, List.all_eq_true] at hmf'
  obtain ⟨⟨⟨hmfTgt, hmfSrc⟩, hmfFacts⟩, _⟩ := hmf'
  have hdef' : ∀ x, x ∉ rs1 → st.srcDef.contains x = true → ρ₁'[x]?.isSome = true := fun x hnr hd => by
    rw [bindParams_not_mem hb1 x hnr]; exact h.srcDefOk x hd
  refine ⟨hmf, ?_, ?_, ?_, ?_, fun mf hmf => by rw [hmemNil] at hmf; cases hmf⟩
  · intro x hx
    have hc := hdefChk x hx
    rw [Bool.or_eq_true] at hc
    rcases hc with hmem | hsd
    · obtain ⟨v, hv1⟩ := bindParams_mem_some hb1 (by simpa using hmem)
      simp [hv1]
    · by_cases hmem : x ∈ rs1
      · obtain ⟨v, hv1⟩ := bindParams_mem_some hb1 hmem; simp [hv1]
      · exact hdef' x hmem hsd
  · intro ⟨y, expr⟩ hmem
    have hck := htgtChk (y, expr) hmem
    dsimp only at hck
    by_cases hret : ∃ x, expr = .reg x ∧ (x, y) ∈ rs1.zip rs2
    · obtain ⟨x, rfl, hmemPair⟩ := hret
      obtain ⟨v, hv1, hv2⟩ := bindParams_zip_eq hb1 hb2 hnd1 hnd2 hmemPair
      exact ⟨v, hv2, hv1⟩
    · have hck' : ((!rs2.contains y && expr.isTotal &&
          expr.vars.all (fun v => !rs1.contains v && st.srcDef.contains v)) &&
          match st.tgtEnv.get? y with
          | none => false
          | some ty => exprEquivFactsEx st.facts (expr.subst (srcLookup st.srcEnv)) ty) = true := by
        cases expr with
        | reg x =>
            cases hc : (rs1.zip rs2).contains (x, y) with
            | true => exfalso; exact hret ⟨x, rfl, by simpa using hc⟩
            | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at hck; exact hck
        | _ => simp only [Bool.false_eq_true, ↓reduceIte] at hck; exact hck
      simp only [Bool.and_eq_true, List.all_eq_true] at hck'
      obtain ⟨⟨⟨hynr, htot⟩, hvars⟩, hmatch⟩ := hck'
      have hynr' : y ∉ rs2 := by simpa using hynr
      cases hg : st.tgtEnv.get? y with
      | none => rw [hg] at hmatch; cases hmatch
      | some ty =>
          rw [hg] at hmatch
          obtain ⟨v2, hv2, hty⟩ := h.tgtEnvEval y ty hg
          have hvars_def : ∀ v ∈ expr.vars, ρ₁'[v]?.isSome = true := fun v hv => by
            have hc := hvars v hv
            exact hdef' v (by simpa using hc.1) hc.2
          obtain ⟨v1, hv1⟩ := SymExpr.eval_isTotal (snaps := snaps) htot hvars_def
          have hsub : (expr.subst (srcLookup st.srcEnv)).eval ρ₁₀ ctx snaps = some v1 :=
            SymExpr.eval_subst_vars (fun v hv vv hvv => by
              have hc := hvars v hv
              rw [bindParams_not_mem hb1 v (by simpa using hc.1)] at hvv
              exact h.srcEnvEval v vv hvv) hv1
          have heq := exprEquivFactsEx_sound h.factsHold hmatch hsub hty
          rw [SymExpr.eval_isMemFree (snaps2 := fun _ => emptyMem) (hmfTgt (y, expr) hmem)] at hv1
          rw [bindParams_not_mem hb2 y hynr']
          exact ⟨v2, hv2, by rw [← heq]; exact hv1⟩
  · intro ⟨x, expr⟩ hmem
    have hck := hsrcChk (x, expr) hmem
    obtain ⟨⟨⟨⟨hxnr, htot⟩, hxdef⟩, hvars⟩, heqChk⟩ := hck
    have hxnr' : x ∉ rs1 := by simpa using hxnr
    have hx_is : ρ₁[x]?.isSome = true := h.srcDefOk x hxdef
    cases hrx : ρ₁[x]? with
    | none => simp [hrx] at hx_is
    | some vx =>
        have hvars_def : ∀ v ∈ expr.vars, ρ₁'[v]?.isSome = true := fun v hv => by
          have hc := hvars v hv
          exact hdef' v (by simpa using hc.1) hc.2
        obtain ⟨v1, hv1⟩ := SymExpr.eval_isTotal (snaps := snaps) htot hvars_def
        have hsub : (expr.subst (srcLookup st.srcEnv)).eval ρ₁₀ ctx snaps = some v1 :=
          SymExpr.eval_subst_vars (fun v hv vv hvv => by
            have hc := hvars v hv
            rw [bindParams_not_mem hb1 v (by simpa using hc.1)] at hvv
            exact h.srcEnvEval v vv hvv) hv1
        have heq := exprEquivFactsEx_sound h.factsHold heqChk (h.srcEnvEval x vx hrx) hsub
        rw [SymExpr.eval_isMemFree (snaps2 := fun _ => emptyMem) (hmfSrc (x, expr) hmem)] at hv1
        rw [bindParams_not_mem hb1 x hxnr']
        exact ⟨vx, hrx, by rw [heq]; exact hv1⟩
  · intro f hf
    have hck := hfactsChk f hf
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hck
    rcases hck with ⟨⟨⟨hl_tot, hr_tot⟩, hvnr⟩, hcf⟩ | ⟨hisOdd, hsumOdd⟩
    rotate_left
    · obtain ⟨x, hxmem, hfeq⟩ := isOddResultFact_spec hisOdd
      obtain ⟨s, hs, hoddArgs⟩ := summaryArgsOdd_sound h hsumOdd hargs
      obtain ⟨v, hvmem, hxv⟩ := bindParams_mem_val hb1 x hxmem
      subst hfeq
      exact ⟨v, 1, hxv, rfl, hres s hs hoddArgs v hvmem⟩
    rw [beq_iff_eq] at hcf
    have hmf_f := hmfFacts f hf
    simp only [PFact.isMemFree, Bool.and_eq_true] at hmf_f
    obtain ⟨v1, hl⟩ := SymExpr.eval_isTotal (snaps := snaps) hl_tot (fun v hv => by
      have hc := hvnr v (by simp [PFact.vars, hv])
      exact hdef' v (by simpa using hc.1) hc.2)
    obtain ⟨v2, hr⟩ := SymExpr.eval_isTotal (snaps := snaps) hr_tot (fun v hv => by
      have hc := hvnr v (by simp [PFact.vars, hv])
      exact hdef' v (by simpa using hc.1) hc.2)
    have hl' : (f.lhs.subst (srcLookup st.srcEnv)).eval ρ₁₀ ctx snaps = some v1 :=
      SymExpr.eval_subst_vars (fun v hv vv hvv => by
        have hc := hvnr v (by simp [PFact.vars, hv])
        rw [bindParams_not_mem hb1 v (by simpa using hc.1)] at hvv
        exact h.srcEnvEval v vv hvv) hl
    have hr' : (f.rhs.subst (srcLookup st.srcEnv)).eval ρ₁₀ ctx snaps = some v2 :=
      SymExpr.eval_subst_vars (fun v hv vv hvv => by
        have hc := hvnr v (by simp [PFact.vars, hv])
        rw [bindParams_not_mem hb1 v (by simpa using hc.1)] at hvv
        exact h.srcEnvEval v vv hvv) hr
    have hc := condFromFactsEx_sound h.factsHold hcf hl' hr'
    rw [SymExpr.eval_isMemFree (snaps2 := fun _ => emptyMem) hmf_f.1] at hl
    rw [SymExpr.eval_isMemFree (snaps2 := fun _ => emptyMem) hmf_f.2] at hr
    exact ⟨v1, v2, hl, hr, hc⟩

theorem checkEntryInv_sound {params : List VReg} {vals : List Word} {ρ : Env}
    {mem : X86.Memory} {ctx : Word} {inv : BlockInv}
    (hchk : checkEntryInv params inv = true)
    (hbp : bindParams {} params vals = some ρ) :
    inv.Holds ρ ρ mem ctx := by
  unfold checkEntryInv at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hchk
  obtain ⟨⟨⟨⟨⟨hmf, hseq⟩, hfacts⟩, hmemNil⟩, hdef⟩, htgt⟩ := hchk
  refine ⟨hmf, ?_, ?_, ?_, ?_, fun mf hmf => by rw [hmemNil] at hmf; cases hmf⟩
  · intro x hx
    obtain ⟨v, hv, _⟩ := bindParams_mem_eq hbp hbp x (by simpa using hdef x hx)
    simp [hv]
  · intro ⟨y, e⟩ hmem
    have hck := htgt (y, e) hmem
    simp only [beq_iff_eq] at hck
    obtain ⟨rfl, hy⟩ := hck
    obtain ⟨v, hv, _⟩ := bindParams_mem_eq hbp hbp y (by simpa using hy)
    exact ⟨v, hv, hv⟩
  · intro p hp; rw [hseq] at hp; cases hp
  · intro f hf; rw [hfacts] at hf; cases hf

end IxCC.Lir.Opt
