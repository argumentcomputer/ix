module

public import IxCK.ConIx.Verify.NbERedSound1
import all IxCK.Kernel.Verify.NativeTypes
import all IxCK.Kernel.Verify.Level
import all IxCK.Kernel.Verify.NativeCore

@[expose] public section

/-!
# NbE Reduction Soundness — Part 2a (`IxCK.ConIx.Verify.NbERedSound2a`)

Layer 3c-1 of the formal soundness proof for `IxCK.ConIx.NbERed`:
1. Shared `expandLets`-lifted helpers for `Nat` reduction, offset matching,
   depth clamping, lazy `let` head unfolding, recursor/iota heads, and rescue plans.
2. Step lemmas for 4 mutual functions:
   - `step_nbeReduceNat`
   - `step_nbeDefEqCore`
   - `step_nbeDefEq`
   - `step_nbeMajorToCtor`

All mutual-block unfolding uses direct `rfl` `_succ` equations (zero `.eq_1`/`.eq_2`,
zero multi-tuple `let`-patterns inside `mutual`), keeping build `< 3s` and `< 2 GiB` RSS.
-/

namespace Ix.ConIx.Verify

open Ix.Kernel
open Ix.Kernel.Rules
open Ix.Kernel.Verify
open Ix.ConIx

/-! ## Section 1: Shared `expandLets`-Lifted Helpers for Part 2 -/

theorem nat_lt_of_blt_eq_true_nbe {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true (by unfold Nat.blt at h; exact h)

theorem constsResolve_mkAppN_inv {env : Env .anon} :
    ∀ {f : Expr .anon} {xs : List (Expr .anon)},
      (Expr.mkAppN f xs).constsResolve env = true →
      f.constsResolve env = true ∧ ∀ x ∈ xs, x.constsResolve env = true
  | _, [], h => ⟨h, fun _ hx => nomatch hx⟩
  | f, x :: xs, h => by
    obtain ⟨hfa, hrest⟩ := constsResolve_mkAppN_inv (f := .app f x) (xs := xs) h
    simp only [Expr.constsResolve, Bool.and_eq_true] at hfa
    exact ⟨hfa.1, fun y hy => by rcases List.mem_cons.mp hy with rfl | hm; exact hfa.2; exact hrest y hm⟩

theorem looseBVarsBounded_zero_of_bvarBound_zero :
    ∀ {k : Nat} {e : Expr .anon}, e.bvarBound ≤ k → e.looseBVarsBounded k = true
  | k, .bvar i, h => by
    simp only [Expr.bvarBound] at h
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega
  | _, .fvar _ _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | k, .app f a, h => by
    simp only [Expr.bvarBound, Nat.max_le] at h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨looseBVarsBounded_zero_of_bvarBound_zero h.1, looseBVarsBounded_zero_of_bvarBound_zero h.2⟩
  | k, .lam ty b _, h => by
    simp only [Expr.bvarBound, Nat.max_le] at h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨looseBVarsBounded_zero_of_bvarBound_zero h.1,
           looseBVarsBounded_zero_of_bvarBound_zero (by omega)⟩
  | k, .forallE ty b _, h => by
    simp only [Expr.bvarBound, Nat.max_le] at h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨looseBVarsBounded_zero_of_bvarBound_zero h.1,
           looseBVarsBounded_zero_of_bvarBound_zero (by omega)⟩
  | k, .letE ty v b _, h => by
    simp only [Expr.bvarBound, Nat.max_le] at h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨⟨looseBVarsBounded_zero_of_bvarBound_zero h.1.1,
            looseBVarsBounded_zero_of_bvarBound_zero h.1.2⟩,
           looseBVarsBounded_zero_of_bvarBound_zero (by omega)⟩
  | k, .proj _ _ sub, h => by
    simp only [Expr.bvarBound] at h
    simp only [Expr.looseBVarsBounded]
    exact looseBVarsBounded_zero_of_bvarBound_zero h

theorem bvarBound_le_of_looseBVarsBounded :
    ∀ {k : Nat} {e : Expr .anon}, e.looseBVarsBounded k = true → e.bvarBound ≤ k
  | k, .bvar i, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.bvarBound]; omega
  | _, .fvar _ _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => Nat.zero_le _
  | k, .app f a, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.bvarBound, Nat.max_le]
    exact ⟨bvarBound_le_of_looseBVarsBounded h.1, bvarBound_le_of_looseBVarsBounded h.2⟩
  | k, .lam ty b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have hb := bvarBound_le_of_looseBVarsBounded h.2
    simp only [Expr.bvarBound, Nat.max_le]
    exact ⟨bvarBound_le_of_looseBVarsBounded h.1, by omega⟩
  | k, .forallE ty b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have hb := bvarBound_le_of_looseBVarsBounded h.2
    simp only [Expr.bvarBound, Nat.max_le]
    exact ⟨bvarBound_le_of_looseBVarsBounded h.1, by omega⟩
  | k, .letE ty v b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have hb := bvarBound_le_of_looseBVarsBounded h.2
    simp only [Expr.bvarBound, Nat.max_le]
    exact ⟨⟨bvarBound_le_of_looseBVarsBounded h.1.1, bvarBound_le_of_looseBVarsBounded h.1.2⟩, by omega⟩
  | k, .proj _ _ sub, h => by
    simp only [Expr.looseBVarsBounded] at h
    simp only [Expr.bvarBound]; exact bvarBound_le_of_looseBVarsBounded h

theorem expandLets_looseBVarsBounded_zero {env : Env .anon} {lps : List LevelParam}
    {lts : NbELetStore} (hli : NbELetInv env lps lts) {e : HExpr .anon}
    (he : NbEExprOk env lts e) (hlb : HExpr.looseBVarsBounded 0 e = true) :
    (expandLets lts e.toExpr).looseBVarsBounded 0 = true := by
  have hb0 : e.toExpr.bvarBound = 0 :=
    Nat.le_zero.mp (bvarBound_le_of_looseBVarsBounded (he.1.looseBVarsBounded_eq 0 ▸ hlb))
  have hexp0 := expandLets_bvarBound_zero hli he.2.1 hb0
  exact looseBVarsBounded_zero_of_bvarBound_zero (Nat.le_of_eq hexp0)

theorem clampDepth_lt_spec_nbe {lts : NbELetStore} {d : Nat} (hdLe : d ≤ nbeLetFVarBase)
    {e : HExpr .anon} (he : e.Wf) (hws : (expandLets lts e.toExpr).wscopedB d = true)
    (hlt : Nat.blt (HExpr.clampDepth d e) d = true) :
    let k := HExpr.clampDepth d e
    k < d ∧ k ≤ nbeLetFVarBase ∧ k = fvarBoundDeep e.toExpr ∧
    hHasNoLetFVar e = true ∧ expandLets lts e.toExpr = e.toExpr ∧
    (expandLets lts e.toExpr).wscopedB k = true := by
  have hlt' : HExpr.clampDepth d e < d := nat_lt_of_blt_eq_true_nbe hlt
  have hd0 : Nat.beq d 0 = false := by
    cases hb : Nat.beq d 0 with
    | false => rfl
    | true =>
      have hdZero := Nat.eq_of_beq_eq_true hb
      rw [hdZero] at hlt'; exact absurd hlt' (Nat.not_lt_zero _)
  have hkEq : HExpr.clampDepth d e = fvarBoundDeep e.toExpr := by
    unfold HExpr.clampDepth at hlt' ⊢
    simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hlt' ⊢
    by_cases h : Nat.blt (HExpr.fvarBound e) d = true
    · rw [ite_eq_left h]; exact he.fvarBound_eq
    · rw [ite_eq_right h] at hlt'; exact absurd hlt' (Nat.lt_irrefl d)
  have hno : hHasNoLetFVar e = true := by
    unfold hHasNoLetFVar
    rw [he.fvarBound_eq, ← hkEq]
    exact Nat.ble_eq_true_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le hlt' hdLe))
  have hexp := expandLets_of_hHasNoLetFVar lts he hno
  have hwsK : (expandLets lts e.toExpr).wscopedB (HExpr.clampDepth d e) = true := by
    rw [hexp]; rw [hexp] at hws
    exact wscopedB_of_fvarBoundDeep_le hws (by rw [hkEq]; exact Nat.le_refl _)
  exact ⟨hlt', Nat.le_of_lt (Nat.lt_of_lt_of_le hlt' hdLe), hkEq, hno, hexp, hwsK⟩

theorem clampDepthPair_lt_spec_nbe {lts : NbELetStore} {d : Nat} (hdLe : d ≤ nbeLetFVarBase)
    {a b : HExpr .anon} (ha : a.Wf) (hb : b.Wf)
    (hwsA : (expandLets lts a.toExpr).wscopedB d = true)
    (hwsB : (expandLets lts b.toExpr).wscopedB d = true)
    (hlt : Nat.blt (HExpr.clampDepthPair d a b) d = true) :
    let k := HExpr.clampDepthPair d a b
    k < d ∧ k ≤ nbeLetFVarBase ∧
    k = max (fvarBoundDeep a.toExpr) (fvarBoundDeep b.toExpr) ∧
    hHasNoLetFVar a = true ∧ hHasNoLetFVar b = true ∧
    expandLets lts a.toExpr = a.toExpr ∧ expandLets lts b.toExpr = b.toExpr ∧
    (expandLets lts a.toExpr).wscopedB k = true ∧
    (expandLets lts b.toExpr).wscopedB k = true := by
  have hlt' : HExpr.clampDepthPair d a b < d := nat_lt_of_blt_eq_true_nbe hlt
  have hd0 : Nat.beq d 0 = false := by
    cases hb0 : Nat.beq d 0 with
    | false => rfl
    | true =>
      have hdZero := Nat.eq_of_beq_eq_true hb0
      rw [hdZero] at hlt'; exact absurd hlt' (Nat.not_lt_zero _)
  have hkEq : HExpr.clampDepthPair d a b = max (fvarBoundDeep a.toExpr) (fvarBoundDeep b.toExpr) := by
    unfold HExpr.clampDepthPair at hlt' ⊢
    simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hlt' ⊢
    by_cases h : Nat.blt (natMaxFO (HExpr.fvarBound a) (HExpr.fvarBound b)) d = true
    · rw [ite_eq_left h, natMaxFO_eq, ha.fvarBound_eq, hb.fvarBound_eq]
    · rw [ite_eq_right h] at hlt'; exact absurd hlt' (Nat.lt_irrefl d)
  have hnoA : hHasNoLetFVar a = true := by
    unfold hHasNoLetFVar; rw [ha.fvarBound_eq]
    have : fvarBoundDeep a.toExpr < nbeLetFVarBase :=
      Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (hkEq ▸ Nat.lt_of_lt_of_le hlt' hdLe)
    exact Nat.ble_eq_true_of_le (Nat.le_of_lt this)
  have hnoB : hHasNoLetFVar b = true := by
    unfold hHasNoLetFVar; rw [hb.fvarBound_eq]
    have : fvarBoundDeep b.toExpr < nbeLetFVarBase :=
      Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (hkEq ▸ Nat.lt_of_lt_of_le hlt' hdLe)
    exact Nat.ble_eq_true_of_le (Nat.le_of_lt this)
  have hexpA := expandLets_of_hHasNoLetFVar lts ha hnoA
  have hexpB := expandLets_of_hHasNoLetFVar lts hb hnoB
  have hwsAK : (expandLets lts a.toExpr).wscopedB (HExpr.clampDepthPair d a b) = true := by
    rw [hexpA]; rw [hexpA] at hwsA
    exact wscopedB_of_fvarBoundDeep_le hwsA (by rw [hkEq]; exact Nat.le_max_left _ _)
  have hwsBK : (expandLets lts b.toExpr).wscopedB (HExpr.clampDepthPair d a b) = true := by
    rw [hexpB]; rw [hexpB] at hwsB
    exact wscopedB_of_fvarBoundDeep_le hwsB (by rw [hkEq]; exact Nat.le_max_right _ _)
  exact ⟨hlt', Nat.le_of_lt (Nat.lt_of_lt_of_le hlt' hdLe), hkEq, hnoA, hnoB, hexpA, hexpB, hwsAK, hwsBK⟩

theorem nbeApplyLetHead_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState} {d : Nat}
    (hinv : NbEWorkerInv ctxF envAt lps st) {e : HExpr .anon} {lh : NbELetHead}
    (he : NbEExprOk (envAt st.taskLimit) st.lets e)
    (hwsE : (expandLets st.lets e.toExpr).wscopedB d = true)
    (hlh : nbeLetHead? st.lets e = some lh) :
    let r := nbeApplyHeadVal lh.val e st
    NbEExprOk (envAt st.taskLimit) st.lets r.val ∧
    (expandLets st.lets r.val.toExpr).wscopedB d = true ∧
    Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets r.val.toExpr) ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbERedStep st r.st := by
  obtain ⟨_, hvWf, hvBel, hfnExp, heMk⟩ := (nbeLetHead?_spec hinv.letsInv.wf he.1 he.2.1).1 lh hlh
  have hvCr : (expandLets st.lets lh.val.toExpr).constsResolve (envAt st.taskLimit) = true :=
    (constsResolve_mkAppN_inv (heMk ▸ he.2.2)).1
  have hvWs : (expandLets st.lets lh.val.toExpr).wscopedB d = true :=
    (wscopedB_mkAppN_inv (heMk ▸ hwsE)).1
  have hheadRed : Red (envAt st.taskLimit) d
      (expandLets st.lets (hGetAppFn e).toExpr) (expandLets st.lets lh.val.toExpr) := by
    rw [hfnExp]; exact .refl
  exact nbeApplyHeadVal_spec hinv ⟨hvWf, hvBel, hvCr⟩ he hvWs hwsE hheadRed

theorem nbeRawNatLit?_eq (lts : NbELetStore) {e : HExpr .anon} {n : Nat}
    (h : hRawNatLit? e = some n) :
    rawNatLit? (expandLets lts e.toExpr) = some n := by
  cases e with
  | lit _ _ l =>
    cases l with
    | natVal m =>
      dsimp only [hRawNatLit?] at h; obtain rfl := Option.some.inj h
      rw [HExpr.toExpr, expandLets_lit]; rfl
    | strVal _ => exact nomatch h
  | const hh mm c us =>
    cases us with
    | nil =>
      rw [HExpr.toExpr, expandLets_const]
      have h0 := hRawNatLit?_eq (e := HExpr.const hh mm c [])
      rw [HExpr.toExpr] at h0
      rw [← h0]; exact h
    | cons _ _ => exact nomatch h
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ => exact nomatch h

theorem nbeClassifyNatRed_spec {env : Env .anon} {lts : NbELetStore} {d : Nat}
    {e : HExpr .anon} (he : NbEExprOk env lts e)
    (hws : (expandLets lts e.toExpr).wscopedB d = true) :
    match hClassifyNatRed e with
    | .none => True
    | .succ b =>
      NbEExprOk env lts b ∧ (expandLets lts b.toExpr).wscopedB d = true ∧
      expandLets lts e.toExpr = .app (.const natSuccName []) (expandLets lts b.toExpr)
    | .pred b =>
      NbEExprOk env lts b ∧ (expandLets lts b.toExpr).wscopedB d = true ∧
      (env.find? natPredName).isSome = true ∧
      expandLets lts e.toExpr = .app (.const natPredName []) (expandLets lts b.toExpr)
    | .bin c a b =>
      NbEExprOk env lts a ∧ NbEExprOk env lts b ∧
      (expandLets lts a.toExpr).wscopedB d = true ∧ (expandLets lts b.toExpr).wscopedB d = true ∧
      (env.find? c).isSome = true ∧ c ∈ natBinOpNames ∧
      expandLets lts e.toExpr = .app (.app (.const c []) (expandLets lts a.toExpr)) (expandLets lts b.toExpr) := by
  have hcl := hClassifyNatRed_spec he.1
  cases hc : hClassifyNatRed e with
  | none => trivial
  | succ b =>
    rw [hc] at hcl; obtain ⟨hbW, heEq⟩ := hcl
    have hexp : expandLets lts e.toExpr = .app (.const natSuccName []) (expandLets lts b.toExpr) := by
      rw [heEq, expandLets_app, expandLets_const]
    have hbel : b.toExpr.letsBelow lts.count.toNat := by
      have h0 := he.2.1; rw [heEq] at h0; exact h0.2
    have hcr : (expandLets lts b.toExpr).constsResolve env = true := by
      have h0 := he.2.2; rw [hexp, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.2
    have hwb : (expandLets lts b.toExpr).wscopedB d = true := by
      rw [hexp, Expr.wscopedB, Bool.and_eq_true] at hws; exact hws.2
    exact ⟨⟨hbW, hbel, hcr⟩, hwb, hexp⟩
  | pred b =>
    rw [hc] at hcl; obtain ⟨hbW, heEq⟩ := hcl
    have hexp : expandLets lts e.toExpr = .app (.const natPredName []) (expandLets lts b.toExpr) := by
      rw [heEq, expandLets_app, expandLets_const]
    have hbel : b.toExpr.letsBelow lts.count.toNat := by
      have h0 := he.2.1; rw [heEq] at h0; exact h0.2
    have hcr0 := he.2.2; rw [hexp, Expr.constsResolve, Expr.constsResolve, Bool.and_eq_true] at hcr0
    have hwb : (expandLets lts b.toExpr).wscopedB d = true := by
      rw [hexp, Expr.wscopedB, Bool.and_eq_true] at hws; exact hws.2
    exact ⟨⟨hbW, hbel, hcr0.2⟩, hwb, hcr0.1, hexp⟩
  | bin c a b =>
    rw [hc] at hcl; obtain ⟨haW, hbW, hmem, heEq⟩ := hcl
    have hexp : expandLets lts e.toExpr = .app (.app (.const c []) (expandLets lts a.toExpr)) (expandLets lts b.toExpr) := by
      rw [heEq, expandLets_app, expandLets_app, expandLets_const]
    have hbel0 := he.2.1; rw [heEq] at hbel0
    have hcr0 := he.2.2
    rw [hexp, Expr.constsResolve, Expr.constsResolve, Expr.constsResolve, Bool.and_eq_true, Bool.and_eq_true] at hcr0
    rw [hexp, Expr.wscopedB, Expr.wscopedB, Bool.and_eq_true, Bool.and_eq_true] at hws
    exact ⟨⟨haW, hbel0.1.2, hcr0.1.2⟩, ⟨hbW, hbel0.2, hcr0.2⟩, hws.1.2, hws.2, hcr0.1.1, hmem, hexp⟩

theorem hNatOffsetView_wscopedB {d : Nat} :
    ∀ {e : HExpr .anon}, e.toExpr.wscopedB d = true →
      match hNatOffsetView e with
      | .none => True
      | .hit base _ _ => base.toExpr.wscopedB d = true
  | .lit _ _ (.natVal _), _ => by simp [hNatOffsetView, HExpr.toExpr_mkLit, Expr.wscopedB]
  | .app _ _ (.const _ _ c us) arg, hws => by
    unfold hNatOffsetView
    by_cases hs : keyEqFO c natSuccName = true
    · rw [ite_eq_left hs]
      simp only [HExpr.toExpr, Expr.wscopedB, Bool.and_eq_true] at hws
      have ih := hNatOffsetView_wscopedB (e := arg) hws.2
      cases hv : hNatOffsetView arg with
      | hit b k ua => rw [hv] at ih; exact ih
      | none => exact hws.2
    · rw [ite_eq_right hs]; trivial
  | .app _ _ (.app _ _ (.const _ _ c us) x) (.lit _ _ (.natVal m)), hws => by
    unfold hNatOffsetView
    by_cases ha : keyEqFO c natAddName = true
    · rw [ite_eq_left ha]
      simp only [HExpr.toExpr, Expr.wscopedB, Bool.and_eq_true] at hws
      have ih := hNatOffsetView_wscopedB (e := x) hws.1.2
      cases hv : hNatOffsetView x with
      | hit b k ua => rw [hv] at ih; exact ih
      | none => exact hws.1.2
    · rw [ite_eq_right ha]; trivial
  | .bvar _ _ _, _ | .fvar _ _ _ _, _ | .sort _ _ _, _ | .const _ _ _ _, _
  | .lam _ _ _ _ _, _ | .forallE _ _ _ _ _, _ | .letE _ _ _ _ _ _, _
  | .lit _ _ (.strVal _), _ | .proj _ _ _ _ _, _ => trivial
  | .app _ _ (.bvar _ _ _) _, _ | .app _ _ (.fvar _ _ _ _) _, _
  | .app _ _ (.sort _ _ _) _, _ | .app _ _ (.lam _ _ _ _ _) _, _
  | .app _ _ (.forallE _ _ _ _ _) _, _ | .app _ _ (.letE _ _ _ _ _ _) _, _
  | .app _ _ (.lit _ _ _) _, _ | .app _ _ (.proj _ _ _ _ _) _, _ => trivial
  | .app _ _ (.app _ _ (.bvar _ _ _) _) _, _ | .app _ _ (.app _ _ (.fvar _ _ _ _) _) _, _
  | .app _ _ (.app _ _ (.sort _ _ _) _) _, _ | .app _ _ (.app _ _ (.app _ _ _ _) _) _, _
  | .app _ _ (.app _ _ (.lam _ _ _ _ _) _) _, _ | .app _ _ (.app _ _ (.forallE _ _ _ _ _) _) _, _
  | .app _ _ (.app _ _ (.letE _ _ _ _ _ _) _) _, _ | .app _ _ (.app _ _ (.lit _ _ _) _) _, _
  | .app _ _ (.app _ _ (.proj _ _ _ _ _) _) _, _ => trivial
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.bvar _ _ _), _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.fvar _ _ _ _), _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.sort _ _ _), _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.const _ _ _ _), _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.app _ _ _ _), _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.lam _ _ _ _ _), _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.forallE _ _ _ _ _), _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.letE _ _ _ _ _ _), _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.lit _ _ (.strVal _)), _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.proj _ _ _ _ _), _ => trivial

theorem hNatOffsetView_noLet :
    ∀ {e : HExpr .anon}, e.Wf → hHasNoLetFVar e = true →
      match hNatOffsetView e with
      | .none => True
      | .hit base _ _ => hHasNoLetFVar base = true
  | .lit _ _ (.natVal _), _, _ => by
    unfold hNatOffsetView; dsimp only; unfold hHasNoLetFVar
    rw [(HExpr.Wf.lit (.natVal 0)).fvarBound_eq, HExpr.toExpr_mkLit]
    simp only [fvarBoundDeep]; decide
  | .app _ _ (.const _ _ c us) arg, he, hno => by
    unfold hNatOffsetView
    by_cases hs : keyEqFO c natSuccName = true
    · rw [ite_eq_left hs]
      have haW := he.inv_app.2
      have hnoA : hHasNoLetFVar arg = true := by
        unfold hHasNoLetFVar at hno ⊢
        rw [he.fvarBound_eq, HExpr.toExpr, fvarBoundDeep] at hno
        rw [haW.fvarBound_eq]
        have hle := Nat.le_of_ble_eq_true hno
        exact Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_max_right _ _) hle)
      have ih := hNatOffsetView_noLet haW hnoA
      cases hv : hNatOffsetView arg with
      | hit b k ua => rw [hv] at ih; exact ih
      | none => exact hnoA
    · rw [ite_eq_right hs]; trivial
  | .app _ _ (.app _ _ (.const _ _ c us) x) (.lit _ _ (.natVal m)), he, hno => by
    unfold hNatOffsetView
    by_cases ha : keyEqFO c natAddName = true
    · rw [ite_eq_left ha]
      have hxW := he.inv_app.1.inv_app.2
      have hnoX : hHasNoLetFVar x = true := by
        unfold hHasNoLetFVar at hno ⊢
        rw [he.fvarBound_eq, HExpr.toExpr, HExpr.toExpr, fvarBoundDeep, fvarBoundDeep] at hno
        rw [hxW.fvarBound_eq]
        have hle := Nat.le_of_ble_eq_true hno
        exact Nat.ble_eq_true_of_le
          (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hle)
      have ih := hNatOffsetView_noLet hxW hnoX
      cases hv : hNatOffsetView x with
      | hit b k ua => rw [hv] at ih; exact ih
      | none => exact hnoX
    · rw [ite_eq_right ha]; trivial
  | .bvar _ _ _, _, _ | .fvar _ _ _ _, _, _ | .sort _ _ _, _, _ | .const _ _ _ _, _, _
  | .lam _ _ _ _ _, _, _ | .forallE _ _ _ _ _, _, _ | .letE _ _ _ _ _ _, _, _
  | .lit _ _ (.strVal _), _, _ | .proj _ _ _ _ _, _, _ => trivial
  | .app _ _ (.bvar _ _ _) _, _, _ | .app _ _ (.fvar _ _ _ _) _, _, _
  | .app _ _ (.sort _ _ _) _, _, _ | .app _ _ (.lam _ _ _ _ _) _, _, _
  | .app _ _ (.forallE _ _ _ _ _) _, _, _ | .app _ _ (.letE _ _ _ _ _ _) _, _, _
  | .app _ _ (.lit _ _ _) _, _, _ | .app _ _ (.proj _ _ _ _ _) _, _, _ => trivial
  | .app _ _ (.app _ _ (.bvar _ _ _) _) _, _, _ | .app _ _ (.app _ _ (.fvar _ _ _ _) _) _, _, _
  | .app _ _ (.app _ _ (.sort _ _ _) _) _, _, _ | .app _ _ (.app _ _ (.app _ _ _ _) _) _, _, _
  | .app _ _ (.app _ _ (.lam _ _ _ _ _) _) _, _, _ | .app _ _ (.app _ _ (.forallE _ _ _ _ _) _) _, _, _
  | .app _ _ (.app _ _ (.letE _ _ _ _ _ _) _) _, _, _ | .app _ _ (.app _ _ (.lit _ _ _) _) _, _, _
  | .app _ _ (.app _ _ (.proj _ _ _ _ _) _) _, _, _ => trivial
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.bvar _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.fvar _ _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.sort _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.const _ _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.app _ _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.lam _ _ _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.forallE _ _ _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.letE _ _ _ _ _ _), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.lit _ _ (.strVal _)), _, _
  | .app _ _ (.app _ _ (.const _ _ _ _) _) (.proj _ _ _ _ _), _, _ => trivial

theorem nbeMatchNatOffsetPair_spec {env : Env .anon} {ctx : FinalHEnv .anon} {lts : NbELetStore}
    {d : Nat} (hfa : FinalHEnvAgree env ctx) {a b : HExpr .anon}
    (ha : NbEExprOk env lts a) (hb : NbEExprOk env lts b)
    (hwsA : (expandLets lts a.toExpr).wscopedB d = true)
    (hwsB : (expandLets lts b.toExpr).wscopedB d = true)
    (hnoA : hHasNoLetFVar a = true) (hnoB : hHasNoLetFVar b = true) :
    match hMatchNatOffsetPair a b with
    | .none => True
    | .eq ba bb needsAdd =>
      ctx.hasNat = true → (!needsAdd || hNatAddTyOk ctx) = true →
      NbEExprOk env lts ba ∧ NbEExprOk env lts bb ∧
      (expandLets lts ba.toExpr).wscopedB d = true ∧ (expandLets lts bb.toExpr).wscopedB d = true ∧
      (DefEq env d (expandLets lts ba.toExpr) (expandLets lts bb.toExpr) →
       DefEq env d (expandLets lts a.toExpr) (expandLets lts b.toExpr))
    | .zeroL ba =>
      ctx.hasNat = true → hNatAddTyOk ctx = true →
      NbEExprOk env lts ba ∧ (expandLets lts ba.toExpr).wscopedB d = true ∧
      Red env d (expandLets lts a.toExpr) (expandLets lts ba.toExpr)
    | .zeroR bb =>
      ctx.hasNat = true → hNatAddTyOk ctx = true →
      NbEExprOk env lts bb ∧ (expandLets lts bb.toExpr).wscopedB d = true ∧
      Red env d (expandLets lts b.toExpr) (expandLets lts bb.toExpr) := by
  have hexpA := expandLets_of_hHasNoLetFVar lts ha.1 hnoA
  have hexpB := expandLets_of_hHasNoLetFVar lts hb.1 hnoB
  have hsp := hMatchNatOffsetPair_spec hfa (d := d) ha.1 hb.1 (hexpA ▸ ha.2.2) (hexpB ▸ hb.2.2)
  have hwa0 := hNatOffsetView_wscopedB (hexpA ▸ hwsA)
  have hwb0 := hNatOffsetView_wscopedB (hexpB ▸ hwsB)
  have hna0 := hNatOffsetView_noLet ha.1 hnoA
  have hnb0 := hNatOffsetView_noLet hb.1 hnoB
  unfold hMatchNatOffsetPair at hsp ⊢
  cases hva : hNatOffsetView a with
  | hit ba ka uaa =>
    rw [hva] at hsp hwa0 hna0; dsimp only at hsp ⊢
    cases hvb : hNatOffsetView b with
    | hit bb kb uab =>
      rw [hvb] at hsp hwb0 hnb0; dsimp only at hsp ⊢
      by_cases hkeq : Nat.beq ka kb = true
      · rw [ite_eq_left hkeq] at hsp ⊢
        intro hnat hadd
        obtain ⟨hbaW, hbbW, hbaC, hbbC, hlift⟩ := hsp hnat hadd
        have hbaE := expandLets_of_hHasNoLetFVar lts hbaW hna0
        have hbbE := expandLets_of_hHasNoLetFVar lts hbbW hnb0
        exact ⟨NbEExprOk.of_noLet hbaW hna0 hbaC, NbEExprOk.of_noLet hbbW hnb0 hbbC,
               hbaE.symm ▸ hwa0, hbbE.symm ▸ hwb0, fun hde => by
                 rw [hexpA, hexpB]; rw [hbaE, hbbE] at hde; exact hlift hde⟩
      · rw [ite_eq_right hkeq] at hsp ⊢
        by_cases hza : (Nat.beq ka 0 && uaa) = true
        · rw [ite_eq_left hza] at hsp ⊢
          intro hnat hadd
          obtain ⟨hbaW, hbaC, hred⟩ := hsp hnat hadd
          have hbaE := expandLets_of_hHasNoLetFVar lts hbaW hna0
          exact ⟨NbEExprOk.of_noLet hbaW hna0 hbaC, hbaE.symm ▸ hwa0, by rw [hexpA, hbaE]; exact hred⟩
        · rw [ite_eq_right hza] at hsp ⊢
          by_cases hzb : (Nat.beq kb 0 && uab) = true
          · rw [ite_eq_left hzb] at hsp ⊢
            intro hnat hadd
            obtain ⟨hbbW, hbbC, hred⟩ := hsp hnat hadd
            have hbbE := expandLets_of_hHasNoLetFVar lts hbbW hnb0
            exact ⟨NbEExprOk.of_noLet hbbW hnb0 hbbC, hbbE.symm ▸ hwb0, by rw [hexpB, hbbE]; exact hred⟩
          · rw [ite_eq_right hzb]; trivial
    | none =>
      rw [hvb] at hsp; dsimp only at hsp ⊢
      by_cases hza : (Nat.beq ka 0 && uaa) = true
      · rw [ite_eq_left hza] at hsp ⊢
        intro hnat hadd
        obtain ⟨hbaW, hbaC, hred⟩ := hsp hnat hadd
        have hbaE := expandLets_of_hHasNoLetFVar lts hbaW hna0
        exact ⟨NbEExprOk.of_noLet hbaW hna0 hbaC, hbaE.symm ▸ hwa0, by rw [hexpA, hbaE]; exact hred⟩
      · rw [ite_eq_right hza]; trivial
  | none =>
    rw [hva] at hsp; dsimp only at hsp ⊢
    cases hvb : hNatOffsetView b with
    | hit bb kb uab =>
      rw [hvb] at hsp hwb0 hnb0; dsimp only at hsp ⊢
      by_cases hzb : (Nat.beq kb 0 && uab) = true
      · rw [ite_eq_left hzb] at hsp ⊢
        intro hnat hadd
        obtain ⟨hbbW, hbbC, hred⟩ := hsp hnat hadd
        have hbbE := expandLets_of_hHasNoLetFVar lts hbbW hnb0
        exact ⟨NbEExprOk.of_noLet hbbW hnb0 hbbC, hbbE.symm ▸ hwb0, by rw [hexpB, hbbE]; exact hred⟩
      · rw [ite_eq_right hzb]; trivial
    | none => trivial

theorem nbeNatAddSuccStep_sound {env : Env .anon} {ctx : FinalHEnv .anon} {lts : NbELetStore} {d : Nat}
    (hfa : FinalHEnvAgree env ctx) {e out : HExpr .anon}
    (he : NbEExprOk env lts e) (hws : (expandLets lts e.toExpr).wscopedB d = true)
    (h : hNatAddSuccStep ctx e = some out) :
    NbEExprOk env lts out ∧ (expandLets lts out.toExpr).wscopedB d = true ∧
    Red env d (expandLets lts e.toExpr) (expandLets lts out.toExpr) := by
  unfold hNatAddSuccStep at h
  cases e with
  | app _ _ f a =>
    cases f with
    | app _ _ c0 b =>
      cases c0 with
      | const _ _ c us =>
        cases a with
        | lit _ _ l =>
          cases l with
          | natVal m =>
            cases m with
            | zero => exact nomatch h
            | succ k =>
              dsimp only [hMatchNatAddSucc] at h
              by_cases hc : keyEqFO c natAddName = true
              · rw [ite_eq_left hc] at h; dsimp only at h
                have hceq : c = natAddName := keyEqFO_sound hc; subst hceq
                by_cases hcond : (ctx.hasNat && hNatAddTyOk ctx) = true
                · rw [ite_eq_left hcond] at h
                  obtain rfl := Option.some.inj h
                  simp only [Bool.and_eq_true] at hcond
                  have hns : natLitSupported env = true := hfa.caps.1 ▸ hcond.1
                  have hbOk := he.inv_app.1.inv_app.2
                  have hcr0 := he.2.2
                  simp only [HExpr.toExpr, expandLets_app, expandLets_const, expandLets_lit,
                    Expr.constsResolve, Bool.and_eq_true] at hcr0
                  simp only [HExpr.toExpr, expandLets_app, expandLets_const, expandLets_lit,
                    Expr.wscopedB, Bool.and_eq_true] at hws
                  have haddOk := hNatAddTyOk_sound hfa hcr0.1.1 hcond.2
                  obtain ⟨hlW, hlE⟩ := hNatAddLit_spec hbOk.1 k
                  have hlExp : expandLets lts (hNatAddLit b k).toExpr =
                      natAddLit (expandLets lts b.toExpr) k := by
                    rw [hlE]; unfold natAddLit
                    by_cases hk : k = 0
                    · rw [ite_eq_left hk, ite_eq_left hk]
                    · rw [ite_eq_right hk, ite_eq_right hk, expandLets_app, expandLets_app,
                          expandLets_const, expandLets_lit]
                  have hlBel : (hNatAddLit b k).toExpr.letsBelow lts.count.toNat := by
                    rw [hlE]; unfold natAddLit
                    by_cases hk : k = 0
                    · rw [ite_eq_left hk]; exact hbOk.2.1
                    · rw [ite_eq_right hk]; exact ⟨⟨trivial, hbOk.2.1⟩, trivial⟩
                  have hsuccCr : (env.find? natSuccName).isSome = true := by
                    have := constsResolve_natLitToConstructor hns 1
                    simpa [natLitToConstructor, Expr.constsResolve] using (Bool.and_eq_true .. |>.mp this).1
                  have hlCr : (expandLets lts (hNatAddLit b k).toExpr).constsResolve env = true := by
                    rw [hlExp]; unfold natAddLit
                    by_cases hk : k = 0
                    · rw [ite_eq_left hk]; exact hcr0.1.2
                    · rw [ite_eq_right hk]; simp only [Expr.constsResolve, Bool.and_eq_true]
                      exact ⟨⟨hcr0.1.1, hcr0.1.2⟩, hcr0.2⟩
                  have hlWs : (expandLets lts (hNatAddLit b k).toExpr).wscopedB d = true := by
                    rw [hlExp]; unfold natAddLit
                    by_cases hk : k = 0
                    · rw [ite_eq_left hk]; exact hws.1.2
                    · rw [ite_eq_right hk]; simp only [Expr.wscopedB, Bool.and_eq_true]
                      exact ⟨⟨trivial, hws.1.2⟩, trivial⟩
                  refine ⟨⟨.app (.const _ _) hlW, ?_, ?_⟩, ?_, ?_⟩
                  · rw [HExpr.toExpr_mkApp, HExpr.toExpr_mkConst]; exact ⟨trivial, hlBel⟩
                  · rw [HExpr.toExpr_mkApp, HExpr.toExpr_mkConst, expandLets_app, expandLets_const,
                        Expr.constsResolve, Bool.and_eq_true]
                    exact ⟨hsuccCr, hlCr⟩
                  · rw [HExpr.toExpr_mkApp, HExpr.toExpr_mkConst, expandLets_app, expandLets_const,
                        Expr.wscopedB, Bool.and_eq_true]
                    exact ⟨by simp only [Expr.wscopedB], hlWs⟩
                  · simp only [HExpr.toExpr, HExpr.toExpr_mkApp, HExpr.toExpr_mkConst,
                      expandLets_app, expandLets_const, expandLets_lit, hlExp]
                    exact .natAddSucc hns haddOk
                · rw [ite_eq_right hcond] at h; exact nomatch h
              · rw [ite_eq_right hc] at h; exact nomatch h
          | strVal _ => exact nomatch h
        | _ => exact nomatch h
      | _ => exact nomatch h
    | _ => exact nomatch h
  | _ => exact nomatch h

theorem nbeLitToCtorIfNat_spec {env : Env .anon} {ctx : FinalHEnv .anon} {lts : NbELetStore} {d : Nat}
    (hfa : FinalHEnvAgree env ctx) {e : HExpr .anon}
    (he : NbEExprOk env lts e) (hws : (expandLets lts e.toExpr).wscopedB d = true) :
    NbEExprOk env lts (hLitToCtorIfNat ctx e) ∧
    (expandLets lts (hLitToCtorIfNat ctx e).toExpr).wscopedB d = true ∧
    Red env d (expandLets lts e.toExpr) (expandLets lts (hLitToCtorIfNat ctx e).toExpr) := by
  cases e with
  | lit _ _ l =>
    cases l with
    | natVal n =>
      unfold hLitToCtorIfNat
      by_cases hn : ctx.hasNat = true
      · simp only [hn, ↓reduceIte]
        have hns : natLitSupported env = true := hfa.caps.1 ▸ hn
        cases n with
        | zero =>
          unfold hNatLitToCtor
          refine ⟨⟨.const _ _, trivial, by rw [HExpr.toExpr_mkConst, expandLets_const]; exact constsResolve_natLitToConstructor hns 0⟩,
                  by rw [HExpr.toExpr_mkConst, expandLets_const]; simp only [Expr.wscopedB],
                  by rw [HExpr.toExpr, HExpr.toExpr_mkConst, expandLets_lit, expandLets_const]; exact .natLit hns⟩
        | succ m =>
          unfold hNatLitToCtor
          refine ⟨⟨.app (.const _ _) (.lit _), ⟨trivial, trivial⟩,
                   by rw [HExpr.toExpr_mkApp, HExpr.toExpr_mkConst, HExpr.toExpr_mkLit, expandLets_app, expandLets_const, expandLets_lit]
                      exact constsResolve_natLitToConstructor hns (m + 1)⟩,
                  by rw [HExpr.toExpr_mkApp, HExpr.toExpr_mkConst, HExpr.toExpr_mkLit, expandLets_app, expandLets_const, expandLets_lit]; simp only [Expr.wscopedB, Bool.and_self],
                  by rw [HExpr.toExpr, HExpr.toExpr_mkApp, HExpr.toExpr_mkConst, HExpr.toExpr_mkLit,
                         expandLets_lit, expandLets_app, expandLets_const, expandLets_lit]
                     exact .natLit hns⟩
      · simp only [hn, Bool.false_eq_true, ↓reduceIte]; exact ⟨he, hws, .refl⟩
    | strVal _ => exact ⟨he, hws, .refl⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
  | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _
  | proj _ _ _ _ _ => exact ⟨he, hws, .refl⟩

theorem nbeEtaFabArgsE_spec {env : Env .anon} {ctx : FinalHEnv .anon} {lts : NbELetStore} {d : Nat}
    (hfa : FinalHEnvAgree env ctx) {T : Key .anon} (hT : (env.find? T).isSome = true)
    (ust : List Level) {targs : List (HExpr .anon)} {b : HExpr .anon}
    (htargs : ∀ a ∈ targs, NbEExprOk env lts a ∧ (expandLets lts a.toExpr).wscopedB d = true)
    (hb : NbEExprOk env lts b) (hwsB : (expandLets lts b.toExpr).wscopedB d = true)
    (nF : Nat) (hslots : (towerSlotsAll env T nF || recSlotsAll env T nF) = true) :
    let out := hEtaFabArgsE ctx T ust targs b nF
    (∀ a ∈ out, NbEExprOk env lts a ∧ (expandLets lts a.toExpr).wscopedB d = true) ∧
    out.map (fun a => expandLets lts a.toExpr) =
      etaFabArgsE env T ust (targs.map (fun a => expandLets lts a.toExpr)) (expandLets lts b.toExpr) nF := by
  unfold hEtaFabArgsE etaFabArgsE
  obtain ⟨hpOk, hpE⟩ := nbeEtaProjs_spec hfa hT ust htargs hb hwsB nF hslots
  refine ⟨fun a ha => ?_, ?_⟩
  · rcases List.mem_append.mp ha with h1 | h2
    · exact htargs a h1
    · exact hpOk a h2
  · rw [List.map_append, hpE]

theorem nbeRecHeadArr_sound {env : Env .anon} {ctx : FinalHEnv .anon} {lts : NbELetStore} {d : Nat}
    (hfa : FinalHEnvAgree env ctx) {n : Key .anon} {us : List Level} {argsRev : Array (HExpr .anon)}
    {h : HIotaRecHead .anon} (hn : (env.find? n).isSome = true)
    (hargs : ∀ a ∈ argsRev.toList, NbEExprOk env lts a ∧ (expandLets lts a.toExpr).wscopedB d = true)
    (hr : hRecHeadArr ctx n us argsRev = some h) :
    NbEIotaRecHeadOk env lts h ∧
    (∀ a ∈ h.args, (expandLets lts a.toExpr).wscopedB d = true) ∧
    h.recName = n ∧ h.us = us ∧
    h.args = argsRev.toList.reverse.take (h.majorIdx + 1) ∧
    h.majorIdx + 1 ≤ argsRev.size := by
  have hrl : ∀ rs : List (HRecRule .anon), HRecRule.toList rs = rs.map HRecRule.toRecRule := by
    intro rs; induction rs with
    | nil => rfl
    | cons _ _ ihr => simp only [HRecRule.toList, List.map_cons, ihr]
  unfold hRecHeadArr at hr
  cases hf : env.find? n with
  | none => rw [hf] at hn; exact nomatch hn
  | some ci =>
    obtain ⟨hci, hcf, hwfci, hto⟩ := hfa.find_some hf
    rw [hcf] at hr
    cases hci with
    | recInfo cvH mI rP rules _ =>
      dsimp only at hr
      by_cases hcond : (Nat.ble (mI + 1) argsRev.size && Nat.beq us.length cvH.levelParams.length) = true
      · rw [ite_eq_left hcond] at hr
        obtain rfl := Option.some.inj hr
        simp only [Bool.and_eq_true] at hcond
        have hle : mI + 1 ≤ argsRev.size := Nat.le_of_ble_eq_true hcond.1
        have hlen : us.length = cvH.levelParams.length := Nat.eq_of_beq_eq_true hcond.2
        have htakeEq : hArrRevPrefixToList argsRev (mI + 1) (argsRev.size - (mI + 1)) [] =
            argsRev.toList.reverse.take (mI + 1) :=
          hArrRevTakeFwdToList_eq argsRev (mI + 1) hle
        refine ⟨⟨?_, hwfci.1.1, hwfci.1.2, ?_, hlen, ?_⟩, ?_, rfl, rfl, htakeEq, hle⟩
        · rw [hf, ← hto]; simp only [HConstInfo.toConstInfo, hrl]
        · rw [htakeEq, List.length_take, List.length_reverse, Array.length_toList]; exact Nat.min_eq_left hle
        · intro a ha; rw [htakeEq] at ha
          exact (hargs a (List.mem_reverse.mp (List.mem_of_mem_take ha))).1
        · intro a ha; rw [htakeEq] at ha
          exact (hargs a (List.mem_reverse.mp (List.mem_of_mem_take ha))).2
      · rw [ite_eq_right hcond] at hr; exact nomatch hr
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | projInfo _ =>
      exact nomatch hr

theorem nbeRecHead_sound {env : Env .anon} {ctx : FinalHEnv .anon} {lts : NbELetStore} {d : Nat}
    (hfa : FinalHEnvAgree env ctx) {n : Key .anon} {us : List Level} {argsRev : List (HExpr .anon)}
    {h : HIotaRecHead .anon} (hn : (env.find? n).isSome = true)
    (hargs : ∀ a ∈ argsRev, NbEExprOk env lts a ∧ (expandLets lts a.toExpr).wscopedB d = true)
    (hr : hRecHead ctx n us argsRev = some h) :
    NbEIotaRecHeadOk env lts h ∧
    (∀ a ∈ h.args, (expandLets lts a.toExpr).wscopedB d = true) ∧
    h.recName = n ∧ h.us = us ∧
    h.args = argsRev.reverse.take (h.majorIdx + 1) ∧
    h.majorIdx + 1 ≤ argsRev.length := by
  have hrl : ∀ rs : List (HRecRule .anon), HRecRule.toList rs = rs.map HRecRule.toRecRule := by
    intro rs; induction rs with
    | nil => rfl
    | cons _ _ ihr => simp only [HRecRule.toList, List.map_cons, ihr]
  unfold hRecHead at hr
  cases hf : env.find? n with
  | none => rw [hf] at hn; exact nomatch hn
  | some ci =>
    obtain ⟨hci, hcf, hwfci, hto⟩ := hfa.find_some hf
    rw [hcf] at hr
    cases hci with
    | recInfo cvH mI rP rules _ =>
      dsimp only at hr
      by_cases hcond : (Nat.ble (mI + 1) argsRev.length && Nat.beq us.length cvH.levelParams.length) = true
      · rw [ite_eq_left hcond] at hr
        obtain rfl := Option.some.inj hr
        simp only [Bool.and_eq_true] at hcond
        have hle : mI + 1 ≤ argsRev.length := Nat.le_of_ble_eq_true hcond.1
        have hlen : us.length = cvH.levelParams.length := Nat.eq_of_beq_eq_true hcond.2
        have htakeEq : (if Nat.beq argsRev.length (mI + 1) then hListRevFast argsRev
            else (hListRevFast argsRev).take (mI + 1)) = argsRev.reverse.take (mI + 1) := by
          rw [hListRevFast_eq]
          by_cases heq : Nat.beq argsRev.length (mI + 1) = true
          · rw [ite_eq_left heq, List.take_of_length_le (by simp [Nat.eq_of_beq_eq_true heq])]
          · rw [ite_eq_right heq]
        refine ⟨⟨?_, hwfci.1.1, hwfci.1.2, ?_, hlen, ?_⟩, ?_, rfl, rfl, htakeEq, hle⟩
        · rw [hf, ← hto]; simp only [HConstInfo.toConstInfo, hrl]
        · rw [htakeEq, List.length_take, List.length_reverse]; exact Nat.min_eq_left hle
        · intro a ha; rw [htakeEq] at ha
          exact (hargs a (List.mem_reverse.mp (List.mem_of_mem_take ha))).1
        · intro a ha; rw [htakeEq] at ha
          exact (hargs a (List.mem_reverse.mp (List.mem_of_mem_take ha))).2
      · rw [ite_eq_right hcond] at hr; exact nomatch hr
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | projInfo _ =>
      exact nomatch hr

theorem nbeIotaMajorRule_sound {env : Env .anon} {ctx : FinalHEnv .anon} {lts : NbELetStore} {d : Nat}
    (hfa : FinalHEnvAgree env ctx) {rules : List (HRecRule .anon)} {major : HExpr .anon}
    {mr : HIotaMajorRule .anon} (hm : NbEExprOk env lts major)
    (hwsM : (expandLets lts major.toExpr).wscopedB d = true)
    (h : hIotaMajorRule ctx rules major = some mr) :
    ∃ cnP cnF : Nat,
      (expandLets lts major.toExpr).getAppFn = .const mr.ctorName mr.usj ∧
      (expandLets lts major.toExpr).getAppArgs = mr.margs.map (fun a => expandLets lts a.toExpr) ∧
      env.find? mr.ctorName = some (.ctorInfo mr.cvj.toConstantVal cnP cnF) ∧
      mr.cvj.type.Wf ∧
      findRecRuleByCtor mr.ctorName (rules.map HRecRule.toRecRule) = some mr.rule.toRecRule ∧
      mr.rule ∈ rules ∧
      mr.margs.length = mr.rule.ctorParams + mr.rule.nfields ∧
      (∀ a ∈ mr.margs, NbEExprOk env lts a ∧ (expandLets lts a.toExpr).wscopedB d = true) := by
  unfold hIotaMajorRule at h; dsimp only at h
  have hsp := hCollectAppSpineAcc_spec hm.1 (acc := []) (fun _ hx => nomatch hx)
  have hspOk := hCollectAppSpineAcc_exprOk (acc := []) hm (fun _ hx => nomatch hx)
  dsimp only at hsp hspOk
  rw [List.map_nil, List.append_nil] at hsp
  cases hfn : (hCollectAppSpineAcc major []).fn with
  | const _ _ cn usj =>
    rw [hfn] at h hsp
    dsimp only [hExprAsConst?] at h
    have hga := expandLets_getApp_of_nonLetFn lts major.toExpr
      (fun _ _ hfv => by rw [← hsp.2.2.1] at hfv; exact nomatch hfv)
    have hfnExp : (expandLets lts major.toExpr).getAppFn = .const cn usj := by
      rw [hga.1, ← hsp.2.2.1, HExpr.toExpr, expandLets_const]
    have hargsExp : (expandLets lts major.toExpr).getAppArgs =
        (hCollectAppSpineAcc major []).args.map (fun a => expandLets lts a.toExpr) := by
      rw [hga.2, ← hsp.2.2.2, List.map_map]; rfl
    have hcn : (env.find? cn).isSome = true := by
      have := constsResolve_getAppFn hm.2.2; rw [hfnExp] at this; exact this
    cases hf : env.find? cn with
    | none => rw [hf] at hcn; exact nomatch hcn
    | some ci =>
      obtain ⟨hci, hcf, hwfci, hto⟩ := hfa.find_some hf
      rw [hcf] at h
      cases hci with
      | ctorInfo cvH nP nF _ _ =>
        cases hfr : hFindRecRuleByCtor cn rules with
        | none => rw [hfr] at h; exact nomatch h
        | some rl =>
          rw [hfr] at h; dsimp only at h
          by_cases hlen : Nat.beq (hCollectAppSpineAcc major []).args.length (rl.ctorParams + rl.nfields) = true
          · rw [ite_eq_left hlen] at h
            obtain rfl := Option.some.inj h
            have hmem : rl ∈ rules := by
              have hgo : ∀ {rs : List (HRecRule .anon)}, hFindRecRuleByCtor cn rs = some rl → rl ∈ rs := by
                intro rs; induction rs with
                | nil => intro h0; exact nomatch h0
                | cons x xs ih =>
                  unfold hFindRecRuleByCtor
                  by_cases hk : keyEqArr x.ctor cn = true
                  · rw [ite_eq_left hk]; intro h0; obtain rfl := Option.some.inj h0; exact List.mem_cons_self ..
                  · rw [ite_eq_right hk]; intro h0; exact List.mem_cons_of_mem _ (ih h0)
              exact hgo hfr
            have hfr' := hFindRecRuleByCtor_eq cn rules
            rw [hfr] at hfr'
            refine ⟨nP, nF, hfnExp, hargsExp, by rw [hf, ← hto]; rfl, hwfci.1, hfr'.symm, hmem,
              Nat.eq_of_beq_eq_true hlen, fun a ha => ⟨hspOk.2 a ha,
                wscopedB_getAppArgs hwsM _ (hargsExp ▸ List.mem_map_of_mem ha)⟩⟩
          · rw [ite_eq_right hlen] at h; exact nomatch h
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ _ | projInfo _ =>
        exact nomatch h
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    rw [hfn] at h; exact nomatch h

theorem expandLets_piResidual {env : Env .anon} {lps : List LevelParam} {lts : NbELetStore}
    (hli : NbELetInv env lps lts) :
    ∀ {e : Expr .anon} {args : List (Expr .anon)} {r : Expr .anon},
      piResidual e args = some r →
      piResidual (expandLets lts e) (args.map (expandLets lts)) = some (expandLets lts r)
  | e, [], r, h => by obtain rfl := Option.some.inj h; rfl
  | .forallE ty b mb, a :: rest, r, h => by
    simp only [piResidual] at h
    simp only [List.map_cons, expandLets_forallE, piResidual]
    have ih := expandLets_piResidual hli h
    rw [expandLets_instantiate1 hli] at ih
    exact ih
  | .bvar _, _ :: _, _, h | .fvar _ _, _ :: _, _, h | .sort _, _ :: _, _, h
  | .const _ _, _ :: _, _, h | .app _ _, _ :: _, _, h | .lam _ _ _, _ :: _, _, h
  | .letE _ _ _ _, _ :: _, _, h | .lit _, _ :: _, _, h | .proj _ _ _, _ :: _, _, h => nomatch h

theorem piResidual_letsBelow {n : Nat} :
    ∀ {e : Expr .anon} {args : List (Expr .anon)} {r : Expr .anon},
      e.letsBelow n → (∀ a ∈ args, a.letsBelow n) →
      piResidual e args = some r → r.letsBelow n
  | _, [], _, he, _, h => by obtain rfl := Option.some.inj h; exact he
  | .forallE _ b _, a :: rest, r, he, hargs, h => by
    simp only [piResidual] at h
    exact piResidual_letsBelow
      (instantiate1_letsBelow (hargs a (List.mem_cons_self ..)) 0 he.2)
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) h
  | .bvar _, _ :: _, _, _, _, h | .fvar _ _, _ :: _, _, _, _, h | .sort _, _ :: _, _, _, _, h
  | .const _ _, _ :: _, _, _, _, h | .app _ _, _ :: _, _, _, _, h | .lam _ _ _, _ :: _, _, _, _, h
  | .letE _ _ _ _, _ :: _, _, _, _, h | .lit _, _ :: _, _, _, _, h | .proj _ _ _, _ :: _, _, _, _, h =>
    nomatch h

theorem wscopedB_piResidual {d : Nat} :
    ∀ {e : Expr .anon} {args : List (Expr .anon)} {r : Expr .anon},
      e.wscopedB d = true → (∀ a ∈ args, a.wscopedB d = true) →
      piResidual e args = some r → r.wscopedB d = true
  | _, [], _, he, _, h => by obtain rfl := Option.some.inj h; exact he
  | .forallE _ b _, a :: rest, r, he, hargs, h => by
    simp only [piResidual] at h
    simp only [Expr.wscopedB, Bool.and_eq_true] at he
    exact wscopedB_piResidual
      (wscopedB_instantiate1 (hargs a (List.mem_cons_self ..)) 0 he.2)
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) h
  | .bvar _, _ :: _, _, _, _, h | .fvar _ _, _ :: _, _, _, _, h | .sort _, _ :: _, _, _, _, h
  | .const _ _, _ :: _, _, _, _, h | .app _ _, _ :: _, _, _, _, h | .lam _ _ _, _ :: _, _, _, _, h
  | .letE _ _ _ _, _ :: _, _, _, _, h | .lit _, _ :: _, _, _, _, h | .proj _ _ _, _ :: _, _, _, _, h =>
    nomatch h

theorem expandLets_instSpine {env : Env .anon} {lps : List LevelParam} {lts : NbELetStore}
    (hli : NbELetInv env lps lts) :
    ∀ (args : List (Expr .anon)) (top : Nat) (e : Expr .anon),
      expandLets lts (Expr.instSpine args top e) =
      Expr.instSpine (args.map (expandLets lts)) top (expandLets lts e)
  | [], _, _ => rfl
  | a :: rest, top, e => by
    simp only [Expr.instSpine, List.map_cons]
    rw [expandLets_instSpine hli rest (top - 1) (e.instantiate1 a top), expandLets_instantiate1 hli]

theorem instSpine_letsBelow {n : Nat} :
    ∀ {args : List (Expr .anon)} {top : Nat} {e : Expr .anon},
      e.letsBelow n → (∀ a ∈ args, a.letsBelow n) → (Expr.instSpine args top e).letsBelow n
  | [], _, _, he, _ => he
  | a :: rest, top, _, he, hargs =>
    instSpine_letsBelow (args := rest) (top := top - 1)
      (instantiate1_letsBelow (hargs a (List.mem_cons_self ..)) top he)
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

theorem wscopedB_instSpine {d : Nat} :
    ∀ {args : List (Expr .anon)} {top : Nat} {e : Expr .anon},
      e.wscopedB d = true → (∀ a ∈ args, a.wscopedB d = true) →
      (Expr.instSpine args top e).wscopedB d = true
  | [], _, _, he, _ => he
  | a :: rest, top, _, he, hargs =>
    wscopedB_instSpine (args := rest) (top := top - 1)
      (wscopedB_instantiate1 (hargs a (List.mem_cons_self ..)) top he)
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

theorem nbeRecFireComparands_spec {env : Env .anon} {lpsE : List LevelParam} {lts : NbELetStore} {d : Nat}
    (hwf : EnvWF env) (hli : NbELetInv env lpsE lts)
    {recName : Key .anon} {cv : ConstantVal .anon} {mI rP : Nat} {rules : List (HRecRule .anon)}
    (hrec : env.find? recName = some (.recInfo cv mI rP (rules.map HRecRule.toRecRule)))
    {rl : HRecRule .anon} (hrlMem : rl ∈ rules) (hrlW : rl.Wf) (hni : rl.fire ≠ .inert)
    (lps : List LevelParam) (us : List Level) (cvjLps : List LevelParam)
    {args : List (HExpr .anon)}
    (hargs : ∀ a ∈ args, NbEExprOk env lts a ∧ (expandLets lts a.toExpr).wscopedB d = true) :
    let r := hRecFireComparands rl lps us cvjLps args rP
    (∀ x ∈ r.2, NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true) ∧
    r.1 = (recFireComparands rl.toRecRule lps us cvjLps (args.map (fun a => expandLets lts a.toExpr)) rP).1 ∧
    r.2.map (fun x => expandLets lts x.toExpr) =
      (recFireComparands rl.toRecRule lps us cvjLps (args.map (fun a => expandLets lts a.toExpr)) rP).2 := by
  have hcomp := hRecFireComparands_eq hrlW hni lps us cvjLps (fun a ha => (hargs a ha).1.1) rP
  have hmapExp : (hRecFireComparands rl lps us cvjLps args rP).2.map (fun x => expandLets lts x.toExpr) =
      (recFireComparands rl.toRecRule lps us cvjLps (args.map (fun a => expandLets lts a.toExpr)) rP).2 := by
    have h0 : (hRecFireComparands rl lps us cvjLps args rP).2.map (fun x => expandLets lts x.toExpr) =
        ((hRecFireComparands rl lps us cvjLps args rP).2.map HExpr.toExpr).map (expandLets lts) := by
      rw [List.map_map]; rfl
    rw [h0, hcomp.2.2]
    unfold recFireComparands HRecRule.toRecRule
    cases hfr : rl.fire with
    | inert => exact absurd hfr hni
    | plain =>
      simp only [HRecRuleFire.toRecRuleFire, List.map_take, List.map_map]; rfl
    | nested lvls pins =>
      simp only [HRecRuleFire.toRecRuleFire, List.map_map]
      have hrlC0 := ((hwf _ (List.mem_of_find?_eq_some hrec)).2.2.2.2.2.1 _ _ _ _ rfl
        rl.toRecRule (List.mem_map_of_mem hrlMem)).2.2.2.2
      have hpinsNoFv : ∀ p ∈ pins, p.toExpr.hasFvar = false := fun p hp =>
        ((hrlC0 lvls (pins.map HExpr.toExpr) (by simp [HRecRule.toRecRule, hfr, HRecRuleFire.toRecRuleFire])).2.2.1
          p.toExpr (List.mem_map_of_mem hp)).1
      apply List.map_congr_left
      intro p hp
      dsimp only [Function.comp_def]
      rw [expandLets_instSpine hli]
      have hpf0 : fvarBoundDeep (p.toExpr.instantiateLevelParams lps us) = 0 := by
        rw [fvarBoundDeep_instLevelParams]; exact fvarBoundDeep_of_hasFvar_false _ (hpinsNoFv p hp)
      have hno : expandLets lts (p.toExpr.instantiateLevelParams lps us) = p.toExpr.instantiateLevelParams lps us :=
        expandLetsFuel_of_letsBelow0 lts _
          (letsBelow_zero_of_fvarBoundDeep_le (by rw [hpf0]; exact Nat.zero_le _))
      rw [hno, List.map_take, List.map_map]; rfl
  refine ⟨fun x hx => ?_, ?_, hmapExp⟩
  · have hxW := hcomp.1 x hx
    have hxE : x.toExpr ∈ (recFireComparands rl.toRecRule lps us cvjLps (args.map HExpr.toExpr) rP).2 :=
      hcomp.2.2 ▸ List.mem_map_of_mem hx
    have hxExp : expandLets lts x.toExpr ∈
        (recFireComparands rl.toRecRule lps us cvjLps (args.map (fun a => expandLets lts a.toExpr)) rP).2 :=
      hmapExp ▸ List.mem_map_of_mem hx
    unfold recFireComparands at hxE hxExp
    cases hfr : rl.fire with
    | inert => exact absurd hfr hni
    | plain =>
      simp only [HRecRule.toRecRule, hfr, HRecRuleFire.toRecRuleFire] at hxE hxExp
      obtain ⟨a, ha, hae⟩ := List.mem_map.mp (List.mem_of_mem_take hxE)
      have hbel : x.toExpr.letsBelow lts.count.toNat := hae ▸ (hargs a ha).1.2.1
      have hcr : (expandLets lts x.toExpr).constsResolve env = true := by
        rw [← hae]; exact (hargs a ha).1.2.2
      have hws : (expandLets lts x.toExpr).wscopedB d = true := by
        rw [← hae]; exact (hargs a ha).2
      exact ⟨⟨hxW, hbel, hcr⟩, hws⟩
    | nested lvls pins =>
      simp only [HRecRule.toRecRule, hfr, HRecRuleFire.toRecRuleFire] at hxE hxExp
      have hrlC0 := ((hwf _ (List.mem_of_find?_eq_some hrec)).2.2.2.2.2.1 _ _ _ _ rfl
        rl.toRecRule (List.mem_map_of_mem hrlMem)).2.2.2.2
      have hpinsInfo : ∀ p ∈ pins.map HExpr.toExpr, p.hasFvar = false ∧ p.constsResolve env = true := fun p hp => by
        have h1 := (hrlC0 lvls (pins.map HExpr.toExpr) (by simp [HRecRule.toRecRule, hfr, HRecRuleFire.toRecRuleFire])).2.2.1 p hp
        exact ⟨h1.1, h1.2.2.1⟩
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hxE
      have hpf0 : fvarBoundDeep (p.instantiateLevelParams lps us) = 0 := by
        rw [fvarBoundDeep_instLevelParams]; exact fvarBoundDeep_of_hasFvar_false _ (hpinsInfo p hp).1
      have hbel : x.toExpr.letsBelow lts.count.toNat := by
        rw [← hpe]
        exact instSpine_letsBelow
          ((letsBelow_zero_of_fvarBoundDeep_le (by rw [hpf0]; exact Nat.zero_le _)).mono (Nat.zero_le _))
          (fun y hy => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hy); exact (hargs a ha).1.2.1)
      obtain ⟨p', hp', hpe'⟩ := List.mem_map.mp hxExp
      have hp'f0 : fvarBoundDeep (p'.instantiateLevelParams lps us) = 0 := by
        rw [fvarBoundDeep_instLevelParams]; exact fvarBoundDeep_of_hasFvar_false _ (hpinsInfo p' hp').1
      have hcr : (expandLets lts x.toExpr).constsResolve env = true := by
        rw [← hpe']
        exact constsResolve_instSpine _ _ _
          (by rw [Expr.constsResolve_instantiateLevelParams]; exact (hpinsInfo p' hp').2)
          (fun y hy => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hy); exact (hargs a ha).1.2.2)
      have hws : (expandLets lts x.toExpr).wscopedB d = true := by
        rw [← hpe']
        exact wscopedB_instSpine (wscopedB_of_fvarBoundDeep_zero d hp'f0)
          (fun y hy => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hy); exact (hargs a ha).2)
      exact ⟨⟨hxW, hbel, hcr⟩, hws⟩
  · rw [hcomp.2.1]
    unfold recFireComparands HRecRule.toRecRule
    cases hfr : rl.fire <;> rfl

theorem nbeClassifyProjHead_spec {env : Env .anon} {lts : NbELetStore} {d : Nat}
    {fn' : HExpr .anon} {argsRev : List (HExpr .anon)}
    (hfn : NbEExprOk env lts fn') (hwsFn : (expandLets lts fn'.toExpr).wscopedB d = true)
    (hargs : ∀ a ∈ argsRev, NbEExprOk env lts a ∧ (expandLets lts a.toExpr).wscopedB d = true) :
    match hClassifyProjHead fn' argsRev with
    | .beta lamFn bArgs =>
      NbEExprOk env lts lamFn ∧ (expandLets lts lamFn.toExpr).wscopedB d = true ∧
      (∀ a ∈ bArgs, NbEExprOk env lts a ∧ (expandLets lts a.toExpr).wscopedB d = true) ∧
      Expr.mkAppN (expandLets lts fn'.toExpr) (argsRev.reverse.map (fun a => expandLets lts a.toExpr)) =
        Expr.mkAppN (expandLets lts lamFn.toExpr) (bArgs.map (fun a => expandLets lts a.toExpr))
    | .constSpine n us cArgsRev =>
      (env.find? n).isSome = true ∧
      (∀ a ∈ cArgsRev, NbEExprOk env lts a ∧ (expandLets lts a.toExpr).wscopedB d = true) ∧
      Expr.mkAppN (expandLets lts fn'.toExpr) (argsRev.reverse.map (fun a => expandLets lts a.toExpr)) =
        Expr.mkAppN (.const n us) (cArgsRev.reverse.map (fun a => expandLets lts a.toExpr))
    | .stuck => True := by
  unfold hClassifyProjHead
  cases fn' with
  | lam _ _ _ _ _ =>
    refine ⟨hfn, hwsFn, fun a ha => by rw [hListRevFast_eq] at ha; exact hargs a (List.mem_reverse.mp ha),
            by rw [hListRevFast_eq]⟩
  | const _ _ n us =>
    have hn : (env.find? n).isSome = true := by
      have h0 := hfn.2.2; rw [HExpr.toExpr, expandLets_const] at h0; exact h0
    exact ⟨hn, hargs, by rw [HExpr.toExpr, expandLets_const]⟩
  | app hh mm f a =>
    dsimp only
    have hspOk := hCollectAppSpineRev_exprOk hfn
    have hspMk := expandLets_eq_mkAppN_spineRev lts hfn.1
    cases hhd : (hCollectAppSpineRev (.app hh mm f a)).fn with
    | const _ _ n us =>
      rw [hhd] at hspMk
      dsimp only [hExprAsConst?]
      have hn : (env.find? n).isSome = true := by
        have h1 := (constsResolve_mkAppN_inv (hspMk ▸ hfn.2.2)).1
        rw [HExpr.toExpr, expandLets_const] at h1; exact h1
      have hspWs := (wscopedB_mkAppN_inv (hspMk ▸ hwsFn)).2
      refine ⟨hn, fun x hx => ?_, ?_⟩
      · rcases List.mem_append.mp hx with h1 | h2
        · exact hargs x h1
        · exact ⟨hspOk.2 x h2, hspWs _ (List.mem_map_of_mem (List.mem_reverse.mpr h2))⟩
      · rw [hspMk, HExpr.toExpr, expandLets_const, ← expr_mkAppN_append,
            List.reverse_append, List.map_append]
    | _ => trivial
  | _ => trivial

theorem mem_fvarLeaves_mkAppN_nbe {md : Mode} :
    ∀ (xs : List (Expr md)) (f : Expr md) (l : Nat × Expr md),
      l ∈ (Expr.mkAppN f xs).fvarLeaves → l ∈ f.fvarLeaves ∨ ∃ x ∈ xs, l ∈ x.fvarLeaves
  | [], _, _, hl => Or.inl hl
  | x :: xs, f, l, hl => by
    rcases mem_fvarLeaves_mkAppN_nbe xs (.app f x) l hl with hfa | ⟨y, hy, hly⟩
    · simp only [Expr.fvarLeaves, List.mem_append] at hfa
      rcases hfa with hf | hx
      · exact Or.inl hf
      · exact Or.inr ⟨x, List.mem_cons_self .., hx⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hly⟩

theorem fvarLeaves_etaFabArgsE_nbe {env : Env .anon}
    {T : Key .anon} {ust : List Level} {targs : List (Expr .anon)} {major : Expr .anon} {nF : Nat}
    (ht : ∀ a ∈ targs, ∀ l ∈ a.fvarLeaves, l ∈ major.fvarLeaves) :
    ∀ x ∈ etaFabArgsE env T ust targs major nF, ∀ l ∈ x.fvarLeaves, l ∈ major.fvarLeaves := by
  intro x hx l hl
  unfold etaFabArgsE at hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact ht x h1 l hl
  · unfold etaProjs at h2
    split at h2
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
      simpa [Expr.fvarLeaves] using hl
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
      rcases mem_fvarLeaves_mkAppN_nbe _ (.const (projFnName T i) ust) l hl with hc | ⟨y, hy, hly⟩
      · simp [Expr.fvarLeaves] at hc
      · rcases List.mem_append.mp hy with hy1 | hy2
        · exact ht y hy1 l hly
        · simp only [List.mem_singleton] at hy2; subst hy2; exact hly

theorem wscopedB_etaFabArgsE_nbe {env : Env .anon} {d : Nat}
    {T : Key .anon} {ust : List Level} {targs : List (Expr .anon)} {major : Expr .anon} {nF : Nat}
    (hm : nF = 0 ∨ major.wscopedB d = true)
    (ht : ∀ a ∈ targs, a.wscopedB d = true) :
    ∀ x ∈ etaFabArgsE env T ust targs major nF, x.wscopedB d = true := by
  intro x hx
  unfold etaFabArgsE at hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact ht x h1
  · unfold etaProjs at h2
    cases nF with
    | zero => simp at h2
    | succ k =>
      have hm' : major.wscopedB d = true := by rcases hm with h0 | hok; exact nomatch h0; exact hok
      split at h2
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
        simpa [Expr.wscopedB] using hm'
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
        apply wscopedB_mkAppN (by simp [Expr.wscopedB])
        intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact ht a ha1
        · simp only [List.mem_singleton] at ha2; subst ha2; exact hm'

theorem fvarLeaves_all_contains_of_sub_nbe {ls1 ls2 : List (Nat × Expr .anon)}
    (h : ∀ l ∈ ls1, l ∈ ls2) : ls1.all (fun l => ls2.contains l) = true := by
  rw [List.all_eq_true]
  intro l hl
  exact List.contains_iff_mem.mpr (h l hl)

/-! ## Section 2: Step Lemmas (Part 2a — 4 Mutual Functions) -/

section Part2aSteps

variable {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
variable {lps : List LevelParam} {tLim fuel : Nat}

/-! ### 15. `nbeReduceNat` -/

private theorem nbeReduceNat_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (e : HExpr .anon) (st : NbEWorkerState) :
    nbeReduceNat (fuel + 1) ctx depth e st =
    match hClassifyNatRed e with
    | .none => .ok none st
    | .succ b =>
      if ctx.hasNat then
        match nbeWhnf fuel ctx depth b st with
        | .err st1 => .err st1
        | .ok wa st1 =>
          match hRawNatLit? wa with
          | some n =>
            if hNatFitsHalfMax n then .ok (some (HExpr.mkLit (.natVal (n + 1)))) st1
            else .ok none st1
          | none => .ok none st1
      else .ok none st
    | .pred b =>
      if hNatOpStored ctx natPredName then
        match nbeWhnf fuel ctx depth b st with
        | .err st1 => .err st1
        | .ok wa st1 =>
          match hRawNatLit? wa with
          | some n => .ok (some (HExpr.mkLit (.natVal (n - 1)))) st1
          | none => .ok none st1
      else .ok none st
    | .bin c a b =>
      if isNatBinOp c && hNatOpStored ctx c then
        match nbeWhnf fuel ctx depth a st with
        | .err st1 => .err st1
        | .ok wa st1 =>
          match hRawNatLit? wa with
          | some n₁ =>
            match nbeWhnf fuel ctx depth b st1 with
            | .err st2 => .err st2
            | .ok wb st2 =>
              match hRawNatLit? wb with
              | some n₂ => .ok (hNatOpResult c n₁ n₂) st2
              | none => .ok none st2
          | none =>
            if keyEqArr c natAddName && ctx.hasNat && hNatAddTyOk ctx then
              match hRawNatLit? b with
              | some n₂ => if Nat.beq n₂ 0 then .ok (some a) st1 else .ok none st1
              | none => .ok none st1
            else .ok none st1
      else .ok none st := rfl

theorem step_nbeReduceNat
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets e →
      (expandLets st.lets e.toExpr).wscopedB d = true →
      (∀ opt st', nbeReduceNat (fuel + 1) taskCtx d e st = .ok opt st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        ∀ out, opt = some out →
          NbEExprOk (envAt st.taskLimit) st.lets out ∧
          (expandLets st.lets out.toExpr).wscopedB d = true ∧
          Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeReduceNat (fuel + 1) taskCtx d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d e st hdLe hinv hlim he hwsE
  rw [nbeReduceNat_succ]
  have hcl := nbeClassifyNatRed_spec he hwsE
  have htc' := htc st hlim
  cases hcn : hClassifyNatRed e with
  | none =>
    dsimp only
    exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ ho => nomatch ho⟩,
           fun _ h => nomatch h⟩
  | succ b =>
    rw [hcn] at hcl; dsimp only at hcl ⊢
    obtain ⟨hbOk, hbWs, heExp⟩ := hcl
    by_cases hnat : taskCtx.hasNat = true
    · rw [ite_eq_left hnat]
      have hns : natLitSupported (envAt st.taskLimit) = true := htc'.agree.caps.1 ▸ hnat
      have hw := ih.whnf d b st hdLe hinv hlim hbOk hbWs
      cases hr1 : nbeWhnf fuel taskCtx d b st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hw.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEOptRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
      | ok wa st1 =>
        dsimp only; obtain ⟨hi1, hs1, _, _, hredB⟩ := hw.1 wa st1 hr1
        cases hrl : hRawNatLit? wa with
        | none =>
          dsimp only
          exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ ho => nomatch ho⟩,
                 fun _ h => nomatch h⟩
        | some n =>
          dsimp only
          have hrE := nbeRawNatLit?_eq st.lets hrl
          by_cases hfit : hNatFitsHalfMax n = true
          · rw [ite_eq_left hfit]
            exact ⟨fun opt st' h => by
              obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm
              refine ⟨hi1, hs1, fun out ho => ?_⟩
              obtain rfl := Option.some.inj ho
              refine ⟨⟨.lit _, trivial, by rw [HExpr.toExpr_mkLit, expandLets_lit]; exact constsResolve_natLit_expr hns _⟩,
                      by rw [HExpr.toExpr_mkLit, expandLets_lit]; simp only [Expr.wscopedB],
                      by rw [heExp, HExpr.toExpr_mkLit, expandLets_lit]; exact .natSucc hns hredB hrE⟩,
              fun _ h => nomatch h⟩
          · rw [ite_eq_right hfit]
            exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ ho => nomatch ho⟩,
                   fun _ h => nomatch h⟩
    · rw [ite_eq_right hnat]
      exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ ho => nomatch ho⟩,
             fun _ h => nomatch h⟩
  | pred b =>
    rw [hcn] at hcl; dsimp only at hcl ⊢
    obtain ⟨hbOk, hbWs, hpredIs, heExp⟩ := hcl
    by_cases hst : hNatOpStored taskCtx natPredName = true
    · rw [ite_eq_left hst]
      have hnatOps : taskCtx.natOps = true := by
        unfold hNatOpStored at hst; cases hn : taskCtx.natOps <;> simp [hn] at hst; rfl
      have hstE := hNatOpStored_sound htc'.agree hpredIs hst
      have hguard := htc'.natOpGuard hnatOps natPredName (Or.inl (by simp [natOpNames])) hstE
      have hns : natLitSupported (envAt st.taskLimit) = true := by
        unfold natOpGuard at hguard; simp only [Bool.and_eq_true] at hguard; exact hguard.1.1
      have hw := ih.whnf d b st hdLe hinv hlim hbOk hbWs
      cases hr1 : nbeWhnf fuel taskCtx d b st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hw.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEOptRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
      | ok wa st1 =>
        dsimp only; obtain ⟨hi1, hs1, _, _, hredB⟩ := hw.1 wa st1 hr1
        cases hrl : hRawNatLit? wa with
        | none =>
          dsimp only
          exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ ho => nomatch ho⟩,
                 fun _ h => nomatch h⟩
        | some n =>
          dsimp only
          have hrE := nbeRawNatLit?_eq st.lets hrl
          exact ⟨fun opt st' h => by
            obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm
            refine ⟨hi1, hs1, fun out ho => ?_⟩
            obtain rfl := Option.some.inj ho
            refine ⟨⟨.lit _, trivial, by rw [HExpr.toExpr_mkLit, expandLets_lit]; exact constsResolve_natLit_expr hns _⟩,
                    by rw [HExpr.toExpr_mkLit, expandLets_lit]; simp only [Expr.wscopedB],
                    by rw [heExp, HExpr.toExpr_mkLit, expandLets_lit]; exact .natPred hstE hredB hrE⟩,
            fun _ h => nomatch h⟩
    · rw [ite_eq_right hst]
      exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ ho => nomatch ho⟩,
             fun _ h => nomatch h⟩
  | bin op a b =>
    rw [hcn] at hcl; dsimp only at hcl ⊢
    obtain ⟨haOk, hbOk, haWs, hbWs, hopIs, hmem, heExp⟩ := hcl
    by_cases hbin : (isNatBinOp op && hNatOpStored taskCtx op) = true
    · rw [ite_eq_left hbin]
      obtain ⟨_, hst⟩ := (Bool.and_eq_true ..).mp hbin
      have hnatOps : taskCtx.natOps = true := by
        unfold hNatOpStored at hst; cases hn : taskCtx.natOps <;> simp [hn] at hst; rfl
      have hstE := hNatOpStored_sound htc'.agree hopIs hst
      have hwa := ih.whnf d a st hdLe hinv hlim haOk haWs
      cases hr1 : nbeWhnf fuel taskCtx d a st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hwa.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEOptRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
      | ok wa st1 =>
        dsimp only; obtain ⟨hi1, hs1, _, _, hredA⟩ := hwa.1 wa st1 hr1
        cases hra : hRawNatLit? wa with
        | some n₁ =>
          dsimp only
          have hraE := nbeRawNatLit?_eq st.lets hra
          have hwb := ih.whnf d b st1 hdLe hi1 (hs1.limEq.trans hlim)
            (hs1.limEq ▸ hs1.letsEq ▸ hbOk) (hs1.letsEq ▸ hbWs)
          cases hr2 : nbeWhnf fuel taskCtx d b st1 with
          | err st2 =>
            dsimp only; obtain ⟨hi2, hs2⟩ := hwb.2 st2 hr2
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEOptRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
          | ok wb st2 =>
            dsimp only; obtain ⟨hi2, hs2, _, _, hredB⟩ := hwb.1 wb st2 hr2
            cases hrb : hRawNatLit? wb with
            | none =>
              dsimp only
              exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hi2, hs1.trans hs2, fun _ ho => nomatch ho⟩,
                     fun _ h => nomatch h⟩
            | some n₂ =>
              dsimp only
              have hrbE := nbeRawNatLit?_eq st.lets hrb
              exact ⟨fun opt st' h => by
                obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm
                refine ⟨hi2, hs1.trans hs2, fun out ho => ?_⟩
                obtain ⟨hoW, hoEq⟩ := hNatOpResult_sound ho
                have hoRes : natOpResult op n₁ n₂ = some out.toExpr :=
                  natOpResultExec_sound (by rwa [natOpResultFO_eq] at hoEq)
                have hmemOp : op ∈ natOpNames ∨ op ∈ natDivModNames := by
                  simp only [natBinOpNames, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with (rfl | rfl | rfl | rfl | rfl | rfl) | h2
                  · exact Or.inl (by simp [natOpNames])
                  · exact Or.inl (by simp [natOpNames])
                  · exact Or.inl (by simp [natOpNames])
                  · exact Or.inl (by simp [natOpNames])
                  · exact Or.inl (by simp [natOpNames])
                  · exact Or.inl (by simp [natOpNames])
                  · exact Or.inr h2
                have hguard := htc'.natOpGuard hnatOps op hmemOp hstE
                have hfv0 : fvarBoundDeep out.toExpr = 0 := fvarBoundDeep_natOpResult hoRes
                have hnoOut : hHasNoLetFVar out = true := by
                  unfold hHasNoLetFVar; rw [hoW.fvarBound_eq, hfv0]; decide
                have hexpOut := expandLets_of_hHasNoLetFVar st.lets hoW hnoOut
                refine ⟨NbEExprOk.of_noLet hoW hnoOut (constsResolve_natOpResult hguard hoRes),
                        by rw [hexpOut]; exact wscopedB_of_fvarBoundDeep_zero d hfv0,
                        by rw [heExp, hexpOut]; exact .natOp hmem hstE hredA hraE (hs1.limEq ▸ hs1.letsEq ▸ hredB) hrbE hoRes⟩,
                fun _ h => nomatch h⟩
        | none =>
          dsimp only
          by_cases hadd : (keyEqArr op natAddName && taskCtx.hasNat && hNatAddTyOk taskCtx) = true
          · rw [ite_eq_left hadd]
            simp only [Bool.and_eq_true] at hadd
            obtain ⟨⟨hop, hnat⟩, hty⟩ := hadd
            have hopEq : op = natAddName := keyEqArr_sound hop; subst hopEq
            have hns : natLitSupported (envAt st.taskLimit) = true := htc'.agree.caps.1 ▸ hnat
            have haddOk := hNatAddTyOk_sound htc'.agree hopIs hty
            cases hrb : hRawNatLit? b with
            | none =>
              dsimp only
              exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ ho => nomatch ho⟩,
                     fun _ h => nomatch h⟩
            | some n₂ =>
              dsimp only
              have hrbE := nbeRawNatLit?_eq st.lets hrb
              by_cases hz : Nat.beq n₂ 0 = true
              · rw [ite_eq_left hz]
                have hn0 : n₂ = 0 := Nat.eq_of_beq_eq_true hz; subst hn0
                exact ⟨fun opt st' h => by
                  obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm
                  refine ⟨hi1, hs1, fun out ho => ?_⟩
                  obtain rfl := Option.some.inj ho
                  exact ⟨haOk, haWs, by rw [heExp]; exact .natAddZero hns haddOk .refl hrbE⟩,
                  fun _ h => nomatch h⟩
              · rw [ite_eq_right hz]
                exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ ho => nomatch ho⟩,
                       fun _ h => nomatch h⟩
          · rw [ite_eq_right hadd]
            exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ ho => nomatch ho⟩,
                   fun _ h => nomatch h⟩
    · rw [ite_eq_right hbin]
      exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ ho => nomatch ho⟩,
             fun _ h => nomatch h⟩

/-! ### 16. `nbeDefEqCore` -/

private theorem nbeDefEqCore_succ (ctx : FinalHEnv .anon) (depth : Nat) (pi : Bool)
    (a' b' : HExpr .anon) (st : NbEWorkerState) :
    nbeDefEqCore (fuel + 1) ctx depth pi a' b' st =
    if hexprEqFO a' b' then .ok true st
    else
      let k := HExpr.clampDepthPair depth a' b'
      if Nat.blt k depth then nbeDefEqCore fuel ctx k pi a' b' st
      else
        let piRes : ProofFastResult :=
          if pi && !hExprQuickPair a' b' then
            if hHasNoLetFVar a' && hHasNoLetFVar b' then hProofFastPair ctx a' b' else .slow
          else .no
        match (if proofFastIsYesFO piRes then NbEBoolRes.ok true st
               else if proofFastIsNoFO piRes then .ok false st
               else nbePropIrrel fuel ctx depth a' b' st) with
        | .err st1 => .err st1
        | .ok true st1 => .ok true st1
        | .ok false st1 =>
          let redL : NbEOptRes :=
            if hIsNatRedCandidate a' && (Nat.beq (HExpr.fvarBound a') 0 || !hHasNoLetFVar a') then
              nbeReduceNat fuel ctx depth a' st1
            else .ok none st1
          match redL with
          | .err st2 => .err st2
          | .ok (some a₂) st2 =>
            if hExprIsLit a₂ then nbeDefEqCore fuel ctx depth true a₂ b' st2
            else
              match nbeWhnfCore fuel ctx true depth a₂ st2 with
              | .err st3 => .err st3
              | .ok a₂' st3 => nbeDefEqCore fuel ctx depth true a₂' b' st3
          | .ok none st2 =>
            let redR : NbEOptRes :=
              if hIsNatRedCandidate b' && (Nat.beq (HExpr.fvarBound b') 0 || !hHasNoLetFVar b') then
                nbeReduceNat fuel ctx depth b' st2
              else .ok none st2
            match redR with
            | .err st3 => .err st3
            | .ok (some b₂) st3 =>
              if hExprIsLit b₂ then nbeDefEqCore fuel ctx depth true a' b₂ st3
              else
                match nbeWhnfCore fuel ctx true depth b₂ st3 with
                | .err st4 => .err st4
                | .ok b₂' st4 => nbeDefEqCore fuel ctx depth true a' b₂' st4
            | .ok none st3 =>
              let offStep : NbEBoolRes :=
                if hHasNoLetFVar a' && hHasNoLetFVar b' then
                  match hMatchNatOffsetPair a' b' with
                  | .none => .ok false st3
                  | .eq ba bb needsAdd =>
                    if ctx.hasNat && (!needsAdd || hNatAddTyOk ctx) then
                      nbeDefEq fuel ctx depth true ba bb st3
                    else .ok false st3
                  | .zeroL ba =>
                    if ctx.hasNat && hNatAddTyOk ctx then nbeDefEq fuel ctx depth true ba b' st3
                    else .ok false st3
                  | .zeroR bb =>
                    if ctx.hasNat && hNatAddTyOk ctx then nbeDefEq fuel ctx depth true a' bb st3
                    else .ok false st3
                else .ok false st3
              match offStep with
              | .err st4 => .err st4
              | .ok true st4 => .ok true st4
              | .ok false st4 =>
                match nbeLetHead? st4.lets a', nbeLetHead? st4.lets b' with
                | some la, some lb =>
                  if Nat.beq la.idx lb.idx then
                    let sameLetStep : NbEBoolRes :=
                      match hSameHeadMatch a' b' with
                      | .fvarEq as bs => nbeDefEqList fuel ctx depth as bs st4
                      | _ => .ok false st4
                    match sameLetStep with
                    | .err st5 => .err st5
                    | .ok true st5 => .ok true st5
                    | .ok false st5 =>
                      let ⟨ua, st5a⟩ := nbeApplyHeadVal la.val a' st5
                      let ⟨ub, st5b⟩ := nbeApplyHeadVal lb.val b' st5a
                      nbeDefEq fuel ctx depth true ua ub st5b
                  else if Nat.blt lb.idx la.idx then
                    let ⟨ua, st4a⟩ := nbeApplyHeadVal la.val a' st4
                    nbeDefEq fuel ctx depth true ua b' st4a
                  else
                    let ⟨ub, st4a⟩ := nbeApplyHeadVal lb.val b' st4
                    nbeDefEq fuel ctx depth true a' ub st4a
                | some la, none =>
                  let ⟨ua, st4a⟩ := nbeApplyHeadVal la.val a' st4
                  nbeDefEq fuel ctx depth true ua b' st4a
                | none, some lb =>
                  let ⟨ub, st4a⟩ := nbeApplyHeadVal lb.val b' st4
                  nbeDefEq fuel ctx depth true a' ub st4a
                | none, none =>
                  match nbeUnfoldInfo ctx a' with
                  | some infoA =>
                    match nbeUnfoldInfo ctx b' with
                    | some infoB =>
                      if reducibilityHintLtFO infoB.hint infoA.hint then
                        let ⟨ua, st4a⟩ := nbeApplyUnfoldInfo infoA a' st4
                        nbeDefEq fuel ctx depth true ua b' st4a
                      else if reducibilityHintLtFO infoA.hint infoB.hint then
                        let ⟨ub, st4a⟩ := nbeApplyUnfoldInfo infoB b' st4
                        nbeDefEq fuel ctx depth true a' ub st4a
                      else if reducibilityHintSameRegularFO infoA.hint infoB.hint &&
                          keyEqArr infoA.key infoB.key then
                        let sameHeadStep : NbEBoolRes :=
                          match hSameHeadMatch a' b' with
                          | .constEq us us' asRev bsRev =>
                            match nbeIsEquivLvlList fuel us us' st4 with
                            | .err st4a => .ok false st4a
                            | .ok true st4a =>
                              nbeDefEqConstSpineMasked fuel ctx depth infoA.key us asRev bsRev st4a
                            | .ok false st4a => .ok false st4a
                          | .fvarEq _ _ => .ok false st4
                          | .none => .ok false st4
                        match sameHeadStep with
                        | .err st5 => .err st5
                        | .ok true st5 => .ok true st5
                        | .ok false st5 =>
                          let ⟨ua, st5a⟩ := nbeApplyUnfoldInfo infoA a' st5
                          let ⟨ub, st5b⟩ := nbeApplyUnfoldInfo infoB b' st5a
                          nbeDefEq fuel ctx depth true ua ub st5b
                      else
                        let ⟨ua, st4a⟩ := nbeApplyUnfoldInfo infoA a' st4
                        let ⟨ub, st4b⟩ := nbeApplyUnfoldInfo infoB b' st4a
                        nbeDefEq fuel ctx depth true ua ub st4b
                    | none =>
                      if hHeadIsProj b' then
                        match nbeWhnfCore fuel ctx false depth b' st4 with
                        | .err st5 => .err st5
                        | .ok b₂ st5 =>
                          if !hexprEqFO b₂ b' then nbeDefEq fuel ctx depth true a' b₂ st5
                          else
                            let ⟨ua, st5a⟩ := nbeApplyUnfoldInfo infoA a' st5
                            nbeDefEq fuel ctx depth true ua b' st5a
                      else
                        let ⟨ua, st4a⟩ := nbeApplyUnfoldInfo infoA a' st4
                        nbeDefEq fuel ctx depth true ua b' st4a
                  | none =>
                    match nbeUnfoldInfo ctx b' with
                    | some infoB =>
                      if hHeadIsProj a' then
                        match nbeWhnfCore fuel ctx false depth a' st4 with
                        | .err st5 => .err st5
                        | .ok a₂ st5 =>
                          if !hexprEqFO a₂ a' then nbeDefEq fuel ctx depth true a₂ b' st5
                          else
                            let ⟨ub, st5a⟩ := nbeApplyUnfoldInfo infoB b' st5
                            nbeDefEq fuel ctx depth true a' ub st5a
                      else
                        let ⟨ub, st4a⟩ := nbeApplyUnfoldInfo infoB b' st4
                        nbeDefEq fuel ctx depth true a' ub st4a
                    | none =>
                      let hpA := hHeadIsProj a'
                      let hpB := hHeadIsProj b'
                      if !hpA && !hpB then
                        nbeDefEqStuck fuel ctx depth a' b' st4
                      else
                        let projPairRes : NbEBoolRes :=
                          if hpA && hpB then
                            let spA := hCollectAppSpineRev a'
                            let spB := hCollectAppSpineRev b'
                            match spA.fn, spB.fn with
                            | .proj _ _ s₁ i₁ e₁, .proj _ _ s₂ i₂ e₂ =>
                              if keyEqArr s₁ s₂ && Nat.beq i₁ i₂ &&
                                  Nat.beq spA.argsRev.length spB.argsRev.length then
                                match nbeDefEq fuel ctx depth true e₁ e₂ st4 with
                                | .err st5 => .err st5
                                | .ok false st5 => .ok false st5
                                | .ok true st5 =>
                                  match spA.argsRev with
                                  | [] => .ok true st5
                                  | _ :: _ =>
                                    nbeDefEqList fuel ctx depth spA.argsRev spB.argsRev st5
                              else .ok false st4
                            | _, _ => .ok false st4
                          else .ok false st4
                        match projPairRes with
                        | .err st5 => .err st5
                        | .ok true st5 => .ok true st5
                        | .ok false st5 =>
                          let fullA : NbEExprRes :=
                            if hpA then nbeWhnfCore fuel ctx false depth a' st5 else .ok a' st5
                          match fullA with
                          | .err st6 => .err st6
                          | .ok a₂ st6 =>
                            let fullB : NbEExprRes :=
                              if hpB then nbeWhnfCore fuel ctx false depth b' st6 else .ok b' st6
                            match fullB with
                            | .err st7 => .err st7
                            | .ok b₂ st7 =>
                              if hexprEqFO a₂ a' && hexprEqFO b₂ b' then
                                nbeDefEqStuck fuel ctx depth a' b' st7
                              else nbeDefEqCore fuel ctx depth true a₂ b₂ st7 := rfl

theorem step_nbeDefEqCore
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d pi a' b' st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets a' →
      NbEExprOk (envAt st.taskLimit) st.lets b' →
      (expandLets st.lets a'.toExpr).wscopedB d = true →
      (expandLets st.lets b'.toExpr).wscopedB d = true →
      (∀ res st', nbeDefEqCore (fuel + 1) taskCtx d pi a' b' st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets b'.toExpr))) ∧
      (∀ st', nbeDefEqCore (fuel + 1) taskCtx d pi a' b' st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d pi a' b' st hdLe hinv hlim ha hb hwsA hwsB
  have htc' := htc st hlim
  -- Reusable unfold-left / unfold-right / unfold-both helpers
  have hunfL : ∀ (st0 : NbEWorkerState) (infoA : NbEUnfoldInfo),
      NbEWorkerInv ctxF envAt lps st0 → NbERedStep st st0 →
      nbeUnfoldInfo taskCtx a' = some infoA →
      let r := nbeApplyUnfoldInfo infoA a' st0
      (∀ res st', nbeDefEq fuel taskCtx d true r.val b' r.st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets b'.toExpr))) ∧
      (∀ st', nbeDefEq fuel taskCtx d true r.val b' r.st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
    intro st0 infoA hi0 hs0 huA
    have hsp := nbeApplyUnfoldInfo_spec htl (htc st0 (hs0.limEq.trans hlim)) hi0
      (hs0.limEq ▸ hs0.letsEq ▸ ha) (hs0.letsEq ▸ hwsA) huA
    dsimp only at hsp ⊢
    obtain ⟨huaOk, huaWs, hredA, hiA, hsA⟩ := hsp
    have hs0A := hs0.trans hsA
    have hde := ih.defeq d true (nbeApplyUnfoldInfo infoA a' st0).val b' (nbeApplyUnfoldInfo infoA a' st0).st
      hdLe hiA (hs0A.limEq.trans hlim)
      (hsA.limEq ▸ hsA.letsEq ▸ huaOk) (hs0A.limEq ▸ hs0A.letsEq ▸ hb)
      (hsA.letsEq ▸ huaWs) (hs0A.letsEq ▸ hwsB)
    exact ⟨fun res st' h => by
      obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h
      exact ⟨hi', hs0A.trans hs', fun hr =>
        .redL (hs0.limEq ▸ hs0.letsEq ▸ hredA) (hs0A.limEq ▸ hs0A.letsEq ▸ hsem hr)⟩,
      fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs0A.trans hs'⟩⟩
  have hunfR : ∀ (st0 : NbEWorkerState) (infoB : NbEUnfoldInfo),
      NbEWorkerInv ctxF envAt lps st0 → NbERedStep st st0 →
      nbeUnfoldInfo taskCtx b' = some infoB →
      let r := nbeApplyUnfoldInfo infoB b' st0
      (∀ res st', nbeDefEq fuel taskCtx d true a' r.val r.st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets b'.toExpr))) ∧
      (∀ st', nbeDefEq fuel taskCtx d true a' r.val r.st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
    intro st0 infoB hi0 hs0 huB
    have hsp := nbeApplyUnfoldInfo_spec htl (htc st0 (hs0.limEq.trans hlim)) hi0
      (hs0.limEq ▸ hs0.letsEq ▸ hb) (hs0.letsEq ▸ hwsB) huB
    dsimp only at hsp ⊢
    obtain ⟨hubOk, hubWs, hredB, hiB, hsB⟩ := hsp
    have hs0B := hs0.trans hsB
    have hde := ih.defeq d true a' (nbeApplyUnfoldInfo infoB b' st0).val (nbeApplyUnfoldInfo infoB b' st0).st
      hdLe hiB (hs0B.limEq.trans hlim)
      (hs0B.limEq ▸ hs0B.letsEq ▸ ha) (hsB.limEq ▸ hsB.letsEq ▸ hubOk)
      (hs0B.letsEq ▸ hwsA) (hsB.letsEq ▸ hubWs)
    exact ⟨fun res st' h => by
      obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h
      exact ⟨hi', hs0B.trans hs', fun hr =>
        .redR (hs0.limEq ▸ hs0.letsEq ▸ hredB) (hs0B.limEq ▸ hs0B.letsEq ▸ hsem hr)⟩,
      fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs0B.trans hs'⟩⟩
  have hunfBoth : ∀ (st0 : NbEWorkerState) (infoA infoB : NbEUnfoldInfo),
      NbEWorkerInv ctxF envAt lps st0 → NbERedStep st st0 →
      nbeUnfoldInfo taskCtx a' = some infoA → nbeUnfoldInfo taskCtx b' = some infoB →
      let ra := nbeApplyUnfoldInfo infoA a' st0
      let rb := nbeApplyUnfoldInfo infoB b' ra.st
      (∀ res st', nbeDefEq fuel taskCtx d true ra.val rb.val rb.st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets b'.toExpr))) ∧
      (∀ st', nbeDefEq fuel taskCtx d true ra.val rb.val rb.st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
    intro st0 infoA infoB hi0 hs0 huA huB
    have hspA := nbeApplyUnfoldInfo_spec htl (htc st0 (hs0.limEq.trans hlim)) hi0
      (hs0.limEq ▸ hs0.letsEq ▸ ha) (hs0.letsEq ▸ hwsA) huA
    dsimp only at hspA ⊢
    obtain ⟨huaOk, huaWs, hredA, hiA, hsA⟩ := hspA
    have hs0A := hs0.trans hsA
    have hspB := nbeApplyUnfoldInfo_spec htl (htc _ (hs0A.limEq.trans hlim)) hiA
      (hs0A.limEq ▸ hs0A.letsEq ▸ hb) (hs0A.letsEq ▸ hwsB) huB
    dsimp only at hspB ⊢
    obtain ⟨hubOk, hubWs, hredB, hiB, hsB⟩ := hspB
    have hs0AB := hs0A.trans hsB
    have hde := ih.defeq d true (nbeApplyUnfoldInfo infoA a' st0).val
      (nbeApplyUnfoldInfo infoB b' (nbeApplyUnfoldInfo infoA a' st0).st).val
      (nbeApplyUnfoldInfo infoB b' (nbeApplyUnfoldInfo infoA a' st0).st).st
      hdLe hiB (hs0AB.limEq.trans hlim)
      (hsB.limEq ▸ hsB.letsEq ▸ hsA.limEq ▸ hsA.letsEq ▸ huaOk)
      (hsB.limEq ▸ hsB.letsEq ▸ hubOk)
      (hsB.letsEq ▸ hsA.letsEq ▸ huaWs) (hsB.letsEq ▸ hubWs)
    exact ⟨fun res st' h => by
      obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h
      exact ⟨hi', hs0AB.trans hs', fun hr =>
        .redL (hs0.limEq ▸ hs0.letsEq ▸ hredA)
          (.redR (hs0A.limEq ▸ hs0A.letsEq ▸ hredB) (hs0AB.limEq ▸ hs0AB.letsEq ▸ hsem hr))⟩,
      fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs0AB.trans hs'⟩⟩
  rw [nbeDefEqCore_succ]
  by_cases heq : hexprEqFO a' b' = true
  · rw [ite_eq_left heq]
    have hab := hexprEqFO_toExpr heq
    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ => by rw [hab]; exact .refl⟩,
           fun _ h => nomatch h⟩
  · rw [ite_eq_right heq]; dsimp only
    by_cases hlt : Nat.blt (HExpr.clampDepthPair d a' b') d = true
    · rw [ite_eq_left hlt]
      obtain ⟨hkLt, hkLeB, _, _, _, _, _, hwsAK, hwsBK⟩ :=
        clampDepthPair_lt_spec_nbe hdLe ha.1 hb.1 hwsA hwsB hlt
      have hrec := ih.defeqCore (HExpr.clampDepthPair d a' b') pi a' b' st hkLeB hinv hlim ha hb hwsAK hwsBK
      exact ⟨fun res st' h => by
        obtain ⟨hi', hs', hsem⟩ := hrec.1 res st' h
        exact ⟨hi', hs', fun hr => defEq_lift_depth htc'.envWF (Nat.le_of_lt hkLt) hwsAK hwsBK (hsem hr)⟩,
        hrec.2⟩
    · rw [ite_eq_right hlt]
      let piRes : ProofFastResult :=
        if pi && !hExprQuickPair a' b' then
          if hHasNoLetFVar a' && hHasNoLetFVar b' then hProofFastPair taskCtx a' b' else .slow
        else .no
      have hpropSpec :
          let r : NbEBoolRes :=
            if proofFastIsYesFO piRes then NbEBoolRes.ok true st
            else if proofFastIsNoFO piRes then .ok false st
            else nbePropIrrel fuel taskCtx d a' b' st
          (∀ ok1 st1, r = .ok ok1 st1 →
            NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st st1 ∧
            (ok1 = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets b'.toExpr))) ∧
          (∀ st1, r = .err st1 → NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st st1) := by
        dsimp only
        by_cases hy : proofFastIsYesFO piRes = true
        · rw [ite_eq_left hy]
          have hpfYes : hHasNoLetFVar a' = true ∧ hHasNoLetFVar b' = true ∧ hProofFastPair taskCtx a' b' = .yes := by
            by_cases h1 : (pi && !hExprQuickPair a' b') = true
            · simp only [piRes, h1, ↓reduceIte] at hy
              by_cases h2 : (hHasNoLetFVar a' && hHasNoLetFVar b') = true
              · simp only [h2, ↓reduceIte] at hy
                simp only [Bool.and_eq_true] at h2
                refine ⟨h2.1, h2.2, ?_⟩
                cases hp : hProofFastPair taskCtx a' b' <;> simp [hp, proofFastIsYesFO] at hy ⊢
              · simp only [h2, Bool.false_eq_true, ↓reduceIte, proofFastIsYesFO] at hy
            · simp only [piRes, h1, Bool.false_eq_true, ↓reduceIte, proofFastIsYesFO] at hy
          have hexpA := expandLets_of_hHasNoLetFVar st.lets ha.1 hpfYes.1
          have hexpB := expandLets_of_hHasNoLetFVar st.lets hb.1 hpfYes.2.1
          obtain ⟨hpa, hpb⟩ := hProofFastPair_yes htc'.agree htc'.envWF (hexpA ▸ ha.2.2) (hexpB ▸ hb.2.2) hpfYes.2.2
          exact ⟨fun ok1 st1 h => by
            obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
            exact ⟨hinv, .refl _, fun _ => by rw [hexpA, hexpB]; exact .proofFast hpa hpb⟩,
            fun _ h => nomatch h⟩
        · rw [ite_eq_right hy]
          by_cases hn : proofFastIsNoFO piRes = true
          · rw [ite_eq_left hn]
            exact ⟨fun ok1 st1 h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
                   fun _ h => nomatch h⟩
          · rw [ite_eq_right hn]
            exact ih.propIrrel d a' b' st hdLe hinv hlim ha hb hwsA hwsB
      cases hrP : (if proofFastIsYesFO piRes = true then NbEBoolRes.ok true st
          else if proofFastIsNoFO piRes = true then NbEBoolRes.ok false st
          else nbePropIrrel fuel taskCtx d a' b' st) with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hpropSpec.2 st1 hrP
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
      | ok bP st1 =>
        obtain ⟨hi1, hs1, hdeP⟩ := hpropSpec.1 bP st1 hrP
        cases bP with
        | true =>
          dsimp only
          exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ => hdeP rfl⟩,
                 fun _ h => nomatch h⟩
        | false =>
          dsimp only
          have hredL :
              let redL : NbEOptRes :=
                if hIsNatRedCandidate a' && (Nat.beq (HExpr.fvarBound a') 0 || !hHasNoLetFVar a') then
                  nbeReduceNat fuel taskCtx d a' st1
                else .ok none st1
              (∀ opt st2, redL = .ok opt st2 →
                NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2 ∧
                ∀ a₂, opt = some a₂ →
                  NbEExprOk (envAt st.taskLimit) st.lets a₂ ∧
                  (expandLets st.lets a₂.toExpr).wscopedB d = true ∧
                  Red (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets a₂.toExpr)) ∧
              (∀ st2, redL = .err st2 → NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2) := by
            dsimp only
            by_cases hcL : (hIsNatRedCandidate a' && (Nat.beq (HExpr.fvarBound a') 0 || !hHasNoLetFVar a')) = true
            · rw [ite_eq_left hcL]
              have h := ih.reduceNat d a' st1 hdLe hi1 (hs1.limEq.trans hlim)
                (hs1.limEq ▸ hs1.letsEq ▸ ha) (hs1.letsEq ▸ hwsA)
              exact ⟨fun opt st2 hr => by
                obtain ⟨hi2, hs2, hopt⟩ := h.1 opt st2 hr
                exact ⟨hi2, hs2, fun a₂ ha₂ => hs1.limEq ▸ hs1.letsEq ▸ hopt a₂ ha₂⟩, h.2⟩
            · rw [ite_eq_right hcL]
              exact ⟨fun opt st2 hr => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj hr.symm; exact ⟨hi1, .refl _, fun _ ho => nomatch ho⟩,
                     fun _ hr => nomatch hr⟩
          cases hrL : (if (hIsNatRedCandidate a' && (Nat.beq (HExpr.fvarBound a') 0 || !hHasNoLetFVar a')) = true then
              nbeReduceNat fuel taskCtx d a' st1 else NbEOptRes.ok none st1) with
          | err st2 =>
            dsimp only; obtain ⟨hi2, hs2⟩ := hredL.2 st2 hrL
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
          | ok optL st2 =>
            obtain ⟨hi2, hs2, hoptL⟩ := hredL.1 optL st2 hrL
            have hs02 := hs1.trans hs2
            cases optL with
            | some a₂ =>
              dsimp only
              obtain ⟨ha2Ok, ha2Ws, hredA2⟩ := hoptL a₂ rfl
              by_cases hlit : hExprIsLit a₂ = true
              · rw [ite_eq_left hlit]
                have hde := ih.defeqCore d true a₂ b' st2 hdLe hi2 (hs02.limEq.trans hlim)
                  (hs02.limEq ▸ hs02.letsEq ▸ ha2Ok) (hs02.limEq ▸ hs02.letsEq ▸ hb)
                  (hs02.letsEq ▸ ha2Ws) (hs02.letsEq ▸ hwsB)
                exact ⟨fun res st' h => by
                  obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h
                  exact ⟨hi', hs02.trans hs', fun hr => .redL hredA2 (hs02.limEq ▸ hs02.letsEq ▸ hsem hr)⟩,
                  fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs02.trans hs'⟩⟩
              · rw [ite_eq_right hlit]
                have hwc := ih.whnfCore true d a₂ st2 hdLe hi2 (hs02.limEq.trans hlim)
                  (hs02.limEq ▸ hs02.letsEq ▸ ha2Ok) (hs02.letsEq ▸ ha2Ws)
                cases hr3 : nbeWhnfCore fuel taskCtx true d a₂ st2 with
                | err st3 =>
                  dsimp only; obtain ⟨hi3, hs3⟩ := hwc.2 st3 hr3
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
                | ok a₂' st3 =>
                  dsimp only; obtain ⟨hi3, hs3, ha2'Ok, ha2'Ws, hredA2'⟩ := hwc.1 a₂' st3 hr3
                  have hs03 := hs02.trans hs3
                  have hde := ih.defeqCore d true a₂' b' st3 hdLe hi3 (hs03.limEq.trans hlim)
                    (hs3.limEq ▸ hs3.letsEq ▸ ha2'Ok) (hs03.limEq ▸ hs03.letsEq ▸ hb)
                    (hs3.letsEq ▸ ha2'Ws) (hs03.letsEq ▸ hwsB)
                  exact ⟨fun res st' h => by
                    obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h
                    exact ⟨hi', hs03.trans hs', fun hr =>
                      .redL (.trans hredA2 (hs02.limEq ▸ hs02.letsEq ▸ hredA2')) (hs03.limEq ▸ hs03.letsEq ▸ hsem hr)⟩,
                    fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs03.trans hs'⟩⟩
            | none =>
              dsimp only
              have hredR :
                  let redR : NbEOptRes :=
                    if hIsNatRedCandidate b' && (Nat.beq (HExpr.fvarBound b') 0 || !hHasNoLetFVar b') then
                      nbeReduceNat fuel taskCtx d b' st2
                    else .ok none st2
                  (∀ opt st3, redR = .ok opt st3 →
                    NbEWorkerInv ctxF envAt lps st3 ∧ NbERedStep st2 st3 ∧
                    ∀ b₂, opt = some b₂ →
                      NbEExprOk (envAt st.taskLimit) st.lets b₂ ∧
                      (expandLets st.lets b₂.toExpr).wscopedB d = true ∧
                      Red (envAt st.taskLimit) d (expandLets st.lets b'.toExpr) (expandLets st.lets b₂.toExpr)) ∧
                  (∀ st3, redR = .err st3 → NbEWorkerInv ctxF envAt lps st3 ∧ NbERedStep st2 st3) := by
                dsimp only
                by_cases hcR : (hIsNatRedCandidate b' && (Nat.beq (HExpr.fvarBound b') 0 || !hHasNoLetFVar b')) = true
                · rw [ite_eq_left hcR]
                  have h := ih.reduceNat d b' st2 hdLe hi2 (hs02.limEq.trans hlim)
                    (hs02.limEq ▸ hs02.letsEq ▸ hb) (hs02.letsEq ▸ hwsB)
                  exact ⟨fun opt st3 hr => by
                    obtain ⟨hi3, hs3, hopt⟩ := h.1 opt st3 hr
                    exact ⟨hi3, hs3, fun b₂ hb₂ => hs02.limEq ▸ hs02.letsEq ▸ hopt b₂ hb₂⟩, h.2⟩
                · rw [ite_eq_right hcR]
                  exact ⟨fun opt st3 hr => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj hr.symm; exact ⟨hi2, .refl _, fun _ ho => nomatch ho⟩,
                         fun _ hr => nomatch hr⟩
              cases hrR : (if (hIsNatRedCandidate b' && (Nat.beq (HExpr.fvarBound b') 0 || !hHasNoLetFVar b')) = true then
                  nbeReduceNat fuel taskCtx d b' st2 else NbEOptRes.ok none st2) with
              | err st3 =>
                dsimp only; obtain ⟨hi3, hs3⟩ := hredR.2 st3 hrR
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
              | ok optR st3 =>
                obtain ⟨hi3, hs3, hoptR⟩ := hredR.1 optR st3 hrR
                have hs03 := hs02.trans hs3
                cases optR with
                | some b₂ =>
                  dsimp only
                  obtain ⟨hb2Ok, hb2Ws, hredB2⟩ := hoptR b₂ rfl
                  by_cases hlit : hExprIsLit b₂ = true
                  · rw [ite_eq_left hlit]
                    have hde := ih.defeqCore d true a' b₂ st3 hdLe hi3 (hs03.limEq.trans hlim)
                      (hs03.limEq ▸ hs03.letsEq ▸ ha) (hs03.limEq ▸ hs03.letsEq ▸ hb2Ok)
                      (hs03.letsEq ▸ hwsA) (hs03.letsEq ▸ hb2Ws)
                    exact ⟨fun res st' h => by
                      obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h
                      exact ⟨hi', hs03.trans hs', fun hr => .redR hredB2 (hs03.limEq ▸ hs03.letsEq ▸ hsem hr)⟩,
                      fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs03.trans hs'⟩⟩
                  · rw [ite_eq_right hlit]
                    have hwc := ih.whnfCore true d b₂ st3 hdLe hi3 (hs03.limEq.trans hlim)
                      (hs03.limEq ▸ hs03.letsEq ▸ hb2Ok) (hs03.letsEq ▸ hb2Ws)
                    cases hr4 : nbeWhnfCore fuel taskCtx true d b₂ st3 with
                    | err st4 =>
                      dsimp only; obtain ⟨hi4, hs4⟩ := hwc.2 st4 hr4
                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi4, hs03.trans hs4⟩⟩
                    | ok b₂' st4 =>
                      dsimp only; obtain ⟨hi4, hs4, hb2'Ok, hb2'Ws, hredB2'⟩ := hwc.1 b₂' st4 hr4
                      have hs04 := hs03.trans hs4
                      have hde := ih.defeqCore d true a' b₂' st4 hdLe hi4 (hs04.limEq.trans hlim)
                        (hs04.limEq ▸ hs04.letsEq ▸ ha) (hs4.limEq ▸ hs4.letsEq ▸ hb2'Ok)
                        (hs04.letsEq ▸ hwsA) (hs4.letsEq ▸ hb2'Ws)
                      exact ⟨fun res st' h => by
                        obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h
                        exact ⟨hi', hs04.trans hs', fun hr =>
                          .redR (.trans hredB2 (hs03.limEq ▸ hs03.letsEq ▸ hredB2')) (hs04.limEq ▸ hs04.letsEq ▸ hsem hr)⟩,
                        fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs04.trans hs'⟩⟩
                | none =>
                  dsimp only
                  have hoffSpec :
                      let offStep : NbEBoolRes :=
                        if hHasNoLetFVar a' && hHasNoLetFVar b' then
                          match hMatchNatOffsetPair a' b' with
                          | .none => .ok false st3
                          | .eq ba bb needsAdd =>
                            if taskCtx.hasNat && (!needsAdd || hNatAddTyOk taskCtx) then
                              nbeDefEq fuel taskCtx d true ba bb st3
                            else .ok false st3
                          | .zeroL ba =>
                            if taskCtx.hasNat && hNatAddTyOk taskCtx then nbeDefEq fuel taskCtx d true ba b' st3
                            else .ok false st3
                          | .zeroR bb =>
                            if taskCtx.hasNat && hNatAddTyOk taskCtx then nbeDefEq fuel taskCtx d true a' bb st3
                            else .ok false st3
                        else .ok false st3
                      (∀ ok4 st4, offStep = .ok ok4 st4 →
                        NbEWorkerInv ctxF envAt lps st4 ∧ NbERedStep st3 st4 ∧
                        (ok4 = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets b'.toExpr))) ∧
                      (∀ st4, offStep = .err st4 → NbEWorkerInv ctxF envAt lps st4 ∧ NbERedStep st3 st4) := by
                    dsimp only
                    by_cases hnl : (hHasNoLetFVar a' && hHasNoLetFVar b') = true
                    · rw [ite_eq_left hnl]
                      simp only [Bool.and_eq_true] at hnl
                      have hmo := nbeMatchNatOffsetPair_spec htc'.agree ha hb hwsA hwsB hnl.1 hnl.2
                      cases hm : hMatchNatOffsetPair a' b' with
                      | none =>
                        dsimp only
                        exact ⟨fun ok4 st4 h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi3, .refl _, fun hf => nomatch hf⟩,
                               fun _ h => nomatch h⟩
                      | eq ba bb needsAdd =>
                        rw [hm] at hmo; dsimp only at hmo ⊢
                        by_cases hcond : (taskCtx.hasNat && (!needsAdd || hNatAddTyOk taskCtx)) = true
                        · rw [ite_eq_left hcond]
                          simp only [Bool.and_eq_true] at hcond
                          obtain ⟨hbaOk, hbbOk, hbaWs, hbbWs, hlift⟩ := hmo hcond.1 hcond.2
                          have hde := ih.defeq d true ba bb st3 hdLe hi3 (hs03.limEq.trans hlim)
                            (hs03.limEq ▸ hs03.letsEq ▸ hbaOk) (hs03.limEq ▸ hs03.letsEq ▸ hbbOk)
                            (hs03.letsEq ▸ hbaWs) (hs03.letsEq ▸ hbbWs)
                          exact ⟨fun ok4 st4 h => by
                            obtain ⟨hi4, hs4, hsem⟩ := hde.1 ok4 st4 h
                            exact ⟨hi4, hs4, fun hr => hlift (hs03.limEq ▸ hs03.letsEq ▸ hsem hr)⟩, hde.2⟩
                        · rw [ite_eq_right hcond]
                          exact ⟨fun ok4 st4 h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi3, .refl _, fun hf => nomatch hf⟩,
                                 fun _ h => nomatch h⟩
                      | zeroL ba =>
                        rw [hm] at hmo; dsimp only at hmo ⊢
                        by_cases hcond : (taskCtx.hasNat && hNatAddTyOk taskCtx) = true
                        · rw [ite_eq_left hcond]
                          simp only [Bool.and_eq_true] at hcond
                          obtain ⟨hbaOk, hbaWs, hredA⟩ := hmo hcond.1 hcond.2
                          have hde := ih.defeq d true ba b' st3 hdLe hi3 (hs03.limEq.trans hlim)
                            (hs03.limEq ▸ hs03.letsEq ▸ hbaOk) (hs03.limEq ▸ hs03.letsEq ▸ hb)
                            (hs03.letsEq ▸ hbaWs) (hs03.letsEq ▸ hwsB)
                          exact ⟨fun ok4 st4 h => by
                            obtain ⟨hi4, hs4, hsem⟩ := hde.1 ok4 st4 h
                            exact ⟨hi4, hs4, fun hr => .redL hredA (hs03.limEq ▸ hs03.letsEq ▸ hsem hr)⟩, hde.2⟩
                        · rw [ite_eq_right hcond]
                          exact ⟨fun ok4 st4 h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi3, .refl _, fun hf => nomatch hf⟩,
                                 fun _ h => nomatch h⟩
                      | zeroR bb =>
                        rw [hm] at hmo; dsimp only at hmo ⊢
                        by_cases hcond : (taskCtx.hasNat && hNatAddTyOk taskCtx) = true
                        · rw [ite_eq_left hcond]
                          simp only [Bool.and_eq_true] at hcond
                          obtain ⟨hbbOk, hbbWs, hredB⟩ := hmo hcond.1 hcond.2
                          have hde := ih.defeq d true a' bb st3 hdLe hi3 (hs03.limEq.trans hlim)
                            (hs03.limEq ▸ hs03.letsEq ▸ ha) (hs03.limEq ▸ hs03.letsEq ▸ hbbOk)
                            (hs03.letsEq ▸ hwsA) (hs03.letsEq ▸ hbbWs)
                          exact ⟨fun ok4 st4 h => by
                            obtain ⟨hi4, hs4, hsem⟩ := hde.1 ok4 st4 h
                            exact ⟨hi4, hs4, fun hr => .redR hredB (hs03.limEq ▸ hs03.letsEq ▸ hsem hr)⟩, hde.2⟩
                        · rw [ite_eq_right hcond]
                          exact ⟨fun ok4 st4 h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi3, .refl _, fun hf => nomatch hf⟩,
                                 fun _ h => nomatch h⟩
                    · rw [ite_eq_right hnl]
                      exact ⟨fun ok4 st4 h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi3, .refl _, fun hf => nomatch hf⟩,
                             fun _ h => nomatch h⟩
                  cases hrO : (if (hHasNoLetFVar a' && hHasNoLetFVar b') = true then
                      match hMatchNatOffsetPair a' b' with
                      | .none => NbEBoolRes.ok false st3
                      | .eq ba bb needsAdd =>
                        if taskCtx.hasNat && (!needsAdd || hNatAddTyOk taskCtx) then
                          nbeDefEq fuel taskCtx d true ba bb st3
                        else NbEBoolRes.ok false st3
                      | .zeroL ba =>
                        if taskCtx.hasNat && hNatAddTyOk taskCtx then nbeDefEq fuel taskCtx d true ba b' st3
                        else NbEBoolRes.ok false st3
                      | .zeroR bb =>
                        if taskCtx.hasNat && hNatAddTyOk taskCtx then nbeDefEq fuel taskCtx d true a' bb st3
                        else NbEBoolRes.ok false st3
                      else NbEBoolRes.ok false st3) with
                  | err st4 =>
                    dsimp only; obtain ⟨hi4, hs4⟩ := hoffSpec.2 st4 hrO
                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi4, hs03.trans hs4⟩⟩
                  | ok bO st4 =>
                    obtain ⟨hi4, hs4, hdeO⟩ := hoffSpec.1 bO st4 hrO
                    have hs04 := hs03.trans hs4
                    cases bO with
                    | true =>
                      dsimp only
                      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi4, hs04, fun _ => hdeO rfl⟩,
                             fun _ h => nomatch h⟩
                    | false =>
                      dsimp only
                      -- Lazy `let` zeta handling
                      cases hlA : nbeLetHead? st4.lets a' with
                      | some la =>
                        cases hlB : nbeLetHead? st4.lets b' with
                        | some lb =>
                          dsimp only
                          have hletUnfL : ∀ (stX : NbEWorkerState),
                              NbEWorkerInv ctxF envAt lps stX → NbERedStep st4 stX →
                              let ra := nbeApplyHeadVal la.val a' stX
                              (∀ res st', nbeDefEq fuel taskCtx d true ra.val b' ra.st = .ok res st' →
                                NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
                                (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets b'.toExpr))) ∧
                              (∀ st', nbeDefEq fuel taskCtx d true ra.val b' ra.st = .err st' →
                                NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
                            intro stX hiX hsX
                            have hs0X := hs04.trans hsX
                            have hsp := nbeApplyLetHead_spec hiX (hs0X.limEq ▸ hs0X.letsEq ▸ ha)
                              (hs0X.letsEq ▸ hwsA) (hsX.letsEq.symm ▸ hlA)
                            dsimp only at hsp ⊢
                            obtain ⟨huaOk, huaWs, hredA, hiA, hsA⟩ := hsp
                            have hs0XA := hs0X.trans hsA
                            have hde := ih.defeq d true (nbeApplyHeadVal la.val a' stX).val b'
                              (nbeApplyHeadVal la.val a' stX).st hdLe hiA (hs0XA.limEq.trans hlim)
                              (hsA.limEq ▸ hsA.letsEq ▸ huaOk) (hs0XA.limEq ▸ hs0XA.letsEq ▸ hb)
                              (hsA.letsEq ▸ huaWs) (hs0XA.letsEq ▸ hwsB)
                            exact ⟨fun res st' h => by
                              obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h
                              exact ⟨hi', hs0XA.trans hs', fun hr =>
                                .redL (hs0X.limEq ▸ hs0X.letsEq ▸ hredA) (hs0XA.limEq ▸ hs0XA.letsEq ▸ hsem hr)⟩,
                              fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs0XA.trans hs'⟩⟩
                          by_cases heqi : Nat.beq la.idx lb.idx = true
                          · rw [ite_eq_left heqi]
                            have hsameLet :
                                let sameLetStep : NbEBoolRes :=
                                  match hSameHeadMatch a' b' with
                                  | .fvarEq as bs => nbeDefEqList fuel taskCtx d as bs st4
                                  | _ => .ok false st4
                                (∀ ok5 st5, sameLetStep = .ok ok5 st5 →
                                  NbEWorkerInv ctxF envAt lps st5 ∧ NbERedStep st4 st5 ∧
                                  (ok5 = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets b'.toExpr))) ∧
                                (∀ st5, sameLetStep = .err st5 → NbEWorkerInv ctxF envAt lps st5 ∧ NbERedStep st4 st5) := by
                              dsimp only
                              have hsm := nbeSameHeadMatch_spec (env := envAt st.taskLimit) (lts := st.lets) (d := d) ha hb hwsA hwsB
                              cases hsh : hSameHeadMatch a' b' with
                              | fvarEq as bs =>
                                rw [hsh] at hsm; dsimp only at hsm ⊢
                                have hl := ih.defEqList d as bs st4 hdLe hi4 (hs04.limEq.trans hlim)
                                  (fun x hx => hs04.limEq ▸ hs04.letsEq ▸ hsm.1 x hx)
                                  (fun x hx => hs04.limEq ▸ hs04.letsEq ▸ hsm.2.1 x hx)
                                exact ⟨fun ok5 st5 h => by
                                  obtain ⟨hi5, hs5, hdl⟩ := hl.1 ok5 st5 h
                                  exact ⟨hi5, hs5, fun hr => hsm.2.2 (hs04.limEq ▸ hs04.letsEq ▸ hdl hr)⟩, hl.2⟩
                              | constEq _ _ _ _ | none =>
                                dsimp only
                                exact ⟨fun ok5 st5 h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi4, .refl _, fun hf => nomatch hf⟩,
                                       fun _ h => nomatch h⟩
                            cases hrSL : (match hSameHeadMatch a' b' with
                                | .fvarEq as bs => nbeDefEqList fuel taskCtx d as bs st4
                                | _ => NbEBoolRes.ok false st4) with
                            | err st5 =>
                              dsimp only; obtain ⟨hi5, hs5⟩ := hsameLet.2 st5 hrSL
                              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi5, hs04.trans hs5⟩⟩
                            | ok bSL st5 =>
                              obtain ⟨hi5, hs5, hdeSL⟩ := hsameLet.1 bSL st5 hrSL
                              have hs05 := hs04.trans hs5
                              cases bSL with
                              | true =>
                                dsimp only
                                exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi5, hs05, fun _ => hdeSL rfl⟩,
                                       fun _ h => nomatch h⟩
                              | false =>
                                dsimp only
                                have hspA := nbeApplyLetHead_spec hi5 (hs05.limEq ▸ hs05.letsEq ▸ ha)
                                  (hs05.letsEq ▸ hwsA) (hs5.letsEq.symm ▸ hlA)
                                cases hrA : nbeApplyHeadVal la.val a' st5 with
                                | mk ua st5a =>
                                  rw [hrA] at hspA; dsimp only at hspA ⊢
                                  obtain ⟨huaOk, huaWs, hredA, hi5a, hs5a⟩ := hspA
                                  have hs05a := hs05.trans hs5a
                                  have hspB := nbeApplyLetHead_spec hi5a (hs05a.limEq ▸ hs05a.letsEq ▸ hb)
                                    (hs05a.letsEq ▸ hwsB) ((hs5.trans hs5a).letsEq.symm ▸ hlB)
                                  cases hrB : nbeApplyHeadVal lb.val b' st5a with
                                  | mk ub st5b =>
                                    rw [hrB] at hspB; dsimp only at hspB ⊢
                                    obtain ⟨hubOk, hubWs, hredB, hi5b, hs5b⟩ := hspB
                                    have hs05b := hs05a.trans hs5b
                                    have hde := ih.defeq d true ua ub st5b hdLe hi5b (hs05b.limEq.trans hlim)
                                      (hs5b.limEq ▸ hs5b.letsEq ▸ hs5a.limEq ▸ hs5a.letsEq ▸ huaOk)
                                      (hs5b.limEq ▸ hs5b.letsEq ▸ hubOk)
                                      (hs5b.letsEq ▸ hs5a.letsEq ▸ huaWs) (hs5b.letsEq ▸ hubWs)
                                    exact ⟨fun res st' h => by
                                      obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h
                                      exact ⟨hi', hs05b.trans hs', fun hr =>
                                        .redL (hs05.limEq ▸ hs05.letsEq ▸ hredA)
                                          (.redR (hs05a.limEq ▸ hs05a.letsEq ▸ hredB) (hs05b.limEq ▸ hs05b.letsEq ▸ hsem hr))⟩,
                                      fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs05b.trans hs'⟩⟩
                          · rw [ite_eq_right heqi]
                            by_cases hgt : Nat.blt lb.idx la.idx = true
                            · rw [ite_eq_left hgt]
                              have h := hletUnfL st4 hi4 (.refl _)
                              cases hrA : nbeApplyHeadVal la.val a' st4 with
                              | mk ua st4a => rw [hrA] at h; dsimp only at h ⊢; exact h
                            · rw [ite_eq_right hgt]
                              have hspB := nbeApplyLetHead_spec hi4 (hs04.limEq ▸ hs04.letsEq ▸ hb)
                                (hs04.letsEq ▸ hwsB) hlB
                              cases hrB : nbeApplyHeadVal lb.val b' st4 with
                              | mk ub st4a =>
                                rw [hrB] at hspB; dsimp only at hspB ⊢
                                obtain ⟨hubOk, hubWs, hredB, hi4a, hs4a⟩ := hspB
                                have hs04a := hs04.trans hs4a
                                have hde := ih.defeq d true a' ub st4a hdLe hi4a (hs04a.limEq.trans hlim)
                                  (hs04a.limEq ▸ hs04a.letsEq ▸ ha) (hs4a.limEq ▸ hs4a.letsEq ▸ hubOk)
                                  (hs04a.letsEq ▸ hwsA) (hs4a.letsEq ▸ hubWs)
                                exact ⟨fun res st' h => by
                                  obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h
                                  exact ⟨hi', hs04a.trans hs', fun hr =>
                                    .redR (hs04.limEq ▸ hs04.letsEq ▸ hredB) (hs04a.limEq ▸ hs04a.letsEq ▸ hsem hr)⟩,
                                  fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs04a.trans hs'⟩⟩
                        | none =>
                          dsimp only
                          have hspA := nbeApplyLetHead_spec hi4 (hs04.limEq ▸ hs04.letsEq ▸ ha)
                            (hs04.letsEq ▸ hwsA) hlA
                          cases hrA : nbeApplyHeadVal la.val a' st4 with
                          | mk ua st4a =>
                            rw [hrA] at hspA; dsimp only at hspA ⊢
                            obtain ⟨huaOk, huaWs, hredA, hi4a, hs4a⟩ := hspA
                            have hs04a := hs04.trans hs4a
                            have hde := ih.defeq d true ua b' st4a hdLe hi4a (hs04a.limEq.trans hlim)
                              (hs4a.limEq ▸ hs4a.letsEq ▸ huaOk) (hs04a.limEq ▸ hs04a.letsEq ▸ hb)
                              (hs4a.letsEq ▸ huaWs) (hs04a.letsEq ▸ hwsB)
                            exact ⟨fun res st' h => by
                              obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h
                              exact ⟨hi', hs04a.trans hs', fun hr =>
                                .redL (hs04.limEq ▸ hs04.letsEq ▸ hredA) (hs04a.limEq ▸ hs04a.letsEq ▸ hsem hr)⟩,
                              fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs04a.trans hs'⟩⟩
                      | none =>
                        cases hlB : nbeLetHead? st4.lets b' with
                        | some lb =>
                          dsimp only
                          have hspB := nbeApplyLetHead_spec hi4 (hs04.limEq ▸ hs04.letsEq ▸ hb)
                            (hs04.letsEq ▸ hwsB) hlB
                          cases hrB : nbeApplyHeadVal lb.val b' st4 with
                          | mk ub st4a =>
                            rw [hrB] at hspB; dsimp only at hspB ⊢
                            obtain ⟨hubOk, hubWs, hredB, hi4a, hs4a⟩ := hspB
                            have hs04a := hs04.trans hs4a
                            have hde := ih.defeq d true a' ub st4a hdLe hi4a (hs04a.limEq.trans hlim)
                              (hs04a.limEq ▸ hs04a.letsEq ▸ ha) (hs4a.limEq ▸ hs4a.letsEq ▸ hubOk)
                              (hs04a.letsEq ▸ hwsA) (hs4a.letsEq ▸ hubWs)
                            exact ⟨fun res st' h => by
                              obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h
                              exact ⟨hi', hs04a.trans hs', fun hr =>
                                .redR (hs04.limEq ▸ hs04.letsEq ▸ hredB) (hs04a.limEq ▸ hs04a.letsEq ▸ hsem hr)⟩,
                              fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs04a.trans hs'⟩⟩
                        | none =>
                          dsimp only
                          -- Standard lazy delta + Proof-Blanked same-head regular congruence
                          cases huA : nbeUnfoldInfo taskCtx a' with
                          | some infoA =>
                            dsimp only
                            cases huB : nbeUnfoldInfo taskCtx b' with
                            | some infoB =>
                              dsimp only
                              by_cases hlt1 : reducibilityHintLtFO infoB.hint infoA.hint = true
                              · rw [ite_eq_left hlt1]
                                have h := hunfL st4 infoA hi4 hs04 huA
                                cases hrA : nbeApplyUnfoldInfo infoA a' st4 with
                                | mk ua st4a => rw [hrA] at h; dsimp only at h ⊢; exact h
                              · rw [ite_eq_right hlt1]
                                by_cases hlt2 : reducibilityHintLtFO infoA.hint infoB.hint = true
                                · rw [ite_eq_left hlt2]
                                  have h := hunfR st4 infoB hi4 hs04 huB
                                  cases hrB : nbeApplyUnfoldInfo infoB b' st4 with
                                  | mk ub st4a => rw [hrB] at h; dsimp only at h ⊢; exact h
                                · rw [ite_eq_right hlt2]
                                  by_cases hsr : (reducibilityHintSameRegularFO infoA.hint infoB.hint &&
                                      keyEqArr infoA.key infoB.key) = true
                                  · rw [ite_eq_left hsr]
                                    have hshSpec :
                                        let sameHeadStep : NbEBoolRes :=
                                          match hSameHeadMatch a' b' with
                                          | .constEq us us' asRev bsRev =>
                                            match nbeIsEquivLvlList fuel us us' st4 with
                                            | .err st4a => .ok false st4a
                                            | .ok true st4a =>
                                              nbeDefEqConstSpineMasked fuel taskCtx d infoA.key us asRev bsRev st4a
                                            | .ok false st4a => .ok false st4a
                                          | .fvarEq _ _ => .ok false st4
                                          | .none => .ok false st4
                                        (∀ ok5 st5, sameHeadStep = .ok ok5 st5 →
                                          NbEWorkerInv ctxF envAt lps st5 ∧ NbERedStep st4 st5 ∧
                                          (ok5 = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets b'.toExpr))) ∧
                                        (∀ st5, sameHeadStep = .err st5 → NbEWorkerInv ctxF envAt lps st5 ∧ NbERedStep st4 st5) := by
                                      dsimp only
                                      have hsm := nbeSameHeadMatch_spec (env := envAt st.taskLimit) (lts := st.lets) (d := d) ha hb hwsA hwsB
                                      cases hsh : hSameHeadMatch a' b' with
                                      | constEq us us' asRev bsRev =>
                                        rw [hsh] at hsm; dsimp only at hsm ⊢
                                        have hlvl := nbeIsEquivLvlList_sound (fuel := fuel) (us := us) (vs := us') hi4
                                        cases hrL : nbeIsEquivLvlList fuel us us' st4 with
                                        | err st4a =>
                                          dsimp only; obtain ⟨hi4a, hs4a⟩ := hlvl.2 st4a hrL
                                          exact ⟨fun ok5 st5 h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi4a, hs4a, fun hf => nomatch hf⟩,
                                                 fun _ h => nomatch h⟩
                                        | ok bL st4a =>
                                          obtain ⟨hi4a, hs4a, hlvlS⟩ := hlvl.1 bL st4a hrL
                                          cases bL with
                                          | false =>
                                            dsimp only
                                            exact ⟨fun ok5 st5 h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi4a, hs4a, fun hf => nomatch hf⟩,
                                                   fun _ h => nomatch h⟩
                                          | true =>
                                            dsimp only
                                            have hs04a := hs04.trans hs4a
                                            have hsp := ih.defEqConstSpineMasked d infoA.key us asRev bsRev st4a hdLe hi4a
                                              (hs04a.limEq.trans hlim)
                                              (fun x hx => hs04a.limEq ▸ hs04a.letsEq ▸ hsm.1 x hx)
                                              (fun x hx => hs04a.limEq ▸ hs04a.letsEq ▸ hsm.2.1 x hx)
                                            exact ⟨fun ok5 st5 h => by
                                              obtain ⟨hi5, hs5, hdl⟩ := hsp.1 ok5 st5 h
                                              exact ⟨hi5, hs4a.trans hs5, fun hr =>
                                                hsm.2.2 (hlvlS rfl) (hs04a.limEq ▸ hs04a.letsEq ▸ hdl hr)⟩,
                                              fun st5 h => by obtain ⟨hi5, hs5⟩ := hsp.2 st5 h; exact ⟨hi5, hs4a.trans hs5⟩⟩
                                      | fvarEq _ _ | none =>
                                        dsimp only
                                        exact ⟨fun ok5 st5 h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi4, .refl _, fun hf => nomatch hf⟩,
                                               fun _ h => nomatch h⟩
                                    cases hrSH : (match hSameHeadMatch a' b' with
                                        | .constEq us us' asRev bsRev =>
                                          match nbeIsEquivLvlList fuel us us' st4 with
                                          | NbEBoolRes.err st4a => NbEBoolRes.ok false st4a
                                          | NbEBoolRes.ok true st4a =>
                                            nbeDefEqConstSpineMasked fuel taskCtx d infoA.key us asRev bsRev st4a
                                          | NbEBoolRes.ok false st4a => NbEBoolRes.ok false st4a
                                        | .fvarEq _ _ => NbEBoolRes.ok false st4
                                        | .none => NbEBoolRes.ok false st4) with
                                    | err st5 =>
                                      dsimp only; obtain ⟨hi5, hs5⟩ := hshSpec.2 st5 hrSH
                                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi5, hs04.trans hs5⟩⟩
                                    | ok bSH st5 =>
                                      obtain ⟨hi5, hs5, hdeSH⟩ := hshSpec.1 bSH st5 hrSH
                                      cases bSH with
                                      | true =>
                                        dsimp only
                                        exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi5, hs04.trans hs5, fun _ => hdeSH rfl⟩,
                                               fun _ h => nomatch h⟩
                                      | false =>
                                        dsimp only
                                        have h := hunfBoth st5 infoA infoB hi5 (hs04.trans hs5) huA huB
                                        cases hrA : nbeApplyUnfoldInfo infoA a' st5 with
                                        | mk ua st5a =>
                                          rw [hrA] at h; dsimp only at h ⊢
                                          cases hrB : nbeApplyUnfoldInfo infoB b' st5a with
                                          | mk ub st5b => rw [hrB] at h; dsimp only at h ⊢; exact h
                                  · rw [ite_eq_right hsr]
                                    have h := hunfBoth st4 infoA infoB hi4 hs04 huA huB
                                    cases hrA : nbeApplyUnfoldInfo infoA a' st4 with
                                    | mk ua st4a =>
                                      rw [hrA] at h; dsimp only at h ⊢
                                      cases hrB : nbeApplyUnfoldInfo infoB b' st4a with
                                      | mk ub st4b => rw [hrB] at h; dsimp only at h ⊢; exact h
                            | none =>
                              dsimp only
                              by_cases hpB : hHeadIsProj b' = true
                              · rw [ite_eq_left hpB]
                                have hwc := ih.whnfCore false d b' st4 hdLe hi4 (hs04.limEq.trans hlim)
                                  (hs04.limEq ▸ hs04.letsEq ▸ hb) (hs04.letsEq ▸ hwsB)
                                cases hr5 : nbeWhnfCore fuel taskCtx false d b' st4 with
                                | err st5 =>
                                  dsimp only; obtain ⟨hi5, hs5⟩ := hwc.2 st5 hr5
                                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi5, hs04.trans hs5⟩⟩
                                | ok b₂ st5 =>
                                  dsimp only; obtain ⟨hi5, hs5, hb2Ok, hb2Ws, hredB2⟩ := hwc.1 b₂ st5 hr5
                                  have hs05 := hs04.trans hs5
                                  by_cases hne : (!hexprEqFO b₂ b') = true
                                  · rw [ite_eq_left hne]
                                    have hde := ih.defeq d true a' b₂ st5 hdLe hi5 (hs05.limEq.trans hlim)
                                      (hs05.limEq ▸ hs05.letsEq ▸ ha) (hs5.limEq ▸ hs5.letsEq ▸ hb2Ok)
                                      (hs05.letsEq ▸ hwsA) (hs5.letsEq ▸ hb2Ws)
                                    exact ⟨fun res st' h => by
                                      obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h
                                      exact ⟨hi', hs05.trans hs', fun hr =>
                                        .redR (hs04.limEq ▸ hs04.letsEq ▸ hredB2) (hs05.limEq ▸ hs05.letsEq ▸ hsem hr)⟩,
                                      fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs05.trans hs'⟩⟩
                                  · rw [ite_eq_right hne]
                                    have h := hunfL st5 infoA hi5 hs05 huA
                                    cases hrA : nbeApplyUnfoldInfo infoA a' st5 with
                                    | mk ua st5a => rw [hrA] at h; dsimp only at h ⊢; exact h
                              · rw [ite_eq_right hpB]
                                have h := hunfL st4 infoA hi4 hs04 huA
                                cases hrA : nbeApplyUnfoldInfo infoA a' st4 with
                                | mk ua st4a => rw [hrA] at h; dsimp only at h ⊢; exact h
                          | none =>
                            dsimp only
                            cases huB : nbeUnfoldInfo taskCtx b' with
                            | some infoB =>
                              dsimp only
                              by_cases hpA : hHeadIsProj a' = true
                              · rw [ite_eq_left hpA]
                                have hwc := ih.whnfCore false d a' st4 hdLe hi4 (hs04.limEq.trans hlim)
                                  (hs04.limEq ▸ hs04.letsEq ▸ ha) (hs04.letsEq ▸ hwsA)
                                cases hr5 : nbeWhnfCore fuel taskCtx false d a' st4 with
                                | err st5 =>
                                  dsimp only; obtain ⟨hi5, hs5⟩ := hwc.2 st5 hr5
                                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi5, hs04.trans hs5⟩⟩
                                | ok a₂ st5 =>
                                  dsimp only; obtain ⟨hi5, hs5, ha2Ok, ha2Ws, hredA2⟩ := hwc.1 a₂ st5 hr5
                                  have hs05 := hs04.trans hs5
                                  by_cases hne : (!hexprEqFO a₂ a') = true
                                  · rw [ite_eq_left hne]
                                    have hde := ih.defeq d true a₂ b' st5 hdLe hi5 (hs05.limEq.trans hlim)
                                      (hs5.limEq ▸ hs5.letsEq ▸ ha2Ok) (hs05.limEq ▸ hs05.letsEq ▸ hb)
                                      (hs5.letsEq ▸ ha2Ws) (hs05.letsEq ▸ hwsB)
                                    exact ⟨fun res st' h => by
                                      obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h
                                      exact ⟨hi', hs05.trans hs', fun hr =>
                                        .redL (hs04.limEq ▸ hs04.letsEq ▸ hredA2) (hs05.limEq ▸ hs05.letsEq ▸ hsem hr)⟩,
                                      fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs05.trans hs'⟩⟩
                                  · rw [ite_eq_right hne]
                                    have h := hunfR st5 infoB hi5 hs05 huB
                                    cases hrB : nbeApplyUnfoldInfo infoB b' st5 with
                                    | mk ub st5a => rw [hrB] at h; dsimp only at h ⊢; exact h
                              · rw [ite_eq_right hpA]
                                have h := hunfR st4 infoB hi4 hs04 huB
                                cases hrB : nbeApplyUnfoldInfo infoB b' st4 with
                                | mk ub st4a => rw [hrB] at h; dsimp only at h ⊢; exact h
                            | none =>
                              dsimp only
                              by_cases hnp : (!(hHeadIsProj a') && !(hHeadIsProj b')) = true
                              · rw [ite_eq_left hnp]
                                have hst := ih.defeqStuck d a' b' st4 hdLe hi4 (hs04.limEq.trans hlim)
                                  (hs04.limEq ▸ hs04.letsEq ▸ ha) (hs04.limEq ▸ hs04.letsEq ▸ hb)
                                  (hs04.letsEq ▸ hwsA) (hs04.letsEq ▸ hwsB) hlA hlB
                                exact ⟨fun res st' h => by
                                  obtain ⟨hi', hs', hsem⟩ := hst.1 res st' h
                                  exact ⟨hi', hs04.trans hs', fun hr => hs04.limEq ▸ hs04.letsEq ▸ hsem hr⟩,
                                  fun st' h => by obtain ⟨hi', hs'⟩ := hst.2 st' h; exact ⟨hi', hs04.trans hs'⟩⟩
                              · rw [ite_eq_right hnp]
                                have hprojPair :
                                    let projPairRes : NbEBoolRes :=
                                      if hHeadIsProj a' && hHeadIsProj b' then
                                        let spA := hCollectAppSpineRev a'
                                        let spB := hCollectAppSpineRev b'
                                        match spA.fn, spB.fn with
                                        | .proj _ _ s₁ i₁ e₁, .proj _ _ s₂ i₂ e₂ =>
                                          if keyEqArr s₁ s₂ && Nat.beq i₁ i₂ &&
                                              Nat.beq spA.argsRev.length spB.argsRev.length then
                                            match nbeDefEq fuel taskCtx d true e₁ e₂ st4 with
                                            | .err st5 => .err st5
                                            | .ok false st5 => .ok false st5
                                            | .ok true st5 =>
                                              match spA.argsRev with
                                              | [] => .ok true st5
                                              | _ :: _ => nbeDefEqList fuel taskCtx d spA.argsRev spB.argsRev st5
                                          else .ok false st4
                                        | _, _ => .ok false st4
                                      else .ok false st4
                                    (∀ ok5 st5, projPairRes = .ok ok5 st5 →
                                      NbEWorkerInv ctxF envAt lps st5 ∧ NbERedStep st4 st5 ∧
                                      (ok5 = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets b'.toExpr))) ∧
                                    (∀ st5, projPairRes = .err st5 → NbEWorkerInv ctxF envAt lps st5 ∧ NbERedStep st4 st5) := by
                                  dsimp only
                                  by_cases hboth : (hHeadIsProj a' && hHeadIsProj b') = true
                                  · rw [ite_eq_left hboth]
                                    have hspAOk := hCollectAppSpineRev_exprOk ha
                                    have hspBOk := hCollectAppSpineRev_exprOk hb
                                    dsimp only at hspAOk hspBOk
                                    have hspAMk := expandLets_eq_mkAppN_spineRev st.lets ha.1
                                    have hspBMk := expandLets_eq_mkAppN_spineRev st.lets hb.1
                                    have hspAWs := wscopedB_mkAppN_inv (hspAMk ▸ hwsA)
                                    have hspBWs := wscopedB_mkAppN_inv (hspBMk ▸ hwsB)
                                    cases hfA : (hCollectAppSpineRev a').fn with
                                    | proj h1 m1 s₁ i₁ e₁ =>
                                      rw [hfA] at hspAOk hspAMk hspAWs
                                      cases hfB : (hCollectAppSpineRev b').fn with
                                      | proj h2 m2 s₂ i₂ e₂ =>
                                        dsimp only
                                        rw [hfB] at hspBOk hspBMk hspBWs
                                        by_cases hcond : (keyEqArr s₁ s₂ && Nat.beq i₁ i₂ &&
                                            Nat.beq (hCollectAppSpineRev a').argsRev.length
                                              (hCollectAppSpineRev b').argsRev.length) = true
                                        · rw [ite_eq_left hcond]
                                          simp only [Bool.and_eq_true] at hcond
                                          have hsEq : s₁ = s₂ := keyEqArr_sound hcond.1.1; subst hsEq
                                          have hiEq : i₁ = i₂ := Nat.eq_of_beq_eq_true hcond.1.2; subst hiEq
                                          have hlenEq := Nat.eq_of_beq_eq_true hcond.2
                                          have he1Ok := hspAOk.1.inv_proj.2
                                          have he2Ok := hspBOk.1.inv_proj.2
                                          have he1Ws : (expandLets st.lets e₁.toExpr).wscopedB d = true := by
                                            have h0 := hspAWs.1; rw [HExpr.toExpr, expandLets_proj, Expr.wscopedB] at h0; exact h0
                                          have he2Ws : (expandLets st.lets e₂.toExpr).wscopedB d = true := by
                                            have h0 := hspBWs.1; rw [HExpr.toExpr, expandLets_proj, Expr.wscopedB] at h0; exact h0
                                          have hdeSub := ih.defeq d true e₁ e₂ st4 hdLe hi4 (hs04.limEq.trans hlim)
                                            (hs04.limEq ▸ hs04.letsEq ▸ he1Ok) (hs04.limEq ▸ hs04.letsEq ▸ he2Ok)
                                            (hs04.letsEq ▸ he1Ws) (hs04.letsEq ▸ he2Ws)
                                          cases hr5 : nbeDefEq fuel taskCtx d true e₁ e₂ st4 with
                                          | err st5 =>
                                            dsimp only; obtain ⟨hi5, hs5⟩ := hdeSub.2 st5 hr5
                                            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi5, hs5⟩⟩
                                          | ok b5 st5 =>
                                            obtain ⟨hi5, hs5, hdeS⟩ := hdeSub.1 b5 st5 hr5
                                            cases b5 with
                                            | false =>
                                              dsimp only
                                              exact ⟨fun ok5 st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi5, hs5, fun hf => nomatch hf⟩,
                                                     fun _ h => nomatch h⟩
                                            | true =>
                                              dsimp only
                                              have hfnDe : DefEq (envAt st.taskLimit) d
                                                  (expandLets st.lets (HExpr.proj h1 m1 s₁ i₁ e₁).toExpr)
                                                  (expandLets st.lets (HExpr.proj h2 m2 s₁ i₁ e₂).toExpr) := by
                                                rw [HExpr.toExpr, HExpr.toExpr, expandLets_proj, expandLets_proj]
                                                exact .proj (hs04.limEq ▸ hs04.letsEq ▸ hdeS rfl)
                                              cases hargsA : (hCollectAppSpineRev a').argsRev with
                                              | nil =>
                                                dsimp only
                                                rw [hargsA] at hlenEq hspAMk
                                                have hargsB : (hCollectAppSpineRev b').argsRev = [] :=
                                                  List.eq_nil_of_length_eq_zero hlenEq.symm
                                                rw [hargsB] at hspBMk
                                                exact ⟨fun ok5 st' h => by
                                                  obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
                                                  exact ⟨hi5, hs5, fun _ => by rw [hspAMk, hspBMk]; exact hfnDe⟩,
                                                  fun _ h => nomatch h⟩
                                              | cons x xs =>
                                                dsimp only
                                                have hs05 := hs04.trans hs5
                                                have hdeL := ih.defEqList d (x :: xs) (hCollectAppSpineRev b').argsRev st5
                                                  hdLe hi5 (hs05.limEq.trans hlim)
                                                  (fun y hy => hs05.limEq ▸ hs05.letsEq ▸
                                                    ⟨hspAOk.2 y (hargsA ▸ hy),
                                                     hspAWs.2 _ (List.mem_map_of_mem (List.mem_reverse.mpr (hargsA ▸ hy)))⟩)
                                                  (fun y hy => hs05.limEq ▸ hs05.letsEq ▸
                                                    ⟨hspBOk.2 y hy,
                                                     hspBWs.2 _ (List.mem_map_of_mem (List.mem_reverse.mpr hy))⟩)
                                                exact ⟨fun ok5 st' h => by
                                                  obtain ⟨hi', hs', hdl⟩ := hdeL.1 ok5 st' h
                                                  refine ⟨hi', hs5.trans hs', fun hr => ?_⟩
                                                  have hrev := defEqList_reverse (hs05.limEq ▸ hs05.letsEq ▸ hdl hr)
                                                  rw [← List.map_reverse, ← List.map_reverse] at hrev
                                                  rw [hspAMk, hspBMk, hargsA]
                                                  exact defEq_mkAppN hfnDe hrev,
                                                  fun st' h => by obtain ⟨hi', hs'⟩ := hdeL.2 st' h; exact ⟨hi', hs5.trans hs'⟩⟩
                                        · rw [ite_eq_right hcond]
                                          exact ⟨fun ok5 st5 h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi4, .refl _, fun hf => nomatch hf⟩,
                                                 fun _ h => nomatch h⟩
                                      | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
                                      | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ =>
                                        dsimp only
                                        exact ⟨fun ok5 st5 h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi4, .refl _, fun hf => nomatch hf⟩,
                                               fun _ h => nomatch h⟩
                                    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
                                    | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ =>
                                      dsimp only
                                      exact ⟨fun ok5 st5 h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi4, .refl _, fun hf => nomatch hf⟩,
                                             fun _ h => nomatch h⟩
                                  · rw [ite_eq_right hboth]
                                    exact ⟨fun ok5 st5 h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi4, .refl _, fun hf => nomatch hf⟩,
                                           fun _ h => nomatch h⟩
                                cases hrPP : (if (hHeadIsProj a' && hHeadIsProj b') = true then
                                    let spA := hCollectAppSpineRev a'
                                    let spB := hCollectAppSpineRev b'
                                    match spA.fn, spB.fn with
                                    | .proj _ _ s₁ i₁ e₁, .proj _ _ s₂ i₂ e₂ =>
                                      if keyEqArr s₁ s₂ && Nat.beq i₁ i₂ &&
                                          Nat.beq spA.argsRev.length spB.argsRev.length then
                                        match nbeDefEq fuel taskCtx d true e₁ e₂ st4 with
                                        | NbEBoolRes.err st5 => NbEBoolRes.err st5
                                        | NbEBoolRes.ok false st5 => NbEBoolRes.ok false st5
                                        | NbEBoolRes.ok true st5 =>
                                          match spA.argsRev with
                                          | [] => NbEBoolRes.ok true st5
                                          | _ :: _ => nbeDefEqList fuel taskCtx d spA.argsRev spB.argsRev st5
                                      else NbEBoolRes.ok false st4
                                    | _, _ => NbEBoolRes.ok false st4
                                    else NbEBoolRes.ok false st4) with
                                | err st5 =>
                                  dsimp only; obtain ⟨hi5, hs5⟩ := hprojPair.2 st5 hrPP
                                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi5, hs04.trans hs5⟩⟩
                                | ok bPP st5 =>
                                  obtain ⟨hi5, hs5, hdePP⟩ := hprojPair.1 bPP st5 hrPP
                                  have hs05 := hs04.trans hs5
                                  cases bPP with
                                  | true =>
                                    dsimp only
                                    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi5, hs05, fun _ => hdePP rfl⟩,
                                           fun _ h => nomatch h⟩
                                  | false =>
                                    dsimp only
                                    have hfullA :
                                        let fullA : NbEExprRes :=
                                          if hHeadIsProj a' then nbeWhnfCore fuel taskCtx false d a' st5 else .ok a' st5
                                        (∀ a₂ st6, fullA = .ok a₂ st6 →
                                          NbEWorkerInv ctxF envAt lps st6 ∧ NbERedStep st5 st6 ∧
                                          NbEExprOk (envAt st.taskLimit) st.lets a₂ ∧
                                          (expandLets st.lets a₂.toExpr).wscopedB d = true ∧
                                          Red (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets a₂.toExpr)) ∧
                                        (∀ st6, fullA = .err st6 → NbEWorkerInv ctxF envAt lps st6 ∧ NbERedStep st5 st6) := by
                                      dsimp only
                                      by_cases hpA : hHeadIsProj a' = true
                                      · rw [ite_eq_left hpA]
                                        have hwc := ih.whnfCore false d a' st5 hdLe hi5 (hs05.limEq.trans hlim)
                                          (hs05.limEq ▸ hs05.letsEq ▸ ha) (hs05.letsEq ▸ hwsA)
                                        exact ⟨fun a₂ st6 hr => by
                                          obtain ⟨hi6, hs6, ha2Ok, ha2Ws, hredA2⟩ := hwc.1 a₂ st6 hr
                                          exact ⟨hi6, hs6, hs05.limEq ▸ hs05.letsEq ▸ ha2Ok, hs05.letsEq ▸ ha2Ws,
                                                 hs05.limEq ▸ hs05.letsEq ▸ hredA2⟩, hwc.2⟩
                                      · rw [ite_eq_right hpA]
                                        exact ⟨fun a₂ st6 hr => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj hr.symm; exact ⟨hi5, .refl _, ha, hwsA, .refl⟩,
                                               fun _ hr => nomatch hr⟩
                                    cases hrFA : (if hHeadIsProj a' = true then nbeWhnfCore fuel taskCtx false d a' st5 else NbEExprRes.ok a' st5) with
                                    | err st6 =>
                                      dsimp only; obtain ⟨hi6, hs6⟩ := hfullA.2 st6 hrFA
                                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi6, hs05.trans hs6⟩⟩
                                    | ok a₂ st6 =>
                                      dsimp only
                                      obtain ⟨hi6, hs6, ha2Ok, ha2Ws, hredA2⟩ := hfullA.1 a₂ st6 hrFA
                                      have hs06 := hs05.trans hs6
                                      have hfullB :
                                          let fullB : NbEExprRes :=
                                            if hHeadIsProj b' then nbeWhnfCore fuel taskCtx false d b' st6 else .ok b' st6
                                          (∀ b₂ st7, fullB = .ok b₂ st7 →
                                            NbEWorkerInv ctxF envAt lps st7 ∧ NbERedStep st6 st7 ∧
                                            NbEExprOk (envAt st.taskLimit) st.lets b₂ ∧
                                            (expandLets st.lets b₂.toExpr).wscopedB d = true ∧
                                            Red (envAt st.taskLimit) d (expandLets st.lets b'.toExpr) (expandLets st.lets b₂.toExpr)) ∧
                                          (∀ st7, fullB = .err st7 → NbEWorkerInv ctxF envAt lps st7 ∧ NbERedStep st6 st7) := by
                                        dsimp only
                                        by_cases hpB : hHeadIsProj b' = true
                                        · rw [ite_eq_left hpB]
                                          have hwc := ih.whnfCore false d b' st6 hdLe hi6 (hs06.limEq.trans hlim)
                                            (hs06.limEq ▸ hs06.letsEq ▸ hb) (hs06.letsEq ▸ hwsB)
                                          exact ⟨fun b₂ st7 hr => by
                                            obtain ⟨hi7, hs7, hb2Ok, hb2Ws, hredB2⟩ := hwc.1 b₂ st7 hr
                                            exact ⟨hi7, hs7, hs06.limEq ▸ hs06.letsEq ▸ hb2Ok, hs06.letsEq ▸ hb2Ws,
                                                   hs06.limEq ▸ hs06.letsEq ▸ hredB2⟩, hwc.2⟩
                                        · rw [ite_eq_right hpB]
                                          exact ⟨fun b₂ st7 hr => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj hr.symm; exact ⟨hi6, .refl _, hb, hwsB, .refl⟩,
                                                 fun _ hr => nomatch hr⟩
                                      cases hrFB : (if hHeadIsProj b' = true then nbeWhnfCore fuel taskCtx false d b' st6 else NbEExprRes.ok b' st6) with
                                      | err st7 =>
                                        dsimp only; obtain ⟨hi7, hs7⟩ := hfullB.2 st7 hrFB
                                        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi7, hs06.trans hs7⟩⟩
                                      | ok b₂ st7 =>
                                        dsimp only
                                        obtain ⟨hi7, hs7, hb2Ok, hb2Ws, hredB2⟩ := hfullB.1 b₂ st7 hrFB
                                        have hs07 := hs06.trans hs7
                                        by_cases hsame2 : (hexprEqFO a₂ a' && hexprEqFO b₂ b') = true
                                        · rw [ite_eq_left hsame2]
                                          have hst := ih.defeqStuck d a' b' st7 hdLe hi7 (hs07.limEq.trans hlim)
                                            (hs07.limEq ▸ hs07.letsEq ▸ ha) (hs07.limEq ▸ hs07.letsEq ▸ hb)
                                            (hs07.letsEq ▸ hwsA) (hs07.letsEq ▸ hwsB)
                                            ((hs5.trans (hs6.trans hs7)).letsEq.symm ▸ hlA)
                                            ((hs5.trans (hs6.trans hs7)).letsEq.symm ▸ hlB)
                                          exact ⟨fun res st' h => by
                                            obtain ⟨hi', hs', hsem⟩ := hst.1 res st' h
                                            exact ⟨hi', hs07.trans hs', fun hr => hs07.limEq ▸ hs07.letsEq ▸ hsem hr⟩,
                                            fun st' h => by obtain ⟨hi', hs'⟩ := hst.2 st' h; exact ⟨hi', hs07.trans hs'⟩⟩
                                        · rw [ite_eq_right hsame2]
                                          have hde := ih.defeqCore d true a₂ b₂ st7 hdLe hi7 (hs07.limEq.trans hlim)
                                            (hs07.limEq ▸ hs07.letsEq ▸ ha2Ok) (hs07.limEq ▸ hs07.letsEq ▸ hb2Ok)
                                            (hs07.letsEq ▸ ha2Ws) (hs07.letsEq ▸ hb2Ws)
                                          exact ⟨fun res st' h => by
                                            obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h
                                            exact ⟨hi', hs07.trans hs', fun hr =>
                                              .redL hredA2 (.redR hredB2 (hs07.limEq ▸ hs07.letsEq ▸ hsem hr))⟩,
                                            fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs07.trans hs'⟩⟩

/-! ### 17. `nbeDefEq` -/

private theorem nbeDefEq_succ (ctx : FinalHEnv .anon) (depth : Nat) (pi : Bool)
    (a b : HExpr .anon) (st : NbEWorkerState) :
    nbeDefEq (fuel + 1) ctx depth pi a b st =
    if hexprEqFO a b then .ok true st
    else if st.defeqFailC.contains a b st.taskEpoch then .ok false st
    else
      let k := natMaxFO (HExpr.fvarBound a) (HExpr.fvarBound b)
      let noLetPair := hHasNoLetFVar a && hHasNoLetFVar b
      let canClamp := noLetPair && Nat.ble k depth
      let canCache := canClamp || !noLetPair
      let effDepth := if canClamp then k else depth
      if canCache && st.defeqC.contains a b effDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps then
        .ok true st
      else
        let piRes : ProofFastResult :=
          if pi && !hExprQuickPair a b && hHasNoLetFVar a && hHasNoLetFVar b then
            hProofFastPair ctx a b
          else .slow
        if proofFastIsYesFO piRes then
          .ok true (if canCache then st.setDefEqPos a b effDepth else st)
        else
          let pi' : Bool := if proofFastIsNoFO piRes then false else pi
          let ctorAct : CtorPairAction .anon :=
            if proofFastIsNoFO piRes && Nat.beq effDepth 0 && hHasNoLetFVar a && hHasNoLetFVar b then
              hClassifyCtorPair ctx a b
            else .neither
          let bodyRes : NbEBoolRes :=
            match ctorAct with
            | .diffCtor => .ok false st
            | .sameCtor => nbeDefEqCore fuel ctx effDepth pi' a b st
            | .rightCtor cB =>
              match nbeWhnf fuel ctx 0 a st with
              | .err st1 => .err st1
              | .ok w st1 =>
                if hexprEqFO w b then .ok true st1
                else
                  match hClosedCtorHead ctx w with
                  | some cW =>
                    if keyEqArr cW cB then nbeDefEqCore fuel ctx 0 pi' w b st1
                    else .ok false st1
                  | none => nbeDefEqCore fuel ctx 0 pi' w b st1
            | .leftCtor cA =>
              match nbeWhnf fuel ctx 0 b st with
              | .err st1 => .err st1
              | .ok w st1 =>
                if hexprEqFO a w then .ok true st1
                else
                  match hClosedCtorHead ctx w with
                  | some cW =>
                    if keyEqArr cA cW then nbeDefEqCore fuel ctx 0 pi' a w st1
                    else .ok false st1
                  | none => nbeDefEqCore fuel ctx 0 pi' a w st1
            | .neither =>
              let stepA : NbEExprRes :=
                if hExprNeedsWhnfCore a then nbeWhnfCore fuel ctx true effDepth a st
                else .ok a st
              match stepA with
              | .err st1 => .err st1
              | .ok a' st1 =>
                let stepB : NbEExprRes :=
                  if hExprNeedsWhnfCore b then nbeWhnfCore fuel ctx true effDepth b st1
                  else .ok b st1
                match stepB with
                | .err st2 => .err st2
                | .ok b' st2 => nbeDefEqCore fuel ctx effDepth pi' a' b' st2
          match bodyRes with
          | .err stEnd => .err stEnd
          | .ok true stEnd =>
            .ok true (if canCache then stEnd.setDefEqPos a b effDepth else stEnd)
          | .ok false stEnd =>
            .ok false (if pi then stEnd.setDefEqFail a b else stEnd) := rfl

theorem step_nbeDefEq
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d pi a b st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets a →
      NbEExprOk (envAt st.taskLimit) st.lets b →
      (expandLets st.lets a.toExpr).wscopedB d = true →
      (expandLets st.lets b.toExpr).wscopedB d = true →
      (∀ res st', nbeDefEq (fuel + 1) taskCtx d pi a b st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
      (∀ st', nbeDefEq (fuel + 1) taskCtx d pi a b st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d pi a b st hdLe hinv hlim ha hb hwsA hwsB
  have htc' := htc st hlim
  rw [nbeDefEq_succ]
  by_cases heq : hexprEqFO a b = true
  · rw [ite_eq_left heq]
    have hab := hexprEqFO_toExpr heq
    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ => by rw [hab]; exact .refl⟩,
           fun _ h => nomatch h⟩
  · rw [ite_eq_right heq]
    by_cases hfail : st.defeqFailC.contains a b st.taskEpoch = true
    · rw [ite_eq_left hfail]
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
             fun _ h => nomatch h⟩
    · rw [ite_eq_right hfail]
      let k := natMaxFO (HExpr.fvarBound a) (HExpr.fvarBound b)
      let noLetPair := hHasNoLetFVar a && hHasNoLetFVar b
      let canClamp := noLetPair && Nat.ble k d
      let canCache := canClamp || !noLetPair
      let effDepth := if canClamp then k else d
      have hkEq : k = max (fvarBoundDeep a.toExpr) (fvarBoundDeep b.toExpr) := by
        simp only [k, natMaxFO_eq, ha.1.fvarBound_eq, hb.1.fvarBound_eq]
      have heffLeD : effDepth ≤ d := by
        dsimp only [effDepth]
        by_cases hcl : canClamp = true
        · rw [ite_eq_left hcl]; exact Nat.le_of_ble_eq_true ((Bool.and_eq_true _ _).mp hcl).2
        · rw [ite_eq_right hcl]; exact Nat.le_refl d
      have heffLeB : effDepth ≤ nbeLetFVarBase := Nat.le_trans heffLeD hdLe
      have heffLt64 : effDepth < 2 ^ 64 := Nat.lt_of_le_of_lt heffLeB (by decide)
      have hwsEffA : (expandLets st.lets a.toExpr).wscopedB effDepth = true := by
        dsimp only [effDepth]
        by_cases hcl : canClamp = true
        · rw [ite_eq_left hcl]
          have hnl := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcl).1
          have hexpA := expandLets_of_hHasNoLetFVar st.lets ha.1 hnl.1
          rw [hexpA]; rw [hexpA] at hwsA
          exact wscopedB_of_fvarBoundDeep_le hwsA (hkEq ▸ Nat.le_max_left _ _)
        · rw [ite_eq_right hcl]; exact hwsA
      have hwsEffB : (expandLets st.lets b.toExpr).wscopedB effDepth = true := by
        dsimp only [effDepth]
        by_cases hcl : canClamp = true
        · rw [ite_eq_left hcl]
          have hnl := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcl).1
          have hexpB := expandLets_of_hHasNoLetFVar st.lets hb.1 hnl.2
          rw [hexpB]; rw [hexpB] at hwsB
          exact wscopedB_of_fvarBoundDeep_le hwsB (hkEq ▸ Nat.le_max_right _ _)
        · rw [ite_eq_right hcl]; exact hwsB
      have hfvEffA : fvarBoundDeep (expandLets st.lets a.toExpr) ≤ effDepth :=
        fvarBoundDeep_le_of_wscopedB hwsEffA
      have hfvEffB : fvarBoundDeep (expandLets st.lets b.toExpr) ≤ effDepth :=
        fvarBoundDeep_le_of_wscopedB hwsEffB
      have hstorePos : ∀ (stE : NbEWorkerState),
          NbEWorkerInv ctxF envAt lps stE → NbERedStep st stE →
          DefEq (envAt st.taskLimit) effDepth (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr) →
          NbEWorkerInv ctxF envAt lps (if canCache then stE.setDefEqPos a b effDepth else stE) ∧
          NbERedStep st (if canCache then stE.setDefEqPos a b effDepth else stE) := by
        intro stE hiE hsE hdeE
        by_cases hcc : canCache = true
        · rw [ite_eq_left hcc]
          have hC : (hIsCrossCacheSize a.metaW && hIsCrossCacheSize b.metaW && hHasNoLetFVar a && hHasNoLetFVar b) = true →
              NbEDefEqCrossRel envAt stE.taskLimit stE.taskCaps a b := by
            intro hcr
            simp only [Bool.and_eq_true] at hcr
            have hnlT : noLetPair = true := by simp [noLetPair, hcr.1.2, hcr.2]
            have hclT : canClamp = true := by
              simp only [canCache, hnlT, Bool.not_true, Bool.or_false] at hcc; exact hcc
            have heffK : effDepth = max (fvarBoundDeep a.toExpr) (fvarBoundDeep b.toExpr) := by
              simp only [effDepth, ite_eq_left hclT, hkEq]
            have hexpA := expandLets_of_hHasNoLetFVar st.lets ha.1 hcr.1.2
            have hexpB := expandLets_of_hHasNoLetFVar st.lets hb.1 hcr.2
            refine ⟨ha.1, hb.1, hcr.1.2, hcr.2, ?_⟩
            rw [hsE.limEq, ← heffK, ← hexpA, ← hexpB]; exact hdeE
          have hT : (hIsCrossCacheSize a.metaW && hIsCrossCacheSize b.metaW && hHasNoLetFVar a && hHasNoLetFVar b) = false →
              NbEDefEqTaskRel (envAt stE.taskLimit) stE.lets effDepth a b := by
            intro _
            rw [hsE.limEq, hsE.letsEq]
            exact ⟨ha.1, hb.1, ha.2.1, hb.2.1, hdeE, hfvEffA, hfvEffB⟩
          obtain ⟨hi', hst'⟩ := NbEWorkerInv.setDefEqPos hiE heffLt64 hC hT
          exact ⟨hi', hsE.trans (NbERedStep.ofLetsEq hst' (stE.setDefEqPos_letsEq a b effDepth))⟩
        · rw [ite_eq_right hcc]; exact ⟨hiE, hsE⟩
      by_cases hhit : (canCache && st.defeqC.contains a b effDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps) = true
      · rw [ite_eq_left hhit]
        have hcont := (Bool.and_eq_true _ _).mp hhit |>.2
        have hdeE := NbEWorkerInv.defeqCache_hit htl hinv ha.1 hb.1 heffLt64 hfvEffA hfvEffB hcont
        exact ⟨fun res st' h => by
          obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
          exact ⟨hinv, .refl _, fun _ => defEq_lift_depth htc'.envWF heffLeD hwsEffA hwsEffB hdeE⟩,
          fun _ h => nomatch h⟩
      · rw [ite_eq_right hhit]
        let piRes : ProofFastResult :=
          if pi && !hExprQuickPair a b && hHasNoLetFVar a && hHasNoLetFVar b then
            hProofFastPair taskCtx a b
          else .slow
        by_cases hpfYes : proofFastIsYesFO piRes = true
        · rw [ite_eq_left hpfYes]
          have hpf : hHasNoLetFVar a = true ∧ hHasNoLetFVar b = true ∧ hProofFastPair taskCtx a b = .yes := by
            by_cases hc : (pi && !hExprQuickPair a b && hHasNoLetFVar a && hHasNoLetFVar b) = true
            · simp only [piRes, hc, ↓reduceIte] at hpfYes
              simp only [Bool.and_eq_true] at hc
              refine ⟨hc.1.2, hc.2, ?_⟩
              cases hp : hProofFastPair taskCtx a b <;> simp [hp, proofFastIsYesFO] at hpfYes ⊢
            · simp only [piRes, hc, Bool.false_eq_true, ↓reduceIte, proofFastIsYesFO] at hpfYes
          have hexpA := expandLets_of_hHasNoLetFVar st.lets ha.1 hpf.1
          have hexpB := expandLets_of_hHasNoLetFVar st.lets hb.1 hpf.2.1
          obtain ⟨hpa, hpb⟩ := hProofFastPair_yes htc'.agree htc'.envWF (hexpA ▸ ha.2.2) (hexpB ▸ hb.2.2) hpf.2.2
          have hdeE : DefEq (envAt st.taskLimit) effDepth (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr) := by
            rw [hexpA, hexpB]; exact .proofFast hpa hpb
          obtain ⟨hi', hs'⟩ := hstorePos st hinv (.refl _) hdeE
          exact ⟨fun res st' h => by
            obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
            exact ⟨hi', hs', fun _ => defEq_lift_depth htc'.envWF heffLeD hwsEffA hwsEffB hdeE⟩,
            fun _ h => nomatch h⟩
        · rw [ite_eq_right hpfYes]
          let pi' : Bool := if proofFastIsNoFO piRes then false else pi
          let ctorAct : CtorPairAction .anon :=
            if proofFastIsNoFO piRes && Nat.beq effDepth 0 && hHasNoLetFVar a && hHasNoLetFVar b then
              hClassifyCtorPair taskCtx a b
            else .neither
          have hbodySpec :
              let bodyRes : NbEBoolRes :=
                match ctorAct with
                | .diffCtor => .ok false st
                | .sameCtor => nbeDefEqCore fuel taskCtx effDepth pi' a b st
                | .rightCtor cB =>
                  match nbeWhnf fuel taskCtx 0 a st with
                  | .err st1 => .err st1
                  | .ok w st1 =>
                    if hexprEqFO w b then .ok true st1
                    else
                      match hClosedCtorHead taskCtx w with
                      | some cW =>
                        if keyEqArr cW cB then nbeDefEqCore fuel taskCtx 0 pi' w b st1
                        else .ok false st1
                      | none => nbeDefEqCore fuel taskCtx 0 pi' w b st1
                | .leftCtor cA =>
                  match nbeWhnf fuel taskCtx 0 b st with
                  | .err st1 => .err st1
                  | .ok w st1 =>
                    if hexprEqFO a w then .ok true st1
                    else
                      match hClosedCtorHead taskCtx w with
                      | some cW =>
                        if keyEqArr cA cW then nbeDefEqCore fuel taskCtx 0 pi' a w st1
                        else .ok false st1
                      | none => nbeDefEqCore fuel taskCtx 0 pi' a w st1
                | .neither =>
                  let stepA : NbEExprRes :=
                    if hExprNeedsWhnfCore a then nbeWhnfCore fuel taskCtx true effDepth a st
                    else .ok a st
                  match stepA with
                  | .err st1 => .err st1
                  | .ok a' st1 =>
                    let stepB : NbEExprRes :=
                      if hExprNeedsWhnfCore b then nbeWhnfCore fuel taskCtx true effDepth b st1
                      else .ok b st1
                    match stepB with
                    | .err st2 => .err st2
                    | .ok b' st2 => nbeDefEqCore fuel taskCtx effDepth pi' a' b' st2
              (∀ okE stE, bodyRes = .ok okE stE →
                NbEWorkerInv ctxF envAt lps stE ∧ NbERedStep st stE ∧
                (okE = true → DefEq (envAt st.taskLimit) effDepth (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
              (∀ stE, bodyRes = .err stE → NbEWorkerInv ctxF envAt lps stE ∧ NbERedStep st stE) := by
            dsimp only
            cases hact : ctorAct with
            | diffCtor =>
              dsimp only
              exact ⟨fun okE stE h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
                     fun _ h => nomatch h⟩
            | sameCtor =>
              dsimp only
              exact ih.defeqCore effDepth pi' a b st heffLeB hinv hlim ha hb hwsEffA hwsEffB
            | rightCtor cB =>
              dsimp only
              have heff0 : effDepth = 0 := by
                by_cases h0 : (proofFastIsNoFO piRes && Nat.beq effDepth 0 && hHasNoLetFVar a && hHasNoLetFVar b) = true
                · simp only [Bool.and_eq_true] at h0; exact Nat.eq_of_beq_eq_true h0.1.1.2
                · simp only [ctorAct, h0, Bool.false_eq_true, ↓reduceIte] at hact; exact nomatch hact
              have hw := ih.whnf 0 a st (Nat.zero_le _) hinv hlim ha (heff0 ▸ hwsEffA)
              cases hr1 : nbeWhnf fuel taskCtx 0 a st with
              | err st1 =>
                dsimp only; obtain ⟨hi1, hs1⟩ := hw.2 st1 hr1
                exact ⟨(fun _ _ h => nomatch h), fun stE h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
              | ok w st1 =>
                dsimp only; obtain ⟨hi1, hs1, hwOk, hwWs, hredA⟩ := hw.1 w st1 hr1
                by_cases hwb : hexprEqFO w b = true
                · rw [ite_eq_left hwb]
                  have hwbE := hexprEqFO_toExpr hwb
                  exact ⟨fun okE stE h => by
                    obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
                    exact ⟨hi1, hs1, fun _ => by rw [heff0]; exact .redL hredA (by rw [hwbE]; exact .refl)⟩,
                    fun _ h => nomatch h⟩
                · rw [ite_eq_right hwb]
                  have hcore := ih.defeqCore 0 pi' w b st1 (Nat.zero_le _) hi1 (hs1.limEq.trans hlim)
                    (hs1.limEq ▸ hs1.letsEq ▸ hwOk) (hs1.limEq ▸ hs1.letsEq ▸ hb)
                    (hs1.letsEq ▸ hwWs) (hs1.letsEq ▸ heff0 ▸ hwsEffB)
                  cases hcl : hClosedCtorHead taskCtx w with
                  | none =>
                    dsimp only
                    exact ⟨fun okE stE h => by
                      obtain ⟨hiE, hsE, hsem⟩ := hcore.1 okE stE h
                      exact ⟨hiE, hs1.trans hsE, fun hr => by rw [heff0]; exact .redL hredA (hs1.limEq ▸ hs1.letsEq ▸ hsem hr)⟩,
                      fun stE h => by obtain ⟨hiE, hsE⟩ := hcore.2 stE h; exact ⟨hiE, hs1.trans hsE⟩⟩
                  | some cW =>
                    dsimp only
                    by_cases hck : keyEqArr cW cB = true
                    · rw [ite_eq_left hck]
                      exact ⟨fun okE stE h => by
                        obtain ⟨hiE, hsE, hsem⟩ := hcore.1 okE stE h
                        exact ⟨hiE, hs1.trans hsE, fun hr => by rw [heff0]; exact .redL hredA (hs1.limEq ▸ hs1.letsEq ▸ hsem hr)⟩,
                        fun stE h => by obtain ⟨hiE, hsE⟩ := hcore.2 stE h; exact ⟨hiE, hs1.trans hsE⟩⟩
                    · rw [ite_eq_right hck]
                      exact ⟨fun okE stE h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun hf => nomatch hf⟩,
                             fun _ h => nomatch h⟩
            | leftCtor cA =>
              dsimp only
              have heff0 : effDepth = 0 := by
                by_cases h0 : (proofFastIsNoFO piRes && Nat.beq effDepth 0 && hHasNoLetFVar a && hHasNoLetFVar b) = true
                · simp only [Bool.and_eq_true] at h0; exact Nat.eq_of_beq_eq_true h0.1.1.2
                · simp only [ctorAct, h0, Bool.false_eq_true, ↓reduceIte] at hact; exact nomatch hact
              have hw := ih.whnf 0 b st (Nat.zero_le _) hinv hlim hb (heff0 ▸ hwsEffB)
              cases hr1 : nbeWhnf fuel taskCtx 0 b st with
              | err st1 =>
                dsimp only; obtain ⟨hi1, hs1⟩ := hw.2 st1 hr1
                exact ⟨(fun _ _ h => nomatch h), fun stE h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
              | ok w st1 =>
                dsimp only; obtain ⟨hi1, hs1, hwOk, hwWs, hredB⟩ := hw.1 w st1 hr1
                by_cases haw : hexprEqFO a w = true
                · rw [ite_eq_left haw]
                  have hawE := hexprEqFO_toExpr haw
                  exact ⟨fun okE stE h => by
                    obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
                    exact ⟨hi1, hs1, fun _ => by rw [heff0]; exact .redR hredB (by rw [hawE]; exact .refl)⟩,
                    fun _ h => nomatch h⟩
                · rw [ite_eq_right haw]
                  have hcore := ih.defeqCore 0 pi' a w st1 (Nat.zero_le _) hi1 (hs1.limEq.trans hlim)
                    (hs1.limEq ▸ hs1.letsEq ▸ ha) (hs1.limEq ▸ hs1.letsEq ▸ hwOk)
                    (hs1.letsEq ▸ heff0 ▸ hwsEffA) (hs1.letsEq ▸ hwWs)
                  cases hcl : hClosedCtorHead taskCtx w with
                  | none =>
                    dsimp only
                    exact ⟨fun okE stE h => by
                      obtain ⟨hiE, hsE, hsem⟩ := hcore.1 okE stE h
                      exact ⟨hiE, hs1.trans hsE, fun hr => by rw [heff0]; exact .redR hredB (hs1.limEq ▸ hs1.letsEq ▸ hsem hr)⟩,
                      fun stE h => by obtain ⟨hiE, hsE⟩ := hcore.2 stE h; exact ⟨hiE, hs1.trans hsE⟩⟩
                  | some cW =>
                    dsimp only
                    by_cases hck : keyEqArr cA cW = true
                    · rw [ite_eq_left hck]
                      exact ⟨fun okE stE h => by
                        obtain ⟨hiE, hsE, hsem⟩ := hcore.1 okE stE h
                        exact ⟨hiE, hs1.trans hsE, fun hr => by rw [heff0]; exact .redR hredB (hs1.limEq ▸ hs1.letsEq ▸ hsem hr)⟩,
                        fun stE h => by obtain ⟨hiE, hsE⟩ := hcore.2 stE h; exact ⟨hiE, hs1.trans hsE⟩⟩
                    · rw [ite_eq_right hck]
                      exact ⟨fun okE stE h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun hf => nomatch hf⟩,
                             fun _ h => nomatch h⟩
            | neither =>
              dsimp only
              have hstepA :
                  let stepA : NbEExprRes :=
                    if hExprNeedsWhnfCore a then nbeWhnfCore fuel taskCtx true effDepth a st else .ok a st
                  (∀ a' st1, stepA = .ok a' st1 →
                    NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st st1 ∧
                    NbEExprOk (envAt st.taskLimit) st.lets a' ∧
                    (expandLets st.lets a'.toExpr).wscopedB effDepth = true ∧
                    Red (envAt st.taskLimit) effDepth (expandLets st.lets a.toExpr) (expandLets st.lets a'.toExpr)) ∧
                  (∀ st1, stepA = .err st1 → NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st st1) := by
                dsimp only
                by_cases hna : hExprNeedsWhnfCore a = true
                · rw [ite_eq_left hna]; exact ih.whnfCore true effDepth a st heffLeB hinv hlim ha hwsEffA
                · rw [ite_eq_right hna]
                  exact ⟨fun a' st1 hr => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj hr.symm; exact ⟨hinv, .refl _, ha, hwsEffA, .refl⟩,
                         fun _ hr => nomatch hr⟩
              cases hrA : (if hExprNeedsWhnfCore a = true then nbeWhnfCore fuel taskCtx true effDepth a st else NbEExprRes.ok a st) with
              | err st1 =>
                dsimp only; obtain ⟨hi1, hs1⟩ := hstepA.2 st1 hrA
                exact ⟨(fun _ _ h => nomatch h), fun stE h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
              | ok a' st1 =>
                dsimp only
                obtain ⟨hi1, hs1, ha'Ok, ha'Ws, hredA⟩ := hstepA.1 a' st1 hrA
                have hstepB :
                    let stepB : NbEExprRes :=
                      if hExprNeedsWhnfCore b then nbeWhnfCore fuel taskCtx true effDepth b st1 else .ok b st1
                    (∀ b' st2, stepB = .ok b' st2 →
                      NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2 ∧
                      NbEExprOk (envAt st.taskLimit) st.lets b' ∧
                      (expandLets st.lets b'.toExpr).wscopedB effDepth = true ∧
                      Red (envAt st.taskLimit) effDepth (expandLets st.lets b.toExpr) (expandLets st.lets b'.toExpr)) ∧
                    (∀ st2, stepB = .err st2 → NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2) := by
                  dsimp only
                  by_cases hnb : hExprNeedsWhnfCore b = true
                  · rw [ite_eq_left hnb]
                    have hwc := ih.whnfCore true effDepth b st1 heffLeB hi1 (hs1.limEq.trans hlim)
                      (hs1.limEq ▸ hs1.letsEq ▸ hb) (hs1.letsEq ▸ hwsEffB)
                    exact ⟨fun b' st2 hr => by
                      obtain ⟨hi2, hs2, hb'Ok, hb'Ws, hredB⟩ := hwc.1 b' st2 hr
                      exact ⟨hi2, hs2, hs1.limEq ▸ hs1.letsEq ▸ hb'Ok, hs1.letsEq ▸ hb'Ws,
                             hs1.limEq ▸ hs1.letsEq ▸ hredB⟩, hwc.2⟩
                  · rw [ite_eq_right hnb]
                    exact ⟨fun b' st2 hr => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj hr.symm; exact ⟨hi1, .refl _, hb, hwsEffB, .refl⟩,
                           fun _ hr => nomatch hr⟩
                cases hrB : (if hExprNeedsWhnfCore b = true then nbeWhnfCore fuel taskCtx true effDepth b st1 else NbEExprRes.ok b st1) with
                | err st2 =>
                  dsimp only; obtain ⟨hi2, hs2⟩ := hstepB.2 st2 hrB
                  exact ⟨(fun _ _ h => nomatch h), fun stE h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
                | ok b' st2 =>
                  dsimp only
                  obtain ⟨hi2, hs2, hb'Ok, hb'Ws, hredB⟩ := hstepB.1 b' st2 hrB
                  have hs02 := hs1.trans hs2
                  have hcore := ih.defeqCore effDepth pi' a' b' st2 heffLeB hi2 (hs02.limEq.trans hlim)
                    (hs02.limEq ▸ hs02.letsEq ▸ ha'Ok) (hs02.limEq ▸ hs02.letsEq ▸ hb'Ok)
                    (hs02.letsEq ▸ ha'Ws) (hs02.letsEq ▸ hb'Ws)
                  exact ⟨fun okE stE h => by
                    obtain ⟨hiE, hsE, hsem⟩ := hcore.1 okE stE h
                    exact ⟨hiE, hs02.trans hsE, fun hr =>
                      .redL hredA (.redR hredB (hs02.limEq ▸ hs02.letsEq ▸ hsem hr))⟩,
                    fun stE h => by obtain ⟨hiE, hsE⟩ := hcore.2 stE h; exact ⟨hiE, hs02.trans hsE⟩⟩
          have hpost : ∀ (bodyVal : NbEBoolRes),
              (∀ okE stE, bodyVal = .ok okE stE →
                NbEWorkerInv ctxF envAt lps stE ∧ NbERedStep st stE ∧
                (okE = true → DefEq (envAt st.taskLimit) effDepth (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) →
              (∀ stE, bodyVal = .err stE → NbEWorkerInv ctxF envAt lps stE ∧ NbERedStep st stE) →
              (∀ res st',
                (match bodyVal with
                  | .err stEnd => NbEBoolRes.err stEnd
                  | .ok true stEnd => NbEBoolRes.ok true (if canCache then stEnd.setDefEqPos a b effDepth else stEnd)
                  | .ok false stEnd => NbEBoolRes.ok false (if pi then stEnd.setDefEqFail a b else stEnd)) = NbEBoolRes.ok res st' →
                NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
                (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
              (∀ st',
                (match bodyVal with
                  | .err stEnd => NbEBoolRes.err stEnd
                  | .ok true stEnd => NbEBoolRes.ok true (if canCache then stEnd.setDefEqPos a b effDepth else stEnd)
                  | .ok false stEnd => NbEBoolRes.ok false (if pi then stEnd.setDefEqFail a b else stEnd)) = NbEBoolRes.err st' →
                NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
            intro bodyVal hok herr
            cases bodyVal with
            | err stEnd =>
              dsimp only; obtain ⟨hiE, hsE⟩ := herr stEnd rfl
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hiE, hsE⟩⟩
            | ok okE stEnd =>
              obtain ⟨hiE, hsE, hdeE⟩ := hok okE stEnd rfl
              cases okE with
              | true =>
                dsimp only
                obtain ⟨hi', hs'⟩ := hstorePos stEnd hiE hsE (hdeE rfl)
                exact ⟨fun res st' h => by
                  obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
                  exact ⟨hi', hs', fun _ => defEq_lift_depth htc'.envWF heffLeD hwsEffA hwsEffB (hdeE rfl)⟩,
                  fun _ h => nomatch h⟩
              | false =>
                dsimp only
                have hfailSt : NbEWorkerInv ctxF envAt lps (if pi then stEnd.setDefEqFail a b else stEnd) ∧
                    NbERedStep st (if pi then stEnd.setDefEqFail a b else stEnd) := by
                  by_cases hpi : pi = true
                  · rw [ite_eq_left hpi]
                    obtain ⟨hi', hst'⟩ := NbEWorkerInv.setDefEqFail hiE a b
                    exact ⟨hi', hsE.trans (NbERedStep.ofLetsEq hst' (stEnd.setDefEqFail_letsEq a b))⟩
                  · rw [ite_eq_right hpi]; exact ⟨hiE, hsE⟩
                exact ⟨fun res st' h => by
                  obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
                  exact ⟨hfailSt.1, hfailSt.2, fun hf => nomatch hf⟩,
                  fun _ h => nomatch h⟩
          exact hpost _ hbodySpec.1 hbodySpec.2

/-! ### 18. `nbeMajorToCtor` -/

private theorem nbeMajorToCtor_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (rules : List (HRecRule .anon)) (major : HExpr .anon) (st : NbEWorkerState) :
    nbeMajorToCtor (fuel + 1) ctx depth rules major st =
    match hRescuePlan ctx rules major with
    | .none => .ok major st
    | .k rl cvj cnP T =>
      match nbeInferIO fuel ctx depth major st with
      | .err st1 => .err st1
      | .ok tm st1 =>
        match nbeWhnf fuel ctx depth tm st1 with
        | .err st2 => .err st2
        | .ok tmaj st2 =>
          let sp := hCollectAppSpineAcc tmaj []
          match hExprAsConst? sp.fn with
          | none => .ok major st2
          | some hd =>
            if keyEqArr hd.name T && Nat.beq cvj.levelParams.length hd.levels.length &&
                Nat.ble cnP sp.args.length then
              let kArgs := sp.args.take cnP
              let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) kArgs
              if !HExpr.looseBVarsBounded 0 fab then .ok major st2
              else
                let ⟨wsOk, st2w⟩ := st2.exprListWscopedS depth kArgs
                if !wsOk then .ok major st2w
                else
                  let ⟨subOk, st2s⟩ := st2w.exprListFvarLeavesSubS major kArgs
                  if !subOk then .ok major st2s
                  else
                    let ⟨ctorTy, st2a⟩ := nbeConstTyAtCtx ctx cvj hd.levels st2s
                    match nbeIotaCertsSpine fuel ctx depth false ctorTy [] kArgs st2a with
                    | .err st3 => .err st3
                    | .ok false st3 => .ok major st3
                    | .ok true st3 =>
                      match nbeInferIO fuel ctx depth fab st3 with
                      | .err st4 => .err st4
                      | .ok tf st4 =>
                        match nbeDefEq fuel ctx depth true tmaj tf st4 with
                        | .err st5 => .err st5
                        | .ok false st5 => .ok major st5
                        | .ok true st5 =>
                          match nbeProofIrrel fuel ctx depth fab major st5 with
                          | .err st6 => .err st6
                          | .ok true st6 => .ok fab st6
                          | .ok false st6 => .ok major st6
            else .ok major st2
    | .eta rl cvj T cvT caps =>
      match nbeInferIO fuel ctx depth major st with
      | .err st1 => .err st1
      | .ok tm st1 =>
        match nbeWhnf fuel ctx depth tm st1 with
        | .err st2 => .err st2
        | .ok tmaj st2 =>
          let sp := hCollectAppSpineAcc tmaj []
          match hExprAsConst? sp.fn with
          | none => .ok major st2
          | some hd =>
            if keyEqArr hd.name T && Nat.beq sp.args.length caps.etaParams &&
                Nat.beq hd.levels.length cvT.levelParams.length &&
                Ix.Kernel.capsNeverZeroFO cvT.levelParams hd.levels caps &&
                (hTowerSlotsAll ctx T caps.etaFields || Ix.Kernel.hRecSlotsAll ctx T caps.etaFields) then
              let fabArgs := hEtaFabArgsE ctx T hd.levels sp.args major caps.etaFields
              let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) fabArgs
              if !HExpr.looseBVarsBounded 0 fab then .ok major st2
              else
                let ⟨majOk, st2m⟩ :=
                  if Nat.beq caps.etaFields 0 then ⟨true, st2⟩ else st2.wscopedS depth major
                if !majOk then .ok major st2m
                else
                  let ⟨wsOk, st2w⟩ := st2m.exprListWscopedS depth sp.args
                  if !wsOk then .ok major st2w
                  else
                    let ⟨subOk, st2s⟩ := st2w.exprListFvarLeavesSubS major sp.args
                    if !subOk then .ok major st2s
                    else
                      let ⟨ctorTy, st2a⟩ := nbeConstTyAtCtx ctx cvj hd.levels st2s
                      match nbeIotaCertsSpine fuel ctx depth false ctorTy [] fabArgs st2a with
                      | .err st3 => .err st3
                      | .ok false st3 => .ok major st3
                      | .ok true st3 =>
                        match nbeStructEtaCertWith fuel ctx depth fab major tmaj st3 with
                        | .err st4 => .err st4
                        | .ok true st4 => .ok fab st4
                        | .ok false st4 =>
                          if Nat.beq caps.etaFields 0 then
                            match nbeProofIrrel fuel ctx depth fab major st4 with
                            | .err st5 => .err st5
                            | .ok true st5 => .ok fab st5
                            | .ok false st5 => .ok major st5
                          else .ok major st4
            else .ok major st2
    | .andR rl cvj cnP =>
      match nbeInferIO fuel ctx depth major st with
      | .err st1 => .err st1
      | .ok tm st1 =>
        match nbeWhnf fuel ctx depth tm st1 with
        | .err st2 => .err st2
        | .ok tmaj st2 =>
          let sp := hCollectAppSpineAcc tmaj []
          match hExprAsConst? sp.fn with
          | none => .ok major st2
          | some hd =>
            if keyEqArr hd.name andName && Nat.beq sp.args.length cnP &&
                Nat.beq cvj.levelParams.length hd.levels.length &&
                hAndRescueSlots ctx rl.ctor cnP hd.levels then
              let fabArgs := sp.args ++ [HExpr.mkProj andName 0 major, HExpr.mkProj andName 1 major]
              let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) fabArgs
              if !HExpr.looseBVarsBounded 0 fab then .ok major st2
              else
                let ⟨majOk, st2m⟩ := st2.wscopedS depth major
                if !majOk then .ok major st2m
                else
                  let ⟨wsOk, st2w⟩ := st2m.exprListWscopedS depth sp.args
                  if !wsOk then .ok major st2w
                  else
                    let ⟨subOk, st2s⟩ := st2w.exprListFvarLeavesSubS major sp.args
                    if !subOk then .ok major st2s
                    else
                      let ⟨ctorTy, st2a⟩ := nbeConstTyAtCtx ctx cvj hd.levels st2s
                      match nbeIotaCertsSpine fuel ctx depth false ctorTy [] fabArgs st2a with
                      | .err st3 => .err st3
                      | .ok false st3 => .ok major st3
                      | .ok true st3 =>
                        match nbeInferIO fuel ctx depth fab st3 with
                        | .err st4 => .err st4
                        | .ok tf st4 =>
                          match nbeDefEq fuel ctx depth true tmaj tf st4 with
                          | .err st5 => .err st5
                          | .ok false st5 => .ok major st5
                          | .ok true st5 =>
                            match nbeProofIrrel fuel ctx depth fab major st5 with
                            | .err st6 => .err st6
                            | .ok true st6 => .ok fab st6
                            | .ok false st6 => .ok major st6
            else .ok major st2 := rfl

theorem step_nbeMajorToCtor
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d recName cv mI rP rules major st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      (envAt st.taskLimit).find? recName = some (.recInfo cv mI rP (rules.map HRecRule.toRecRule)) →
      NbEExprOk (envAt st.taskLimit) st.lets major →
      (expandLets st.lets major.toExpr).wscopedB d = true →
      (∀ out st', nbeMajorToCtor (fuel + 1) taskCtx d rules major st = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        (expandLets st.lets out.toExpr).wscopedB d = true ∧
        Red (envAt st.taskLimit) d (expandLets st.lets major.toExpr) (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeMajorToCtor (fuel + 1) taskCtx d rules major st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d recName cv mI rP rules major st hdLe hinv hlim hrec hmaj hwsM
  have htc' := htc st hlim
  have hrcL : ∀ rl ∈ rules, ((envAt st.taskLimit).find? rl.ctor).isSome = true := fun rl hmem =>
    RecCtorsResolved.of_find htc'.recCtors hrec rl.toRecRule (List.mem_map_of_mem hmem)
  have hplan := hRescuePlan_sound htc'.agree htc'.envWF hrcL (major := major)
  have hmkBel : ∀ (fn : Expr .anon) (xs : List (Expr .anon)),
      fn.letsBelow st.lets.count.toNat → (∀ x ∈ xs, x.letsBelow st.lets.count.toNat) →
      (Expr.mkAppN fn xs).letsBelow st.lets.count.toNat := by
    intro fn xs; induction xs generalizing fn with
    | nil => intro h _; exact h
    | cons u us ihx =>
      intro h1 h2; exact ihx (.app fn u) ⟨h1, h2 u (List.mem_cons_self ..)⟩
        (fun z hz => h2 z (List.mem_cons_of_mem _ hz))
  have hkeep : ∀ (stX : NbEWorkerState), NbEWorkerInv ctxF envAt lps stX → NbERedStep st stX →
      (∀ out st', NbEExprRes.ok major stX = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        (expandLets st.lets out.toExpr).wscopedB d = true ∧
        Red (envAt st.taskLimit) d (expandLets st.lets major.toExpr) (expandLets st.lets out.toExpr)) ∧
      (∀ st', NbEExprRes.ok major stX = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := fun stX hiX hsX =>
    ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hiX, hsX, hmaj, hwsM, .refl⟩,
     fun _ h => nomatch h⟩
  rw [nbeMajorToCtor_succ]
  cases hpl : hRescuePlan taskCtx rules major with
  | none => dsimp only; exact hkeep st hinv (.refl _)
  | k rl cvj cnP T =>
    dsimp only
    obtain ⟨cnF, tus, cvT, caps, rfl, hk, hfc, hcvjW, hpi, hfT⟩ := hplan.1 rl cvj cnP T hpl
    have h1 := ih.inferIO d major st hdLe hinv hlim hmaj hwsM
    cases hr1 : nbeInferIO fuel taskCtx d major st with
    | err st1 =>
      dsimp only; obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok tm st1 =>
      dsimp only; obtain ⟨hi1, hs1, htmOk, htmWs, hinfM⟩ := h1.1 tm st1 hr1
      have h2 := ih.whnf d tm st1 hdLe hi1 (hs1.limEq.trans hlim)
        (hs1.limEq ▸ hs1.letsEq ▸ htmOk) (hs1.letsEq ▸ htmWs)
      cases hr2 : nbeWhnf fuel taskCtx d tm st1 with
      | err st2 =>
        dsimp only; obtain ⟨hi2, hs2⟩ := h2.2 st2 hr2
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
      | ok tmaj st2 =>
        dsimp only; obtain ⟨hi2, hs2, htmajOk0, htmajWs0, hredTm⟩ := h2.1 tmaj st2 hr2
        have hs02 := hs1.trans hs2
        have htmajOk : NbEExprOk (envAt st.taskLimit) st.lets tmaj := hs1.limEq ▸ hs1.letsEq ▸ htmajOk0
        have htmajWs : (expandLets st.lets tmaj.toExpr).wscopedB d = true := hs1.letsEq ▸ htmajWs0
        have hsp := hCollectAppSpineAcc_spec htmajOk.1 (acc := []) (fun _ hx => nomatch hx)
        have hspOk := hCollectAppSpineAcc_exprOk (acc := []) htmajOk (fun _ hx => nomatch hx)
        rw [List.map_nil, List.append_nil] at hsp
        cases hhd : hExprAsConst? (hCollectAppSpineAcc tmaj []).fn with
        | none => dsimp only; exact hkeep st2 hi2 hs02
        | some hd =>
          dsimp only
          have hfnRaw : (hCollectAppSpineAcc tmaj []).fn.toExpr = .const hd.name hd.levels :=
            nbeExprAsConst?_eq_some hhd
          have hga := expandLets_getApp_of_nonLetFn st.lets tmaj.toExpr
            (fun _ _ hfv => by rw [← hsp.2.2.1, hfnRaw] at hfv; exact nomatch hfv)
          have hfnExp : (expandLets st.lets tmaj.toExpr).getAppFn = .const hd.name hd.levels := by
            rw [hga.1, ← hsp.2.2.1, hfnRaw, expandLets_const]
          have hargsExp : (expandLets st.lets tmaj.toExpr).getAppArgs =
              (hCollectAppSpineAcc tmaj []).args.map (fun a => expandLets st.lets a.toExpr) := by
            rw [hga.2, ← hsp.2.2.2, List.map_map]; rfl
          by_cases hcond : (keyEqArr hd.name T && Nat.beq cvj.levelParams.length hd.levels.length &&
              Nat.ble cnP (hCollectAppSpineAcc tmaj []).args.length) = true
          · rw [ite_eq_left hcond]
            simp only [Bool.and_eq_true] at hcond
            have hTT : hd.name = T := keyEqArr_sound hcond.1.1
            have hlps : cvj.levelParams.length = hd.levels.length := Nat.eq_of_beq_eq_true hcond.1.2
            have hle : cnP ≤ (expandLets st.lets tmaj.toExpr).getAppArgs.length := by
              rw [hargsExp, List.length_map]; exact Nat.le_of_ble_eq_true hcond.2
            rw [hTT] at hfnExp
            let kArgs := (hCollectAppSpineAcc tmaj []).args.take cnP
            let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) kArgs
            have hkArgsOk : ∀ a ∈ kArgs, NbEExprOk (envAt st.taskLimit) st.lets a ∧
                (expandLets st.lets a.toExpr).wscopedB d = true := fun a ha =>
              ⟨hspOk.2 a (List.mem_of_mem_take ha),
               wscopedB_getAppArgs htmajWs _ (hargsExp ▸ List.mem_map_of_mem (List.mem_of_mem_take ha))⟩
            obtain ⟨hfabW, hfabE⟩ := hMkAppN_spec (HExpr.Wf.const rl.ctor hd.levels) (fun a ha => (hkArgsOk a ha).1.1)
            rw [HExpr.toExpr_mkConst] at hfabE
            have hfabExp : expandLets st.lets fab.toExpr =
                Expr.mkAppN (.const rl.ctor hd.levels) ((expandLets st.lets tmaj.toExpr).getAppArgs.take cnP) := by
              rw [hfabE, expandLets_mkAppN, expandLets_const, List.map_map, hargsExp, List.map_take]; rfl
            have hfabBel : fab.toExpr.letsBelow st.lets.count.toNat := by
              rw [hfabE]; exact hmkBel _ _ trivial (fun y hy => by
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hkArgsOk a ha).1.2.1)
            have hfabCr : (expandLets st.lets fab.toExpr).constsResolve (envAt st.taskLimit) = true := by
              rw [hfabExp]
              exact constsResolve_mkAppN _ _ (by simp [Expr.constsResolve, hfc]) (fun y hy => by
                rw [hargsExp, ← List.map_take] at hy
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
                exact (hkArgsOk a ha).1.2.2)
            have hfabOk : NbEExprOk (envAt st.taskLimit) st.lets fab := ⟨hfabW, hfabBel, hfabCr⟩
            by_cases hlbN : (!HExpr.looseBVarsBounded 0 fab) = true
            · rw [ite_eq_left hlbN]; exact hkeep st2 hi2 hs02
            · rw [ite_eq_right hlbN]
              have hlbH : HExpr.looseBVarsBounded 0 fab = true := by
                cases h0 : HExpr.looseBVarsBounded 0 fab <;> simp [h0] at hlbN ⊢
              have hlbE : (expandLets st.lets fab.toExpr).looseBVarsBounded 0 = true :=
                expandLets_looseBVarsBounded_zero hinv.letsInv hfabOk hlbH
              have hwsSp := NbEWorkerState.exprListWscopedS_sound hi2 hdLe (es := kArgs) (fun a ha => (hkArgsOk a ha).1.1)
              have hlets2w := st2.exprListWscopedS_letsEq d kArgs
              cases hrW : st2.exprListWscopedS d kArgs with
              | mk wsOk st2w =>
                rw [hrW] at hwsSp hlets2w; dsimp only at hwsSp hlets2w ⊢
                have hs2w := NbERedStep.ofLetsEq hwsSp.2.2 hlets2w
                have hs02w := hs02.trans hs2w
                by_cases hwsN : (!wsOk) = true
                · rw [ite_eq_left hwsN]; exact hkeep st2w hwsSp.2.1 hs02w
                · rw [ite_eq_right hwsN]
                  have hwsT : wsOk = true := by cases wsOk <;> simp at hwsN ⊢
                  have hsubSp := NbEWorkerState.exprListFvarLeavesSubS_sound hwsSp.2.1 hmaj.1
                    (hs02w.letsEq ▸ hmaj.2.1) (fun a ha => (hkArgsOk a ha).1.1)
                    (fun a ha => hs02w.letsEq ▸ (hkArgsOk a ha).1.2.1)
                  have hlets2s := st2w.exprListFvarLeavesSubS_letsEq major kArgs
                  cases hrS : st2w.exprListFvarLeavesSubS major kArgs with
                  | mk subOk st2s =>
                    rw [hrS] at hsubSp hlets2s; dsimp only at hsubSp hlets2s ⊢
                    have hs2s := NbERedStep.ofLetsEq hsubSp.2.2 hlets2s
                    have hs02s := hs02w.trans hs2s
                    by_cases hsubN : (!subOk) = true
                    · rw [ite_eq_left hsubN]; exact hkeep st2s hsubSp.2.1 hs02s
                    · rw [ite_eq_right hsubN]
                      have hsubT : subOk = true := by cases subOk <;> simp at hsubN ⊢
                      have hfabWs : (expandLets st.lets fab.toExpr).wscopedB d = true := by
                        rw [hfabExp]
                        exact wscopedB_mkAppN (by simp [Expr.wscopedB]) (fun y hy => by
                          rw [hargsExp, ← List.map_take] at hy
                          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
                          exact hs02.letsEq ▸ hwsSp.1 hwsT a ha)
                      have hfabLv : (expandLets st.lets fab.toExpr).fvarLeaves.all
                          (fun l => (expandLets st.lets major.toExpr).fvarLeaves.contains l) = true := by
                        apply fvarLeaves_all_contains_of_sub_nbe
                        intro l hl; rw [hfabExp] at hl
                        rcases mem_fvarLeaves_mkAppN_nbe _ (.const rl.ctor hd.levels) l hl with hc | ⟨x, hx, hlx⟩
                        · simp [Expr.fvarLeaves] at hc
                        · rw [hargsExp, ← List.map_take] at hx
                          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                          exact hs02w.letsEq ▸ hsubSp.1 hsubT a ha l (hs02w.letsEq.symm ▸ hlx)
                      have hct := nbeConstTyAtCtx_of_find htl (htc st2s (hs02s.limEq.trans hlim)) hsubSp.2.1
                        (hs02s.limEq ▸ hfc) (fun _ h => by cases h) rfl hcvjW (us := hd.levels)
                      cases hrC : nbeConstTyAtCtx taskCtx cvj hd.levels st2s with
                      | mk ctorTy st2a =>
                        rw [hrC] at hct; dsimp only at hct ⊢
                        have hs2a := hct.2.2.2.2.2.2
                        have hs02a := hs02s.trans hs2a
                        have hctOk : NbEExprOk (envAt st2a.taskLimit) st2a.lets ctorTy :=
                          hs2a.limEq ▸ hs2a.letsEq ▸ NbEExprOk.of_noLet hct.1 hct.2.1 hct.2.2.2.1
                        have hctWs : (expandLets st2a.lets ctorTy.toExpr).wscopedB d = true := by
                          rw [hs2a.letsEq, expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1]
                          exact wscopedB_of_fvarBoundDeep_zero d hct.2.2.2.2.1
                        have hic := ih.iotaCertsSpine d false ctorTy [] kArgs st2a hdLe hct.2.2.2.2.2.1
                          (hs02a.limEq.trans hlim) hctOk hctWs (fun _ hx => nomatch hx)
                          (fun a ha => hs02a.limEq ▸ hs02a.letsEq ▸ hkArgsOk a ha) rfl
                        cases hr3 : nbeIotaCertsSpine fuel taskCtx d false ctorTy [] kArgs st2a with
                        | err st3 =>
                          dsimp only; obtain ⟨hi3, hs3⟩ := hic.2 st3 hr3
                          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs02a.trans hs3⟩⟩
                        | ok oki st3 =>
                          obtain ⟨hi3, hs3, hcs⟩ := hic.1 oki st3 hr3
                          have hs03 := hs02a.trans hs3
                          cases oki with
                          | false => dsimp only; exact hkeep st3 hi3 hs03
                          | true =>
                            dsimp only
                            have h4 := ih.inferIO d fab st3 hdLe hi3 (hs03.limEq.trans hlim)
                              (hs03.limEq ▸ hs03.letsEq ▸ hfabOk) (hs03.letsEq ▸ hfabWs)
                            cases hr4 : nbeInferIO fuel taskCtx d fab st3 with
                            | err st4 =>
                              dsimp only; obtain ⟨hi4, hs4⟩ := h4.2 st4 hr4
                              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi4, hs03.trans hs4⟩⟩
                            | ok tf st4 =>
                              dsimp only; obtain ⟨hi4, hs4, htfOk, htfWs, hinfF⟩ := h4.1 tf st4 hr4
                              have hs04 := hs03.trans hs4
                              have h5 := ih.defeq d true tmaj tf st4 hdLe hi4 (hs04.limEq.trans hlim)
                                (hs04.limEq ▸ hs04.letsEq ▸ htmajOk) (hs4.limEq ▸ hs4.letsEq ▸ htfOk)
                                (hs04.letsEq ▸ htmajWs) (hs4.letsEq ▸ htfWs)
                              cases hr5 : nbeDefEq fuel taskCtx d true tmaj tf st4 with
                              | err st5 =>
                                dsimp only; obtain ⟨hi5, hs5⟩ := h5.2 st5 hr5
                                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi5, hs04.trans hs5⟩⟩
                              | ok okd st5 =>
                                obtain ⟨hi5, hs5, hdeS⟩ := h5.1 okd st5 hr5
                                have hs05 := hs04.trans hs5
                                cases okd with
                                | false => dsimp only; exact hkeep st5 hi5 hs05
                                | true =>
                                  dsimp only
                                  have h6 := ih.proofIrrel d fab major st5 hdLe hi5 (hs05.limEq.trans hlim)
                                    (hs05.limEq ▸ hs05.letsEq ▸ hfabOk) (hs05.limEq ▸ hs05.letsEq ▸ hmaj)
                                    (hs05.letsEq ▸ hfabWs) (hs05.letsEq ▸ hwsM)
                                  cases hr6 : nbeProofIrrel fuel taskCtx d fab major st5 with
                                  | err st6 =>
                                    dsimp only; obtain ⟨hi6, hs6⟩ := h6.2 st6 hr6
                                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi6, hs05.trans hs6⟩⟩
                                  | ok okp st6 =>
                                    obtain ⟨hi6, hs6, hpiS⟩ := h6.1 okp st6 hr6
                                    have hs06 := hs05.trans hs6
                                    cases okp with
                                    | false => dsimp only; exact hkeep st6 hi6 hs06
                                    | true =>
                                      dsimp only
                                      have hcerts := hs02a.limEq ▸ hs02a.letsEq ▸ hcs rfl
                                      rw [List.map_nil, Expr.instantiateList_nil,
                                          expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1, hct.2.2.1,
                                          List.map_take, ← hargsExp] at hcerts
                                      exact ⟨fun out st' h => by
                                        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
                                        exact ⟨hi6, hs06, hfabOk, hfabWs,
                                          .rescueK hrec hk hfc hpi hfT hinfM (hs1.limEq ▸ hs1.letsEq ▸ hredTm)
                                            hfnExp hlps hle hfabExp hfabWs hlbE hfabLv hcerts
                                            (hs03.limEq ▸ hs03.letsEq ▸ hinfF)
                                            (hs04.limEq ▸ hs04.letsEq ▸ hdeS rfl)
                                            (hs05.limEq ▸ hs05.letsEq ▸ hpiS rfl)⟩,
                                        fun _ h => nomatch h⟩
          · rw [ite_eq_right hcond]; exact hkeep st2 hi2 hs02
  | eta rl cvj T cvT caps =>
    dsimp only
    obtain ⟨cnP, cnF, tus, rfl, heta, hfc, hcvjW, hpi, hfT, hcvTW⟩ := hplan.2.1 rl cvj T cvT caps hpl
    have h1 := ih.inferIO d major st hdLe hinv hlim hmaj hwsM
    cases hr1 : nbeInferIO fuel taskCtx d major st with
    | err st1 =>
      dsimp only; obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok tm st1 =>
      dsimp only; obtain ⟨hi1, hs1, htmOk, htmWs, hinfM⟩ := h1.1 tm st1 hr1
      have h2 := ih.whnf d tm st1 hdLe hi1 (hs1.limEq.trans hlim)
        (hs1.limEq ▸ hs1.letsEq ▸ htmOk) (hs1.letsEq ▸ htmWs)
      cases hr2 : nbeWhnf fuel taskCtx d tm st1 with
      | err st2 =>
        dsimp only; obtain ⟨hi2, hs2⟩ := h2.2 st2 hr2
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
      | ok tmaj st2 =>
        dsimp only; obtain ⟨hi2, hs2, htmajOk0, htmajWs0, hredTm⟩ := h2.1 tmaj st2 hr2
        have hs02 := hs1.trans hs2
        have htmajOk : NbEExprOk (envAt st.taskLimit) st.lets tmaj := hs1.limEq ▸ hs1.letsEq ▸ htmajOk0
        have htmajWs : (expandLets st.lets tmaj.toExpr).wscopedB d = true := hs1.letsEq ▸ htmajWs0
        have hsp := hCollectAppSpineAcc_spec htmajOk.1 (acc := []) (fun _ hx => nomatch hx)
        have hspOk := hCollectAppSpineAcc_exprOk (acc := []) htmajOk (fun _ hx => nomatch hx)
        rw [List.map_nil, List.append_nil] at hsp
        cases hhd : hExprAsConst? (hCollectAppSpineAcc tmaj []).fn with
        | none => dsimp only; exact hkeep st2 hi2 hs02
        | some hd =>
          dsimp only
          have hfnRaw : (hCollectAppSpineAcc tmaj []).fn.toExpr = .const hd.name hd.levels :=
            nbeExprAsConst?_eq_some hhd
          have hga := expandLets_getApp_of_nonLetFn st.lets tmaj.toExpr
            (fun _ _ hfv => by rw [← hsp.2.2.1, hfnRaw] at hfv; exact nomatch hfv)
          have hfnExp : (expandLets st.lets tmaj.toExpr).getAppFn = .const hd.name hd.levels := by
            rw [hga.1, ← hsp.2.2.1, hfnRaw, expandLets_const]
          have hargsExp : (expandLets st.lets tmaj.toExpr).getAppArgs =
              (hCollectAppSpineAcc tmaj []).args.map (fun a => expandLets st.lets a.toExpr) := by
            rw [hga.2, ← hsp.2.2.2, List.map_map]; rfl
          by_cases hcond : (keyEqArr hd.name T && Nat.beq (hCollectAppSpineAcc tmaj []).args.length caps.etaParams &&
              Nat.beq hd.levels.length cvT.levelParams.length &&
              Ix.Kernel.capsNeverZeroFO cvT.levelParams hd.levels caps &&
              (hTowerSlotsAll taskCtx T caps.etaFields || Ix.Kernel.hRecSlotsAll taskCtx T caps.etaFields)) = true
          · rw [ite_eq_left hcond]
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨⟨⟨⟨hTT0, hplen0⟩, husl0⟩, hnz0⟩, hslots0⟩ := hcond
            have hTT : hd.name = T := keyEqArr_sound hTT0
            have hplen : (expandLets st.lets tmaj.toExpr).getAppArgs.length = caps.etaParams := by
              rw [hargsExp, List.length_map]; exact Nat.eq_of_beq_eq_true hplen0
            have husl : hd.levels.length = cvT.levelParams.length := Nat.eq_of_beq_eq_true husl0
            have hnz : capsNeverZero cvT.levelParams hd.levels caps = true := by
              rwa [capsNeverZeroFO_eq] at hnz0
            have hTIs : ((envAt st.taskLimit).find? T).isSome = true := by rw [hfT]; rfl
            have hslots : (towerSlotsAll (envAt st.taskLimit) T caps.etaFields ||
                recSlotsAll (envAt st.taskLimit) T caps.etaFields) = true := by
              rw [← hTowerSlotsAll_eq htc'.agree hTIs, ← hRecSlotsAll_eq htc'.agree hTIs]; exact hslots0
            rw [hTT] at hfnExp
            have hspArgsOk : ∀ a ∈ (hCollectAppSpineAcc tmaj []).args, NbEExprOk (envAt st.taskLimit) st.lets a ∧
                (expandLets st.lets a.toExpr).wscopedB d = true := fun a ha =>
              ⟨hspOk.2 a ha, wscopedB_getAppArgs htmajWs _ (hargsExp ▸ List.mem_map_of_mem ha)⟩
            obtain ⟨hfabArgsOk, hfabArgsE⟩ :=
              nbeEtaFabArgsE_spec htc'.agree hTIs hd.levels hspArgsOk hmaj hwsM caps.etaFields hslots
            let fabArgs := hEtaFabArgsE taskCtx T hd.levels (hCollectAppSpineAcc tmaj []).args major caps.etaFields
            let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) fabArgs
            obtain ⟨hfabW, hfabE⟩ := hMkAppN_spec (HExpr.Wf.const rl.ctor hd.levels) (fun a ha => (hfabArgsOk a ha).1.1)
            rw [HExpr.toExpr_mkConst] at hfabE
            have hfabExp : expandLets st.lets fab.toExpr =
                Expr.mkAppN (.const rl.ctor hd.levels)
                  (etaFabArgsE (envAt st.taskLimit) T hd.levels (expandLets st.lets tmaj.toExpr).getAppArgs
                    (expandLets st.lets major.toExpr) caps.etaFields) := by
              rw [hfabE, expandLets_mkAppN, expandLets_const, List.map_map]
              have h0 : fabArgs.map (expandLets st.lets ∘ HExpr.toExpr) =
                  fabArgs.map (fun a => expandLets st.lets a.toExpr) := rfl
              rw [h0, hfabArgsE, hargsExp]
            have hfabBel : fab.toExpr.letsBelow st.lets.count.toNat := by
              rw [hfabE]; exact hmkBel _ _ trivial (fun y hy => by
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hfabArgsOk a ha).1.2.1)
            have hfabCr : (expandLets st.lets fab.toExpr).constsResolve (envAt st.taskLimit) = true := by
              rw [hfabE, expandLets_mkAppN, expandLets_const, List.map_map]
              exact constsResolve_mkAppN _ _ (by simp [Expr.constsResolve, hfc]) (fun y hy => by
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hfabArgsOk a ha).1.2.2)
            have hfabOk : NbEExprOk (envAt st.taskLimit) st.lets fab := ⟨hfabW, hfabBel, hfabCr⟩
            by_cases hlbN : (!HExpr.looseBVarsBounded 0 fab) = true
            · rw [ite_eq_left hlbN]; exact hkeep st2 hi2 hs02
            · rw [ite_eq_right hlbN]
              have hlbH : HExpr.looseBVarsBounded 0 fab = true := by
                cases h0 : HExpr.looseBVarsBounded 0 fab <;> simp [h0] at hlbN ⊢
              have hlbE : (expandLets st.lets fab.toExpr).looseBVarsBounded 0 = true :=
                expandLets_looseBVarsBounded_zero hinv.letsInv hfabOk hlbH
              have hmajStep :
                  let r : NbEBoolMemoRes :=
                    if Nat.beq caps.etaFields 0 then ⟨true, st2⟩ else st2.wscopedS d major
                  (r.ok = true → caps.etaFields = 0 ∨ (expandLets st.lets major.toExpr).wscopedB d = true) ∧
                  NbEWorkerInv ctxF envAt lps r.st ∧ NbERedStep st2 r.st := by
                dsimp only
                by_cases hf0 : Nat.beq caps.etaFields 0 = true
                · rw [ite_eq_left hf0]; exact ⟨fun _ => Or.inl (Nat.eq_of_beq_eq_true hf0), hi2, .refl _⟩
                · rw [ite_eq_right hf0]
                  have hwsM' := NbEWorkerState.wscopedS_sound hi2 hdLe hmaj.1
                  exact ⟨fun hok => Or.inr (hs02.letsEq ▸ hwsM'.1 hok), hwsM'.2.1,
                         NbERedStep.ofLetsEq hwsM'.2.2 (st2.wscopedS_letsEq d major)⟩
              cases hrM : (if Nat.beq caps.etaFields 0 = true then NbEBoolMemoRes.mk true st2 else st2.wscopedS d major) with
              | mk majOk st2m =>
                rw [hrM] at hmajStep; dsimp only at hmajStep ⊢
                have hs02m := hs02.trans hmajStep.2.2
                by_cases hmN : (!majOk) = true
                · rw [ite_eq_left hmN]; exact hkeep st2m hmajStep.2.1 hs02m
                · rw [ite_eq_right hmN]
                  have hmT : majOk = true := by cases majOk <;> simp at hmN ⊢
                  have hwsSp := NbEWorkerState.exprListWscopedS_sound hmajStep.2.1 hdLe
                    (es := (hCollectAppSpineAcc tmaj []).args) (fun a ha => (hspArgsOk a ha).1.1)
                  have hlets2w := st2m.exprListWscopedS_letsEq d (hCollectAppSpineAcc tmaj []).args
                  cases hrW : st2m.exprListWscopedS d (hCollectAppSpineAcc tmaj []).args with
                  | mk wsOk st2w =>
                    rw [hrW] at hwsSp hlets2w; dsimp only at hwsSp hlets2w ⊢
                    have hs2w := NbERedStep.ofLetsEq hwsSp.2.2 hlets2w
                    have hs02w := hs02m.trans hs2w
                    by_cases hwsN : (!wsOk) = true
                    · rw [ite_eq_left hwsN]; exact hkeep st2w hwsSp.2.1 hs02w
                    · rw [ite_eq_right hwsN]
                      have hwsT : wsOk = true := by cases wsOk <;> simp at hwsN ⊢
                      have hsubSp := NbEWorkerState.exprListFvarLeavesSubS_sound hwsSp.2.1 hmaj.1
                        (hs02w.letsEq ▸ hmaj.2.1) (fun a ha => (hspArgsOk a ha).1.1)
                        (fun a ha => hs02w.letsEq ▸ (hspArgsOk a ha).1.2.1)
                      have hlets2s := st2w.exprListFvarLeavesSubS_letsEq major (hCollectAppSpineAcc tmaj []).args
                      cases hrS : st2w.exprListFvarLeavesSubS major (hCollectAppSpineAcc tmaj []).args with
                      | mk subOk st2s =>
                        rw [hrS] at hsubSp hlets2s; dsimp only at hsubSp hlets2s ⊢
                        have hs2s := NbERedStep.ofLetsEq hsubSp.2.2 hlets2s
                        have hs02s := hs02w.trans hs2s
                        by_cases hsubN : (!subOk) = true
                        · rw [ite_eq_left hsubN]; exact hkeep st2s hsubSp.2.1 hs02s
                        · rw [ite_eq_right hsubN]
                          have hsubT : subOk = true := by cases subOk <;> simp at hsubN ⊢
                          have hfabWs : (expandLets st.lets fab.toExpr).wscopedB d = true := by
                            rw [hfabExp]
                            exact wscopedB_mkAppN (by simp [Expr.wscopedB]) (wscopedB_etaFabArgsE_nbe (hmajStep.1 hmT) (fun x hx => by
                              rw [hargsExp] at hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                              exact hs02m.letsEq ▸ hwsSp.1 hwsT a ha))
                          have hfabLv : (expandLets st.lets fab.toExpr).fvarLeaves.all
                              (fun l => (expandLets st.lets major.toExpr).fvarLeaves.contains l) = true := by
                            apply fvarLeaves_all_contains_of_sub_nbe
                            intro l hl; rw [hfabExp] at hl
                            rcases mem_fvarLeaves_mkAppN_nbe _ (.const rl.ctor hd.levels) l hl with hc | ⟨x, hx, hlx⟩
                            · simp [Expr.fvarLeaves] at hc
                            · exact fvarLeaves_etaFabArgsE_nbe (fun y hy l' hl' => by
                                rw [hargsExp] at hy; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
                                exact hs02w.letsEq ▸ hsubSp.1 hsubT a ha l' (hs02w.letsEq.symm ▸ hl')) x hx l hlx
                          have hct := nbeConstTyAtCtx_of_find htl (htc st2s (hs02s.limEq.trans hlim)) hsubSp.2.1
                            (hs02s.limEq ▸ hfc) (fun _ h => by cases h) rfl hcvjW (us := hd.levels)
                          cases hrC : nbeConstTyAtCtx taskCtx cvj hd.levels st2s with
                          | mk ctorTy st2a =>
                            rw [hrC] at hct; dsimp only at hct ⊢
                            have hs2a := hct.2.2.2.2.2.2
                            have hs02a := hs02s.trans hs2a
                            have hctOk : NbEExprOk (envAt st2a.taskLimit) st2a.lets ctorTy :=
                              hs2a.limEq ▸ hs2a.letsEq ▸ NbEExprOk.of_noLet hct.1 hct.2.1 hct.2.2.2.1
                            have hctWs : (expandLets st2a.lets ctorTy.toExpr).wscopedB d = true := by
                              rw [hs2a.letsEq, expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1]
                              exact wscopedB_of_fvarBoundDeep_zero d hct.2.2.2.2.1
                            have hic := ih.iotaCertsSpine d false ctorTy [] fabArgs st2a hdLe hct.2.2.2.2.2.1
                              (hs02a.limEq.trans hlim) hctOk hctWs (fun _ hx => nomatch hx)
                              (fun a ha => hs02a.limEq ▸ hs02a.letsEq ▸ hfabArgsOk a ha) rfl
                            cases hr3 : nbeIotaCertsSpine fuel taskCtx d false ctorTy [] fabArgs st2a with
                            | err st3 =>
                              dsimp only; obtain ⟨hi3, hs3⟩ := hic.2 st3 hr3
                              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs02a.trans hs3⟩⟩
                            | ok oki st3 =>
                              obtain ⟨hi3, hs3, hcs⟩ := hic.1 oki st3 hr3
                              have hs03 := hs02a.trans hs3
                              cases oki with
                              | false => dsimp only; exact hkeep st3 hi3 hs03
                              | true =>
                                dsimp only
                                have hcerts := hs02a.limEq ▸ hs02a.letsEq ▸ hcs rfl
                                rw [List.map_nil, Expr.instantiateList_nil,
                                    expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1, hct.2.2.1,
                                    hfabArgsE, ← hargsExp] at hcerts
                                have hse := ih.structEtaCertWith d fab major (expandLets st.lets tm.toExpr) tmaj st3 hdLe hi3
                                  (hs03.limEq.trans hlim)
                                  (hs03.limEq ▸ hs03.letsEq ▸ hfabOk) (hs03.limEq ▸ hs03.letsEq ▸ hmaj)
                                  (hs03.limEq ▸ hs03.letsEq ▸ htmajOk)
                                  (hs03.letsEq ▸ hfabWs) (hs03.letsEq ▸ hwsM) (hs03.letsEq ▸ htmajWs)
                                  (hs03.limEq ▸ hs03.letsEq ▸ hinfM)
                                  (by rw [hs03.limEq, hs03.letsEq, ← hs1.limEq, ← hs1.letsEq]; exact hredTm)
                                cases hr4 : nbeStructEtaCertWith fuel taskCtx d fab major tmaj st3 with
                                | err st4 =>
                                  dsimp only; obtain ⟨hi4, hs4⟩ := hse.2 st4 hr4
                                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi4, hs03.trans hs4⟩⟩
                                | ok okE st4 =>
                                  obtain ⟨hi4, hs4, hdeE⟩ := hse.1 okE st4 hr4
                                  have hs04 := hs03.trans hs4
                                  cases okE with
                                  | true =>
                                    dsimp only
                                    have hprojC : towerSlotsAll (envAt st.taskLimit) T caps.etaFields = false →
                                        EtaProjCerts (envAt st.taskLimit) d T hd.levels
                                          (expandLets st.lets tmaj.toExpr).getAppArgs
                                          (expandLets st.lets major.toExpr) cvT.toConstantVal.levelParams
                                          (List.range caps.etaFields) := fun htwF => by
                                      have hp := ih.structEtaCertWith_proj d fab major tmaj T hd.levels cvT.toConstantVal caps
                                        st3 st4 hdLe hi3 (hs03.limEq.trans hlim)
                                        (hs03.limEq ▸ hs03.letsEq ▸ hfabOk) (hs03.limEq ▸ hs03.letsEq ▸ hmaj)
                                        (hs03.limEq ▸ hs03.letsEq ▸ htmajOk)
                                        (hs03.letsEq ▸ hfabWs) (hs03.letsEq ▸ hwsM) (hs03.letsEq ▸ htmajWs)
                                        (hs03.letsEq ▸ hfnExp) (hs03.limEq ▸ hfT) (hs03.limEq ▸ htwF) hr4
                                      exact hs03.limEq ▸ hs03.letsEq ▸ hp
                                    exact ⟨fun out st' h => by
                                      obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
                                      exact ⟨hi4, hs04, hfabOk, hfabWs,
                                        .rescueEta hrec heta hfc hpi hfT hinfM (hs1.limEq ▸ hs1.letsEq ▸ hredTm)
                                          hfnExp hplen husl hnz hfabExp hfabWs hlbE hfabLv hcerts hprojC
                                          (hs03.limEq ▸ hs03.letsEq ▸ hdeE rfl)⟩,
                                      fun _ h => nomatch h⟩
                                  | false =>
                                    dsimp only
                                    by_cases hf0 : Nat.beq caps.etaFields 0 = true
                                    · rw [ite_eq_left hf0]
                                      have hnf0 : caps.etaFields = 0 := Nat.eq_of_beq_eq_true hf0
                                      have h5 := ih.proofIrrel d fab major st4 hdLe hi4 (hs04.limEq.trans hlim)
                                        (hs04.limEq ▸ hs04.letsEq ▸ hfabOk) (hs04.limEq ▸ hs04.letsEq ▸ hmaj)
                                        (hs04.letsEq ▸ hfabWs) (hs04.letsEq ▸ hwsM)
                                      cases hr5 : nbeProofIrrel fuel taskCtx d fab major st4 with
                                      | err st5 =>
                                        dsimp only; obtain ⟨hi5, hs5⟩ := h5.2 st5 hr5
                                        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi5, hs04.trans hs5⟩⟩
                                      | ok okp st5 =>
                                        obtain ⟨hi5, hs5, hpiS⟩ := h5.1 okp st5 hr5
                                        have hs05 := hs04.trans hs5
                                        cases okp with
                                        | false => dsimp only; exact hkeep st5 hi5 hs05
                                        | true =>
                                          dsimp only
                                          have hprojC0 : towerSlotsAll (envAt st.taskLimit) T caps.etaFields = false →
                                              EtaProjCerts (envAt st.taskLimit) d T hd.levels
                                                (expandLets st.lets tmaj.toExpr).getAppArgs
                                                (expandLets st.lets major.toExpr) cvT.toConstantVal.levelParams
                                                (List.range caps.etaFields) := fun _ => by
                                            rw [hnf0, List.range_zero]; exact .nil
                                          exact ⟨fun out st' h => by
                                            obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
                                            exact ⟨hi5, hs05, hfabOk, hfabWs,
                                              .rescueEta hrec heta hfc hpi hfT hinfM (hs1.limEq ▸ hs1.letsEq ▸ hredTm)
                                                hfnExp hplen husl hnz hfabExp hfabWs hlbE hfabLv hcerts hprojC0
                                                (hs04.limEq ▸ hs04.letsEq ▸ hpiS rfl)⟩,
                                            fun _ h => nomatch h⟩
                                    · rw [ite_eq_right hf0]; exact hkeep st4 hi4 hs04
          · rw [ite_eq_right hcond]; exact hkeep st2 hi2 hs02
  | andR rl cvj cnP =>
    dsimp only
    obtain ⟨cnF, tus, cvT, caps, rfl, hfc, hcvjW, hpi, hfAnd⟩ := hplan.2.2 rl cvj cnP hpl
    have h1 := ih.inferIO d major st hdLe hinv hlim hmaj hwsM
    cases hr1 : nbeInferIO fuel taskCtx d major st with
    | err st1 =>
      dsimp only; obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok tm st1 =>
      dsimp only; obtain ⟨hi1, hs1, htmOk, htmWs, hinfM⟩ := h1.1 tm st1 hr1
      have h2 := ih.whnf d tm st1 hdLe hi1 (hs1.limEq.trans hlim)
        (hs1.limEq ▸ hs1.letsEq ▸ htmOk) (hs1.letsEq ▸ htmWs)
      cases hr2 : nbeWhnf fuel taskCtx d tm st1 with
      | err st2 =>
        dsimp only; obtain ⟨hi2, hs2⟩ := h2.2 st2 hr2
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
      | ok tmaj st2 =>
        dsimp only; obtain ⟨hi2, hs2, htmajOk0, htmajWs0, hredTm⟩ := h2.1 tmaj st2 hr2
        have hs02 := hs1.trans hs2
        have htmajOk : NbEExprOk (envAt st.taskLimit) st.lets tmaj := hs1.limEq ▸ hs1.letsEq ▸ htmajOk0
        have htmajWs : (expandLets st.lets tmaj.toExpr).wscopedB d = true := hs1.letsEq ▸ htmajWs0
        have hsp := hCollectAppSpineAcc_spec htmajOk.1 (acc := []) (fun _ hx => nomatch hx)
        have hspOk := hCollectAppSpineAcc_exprOk (acc := []) htmajOk (fun _ hx => nomatch hx)
        rw [List.map_nil, List.append_nil] at hsp
        cases hhd : hExprAsConst? (hCollectAppSpineAcc tmaj []).fn with
        | none => dsimp only; exact hkeep st2 hi2 hs02
        | some hd =>
          dsimp only
          have hfnRaw : (hCollectAppSpineAcc tmaj []).fn.toExpr = .const hd.name hd.levels :=
            nbeExprAsConst?_eq_some hhd
          have hga := expandLets_getApp_of_nonLetFn st.lets tmaj.toExpr
            (fun _ _ hfv => by rw [← hsp.2.2.1, hfnRaw] at hfv; exact nomatch hfv)
          have hfnExp : (expandLets st.lets tmaj.toExpr).getAppFn = .const hd.name hd.levels := by
            rw [hga.1, ← hsp.2.2.1, hfnRaw, expandLets_const]
          have hargsExp : (expandLets st.lets tmaj.toExpr).getAppArgs =
              (hCollectAppSpineAcc tmaj []).args.map (fun a => expandLets st.lets a.toExpr) := by
            rw [hga.2, ← hsp.2.2.2, List.map_map]; rfl
          by_cases hcond : (keyEqArr hd.name andName && Nat.beq (hCollectAppSpineAcc tmaj []).args.length cnP &&
              Nat.beq cvj.levelParams.length hd.levels.length &&
              hAndRescueSlots taskCtx rl.ctor cnP hd.levels) = true
          · rw [ite_eq_left hcond]
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨⟨⟨handEq0, hplen0⟩, hlps0⟩, hslots0⟩ := hcond
            have handEq : hd.name = andName := keyEqArr_sound handEq0
            have hplen : (expandLets st.lets tmaj.toExpr).getAppArgs.length = cnP := by
              rw [hargsExp, List.length_map]; exact Nat.eq_of_beq_eq_true hplen0
            have hlps : cvj.levelParams.length = hd.levels.length := Nat.eq_of_beq_eq_true hlps0
            have handIs : ((envAt st.taskLimit).find? andName).isSome = true := by rw [hfAnd]; rfl
            have hslots : AndRescueSlotsSem (envAt st.taskLimit) rl.ctor cnP hd.levels :=
              hAndRescueSlots_sound htc'.agree handIs hslots0
            rw [handEq] at hfnExp
            have hspArgsOk : ∀ a ∈ (hCollectAppSpineAcc tmaj []).args, NbEExprOk (envAt st.taskLimit) st.lets a ∧
                (expandLets st.lets a.toExpr).wscopedB d = true := fun a ha =>
              ⟨hspOk.2 a ha, wscopedB_getAppArgs htmajWs _ (hargsExp ▸ List.mem_map_of_mem ha)⟩
            have hp0Ok : NbEExprOk (envAt st.taskLimit) st.lets (HExpr.mkProj andName 0 major) ∧
                (expandLets st.lets (HExpr.mkProj andName 0 major).toExpr).wscopedB d = true :=
              ⟨⟨.proj andName 0 hmaj.1, by rw [HExpr.toExpr_mkProj]; exact hmaj.2.1,
                by rw [HExpr.toExpr_mkProj, expandLets_proj, Expr.constsResolve, Bool.and_eq_true]; exact ⟨handIs, hmaj.2.2⟩⟩,
               by rw [HExpr.toExpr_mkProj, expandLets_proj, Expr.wscopedB]; exact hwsM⟩
            have hp1Ok : NbEExprOk (envAt st.taskLimit) st.lets (HExpr.mkProj andName 1 major) ∧
                (expandLets st.lets (HExpr.mkProj andName 1 major).toExpr).wscopedB d = true :=
              ⟨⟨.proj andName 1 hmaj.1, by rw [HExpr.toExpr_mkProj]; exact hmaj.2.1,
                by rw [HExpr.toExpr_mkProj, expandLets_proj, Expr.constsResolve, Bool.and_eq_true]; exact ⟨handIs, hmaj.2.2⟩⟩,
               by rw [HExpr.toExpr_mkProj, expandLets_proj, Expr.wscopedB]; exact hwsM⟩
            let fabArgs := (hCollectAppSpineAcc tmaj []).args ++ [HExpr.mkProj andName 0 major, HExpr.mkProj andName 1 major]
            let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) fabArgs
            have hfabArgsOk : ∀ a ∈ fabArgs, NbEExprOk (envAt st.taskLimit) st.lets a ∧
                (expandLets st.lets a.toExpr).wscopedB d = true := fun a ha => by
              rcases List.mem_append.mp ha with h1 | h2
              · exact hspArgsOk a h1
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl; exact hp0Ok; exact hp1Ok
            have hfabArgsE : fabArgs.map (fun a => expandLets st.lets a.toExpr) =
                (expandLets st.lets tmaj.toExpr).getAppArgs ++
                  [.proj andName 0 (expandLets st.lets major.toExpr), .proj andName 1 (expandLets st.lets major.toExpr)] := by
              simp only [fabArgs, List.map_append, List.map_cons, List.map_nil,
                HExpr.toExpr_mkProj, expandLets_proj, ← hargsExp]
            obtain ⟨hfabW, hfabE⟩ := hMkAppN_spec (HExpr.Wf.const rl.ctor hd.levels) (fun a ha => (hfabArgsOk a ha).1.1)
            rw [HExpr.toExpr_mkConst] at hfabE
            have hfabExp : expandLets st.lets fab.toExpr =
                Expr.mkAppN (.const rl.ctor hd.levels)
                  ((expandLets st.lets tmaj.toExpr).getAppArgs ++
                    [.proj andName 0 (expandLets st.lets major.toExpr), .proj andName 1 (expandLets st.lets major.toExpr)]) := by
              rw [hfabE, expandLets_mkAppN, expandLets_const, List.map_map]
              have h0 : fabArgs.map (expandLets st.lets ∘ HExpr.toExpr) =
                  fabArgs.map (fun a => expandLets st.lets a.toExpr) := rfl
              rw [h0, hfabArgsE]
            have hfabBel : fab.toExpr.letsBelow st.lets.count.toNat := by
              rw [hfabE]; exact hmkBel _ _ trivial (fun y hy => by
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hfabArgsOk a ha).1.2.1)
            have hfabCr : (expandLets st.lets fab.toExpr).constsResolve (envAt st.taskLimit) = true := by
              rw [hfabE, expandLets_mkAppN, expandLets_const, List.map_map]
              exact constsResolve_mkAppN _ _ (by simp [Expr.constsResolve, hfc]) (fun y hy => by
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hfabArgsOk a ha).1.2.2)
            have hfabOk : NbEExprOk (envAt st.taskLimit) st.lets fab := ⟨hfabW, hfabBel, hfabCr⟩
            by_cases hlbN : (!HExpr.looseBVarsBounded 0 fab) = true
            · rw [ite_eq_left hlbN]; exact hkeep st2 hi2 hs02
            · rw [ite_eq_right hlbN]
              have hlbH : HExpr.looseBVarsBounded 0 fab = true := by
                cases h0 : HExpr.looseBVarsBounded 0 fab <;> simp [h0] at hlbN ⊢
              have hlbE : (expandLets st.lets fab.toExpr).looseBVarsBounded 0 = true :=
                expandLets_looseBVarsBounded_zero hinv.letsInv hfabOk hlbH
              have hmajSp := NbEWorkerState.wscopedS_sound hi2 hdLe hmaj.1
              have hlets2m := st2.wscopedS_letsEq d major
              cases hrM : st2.wscopedS d major with
              | mk majOk st2m =>
                rw [hrM] at hmajSp hlets2m; dsimp only at hmajSp hlets2m ⊢
                have hs2m := NbERedStep.ofLetsEq hmajSp.2.2 hlets2m
                have hs02m := hs02.trans hs2m
                by_cases hmN : (!majOk) = true
                · rw [ite_eq_left hmN]; exact hkeep st2m hmajSp.2.1 hs02m
                · rw [ite_eq_right hmN]
                  have hmT : majOk = true := by cases majOk <;> simp at hmN ⊢
                  have hwsSp := NbEWorkerState.exprListWscopedS_sound hmajSp.2.1 hdLe
                    (es := (hCollectAppSpineAcc tmaj []).args) (fun a ha => (hspArgsOk a ha).1.1)
                  have hlets2w := st2m.exprListWscopedS_letsEq d (hCollectAppSpineAcc tmaj []).args
                  cases hrW : st2m.exprListWscopedS d (hCollectAppSpineAcc tmaj []).args with
                  | mk wsOk st2w =>
                    rw [hrW] at hwsSp hlets2w; dsimp only at hwsSp hlets2w ⊢
                    have hs2w := NbERedStep.ofLetsEq hwsSp.2.2 hlets2w
                    have hs02w := hs02m.trans hs2w
                    by_cases hwsN : (!wsOk) = true
                    · rw [ite_eq_left hwsN]; exact hkeep st2w hwsSp.2.1 hs02w
                    · rw [ite_eq_right hwsN]
                      have hwsT : wsOk = true := by cases wsOk <;> simp at hwsN ⊢
                      have hsubSp := NbEWorkerState.exprListFvarLeavesSubS_sound hwsSp.2.1 hmaj.1
                        (hs02w.letsEq ▸ hmaj.2.1) (fun a ha => (hspArgsOk a ha).1.1)
                        (fun a ha => hs02w.letsEq ▸ (hspArgsOk a ha).1.2.1)
                      have hlets2s := st2w.exprListFvarLeavesSubS_letsEq major (hCollectAppSpineAcc tmaj []).args
                      cases hrS : st2w.exprListFvarLeavesSubS major (hCollectAppSpineAcc tmaj []).args with
                      | mk subOk st2s =>
                        rw [hrS] at hsubSp hlets2s; dsimp only at hsubSp hlets2s ⊢
                        have hs2s := NbERedStep.ofLetsEq hsubSp.2.2 hlets2s
                        have hs02s := hs02w.trans hs2s
                        by_cases hsubN : (!subOk) = true
                        · rw [ite_eq_left hsubN]; exact hkeep st2s hsubSp.2.1 hs02s
                        · rw [ite_eq_right hsubN]
                          have hsubT : subOk = true := by cases subOk <;> simp at hsubN ⊢
                          have hfabWs : (expandLets st.lets fab.toExpr).wscopedB d = true := by
                            rw [hfabExp]
                            exact wscopedB_mkAppN (by simp [Expr.wscopedB]) (fun y hy => by
                              rcases List.mem_append.mp hy with h1 | h2
                              · rw [hargsExp] at h1; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
                                exact hs02m.letsEq ▸ hwsSp.1 hwsT a ha
                              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                                rcases h2 with rfl | rfl <;>
                                  simpa [Expr.wscopedB] using (hs02.letsEq ▸ hmajSp.1 hmT))
                          have hfabLv : (expandLets st.lets fab.toExpr).fvarLeaves.all
                              (fun l => (expandLets st.lets major.toExpr).fvarLeaves.contains l) = true := by
                            apply fvarLeaves_all_contains_of_sub_nbe
                            intro l hl; rw [hfabExp] at hl
                            rcases mem_fvarLeaves_mkAppN_nbe _ (.const rl.ctor hd.levels) l hl with hc | ⟨x, hx, hlx⟩
                            · simp [Expr.fvarLeaves] at hc
                            · rcases List.mem_append.mp hx with h1 | h2
                              · rw [hargsExp] at h1; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
                                exact hs02w.letsEq ▸ hsubSp.1 hsubT a ha l (hs02w.letsEq.symm ▸ hlx)
                              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                                rcases h2 with rfl | rfl <;> simpa [Expr.fvarLeaves] using hlx
                          have hct := nbeConstTyAtCtx_of_find htl (htc st2s (hs02s.limEq.trans hlim)) hsubSp.2.1
                            (hs02s.limEq ▸ hfc) (fun _ h => by cases h) rfl hcvjW (us := hd.levels)
                          cases hrC : nbeConstTyAtCtx taskCtx cvj hd.levels st2s with
                          | mk ctorTy st2a =>
                            rw [hrC] at hct; dsimp only at hct ⊢
                            have hs2a := hct.2.2.2.2.2.2
                            have hs02a := hs02s.trans hs2a
                            have hctOk : NbEExprOk (envAt st2a.taskLimit) st2a.lets ctorTy :=
                              hs2a.limEq ▸ hs2a.letsEq ▸ NbEExprOk.of_noLet hct.1 hct.2.1 hct.2.2.2.1
                            have hctWs : (expandLets st2a.lets ctorTy.toExpr).wscopedB d = true := by
                              rw [hs2a.letsEq, expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1]
                              exact wscopedB_of_fvarBoundDeep_zero d hct.2.2.2.2.1
                            have hic := ih.iotaCertsSpine d false ctorTy [] fabArgs st2a hdLe hct.2.2.2.2.2.1
                              (hs02a.limEq.trans hlim) hctOk hctWs (fun _ hx => nomatch hx)
                              (fun a ha => hs02a.limEq ▸ hs02a.letsEq ▸ hfabArgsOk a ha) rfl
                            cases hr3 : nbeIotaCertsSpine fuel taskCtx d false ctorTy [] fabArgs st2a with
                            | err st3 =>
                              dsimp only; obtain ⟨hi3, hs3⟩ := hic.2 st3 hr3
                              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs02a.trans hs3⟩⟩
                            | ok oki st3 =>
                              obtain ⟨hi3, hs3, hcs⟩ := hic.1 oki st3 hr3
                              have hs03 := hs02a.trans hs3
                              cases oki with
                              | false => dsimp only; exact hkeep st3 hi3 hs03
                              | true =>
                                dsimp only
                                have h4 := ih.inferIO d fab st3 hdLe hi3 (hs03.limEq.trans hlim)
                                  (hs03.limEq ▸ hs03.letsEq ▸ hfabOk) (hs03.letsEq ▸ hfabWs)
                                cases hr4 : nbeInferIO fuel taskCtx d fab st3 with
                                | err st4 =>
                                  dsimp only; obtain ⟨hi4, hs4⟩ := h4.2 st4 hr4
                                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi4, hs03.trans hs4⟩⟩
                                | ok tf st4 =>
                                  dsimp only; obtain ⟨hi4, hs4, htfOk, htfWs, hinfF⟩ := h4.1 tf st4 hr4
                                  have hs04 := hs03.trans hs4
                                  have h5 := ih.defeq d true tmaj tf st4 hdLe hi4 (hs04.limEq.trans hlim)
                                    (hs04.limEq ▸ hs04.letsEq ▸ htmajOk) (hs4.limEq ▸ hs4.letsEq ▸ htfOk)
                                    (hs04.letsEq ▸ htmajWs) (hs4.letsEq ▸ htfWs)
                                  cases hr5 : nbeDefEq fuel taskCtx d true tmaj tf st4 with
                                  | err st5 =>
                                    dsimp only; obtain ⟨hi5, hs5⟩ := h5.2 st5 hr5
                                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi5, hs04.trans hs5⟩⟩
                                  | ok okd st5 =>
                                    obtain ⟨hi5, hs5, hdeS⟩ := h5.1 okd st5 hr5
                                    have hs05 := hs04.trans hs5
                                    cases okd with
                                    | false => dsimp only; exact hkeep st5 hi5 hs05
                                    | true =>
                                      dsimp only
                                      have h6 := ih.proofIrrel d fab major st5 hdLe hi5 (hs05.limEq.trans hlim)
                                        (hs05.limEq ▸ hs05.letsEq ▸ hfabOk) (hs05.limEq ▸ hs05.letsEq ▸ hmaj)
                                        (hs05.letsEq ▸ hfabWs) (hs05.letsEq ▸ hwsM)
                                      cases hr6 : nbeProofIrrel fuel taskCtx d fab major st5 with
                                      | err st6 =>
                                        dsimp only; obtain ⟨hi6, hs6⟩ := h6.2 st6 hr6
                                        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi6, hs05.trans hs6⟩⟩
                                      | ok okp st6 =>
                                        obtain ⟨hi6, hs6, hpiS⟩ := h6.1 okp st6 hr6
                                        have hs06 := hs05.trans hs6
                                        cases okp with
                                        | false => dsimp only; exact hkeep st6 hi6 hs06
                                        | true =>
                                          dsimp only
                                          have hcerts := hs02a.limEq ▸ hs02a.letsEq ▸ hcs rfl
                                          rw [List.map_nil, Expr.instantiateList_nil,
                                              expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1, hct.2.2.1,
                                              hfabArgsE] at hcerts
                                          exact ⟨fun out st' h => by
                                            obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
                                            exact ⟨hi6, hs06, hfabOk, hfabWs,
                                              .rescueAnd hrec hfc hpi hfAnd hinfM (hs1.limEq ▸ hs1.letsEq ▸ hredTm)
                                                hfnExp hplen hlps hslots hfabExp hfabWs hlbE hfabLv hcerts
                                                (hs03.limEq ▸ hs03.letsEq ▸ hinfF)
                                                (hs04.limEq ▸ hs04.letsEq ▸ hdeS rfl)
                                                (hs05.limEq ▸ hs05.letsEq ▸ hpiS rfl)⟩,
                                            fun _ h => nomatch h⟩
          · rw [ite_eq_right hcond]; exact hkeep st2 hi2 hs02

end Part2aSteps

end Ix.ConIx.Verify
