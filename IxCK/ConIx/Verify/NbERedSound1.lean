module

public import IxCK.ConIx.Verify.NbERedHelpers
import all IxCK.Kernel.Verify.NativeTypes
import all IxCK.Kernel.Verify.Level

@[expose] public section

/-!
# NbE Reduction Soundness — Part 1 (`IxCK.ConIx.Verify.NbERedSound1`)

Layer 3b of the formal soundness proof for `IxCK.ConIx.NbERed`:
1. Shared depth-lifting (`red_lift_depth`, `defEq_lift_depth`, `infer_lift_depth`),
   spine/list helpers, and `expandLets`-lifted helper specs (`nbeStripEqSuffix_spec`,
   `nbeStructEtaHead_sound`, `nbeStructUnitHead_sound`, `nbeEtaProjs_spec`,
   `nbeIsUnitLikeTy_sound`, `nbeSameHeadMatch_spec`, `nbeClassifyStuck_spec`,
   `nbeExtractBinderPair_spec`).
2. Step lemmas for the first 14 mutual functions of `NbERed.lean`:
   - `step_nbeDefEqList`
   - `step_nbeDefEqMaskedNonProof`
   - `step_nbeDefEqMaskedProofs`
   - `step_nbeDefEqConstSpineMasked` (formal proof-blanking spine soundness!)
   - `step_nbeIotaCertsSpine`
   - `step_nbeStructEtaProjCerts`
   - `step_nbeStructEtaCertWith_both`
   - `step_nbeStructUnitCert`
   - `step_nbeProofIrrel`
   - `step_nbePropIrrel`
   - `step_nbeStuckIrrel`
   - `step_nbeEtaCert`
   - `step_nbeDefEqTele`
   - `step_nbeDefEqStuck`

All unfolding of the 29-function `mutual` block uses `rfl` `_succ` equations so
Lean never invokes the monolithic equational-theorem generator (keeps build < 5s, < 2 GiB RSS).
-/

namespace Ix.ConIx.Verify

open Ix.Kernel
open Ix.Kernel.Rules
open Ix.Kernel.Verify
open Ix.ConIx

/-! ## Section 1: Depth-Lifting, Spine/List & `expandLets`-Lifted Helpers -/

theorem red_lift_depth {env : Env .anon} (hwf : EnvWF env) {k d : Nat} (hle : k ≤ d)
    {e e' : Expr .anon} (hwe : e.wscopedB k = true) (hwe' : e'.wscopedB k = true)
    (hr : Red env k e e') : Red env d e e' := by
  have hl := Red.lift (EnvExt.refl env) (StoreClosed.of_envWF hwf) (p := k) (g := d - k) hr
  rw [renFV_lift_of_wscoped (Nat.le_refl k) hwe, renFV_lift_of_wscoped (Nat.le_refl k) hwe',
      Nat.add_sub_cancel' hle] at hl
  exact hl

theorem defEq_lift_depth {env : Env .anon} (hwf : EnvWF env) {k d : Nat} (hle : k ≤ d)
    {a b : Expr .anon} (hwa : a.wscopedB k = true) (hwb : b.wscopedB k = true)
    (hde : DefEq env k a b) : DefEq env d a b := by
  have hl := DefEq.lift (EnvExt.refl env) (StoreClosed.of_envWF hwf) (p := k) (g := d - k) hde
  rw [renFV_lift_of_wscoped (Nat.le_refl k) hwa, renFV_lift_of_wscoped (Nat.le_refl k) hwb,
      Nat.add_sub_cancel' hle] at hl
  exact hl

theorem infer_lift_depth {env : Env .anon} (hwf : EnvWF env) {g : Grade} {k d : Nat} (hle : k ≤ d)
    {e t : Expr .anon} (hwe : e.wscopedB k = true) (hwt : t.wscopedB k = true)
    (hi : Infer env g k e t) : Infer env g d e t := by
  have hl := Infer.lift (EnvExt.refl env) (StoreClosed.of_envWF hwf) (p := k) (g := d - k) hi
  rw [renFV_lift_of_wscoped (Nat.le_refl k) hwe, renFV_lift_of_wscoped (Nat.le_refl k) hwt,
      Nat.add_sub_cancel' hle] at hl
  exact hl

theorem red_mkAppN_fn {env : Env .anon} {d : Nat} {f f' : Expr .anon}
    (hf : Red env d f f') : ∀ args : List (Expr .anon), Red env d (f.mkAppN args) (f'.mkAppN args)
  | [] => hf
  | _ :: rest => red_mkAppN_fn (.appFn hf) rest

theorem defEqList_append {env : Env .anon} {d : Nat} :
    ∀ {xs₁ ys₁ xs₂ ys₂ : List (Expr .anon)},
      DefEqList env d xs₁ ys₁ → DefEqList env d xs₂ ys₂ →
      DefEqList env d (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | [], [], _, _, .nil, h2 => h2
  | _ :: _, _ :: _, _, _, .cons h h1, h2 => .cons h (defEqList_append h1 h2)

theorem defEqList_reverse {env : Env .anon} {d : Nat} :
    ∀ {xs ys : List (Expr .anon)}, DefEqList env d xs ys → DefEqList env d xs.reverse ys.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hr => by
    simp only [List.reverse_cons]
    exact defEqList_append (defEqList_reverse hr) (.cons h .nil)

theorem defEq_mkAppN {env : Env .anon} {d : Nat} :
    ∀ {f₁ f₂ : Expr .anon} {xs ys : List (Expr .anon)},
      DefEq env d f₁ f₂ → DefEqList env d xs ys →
      DefEq env d (Expr.mkAppN f₁ xs) (Expr.mkAppN f₂ ys)
  | _, _, [], [], hf, .nil => hf
  | f₁, f₂, x :: _, y :: _, hf, .cons ha hr =>
    defEq_mkAppN (f₁ := .app f₁ x) (f₂ := .app f₂ y) (.app hf ha) hr

theorem defEqList_of_getElem {env : Env .anon} {d : Nat} :
    ∀ {xs ys : List (Expr .anon)},
      xs.length = ys.length →
      (∀ (k : Nat) (hkx : k < xs.length) (hky : k < ys.length),
        DefEq env d (xs[k]'hkx) (ys[k]'hky)) →
      DefEqList env d xs ys
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hlen, hall =>
    .cons (hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (defEqList_of_getElem (Nat.succ.inj hlen) fun k hkx hky =>
        hall (k + 1) (Nat.succ_lt_succ hkx) (Nat.succ_lt_succ hky))
  | [], _ :: _, hlen, _ => nomatch hlen
  | _ :: _, [], hlen, _ => nomatch hlen

theorem nbeEnv_find?_name_eq {env : Env .anon} {k : Key .anon} {ci : ConstantInfo .anon}
    (h : env.find? k = some ci) : ci.toConstantVal.name = k := by
  have h1 := List.find?_some (by simpa [Env.find?] using h)
  exact beq_iff_eq.mp h1

theorem nbeExprAsForall?_eq_some {env : Env .anon} {lts : NbELetStore} {d : Nat}
    {e : HExpr .anon} {p : HBinderParts .anon}
    (he : NbEExprOk env lts e) (hws : (expandLets lts e.toExpr).wscopedB d = true)
    (h : hExprAsForall? e = some p) :
    e.toExpr = .forallE p.ty.toExpr p.body.toExpr p.bmeta ∧
    NbEExprOk env lts p.ty ∧ NbEExprOk env lts p.body ∧
    (expandLets lts p.ty.toExpr).wscopedB d = true ∧
    (expandLets lts p.body.toExpr).wscopedB d = true := by
  cases e with
  | forallE _ _ ty b bm =>
    obtain rfl := Option.some.inj h
    obtain ⟨hty, hb⟩ := he.inv_forallE
    simp only [HExpr.toExpr, expandLets_forallE, Expr.wscopedB, Bool.and_eq_true] at hws
    exact ⟨rfl, hty, hb, hws.1, hws.2⟩
  | _ => exact nomatch h

theorem nbeExprAsLam?_eq_some {env : Env .anon} {lts : NbELetStore} {d : Nat}
    {e : HExpr .anon} {p : HBinderParts .anon}
    (he : NbEExprOk env lts e) (hws : (expandLets lts e.toExpr).wscopedB d = true)
    (h : hExprAsLam? e = some p) :
    e.toExpr = .lam p.ty.toExpr p.body.toExpr p.bmeta ∧
    NbEExprOk env lts p.ty ∧ NbEExprOk env lts p.body ∧
    (expandLets lts p.ty.toExpr).wscopedB d = true ∧
    (expandLets lts p.body.toExpr).wscopedB d = true := by
  cases e with
  | lam _ _ ty b bm =>
    obtain rfl := Option.some.inj h
    obtain ⟨hty, hb⟩ := he.inv_lam
    simp only [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hws
    exact ⟨rfl, hty, hb, hws.1, hws.2⟩
  | _ => exact nomatch h

theorem nbeExprAsSort?_eq_some {e : HExpr .anon} {u : Level}
    (h : hExprAsSort? e = some u) : e.toExpr = .sort u := by
  cases e with
  | sort _ _ u' => obtain rfl := Option.some.inj h; rfl
  | _ => exact nomatch h

theorem nbeExprAsConst?_eq_some {e : HExpr .anon} {hd : HConstHead .anon}
    (h : hExprAsConst? e = some hd) : e.toExpr = .const hd.name hd.levels := by
  cases e with
  | const _ _ n us => obtain rfl := Option.some.inj h; rfl
  | _ => exact nomatch h

theorem nbeExprAsStrLit?_eq_some {e : HExpr .anon} {s : String}
    (h : hExprAsStrLit? e = some s) : e.toExpr = .lit (.strVal s) := by
  cases e with
  | lit _ _ l =>
    cases l with
    | strVal s' => obtain rfl := Option.some.inj h; rfl
    | natVal _ => exact nomatch h
  | _ => exact nomatch h

theorem nbeExtractBinderPair_spec {env : Env .anon} {lts : NbELetStore} {d : Nat}
    {isForall : Bool} {a b : HExpr .anon} {bp : HBinderPair .anon}
    (ha : NbEExprOk env lts a) (hb : NbEExprOk env lts b)
    (hwsA : (expandLets lts a.toExpr).wscopedB d = true)
    (hwsB : (expandLets lts b.toExpr).wscopedB d = true)
    (h : hExtractBinderPair isForall a b = some bp) :
    NbEExprOk env lts bp.ty₁ ∧ NbEExprOk env lts bp.body₁ ∧
    NbEExprOk env lts bp.ty₂ ∧ NbEExprOk env lts bp.body₂ ∧
    (expandLets lts bp.ty₁.toExpr).wscopedB d = true ∧
    (expandLets lts bp.body₁.toExpr).wscopedB d = true ∧
    (expandLets lts bp.ty₂.toExpr).wscopedB d = true ∧
    (expandLets lts bp.body₂.toExpr).wscopedB d = true ∧
    (if isForall then
      a.toExpr = .forallE bp.ty₁.toExpr bp.body₁.toExpr bp.m₁ ∧
      b.toExpr = .forallE bp.ty₂.toExpr bp.body₂.toExpr bp.m₂
    else
      a.toExpr = .lam bp.ty₁.toExpr bp.body₁.toExpr bp.m₁ ∧
      b.toExpr = .lam bp.ty₂.toExpr bp.body₂.toExpr bp.m₂) := by
  unfold hExtractBinderPair at h
  cases isForall with
  | true =>
    cases a with
    | forallE _ _ ty₁ body₁ m₁ =>
      cases b with
      | forallE _ _ ty₂ body₂ m₂ =>
        obtain rfl := Option.some.inj h
        obtain ⟨ht1, hb1⟩ := ha.inv_forallE; obtain ⟨ht2, hb2⟩ := hb.inv_forallE
        simp only [HExpr.toExpr, expandLets_forallE, Expr.wscopedB, Bool.and_eq_true] at hwsA hwsB
        exact ⟨ht1, hb1, ht2, hb2, hwsA.1, hwsA.2, hwsB.1, hwsB.2, rfl, rfl⟩
      | _ => exact nomatch h
    | _ => exact nomatch h
  | false =>
    cases a with
    | lam _ _ ty₁ body₁ m₁ =>
      cases b with
      | lam _ _ ty₂ body₂ m₂ =>
        obtain rfl := Option.some.inj h
        obtain ⟨ht1, hb1⟩ := ha.inv_lam; obtain ⟨ht2, hb2⟩ := hb.inv_lam
        simp only [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hwsA hwsB
        exact ⟨ht1, hb1, ht2, hb2, hwsA.1, hwsA.2, hwsB.1, hwsB.2, rfl, rfl⟩
      | _ => exact nomatch h
    | _ => exact nomatch h

theorem nbeStripEqSuffix_spec {env : Env .anon} {lts : NbELetStore} {d : Nat} :
    ∀ (argIdx : Nat) (asRev bsRev : List (HExpr .anon)),
      (∀ a ∈ asRev, a.Wf) → (∀ b ∈ bsRev, b.Wf) →
      let r := nbeStripEqSuffix argIdx asRev bsRev
      (∀ a ∈ r.remA, a ∈ asRev) ∧ (∀ b ∈ r.remB, b ∈ bsRev) ∧
      (DefEqList env d (r.remA.map (fun x => expandLets lts x.toExpr))
                       (r.remB.map (fun x => expandLets lts x.toExpr)) →
       DefEqList env d (asRev.map (fun x => expandLets lts x.toExpr))
                       (bsRev.map (fun x => expandLets lts x.toExpr)))
  | argIdx, a :: as', b :: bs', haW, hbW => by
    unfold nbeStripEqSuffix
    by_cases heq : hexprEqFO a b = true
    · rw [ite_eq_left heq]
      have hab : a.toExpr = b.toExpr := hexprEqFO_toExpr heq
      have ih := nbeStripEqSuffix_spec (env := env) (lts := lts) (d := d) (argIdx - 1) as' bs'
        (fun x hx => haW x (List.mem_cons_of_mem _ hx))
        (fun x hx => hbW x (List.mem_cons_of_mem _ hx))
      refine ⟨fun x hx => List.mem_cons_of_mem _ (ih.1 x hx),
              fun x hx => List.mem_cons_of_mem _ (ih.2.1 x hx), fun hde => ?_⟩
      simp only [List.map_cons]
      exact .cons (by rw [hab]; exact .refl) (ih.2.2 hde)
    · rw [ite_eq_right heq]
      exact ⟨fun _ hx => hx, fun _ hx => hx, fun h => h⟩
  | _, [], _, _, _ => ⟨fun _ hx => hx, fun _ hx => hx, fun h => h⟩
  | _, _ :: _, [], _, _ => ⟨fun _ hx => hx, fun _ hx => hx, fun h => h⟩

theorem nbeConstSpineMask_spec {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) (headKey : Key .anon) (us : List Level) :
    let mr := nbeConstSpineMask taskCtx headKey us st
    NbEWorkerInv ctxF envAt lps mr.st ∧ NbERedStep st mr.st := by
  dsimp only [nbeConstSpineMask]
  cases taskCtx.findSlot? headKey with
  | none => exact ⟨hinv, .refl _⟩
  | some p =>
    rcases p with ⟨slot, hci⟩
    dsimp only
    cases hci.isTowerEntry with
    | true => exact ⟨hinv, .refl _⟩
    | false =>
      have hnp := NbEWorkerInv.getOrComputeNpMask (taskCtx := taskCtx) hinv slot hci.toConstantVal.type
      have hlets1 := st.getOrComputeNpMask_letsEq taskCtx slot hci.toConstantVal.type
      exact ⟨hnp.1, NbERedStep.ofLetsEq hnp.2 hlets1⟩

theorem nbeIsUnitLikeTy_sound {env : Env .anon} {ctx : FinalHEnv .anon} {lts : NbELetStore}
    (hfa : FinalHEnvAgree env ctx) {e : HExpr .anon} (_he : e.Wf)
    (h : hIsUnitLikeTy ctx e = true) :
    isUnitLikeTy env (expandLets lts e.toExpr) = true := by
  cases e with
  | const _ _ c us =>
    rw [HExpr.toExpr, expandLets_const]
    exact hIsUnitLikeTy_sound hfa h
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    exact nomatch h

theorem nbeEtaProjs_spec {env : Env .anon} {ctx : FinalHEnv .anon} {lts : NbELetStore} {d : Nat}
    (hfa : FinalHEnvAgree env ctx)
    {T : Key .anon} (hT : (env.find? T).isSome = true)
    (us' : List Level) {wArgs : List (HExpr .anon)} {b : HExpr .anon}
    (hwOk : ∀ x ∈ wArgs, NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true)
    (hbOk : NbEExprOk env lts b) (hbWs : (expandLets lts b.toExpr).wscopedB d = true)
    (n : Nat) (hslots : (towerSlotsAll env T n || recSlotsAll env T n) = true) :
    (∀ x ∈ hEtaProjs ctx T us' wArgs b n,
      NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true) ∧
    (hEtaProjs ctx T us' wArgs b n).map (fun x => expandLets lts x.toExpr) =
      etaProjs env T us' (wArgs.map (fun x => expandLets lts x.toExpr)) (expandLets lts b.toExpr) n := by
  have htwEq := hTowerSlotsAll_eq hfa hT (n := n)
  unfold hEtaProjs etaProjs
  rw [htwEq]
  by_cases htw : towerSlotsAll env T n = true
  · rw [ite_eq_left htw, ite_eq_left htw]
    have htowerAcc : ∀ (k : Nat) (acc : List (HExpr .anon)),
        (∀ x ∈ acc, NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true) →
        (∀ x ∈ hEtaProjsTowerAcc T b k acc, NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true) ∧
        (hEtaProjsTowerAcc T b k acc).map (fun x => expandLets lts x.toExpr) =
          (List.range k).map (fun i => Expr.proj T i (expandLets lts b.toExpr)) ++
            acc.map (fun x => expandLets lts x.toExpr) := by
      intro k; induction k with
      | zero => intro acc ha; exact ⟨ha, rfl⟩
      | succ k ih =>
        intro acc ha
        have hprojOk : NbEExprOk env lts (HExpr.mkProj T k b) ∧
            (expandLets lts (HExpr.mkProj T k b).toExpr).wscopedB d = true := by
          refine ⟨⟨.proj T k hbOk.1, by rw [HExpr.toExpr_mkProj]; exact hbOk.2.1, ?_⟩,
                  by rw [HExpr.toExpr_mkProj, expandLets_proj]; simp only [Expr.wscopedB]; exact hbWs⟩
          rw [HExpr.toExpr_mkProj, expandLets_proj, Expr.constsResolve, Bool.and_eq_true]
          exact ⟨hT, hbOk.2.2⟩
        have ha' : ∀ x ∈ HExpr.mkProj T k b :: acc,
            NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hprojOk; exact ha x hm
        obtain ⟨hok, hm⟩ := ih _ ha'
        refine ⟨hok, ?_⟩
        simp only [hEtaProjsTowerAcc, hm, List.range_succ, List.map_append, List.map_cons, List.map_nil,
          List.append_assoc, List.cons_append, List.nil_append, HExpr.toExpr_mkProj, expandLets_proj]
    have hres := htowerAcc n [] (fun _ h => nomatch h)
    rw [List.map_nil, List.append_nil] at hres
    exact hres
  · rw [ite_eq_right htw, ite_eq_right htw]
    have hrec : recSlotsAll env T n = true := by simpa [htw] using hslots
    have hrecAcc : ∀ (k : Nat) (acc : List (HExpr .anon)), k ≤ n →
        (∀ x ∈ acc, NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true) →
        (∀ x ∈ hEtaProjsRecAcc T us' wArgs b k acc, NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true) ∧
        (hEtaProjsRecAcc T us' wArgs b k acc).map (fun x => expandLets lts x.toExpr) =
          (List.range k).map (fun i => Expr.mkAppN (.const (projFnName T i) us')
            (wArgs.map (fun x => expandLets lts x.toExpr) ++ [expandLets lts b.toExpr])) ++
            acc.map (fun x => expandLets lts x.toExpr) := by
      intro k; induction k with
      | zero => intro acc _ ha; exact ⟨ha, rfl⟩
      | succ k ih =>
        intro acc hle ha
        have hkLt : k < n := hle
        have hrecK : (env.find? (projFnName T k)).isSome = true := by
          have hall := (List.all_eq_true.mp (by unfold recSlotsAll at hrec; exact hrec)) k
            (List.mem_range.mpr hkLt)
          cases hf : env.find? (projFnName T k) with
          | none => rw [hf] at hall; exact nomatch hall
          | some _ => rfl
        have hargsWf : ∀ y ∈ wArgs ++ [b], y.Wf := fun y hy => by
          rcases List.mem_append.mp hy with h1 | h2
          · exact (hwOk y h1).1.1
          · simp only [List.mem_singleton] at h2; subst h2; exact hbOk.1
        have hmk := hMkAppN_spec (HExpr.Wf.const (projFnName T k) us') hargsWf
        have hto : expandLets lts (hMkAppN (HExpr.mkConst (projFnName T k) us') (wArgs ++ [b])).toExpr =
            Expr.mkAppN (.const (projFnName T k) us')
              (wArgs.map (fun x => expandLets lts x.toExpr) ++ [expandLets lts b.toExpr]) := by
          rw [hmk.2, HExpr.toExpr_mkConst, expandLets_mkAppN, expandLets_const, List.map_map,
              List.map_append, List.map_singleton]; rfl
        have hmkBel : ∀ (fn : Expr .anon) (xs : List (Expr .anon)),
            fn.letsBelow lts.count.toNat → (∀ x ∈ xs, x.letsBelow lts.count.toNat) →
            (Expr.mkAppN fn xs).letsBelow lts.count.toNat := by
          intro fn xs; induction xs generalizing fn with
          | nil => intro h _; exact h
          | cons u us ihx =>
            intro h1 h2; exact ihx (.app fn u) ⟨h1, h2 u (List.mem_cons_self ..)⟩
              (fun z hz => h2 z (List.mem_cons_of_mem _ hz))
        have hbel : (hMkAppN (HExpr.mkConst (projFnName T k) us') (wArgs ++ [b])).toExpr.letsBelow lts.count.toNat := by
          rw [hmk.2, HExpr.toExpr_mkConst]
          exact hmkBel _ _ trivial (fun y hy => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            rcases List.mem_append.mp hx with h1 | h2
            · exact (hwOk x h1).1.2.1
            · simp only [List.mem_singleton] at h2; subst h2; exact hbOk.2.1)
        have hcr : (expandLets lts (hMkAppN (HExpr.mkConst (projFnName T k) us') (wArgs ++ [b])).toExpr).constsResolve env = true := by
          rw [hto]
          exact constsResolve_mkAppN _ _ hrecK (fun y hy => by
            rcases List.mem_append.mp hy with h1 | h2
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h1; exact (hwOk x hx).1.2.2
            · simp only [List.mem_singleton] at h2; subst h2; exact hbOk.2.2)
        have hws : (expandLets lts (hMkAppN (HExpr.mkConst (projFnName T k) us') (wArgs ++ [b])).toExpr).wscopedB d = true := by
          rw [hto]
          exact wscopedB_mkAppN (by simp only [Expr.wscopedB]) (fun y hy => by
            rcases List.mem_append.mp hy with h1 | h2
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h1; exact (hwOk x hx).2
            · simp only [List.mem_singleton] at h2; subst h2; exact hbWs)
        have ha' : ∀ x ∈ hMkAppN (HExpr.mkConst (projFnName T k) us') (wArgs ++ [b]) :: acc,
            NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact ⟨⟨hmk.1, hbel, hcr⟩, hws⟩; exact ha x hm
        obtain ⟨hok, hm⟩ := ih _ (Nat.le_of_lt hkLt) ha'
        refine ⟨hok, ?_⟩
        simp only [hEtaProjsRecAcc, hm, List.range_succ, List.map_append, List.map_cons, List.map_nil,
          List.append_assoc, List.cons_append, List.nil_append, hto]
    have hres := hrecAcc n [] (Nat.le_refl n) (fun _ h => nomatch h)
    rw [List.map_nil, List.append_nil] at hres
    exact hres

theorem nbeStructEtaHead_sound {env : Env .anon} {ctx : FinalHEnv .anon} {lts : NbELetStore} {d : Nat}
    (hfa : FinalHEnvAgree env ctx) {a wtb : HExpr .anon} {h : HStructEtaHead .anon}
    (ha : NbEExprOk env lts a) (hw : NbEExprOk env lts wtb)
    (hwsA : (expandLets lts a.toExpr).wscopedB d = true)
    (hwsW : (expandLets lts wtb.toExpr).wscopedB d = true)
    (hsh : hStructEtaHead ctx a wtb = some h) :
    ∃ (c : Key .anon) (cvc : ConstantVal .anon) (cnP cnF : Nat),
      (expandLets lts a.toExpr).getAppFn = .const c h.us ∧
      (expandLets lts a.toExpr).getAppArgs = h.aArgs.map (fun x => expandLets lts x.toExpr) ∧
      env.find? c = some (.ctorInfo cvc cnP cnF) ∧
      (expandLets lts a.toExpr).getAppArgs.length = cnP + cnF ∧
      (expandLets lts wtb.toExpr).getAppFn = .const h.T h.us' ∧
      (expandLets lts wtb.toExpr).getAppArgs = h.wArgs.map (fun x => expandLets lts x.toExpr) ∧
      env.find? h.T = some (.indInfo h.cvT.toConstantVal h.caps) ∧ h.cvT.type.Wf ∧
      h.caps.eta = true ∧ h.caps.etaCtor = some c ∧
      reservedBasisNames.contains h.T = false ∧
      reservedBasisNames.contains c = false ∧
      (expandLets lts wtb.toExpr).getAppArgs.length = h.caps.etaParams ∧
      h.us'.length = h.cvT.levelParams.length ∧
      cvc.levelParams = h.cvT.levelParams ∧
      (towerSlotsAll env h.T h.caps.etaFields || recSlotsAll env h.T h.caps.etaFields) = true ∧
      (∀ x ∈ h.aArgs, NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true) ∧
      (∀ x ∈ h.wArgs, NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true) := by
  unfold hStructEtaHead at hsh; dsimp only at hsh
  have haSp := hCollectAppSpineAcc_spec ha.1 (acc := []) (fun _ h0 => nomatch h0)
  have haOk := hCollectAppSpineAcc_exprOk ha (acc := []) (fun _ h0 => nomatch h0)
  dsimp only at haSp haOk
  rw [List.map_nil, List.append_nil] at haSp
  cases hfaSp : (hCollectAppSpineAcc a []).fn with
  | const _ _ c us =>
    rw [hfaSp] at hsh haSp haOk
    dsimp only [hExprAsConst?] at hsh
    have hgaA := expandLets_getApp_of_nonLetFn lts a.toExpr (fun _ _ hfv => by rw [← haSp.2.2.1] at hfv; exact nomatch hfv)
    have haFnExp : (expandLets lts a.toExpr).getAppFn = .const c us := by
      rw [hgaA.1, ← haSp.2.2.1, HExpr.toExpr, expandLets_const]
    have haArgsExp : (expandLets lts a.toExpr).getAppArgs =
        (hCollectAppSpineAcc a []).args.map (fun x => expandLets lts x.toExpr) := by
      rw [hgaA.2, ← haSp.2.2.2, List.map_map]; rfl
    have hcRes : (env.find? c).isSome = true := by
      have := constsResolve_getAppFn ha.2.2; rw [haFnExp] at this; exact this
    cases hfC : env.find? c with
    | none => rw [hfC] at hcRes; exact nomatch hcRes
    | some ciC =>
      obtain ⟨hciC, hcfC, _, htoC⟩ := hfa.find_some hfC
      rw [hcfC] at hsh
      cases hciC with
      | ctorInfo cvC nP nF _ _ =>
        dsimp only at hsh
        by_cases hlenA : Nat.beq (hCollectAppSpineAcc a []).args.length (nP + nF) = true
        · rw [ite_eq_left hlenA] at hsh
          have hwSp := hCollectAppSpineAcc_spec hw.1 (acc := []) (fun _ h0 => nomatch h0)
          have hwOk := hCollectAppSpineAcc_exprOk hw (acc := []) (fun _ h0 => nomatch h0)
          dsimp only at hwSp hwOk
          rw [List.map_nil, List.append_nil] at hwSp
          cases hfwSp : (hCollectAppSpineAcc wtb []).fn with
          | const _ _ T us' =>
            rw [hfwSp] at hsh hwSp hwOk
            dsimp only [hExprAsConst?] at hsh
            have hgaW := expandLets_getApp_of_nonLetFn lts wtb.toExpr (fun _ _ hfv => by rw [← hwSp.2.2.1] at hfv; exact nomatch hfv)
            have hwFnExp : (expandLets lts wtb.toExpr).getAppFn = .const T us' := by
              rw [hgaW.1, ← hwSp.2.2.1, HExpr.toExpr, expandLets_const]
            have hwArgsExp : (expandLets lts wtb.toExpr).getAppArgs =
                (hCollectAppSpineAcc wtb []).args.map (fun x => expandLets lts x.toExpr) := by
              rw [hgaW.2, ← hwSp.2.2.2, List.map_map]; rfl
            have hTRes : (env.find? T).isSome = true := by
              have := constsResolve_getAppFn hw.2.2; rw [hwFnExp] at this; exact this
            cases hfT : env.find? T with
            | none => rw [hfT] at hTRes; exact nomatch hTRes
            | some ciT =>
              obtain ⟨hciT, hcfT, hwfT, htoT⟩ := hfa.find_some hfT
              rw [hcfT] at hsh
              cases hciT with
              | indInfo cvT caps =>
                dsimp only at hsh
                by_cases hcond : (caps.eta && optKeyEqFO caps.etaCtor (some c) &&
                    !keyListContainsFO reservedBasisNames T &&
                    !keyListContainsFO reservedBasisNames c &&
                    Nat.beq (hCollectAppSpineAcc wtb []).args.length caps.etaParams &&
                    Nat.beq us'.length cvT.levelParams.length &&
                    natListEqFO cvC.levelParams cvT.levelParams &&
                    (hTowerSlotsAll ctx T caps.etaFields || hRecSlotsAll ctx T caps.etaFields)) = true
                · rw [ite_eq_left hcond] at hsh
                  obtain rfl := Option.some.inj hsh
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                  obtain ⟨⟨⟨⟨⟨⟨⟨heta, hec⟩, hresT⟩, hresC⟩, hlenW⟩, hlenU⟩, hlpsEq⟩, hslots⟩ := hcond
                  rw [hTowerSlotsAll_eq hfa hTRes, hRecSlotsAll_eq hfa hTRes] at hslots
                  have hfc' : env.find? c = some (.ctorInfo cvC.toConstantVal nP nF) := by
                    rw [hfC, ← htoC]; rfl
                  have hfT' : env.find? T = some (.indInfo cvT.toConstantVal caps) := by
                    rw [hfT, ← htoT]; rfl
                  refine ⟨c, cvC.toConstantVal, nP, nF, haFnExp, haArgsExp, hfc', ?_,
                    hwFnExp, hwArgsExp, hfT', hwfT, heta, ?_, ?_, ?_, ?_,
                    Nat.eq_of_beq_eq_true hlenU, ?_, hslots, ?_, ?_⟩
                  · rw [haArgsExp, List.length_map]; exact Nat.eq_of_beq_eq_true hlenA
                  · exact beq_iff_eq.mp (optKeyEqFO_eq caps.etaCtor (some c) ▸ hec)
                  · rw [← keyListContainsFO_eq]; exact hresT
                  · rw [← keyListContainsFO_eq]; exact hresC
                  · rw [hwArgsExp, List.length_map]; exact Nat.eq_of_beq_eq_true hlenW
                  · exact beq_iff_eq.mp (natListEqFO_eq cvC.levelParams cvT.levelParams ▸ hlpsEq)
                  · intro x hx
                    exact ⟨haOk.2 x hx, wscopedB_getAppArgs hwsA _ (haArgsExp ▸ List.mem_map_of_mem hx)⟩
                  · intro x hx
                    exact ⟨hwOk.2 x hx, wscopedB_getAppArgs hwsW _ (hwArgsExp ▸ List.mem_map_of_mem hx)⟩
                · rw [ite_eq_right hcond] at hsh; exact nomatch hsh
              | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ | projInfo _ =>
                exact nomatch hsh
          | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
          | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
            rw [hfwSp] at hsh; exact nomatch hsh
        · rw [ite_eq_right hlenA] at hsh; exact nomatch hsh
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ _ | projInfo _ =>
        exact nomatch hsh
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    rw [hfaSp] at hsh; exact nomatch hsh

theorem nbeStructUnitHead_sound {env : Env .anon} {ctx : FinalHEnv .anon} {lts : NbELetStore} {d : Nat}
    (hfa : FinalHEnvAgree env ctx) {wta : HExpr .anon} {h : HStructUnitHead .anon}
    (hw : NbEExprOk env lts wta) (hwsW : (expandLets lts wta.toExpr).wscopedB d = true)
    (hsu : hStructUnitHead ctx wta = some h) :
    ∃ (T : Key .anon) (caps : IndCaps .anon),
      (expandLets lts wta.toExpr).getAppFn = .const T h.us' ∧
      (expandLets lts wta.toExpr).getAppArgs = h.wArgs.map (fun x => expandLets lts x.toExpr) ∧
      env.find? T = some (.indInfo h.cvT.toConstantVal caps) ∧ h.cvT.type.Wf ∧
      caps.unitlike = true ∧
      reservedBasisNames.contains T = false ∧
      (expandLets lts wta.toExpr).getAppArgs.length = caps.unitParams ∧
      h.us'.length = h.cvT.levelParams.length ∧
      (∀ x ∈ h.wArgs, NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true) := by
  unfold hStructUnitHead at hsu; dsimp only at hsu
  have hwSp := hCollectAppSpineRev_spec hw.1
  have hwOk := hCollectAppSpineRev_exprOk hw
  dsimp only at hwSp hwOk
  cases hsp : (hCollectAppSpineRev wta).fn with
  | const _ _ T us' =>
    rw [hsp] at hsu hwSp hwOk
    dsimp only [hExprAsConst?] at hsu
    have hgaW := expandLets_getApp_of_nonLetFn lts wta.toExpr (fun _ _ hfv => by rw [← hwSp.2.2.1] at hfv; exact nomatch hfv)
    have hwFnExp : (expandLets lts wta.toExpr).getAppFn = .const T us' := by
      rw [hgaW.1, ← hwSp.2.2.1, HExpr.toExpr, expandLets_const]
    have hwArgsExp : (expandLets lts wta.toExpr).getAppArgs =
        (hListRevFast (hCollectAppSpineRev wta).argsRev).map (fun x => expandLets lts x.toExpr) := by
      rw [hgaW.2, hListRevFast_eq, List.map_reverse]
      rw [show (hCollectAppSpineRev wta).argsRev.map (fun x => expandLets lts x.toExpr) =
          ((hCollectAppSpineRev wta).argsRev.map HExpr.toExpr).map (expandLets lts) by
        rw [List.map_map]; rfl]
      rw [hwSp.2.2.2, List.map_reverse, List.reverse_reverse]
    have hTRes : (env.find? T).isSome = true := by
      have := constsResolve_getAppFn hw.2.2; rw [hwFnExp] at this; exact this
    cases hfT : env.find? T with
    | none => rw [hfT] at hTRes; exact nomatch hTRes
    | some ciT =>
      obtain ⟨hciT, hcfT, hwfT, htoT⟩ := hfa.find_some hfT
      rw [hcfT] at hsu
      cases hciT with
      | indInfo cvT caps =>
        dsimp only at hsu
        by_cases hcond : (caps.unitlike && !keyListContainsFO reservedBasisNames T &&
            Nat.beq (hCollectAppSpineRev wta).argsRev.length caps.unitParams &&
            Nat.beq us'.length cvT.levelParams.length) = true
        · rw [ite_eq_left hcond] at hsu
          obtain rfl := Option.some.inj hsu
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          obtain ⟨⟨⟨hu, hres⟩, hlenA⟩, hlenU⟩ := hcond
          have hfT' : env.find? T = some (.indInfo cvT.toConstantVal caps) := by
            rw [hfT, ← htoT]; rfl
          refine ⟨T, caps, hwFnExp, hwArgsExp, hfT', hwfT, hu, ?_, ?_,
            Nat.eq_of_beq_eq_true hlenU, ?_⟩
          · rw [← keyListContainsFO_eq]; exact hres
          · rw [hwArgsExp, List.length_map, hListRevFast_eq, List.length_reverse]
            exact Nat.eq_of_beq_eq_true hlenA
          · intro x hx
            have hmem := List.mem_reverse.mp (hListRevFast_eq (hCollectAppSpineRev wta).argsRev ▸ hx)
            exact ⟨hwOk.2 x hmem, wscopedB_getAppArgs hwsW _ (hwArgsExp ▸ List.mem_map_of_mem hx)⟩
        · rw [ite_eq_right hcond] at hsu; exact nomatch hsu
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ | projInfo _ =>
        exact nomatch hsu
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    rw [hsp] at hsu; exact nomatch hsu

theorem nbeSameHeadMatch_spec {env : Env .anon} {lts : NbELetStore} {d : Nat}
    {a' b' : HExpr .anon}
    (ha : NbEExprOk env lts a') (hb : NbEExprOk env lts b')
    (hwsA : (expandLets lts a'.toExpr).wscopedB d = true)
    (hwsB : (expandLets lts b'.toExpr).wscopedB d = true) :
    match hSameHeadMatch a' b' with
    | .constEq us us' as bs =>
      (∀ x ∈ as, NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true) ∧
      (∀ x ∈ bs, NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true) ∧
      ((∀ φ, Level.EvalEqList φ us us') →
        DefEqList env d (as.map (fun x => expandLets lts x.toExpr))
                        (bs.map (fun x => expandLets lts x.toExpr)) →
        DefEq env d (expandLets lts a'.toExpr) (expandLets lts b'.toExpr))
    | .fvarEq as bs =>
      (∀ x ∈ as, NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true) ∧
      (∀ x ∈ bs, NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true) ∧
      (DefEqList env d (as.map (fun x => expandLets lts x.toExpr))
                       (bs.map (fun x => expandLets lts x.toExpr)) →
        DefEq env d (expandLets lts a'.toExpr) (expandLets lts b'.toExpr))
    | .none => True := by
  unfold hSameHeadMatch; dsimp only
  have haSp := hCollectAppSpineRev_spec ha.1
  have hbSp := hCollectAppSpineRev_spec hb.1
  have haOk := hCollectAppSpineRev_exprOk ha
  have hbOk := hCollectAppSpineRev_exprOk hb
  have haExpMk := expandLets_eq_mkAppN_spineRev lts ha.1
  have hbExpMk := expandLets_eq_mkAppN_spineRev lts hb.1
  have haWsArgs : ∀ x ∈ (hCollectAppSpineRev a').argsRev, (expandLets lts x.toExpr).wscopedB d = true := fun x hx =>
    (wscopedB_mkAppN_inv (haExpMk ▸ hwsA)).2 _
      (List.mem_map_of_mem (f := fun y => expandLets lts y.toExpr) (List.mem_reverse.mpr hx))
  have hbWsArgs : ∀ x ∈ (hCollectAppSpineRev b').argsRev, (expandLets lts x.toExpr).wscopedB d = true := fun x hx =>
    (wscopedB_mkAppN_inv (hbExpMk ▸ hwsB)).2 _
      (List.mem_map_of_mem (f := fun y => expandLets lts y.toExpr) (List.mem_reverse.mpr hx))
  cases hfaSp : (hCollectAppSpineRev a').fn with
  | const _ _ n us =>
    rw [hfaSp] at haExpMk
    cases hfbSp : (hCollectAppSpineRev b').fn with
    | const _ _ n' us' =>
      rw [hfbSp] at hbExpMk
      dsimp only [hExprAsConst?]
      by_cases hcond : (keyEqArr n n' && Nat.beq (hCollectAppSpineRev a').argsRev.length
          (hCollectAppSpineRev b').argsRev.length) = true
      · rw [ite_eq_left hcond]
        simp only [Bool.and_eq_true] at hcond
        have hn : n = n' := keyEqArr_sound hcond.1; subst hn
        refine ⟨fun x hx => ⟨haOk.2 x hx, haWsArgs x hx⟩,
                fun x hx => ⟨hbOk.2 x hx, hbWsArgs x hx⟩, fun hus hargs => ?_⟩
        have hr := defEqList_reverse hargs
        rw [List.map_reverse.symm, List.map_reverse.symm] at hr
        rw [haExpMk, hbExpMk, HExpr.toExpr, HExpr.toExpr, expandLets_const, expandLets_const]
        exact defEq_mkAppN (.const hus) hr
      · rw [ite_eq_right hcond]; trivial
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
    | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => trivial
  | fvar _ _ i ty₁ =>
    rw [hfaSp] at haExpMk
    cases hfbSp : (hCollectAppSpineRev b').fn with
    | fvar _ _ j ty₂ =>
      rw [hfbSp] at hbExpMk; dsimp only [hExprAsFvarIdx?]
      by_cases hcond : (Nat.beq i j && Nat.beq (hCollectAppSpineRev a').argsRev.length
          (hCollectAppSpineRev b').argsRev.length) = true
      · rw [ite_eq_left hcond]
        simp only [Bool.and_eq_true] at hcond
        have hij : i = j := Nat.eq_of_beq_eq_true hcond.1; subst hij
        refine ⟨fun x hx => ⟨haOk.2 x hx, haWsArgs x hx⟩,
                fun x hx => ⟨hbOk.2 x hx, hbWsArgs x hx⟩, fun hargs => ?_⟩
        have hr := defEqList_reverse hargs
        rw [List.map_reverse.symm, List.map_reverse.symm] at hr
        rw [haExpMk, hbExpMk, HExpr.toExpr, HExpr.toExpr]
        have hhd : DefEq env d (expandLets lts (.fvar i ty₁.toExpr)) (expandLets lts (.fvar i ty₂.toExpr)) := by
          cases hgv : lts.getVal? i with
          | some v =>
            -- Note: both fvars expand identically via `expandLets`!
            have h1 : expandLets lts (.fvar i ty₁.toExpr) = expandLets lts (.fvar i ty₂.toExpr) := by
              unfold expandLets expandLetsFuel expandLetsStep; simp only [hgv]
            rw [h1]; exact .refl
          | none =>
            rw [expandLets_fvar_none lts hgv, expandLets_fvar_none lts hgv]; exact .fvar
        exact defEq_mkAppN hhd hr
      · rw [ite_eq_right hcond]; trivial
    | bvar _ _ _ | const _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
    | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => trivial
  | bvar _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => trivial

theorem nbeClassifyStuck_spec {env : Env .anon} {lts : NbELetStore} {d : Nat}
    {a' b' : HExpr .anon}
    (ha : NbEExprOk env lts a') (hb : NbEExprOk env lts b')
    (hwsA : (expandLets lts a'.toExpr).wscopedB d = true)
    (hwsB : (expandLets lts b'.toExpr).wscopedB d = true) :
    match hClassifyStuck a' b' with
    | .okTrue => DefEq env d (expandLets lts a'.toExpr) (expandLets lts b'.toExpr)
    | .okFalse => True
    | .eqLevel u v =>
      (∀ φ, Level.eval φ u = Level.eval φ v) →
      DefEq env d (expandLets lts a'.toExpr) (expandLets lts b'.toExpr)
    | .eqConst us us' =>
      (∀ φ, Level.EvalEqList φ us us') →
      DefEq env d (expandLets lts a'.toExpr) (expandLets lts b'.toExpr)
    | .defeqPair x y =>
      NbEExprOk env lts x ∧ NbEExprOk env lts y ∧
      (expandLets lts x.toExpr).wscopedB d = true ∧
      (expandLets lts y.toExpr).wscopedB d = true ∧
      (DefEq env d (expandLets lts x.toExpr) (expandLets lts y.toExpr) →
       DefEq env d (expandLets lts a'.toExpr) (expandLets lts b'.toExpr))
    | .strLitL stLit => expandLets lts a'.toExpr = .lit (.strVal stLit)
    | .strLitR stLit => expandLets lts b'.toExpr = .lit (.strVal stLit)
    | .binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
      NbEExprOk env lts ty₁ ∧ NbEExprOk env lts body₁ ∧
      NbEExprOk env lts ty₂ ∧ NbEExprOk env lts body₂ ∧
      (expandLets lts ty₁.toExpr).wscopedB d = true ∧
      (expandLets lts body₁.toExpr).wscopedB d = true ∧
      (expandLets lts ty₂.toExpr).wscopedB d = true ∧
      (expandLets lts body₂.toExpr).wscopedB d = true ∧
      (if isForall then
        expandLets lts a'.toExpr = .forallE (expandLets lts ty₁.toExpr) (expandLets lts body₁.toExpr) m₁ ∧
        expandLets lts b'.toExpr = .forallE (expandLets lts ty₂.toExpr) (expandLets lts body₂.toExpr) m₂
       else
        expandLets lts a'.toExpr = .lam (expandLets lts ty₁.toExpr) (expandLets lts body₁.toExpr) m₁ ∧
        expandLets lts b'.toExpr = .lam (expandLets lts ty₂.toExpr) (expandLets lts body₂.toExpr) m₂)
    | .appApp fn₁ fn₂ as₁ as₂ =>
      NbEExprOk env lts fn₁ ∧ NbEExprOk env lts fn₂ ∧
      (expandLets lts fn₁.toExpr).wscopedB d = true ∧
      (expandLets lts fn₂.toExpr).wscopedB d = true ∧
      (∀ x ∈ as₁, NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true) ∧
      (∀ x ∈ as₂, NbEExprOk env lts x ∧ (expandLets lts x.toExpr).wscopedB d = true) ∧
      (DefEq env d (expandLets lts fn₁.toExpr) (expandLets lts fn₂.toExpr) →
       DefEqList env d (as₁.map (fun x => expandLets lts x.toExpr))
                       (as₂.map (fun x => expandLets lts x.toExpr)) →
       DefEq env d (expandLets lts a'.toExpr) (expandLets lts b'.toExpr))
    | .projSub e₁ e₂ =>
      NbEExprOk env lts e₁ ∧ NbEExprOk env lts e₂ ∧
      (expandLets lts e₁.toExpr).wscopedB d = true ∧
      (expandLets lts e₂.toExpr).wscopedB d = true ∧
      (DefEq env d (expandLets lts e₁.toExpr) (expandLets lts e₂.toExpr) →
       DefEq env d (expandLets lts a'.toExpr) (expandLets lts b'.toExpr))
    | .etaL ty₁ body₁ m₁ =>
      NbEExprOk env lts ty₁ ∧ NbEExprOk env lts body₁ ∧
      (expandLets lts ty₁.toExpr).wscopedB d = true ∧
      (expandLets lts body₁.toExpr).wscopedB d = true ∧
      expandLets lts a'.toExpr = .lam (expandLets lts ty₁.toExpr) (expandLets lts body₁.toExpr) m₁
    | .etaR ty₂ body₂ m₂ =>
      NbEExprOk env lts ty₂ ∧ NbEExprOk env lts body₂ ∧
      (expandLets lts ty₂.toExpr).wscopedB d = true ∧
      (expandLets lts body₂.toExpr).wscopedB d = true ∧
      expandLets lts b'.toExpr = .lam (expandLets lts ty₂.toExpr) (expandLets lts body₂.toExpr) m₂
    | .irrel => True := by
  have hetaR : ∀ (a0 x : HExpr .anon), NbEExprOk env lts x →
      (expandLets lts x.toExpr).wscopedB d = true →
      match hStuckEtaROrIrrel x with
      | .okTrue => DefEq env d (expandLets lts a0.toExpr) (expandLets lts x.toExpr)
      | .okFalse => True
      | .eqLevel u v => (∀ φ, Level.eval φ u = Level.eval φ v) →
          DefEq env d (expandLets lts a0.toExpr) (expandLets lts x.toExpr)
      | .eqConst us us' => (∀ φ, Level.EvalEqList φ us us') →
          DefEq env d (expandLets lts a0.toExpr) (expandLets lts x.toExpr)
      | .defeqPair x' y' =>
        NbEExprOk env lts x' ∧ NbEExprOk env lts y' ∧
        (expandLets lts x'.toExpr).wscopedB d = true ∧ (expandLets lts y'.toExpr).wscopedB d = true ∧
        (DefEq env d (expandLets lts x'.toExpr) (expandLets lts y'.toExpr) →
         DefEq env d (expandLets lts a0.toExpr) (expandLets lts x.toExpr))
      | .strLitL stLit => expandLets lts a0.toExpr = .lit (.strVal stLit)
      | .strLitR stLit => expandLets lts x.toExpr = .lit (.strVal stLit)
      | .binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
        NbEExprOk env lts ty₁ ∧ NbEExprOk env lts body₁ ∧
        NbEExprOk env lts ty₂ ∧ NbEExprOk env lts body₂ ∧
        (expandLets lts ty₁.toExpr).wscopedB d = true ∧ (expandLets lts body₁.toExpr).wscopedB d = true ∧
        (expandLets lts ty₂.toExpr).wscopedB d = true ∧ (expandLets lts body₂.toExpr).wscopedB d = true ∧
        (if isForall then
          expandLets lts a0.toExpr = .forallE (expandLets lts ty₁.toExpr) (expandLets lts body₁.toExpr) m₁ ∧
          expandLets lts x.toExpr = .forallE (expandLets lts ty₂.toExpr) (expandLets lts body₂.toExpr) m₂
         else
          expandLets lts a0.toExpr = .lam (expandLets lts ty₁.toExpr) (expandLets lts body₁.toExpr) m₁ ∧
          expandLets lts x.toExpr = .lam (expandLets lts ty₂.toExpr) (expandLets lts body₂.toExpr) m₂)
      | .appApp fn₁ fn₂ as₁ as₂ =>
        NbEExprOk env lts fn₁ ∧ NbEExprOk env lts fn₂ ∧
        (expandLets lts fn₁.toExpr).wscopedB d = true ∧ (expandLets lts fn₂.toExpr).wscopedB d = true ∧
        (∀ z ∈ as₁, NbEExprOk env lts z ∧ (expandLets lts z.toExpr).wscopedB d = true) ∧
        (∀ z ∈ as₂, NbEExprOk env lts z ∧ (expandLets lts z.toExpr).wscopedB d = true) ∧
        (DefEq env d (expandLets lts fn₁.toExpr) (expandLets lts fn₂.toExpr) →
         DefEqList env d (as₁.map (fun z => expandLets lts z.toExpr))
                         (as₂.map (fun z => expandLets lts z.toExpr)) →
         DefEq env d (expandLets lts a0.toExpr) (expandLets lts x.toExpr))
      | .projSub e₁ e₂ =>
        NbEExprOk env lts e₁ ∧ NbEExprOk env lts e₂ ∧
        (expandLets lts e₁.toExpr).wscopedB d = true ∧ (expandLets lts e₂.toExpr).wscopedB d = true ∧
        (DefEq env d (expandLets lts e₁.toExpr) (expandLets lts e₂.toExpr) →
         DefEq env d (expandLets lts a0.toExpr) (expandLets lts x.toExpr))
      | .etaL ty₁ body₁ m₁ =>
        NbEExprOk env lts ty₁ ∧ NbEExprOk env lts body₁ ∧
        (expandLets lts ty₁.toExpr).wscopedB d = true ∧ (expandLets lts body₁.toExpr).wscopedB d = true ∧
        expandLets lts a0.toExpr = .lam (expandLets lts ty₁.toExpr) (expandLets lts body₁.toExpr) m₁
      | .etaR ty₂ body₂ m₂ =>
        NbEExprOk env lts ty₂ ∧ NbEExprOk env lts body₂ ∧
        (expandLets lts ty₂.toExpr).wscopedB d = true ∧
        (expandLets lts body₂.toExpr).wscopedB d = true ∧
        expandLets lts x.toExpr = .lam (expandLets lts ty₂.toExpr) (expandLets lts body₂.toExpr) m₂
      | .irrel => True := by
    intro _ x hx hwsX
    cases x with
    | lam _ _ t b m =>
      obtain ⟨ht, hb'⟩ := hx.inv_lam
      simp only [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hwsX
      exact ⟨ht, hb', hwsX.1, hwsX.2, by rw [HExpr.toExpr, expandLets_lam]⟩
    | _ => trivial
  have hstrOrEtaR : ∀ (a0 x : HExpr .anon), NbEExprOk env lts x →
      (expandLets lts x.toExpr).wscopedB d = true →
      match hStuckStrLitROrEtaROrIrrel x with
      | .okTrue => DefEq env d (expandLets lts a0.toExpr) (expandLets lts x.toExpr)
      | .okFalse => True
      | .eqLevel u v => (∀ φ, Level.eval φ u = Level.eval φ v) →
          DefEq env d (expandLets lts a0.toExpr) (expandLets lts x.toExpr)
      | .eqConst us us' => (∀ φ, Level.EvalEqList φ us us') →
          DefEq env d (expandLets lts a0.toExpr) (expandLets lts x.toExpr)
      | .defeqPair x' y' =>
        NbEExprOk env lts x' ∧ NbEExprOk env lts y' ∧
        (expandLets lts x'.toExpr).wscopedB d = true ∧ (expandLets lts y'.toExpr).wscopedB d = true ∧
        (DefEq env d (expandLets lts x'.toExpr) (expandLets lts y'.toExpr) →
         DefEq env d (expandLets lts a0.toExpr) (expandLets lts x.toExpr))
      | .strLitL stLit => expandLets lts a0.toExpr = .lit (.strVal stLit)
      | .strLitR stLit => expandLets lts x.toExpr = .lit (.strVal stLit)
      | .binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
        NbEExprOk env lts ty₁ ∧ NbEExprOk env lts body₁ ∧
        NbEExprOk env lts ty₂ ∧ NbEExprOk env lts body₂ ∧
        (expandLets lts ty₁.toExpr).wscopedB d = true ∧ (expandLets lts body₁.toExpr).wscopedB d = true ∧
        (expandLets lts ty₂.toExpr).wscopedB d = true ∧ (expandLets lts body₂.toExpr).wscopedB d = true ∧
        (if isForall then
          expandLets lts a0.toExpr = .forallE (expandLets lts ty₁.toExpr) (expandLets lts body₁.toExpr) m₁ ∧
          expandLets lts x.toExpr = .forallE (expandLets lts ty₂.toExpr) (expandLets lts body₂.toExpr) m₂
         else
          expandLets lts a0.toExpr = .lam (expandLets lts ty₁.toExpr) (expandLets lts body₁.toExpr) m₁ ∧
          expandLets lts x.toExpr = .lam (expandLets lts ty₂.toExpr) (expandLets lts body₂.toExpr) m₂)
      | .appApp fn₁ fn₂ as₁ as₂ =>
        NbEExprOk env lts fn₁ ∧ NbEExprOk env lts fn₂ ∧
        (expandLets lts fn₁.toExpr).wscopedB d = true ∧ (expandLets lts fn₂.toExpr).wscopedB d = true ∧
        (∀ z ∈ as₁, NbEExprOk env lts z ∧ (expandLets lts z.toExpr).wscopedB d = true) ∧
        (∀ z ∈ as₂, NbEExprOk env lts z ∧ (expandLets lts z.toExpr).wscopedB d = true) ∧
        (DefEq env d (expandLets lts fn₁.toExpr) (expandLets lts fn₂.toExpr) →
         DefEqList env d (as₁.map (fun z => expandLets lts z.toExpr))
                         (as₂.map (fun z => expandLets lts z.toExpr)) →
         DefEq env d (expandLets lts a0.toExpr) (expandLets lts x.toExpr))
      | .projSub e₁ e₂ =>
        NbEExprOk env lts e₁ ∧ NbEExprOk env lts e₂ ∧
        (expandLets lts e₁.toExpr).wscopedB d = true ∧ (expandLets lts e₂.toExpr).wscopedB d = true ∧
        (DefEq env d (expandLets lts e₁.toExpr) (expandLets lts e₂.toExpr) →
         DefEq env d (expandLets lts a0.toExpr) (expandLets lts x.toExpr))
      | .etaL ty₁ body₁ m₁ =>
        NbEExprOk env lts ty₁ ∧ NbEExprOk env lts body₁ ∧
        (expandLets lts ty₁.toExpr).wscopedB d = true ∧ (expandLets lts body₁.toExpr).wscopedB d = true ∧
        expandLets lts a0.toExpr = .lam (expandLets lts ty₁.toExpr) (expandLets lts body₁.toExpr) m₁
      | .etaR ty₂ body₂ m₂ =>
        NbEExprOk env lts ty₂ ∧ NbEExprOk env lts body₂ ∧
        (expandLets lts ty₂.toExpr).wscopedB d = true ∧
        (expandLets lts body₂.toExpr).wscopedB d = true ∧
        expandLets lts x.toExpr = .lam (expandLets lts ty₂.toExpr) (expandLets lts body₂.toExpr) m₂
      | .irrel => True := by
    intro _ x hx hwsX
    cases x with
    | lam _ _ t b m =>
      obtain ⟨ht, hb'⟩ := hx.inv_lam
      simp only [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hwsX
      exact ⟨ht, hb', hwsX.1, hwsX.2, by rw [HExpr.toExpr, expandLets_lam]⟩
    | lit _ _ l =>
      cases l with
      | strVal _ => dsimp only [hStuckStrLitROrEtaROrIrrel]; rw [HExpr.toExpr, expandLets_lit]
      | natVal _ => trivial
    | _ => trivial
  unfold hClassifyStuck
  cases a' with
  | sort h1 m1 u =>
    cases b' with
    | sort _ _ v =>
      intro h; rw [HExpr.toExpr, HExpr.toExpr, expandLets_sort, expandLets_sort]; exact .sort h
    | _ => exact hetaR (.sort h1 m1 u) _ hb hwsB
  | lit _ _ l₁ =>
    unfold hClassifyStuckLitL; dsimp only
    cases l₁ with
    | strVal stLit =>
      cases b' with
      | lit _ _ l₂ =>
        dsimp only
        by_cases h : litEqFO (.strVal stLit) l₂ = true
        · rw [ite_eq_left h]
          have hl : Literal.strVal stLit = l₂ := eq_of_beq (by simpa [litEqFO_eq] using h)
          rw [HExpr.toExpr, HExpr.toExpr, expandLets_lit, expandLets_lit, hl]; exact .refl
        · rw [ite_eq_right h]; trivial
      | const _ _ _ _ | app _ _ _ _ | fvar _ _ _ _ | proj _ _ _ _ _ =>
        simp only [HExpr.toExpr, expandLets_lit]
      | lam _ _ t b m =>
        dsimp only
        obtain ⟨ht, hb'⟩ := hb.inv_lam
        simp only [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hwsB
        exact ⟨ht, hb', hwsB.1, hwsB.2, by rw [HExpr.toExpr, expandLets_lam]⟩
      | _ => trivial
    | natVal n =>
      cases b' with
      | lit _ _ l₂ =>
        dsimp only
        by_cases h : litEqFO (.natVal n) l₂ = true
        · rw [ite_eq_left h]
          have hl : Literal.natVal n = l₂ := eq_of_beq (by simpa [litEqFO_eq] using h)
          rw [HExpr.toExpr, HExpr.toExpr, expandLets_lit, expandLets_lit, hl]; exact .refl
        · rw [ite_eq_right h]; trivial
      | const _ _ c us =>
        cases us with
        | nil =>
          dsimp only
          by_cases hc : keyEqArr c natZeroName = true
          · rw [ite_eq_left hc]
            have hceq : c = natZeroName := keyEqArr_sound hc; subst hceq
            by_cases h0 : Nat.beq n 0 = true
            · rw [ite_eq_left h0, Nat.eq_of_beq_eq_true h0]
              rw [HExpr.toExpr, HExpr.toExpr, expandLets_lit, expandLets_const]; exact .natZero
            · rw [ite_eq_right h0]; trivial
          · rw [ite_eq_right hc]; trivial
        | cons _ _ => trivial
      | app _ _ f x =>
        cases f with
        | const _ _ c us =>
          cases us with
          | nil =>
            cases n with
            | zero => trivial
            | succ k =>
              dsimp only
              by_cases hc : keyEqArr c natSuccName = true
              · rw [ite_eq_left hc]
                have hceq : c = natSuccName := keyEqArr_sound hc; subst hceq
                have hxOk := hb.inv_app.2
                simp only [HExpr.toExpr, expandLets_app, expandLets_const, Expr.wscopedB, Bool.and_eq_true] at hwsB
                have hlitCr : (Expr.lit (md := .anon) (.natVal k)).constsResolve env = true := by
                  have h0 := ha.2.2; rw [HExpr.toExpr, expandLets_lit] at h0; exact h0
                have hlitOk : NbEExprOk env lts (HExpr.mkLit (.natVal k)) :=
                  NbEExprOk.of_noLet (.lit _)
                    (by unfold hHasNoLetFVar; rw [(HExpr.Wf.lit _).fvarBound_eq, HExpr.toExpr_mkLit]; simp only [fvarBoundDeep]; decide)
                    (by rw [HExpr.toExpr_mkLit]; exact hlitCr)
                refine ⟨hlitOk, hxOk,
                  by rw [HExpr.toExpr_mkLit, expandLets_lit]; simp only [Expr.wscopedB], hwsB.2,
                  fun hde => ?_⟩
                rw [HExpr.toExpr_mkLit, expandLets_lit] at hde
                simp only [HExpr.toExpr, expandLets_lit, expandLets_app, expandLets_const]
                exact .natSucc hde
              · rw [ite_eq_right hc]; trivial
          | cons _ _ => trivial
        | _ => trivial
      | lam _ _ t b m =>
        obtain ⟨ht, hb'⟩ := hb.inv_lam
        simp only [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hwsB
        exact ⟨ht, hb', hwsB.1, hwsB.2, by rw [HExpr.toExpr, expandLets_lam]⟩
      | _ => trivial
  | const _ _ n us =>
    unfold hClassifyStuckConst; dsimp only
    cases b' with
    | lit _ _ l =>
      cases l with
      | natVal k =>
        cases us with
        | nil =>
          dsimp only
          by_cases hc : keyEqArr n natZeroName = true
          · rw [ite_eq_left hc]
            have hceq : n = natZeroName := keyEqArr_sound hc; subst hceq
            by_cases h0 : Nat.beq k 0 = true
            · rw [ite_eq_left h0, Nat.eq_of_beq_eq_true h0]
              rw [HExpr.toExpr, HExpr.toExpr, expandLets_const, expandLets_lit]; exact .natZeroR
            · rw [ite_eq_right h0]; trivial
          · rw [ite_eq_right hc]; trivial
        | cons _ _ => trivial
      | strVal _ => dsimp only; rw [HExpr.toExpr, expandLets_lit]
    | const _ _ n' us' =>
      dsimp only
      by_cases hc : keyEqArr n n' = true
      · rw [ite_eq_left hc]
        have hceq : n = n' := keyEqArr_sound hc; subst hceq
        intro hus; rw [HExpr.toExpr, HExpr.toExpr, expandLets_const, expandLets_const]; exact .const hus
      · rw [ite_eq_right hc]; trivial
    | lam _ _ t b m =>
      obtain ⟨ht, hb'⟩ := hb.inv_lam
      simp only [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hwsB
      exact ⟨ht, hb', hwsB.1, hwsB.2, by rw [HExpr.toExpr, expandLets_lam]⟩
    | _ => trivial
  | fvar h1 m1 i ty₁ =>
    cases b' with
    | fvar h2 m2 j ty₂ =>
      dsimp only [hExprAsFvarIdx?]
      by_cases h : Nat.beq i j = true
      · rw [ite_eq_left h]
        have hij : i = j := Nat.eq_of_beq_eq_true h; subst hij
        cases hgv : lts.getVal? i with
        | some v =>
          have h1 : expandLets lts (HExpr.fvar h1 m1 i ty₁).toExpr = expandLets lts (HExpr.fvar h2 m2 i ty₂).toExpr := by
            unfold expandLets expandLetsFuel expandLetsStep; simp only [HExpr.toExpr, hgv]
          rw [h1]; exact .refl
        | none =>
          simp only [HExpr.toExpr]
          rw [expandLets_fvar_none lts hgv, expandLets_fvar_none lts hgv]; exact .fvar
      · rw [ite_eq_right h]; trivial
    | _ => exact hstrOrEtaR (.fvar h1 m1 i ty₁) _ hb hwsB
  | forallE h1 m1 ty₁ body₁ m₁ =>
    cases b' with
    | forallE _ _ ty₂ body₂ m₂ =>
      obtain ⟨ht1, hb1⟩ := ha.inv_forallE; obtain ⟨ht2, hb2⟩ := hb.inv_forallE
      simp only [HExpr.toExpr, expandLets_forallE, Expr.wscopedB, Bool.and_eq_true] at hwsA hwsB
      exact ⟨ht1, hb1, ht2, hb2, hwsA.1, hwsA.2, hwsB.1, hwsB.2,
             by rw [HExpr.toExpr, expandLets_forallE], by rw [HExpr.toExpr, expandLets_forallE]⟩
    | _ => exact hetaR (.forallE h1 m1 ty₁ body₁ m₁) _ hb hwsB
  | lam _ _ ty₁ body₁ m₁ =>
    obtain ⟨ht1, hb1⟩ := ha.inv_lam
    simp only [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hwsA
    cases b' with
    | lam _ _ ty₂ body₂ m₂ =>
      obtain ⟨ht2, hb2⟩ := hb.inv_lam
      simp only [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hwsB
      exact ⟨ht1, hb1, ht2, hb2, hwsA.1, hwsA.2, hwsB.1, hwsB.2,
             by rw [HExpr.toExpr, expandLets_lam], by rw [HExpr.toExpr, expandLets_lam]⟩
    | _ => exact ⟨ht1, hb1, hwsA.1, hwsA.2, by rw [HExpr.toExpr, expandLets_lam]⟩
  | app hh1 mm1 f₁ a₁ =>
    unfold hClassifyStuckApp; dsimp only
    cases b' with
    | lit _ _ l =>
      cases l with
      | natVal n =>
        cases f₁ with
        | const _ _ c us =>
          cases us with
          | nil =>
            cases n with
            | zero => trivial
            | succ k =>
              dsimp only
              by_cases hc : keyEqArr c natSuccName = true
              · rw [ite_eq_left hc]
                have hceq : c = natSuccName := keyEqArr_sound hc; subst hceq
                have ha1Ok := ha.inv_app.2
                simp only [HExpr.toExpr, expandLets_app, expandLets_const, Expr.wscopedB, Bool.and_eq_true] at hwsA
                have hlitCr : (Expr.lit (md := .anon) (.natVal k)).constsResolve env = true := by
                  have h0 := hb.2.2; rw [HExpr.toExpr, expandLets_lit] at h0; exact h0
                have hlitOk : NbEExprOk env lts (HExpr.mkLit (.natVal k)) :=
                  NbEExprOk.of_noLet (.lit _)
                    (by unfold hHasNoLetFVar; rw [(HExpr.Wf.lit _).fvarBound_eq, HExpr.toExpr_mkLit]; simp only [fvarBoundDeep]; decide)
                    (by rw [HExpr.toExpr_mkLit]; exact hlitCr)
                refine ⟨ha1Ok, hlitOk, hwsA.2,
                  by rw [HExpr.toExpr_mkLit, expandLets_lit]; simp only [Expr.wscopedB],
                  fun hde => ?_⟩
                rw [HExpr.toExpr_mkLit, expandLets_lit] at hde
                simp only [HExpr.toExpr, expandLets_app, expandLets_const, expandLets_lit]
                exact .natSuccR hde
              · rw [ite_eq_right hc]; trivial
          | cons _ _ => trivial
        | _ => trivial
      | strVal _ => dsimp only; rw [HExpr.toExpr, expandLets_lit]
    | app hh2 mm2 f₂ a₂ =>
      dsimp only
      obtain ⟨hf1Ok, ha1Ok⟩ := ha.inv_app
      have hsp1Ok := hCollectAppSpineRev_exprOk hf1Ok
      have hsp2Ok := hCollectAppSpineRev_exprOk hb
      have hsp1Mk := expandLets_eq_mkAppN_spineRev lts hf1Ok.1
      have hsp2Mk := expandLets_eq_mkAppN_spineRev lts hb.1
      simp only [HExpr.toExpr, expandLets_app, Expr.wscopedB, Bool.and_eq_true] at hwsA
      have hsp1Ws := wscopedB_mkAppN_inv (hsp1Mk ▸ hwsA.1)
      have hsp2Ws := wscopedB_mkAppN_inv (hsp2Mk ▸ hwsB)
      by_cases hlen : Nat.beq (a₁ :: (hCollectAppSpineRev f₁).argsRev).length
          (hCollectAppSpineRev (.app hh2 mm2 f₂ a₂)).argsRev.length = true
      · rw [ite_eq_left hlen]
        refine ⟨hsp1Ok.1, hsp2Ok.1, hsp1Ws.1, hsp2Ws.1, ?_, ?_, fun hfnDe hargsDe => ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hm
          · exact ⟨ha1Ok, hwsA.2⟩
          · exact ⟨hsp1Ok.2 x hm, hsp1Ws.2 _ (List.mem_map_of_mem (List.mem_reverse.mpr hm))⟩
        · intro x hx
          exact ⟨hsp2Ok.2 x hx, hsp2Ws.2 _ (List.mem_map_of_mem (List.mem_reverse.mpr hx))⟩
        · have hr := defEqList_reverse hargsDe
          rw [List.map_cons, List.reverse_cons, List.map_reverse.symm, List.map_reverse.symm] at hr
          have h1 : expandLets lts (HExpr.app hh1 mm1 f₁ a₁).toExpr =
              Expr.mkAppN (expandLets lts (hCollectAppSpineRev f₁).fn.toExpr)
                (((hCollectAppSpineRev f₁).argsRev.reverse.map (fun x => expandLets lts x.toExpr)) ++
                 [expandLets lts a₁.toExpr]) := by
            have hmkApp : ∀ (fn0 : Expr .anon) (xs : List (Expr .anon)) (y : Expr .anon),
                fn0.mkAppN (xs ++ [y]) = .app (fn0.mkAppN xs) y := by
              intro fn0 xs y; induction xs generalizing fn0 with
              | nil => rfl
              | cons u us ih => exact ih (.app fn0 u)
            rw [hmkApp, ← hsp1Mk]; rfl
          rw [h1, hsp2Mk]
          exact defEq_mkAppN hfnDe hr
      · rw [ite_eq_right hlen]; trivial
    | lam _ _ t b m =>
      obtain ⟨ht, hb'⟩ := hb.inv_lam
      simp only [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hwsB
      exact ⟨ht, hb', hwsB.1, hwsB.2, by rw [HExpr.toExpr, expandLets_lam]⟩
    | _ => trivial
  | proj h1 m1 s₁ i₁ e₁ =>
    cases b' with
    | proj _ _ s₂ i₂ e₂ =>
      dsimp only [hExprAsProj?]
      by_cases h : (keyEqArr s₁ s₂ && Nat.beq i₁ i₂) = true
      · rw [ite_eq_left h]
        simp only [Bool.and_eq_true] at h
        have hs : s₁ = s₂ := keyEqArr_sound h.1; subst hs
        have hi : i₁ = i₂ := Nat.eq_of_beq_eq_true h.2; subst hi
        simp only [HExpr.toExpr, expandLets_proj, Expr.wscopedB] at hwsA hwsB
        exact ⟨ha.inv_proj.2, hb.inv_proj.2, hwsA, hwsB, fun hde => by
          rw [HExpr.toExpr, HExpr.toExpr, expandLets_proj, expandLets_proj]; exact .proj hde⟩
      · rw [ite_eq_right h]; trivial
    | _ => exact hstrOrEtaR (.proj h1 m1 s₁ i₁ e₁) _ hb hwsB
  | bvar h1 m1 i => exact hetaR (.bvar h1 m1 i) _ hb hwsB
  | letE h1 m1 ty v b lm => exact hetaR (.letE h1 m1 ty v b lm) _ hb hwsB

/-! ## Section 2: Step Lemmas for the First 14 Mutual Functions of `NbERed.lean` -/

section Part1Steps

variable {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
variable {lps : List LevelParam} {tLim fuel : Nat}

/-! ### 1. `nbeDefEqList` -/

private theorem nbeDefEqList_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (as bs : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeDefEqList (fuel + 1) ctx depth as bs st =
    match as with
    | [] => match bs with | [] => .ok true st | _ :: _ => .ok false st
    | a :: as' =>
      match bs with
      | [] => .ok false st
      | b :: bs' =>
        match nbeDefEq fuel ctx depth true a b st with
        | .err st1 => .err st1
        | .ok true st1 => nbeDefEqList fuel ctx depth as' bs' st1
        | .ok false st1 => .ok false st1 := rfl

theorem step_nbeDefEqList
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d as bs st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      (∀ a ∈ as, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
      (∀ b ∈ bs, NbEExprOk (envAt st.taskLimit) st.lets b ∧ (expandLets st.lets b.toExpr).wscopedB d = true) →
      (∀ res st', nbeDefEqList (fuel + 1) taskCtx d as bs st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → DefEqList (envAt st.taskLimit) d
          (as.map (fun a => expandLets st.lets a.toExpr))
          (bs.map (fun b => expandLets st.lets b.toExpr)))) ∧
      (∀ st', nbeDefEqList (fuel + 1) taskCtx d as bs st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d as bs st hdLe hinv hlim has hbs
  rw [nbeDefEqList_succ]
  cases as with
  | nil =>
    try dsimp only
    cases bs with
    | nil =>
      try dsimp only
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ => .nil⟩,
             fun _ h => nomatch h⟩
    | cons _ _ =>
      try dsimp only
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
             fun _ h => nomatch h⟩
  | cons a as' =>
    try dsimp only
    cases bs with
    | nil =>
      try dsimp only
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
             fun _ h => nomatch h⟩
    | cons b bs' =>
      try dsimp only
      have ha := has a (List.mem_cons_self ..)
      have hb := hbs b (List.mem_cons_self ..)
      have h1 := ih.defeq d true a b st hdLe hinv hlim ha.1 hb.1 ha.2 hb.2
      cases hr1 : nbeDefEq fuel taskCtx d true a b st with
      | err st1 =>
        try dsimp only
        obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
      | ok b1 st1 =>
        try dsimp only
        obtain ⟨hi1, hs1, hde1⟩ := h1.1 b1 st1 hr1
        cases b1 with
        | false =>
          try dsimp only
          exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun hf => nomatch hf⟩,
                 fun _ h => nomatch h⟩
        | true =>
          try dsimp only
          have h2 := ih.defEqList d as' bs' st1 hdLe hi1 (hs1.limEq.trans hlim)
            (fun x hx => hs1.limEq ▸ hs1.letsEq ▸ has x (List.mem_cons_of_mem _ hx))
            (fun x hx => hs1.limEq ▸ hs1.letsEq ▸ hbs x (List.mem_cons_of_mem _ hx))
          refine ⟨fun res st' h => ?_, fun st' h => ?_⟩
          · obtain ⟨hi2, hs2, hde2⟩ := h2.1 res st' h
            refine ⟨hi2, hs1.trans hs2, fun hr => ?_⟩
            simp only [List.map_cons]
            exact .cons (hde1 rfl) (hs1.limEq ▸ hs1.letsEq ▸ hde2 hr)
          · obtain ⟨hi2, hs2⟩ := h2.2 st' h
            exact ⟨hi2, hs1.trans hs2⟩

/-! ### 2. `nbeDefEqMaskedNonProof` -/

private theorem nbeDefEqMaskedNonProof_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (npLo npHi : UInt32) (argIdx : Nat) (asRev bsRev : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeDefEqMaskedNonProof (fuel + 1) ctx depth npLo npHi argIdx asRev bsRev st =
    match asRev with
    | [] => match bsRev with | [] => .ok true st | _ :: _ => .ok false st
    | a :: as' =>
      match bsRev with
      | [] => .ok false st
      | b :: bs' =>
        if !npMaskShouldCompare npLo npHi argIdx then
          nbeDefEqMaskedNonProof fuel ctx depth npLo npHi (argIdx - 1) as' bs' st
        else if hexprEqFO a b then
          nbeDefEqMaskedNonProof fuel ctx depth npLo npHi (argIdx - 1) as' bs' st
        else
          match nbeDefEq fuel ctx depth true a b st with
          | .err st1 => .err st1
          | .ok false st1 => .ok false st1
          | .ok true st1 =>
            nbeDefEqMaskedNonProof fuel ctx depth npLo npHi (argIdx - 1) as' bs' st1 := rfl

theorem step_nbeDefEqMaskedNonProof
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d npLo npHi argIdx asRev bsRev st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      (∀ a ∈ asRev, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
      (∀ b ∈ bsRev, NbEExprOk (envAt st.taskLimit) st.lets b ∧ (expandLets st.lets b.toExpr).wscopedB d = true) →
      (∀ res st', nbeDefEqMaskedNonProof (fuel + 1) taskCtx d npLo npHi argIdx asRev bsRev st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → asRev.length = bsRev.length ∧
          ∀ (k : Nat) (hka : k < asRev.length) (hkb : k < bsRev.length),
            npMaskShouldCompare npLo npHi (argIdx - k) = true →
            DefEq (envAt st.taskLimit) d
              (expandLets st.lets (asRev[k]'hka).toExpr) (expandLets st.lets (bsRev[k]'hkb).toExpr))) ∧
      (∀ st', nbeDefEqMaskedNonProof (fuel + 1) taskCtx d npLo npHi argIdx asRev bsRev st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d npLo npHi argIdx asRev bsRev st hdLe hinv hlim has hbs
  rw [nbeDefEqMaskedNonProof_succ]
  cases asRev with
  | nil =>
    try dsimp only
    cases bsRev with
    | nil =>
      try dsimp only
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ => ⟨rfl, fun _ hka => nomatch hka⟩⟩,
             fun _ h => nomatch h⟩
    | cons _ _ =>
      try dsimp only
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
             fun _ h => nomatch h⟩
  | cons a as' =>
    try dsimp only
    cases bsRev with
    | nil =>
      try dsimp only
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
             fun _ h => nomatch h⟩
    | cons b bs' =>
      try dsimp only
      have ha := has a (List.mem_cons_self ..)
      have hb := hbs b (List.mem_cons_self ..)
      have has' : ∀ x ∈ as', NbEExprOk (envAt st.taskLimit) st.lets x ∧ (expandLets st.lets x.toExpr).wscopedB d = true :=
        fun x hx => has x (List.mem_cons_of_mem _ hx)
      have hbs' : ∀ x ∈ bs', NbEExprOk (envAt st.taskLimit) st.lets x ∧ (expandLets st.lets x.toExpr).wscopedB d = true :=
        fun x hx => hbs x (List.mem_cons_of_mem _ hx)
      by_cases hskip : (!npMaskShouldCompare npLo npHi argIdx) = true
      · rw [ite_eq_left hskip]
        have hmaskF : npMaskShouldCompare npLo npHi argIdx = false := by
          cases h : npMaskShouldCompare npLo npHi argIdx <;> simp [h] at hskip ⊢
        have hrec := ih.defEqMaskedNonProof d npLo npHi (argIdx - 1) as' bs' st hdLe hinv hlim has' hbs'
        refine ⟨fun res st' h => ?_, hrec.2⟩
        obtain ⟨hi', hs', hsem⟩ := hrec.1 res st' h
        refine ⟨hi', hs', fun hr => ?_⟩
        obtain ⟨hlen, hall⟩ := hsem hr
        refine ⟨by simp [hlen], fun k hka hkb hcmp => ?_⟩
        cases k with
        | zero => simp only [Nat.sub_zero] at hcmp; rw [hmaskF] at hcmp; exact nomatch hcmp
        | succ k' =>
          have hsub : argIdx - (k' + 1) = (argIdx - 1) - k' := by omega
          rw [hsub] at hcmp
          exact hall k' (Nat.lt_of_succ_lt_succ hka) (Nat.lt_of_succ_lt_succ hkb) hcmp
      · rw [ite_eq_right hskip]
        by_cases heq : hexprEqFO a b = true
        · rw [ite_eq_left heq]
          have hab : a.toExpr = b.toExpr := hexprEqFO_toExpr heq
          have hrec := ih.defEqMaskedNonProof d npLo npHi (argIdx - 1) as' bs' st hdLe hinv hlim has' hbs'
          refine ⟨fun res st' h => ?_, hrec.2⟩
          obtain ⟨hi', hs', hsem⟩ := hrec.1 res st' h
          refine ⟨hi', hs', fun hr => ?_⟩
          obtain ⟨hlen, hall⟩ := hsem hr
          refine ⟨by simp [hlen], fun k hka hkb hcmp => ?_⟩
          cases k with
          | zero => dsimp only [List.getElem_cons_zero]; rw [hab]; exact .refl
          | succ k' =>
            have hsub : argIdx - (k' + 1) = (argIdx - 1) - k' := by omega
            rw [hsub] at hcmp
            exact hall k' (Nat.lt_of_succ_lt_succ hka) (Nat.lt_of_succ_lt_succ hkb) hcmp
        · rw [ite_eq_right heq]
          have h1 := ih.defeq d true a b st hdLe hinv hlim ha.1 hb.1 ha.2 hb.2
          cases hr1 : nbeDefEq fuel taskCtx d true a b st with
          | err st1 =>
            try dsimp only
            obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
          | ok b1 st1 =>
            try dsimp only
            obtain ⟨hi1, hs1, hde1⟩ := h1.1 b1 st1 hr1
            cases b1 with
            | false =>
              try dsimp only
              exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun hf => nomatch hf⟩,
                     fun _ h => nomatch h⟩
            | true =>
              try dsimp only
              have h2 := ih.defEqMaskedNonProof d npLo npHi (argIdx - 1) as' bs' st1 hdLe hi1 (hs1.limEq.trans hlim)
                (fun x hx => hs1.limEq ▸ hs1.letsEq ▸ has' x hx)
                (fun x hx => hs1.limEq ▸ hs1.letsEq ▸ hbs' x hx)
              refine ⟨fun res st' h => ?_, fun st' h => ?_⟩
              · obtain ⟨hi2, hs2, hsem⟩ := h2.1 res st' h
                refine ⟨hi2, hs1.trans hs2, fun hr => ?_⟩
                obtain ⟨hlen, hall⟩ := hsem hr
                refine ⟨by simp [hlen], fun k hka hkb hcmp => ?_⟩
                cases k with
                | zero => exact hde1 rfl
                | succ k' =>
                  have hsub : argIdx - (k' + 1) = (argIdx - 1) - k' := by omega
                  rw [hsub] at hcmp
                  exact hs1.limEq ▸ hs1.letsEq ▸ hall k' (Nat.lt_of_succ_lt_succ hka) (Nat.lt_of_succ_lt_succ hkb) hcmp
              · obtain ⟨hi2, hs2⟩ := h2.2 st' h
                exact ⟨hi2, hs1.trans hs2⟩

/-! ### 3. `nbeDefEqMaskedProofs` -/

private theorem nbeDefEqMaskedProofs_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (npLo npHi : UInt32) (argIdx : Nat) (asRev bsRev : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeDefEqMaskedProofs (fuel + 1) ctx depth npLo npHi argIdx asRev bsRev st =
    match asRev with
    | [] => match bsRev with | [] => .ok true st | _ :: _ => .ok false st
    | a :: as' =>
      match bsRev with
      | [] => .ok false st
      | b :: bs' =>
        if npMaskShouldCompare npLo npHi argIdx then
          nbeDefEqMaskedProofs fuel ctx depth npLo npHi (argIdx - 1) as' bs' st
        else if hexprEqFO a b then
          nbeDefEqMaskedProofs fuel ctx depth npLo npHi (argIdx - 1) as' bs' st
        else if hHasNoLetFVar a && hHasNoLetFVar b && proofFastIsYesFO (hProofFastPair ctx a b) then
          nbeDefEqMaskedProofs fuel ctx depth npLo npHi (argIdx - 1) as' bs' st
        else
          match nbeProofIrrel fuel ctx depth a b st with
          | .err st1 => .err st1
          | .ok true st1 =>
            nbeDefEqMaskedProofs fuel ctx depth npLo npHi (argIdx - 1) as' bs' st1
          | .ok false st1 =>
            match nbeDefEq fuel ctx depth true a b st1 with
            | .err st2 => .err st2
            | .ok false st2 => .ok false st2
            | .ok true st2 =>
              nbeDefEqMaskedProofs fuel ctx depth npLo npHi (argIdx - 1) as' bs' st2 := rfl

theorem step_nbeDefEqMaskedProofs
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d npLo npHi argIdx asRev bsRev st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      (∀ a ∈ asRev, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
      (∀ b ∈ bsRev, NbEExprOk (envAt st.taskLimit) st.lets b ∧ (expandLets st.lets b.toExpr).wscopedB d = true) →
      (∀ res st', nbeDefEqMaskedProofs (fuel + 1) taskCtx d npLo npHi argIdx asRev bsRev st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → asRev.length = bsRev.length ∧
          ∀ (k : Nat) (hka : k < asRev.length) (hkb : k < bsRev.length),
            npMaskShouldCompare npLo npHi (argIdx - k) = false →
            DefEq (envAt st.taskLimit) d
              (expandLets st.lets (asRev[k]'hka).toExpr) (expandLets st.lets (bsRev[k]'hkb).toExpr))) ∧
      (∀ st', nbeDefEqMaskedProofs (fuel + 1) taskCtx d npLo npHi argIdx asRev bsRev st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d npLo npHi argIdx asRev bsRev st hdLe hinv hlim has hbs
  rw [nbeDefEqMaskedProofs_succ]
  cases asRev with
  | nil =>
    try dsimp only
    cases bsRev with
    | nil =>
      try dsimp only
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ => ⟨rfl, fun _ hka => nomatch hka⟩⟩,
             fun _ h => nomatch h⟩
    | cons _ _ =>
      try dsimp only
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
             fun _ h => nomatch h⟩
  | cons a as' =>
    try dsimp only
    cases bsRev with
    | nil =>
      try dsimp only
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
             fun _ h => nomatch h⟩
    | cons b bs' =>
      try dsimp only
      have ha := has a (List.mem_cons_self ..)
      have hb := hbs b (List.mem_cons_self ..)
      have has' : ∀ x ∈ as', NbEExprOk (envAt st.taskLimit) st.lets x ∧ (expandLets st.lets x.toExpr).wscopedB d = true :=
        fun x hx => has x (List.mem_cons_of_mem _ hx)
      have hbs' : ∀ x ∈ bs', NbEExprOk (envAt st.taskLimit) st.lets x ∧ (expandLets st.lets x.toExpr).wscopedB d = true :=
        fun x hx => hbs x (List.mem_cons_of_mem _ hx)
      by_cases hskip : npMaskShouldCompare npLo npHi argIdx = true
      · rw [ite_eq_left hskip]
        have hrec := ih.defEqMaskedProofs d npLo npHi (argIdx - 1) as' bs' st hdLe hinv hlim has' hbs'
        refine ⟨fun res st' h => ?_, hrec.2⟩
        obtain ⟨hi', hs', hsem⟩ := hrec.1 res st' h
        refine ⟨hi', hs', fun hr => ?_⟩
        obtain ⟨hlen, hall⟩ := hsem hr
        refine ⟨by simp [hlen], fun k hka hkb hcmp => ?_⟩
        cases k with
        | zero => simp only [Nat.sub_zero] at hcmp; rw [hskip] at hcmp; exact nomatch hcmp
        | succ k' =>
          have hsub : argIdx - (k' + 1) = (argIdx - 1) - k' := by omega
          rw [hsub] at hcmp
          exact hall k' (Nat.lt_of_succ_lt_succ hka) (Nat.lt_of_succ_lt_succ hkb) hcmp
      · rw [ite_eq_right hskip]
        by_cases heq : hexprEqFO a b = true
        · rw [ite_eq_left heq]
          have hab : a.toExpr = b.toExpr := hexprEqFO_toExpr heq
          have hrec := ih.defEqMaskedProofs d npLo npHi (argIdx - 1) as' bs' st hdLe hinv hlim has' hbs'
          refine ⟨fun res st' h => ?_, hrec.2⟩
          obtain ⟨hi', hs', hsem⟩ := hrec.1 res st' h
          refine ⟨hi', hs', fun hr => ?_⟩
          obtain ⟨hlen, hall⟩ := hsem hr
          refine ⟨by simp [hlen], fun k hka hkb hcmp => ?_⟩
          cases k with
          | zero => dsimp only [List.getElem_cons_zero]; rw [hab]; exact .refl
          | succ k' =>
            have hsub : argIdx - (k' + 1) = (argIdx - 1) - k' := by omega
            rw [hsub] at hcmp
            exact hall k' (Nat.lt_of_succ_lt_succ hka) (Nat.lt_of_succ_lt_succ hkb) hcmp
        · rw [ite_eq_right heq]
          by_cases hpf : (hHasNoLetFVar a && hHasNoLetFVar b && proofFastIsYesFO (hProofFastPair taskCtx a b)) = true
          · rw [ite_eq_left hpf]
            simp only [Bool.and_eq_true] at hpf
            have htc' := htc st hlim
            have hexpA := expandLets_of_hHasNoLetFVar st.lets ha.1.1 hpf.1.1
            have hexpB := expandLets_of_hHasNoLetFVar st.lets hb.1.1 hpf.1.2
            have hpy : hProofFastPair taskCtx a b = .yes := by
              cases hp : hProofFastPair taskCtx a b <;> simp [hp, proofFastIsYesFO] at hpf ⊢
            obtain ⟨hpa, hpb⟩ := hProofFastPair_yes htc'.agree htc'.envWF (hexpA ▸ ha.1.2.2) (hexpB ▸ hb.1.2.2) hpy
            have hde0 : DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr) := by
              rw [hexpA, hexpB]; exact .proofFast hpa hpb
            have hrec := ih.defEqMaskedProofs d npLo npHi (argIdx - 1) as' bs' st hdLe hinv hlim has' hbs'
            refine ⟨fun res st' h => ?_, hrec.2⟩
            obtain ⟨hi', hs', hsem⟩ := hrec.1 res st' h
            refine ⟨hi', hs', fun hr => ?_⟩
            obtain ⟨hlen, hall⟩ := hsem hr
            refine ⟨by simp [hlen], fun k hka hkb hcmp => ?_⟩
            cases k with
            | zero => exact hde0
            | succ k' =>
              have hsub : argIdx - (k' + 1) = (argIdx - 1) - k' := by omega
              rw [hsub] at hcmp
              exact hall k' (Nat.lt_of_succ_lt_succ hka) (Nat.lt_of_succ_lt_succ hkb) hcmp
          · rw [ite_eq_right hpf]
            have hpi := ih.proofIrrel d a b st hdLe hinv hlim ha.1 hb.1 ha.2 hb.2
            cases hr1 : nbeProofIrrel fuel taskCtx d a b st with
            | err st1 =>
              try dsimp only
              obtain ⟨hi1, hs1⟩ := hpi.2 st1 hr1
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
            | ok b1 st1 =>
              try dsimp only
              obtain ⟨hi1, hs1, hde1⟩ := hpi.1 b1 st1 hr1
              cases b1 with
              | true =>
                try dsimp only
                have hrec := ih.defEqMaskedProofs d npLo npHi (argIdx - 1) as' bs' st1 hdLe hi1 (hs1.limEq.trans hlim)
                  (fun x hx => hs1.limEq ▸ hs1.letsEq ▸ has' x hx)
                  (fun x hx => hs1.limEq ▸ hs1.letsEq ▸ hbs' x hx)
                refine ⟨fun res st' h => ?_, fun st' h => ?_⟩
                · obtain ⟨hi2, hs2, hsem⟩ := hrec.1 res st' h
                  refine ⟨hi2, hs1.trans hs2, fun hr => ?_⟩
                  obtain ⟨hlen, hall⟩ := hsem hr
                  refine ⟨by simp [hlen], fun k hka hkb hcmp => ?_⟩
                  cases k with
                  | zero => exact hde1 rfl
                  | succ k' =>
                    have hsub : argIdx - (k' + 1) = (argIdx - 1) - k' := by omega
                    rw [hsub] at hcmp
                    exact hs1.limEq ▸ hs1.letsEq ▸ hall k' (Nat.lt_of_succ_lt_succ hka) (Nat.lt_of_succ_lt_succ hkb) hcmp
                · obtain ⟨hi2, hs2⟩ := hrec.2 st' h
                  exact ⟨hi2, hs1.trans hs2⟩
              | false =>
                try dsimp only
                have h2 := ih.defeq d true a b st1 hdLe hi1 (hs1.limEq.trans hlim)
                  (hs1.limEq ▸ hs1.letsEq ▸ ha.1) (hs1.limEq ▸ hs1.letsEq ▸ hb.1)
                  (hs1.letsEq ▸ ha.2) (hs1.letsEq ▸ hb.2)
                cases hr2 : nbeDefEq fuel taskCtx d true a b st1 with
                | err st2 =>
                  try dsimp only
                  obtain ⟨hi2, hs2⟩ := h2.2 st2 hr2
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
                | ok b2 st2 =>
                  try dsimp only
                  obtain ⟨hi2, hs2, hde2⟩ := h2.1 b2 st2 hr2
                  cases b2 with
                  | false =>
                    try dsimp only
                    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi2, hs1.trans hs2, fun hf => nomatch hf⟩,
                           fun _ h => nomatch h⟩
                  | true =>
                    try dsimp only
                    have hs12 := hs1.trans hs2
                    have hrec := ih.defEqMaskedProofs d npLo npHi (argIdx - 1) as' bs' st2 hdLe hi2 (hs12.limEq.trans hlim)
                      (fun x hx => hs12.limEq ▸ hs12.letsEq ▸ has' x hx)
                      (fun x hx => hs12.limEq ▸ hs12.letsEq ▸ hbs' x hx)
                    refine ⟨fun res st' h => ?_, fun st' h => ?_⟩
                    · obtain ⟨hi3, hs3, hsem⟩ := hrec.1 res st' h
                      refine ⟨hi3, hs12.trans hs3, fun hr => ?_⟩
                      obtain ⟨hlen, hall⟩ := hsem hr
                      refine ⟨by simp [hlen], fun k hka hkb hcmp => ?_⟩
                      cases k with
                      | zero => exact hs1.limEq ▸ hs1.letsEq ▸ hde2 rfl
                      | succ k' =>
                        have hsub : argIdx - (k' + 1) = (argIdx - 1) - k' := by omega
                        rw [hsub] at hcmp
                        exact hs12.limEq ▸ hs12.letsEq ▸ hall k' (Nat.lt_of_succ_lt_succ hka) (Nat.lt_of_succ_lt_succ hkb) hcmp
                    · obtain ⟨hi3, hs3⟩ := hrec.2 st' h
                      exact ⟨hi3, hs12.trans hs3⟩

/-! ### 4. `nbeDefEqConstSpineMasked` (Formal Proof-Blanking Spine Soundness!) -/

private theorem nbeDefEqConstSpineMasked_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (headKey : Key .anon) (us : List Level) (asRev bsRev : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeDefEqConstSpineMasked (fuel + 1) ctx depth headKey us asRev bsRev st =
    match asRev with
    | [] =>
      match bsRev with
      | [] => .ok true st
      | _ :: _ => .ok false st
    | [a] =>
      match bsRev with
      | [b] =>
        if hexprEqFO a b then .ok true st
        else nbeDefEq fuel ctx depth true a b st
      | _ => .ok false st
    | _ :: _ :: _ =>
      let sr := nbeStripEqSuffix (asRev.length - 1) asRev bsRev
      match sr.remA with
      | [] =>
        match sr.remB with
        | [] => .ok true st
        | _ :: _ => .ok false st
      | [a] =>
        match sr.remB with
        | [b] => nbeDefEq fuel ctx depth true a b st
        | _ => .ok false st
      | _ :: _ :: _ =>
        let mr := nbeConstSpineMask ctx headKey us st
        if mr.isAll then
          nbeDefEqList fuel ctx depth sr.remA sr.remB mr.st
        else
          match nbeDefEqMaskedNonProof fuel ctx depth (mr.lo ||| (0 : UInt32)) (mr.hi ||| (0 : UInt32)) sr.remIdx sr.remA sr.remB mr.st with
          | .err st2 => .err st2
          | .ok false st2 => .ok false st2
          | .ok true st2 =>
            nbeDefEqMaskedProofs fuel ctx depth (mr.lo ||| (0 : UInt32)) (mr.hi ||| (0 : UInt32)) sr.remIdx sr.remA sr.remB st2 := rfl

theorem step_nbeDefEqConstSpineMasked
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d headKey us asRev bsRev st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      (∀ a ∈ asRev, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
      (∀ b ∈ bsRev, NbEExprOk (envAt st.taskLimit) st.lets b ∧ (expandLets st.lets b.toExpr).wscopedB d = true) →
      (∀ res st', nbeDefEqConstSpineMasked (fuel + 1) taskCtx d headKey us asRev bsRev st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → DefEqList (envAt st.taskLimit) d
          (asRev.map (fun a => expandLets st.lets a.toExpr))
          (bsRev.map (fun b => expandLets st.lets b.toExpr)))) ∧
      (∀ st', nbeDefEqConstSpineMasked (fuel + 1) taskCtx d headKey us asRev bsRev st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d headKey us asRev bsRev st hdLe hinv hlim has hbs
  rw [nbeDefEqConstSpineMasked_succ]
  cases asRev with
  | nil =>
    dsimp only
    cases bsRev with
    | nil =>
      dsimp only
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ => .nil⟩,
             fun _ h => nomatch h⟩
    | cons _ _ =>
      dsimp only
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
             fun _ h => nomatch h⟩
  | cons a1 as1 =>
    cases as1 with
    | nil =>
      dsimp only
      cases bsRev with
      | nil =>
        dsimp only
        exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
               fun _ h => nomatch h⟩
      | cons b1 bs1 =>
        cases bs1 with
        | nil =>
          dsimp only
          have ha := has a1 (List.mem_cons_self ..)
          have hb := hbs b1 (List.mem_cons_self ..)
          by_cases heq : hexprEqFO a1 b1 = true
          · rw [ite_eq_left heq]
            have hab := hexprEqFO_toExpr heq
            exact ⟨fun res st' h => by
              obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
              exact ⟨hinv, .refl _, fun _ => by simp only [List.map_singleton]; rw [hab]; exact .cons .refl .nil⟩,
              fun _ h => nomatch h⟩
          · rw [ite_eq_right heq]
            have h1 := ih.defeq d true a1 b1 st hdLe hinv hlim ha.1 hb.1 ha.2 hb.2
            exact ⟨fun res st' h => by
              obtain ⟨hi', hs', hde⟩ := h1.1 res st' h
              exact ⟨hi', hs', fun hr => .cons (hde hr) .nil⟩, h1.2⟩
        | cons _ _ =>
          dsimp only
          exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
                 fun _ h => nomatch h⟩
    | cons a2 as2 =>
      dsimp only
      have hstrip := nbeStripEqSuffix_spec (env := envAt st.taskLimit) (lts := st.lets) (d := d)
        ((a1 :: a2 :: as2).length - 1) (a1 :: a2 :: as2) bsRev
        (fun a ha => (has a ha).1.1) (fun b hb => (hbs b hb).1.1)
      cases hst : nbeStripEqSuffix ((a1 :: a2 :: as2).length - 1) (a1 :: a2 :: as2) bsRev with
      | mk remIdx remA remB =>
        rw [hst] at hstrip; dsimp only at hstrip ⊢
        have hremA : ∀ a ∈ remA, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true :=
          fun a ha => has a (hstrip.1 a ha)
        have hremB : ∀ b ∈ remB, NbEExprOk (envAt st.taskLimit) st.lets b ∧ (expandLets st.lets b.toExpr).wscopedB d = true :=
          fun b hb => hbs b (hstrip.2.1 b hb)
        cases remA with
        | nil =>
          dsimp only
          cases remB with
          | nil =>
            dsimp only
            exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ => hstrip.2.2 .nil⟩,
                   fun _ h => nomatch h⟩
          | cons _ _ =>
            dsimp only
            exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
                   fun _ h => nomatch h⟩
        | cons ra1 ras1 =>
          cases ras1 with
          | nil =>
            dsimp only
            cases remB with
            | nil =>
              dsimp only
              exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
                     fun _ h => nomatch h⟩
            | cons rb1 rbs1 =>
              cases rbs1 with
              | nil =>
                dsimp only
                have ha := hremA ra1 (List.mem_cons_self ..)
                have hb := hremB rb1 (List.mem_cons_self ..)
                have h1 := ih.defeq d true ra1 rb1 st hdLe hinv hlim ha.1 hb.1 ha.2 hb.2
                exact ⟨fun res st' h => by
                  obtain ⟨hi', hs', hde⟩ := h1.1 res st' h
                  exact ⟨hi', hs', fun hr => hstrip.2.2 (.cons (hde hr) .nil)⟩, h1.2⟩
              | cons _ _ =>
                dsimp only
                exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
                       fun _ h => nomatch h⟩
          | cons ra2 ras2 =>
            dsimp only
            have hmSp := nbeConstSpineMask_spec (taskCtx := taskCtx) hinv headKey us
            cases hmr : nbeConstSpineMask taskCtx headKey us st with
            | mk st1 isAll npLo npHi =>
              rw [hmr] at hmSp; dsimp only at hmSp ⊢
              obtain ⟨hi1, hs1⟩ := hmSp
              by_cases hall : isAll = true
              · rw [ite_eq_left hall]
                have hl := ih.defEqList d (ra1 :: ra2 :: ras2) remB st1 hdLe hi1 (hs1.limEq.trans hlim)
                  (fun a ha => hs1.limEq ▸ hs1.letsEq ▸ hremA a ha)
                  (fun b hb => hs1.limEq ▸ hs1.letsEq ▸ hremB b hb)
                exact ⟨fun res st' h => by
                  obtain ⟨hi2, hs2, hde⟩ := hl.1 res st' h
                  exact ⟨hi2, hs1.trans hs2, fun hr => hstrip.2.2 (hs1.limEq ▸ hs1.letsEq ▸ hde hr)⟩,
                  fun st' h => by obtain ⟨hi2, hs2⟩ := hl.2 st' h; exact ⟨hi2, hs1.trans hs2⟩⟩
              · rw [ite_eq_right hall]
                simp only [nbe_u32_or_zero]
                have h1 := ih.defEqMaskedNonProof d npLo npHi remIdx (ra1 :: ra2 :: ras2) remB st1 hdLe hi1
                  (hs1.limEq.trans hlim)
                  (fun a ha => hs1.limEq ▸ hs1.letsEq ▸ hremA a ha)
                  (fun b hb => hs1.limEq ▸ hs1.letsEq ▸ hremB b hb)
                cases hr1 : nbeDefEqMaskedNonProof fuel taskCtx d npLo npHi remIdx (ra1 :: ra2 :: ras2) remB st1 with
                | err st2 =>
                  dsimp only
                  obtain ⟨hi2, hs2⟩ := h1.2 st2 hr1
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
                | ok b1 st2 =>
                  obtain ⟨hi2, hs2, hsem1⟩ := h1.1 b1 st2 hr1
                  cases b1 with
                  | false =>
                    dsimp only
                    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi2, hs1.trans hs2, fun hf => nomatch hf⟩,
                           fun _ h => nomatch h⟩
                  | true =>
                    dsimp only
                    have hs12 := hs1.trans hs2
                    have h2 := ih.defEqMaskedProofs d npLo npHi remIdx (ra1 :: ra2 :: ras2) remB st2 hdLe hi2
                      (hs12.limEq.trans hlim)
                      (fun a ha => hs12.limEq ▸ hs12.letsEq ▸ hremA a ha)
                      (fun b hb => hs12.limEq ▸ hs12.letsEq ▸ hremB b hb)
                    refine ⟨fun res st' h => ?_, fun st' h => ?_⟩
                    · obtain ⟨hi3, hs3, hsem2⟩ := h2.1 res st' h
                      refine ⟨hi3, hs12.trans hs3, fun hr => hstrip.2.2 ?_⟩
                      obtain ⟨hlen1, hall1⟩ := hsem1 rfl
                      obtain ⟨_, hall2⟩ := hsem2 hr
                      apply defEqList_of_getElem (by simp only [List.length_map]; exact hlen1)
                      intro k hka hkb
                      have hka' : k < (ra1 :: ra2 :: ras2).length := by simpa using hka
                      have hkb' : k < remB.length := by simpa using hkb
                      rw [List.getElem_map, List.getElem_map]
                      cases hbit : npMaskShouldCompare npLo npHi (remIdx - k) with
                      | true =>
                        have h := hall1 k hka' hkb' hbit
                        rw [hs1.limEq, hs1.letsEq] at h; exact h
                      | false =>
                        have h := hall2 k hka' hkb' hbit
                        rw [hs12.limEq, hs12.letsEq] at h; exact h
                    · obtain ⟨hi3, hs3⟩ := h2.2 st' h
                      exact ⟨hi3, hs12.trans hs3⟩

/-! ### 5. `nbeIotaCertsSpine` -/

private theorem nbeIotaCertsSpine_succ (ctx : FinalHEnv .anon) (depth : Nat) (lic : Bool)
    (tySpine : HExpr .anon) (subsRev args : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeIotaCertsSpine (fuel + 1) ctx depth lic tySpine subsRev args st =
    match args with
    | [] => .ok true st
    | arg :: rest =>
      match hExprAsForall? tySpine with
      | none => .ok false st
      | some p =>
        if Nat.beq (HExpr.bvarBound arg) 0 then
          if lic && p.bmeta.pw.isNever then
            nbeIotaCertsSpine fuel ctx depth lic p.body (arg :: subsRev) rest st
          else
            match nbeInferIO fuel ctx depth arg st with
            | .err st1 => .err st1
            | .ok ta st1 =>
              if hEqInstListClosed ta p.ty subsRev 0 then
                nbeIotaCertsSpine fuel ctx depth lic p.body (arg :: subsRev) rest st1
              else
                let ⟨pty, st1a⟩ := st1.instListClosedS p.ty subsRev 0
                match nbeDefEq fuel ctx depth true ta pty st1a with
                | .err st2 => .err st2
                | .ok true st2 =>
                  nbeIotaCertsSpine fuel ctx depth lic p.body (arg :: subsRev) rest st2
                | .ok false st2 => .ok false st2
        else .ok false st := rfl

theorem step_nbeIotaCertsSpine
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d lic tySpine subsRev args st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets tySpine →
      (expandLets st.lets tySpine.toExpr).wscopedB d = true →
      (∀ s ∈ subsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧ (expandLets st.lets s.toExpr).wscopedB d = true) →
      (∀ a ∈ args, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
      hAllBVarClosed subsRev = true →
      (∀ res st', nbeIotaCertsSpine (fuel + 1) taskCtx d lic tySpine subsRev args st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → Certs (envAt st.taskLimit) d lic
          ((expandLets st.lets tySpine.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
          (args.map (fun a => expandLets st.lets a.toExpr)))) ∧
      (∀ st', nbeIotaCertsSpine (fuel + 1) taskCtx d lic tySpine subsRev args st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d lic tySpine subsRev args st hdLe hinv hlim htyOk htyWs hsubs hargs hcl
  rw [nbeIotaCertsSpine_succ]
  cases args with
  | nil =>
    try dsimp only
    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ => .nil⟩,
           fun _ h => nomatch h⟩
  | cons arg rest =>
    try dsimp only
    cases hfa : hExprAsForall? tySpine with
    | none =>
      try dsimp only
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
             fun _ h => nomatch h⟩
    | some p =>
      try dsimp only
      obtain ⟨htyEq, hpTyOk, hpBodyOk, hpTyWs, hpBodyWs⟩ := nbeExprAsForall?_eq_some htyOk htyWs hfa
      have harg := hargs arg (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, NbEExprOk (envAt st.taskLimit) st.lets x ∧ (expandLets st.lets x.toExpr).wscopedB d = true :=
        fun x hx => hargs x (List.mem_cons_of_mem _ hx)
      by_cases hbb : Nat.beq (HExpr.bvarBound arg) 0 = true
      · rw [ite_eq_left hbb]
        have hcl' : hAllBVarClosed (arg :: subsRev) = true := by
          unfold hAllBVarClosed; simp [hbb, hcl]
        have hsubs' : ∀ s ∈ arg :: subsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
            (expandLets st.lets s.toExpr).wscopedB d = true := fun s hs => by
          rcases List.mem_cons.mp hs with rfl | hm; exact harg; exact hsubs s hm
        have htyInst : (expandLets st.lets tySpine.toExpr).instantiateList
            (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 =
            .forallE ((expandLets st.lets p.ty.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
                     ((expandLets st.lets p.body.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 1)
                     p.bmeta := by
          rw [htyEq, expandLets_forallE, Expr.instantiateList.eq_def]
        by_cases hskip : (lic && p.bmeta.pw.isNever) = true
        · rw [ite_eq_left hskip]
          simp only [Bool.and_eq_true] at hskip
          have hrec := ih.iotaCertsSpine d lic p.body (arg :: subsRev) rest st hdLe hinv hlim
            hpBodyOk hpBodyWs hsubs' hrest hcl'
          refine ⟨fun res st' h => ?_, hrec.2⟩
          obtain ⟨hi', hs', hcs⟩ := hrec.1 res st' h
          refine ⟨hi', hs', fun hr => ?_⟩
          have hcs' := hcs hr
          simp only [List.map_cons] at hcs' ⊢
          rw [Expr.instantiateList_cons] at hcs'
          rw [hskip.1] at hcs'
          rw [htyInst, hskip.1]
          exact .skip rfl hskip.2 hcs'
        · rw [ite_eq_right hskip]
          have hinf := ih.inferIO d arg st hdLe hinv hlim harg.1 harg.2
          cases hr1 : nbeInferIO fuel taskCtx d arg st with
          | err st1 =>
            try dsimp only
            obtain ⟨hi1, hs1⟩ := hinf.2 st1 hr1
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
          | ok ta st1 =>
            try dsimp only
            obtain ⟨hi1, hs1, htaOk, htaWs, hinfA⟩ := hinf.1 ta st1 hr1
            have hsubsWf : ∀ s ∈ subsRev, s.Wf := fun s hs => (hsubs s hs).1.1
            have hsubsCl := (hAllBVarClosed_iff hsubsWf).mp hcl
            have hsubsClExp : ∀ y ∈ subsRev.map HExpr.toExpr,
                (expandLets st.lets y).bvarBound = 0 ∧ y.bvarBound = 0 := by
              intro y hy; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
              exact ⟨expandLets_bvarBound_zero hinv.letsInv (hsubs s hs).1.2.1 (hsubsCl s hs), hsubsCl s hs⟩
            by_cases heqi : hEqInstListClosed ta p.ty subsRev 0 = true
            · rw [ite_eq_left heqi]
              have htaEq : ta.toExpr = p.ty.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0 :=
                hEqInstListClosed_sound hsubsCl hpTyOk.1 heqi
              have htaExp : expandLets st.lets ta.toExpr =
                  (expandLets st.lets p.ty.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
                rw [htaEq, expandLets_instantiateList hinv.letsInv hsubsClExp, List.map_map]; rfl
              have hrec := ih.iotaCertsSpine d lic p.body (arg :: subsRev) rest st1 hdLe hi1 (hs1.limEq.trans hlim)
                (hs1.limEq ▸ hs1.letsEq ▸ hpBodyOk) (hs1.letsEq ▸ hpBodyWs)
                (fun s hs => hs1.limEq ▸ hs1.letsEq ▸ hsubs' s hs)
                (fun a ha => hs1.limEq ▸ hs1.letsEq ▸ hrest a ha) hcl'
              refine ⟨fun res st' h => ?_, fun st' h => ?_⟩
              · obtain ⟨hi2, hs2, hcs⟩ := hrec.1 res st' h
                refine ⟨hi2, hs1.trans hs2, fun hr => ?_⟩
                have hcs' := hs1.limEq ▸ hs1.letsEq ▸ hcs hr
                simp only [List.map_cons] at hcs' ⊢
                rw [Expr.instantiateList_cons] at hcs'
                rw [htyInst]
                exact .cert hinfA (by rw [htaExp]; exact .refl) hcs'
              · obtain ⟨hi2, hs2⟩ := hrec.2 st' h
                exact ⟨hi2, hs1.trans hs2⟩
            · rw [ite_eq_right heqi]
              have hsp := NbEWorkerState.instListClosedS_spec (d := 0) hi1 hpTyOk.1
                (fun s hs => ⟨hsubsWf s hs, hsubsCl s hs⟩)
              have hlets1a := st1.instListClosedS_letsEq p.ty subsRev 0
              cases hinst : st1.instListClosedS p.ty subsRev 0 with
              | mk pty st1a =>
                rw [hinst] at hsp hlets1a; dsimp only at hsp hlets1a ⊢
                have hs1a := NbERedStep.ofLetsEq hsp.2.2.2 hlets1a
                have hs01a := hs1.trans hs1a
                have hptyExp : expandLets st.lets pty.toExpr =
                    (expandLets st.lets p.ty.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
                  rw [hsp.2.1, expandLets_instantiateList hinv.letsInv hsubsClExp, List.map_map]; rfl
                have hptyBel : pty.toExpr.letsBelow st.lets.count.toNat := by
                  rw [hsp.2.1]
                  exact instantiateList_letsBelow
                    (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1)
                    (fun y hy => (hsubsClExp y hy).2) 0 hpTyOk.2.1
                have hptyCr : (expandLets st.lets pty.toExpr).constsResolve (envAt st.taskLimit) = true := by
                  rw [hptyExp]
                  exact constsResolve_instantiateList _ _ 0 hpTyOk.2.2
                    (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.2)
                have hptyWs : (expandLets st.lets pty.toExpr).wscopedB d = true := by
                  rw [hptyExp]
                  exact wscopedB_instantiateList 0 hpTyWs
                    (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2)
                have hptyOk : NbEExprOk (envAt st.taskLimit) st.lets pty := ⟨hsp.1, hptyBel, hptyCr⟩
                have hde := ih.defeq d true ta pty st1a hdLe hsp.2.2.1 (hs01a.limEq.trans hlim)
                  (hs01a.limEq ▸ hs01a.letsEq ▸ htaOk) (hs01a.limEq ▸ hs01a.letsEq ▸ hptyOk)
                  (hs01a.letsEq ▸ htaWs) (hs01a.letsEq ▸ hptyWs)
                cases hr2 : nbeDefEq fuel taskCtx d true ta pty st1a with
                | err st2 =>
                  try dsimp only
                  obtain ⟨hi2, hs2⟩ := hde.2 st2 hr2
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs01a.trans hs2⟩⟩
                | ok b2 st2 =>
                  try dsimp only
                  obtain ⟨hi2, hs2, hdeS⟩ := hde.1 b2 st2 hr2
                  cases b2 with
                  | false =>
                    try dsimp only
                    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi2, hs01a.trans hs2, fun hf => nomatch hf⟩,
                           fun _ h => nomatch h⟩
                  | true =>
                    try dsimp only
                    have hs02 := hs01a.trans hs2
                    have hrec := ih.iotaCertsSpine d lic p.body (arg :: subsRev) rest st2 hdLe hi2 (hs02.limEq.trans hlim)
                      (hs02.limEq ▸ hs02.letsEq ▸ hpBodyOk) (hs02.letsEq ▸ hpBodyWs)
                      (fun s hs => hs02.limEq ▸ hs02.letsEq ▸ hsubs' s hs)
                      (fun a ha => hs02.limEq ▸ hs02.letsEq ▸ hrest a ha) hcl'
                    refine ⟨fun res st' h => ?_, fun st' h => ?_⟩
                    · obtain ⟨hi3, hs3, hcs⟩ := hrec.1 res st' h
                      refine ⟨hi3, hs02.trans hs3, fun hr => ?_⟩
                      have hcs' := hs02.limEq ▸ hs02.letsEq ▸ hcs hr
                      have hdeT := hs01a.limEq ▸ hs01a.letsEq ▸ hdeS rfl
                      rw [hptyExp] at hdeT
                      simp only [List.map_cons] at hcs' ⊢
                      rw [Expr.instantiateList_cons] at hcs'
                      rw [htyInst]
                      exact .cert hinfA hdeT hcs'
                    · obtain ⟨hi3, hs3⟩ := hrec.2 st' h
                      exact ⟨hi3, hs02.trans hs3⟩
      · rw [ite_eq_right hbb]
        exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
               fun _ h => nomatch h⟩

/-! ### 6. `nbeStructEtaProjCerts` -/

private theorem nbeStructEtaProjCerts_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (T : Key .anon) (us' : List Level) (targs : List (HExpr .anon)) (b : HExpr .anon)
    (lpsT : List LevelParam) (idxs : List Nat) (st : NbEWorkerState) :
    nbeStructEtaProjCerts (fuel + 1) ctx depth T us' targs b lpsT idxs st =
    match idxs with
    | [] => .ok true st
    | i :: rest =>
      match ctx.findSlot? (projFnName T i) with
      | some (slot, .recInfo cv _ _ _ _) =>
        if natListEqFO cv.levelParams lpsT && hStripPis (targs.length + 1) cv.type then
          let ⟨recTy, st0⟩ := nbeConstTyAt slot cv us' st
          match nbeIotaCertsSpine fuel ctx depth false recTy [] (targs ++ [b]) st0 with
          | .err st1 => .err st1
          | .ok true st1 => nbeStructEtaProjCerts fuel ctx depth T us' targs b lpsT rest st1
          | .ok false st1 => .ok false st1
        else .ok false st
      | _ => .ok false st := rfl

theorem step_nbeStructEtaProjCerts
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d T us' targs b lpsT idxs st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      ((envAt st.taskLimit).find? T).isSome = true →
      (∀ a ∈ targs, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
      NbEExprOk (envAt st.taskLimit) st.lets b →
      (expandLets st.lets b.toExpr).wscopedB d = true →
      (∀ res st', nbeStructEtaProjCerts (fuel + 1) taskCtx d T us' targs b lpsT idxs st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → EtaProjCerts (envAt st.taskLimit) d T us'
          (targs.map (fun a => expandLets st.lets a.toExpr)) (expandLets st.lets b.toExpr) lpsT idxs)) ∧
      (∀ st', nbeStructEtaProjCerts (fuel + 1) taskCtx d T us' targs b lpsT idxs st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d T us' targs b lpsT idxs st hdLe hinv hlim hT htargs hbOk hbWs
  rw [nbeStructEtaProjCerts_succ]
  cases idxs with
  | nil =>
    try dsimp only
    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ => .nil⟩,
           fun _ h => nomatch h⟩
  | cons i rest =>
    try dsimp only
    cases hfs : taskCtx.findSlot? (projFnName T i) with
    | none =>
      try dsimp only
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
             fun _ h => nomatch h⟩
    | some p =>
      try dsimp only
      rcases p with ⟨slot, hci⟩
      cases hci with
      | recInfo cv mI rP rules _ =>
        try dsimp only
        by_cases hcond : (natListEqFO cv.levelParams lpsT && hStripPis (targs.length + 1) cv.type) = true
        · rw [ite_eq_left hcond]
          simp only [Bool.and_eq_true] at hcond
          have hlps : cv.levelParams = lpsT := beq_iff_eq.mp (natListEqFO_eq cv.levelParams lpsT ▸ hcond.1)
          have hsp : (cv.type.toExpr.stripPis (targs.length + 1)).isSome = true := by
            rw [← hStripPis_eq]; exact hcond.2
          have htc' := htc st hlim
          have hcf : taskCtx.find? (projFnName T i) = some (.recInfo cv mI rP rules _) :=
            NbETaskCtx.find?_eq_findSlot? hfs
          have hfe := htc'.agree.projFn_of_isSome i hT
          rw [hcf] at hfe
          have hfe' : (envAt st.taskLimit).find? (projFnName T i) =
              some (HConstInfo.recInfo cv mI rP rules _).toConstInfo := hfe.symm
          have hciWf : (HConstInfo.recInfo cv mI rP rules _).Wf :=
            htc'.agree.find_wf (by rw [hfe']; rfl) hcf
          have hct := nbeConstTyAt_spec htl htc' hinv hfs rfl hfe' hciWf (us := us')
          dsimp only [HConstInfo.toConstantVal] at hct
          cases hr0 : nbeConstTyAt slot cv us' st with
          | mk recTy st0 =>
            rw [hr0] at hct; dsimp only at hct ⊢
            have hs0 := hct.2.2.2.2.2.2
            have hrecTyOk : NbEExprOk (envAt st0.taskLimit) st0.lets recTy :=
              hs0.limEq ▸ hs0.letsEq ▸ NbEExprOk.of_noLet hct.1 hct.2.1 hct.2.2.2.1
            have hrecTyWs : (expandLets st0.lets recTy.toExpr).wscopedB d = true := by
              rw [hs0.letsEq, expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1]
              exact wscopedB_of_fvarBoundDeep_zero d hct.2.2.2.2.1
            have hargs' : ∀ a ∈ targs ++ [b], NbEExprOk (envAt st0.taskLimit) st0.lets a ∧
                (expandLets st0.lets a.toExpr).wscopedB d = true := fun a ha => by
              rcases List.mem_append.mp ha with h1 | h2
              · exact hs0.limEq ▸ hs0.letsEq ▸ htargs a h1
              · simp only [List.mem_singleton] at h2; subst h2
                exact ⟨hs0.limEq ▸ hs0.letsEq ▸ hbOk, hs0.letsEq ▸ hbWs⟩
            have hic := ih.iotaCertsSpine d false recTy [] (targs ++ [b]) st0 hdLe hct.2.2.2.2.2.1
              (hs0.limEq.trans hlim) hrecTyOk hrecTyWs (fun _ h => nomatch h) hargs' rfl
            cases hr1 : nbeIotaCertsSpine fuel taskCtx d false recTy [] (targs ++ [b]) st0 with
            | err st1 =>
              try dsimp only
              obtain ⟨hi1, hs1⟩ := hic.2 st1 hr1
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs0.trans hs1⟩⟩
            | ok oki st1 =>
              try dsimp only
              obtain ⟨hi1, hs1, hcs⟩ := hic.1 oki st1 hr1
              cases oki with
              | false =>
                try dsimp only
                exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs0.trans hs1, fun hf => nomatch hf⟩,
                       fun _ h => nomatch h⟩
              | true =>
                try dsimp only
                have hs01 := hs0.trans hs1
                have hrec := ih.structEtaProjCerts d T us' targs b lpsT rest st1 hdLe hi1
                  (hs01.limEq.trans hlim) (hs01.limEq ▸ hT)
                  (fun a ha => hs01.limEq ▸ hs01.letsEq ▸ htargs a ha)
                  (hs01.limEq ▸ hs01.letsEq ▸ hbOk) (hs01.letsEq ▸ hbWs)
                refine ⟨fun res st' h => ?_, fun st' h => ?_⟩
                · obtain ⟨hi2, hs2, hrest⟩ := hrec.1 res st' h
                  refine ⟨hi2, hs01.trans hs2, fun hr => ?_⟩
                  have hcs' := hs0.limEq ▸ hs0.letsEq ▸ hcs rfl
                  rw [List.map_nil, Expr.instantiateList_nil, expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1,
                      hct.2.2.1, List.map_append, List.map_singleton] at hcs'
                  have hfeRec : (envAt st.taskLimit).find? (projFnName T i) =
                      some (.recInfo cv.toConstantVal mI rP (rules.map HRecRule.toRecRule)) := by
                    have hrl : ∀ rs : List (HRecRule .anon), HRecRule.toList rs = rs.map HRecRule.toRecRule := by
                      intro rs; induction rs with
                      | nil => rfl
                      | cons _ _ ihr => simp only [HRecRule.toList, List.map_cons, ihr]
                    rw [hfe']; simp only [HConstInfo.toConstInfo, hrl]
                  have hsp' : (cv.toConstantVal.type.stripPis
                      ((targs.map (fun a => expandLets st.lets a.toExpr)).length + 1)).isSome = true := by
                    rw [List.length_map]; exact hsp
                  exact .cons hfeRec hlps hsp' hcs' (hs01.limEq ▸ hs01.letsEq ▸ hrest hr)
                · obtain ⟨hi2, hs2⟩ := hrec.2 st' h
                  exact ⟨hi2, hs01.trans hs2⟩
        · rw [ite_eq_right hcond]
          exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
                 fun _ h => nomatch h⟩
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | projInfo _ =>
        try dsimp only
        exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
               fun _ h => nomatch h⟩

/-- Convenience wrapper for `nbeConstTyAtCtx_spec` when `env.find? k = some ci` with `ci.toConstantVal = cv.toConstantVal`. -/
theorem nbeConstTyAtCtx_of_find {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    {k : Key .anon} {ci : ConstantInfo .anon} {cv : HConstantVal .anon} {us : List Level}
    (hfe : (envAt st.taskLimit).find? k = some ci)
    (hntCi : ∀ tbl, ci ≠ .projInfo tbl)
    (hcvEq : ci.toConstantVal = cv.toConstantVal)
    (hcvWf : cv.type.Wf) :
    let r := nbeConstTyAtCtx taskCtx cv us st
    r.val.Wf ∧ hHasNoLetFVar r.val = true ∧
    r.val.toExpr = cv.type.toExpr.instantiateLevelParams cv.levelParams us ∧
    r.val.toExpr.constsResolve (envAt st.taskLimit) = true ∧
    fvarBoundDeep r.val.toExpr = 0 ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbERedStep st r.st := by
  have hname : cv.name = k := by
    have := nbeEnv_find?_name_eq hfe; rw [hcvEq] at this; exact this
  have hmem : ci ∈ (envAt st.taskLimit).consts :=
    List.mem_of_find?_eq_some (by simpa [Env.find?] using hfe)
  have hwfE := htc.envWF _ hmem
  have hcr : cv.type.toExpr.constsResolve (envAt st.taskLimit) = true := by
    have := hwfE.2.2.1; rw [hcvEq] at this; exact this
  have hfv0 : fvarBoundDeep cv.type.toExpr = 0 := by
    have := hwfE.1; rw [hcvEq] at this; exact fvarBoundDeep_of_hasFvar_false _ this
  apply nbeConstTyAtCtx_spec htl htc hinv hcvWf hcr hfv0
  intro slot hci hfs
  rw [hname] at hfs ⊢
  have his : ((envAt st.taskLimit).find? k).isSome = true := by rw [hfe]; rfl
  obtain ⟨hfe2, hciWf⟩ := htc.findSlot_of_isSome hfs his
  rw [hfe] at hfe2; obtain hciEq := Option.some.inj hfe2
  have hnt : hci.isTowerEntry = false := by
    cases hci with
    | projInfo tbl =>
      exact absurd hciEq (hntCi tbl.toProjTable)
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ => rfl
  have hcv2 : hci.toConstantVal.toConstantVal = cv.toConstantVal := by
    rw [hci.toConstInfo_toConstantVal, ← hciEq, hcvEq]
  have hlp : hci.toConstantVal.levelParams = cv.levelParams := congrArg ConstantVal.levelParams hcv2
  have hty : hci.toConstantVal.type.toExpr = cv.type.toExpr := congrArg ConstantVal.type hcv2
  exact ⟨hnt, hfe2 ▸ hfe, hciWf, hlp, hty⟩

/-! ### 7. `nbeStructEtaCertWith` (both main + `_proj`) -/

private theorem nbeStructEtaCertWith_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (a b wtb : HExpr .anon) (st : NbEWorkerState) :
    nbeStructEtaCertWith (fuel + 1) ctx depth a b wtb st =
    match hStructEtaHead ctx a wtb with
    | none => .ok false st
    | some h =>
      match nbeIsEquivLvlList fuel h.us h.us' st with
      | .err st1 => .err st1
      | .ok false st1 => .ok false st1
      | .ok true st1 =>
        let ⟨indTy, st1a⟩ := nbeConstTyAtCtx ctx h.cvT h.us' st1
        match nbeIotaCertsSpine fuel ctx depth false indTy [] h.wArgs st1a with
        | .err st2 => .err st2
        | .ok false st2 => .ok false st2
        | .ok true st2 =>
          let projStep : NbEBoolRes :=
            if hTowerSlotsAll ctx h.T h.caps.etaFields then .ok true st2
            else nbeStructEtaProjCerts fuel ctx depth h.T h.us' h.wArgs b
              h.cvT.levelParams (List.range h.caps.etaFields) st2
          match projStep with
          | .err st3 => .err st3
          | .ok false st3 => .ok false st3
          | .ok true st3 =>
            match nbeDefEqList fuel ctx depth (h.aArgs.take h.caps.etaParams) h.wArgs st3 with
            | .err st4 => .err st4
            | .ok false st4 => .ok false st4
            | .ok true st4 =>
              nbeDefEqList fuel ctx depth (h.aArgs.drop h.caps.etaParams)
                (hEtaProjs ctx h.T h.us' h.wArgs b h.caps.etaFields) st4 := rfl

theorem step_nbeStructEtaCertWith_both
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    (∀ d a b tb wtb st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets a →
      NbEExprOk (envAt st.taskLimit) st.lets b →
      NbEExprOk (envAt st.taskLimit) st.lets wtb →
      (expandLets st.lets a.toExpr).wscopedB d = true →
      (expandLets st.lets b.toExpr).wscopedB d = true →
      (expandLets st.lets wtb.toExpr).wscopedB d = true →
      Infer (envAt st.taskLimit) .io d (expandLets st.lets b.toExpr) tb →
      Red (envAt st.taskLimit) d tb (expandLets st.lets wtb.toExpr) →
      (∀ res st', nbeStructEtaCertWith (fuel + 1) taskCtx d a b wtb st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
      (∀ st', nbeStructEtaCertWith (fuel + 1) taskCtx d a b wtb st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')) ∧
    (∀ d a b wtb T us' cvT caps st st', d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets a →
      NbEExprOk (envAt st.taskLimit) st.lets b →
      NbEExprOk (envAt st.taskLimit) st.lets wtb →
      (expandLets st.lets a.toExpr).wscopedB d = true →
      (expandLets st.lets b.toExpr).wscopedB d = true →
      (expandLets st.lets wtb.toExpr).wscopedB d = true →
      (expandLets st.lets wtb.toExpr).getAppFn = .const T us' →
      (envAt st.taskLimit).find? T = some (.indInfo cvT caps) →
      Ix.Kernel.towerSlotsAll (envAt st.taskLimit) T caps.etaFields = false →
      nbeStructEtaCertWith (fuel + 1) taskCtx d a b wtb st = .ok true st' →
      EtaProjCerts (envAt st.taskLimit) d T us' (expandLets st.lets wtb.toExpr).getAppArgs
        (expandLets st.lets b.toExpr) cvT.levelParams (List.range caps.etaFields)) := by
  have hcore : ∀ d a b wtb st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets a →
      NbEExprOk (envAt st.taskLimit) st.lets b →
      NbEExprOk (envAt st.taskLimit) st.lets wtb →
      (expandLets st.lets a.toExpr).wscopedB d = true →
      (expandLets st.lets b.toExpr).wscopedB d = true →
      (expandLets st.lets wtb.toExpr).wscopedB d = true →
      (∀ res st', nbeStructEtaCertWith (fuel + 1) taskCtx d a b wtb st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true →
          ∃ (cn : Key .anon) (cvc : ConstantVal .anon) (cnP cnF : Nat) (h : HStructEtaHead .anon),
            (expandLets st.lets a.toExpr).getAppFn = .const cn h.us ∧
            (expandLets st.lets a.toExpr).getAppArgs = h.aArgs.map (fun x => expandLets st.lets x.toExpr) ∧
            (envAt st.taskLimit).find? cn = some (.ctorInfo cvc cnP cnF) ∧
            (expandLets st.lets a.toExpr).getAppArgs.length = cnP + cnF ∧
            (expandLets st.lets wtb.toExpr).getAppFn = .const h.T h.us' ∧
            (expandLets st.lets wtb.toExpr).getAppArgs = h.wArgs.map (fun x => expandLets st.lets x.toExpr) ∧
            (envAt st.taskLimit).find? h.T = some (.indInfo h.cvT.toConstantVal h.caps) ∧
            h.caps.eta = true ∧ h.caps.etaCtor = some cn ∧
            reservedBasisNames.contains h.T = false ∧
            reservedBasisNames.contains cn = false ∧
            (expandLets st.lets wtb.toExpr).getAppArgs.length = h.caps.etaParams ∧
            h.us'.length = h.cvT.toConstantVal.levelParams.length ∧
            cvc.levelParams = h.cvT.toConstantVal.levelParams ∧
            (towerSlotsAll (envAt st.taskLimit) h.T h.caps.etaFields ||
              recSlotsAll (envAt st.taskLimit) h.T h.caps.etaFields) = true ∧
            (∀ φ, Level.EvalEqList φ h.us h.us') ∧
            Certs (envAt st.taskLimit) d false
              (h.cvT.toConstantVal.type.instantiateLevelParams h.cvT.toConstantVal.levelParams h.us')
              (expandLets st.lets wtb.toExpr).getAppArgs ∧
            (towerSlotsAll (envAt st.taskLimit) h.T h.caps.etaFields = false →
              EtaProjCerts (envAt st.taskLimit) d h.T h.us' (expandLets st.lets wtb.toExpr).getAppArgs
                (expandLets st.lets b.toExpr) h.cvT.toConstantVal.levelParams (List.range h.caps.etaFields)) ∧
            DefEqList (envAt st.taskLimit) d
              ((expandLets st.lets a.toExpr).getAppArgs.take h.caps.etaParams)
              (expandLets st.lets wtb.toExpr).getAppArgs ∧
            DefEqList (envAt st.taskLimit) d
              ((expandLets st.lets a.toExpr).getAppArgs.drop h.caps.etaParams)
              (etaProjs (envAt st.taskLimit) h.T h.us' (expandLets st.lets wtb.toExpr).getAppArgs
                (expandLets st.lets b.toExpr) h.caps.etaFields))) ∧
      (∀ st', nbeStructEtaCertWith (fuel + 1) taskCtx d a b wtb st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
    intro d a b wtb st hdLe hinv hlim ha hb hw hwsA hwsB hwsW
    rw [nbeStructEtaCertWith_succ]
    cases hsh : hStructEtaHead taskCtx a wtb with
    | none =>
      try dsimp only
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
             fun _ h => nomatch h⟩
    | some hd =>
      try dsimp only
      have htc' := htc st hlim
      obtain ⟨cn, cvc, cnP, cnF, haFn, haArgs, hfc, haLen, hwFn, hwArgs, hfT, hcvTW,
        heta, hec, hresT, hresC, hwLen, husLen, hlpsEq, hslots, haElem, hwElem⟩ :=
        nbeStructEtaHead_sound htc'.agree ha hw hwsA hwsW hsh
      have hT : ((envAt st.taskLimit).find? hd.T).isSome = true := by rw [hfT]; rfl
      have hlvl := nbeIsEquivLvlList_sound (fuel := fuel) (us := hd.us) (vs := hd.us') hinv
      cases hr1 : nbeIsEquivLvlList fuel hd.us hd.us' st with
      | err st1 =>
        try dsimp only
        obtain ⟨hi1, hs1⟩ := hlvl.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
      | ok okL st1 =>
        try dsimp only
        obtain ⟨hi1, hs1, hlvlS⟩ := hlvl.1 okL st1 hr1
        cases okL with
        | false =>
          try dsimp only
          exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun hf => nomatch hf⟩,
                 fun _ h => nomatch h⟩
        | true =>
          try dsimp only
          have hct := nbeConstTyAtCtx_of_find htl (htc st1 (hs1.limEq.trans hlim)) hi1
            (hs1.limEq ▸ hfT) (fun _ h => by cases h) rfl hcvTW (us := hd.us')
          cases hr1a : nbeConstTyAtCtx taskCtx hd.cvT hd.us' st1 with
          | mk indTy st1a =>
            rw [hr1a] at hct; dsimp only at hct ⊢
            have hs1a := hct.2.2.2.2.2.2
            have hs01a := hs1.trans hs1a
            have hindOk : NbEExprOk (envAt st1a.taskLimit) st1a.lets indTy :=
              hs1a.limEq ▸ hs1a.letsEq ▸ NbEExprOk.of_noLet hct.1 hct.2.1 hct.2.2.2.1
            have hindWs : (expandLets st1a.lets indTy.toExpr).wscopedB d = true := by
              rw [hs1a.letsEq, expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1]
              exact wscopedB_of_fvarBoundDeep_zero d hct.2.2.2.2.1
            have hic := ih.iotaCertsSpine d false indTy [] hd.wArgs st1a hdLe hct.2.2.2.2.2.1
              (hs01a.limEq.trans hlim) hindOk hindWs (fun _ h => nomatch h)
              (fun x hx => hs01a.limEq ▸ hs01a.letsEq ▸ hwElem x hx) rfl
            cases hr2 : nbeIotaCertsSpine fuel taskCtx d false indTy [] hd.wArgs st1a with
            | err st2 =>
              try dsimp only
              obtain ⟨hi2, hs2⟩ := hic.2 st2 hr2
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs01a.trans hs2⟩⟩
            | ok oki st2 =>
              try dsimp only
              obtain ⟨hi2, hs2, hcs⟩ := hic.1 oki st2 hr2
              cases oki with
              | false =>
                try dsimp only
                exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi2, hs01a.trans hs2, fun hf => nomatch hf⟩,
                       fun _ h => nomatch h⟩
              | true =>
                try dsimp only
                have hs02 := hs01a.trans hs2
                have hproj :
                    let projStep : NbEBoolRes :=
                      if hTowerSlotsAll taskCtx hd.T hd.caps.etaFields then .ok true st2
                      else nbeStructEtaProjCerts fuel taskCtx d hd.T hd.us' hd.wArgs b
                        hd.cvT.levelParams (List.range hd.caps.etaFields) st2
                    (∀ okP st3, projStep = .ok okP st3 →
                      NbEWorkerInv ctxF envAt lps st3 ∧ NbERedStep st2 st3 ∧
                      (okP = true → towerSlotsAll (envAt st.taskLimit) hd.T hd.caps.etaFields = false →
                        EtaProjCerts (envAt st.taskLimit) d hd.T hd.us'
                          (hd.wArgs.map (fun x => expandLets st.lets x.toExpr))
                          (expandLets st.lets b.toExpr) hd.cvT.levelParams (List.range hd.caps.etaFields))) ∧
                    (∀ st3, projStep = .err st3 → NbEWorkerInv ctxF envAt lps st3 ∧ NbERedStep st2 st3) := by
                  by_cases htw : hTowerSlotsAll taskCtx hd.T hd.caps.etaFields = true
                  · dsimp only; rw [ite_eq_left htw]
                    have htwE : towerSlotsAll (envAt st.taskLimit) hd.T hd.caps.etaFields = true := by
                      rw [← hTowerSlotsAll_eq htc'.agree hT]; exact htw
                    exact ⟨fun okP st3 h => by
                      obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
                      exact ⟨hi2, .refl _, fun _ hf => by rw [htwE] at hf; exact nomatch hf⟩,
                      fun _ h => nomatch h⟩
                  · dsimp only; rw [ite_eq_right htw]
                    have hpc := ih.structEtaProjCerts d hd.T hd.us' hd.wArgs b
                      hd.cvT.levelParams (List.range hd.caps.etaFields) st2 hdLe hi2
                      (hs02.limEq.trans hlim) (hs02.limEq ▸ hT)
                      (fun x hx => hs02.limEq ▸ hs02.letsEq ▸ hwElem x hx)
                      (hs02.limEq ▸ hs02.letsEq ▸ hb) (hs02.letsEq ▸ hwsB)
                    exact ⟨fun okP st3 h => by
                      obtain ⟨hi3, hs3, hsem⟩ := hpc.1 okP st3 h
                      exact ⟨hi3, hs3, fun ht _ => hs02.limEq ▸ hs02.letsEq ▸ hsem ht⟩, hpc.2⟩
                cases hr3 : (if hTowerSlotsAll taskCtx hd.T hd.caps.etaFields = true then NbEBoolRes.ok true st2
                    else nbeStructEtaProjCerts fuel taskCtx d hd.T hd.us' hd.wArgs b
                      hd.cvT.levelParams (List.range hd.caps.etaFields) st2) with
                | err st3 =>
                  try dsimp only
                  obtain ⟨hi3, hs3⟩ := hproj.2 st3 hr3
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
                | ok okP st3 =>
                  try dsimp only
                  obtain ⟨hi3, hs3, hpcS⟩ := hproj.1 okP st3 hr3
                  cases okP with
                  | false =>
                    try dsimp only
                    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi3, hs02.trans hs3, fun hf => nomatch hf⟩,
                           fun _ h => nomatch h⟩
                  | true =>
                    try dsimp only
                    have hs03 := hs02.trans hs3
                    have hde1 := ih.defEqList d (hd.aArgs.take hd.caps.etaParams) hd.wArgs st3 hdLe hi3
                      (hs03.limEq.trans hlim)
                      (fun x hx => hs03.limEq ▸ hs03.letsEq ▸ haElem x (List.mem_of_mem_take hx))
                      (fun x hx => hs03.limEq ▸ hs03.letsEq ▸ hwElem x hx)
                    cases hr4 : nbeDefEqList fuel taskCtx d (hd.aArgs.take hd.caps.etaParams) hd.wArgs st3 with
                    | err st4 =>
                      try dsimp only
                      obtain ⟨hi4, hs4⟩ := hde1.2 st4 hr4
                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi4, hs03.trans hs4⟩⟩
                    | ok ok1 st4 =>
                      try dsimp only
                      obtain ⟨hi4, hs4, hde1S⟩ := hde1.1 ok1 st4 hr4
                      cases ok1 with
                      | false =>
                        try dsimp only
                        exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi4, hs03.trans hs4, fun hf => nomatch hf⟩,
                               fun _ h => nomatch h⟩
                      | true =>
                        try dsimp only
                        have hs04 := hs03.trans hs4
                        obtain ⟨hpOk, hpE⟩ := nbeEtaProjs_spec htc'.agree hT hd.us' hwElem hb hwsB hd.caps.etaFields hslots
                        have hde2 := ih.defEqList d (hd.aArgs.drop hd.caps.etaParams)
                          (hEtaProjs taskCtx hd.T hd.us' hd.wArgs b hd.caps.etaFields) st4 hdLe hi4
                          (hs04.limEq.trans hlim)
                          (fun x hx => hs04.limEq ▸ hs04.letsEq ▸ haElem x (List.mem_of_mem_drop hx))
                          (fun x hx => hs04.limEq ▸ hs04.letsEq ▸ hpOk x hx)
                        refine ⟨fun res st' h => ?_, fun st' h => ?_⟩
                        · obtain ⟨hi5, hs5, hde2S⟩ := hde2.1 res st' h
                          refine ⟨hi5, hs04.trans hs5, fun hr => ?_⟩
                          have hcs' := hs01a.limEq ▸ hs01a.letsEq ▸ hcs rfl
                          rw [List.map_nil, Expr.instantiateList_nil,
                              expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1, hct.2.2.1, ← hwArgs] at hcs'
                          have hde1' := hs03.limEq ▸ hs03.letsEq ▸ hde1S rfl
                          rw [List.map_take, ← haArgs, ← hwArgs] at hde1'
                          have hde2' := hs04.limEq ▸ hs04.letsEq ▸ hde2S hr
                          rw [List.map_drop, ← haArgs, hpE, ← hwArgs] at hde2'
                          exact ⟨cn, cvc, cnP, cnF, hd, haFn, haArgs, hfc, haLen, hwFn, hwArgs, hfT,
                            heta, hec, hresT, hresC, hwLen, husLen, hlpsEq, hslots, hlvlS rfl, hcs',
                            fun htwF => hwArgs.symm ▸ hpcS rfl htwF, hde1', hde2'⟩
                        · obtain ⟨hi5, hs5⟩ := hde2.2 st' h
                          exact ⟨hi5, hs04.trans hs5⟩
  refine ⟨?_, ?_⟩
  · intro d a b tb wtb st hdLe hinv hlim ha hb hw hwsA hwsB hwsW hinfB hredB
    have hc := hcore d a b wtb st hdLe hinv hlim ha hb hw hwsA hwsB hwsW
    refine ⟨fun res st' h => ?_, hc.2⟩
    obtain ⟨hi', hs', hres⟩ := hc.1 res st' h
    refine ⟨hi', hs', fun hr => ?_⟩
    obtain ⟨cn, cvc, cnP, cnF, hd, haFn, _, hfc, haLen, hwFn, _, hfT, heta, hec, hresT, hresC,
      hwLen, husLen, hlpsEq, hslots, hlvlS, hcs, hpc, hde1, hde2⟩ := hres hr
    exact .structEta hinfB hredB haFn hfc haLen hwFn hfT heta hec hresT hresC hwLen husLen
      hlpsEq hslots hlvlS hcs hpc hde1 hde2
  · intro d a b wtb T us' cvT caps st st' hdLe hinv hlim ha hb hw hwsA hwsB hwsW hfn hfT htw h
    have hc := (hcore d a b wtb st hdLe hinv hlim ha hb hw hwsA hwsB hwsW).1 true st' h
    obtain ⟨_, _, _, _, hd, _, _, _, _, hwFn, _, hfT', _, _, _, _, _, _, _, _, _, _, hpc, _, _⟩ := hc.2.2 rfl
    rw [hfn] at hwFn; injection hwFn with hTeq husEq; subst hTeq; subst husEq
    rw [hfT] at hfT'; injection hfT' with hciEq; injection hciEq with hcvEq hcapsEq
    have htw' : towerSlotsAll (envAt st.taskLimit) hd.T hd.caps.etaFields = false := by
      rw [← hcapsEq]; exact htw
    have hres' := hpc htw'
    rw [← hcvEq, ← hcapsEq] at hres'
    exact hres'

/-! ### 8. `nbeStructUnitCert` -/

private theorem nbeStructUnitCert_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (a b : HExpr .anon) (st : NbEWorkerState) :
    nbeStructUnitCert (fuel + 1) ctx depth a b st =
    match nbeInferIO fuel ctx depth a st with
    | .err st1 => .err st1
    | .ok ta st1 =>
      match nbeWhnf fuel ctx depth ta st1 with
      | .err st2 => .err st2
      | .ok wta st2 =>
        match hStructUnitHead ctx wta with
        | none => .ok false st2
        | some h =>
          match nbeInferIO fuel ctx depth b st2 with
          | .err st3 => .err st3
          | .ok tb st3 =>
            match nbeWhnf fuel ctx depth tb st3 with
            | .err st4 => .err st4
            | .ok wtb st4 =>
              match nbeDefEq fuel ctx depth true wta wtb st4 with
              | .err st5 => .err st5
              | .ok false st5 => .ok false st5
              | .ok true st5 =>
                let ⟨indTy, st5a⟩ := nbeConstTyAtCtx ctx h.cvT h.us' st5
                nbeIotaCertsSpine fuel ctx depth false indTy [] h.wArgs st5a := rfl

theorem step_nbeStructUnitCert
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d a b st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets a →
      NbEExprOk (envAt st.taskLimit) st.lets b →
      (expandLets st.lets a.toExpr).wscopedB d = true →
      (expandLets st.lets b.toExpr).wscopedB d = true →
      (∀ res st', nbeStructUnitCert (fuel + 1) taskCtx d a b st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
      (∀ st', nbeStructUnitCert (fuel + 1) taskCtx d a b st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d a b st hdLe hinv hlim ha hb hwsA hwsB
  rw [nbeStructUnitCert_succ]
  have h1 := ih.inferIO d a st hdLe hinv hlim ha hwsA
  cases hr1 : nbeInferIO fuel taskCtx d a st with
  | err st1 =>
    try dsimp only
    obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
  | ok ta st1 =>
    try dsimp only
    obtain ⟨hi1, hs1, htaOk, htaWs, hinfA⟩ := h1.1 ta st1 hr1
    have h2 := ih.whnf d ta st1 hdLe hi1 (hs1.limEq.trans hlim)
      (hs1.limEq ▸ hs1.letsEq ▸ htaOk) (hs1.letsEq ▸ htaWs)
    cases hr2 : nbeWhnf fuel taskCtx d ta st1 with
    | err st2 =>
      try dsimp only
      obtain ⟨hi2, hs2⟩ := h2.2 st2 hr2
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
    | ok wta st2 =>
      try dsimp only
      obtain ⟨hi2, hs2, hwtaOk, hwtaWs, hredA⟩ := h2.1 wta st2 hr2
      have hs02 := hs1.trans hs2
      cases hsu : hStructUnitHead taskCtx wta with
      | none =>
        try dsimp only
        exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi2, hs02, fun hf => nomatch hf⟩,
               fun _ h => nomatch h⟩
      | some hd =>
        try dsimp only
        have htc' := htc st hlim
        obtain ⟨T, caps, hwFn, hwArgs, hfT, hcvTW, hu, hresT, hwLen, husLen, hwElem⟩ :=
          nbeStructUnitHead_sound htc'.agree (hs1.limEq ▸ hs1.letsEq ▸ hwtaOk) (hs1.letsEq ▸ hwtaWs) hsu
        have h3 := ih.inferIO d b st2 hdLe hi2 (hs02.limEq.trans hlim)
          (hs02.limEq ▸ hs02.letsEq ▸ hb) (hs02.letsEq ▸ hwsB)
        cases hr3 : nbeInferIO fuel taskCtx d b st2 with
        | err st3 =>
          try dsimp only
          obtain ⟨hi3, hs3⟩ := h3.2 st3 hr3
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
        | ok tb st3 =>
          try dsimp only
          obtain ⟨hi3, hs3, htbOk, htbWs, hinfB⟩ := h3.1 tb st3 hr3
          have hs03 := hs02.trans hs3
          have h4 := ih.whnf d tb st3 hdLe hi3 (hs03.limEq.trans hlim)
            (hs3.limEq ▸ hs3.letsEq ▸ htbOk) (hs3.letsEq ▸ htbWs)
          cases hr4 : nbeWhnf fuel taskCtx d tb st3 with
          | err st4 =>
            try dsimp only
            obtain ⟨hi4, hs4⟩ := h4.2 st4 hr4
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi4, hs03.trans hs4⟩⟩
          | ok wtb st4 =>
            try dsimp only
            obtain ⟨hi4, hs4, hwtbOk, hwtbWs, hredB⟩ := h4.1 wtb st4 hr4
            have hs04 := hs03.trans hs4
            have h5 := ih.defeq d true wta wtb st4 hdLe hi4 (hs04.limEq.trans hlim)
              (hs04.limEq ▸ hs04.letsEq ▸ hs1.limEq ▸ hs1.letsEq ▸ hwtaOk)
              (hs4.limEq ▸ hs4.letsEq ▸ hwtbOk)
              (hs04.letsEq ▸ hs1.letsEq ▸ hwtaWs) (hs4.letsEq ▸ hwtbWs)
            cases hr5 : nbeDefEq fuel taskCtx d true wta wtb st4 with
            | err st5 =>
              try dsimp only
              obtain ⟨hi5, hs5⟩ := h5.2 st5 hr5
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi5, hs04.trans hs5⟩⟩
            | ok okd st5 =>
              try dsimp only
              obtain ⟨hi5, hs5, hdeS⟩ := h5.1 okd st5 hr5
              cases okd with
              | false =>
                try dsimp only
                exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi5, hs04.trans hs5, fun hf => nomatch hf⟩,
                       fun _ h => nomatch h⟩
              | true =>
                try dsimp only
                have hs05 := hs04.trans hs5
                have hct := nbeConstTyAtCtx_of_find htl (htc st5 (hs05.limEq.trans hlim)) hi5
                  (hs05.limEq ▸ hfT) (fun _ h => by cases h) rfl hcvTW (us := hd.us')
                cases hr5a : nbeConstTyAtCtx taskCtx hd.cvT hd.us' st5 with
                | mk indTy st5a =>
                  rw [hr5a] at hct; dsimp only at hct ⊢
                  have hs5a := hct.2.2.2.2.2.2
                  have hs05a := hs05.trans hs5a
                  have hindOk : NbEExprOk (envAt st5a.taskLimit) st5a.lets indTy :=
                    hs5a.limEq ▸ hs5a.letsEq ▸ NbEExprOk.of_noLet hct.1 hct.2.1 hct.2.2.2.1
                  have hindWs : (expandLets st5a.lets indTy.toExpr).wscopedB d = true := by
                    rw [hs5a.letsEq, expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1]
                    exact wscopedB_of_fvarBoundDeep_zero d hct.2.2.2.2.1
                  have h6 := ih.iotaCertsSpine d false indTy [] hd.wArgs st5a hdLe hct.2.2.2.2.2.1
                    (hs05a.limEq.trans hlim) hindOk hindWs (fun _ h => nomatch h)
                    (fun x hx => hs05a.limEq ▸ hs05a.letsEq ▸ hwElem x hx) rfl
                  refine ⟨fun res st' h => ?_, fun st' h => ?_⟩
                  · obtain ⟨hi6, hs6, hcs⟩ := h6.1 res st' h
                    refine ⟨hi6, hs05a.trans hs6, fun hr => ?_⟩
                    have hcs' := hs05a.limEq ▸ hs05a.letsEq ▸ hcs hr
                    rw [List.map_nil, Expr.instantiateList_nil,
                        expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1, hct.2.2.1, ← hwArgs] at hcs'
                    exact .structUnit hinfA (hs1.limEq ▸ hs1.letsEq ▸ hredA) hwFn hfT hu hresT hwLen husLen
                      (hs02.limEq ▸ hs02.letsEq ▸ hinfB) (hs03.limEq ▸ hs03.letsEq ▸ hredB)
                      (hs04.limEq ▸ hs04.letsEq ▸ hdeS rfl) hcs'
                  · obtain ⟨hi6, hs6⟩ := h6.2 st' h
                    exact ⟨hi6, hs05a.trans hs6⟩

/-! ### 9. `nbeProofIrrel` -/

private theorem nbeProofIrrel_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (a b : HExpr .anon) (st : NbEWorkerState) :
    nbeProofIrrel (fuel + 1) ctx depth a b st =
    if hHasNoLetFVar a && hHasNoLetFVar b && proofFastIsYesFO (hProofFastPair ctx a b) then .ok true st
    else if !ctx.hasPUnit && (hIsNeverProofFast ctx a || hIsNeverProofFast ctx b) then .ok false st
    else
      match nbeInferIO fuel ctx depth a st with
      | .err st1 => .err st1
      | .ok ta st1 =>
        match nbeWhnf fuel ctx depth ta st1 with
        | .err st2 => .err st2
        | .ok wta st2 =>
          if hIsUnitLikeTy ctx wta then
            match nbeInferIO fuel ctx depth b st2 with
            | .err st3 => .err st3
            | .ok tb st3 =>
              match nbeWhnf fuel ctx depth tb st3 with
              | .err st4 => .err st4
              | .ok wtb st4 => .ok (hIsUnitLikeTy ctx wtb) st4
          else if hIsNeverProofFast ctx a || hIsNeverProofFast ctx b then .ok false st2
          else
            let maybePropA : Bool :=
              match hTypeSortPW ctx ta with
              | some pw => pwIsPropFO pw
              | none => true
            if !maybePropA then .ok false st2
            else
              match nbeInferIO fuel ctx depth ta st2 with
              | .err st3 => .err st3
              | .ok tta st3 =>
                match nbeWhnf fuel ctx depth tta st3 with
                | .err st4 => .err st4
                | .ok wa st4 =>
                  match hExprAsSort? wa with
                  | none => .ok false st4
                  | some uT =>
                    if Level.isAlwaysZero uT then
                      match nbeInferIO fuel ctx depth b st4 with
                      | .err st5 => .err st5
                      | .ok tb st5 =>
                        let maybePropB : Bool :=
                          match hTypeSortPW ctx tb with
                          | some pw => pwIsPropFO pw
                          | none => true
                        if !maybePropB then .ok false st5
                        else
                          match nbeInferIO fuel ctx depth tb st5 with
                          | .err st6 => .err st6
                          | .ok ttb st6 =>
                            match nbeWhnf fuel ctx depth ttb st6 with
                            | .err st7 => .err st7
                            | .ok wb st7 =>
                              match hExprAsSort? wb with
                              | none => .ok false st7
                              | some vT => .ok (Level.isAlwaysZero vT) st7
                    else .ok false st4 := rfl

theorem step_nbeProofIrrel
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d a b st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets a →
      NbEExprOk (envAt st.taskLimit) st.lets b →
      (expandLets st.lets a.toExpr).wscopedB d = true →
      (expandLets st.lets b.toExpr).wscopedB d = true →
      (∀ res st', nbeProofIrrel (fuel + 1) taskCtx d a b st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
      (∀ st', nbeProofIrrel (fuel + 1) taskCtx d a b st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d a b st hdLe hinv hlim ha hb hwsA hwsB
  rw [nbeProofIrrel_succ]
  by_cases hpf : (hHasNoLetFVar a && hHasNoLetFVar b && proofFastIsYesFO (hProofFastPair taskCtx a b)) = true
  · rw [ite_eq_left hpf]
    simp only [Bool.and_eq_true] at hpf
    have htc' := htc st hlim
    have hexpA := expandLets_of_hHasNoLetFVar st.lets ha.1 hpf.1.1
    have hexpB := expandLets_of_hHasNoLetFVar st.lets hb.1 hpf.1.2
    have hpy : hProofFastPair taskCtx a b = .yes := by
      cases hp : hProofFastPair taskCtx a b <;> simp [hp, proofFastIsYesFO] at hpf ⊢
    obtain ⟨hpa, hpb⟩ := hProofFastPair_yes htc'.agree htc'.envWF (hexpA ▸ ha.2.2) (hexpB ▸ hb.2.2) hpy
    exact ⟨fun res st' h => by
      obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
      exact ⟨hinv, .refl _, fun _ => by rw [hexpA, hexpB]; exact .proofFast hpa hpb⟩,
      fun _ h => nomatch h⟩
  · rw [ite_eq_right hpf]
    by_cases hnp : (!taskCtx.hasPUnit && (hIsNeverProofFast taskCtx a || hIsNeverProofFast taskCtx b)) = true
    · rw [ite_eq_left hnp]
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
             fun _ h => nomatch h⟩
    · rw [ite_eq_right hnp]
      have h1 := ih.inferIO d a st hdLe hinv hlim ha hwsA
      cases hr1 : nbeInferIO fuel taskCtx d a st with
      | err st1 =>
        try dsimp only
        obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
      | ok ta st1 =>
        try dsimp only
        obtain ⟨hi1, hs1, htaOk, htaWs, hinfA⟩ := h1.1 ta st1 hr1
        have h2 := ih.whnf d ta st1 hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ htaOk) (hs1.letsEq ▸ htaWs)
        cases hr2 : nbeWhnf fuel taskCtx d ta st1 with
        | err st2 =>
          try dsimp only
          obtain ⟨hi2, hs2⟩ := h2.2 st2 hr2
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
        | ok wta st2 =>
          try dsimp only
          obtain ⟨hi2, hs2, hwtaOk, hwtaWs, hredA⟩ := h2.1 wta st2 hr2
          have hs02 := hs1.trans hs2
          by_cases huA : hIsUnitLikeTy taskCtx wta = true
          · rw [ite_eq_left huA]
            have htc' := htc st hlim
            have huAE := nbeIsUnitLikeTy_sound (lts := st.lets) htc'.agree hwtaOk.1 huA
            have h3 := ih.inferIO d b st2 hdLe hi2 (hs02.limEq.trans hlim)
              (hs02.limEq ▸ hs02.letsEq ▸ hb) (hs02.letsEq ▸ hwsB)
            cases hr3 : nbeInferIO fuel taskCtx d b st2 with
            | err st3 =>
              try dsimp only
              obtain ⟨hi3, hs3⟩ := h3.2 st3 hr3
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
            | ok tb st3 =>
              try dsimp only
              obtain ⟨hi3, hs3, htbOk, htbWs, hinfB⟩ := h3.1 tb st3 hr3
              have hs03 := hs02.trans hs3
              have h4 := ih.whnf d tb st3 hdLe hi3 (hs03.limEq.trans hlim)
                (hs3.limEq ▸ hs3.letsEq ▸ htbOk) (hs3.letsEq ▸ htbWs)
              cases hr4 : nbeWhnf fuel taskCtx d tb st3 with
              | err st4 =>
                try dsimp only
                obtain ⟨hi4, hs4⟩ := h4.2 st4 hr4
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi4, hs03.trans hs4⟩⟩
              | ok wtb st4 =>
                try dsimp only
                obtain ⟨hi4, hs4, hwtbOk, _, hredB⟩ := h4.1 wtb st4 hr4
                exact ⟨fun res st' h => by
                  obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
                  exact ⟨hi4, hs03.trans hs4, fun hr =>
                    .unitLike hinfA (hs1.limEq ▸ hs1.letsEq ▸ hredA) huAE
                      (hs02.limEq ▸ hs02.letsEq ▸ hinfB) (hs03.limEq ▸ hs03.letsEq ▸ hredB)
                      (nbeIsUnitLikeTy_sound (lts := st.lets) htc'.agree hwtbOk.1 hr)⟩,
                  fun _ h => nomatch h⟩
          · rw [ite_eq_right huA]
            by_cases hnp2 : (hIsNeverProofFast taskCtx a || hIsNeverProofFast taskCtx b) = true
            · rw [ite_eq_left hnp2]
              exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi2, hs02, fun hf => nomatch hf⟩,
                     fun _ h => nomatch h⟩
            · rw [ite_eq_right hnp2]
              by_cases hmpA : (!(match hTypeSortPW taskCtx ta with | some pw => pwIsPropFO pw | none => true)) = true
              · rw [ite_eq_left hmpA]
                exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi2, hs02, fun hf => nomatch hf⟩,
                       fun _ h => nomatch h⟩
              · rw [ite_eq_right hmpA]
                have h3 := ih.inferIO d ta st2 hdLe hi2 (hs02.limEq.trans hlim)
                  (hs02.limEq ▸ hs02.letsEq ▸ htaOk) (hs02.letsEq ▸ htaWs)
                cases hr3 : nbeInferIO fuel taskCtx d ta st2 with
                | err st3 =>
                  try dsimp only
                  obtain ⟨hi3, hs3⟩ := h3.2 st3 hr3
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
                | ok tta st3 =>
                  try dsimp only
                  obtain ⟨hi3, hs3, httaOk, httaWs, hinfTA⟩ := h3.1 tta st3 hr3
                  have hs03 := hs02.trans hs3
                  have h4 := ih.whnf d tta st3 hdLe hi3 (hs03.limEq.trans hlim)
                    (hs3.limEq ▸ hs3.letsEq ▸ httaOk) (hs3.letsEq ▸ httaWs)
                  cases hr4 : nbeWhnf fuel taskCtx d tta st3 with
                  | err st4 =>
                    try dsimp only
                    obtain ⟨hi4, hs4⟩ := h4.2 st4 hr4
                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi4, hs03.trans hs4⟩⟩
                  | ok wa st4 =>
                    try dsimp only
                    obtain ⟨hi4, hs4, _, _, hredTA⟩ := h4.1 wa st4 hr4
                    have hs04 := hs03.trans hs4
                    cases hsu : hExprAsSort? wa with
                    | none =>
                      try dsimp only
                      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi4, hs04, fun hf => nomatch hf⟩,
                             fun _ h => nomatch h⟩
                    | some uT =>
                      try dsimp only
                      have hwaEq := nbeExprAsSort?_eq_some hsu
                      by_cases hu0 : Level.isAlwaysZero uT = true
                      · rw [ite_eq_left hu0]
                        have huSem : ∀ φ, Level.eval φ uT = 0 := Level.isAlwaysZero_sound hu0
                        have h5 := ih.inferIO d b st4 hdLe hi4 (hs04.limEq.trans hlim)
                          (hs04.limEq ▸ hs04.letsEq ▸ hb) (hs04.letsEq ▸ hwsB)
                        cases hr5 : nbeInferIO fuel taskCtx d b st4 with
                        | err st5 =>
                          try dsimp only
                          obtain ⟨hi5, hs5⟩ := h5.2 st5 hr5
                          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi5, hs04.trans hs5⟩⟩
                        | ok tb st5 =>
                          try dsimp only
                          obtain ⟨hi5, hs5, htbOk, htbWs, hinfB⟩ := h5.1 tb st5 hr5
                          have hs05 := hs04.trans hs5
                          by_cases hmpB : (!(match hTypeSortPW taskCtx tb with | some pw => pwIsPropFO pw | none => true)) = true
                          · rw [ite_eq_left hmpB]
                            exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi5, hs05, fun hf => nomatch hf⟩,
                                   fun _ h => nomatch h⟩
                          · rw [ite_eq_right hmpB]
                            have h6 := ih.inferIO d tb st5 hdLe hi5 (hs05.limEq.trans hlim)
                              (hs5.limEq ▸ hs5.letsEq ▸ htbOk) (hs5.letsEq ▸ htbWs)
                            cases hr6 : nbeInferIO fuel taskCtx d tb st5 with
                            | err st6 =>
                              try dsimp only
                              obtain ⟨hi6, hs6⟩ := h6.2 st6 hr6
                              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi6, hs05.trans hs6⟩⟩
                            | ok ttb st6 =>
                              try dsimp only
                              obtain ⟨hi6, hs6, httbOk, httbWs, hinfTB⟩ := h6.1 ttb st6 hr6
                              have hs06 := hs05.trans hs6
                              have h7 := ih.whnf d ttb st6 hdLe hi6 (hs06.limEq.trans hlim)
                                (hs6.limEq ▸ hs6.letsEq ▸ httbOk) (hs6.letsEq ▸ httbWs)
                              cases hr7 : nbeWhnf fuel taskCtx d ttb st6 with
                              | err st7 =>
                                try dsimp only
                                obtain ⟨hi7, hs7⟩ := h7.2 st7 hr7
                                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi7, hs06.trans hs7⟩⟩
                              | ok wb st7 =>
                                try dsimp only
                                obtain ⟨hi7, hs7, _, _, hredTB⟩ := h7.1 wb st7 hr7
                                cases hsv : hExprAsSort? wb with
                                | none =>
                                  try dsimp only
                                  exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi7, hs06.trans hs7, fun hf => nomatch hf⟩,
                                         fun _ h => nomatch h⟩
                                | some vT =>
                                  try dsimp only
                                  have hwbEq := nbeExprAsSort?_eq_some hsv
                                  exact ⟨fun res st' h => by
                                    obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
                                    refine ⟨hi7, hs06.trans hs7, fun hr => ?_⟩
                                    have hredTA' := hs03.limEq ▸ hs03.letsEq ▸ hredTA
                                    rw [hwaEq, expandLets_sort] at hredTA'
                                    have hredTB' := hs06.limEq ▸ hs06.letsEq ▸ hredTB
                                    rw [hwbEq, expandLets_sort] at hredTB'
                                    exact .proofIrrel hinfA (hs02.limEq ▸ hs02.letsEq ▸ hinfTA) hredTA' huSem
                                      (hs04.limEq ▸ hs04.letsEq ▸ hinfB) (hs05.limEq ▸ hs05.letsEq ▸ hinfTB)
                                      hredTB' (Level.isAlwaysZero_sound hr),
                                    fun _ h => nomatch h⟩
                      · rw [ite_eq_right hu0]
                        exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi4, hs04, fun hf => nomatch hf⟩,
                               fun _ h => nomatch h⟩

/-! ### 10. `nbePropIrrel` -/

private theorem nbePropIrrel_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (a b : HExpr .anon) (st : NbEWorkerState) :
    nbePropIrrel (fuel + 1) ctx depth a b st =
    if hIsNeverProofFast ctx a || hIsNeverProofFast ctx b then .ok false st
    else
      match nbeInferIO fuel ctx depth a st with
      | .err st1 => .err st1
      | .ok ta st1 =>
        let maybePropA : Bool :=
          match hTypeSortPW ctx ta with
          | some pw => pwIsPropFO pw
          | none => true
        if !maybePropA then .ok false st1
        else
          match nbeInferIO fuel ctx depth ta st1 with
          | .err st2 => .err st2
          | .ok tta st2 =>
            match nbeWhnf fuel ctx depth tta st2 with
            | .err st3 => .err st3
            | .ok wa st3 =>
              match hExprAsSort? wa with
              | none => .ok false st3
              | some uT =>
                if Level.isAlwaysZero uT then
                  match nbeInferIO fuel ctx depth b st3 with
                  | .err st4 => .err st4
                  | .ok tb st4 =>
                    let maybePropB : Bool :=
                      match hTypeSortPW ctx tb with
                      | some pw => pwIsPropFO pw
                      | none => true
                    if !maybePropB then .ok false st4
                    else
                      match nbeInferIO fuel ctx depth tb st4 with
                      | .err st5 => .err st5
                      | .ok ttb st5 =>
                        match nbeWhnf fuel ctx depth ttb st5 with
                        | .err st6 => .err st6
                        | .ok wb st6 =>
                          match hExprAsSort? wb with
                          | none => .ok false st6
                          | some vT => .ok (Level.isAlwaysZero vT) st6
                else .ok false st3 := rfl

theorem step_nbePropIrrel
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d a b st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets a →
      NbEExprOk (envAt st.taskLimit) st.lets b →
      (expandLets st.lets a.toExpr).wscopedB d = true →
      (expandLets st.lets b.toExpr).wscopedB d = true →
      (∀ res st', nbePropIrrel (fuel + 1) taskCtx d a b st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
      (∀ st', nbePropIrrel (fuel + 1) taskCtx d a b st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d a b st hdLe hinv hlim ha hb hwsA hwsB
  rw [nbePropIrrel_succ]
  by_cases hnp : (hIsNeverProofFast taskCtx a || hIsNeverProofFast taskCtx b) = true
  · rw [ite_eq_left hnp]
    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
           fun _ h => nomatch h⟩
  · rw [ite_eq_right hnp]
    have h1 := ih.inferIO d a st hdLe hinv hlim ha hwsA
    cases hr1 : nbeInferIO fuel taskCtx d a st with
    | err st1 =>
      try dsimp only
      obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok ta st1 =>
      try dsimp only
      obtain ⟨hi1, hs1, htaOk, htaWs, hinfA⟩ := h1.1 ta st1 hr1
      by_cases hmpA : (!(match hTypeSortPW taskCtx ta with | some pw => pwIsPropFO pw | none => true)) = true
      · rw [ite_eq_left hmpA]
        exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun hf => nomatch hf⟩,
               fun _ h => nomatch h⟩
      · rw [ite_eq_right hmpA]
        have h2 := ih.inferIO d ta st1 hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ htaOk) (hs1.letsEq ▸ htaWs)
        cases hr2 : nbeInferIO fuel taskCtx d ta st1 with
        | err st2 =>
          try dsimp only
          obtain ⟨hi2, hs2⟩ := h2.2 st2 hr2
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
        | ok tta st2 =>
          try dsimp only
          obtain ⟨hi2, hs2, httaOk, httaWs, hinfTA⟩ := h2.1 tta st2 hr2
          have hs02 := hs1.trans hs2
          have h3 := ih.whnf d tta st2 hdLe hi2 (hs02.limEq.trans hlim)
            (hs2.limEq ▸ hs2.letsEq ▸ httaOk) (hs2.letsEq ▸ httaWs)
          cases hr3 : nbeWhnf fuel taskCtx d tta st2 with
          | err st3 =>
            try dsimp only
            obtain ⟨hi3, hs3⟩ := h3.2 st3 hr3
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
          | ok wa st3 =>
            try dsimp only
            obtain ⟨hi3, hs3, _, _, hredTA⟩ := h3.1 wa st3 hr3
            have hs03 := hs02.trans hs3
            cases hsu : hExprAsSort? wa with
            | none =>
              try dsimp only
              exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi3, hs03, fun hf => nomatch hf⟩,
                     fun _ h => nomatch h⟩
            | some uT =>
              try dsimp only
              have hwaEq := nbeExprAsSort?_eq_some hsu
              by_cases hu0 : Level.isAlwaysZero uT = true
              · rw [ite_eq_left hu0]
                have huSem : ∀ φ, Level.eval φ uT = 0 := Level.isAlwaysZero_sound hu0
                have h4 := ih.inferIO d b st3 hdLe hi3 (hs03.limEq.trans hlim)
                  (hs03.limEq ▸ hs03.letsEq ▸ hb) (hs03.letsEq ▸ hwsB)
                cases hr4 : nbeInferIO fuel taskCtx d b st3 with
                | err st4 =>
                  try dsimp only
                  obtain ⟨hi4, hs4⟩ := h4.2 st4 hr4
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi4, hs03.trans hs4⟩⟩
                | ok tb st4 =>
                  try dsimp only
                  obtain ⟨hi4, hs4, htbOk, htbWs, hinfB⟩ := h4.1 tb st4 hr4
                  have hs04 := hs03.trans hs4
                  by_cases hmpB : (!(match hTypeSortPW taskCtx tb with | some pw => pwIsPropFO pw | none => true)) = true
                  · rw [ite_eq_left hmpB]
                    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi4, hs04, fun hf => nomatch hf⟩,
                           fun _ h => nomatch h⟩
                  · rw [ite_eq_right hmpB]
                    have h5 := ih.inferIO d tb st4 hdLe hi4 (hs04.limEq.trans hlim)
                      (hs4.limEq ▸ hs4.letsEq ▸ htbOk) (hs4.letsEq ▸ htbWs)
                    cases hr5 : nbeInferIO fuel taskCtx d tb st4 with
                    | err st5 =>
                      try dsimp only
                      obtain ⟨hi5, hs5⟩ := h5.2 st5 hr5
                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi5, hs04.trans hs5⟩⟩
                    | ok ttb st5 =>
                      try dsimp only
                      obtain ⟨hi5, hs5, httbOk, httbWs, hinfTB⟩ := h5.1 ttb st5 hr5
                      have hs05 := hs04.trans hs5
                      have h6 := ih.whnf d ttb st5 hdLe hi5 (hs05.limEq.trans hlim)
                        (hs5.limEq ▸ hs5.letsEq ▸ httbOk) (hs5.letsEq ▸ httbWs)
                      cases hr6 : nbeWhnf fuel taskCtx d ttb st5 with
                      | err st6 =>
                        try dsimp only
                        obtain ⟨hi6, hs6⟩ := h6.2 st6 hr6
                        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi6, hs05.trans hs6⟩⟩
                      | ok wb st6 =>
                        try dsimp only
                        obtain ⟨hi6, hs6, _, _, hredTB⟩ := h6.1 wb st6 hr6
                        cases hsv : hExprAsSort? wb with
                        | none =>
                          try dsimp only
                          exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi6, hs05.trans hs6, fun hf => nomatch hf⟩,
                                 fun _ h => nomatch h⟩
                        | some vT =>
                          try dsimp only
                          have hwbEq := nbeExprAsSort?_eq_some hsv
                          exact ⟨fun res st' h => by
                            obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
                            refine ⟨hi6, hs05.trans hs6, fun hr => ?_⟩
                            have hredTA' := hs02.limEq ▸ hs02.letsEq ▸ hredTA
                            rw [hwaEq, expandLets_sort] at hredTA'
                            have hredTB' := hs05.limEq ▸ hs05.letsEq ▸ hredTB
                            rw [hwbEq, expandLets_sort] at hredTB'
                            exact .proofIrrel hinfA (hs1.limEq ▸ hs1.letsEq ▸ hinfTA) hredTA' huSem
                              (hs03.limEq ▸ hs03.letsEq ▸ hinfB) (hs04.limEq ▸ hs04.letsEq ▸ hinfTB)
                              hredTB' (Level.isAlwaysZero_sound hr),
                            fun _ h => nomatch h⟩
              · rw [ite_eq_right hu0]
                exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi3, hs03, fun hf => nomatch hf⟩,
                       fun _ h => nomatch h⟩

/-! ### 11. `nbeStuckIrrel` -/

private theorem nbeStuckIrrel_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (a b : HExpr .anon) (st : NbEWorkerState) :
    nbeStuckIrrel (fuel + 1) ctx depth a b st =
    let tryEtaL : NbEBoolRes :=
      if hEtaCtorShape ctx a then
        match nbeInferIO fuel ctx depth b st with
        | .err st1 => .err st1
        | .ok tb st1 =>
          match nbeWhnf fuel ctx depth tb st1 with
          | .err st2 => .err st2
          | .ok wtb st2 => nbeStructEtaCertWith fuel ctx depth a b wtb st2
      else .ok false st
    match tryEtaL with
    | .err st1 => .err st1
    | .ok true st1 => .ok true st1
    | .ok false st1 =>
      let tryEtaR : NbEBoolRes :=
        if hEtaCtorShape ctx b then
          match nbeInferIO fuel ctx depth a st1 with
          | .err st2 => .err st2
          | .ok ta st2 =>
            match nbeWhnf fuel ctx depth ta st2 with
            | .err st3 => .err st3
            | .ok wta st3 => nbeStructEtaCertWith fuel ctx depth b a wta st3
        else .ok false st1
      match tryEtaR with
      | .err st2 => .err st2
      | .ok true st2 => .ok true st2
      | .ok false st2 =>
        match nbeStructUnitCert fuel ctx depth a b st2 with
        | .err st3 => .err st3
        | .ok true st3 => .ok true st3
        | .ok false st3 => nbeProofIrrel fuel ctx depth a b st3 := rfl

theorem step_nbeStuckIrrel
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d a b st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets a →
      NbEExprOk (envAt st.taskLimit) st.lets b →
      (expandLets st.lets a.toExpr).wscopedB d = true →
      (expandLets st.lets b.toExpr).wscopedB d = true →
      (∀ res st', nbeStuckIrrel (fuel + 1) taskCtx d a b st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
      (∀ st', nbeStuckIrrel (fuel + 1) taskCtx d a b st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d a b st hdLe hinv hlim ha hb hwsA hwsB
  have htryL : ∀ (x y : HExpr .anon) (st0 : NbEWorkerState),
      NbEWorkerInv ctxF envAt lps st0 → st0.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st0.taskLimit) st0.lets x → NbEExprOk (envAt st0.taskLimit) st0.lets y →
      (expandLets st0.lets x.toExpr).wscopedB d = true → (expandLets st0.lets y.toExpr).wscopedB d = true →
      let r : NbEBoolRes :=
        if hEtaCtorShape taskCtx x then
          match nbeInferIO fuel taskCtx d y st0 with
          | .err st1 => .err st1
          | .ok ty st1 =>
            match nbeWhnf fuel taskCtx d ty st1 with
            | .err st2 => .err st2
            | .ok wty st2 => nbeStructEtaCertWith fuel taskCtx d x y wty st2
        else .ok false st0
      (∀ res st', r = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st0 st' ∧
        (res = true → DefEq (envAt st0.taskLimit) d (expandLets st0.lets x.toExpr) (expandLets st0.lets y.toExpr))) ∧
      (∀ st', r = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st0 st') := by
    intro x y st0 hi0 hlim0 hx hy hwx hwy
    dsimp only
    by_cases hsh : hEtaCtorShape taskCtx x = true
    · rw [ite_eq_left hsh]
      have h1 := ih.inferIO d y st0 hdLe hi0 hlim0 hy hwy
      cases hr1 : nbeInferIO fuel taskCtx d y st0 with
      | err st1 =>
        try dsimp only
        obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
      | ok ty st1 =>
        try dsimp only
        obtain ⟨hi1, hs1, htyOk, htyWs, hinfY⟩ := h1.1 ty st1 hr1
        have h2 := ih.whnf d ty st1 hdLe hi1 (hs1.limEq.trans hlim0)
          (hs1.limEq ▸ hs1.letsEq ▸ htyOk) (hs1.letsEq ▸ htyWs)
        cases hr2 : nbeWhnf fuel taskCtx d ty st1 with
        | err st2 =>
          try dsimp only
          obtain ⟨hi2, hs2⟩ := h2.2 st2 hr2
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
        | ok wty st2 =>
          try dsimp only
          obtain ⟨hi2, hs2, hwtyOk, hwtyWs, hredY⟩ := h2.1 wty st2 hr2
          have hs02 := hs1.trans hs2
          have h3 := ih.structEtaCertWith d x y (expandLets st0.lets ty.toExpr) wty st2 hdLe hi2
            (hs02.limEq.trans hlim0)
            (hs02.limEq ▸ hs02.letsEq ▸ hx) (hs02.limEq ▸ hs02.letsEq ▸ hy)
            (hs2.limEq ▸ hs2.letsEq ▸ hwtyOk)
            (hs02.letsEq ▸ hwx) (hs02.letsEq ▸ hwy) (hs2.letsEq ▸ hwtyWs)
            (hs02.limEq ▸ hs02.letsEq ▸ hinfY) (by rw [hs2.limEq, hs2.letsEq, ← hs1.letsEq]; exact hredY)
          exact ⟨fun res st' h => by
            obtain ⟨hi3, hs3, hde⟩ := h3.1 res st' h
            exact ⟨hi3, hs02.trans hs3, fun hr => hs02.limEq ▸ hs02.letsEq ▸ hde hr⟩,
            fun st' h => by obtain ⟨hi3, hs3⟩ := h3.2 st' h; exact ⟨hi3, hs02.trans hs3⟩⟩
    · rw [ite_eq_right hsh]
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi0, .refl _, fun hf => nomatch hf⟩,
             fun _ h => nomatch h⟩
  rw [nbeStuckIrrel_succ]; dsimp only
  have hl := htryL a b st hinv hlim ha hb hwsA hwsB
  cases hr1 : (if hEtaCtorShape taskCtx a = true then
      match nbeInferIO fuel taskCtx d b st with
      | NbEExprRes.err st1 => NbEBoolRes.err st1
      | NbEExprRes.ok tb st1 =>
        match nbeWhnf fuel taskCtx d tb st1 with
        | NbEExprRes.err st2 => NbEBoolRes.err st2
        | NbEExprRes.ok wtb st2 => nbeStructEtaCertWith fuel taskCtx d a b wtb st2
      else NbEBoolRes.ok false st) with
  | err st1 =>
    try dsimp only
    obtain ⟨hi1, hs1⟩ := hl.2 st1 hr1
    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
  | ok b1 st1 =>
    try dsimp only
    obtain ⟨hi1, hs1, hde1⟩ := hl.1 b1 st1 hr1
    cases b1 with
    | true =>
      try dsimp only
      exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ => hde1 rfl⟩,
             fun _ h => nomatch h⟩
    | false =>
      try dsimp only
      have hr := htryL b a st1 hi1 (hs1.limEq.trans hlim)
        (hs1.limEq ▸ hs1.letsEq ▸ hb) (hs1.limEq ▸ hs1.letsEq ▸ ha)
        (hs1.letsEq ▸ hwsB) (hs1.letsEq ▸ hwsA)
      cases hr2 : (if hEtaCtorShape taskCtx b = true then
          match nbeInferIO fuel taskCtx d a st1 with
          | NbEExprRes.err st2 => NbEBoolRes.err st2
          | NbEExprRes.ok ta st2 =>
            match nbeWhnf fuel taskCtx d ta st2 with
            | NbEExprRes.err st3 => NbEBoolRes.err st3
            | NbEExprRes.ok wta st3 => nbeStructEtaCertWith fuel taskCtx d b a wta st3
          else NbEBoolRes.ok false st1) with
      | err st2 =>
        try dsimp only
        obtain ⟨hi2, hs2⟩ := hr.2 st2 hr2
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
      | ok b2 st2 =>
        try dsimp only
        obtain ⟨hi2, hs2, hde2⟩ := hr.1 b2 st2 hr2
        cases b2 with
        | true =>
          try dsimp only
          exact ⟨fun res st' h => by
            obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
            exact ⟨hi2, hs1.trans hs2, fun _ => (hs1.limEq ▸ hs1.letsEq ▸ hde2 rfl).symm⟩,
            fun _ h => nomatch h⟩
        | false =>
          try dsimp only
          have hs02 := hs1.trans hs2
          have hu := ih.structUnitCert d a b st2 hdLe hi2 (hs02.limEq.trans hlim)
            (hs02.limEq ▸ hs02.letsEq ▸ ha) (hs02.limEq ▸ hs02.letsEq ▸ hb)
            (hs02.letsEq ▸ hwsA) (hs02.letsEq ▸ hwsB)
          cases hr3 : nbeStructUnitCert fuel taskCtx d a b st2 with
          | err st3 =>
            try dsimp only
            obtain ⟨hi3, hs3⟩ := hu.2 st3 hr3
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
          | ok b3 st3 =>
            try dsimp only
            obtain ⟨hi3, hs3, hde3⟩ := hu.1 b3 st3 hr3
            cases b3 with
            | true =>
              try dsimp only
              exact ⟨fun res st' h => by
                obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
                exact ⟨hi3, hs02.trans hs3, fun _ => hs02.limEq ▸ hs02.letsEq ▸ hde3 rfl⟩,
                fun _ h => nomatch h⟩
            | false =>
              try dsimp only
              have hs03 := hs02.trans hs3
              have hpi := ih.proofIrrel d a b st3 hdLe hi3 (hs03.limEq.trans hlim)
                (hs03.limEq ▸ hs03.letsEq ▸ ha) (hs03.limEq ▸ hs03.letsEq ▸ hb)
                (hs03.letsEq ▸ hwsA) (hs03.letsEq ▸ hwsB)
              exact ⟨fun res st' h => by
                obtain ⟨hi4, hs4, hde4⟩ := hpi.1 res st' h
                exact ⟨hi4, hs03.trans hs4, fun hr => hs03.limEq ▸ hs03.letsEq ▸ hde4 hr⟩,
                fun st' h => by obtain ⟨hi4, hs4⟩ := hpi.2 st' h; exact ⟨hi4, hs03.trans hs4⟩⟩

/-! ### 12. `nbeEtaCert` -/

private theorem nbeEtaCert_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (ty₁ body₁ : HExpr .anon) (m₁ : BinderMeta) (b : HExpr .anon) (st : NbEWorkerState) :
    nbeEtaCert (fuel + 1) ctx depth ty₁ body₁ m₁ b st =
    if !Nat.blt depth nbeLetFVarBase then .err st
    else
      match nbeInferIO fuel ctx depth b st with
      | .err st1 => .err st1
      | .ok tb st1 =>
        match nbeWhnf fuel ctx depth tb st1 with
        | .err st2 => .err st2
        | .ok wtb st2 =>
          match hExprAsForall? wtb with
          | none => .ok false st2
          | some p =>
            match nbeDefEq fuel ctx depth true p.ty ty₁ st2 with
            | .err st3 => .err st3
            | .ok false st3 => .ok false st3
            | .ok true st3 =>
              let ⟨fv, st30⟩ := st3.internFVarS depth ty₁
              let ⟨bOpen, st3a⟩ := st30.inst1S body₁ fv 0
              let ⟨bApp, st3b⟩ := st3a.internAppS b fv
              match nbeDefEq fuel ctx (depth + 1) true bOpen bApp st3b with
              | .err st4 => .err st4
              | .ok false st4 => .ok false st4
              | .ok true st4 => if pwEqFO m₁.pw p.bmeta.pw then .ok true st4 else .err st4 := rfl

theorem step_nbeEtaCert
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d ty₁ body₁ m₁ b st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets ty₁ →
      NbEExprOk (envAt st.taskLimit) st.lets body₁ →
      NbEExprOk (envAt st.taskLimit) st.lets b →
      (expandLets st.lets ty₁.toExpr).wscopedB d = true →
      (expandLets st.lets body₁.toExpr).wscopedB d = true →
      (expandLets st.lets b.toExpr).wscopedB d = true →
      (∀ res st', nbeEtaCert (fuel + 1) taskCtx d ty₁ body₁ m₁ b st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → DefEq (envAt st.taskLimit) d
          (.lam (expandLets st.lets ty₁.toExpr) (expandLets st.lets body₁.toExpr) m₁)
          (expandLets st.lets b.toExpr))) ∧
      (∀ st', nbeEtaCert (fuel + 1) taskCtx d ty₁ body₁ m₁ b st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d ty₁ body₁ m₁ b st hdLe hinv hlim hty₁ hbody₁ hb hwsTy hwsBody hwsB
  rw [nbeEtaCert_succ]
  by_cases hlt : (!Nat.blt d nbeLetFVarBase) = true
  · rw [ite_eq_left hlt]
    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
  · rw [ite_eq_right hlt]
    have hdLt : d < nbeLetFVarBase := by
      have : Nat.blt d nbeLetFVarBase = true := by
        cases h : Nat.blt d nbeLetFVarBase <;> simp [h] at hlt ⊢
      exact Nat.le_of_ble_eq_true (by unfold Nat.blt at this; exact this)
    have h1 := ih.inferIO d b st hdLe hinv hlim hb hwsB
    cases hr1 : nbeInferIO fuel taskCtx d b st with
    | err st1 =>
      try dsimp only
      obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok tb st1 =>
      try dsimp only
      obtain ⟨hi1, hs1, htbOk, htbWs, hinfB⟩ := h1.1 tb st1 hr1
      have h2 := ih.whnf d tb st1 hdLe hi1 (hs1.limEq.trans hlim)
        (hs1.limEq ▸ hs1.letsEq ▸ htbOk) (hs1.letsEq ▸ htbWs)
      cases hr2 : nbeWhnf fuel taskCtx d tb st1 with
      | err st2 =>
        try dsimp only
        obtain ⟨hi2, hs2⟩ := h2.2 st2 hr2
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
      | ok wtb st2 =>
        try dsimp only
        obtain ⟨hi2, hs2, hwtbOk, hwtbWs, hredB⟩ := h2.1 wtb st2 hr2
        have hs02 := hs1.trans hs2
        cases hfa : hExprAsForall? wtb with
        | none =>
          try dsimp only
          exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi2, hs02, fun hf => nomatch hf⟩,
                 fun _ h => nomatch h⟩
        | some p =>
          try dsimp only
          obtain ⟨hwtbEq, hpTyOk, _, hpTyWs, _⟩ := nbeExprAsForall?_eq_some
            (hs1.limEq ▸ hs1.letsEq ▸ hwtbOk) (hs1.letsEq ▸ hwtbWs) hfa
          have h3 := ih.defeq d true p.ty ty₁ st2 hdLe hi2 (hs02.limEq.trans hlim)
            (hs02.limEq ▸ hs02.letsEq ▸ hpTyOk) (hs02.limEq ▸ hs02.letsEq ▸ hty₁)
            (hs02.letsEq ▸ hpTyWs) (hs02.letsEq ▸ hwsTy)
          cases hr3 : nbeDefEq fuel taskCtx d true p.ty ty₁ st2 with
          | err st3 =>
            try dsimp only
            obtain ⟨hi3, hs3⟩ := h3.2 st3 hr3
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
          | ok okd st3 =>
            try dsimp only
            obtain ⟨hi3, hs3, hdeDom⟩ := h3.1 okd st3 hr3
            cases okd with
            | false =>
              try dsimp only
              exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi3, hs02.trans hs3, fun hf => nomatch hf⟩,
                     fun _ h => nomatch h⟩
            | true =>
              try dsimp only
              have hs03 := hs02.trans hs3
              have hfvSp := NbEWorkerState.internFVarS_spec hi3 d hty₁.1
              have hlets30 := st3.internFVarS_letsEq d ty₁
              cases hrfv : st3.internFVarS d ty₁ with
              | mk fv st30 =>
                rw [hrfv] at hfvSp hlets30; dsimp only at hfvSp hlets30 ⊢
                have hs30 := NbERedStep.ofLetsEq hfvSp.2.2.2 hlets30
                have hfvExp : expandLets st.lets fv.toExpr = .fvar d (expandLets st.lets ty₁.toExpr) := by
                  rw [hfvSp.2.1, expandLets_regFVar st.lets hdLt]
                have hfvBel : fv.toExpr.letsBelow st.lets.count.toNat := by
                  rw [hfvSp.2.1]; exact ⟨fun hge => absurd hdLt (Nat.not_lt_of_ge hge), hty₁.2.1⟩
                have hfvWs : (expandLets st.lets fv.toExpr).wscopedB (d + 1) = true := by
                  rw [hfvExp]; simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨Nat.lt_succ_self d, hwsTy⟩
                have hfvCr : (expandLets st.lets fv.toExpr).constsResolve (envAt st.taskLimit) = true := by
                  rw [hfvExp]; exact hty₁.2.2
                have hfvCl : fv.toExpr.bvarBound = 0 := by
                  rw [hfvSp.2.1]; rfl
                have hiSp := NbEWorkerState.inst1S_spec hfvSp.2.2.1 hbody₁.1 hfvSp.1 (d := 0)
                have hlets3a := st30.inst1S_letsEq body₁ fv 0
                cases hri : st30.inst1S body₁ fv 0 with
                | mk bOpen st3a =>
                  rw [hri] at hiSp hlets3a; dsimp only at hiSp hlets3a ⊢
                  have hs3a := NbERedStep.ofLetsEq hiSp.2.2.2 hlets3a
                  have hbOpenExp : expandLets st.lets bOpen.toExpr =
                      (expandLets st.lets body₁.toExpr).instantiate1 (.fvar d (expandLets st.lets ty₁.toExpr)) 0 := by
                    rw [hiSp.2.1, expandLets_instantiate1 hinv.letsInv, hfvExp]
                  have hbOpenBel : bOpen.toExpr.letsBelow st.lets.count.toNat := by
                    rw [hiSp.2.1]; exact instantiate1_letsBelow hfvBel 0 hbody₁.2.1
                  have hbOpenCr : (expandLets st.lets bOpen.toExpr).constsResolve (envAt st.taskLimit) = true := by
                    rw [hbOpenExp]; exact Expr.constsResolve_instantiate1_gen (v := .fvar d (expandLets st.lets ty₁.toExpr)) hty₁.2.2 0 hbody₁.2.2
                  have hbOpenWs : (expandLets st.lets bOpen.toExpr).wscopedB (d + 1) = true := by
                    rw [hbOpenExp]
                    exact wscopedB_instantiate1 (hfvExp ▸ hfvWs) 0 (wscopedB_mono (Nat.le_succ d) hwsBody)
                  have hapSp := NbEWorkerState.internAppS_spec hiSp.2.2.1 hb.1 hfvSp.1
                  have hlets3b := st3a.internAppS_letsEq b fv
                  cases hrap : st3a.internAppS b fv with
                  | mk bApp st3b =>
                    rw [hrap] at hapSp hlets3b; dsimp only at hapSp hlets3b ⊢
                    have hs3b := NbERedStep.ofLetsEq hapSp.2.2.2 hlets3b
                    have hs03b := hs03.trans (hs30.trans (hs3a.trans hs3b))
                    have hbAppExp : expandLets st.lets bApp.toExpr =
                        .app (expandLets st.lets b.toExpr) (.fvar d (expandLets st.lets ty₁.toExpr)) := by
                      rw [hapSp.2.1, expandLets_app, hfvExp]
                    have hbAppBel : bApp.toExpr.letsBelow st.lets.count.toNat := by
                      rw [hapSp.2.1]; exact ⟨hb.2.1, hfvBel⟩
                    have hbAppCr : (expandLets st.lets bApp.toExpr).constsResolve (envAt st.taskLimit) = true := by
                      rw [hbAppExp, Expr.constsResolve, Bool.and_eq_true]; exact ⟨hb.2.2, hty₁.2.2⟩
                    have hbAppWs : (expandLets st.lets bApp.toExpr).wscopedB (d + 1) = true := by
                      rw [hbAppExp, Expr.wscopedB, Bool.and_eq_true]
                      exact ⟨wscopedB_mono (Nat.le_succ d) hwsB, hfvExp ▸ hfvWs⟩
                    have hbOpenOk : NbEExprOk (envAt st.taskLimit) st.lets bOpen := ⟨hiSp.1, hbOpenBel, hbOpenCr⟩
                    have hbAppOk : NbEExprOk (envAt st.taskLimit) st.lets bApp := ⟨hapSp.1, hbAppBel, hbAppCr⟩
                    have h4 := ih.defeq (d + 1) true bOpen bApp st3b hdLt hapSp.2.2.1
                      (hs03b.limEq.trans hlim)
                      (hs03b.limEq ▸ hs03b.letsEq ▸ hbOpenOk) (hs03b.limEq ▸ hs03b.letsEq ▸ hbAppOk)
                      (hs03b.letsEq ▸ hbOpenWs) (hs03b.letsEq ▸ hbAppWs)
                    cases hr4 : nbeDefEq fuel taskCtx (d + 1) true bOpen bApp st3b with
                    | err st4 =>
                      try dsimp only
                      obtain ⟨hi4, hs4⟩ := h4.2 st4 hr4
                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi4, hs03b.trans hs4⟩⟩
                    | ok okb st4 =>
                      try dsimp only
                      obtain ⟨hi4, hs4, hdeBody⟩ := h4.1 okb st4 hr4
                      cases okb with
                      | false =>
                        try dsimp only
                        exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi4, hs03b.trans hs4, fun hf => nomatch hf⟩,
                               fun _ h => nomatch h⟩
                      | true =>
                        try dsimp only
                        by_cases hpw : pwEqFO m₁.pw p.bmeta.pw = true
                        · rw [ite_eq_left hpw]
                          have hpwEq : m₁.pw = p.bmeta.pw := eq_of_beq (by simpa [pwEqFO_eq] using hpw)
                          exact ⟨fun res st' h => by
                            obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
                            refine ⟨hi4, hs03b.trans hs4, fun _ => ?_⟩
                            have hredB' := hs1.limEq ▸ hs1.letsEq ▸ hredB
                            rw [hwtbEq, expandLets_forallE] at hredB'
                            have hdeBody' := hs03b.limEq ▸ hs03b.letsEq ▸ hdeBody rfl
                            rw [hbOpenExp, hbAppExp] at hdeBody'
                            exact .eta hinfB hredB' (hs02.limEq ▸ hs02.letsEq ▸ hdeDom rfl) hdeBody' hpwEq,
                            fun _ h => nomatch h⟩
                        · rw [ite_eq_right hpw]
                          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi4, hs03b.trans hs4⟩⟩

/-! ### 13. `nbeDefEqTele` -/

private theorem nbeDefEqTele_succ (ctx : FinalHEnv .anon) (depth : Nat) (isForall : Bool)
    (a b : HExpr .anon) (fvsRev : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeDefEqTele (fuel + 1) ctx depth isForall a b fvsRev st =
    if hexprEqFO a b then .ok true st
    else
      match hExtractBinderPair isForall a b with
      | some bp =>
        if !Nat.blt depth nbeLetFVarBase then .err st
        else
          let ⟨ty₂', st0⟩ := st.instListClosedS bp.ty₂ fvsRev 0
          let domStep : NbEBoolRes :=
            if hexprEqFO bp.ty₁ bp.ty₂ then .ok true st0
            else
              let ⟨ty₁', st0a⟩ := st0.instListClosedS bp.ty₁ fvsRev 0
              nbeDefEq fuel ctx depth true ty₁' ty₂' st0a
          match domStep with
          | .err st1 => .err st1
          | .ok false st1 => .ok false st1
          | .ok true st1 =>
            let ⟨fv, st1a⟩ := st1.internFVarS depth ty₂'
            match nbeDefEqTele fuel ctx (depth + 1) isForall bp.body₁ bp.body₂ (fv :: fvsRev) st1a with
            | .err st2 => .err st2
            | .ok false st2 => .ok false st2
            | .ok true st2 => if pwEqFO bp.m₁.pw bp.m₂.pw then .ok true st2 else .err st2
      | none =>
        let ⟨a', st0⟩ := st.instListClosedS a fvsRev 0
        let ⟨b', st1⟩ := st0.instListClosedS b fvsRev 0
        nbeDefEq fuel ctx depth true a' b' st1 := rfl

theorem step_nbeDefEqTele
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d isForall a b fvsRev st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets a →
      NbEExprOk (envAt st.taskLimit) st.lets b →
      (expandLets st.lets a.toExpr).wscopedB d = true →
      (expandLets st.lets b.toExpr).wscopedB d = true →
      (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧ (expandLets st.lets s.toExpr).wscopedB d = true) →
      hAllBVarClosed fvsRev = true →
      (∀ res st', nbeDefEqTele (fuel + 1) taskCtx d isForall a b fvsRev st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → DefEq (envAt st.taskLimit) d
          ((expandLets st.lets a.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
          ((expandLets st.lets b.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0))) ∧
      (∀ st', nbeDefEqTele (fuel + 1) taskCtx d isForall a b fvsRev st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d isForall a b fvsRev st hdLe hinv hlim ha hb hwsA hwsB hfvs hcl
  rw [nbeDefEqTele_succ]
  by_cases heq : hexprEqFO a b = true
  · rw [ite_eq_left heq]
    have hab := hexprEqFO_toExpr heq
    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ => by rw [hab]; exact .refl⟩,
           fun _ h => nomatch h⟩
  · rw [ite_eq_right heq]
    have hfvsWf : ∀ s ∈ fvsRev, s.Wf := fun s hs => (hfvs s hs).1.1
    have hfvsCl := (hAllBVarClosed_iff hfvsWf).mp hcl
    have hfvsClExp : ∀ y ∈ fvsRev.map HExpr.toExpr,
        (expandLets st.lets y).bvarBound = 0 ∧ y.bvarBound = 0 := by
      intro y hy; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
      exact ⟨expandLets_bvarBound_zero hinv.letsInv (hfvs s hs).1.2.1 (hfvsCl s hs), hfvsCl s hs⟩
    have hinstOk : ∀ (x : HExpr .anon) (st0 : NbEWorkerState),
        NbEWorkerInv ctxF envAt lps st0 → st0.lets = st.lets → st0.taskLimit = st.taskLimit →
        NbEExprOk (envAt st.taskLimit) st.lets x → (expandLets st.lets x.toExpr).wscopedB d = true →
        let r := st0.instListClosedS x fvsRev 0
        NbEExprOk (envAt st.taskLimit) st.lets r.val ∧
        (expandLets st.lets r.val.toExpr).wscopedB d = true ∧
        expandLets st.lets r.val.toExpr =
          (expandLets st.lets x.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0 ∧
        NbEWorkerInv ctxF envAt lps r.st ∧ NbERedStep st0 r.st := by
      intro x st0 hi0 hlets0 _ hxOk hxWs
      have hsp := NbEWorkerState.instListClosedS_spec (d := 0) hi0 hxOk.1
        (fun s hs => ⟨hfvsWf s hs, hfvsCl s hs⟩)
      have hlexp : expandLets st.lets (st0.instListClosedS x fvsRev 0).val.toExpr =
          (expandLets st.lets x.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
        rw [hsp.2.1, expandLets_instantiateList hinv.letsInv hfvsClExp, List.map_map]; rfl
      have hlbel : (st0.instListClosedS x fvsRev 0).val.toExpr.letsBelow st.lets.count.toNat := by
        rw [hsp.2.1]
        exact instantiateList_letsBelow
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1)
          (fun y hy => (hfvsClExp y hy).2) 0 hxOk.2.1
      have hlcr : (expandLets st.lets (st0.instListClosedS x fvsRev 0).val.toExpr).constsResolve (envAt st.taskLimit) = true := by
        rw [hlexp]
        exact constsResolve_instantiateList _ _ 0 hxOk.2.2
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.2)
      have hlws : (expandLets st.lets (st0.instListClosedS x fvsRev 0).val.toExpr).wscopedB d = true := by
        rw [hlexp]
        exact wscopedB_instantiateList 0 hxWs
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2)
      exact ⟨⟨hsp.1, hlbel, hlcr⟩, hlws, hlexp, hsp.2.2.1,
             NbERedStep.ofLetsEq hsp.2.2.2 (st0.instListClosedS_letsEq x fvsRev 0)⟩
    cases hbp : hExtractBinderPair isForall a b with
    | none =>
      try dsimp only
      have hiA := hinstOk a st hinv rfl rfl ha hwsA
      cases hr0 : st.instListClosedS a fvsRev 0 with
      | mk a' st0 =>
        rw [hr0] at hiA; dsimp only at hiA ⊢
        have hs0 := hiA.2.2.2.2
        have hiB := hinstOk b st0 hiA.2.2.2.1 hs0.letsEq hs0.limEq hb hwsB
        cases hr1 : st0.instListClosedS b fvsRev 0 with
        | mk b' st1 =>
          rw [hr1] at hiB; dsimp only at hiB ⊢
          have hs01 := hs0.trans hiB.2.2.2.2
          have hde := ih.defeq d true a' b' st1 hdLe hiB.2.2.2.1 (hs01.limEq.trans hlim)
            (hs01.limEq ▸ hs01.letsEq ▸ hiA.1) (hs01.limEq ▸ hs01.letsEq ▸ hiB.1)
            (hs01.letsEq ▸ hiA.2.1) (hs01.letsEq ▸ hiB.2.1)
          exact ⟨fun res st' h => by
            obtain ⟨hi', hs', hdeS⟩ := hde.1 res st' h
            exact ⟨hi', hs01.trans hs', fun hr => by
              have h0 := hs01.limEq ▸ hs01.letsEq ▸ hdeS hr
              rw [hiA.2.2.1, hiB.2.2.1] at h0; exact h0⟩,
            fun st' h => by obtain ⟨hi', hs'⟩ := hde.2 st' h; exact ⟨hi', hs01.trans hs'⟩⟩
    | some bp =>
      try dsimp only
      obtain ⟨ht1, hb1, ht2, hb2, hwt1, hwb1, hwt2, hwb2, hform⟩ :=
        nbeExtractBinderPair_spec ha hb hwsA hwsB hbp
      by_cases hlt : (!Nat.blt d nbeLetFVarBase) = true
      · rw [ite_eq_left hlt]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
      · rw [ite_eq_right hlt]
        have hdLt : d < nbeLetFVarBase := by
          have : Nat.blt d nbeLetFVarBase = true := by
            cases h : Nat.blt d nbeLetFVarBase <;> simp [h] at hlt ⊢
          exact Nat.le_of_ble_eq_true (by unfold Nat.blt at this; exact this)
        have hiT2 := hinstOk bp.ty₂ st hinv rfl rfl ht2 hwt2
        cases hr0 : st.instListClosedS bp.ty₂ fvsRev 0 with
        | mk ty₂' st0 =>
          rw [hr0] at hiT2; dsimp only at hiT2 ⊢
          have hs0 := hiT2.2.2.2.2
          have hdom :
              let domStep : NbEBoolRes :=
                if hexprEqFO bp.ty₁ bp.ty₂ then .ok true st0
                else
                  let ⟨ty₁', st0a⟩ := st0.instListClosedS bp.ty₁ fvsRev 0
                  nbeDefEq fuel taskCtx d true ty₁' ty₂' st0a
              (∀ okD st1, domStep = .ok okD st1 →
                NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st0 st1 ∧
                (okD = true → DefEq (envAt st.taskLimit) d
                  ((expandLets st.lets bp.ty₁.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
                  ((expandLets st.lets bp.ty₂.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0))) ∧
              (∀ st1, domStep = .err st1 → NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st0 st1) := by
            dsimp only
            by_cases hteq : hexprEqFO bp.ty₁ bp.ty₂ = true
            · rw [ite_eq_left hteq]
              have h12 := hexprEqFO_toExpr hteq
              exact ⟨fun okD st1 h => by
                obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
                exact ⟨hiT2.2.2.2.1, .refl _, fun _ => by rw [h12]; exact .refl⟩,
                fun _ h => nomatch h⟩
            · rw [ite_eq_right hteq]
              have hiT1 := hinstOk bp.ty₁ st0 hiT2.2.2.2.1 hs0.letsEq hs0.limEq ht1 hwt1
              cases hr0a : st0.instListClosedS bp.ty₁ fvsRev 0 with
              | mk ty₁' st0a =>
                rw [hr0a] at hiT1; dsimp only at hiT1 ⊢
                have hs0a := hiT1.2.2.2.2
                have hs00a := hs0.trans hs0a
                have hde := ih.defeq d true ty₁' ty₂' st0a hdLe hiT1.2.2.2.1 (hs00a.limEq.trans hlim)
                  (hs00a.limEq ▸ hs00a.letsEq ▸ hiT1.1) (hs00a.limEq ▸ hs00a.letsEq ▸ hiT2.1)
                  (hs00a.letsEq ▸ hiT1.2.1) (hs00a.letsEq ▸ hiT2.2.1)
                exact ⟨fun okD st1 h => by
                  obtain ⟨hi1, hs1, hdeS⟩ := hde.1 okD st1 h
                  exact ⟨hi1, hs0a.trans hs1, fun hr => by
                    have h0 := hs00a.limEq ▸ hs00a.letsEq ▸ hdeS hr
                    rw [hiT1.2.2.1, hiT2.2.2.1] at h0; exact h0⟩,
                  fun st1 h => by obtain ⟨hi1, hs1⟩ := hde.2 st1 h; exact ⟨hi1, hs0a.trans hs1⟩⟩
          cases hr1 : (if hexprEqFO bp.ty₁ bp.ty₂ = true then NbEBoolRes.ok true st0
              else
                let ⟨ty₁', st0a⟩ := st0.instListClosedS bp.ty₁ fvsRev 0
                nbeDefEq fuel taskCtx d true ty₁' ty₂' st0a) with
          | err st1 =>
            try dsimp only
            obtain ⟨hi1, hs1⟩ := hdom.2 st1 hr1
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs0.trans hs1⟩⟩
          | ok okD st1 =>
            try dsimp only
            obtain ⟨hi1, hs1, hdeDom⟩ := hdom.1 okD st1 hr1
            cases okD with
            | false =>
              try dsimp only
              exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs0.trans hs1, fun hf => nomatch hf⟩,
                     fun _ h => nomatch h⟩
            | true =>
              try dsimp only
              have hs01 := hs0.trans hs1
              have hfvSp := NbEWorkerState.internFVarS_spec hi1 d hiT2.1.1
              have hlets1a := st1.internFVarS_letsEq d ty₂'
              cases hrfv : st1.internFVarS d ty₂' with
              | mk fv st1a =>
                rw [hrfv] at hfvSp hlets1a; dsimp only at hfvSp hlets1a ⊢
                have hs1a := NbERedStep.ofLetsEq hfvSp.2.2.2 hlets1a
                have hs01a := hs01.trans hs1a
                have hfvExp : expandLets st.lets fv.toExpr = .fvar d (expandLets st.lets ty₂'.toExpr) := by
                  rw [hfvSp.2.1, expandLets_regFVar st.lets hdLt]
                have hfvBel : fv.toExpr.letsBelow st.lets.count.toNat := by
                  rw [hfvSp.2.1]; exact ⟨fun hge => absurd hdLt (Nat.not_lt_of_ge hge), hiT2.1.2.1⟩
                have hfvCr : (expandLets st.lets fv.toExpr).constsResolve (envAt st.taskLimit) = true := by
                  rw [hfvExp]; exact hiT2.1.2.2
                have hfvWs : (expandLets st.lets fv.toExpr).wscopedB (d + 1) = true := by
                  rw [hfvExp]; simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨Nat.lt_succ_self d, hiT2.2.1⟩
                have hfvOk : NbEExprOk (envAt st.taskLimit) st.lets fv := ⟨hfvSp.1, hfvBel, hfvCr⟩
                have hfvBb : Nat.beq fv.bvarBound 0 = true := by
                  rw [hfvSp.1.bvarBound_eq, hfvSp.2.1]; rfl
                have hcl' : hAllBVarClosed (fv :: fvsRev) = true := by
                  unfold hAllBVarClosed; simp [hfvBb, hcl]
                have hfvs' : ∀ s ∈ fv :: fvsRev, NbEExprOk (envAt st1a.taskLimit) st1a.lets s ∧
                    (expandLets st1a.lets s.toExpr).wscopedB (d + 1) = true := fun s hs => by
                  rcases List.mem_cons.mp hs with rfl | hm
                  · exact ⟨hs01a.limEq ▸ hs01a.letsEq ▸ hfvOk, hs01a.letsEq ▸ hfvWs⟩
                  · exact ⟨hs01a.limEq ▸ hs01a.letsEq ▸ (hfvs s hm).1,
                           hs01a.letsEq ▸ wscopedB_mono (Nat.le_succ d) (hfvs s hm).2⟩
                have h2 := ih.defeqTele (d + 1) isForall bp.body₁ bp.body₂ (fv :: fvsRev) st1a hdLt
                  hfvSp.2.2.1 (hs01a.limEq.trans hlim)
                  (hs01a.limEq ▸ hs01a.letsEq ▸ hb1) (hs01a.limEq ▸ hs01a.letsEq ▸ hb2)
                  (hs01a.letsEq ▸ wscopedB_mono (Nat.le_succ d) hwb1)
                  (hs01a.letsEq ▸ wscopedB_mono (Nat.le_succ d) hwb2) hfvs' hcl'
                cases hr2 : nbeDefEqTele fuel taskCtx (d + 1) isForall bp.body₁ bp.body₂ (fv :: fvsRev) st1a with
                | err st2 =>
                  try dsimp only
                  obtain ⟨hi2, hs2⟩ := h2.2 st2 hr2
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs01a.trans hs2⟩⟩
                | ok okb st2 =>
                  try dsimp only
                  obtain ⟨hi2, hs2, hdeBody⟩ := h2.1 okb st2 hr2
                  cases okb with
                  | false =>
                    try dsimp only
                    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi2, hs01a.trans hs2, fun hf => nomatch hf⟩,
                           fun _ h => nomatch h⟩
                  | true =>
                    try dsimp only
                    by_cases hpw : pwEqFO bp.m₁.pw bp.m₂.pw = true
                    · rw [ite_eq_left hpw]
                      have hpwEq : bp.m₁.pw = bp.m₂.pw := eq_of_beq (by simpa [pwEqFO_eq] using hpw)
                      exact ⟨fun res st' h => by
                        obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
                        refine ⟨hi2, hs01a.trans hs2, fun _ => ?_⟩
                        have hdb := hs01a.limEq ▸ hs01a.letsEq ▸ hdeBody rfl
                        simp only [List.map_cons] at hdb
                        rw [Expr.instantiateList_cons, Expr.instantiateList_cons, hfvExp, hiT2.2.2.1] at hdb
                        cases isForall with
                        | true =>
                          simp only [↓reduceIte] at hform
                          rw [hform.1, hform.2, expandLets_forallE, expandLets_forallE,
                              Expr.instantiateList.eq_def, Expr.instantiateList.eq_def]
                          exact .forallE (hdeDom rfl) hdb hpwEq
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hform
                          rw [hform.1, hform.2, expandLets_lam, expandLets_lam,
                              Expr.instantiateList.eq_def, Expr.instantiateList.eq_def]
                          exact .lam (hdeDom rfl) hdb hpwEq,
                        fun _ h => nomatch h⟩
                    · rw [ite_eq_right hpw]
                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs01a.trans hs2⟩⟩

/-! ### 14. `nbeDefEqStuck` -/

private theorem nbeDefEqStuck_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (a' b' : HExpr .anon) (st : NbEWorkerState) :
    nbeDefEqStuck (fuel + 1) ctx depth a' b' st =
    match hClassifyStuck a' b' with
    | .okTrue => .ok true st
    | .okFalse => .ok false st
    | .eqLevel u v => nbeIsEquivLvl fuel u v st
    | .eqConst us us' =>
      match nbeIsEquivLvlList fuel us us' st with
      | .err st1 => .err st1
      | .ok true st1 => .ok true st1
      | .ok false st1 => nbeStuckIrrel fuel ctx depth a' b' st1
    | .defeqPair x y => nbeDefEq fuel ctx depth true x y st
    | .strLitL stLit =>
      let (step, st1) := nbeStrLitDefEqStepL ctx stLit b' st
      match step with
      | some p => nbeDefEq fuel ctx depth true p.lhs p.rhs st1
      | none => nbeStuckIrrel fuel ctx depth a' b' st1
    | .strLitR stLit =>
      let (step, st1) := nbeStrLitDefEqStepR ctx a' stLit st
      match step with
      | some p => nbeDefEq fuel ctx depth true p.lhs p.rhs st1
      | none => nbeStuckIrrel fuel ctx depth a' b' st1
    | .binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
      if !Nat.blt depth nbeLetFVarBase then .err st
      else
        match nbeDefEq fuel ctx depth true ty₁ ty₂ st with
        | .err st1 => .err st1
        | .ok false st1 => .ok false st1
        | .ok true st1 =>
          let ⟨fv, st1a⟩ := st1.internFVarS depth ty₂
          match nbeDefEqTele fuel ctx (depth + 1) isForall body₁ body₂ [fv] st1a with
          | .err st2 => .err st2
          | .ok false st2 => .ok false st2
          | .ok true st2 => if pwEqFO m₁.pw m₂.pw then .ok true st2 else .err st2
    | .appApp fn₁ fn₂ as₁ as₂ =>
      let sameConstRes : NbEBoolRes :=
        match fn₁, fn₂ with
        | .const _ _ n₁ us₁, .const _ _ n₂ us₂ =>
          if keyEqArr n₁ n₂ then
            match nbeIsEquivLvlList fuel us₁ us₂ st with
            | .err st1 => .err st1
            | .ok false st1 => .ok false st1
            | .ok true st1 => nbeDefEqConstSpineMasked fuel ctx depth n₁ us₁ as₁ as₂ st1
          else .ok false st
        | _, _ =>
          match nbeDefEq fuel ctx depth true fn₁ fn₂ st with
          | .err st1 => .err st1
          | .ok false st1 => .ok false st1
          | .ok true st1 => nbeDefEqList fuel ctx depth as₁ as₂ st1
      match sameConstRes with
      | .err st1 => .err st1
      | .ok true st1 => .ok true st1
      | .ok false st1 => nbeStuckIrrel fuel ctx depth a' b' st1
    | .projSub e₁ e₂ =>
      match nbeDefEq fuel ctx depth true e₁ e₂ st with
      | .err st1 => .err st1
      | .ok true st1 => .ok true st1
      | .ok false st1 => nbeStuckIrrel fuel ctx depth a' b' st1
    | .etaL ty₁ body₁ m₁ =>
      match nbeEtaCert fuel ctx depth ty₁ body₁ m₁ b' st with
      | .err st1 => .err st1
      | .ok true st1 => .ok true st1
      | .ok false st1 => nbeStuckIrrel fuel ctx depth a' b' st1
    | .etaR ty₂ body₂ m₂ =>
      match nbeEtaCert fuel ctx depth ty₂ body₂ m₂ a' st with
      | .err st1 => .err st1
      | .ok true st1 => .ok true st1
      | .ok false st1 => nbeStuckIrrel fuel ctx depth a' b' st1
    | .irrel => nbeStuckIrrel fuel ctx depth a' b' st := rfl

theorem step_nbeDefEqStuck
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d a' b' st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets a' →
      NbEExprOk (envAt st.taskLimit) st.lets b' →
      (expandLets st.lets a'.toExpr).wscopedB d = true →
      (expandLets st.lets b'.toExpr).wscopedB d = true →
      nbeLetHead? st.lets a' = none →
      nbeLetHead? st.lets b' = none →
      (∀ res st', nbeDefEqStuck (fuel + 1) taskCtx d a' b' st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets b'.toExpr))) ∧
      (∀ st', nbeDefEqStuck (fuel + 1) taskCtx d a' b' st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d a' b' st hdLe hinv hlim ha hb hwsA hwsB _ _
  rw [nbeDefEqStuck_succ]
  have hcl := nbeClassifyStuck_spec (env := envAt st.taskLimit) (lts := st.lets) (d := d) ha hb hwsA hwsB
  cases hcs : hClassifyStuck a' b' with
  | okTrue =>
    try dsimp only
    rw [hcs] at hcl
    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ => hcl⟩,
           fun _ h => nomatch h⟩
  | okFalse =>
    try dsimp only
    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
           fun _ h => nomatch h⟩
  | eqLevel u v =>
    try dsimp only
    rw [hcs] at hcl
    have hl := nbeIsEquivLvl_sound (fuel := fuel) (u := u) (v := v) hinv
    exact ⟨fun res st' h => by obtain ⟨hi', hs', hsem⟩ := hl.1 res st' h; exact ⟨hi', hs', fun hr => hcl (hsem hr)⟩,
           hl.2⟩
  | eqConst us us' =>
    try dsimp only
    rw [hcs] at hcl
    have hl := nbeIsEquivLvlList_sound (fuel := fuel) (us := us) (vs := us') hinv
    cases hr1 : nbeIsEquivLvlList fuel us us' st with
    | err st1 =>
      try dsimp only
      obtain ⟨hi1, hs1⟩ := hl.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok b1 st1 =>
      try dsimp only
      obtain ⟨hi1, hs1, hsem⟩ := hl.1 b1 st1 hr1
      cases b1 with
      | true =>
        try dsimp only
        exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ => hcl (hsem rfl)⟩,
               fun _ h => nomatch h⟩
      | false =>
        try dsimp only
        have hir := ih.stuckIrrel d a' b' st1 hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ ha) (hs1.limEq ▸ hs1.letsEq ▸ hb)
          (hs1.letsEq ▸ hwsA) (hs1.letsEq ▸ hwsB)
        exact ⟨fun res st' h => by
          obtain ⟨hi2, hs2, hde⟩ := hir.1 res st' h
          exact ⟨hi2, hs1.trans hs2, fun hr => hs1.limEq ▸ hs1.letsEq ▸ hde hr⟩,
          fun st' h => by obtain ⟨hi2, hs2⟩ := hir.2 st' h; exact ⟨hi2, hs1.trans hs2⟩⟩
  | defeqPair x y =>
    try dsimp only
    rw [hcs] at hcl
    obtain ⟨hx, hy, hwx, hwy, hlift⟩ := hcl
    have hde := ih.defeq d true x y st hdLe hinv hlim hx hy hwx hwy
    exact ⟨fun res st' h => by obtain ⟨hi', hs', hsem⟩ := hde.1 res st' h; exact ⟨hi', hs', fun hr => hlift (hsem hr)⟩,
           hde.2⟩
  | strLitL stLit =>
    try dsimp only
    rw [hcs] at hcl
    have hst := nbeStrLitDefEqStepL_spec htl (htc st hlim) hinv stLit hb hwsB
    cases hr1 : nbeStrLitDefEqStepL taskCtx stLit b' st with
    | mk step st1 =>
      rw [hr1] at hst; dsimp only at hst ⊢
      obtain ⟨hi1, hs1, hopt⟩ := hst
      cases step with
      | some p =>
        try dsimp only
        obtain ⟨hl, hr, hwl, hwr, hlift⟩ := hopt p rfl
        have hde := ih.defeq d true p.lhs p.rhs st1 hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ hl) (hs1.limEq ▸ hs1.letsEq ▸ hr)
          (hs1.letsEq ▸ hwl) (hs1.letsEq ▸ hwr)
        exact ⟨fun res st' h => by
          obtain ⟨hi2, hs2, hsem⟩ := hde.1 res st' h
          exact ⟨hi2, hs1.trans hs2, fun hok => hcl ▸ hlift (hs1.limEq ▸ hs1.letsEq ▸ hsem hok)⟩,
          fun st' h => by obtain ⟨hi2, hs2⟩ := hde.2 st' h; exact ⟨hi2, hs1.trans hs2⟩⟩
      | none =>
        try dsimp only
        have hir := ih.stuckIrrel d a' b' st1 hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ ha) (hs1.limEq ▸ hs1.letsEq ▸ hb)
          (hs1.letsEq ▸ hwsA) (hs1.letsEq ▸ hwsB)
        exact ⟨fun res st' h => by
          obtain ⟨hi2, hs2, hde⟩ := hir.1 res st' h
          exact ⟨hi2, hs1.trans hs2, fun hok => hs1.limEq ▸ hs1.letsEq ▸ hde hok⟩,
          fun st' h => by obtain ⟨hi2, hs2⟩ := hir.2 st' h; exact ⟨hi2, hs1.trans hs2⟩⟩
  | strLitR stLit =>
    try dsimp only
    rw [hcs] at hcl
    have hst := nbeStrLitDefEqStepR_spec htl (htc st hlim) hinv stLit ha hwsA
    cases hr1 : nbeStrLitDefEqStepR taskCtx a' stLit st with
    | mk step st1 =>
      rw [hr1] at hst; dsimp only at hst ⊢
      obtain ⟨hi1, hs1, hopt⟩ := hst
      cases step with
      | some p =>
        try dsimp only
        obtain ⟨hl, hr, hwl, hwr, hlift⟩ := hopt p rfl
        have hde := ih.defeq d true p.lhs p.rhs st1 hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ hl) (hs1.limEq ▸ hs1.letsEq ▸ hr)
          (hs1.letsEq ▸ hwl) (hs1.letsEq ▸ hwr)
        exact ⟨fun res st' h => by
          obtain ⟨hi2, hs2, hsem⟩ := hde.1 res st' h
          exact ⟨hi2, hs1.trans hs2, fun hok => hcl ▸ hlift (hs1.limEq ▸ hs1.letsEq ▸ hsem hok)⟩,
          fun st' h => by obtain ⟨hi2, hs2⟩ := hde.2 st' h; exact ⟨hi2, hs1.trans hs2⟩⟩
      | none =>
        try dsimp only
        have hir := ih.stuckIrrel d a' b' st1 hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ ha) (hs1.limEq ▸ hs1.letsEq ▸ hb)
          (hs1.letsEq ▸ hwsA) (hs1.letsEq ▸ hwsB)
        exact ⟨fun res st' h => by
          obtain ⟨hi2, hs2, hde⟩ := hir.1 res st' h
          exact ⟨hi2, hs1.trans hs2, fun hok => hs1.limEq ▸ hs1.letsEq ▸ hde hok⟩,
          fun st' h => by obtain ⟨hi2, hs2⟩ := hir.2 st' h; exact ⟨hi2, hs1.trans hs2⟩⟩
  | binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
    try dsimp only
    rw [hcs] at hcl
    obtain ⟨ht1, hb1, ht2, hb2, hwt1, hwb1, hwt2, hwb2, hform⟩ := hcl
    by_cases hlt : (!Nat.blt d nbeLetFVarBase) = true
    · rw [ite_eq_left hlt]
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
    · rw [ite_eq_right hlt]
      have hdLt : d < nbeLetFVarBase := by
        have : Nat.blt d nbeLetFVarBase = true := by
          cases h : Nat.blt d nbeLetFVarBase <;> simp [h] at hlt ⊢
        exact Nat.le_of_ble_eq_true (by unfold Nat.blt at this; exact this)
      have h1 := ih.defeq d true ty₁ ty₂ st hdLe hinv hlim ht1 ht2 hwt1 hwt2
      cases hr1 : nbeDefEq fuel taskCtx d true ty₁ ty₂ st with
      | err st1 =>
        try dsimp only
        obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
      | ok okd st1 =>
        try dsimp only
        obtain ⟨hi1, hs1, hdeDom⟩ := h1.1 okd st1 hr1
        cases okd with
        | false =>
          try dsimp only
          exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun hf => nomatch hf⟩,
                 fun _ h => nomatch h⟩
        | true =>
          try dsimp only
          have hfvSp := NbEWorkerState.internFVarS_spec hi1 d ht2.1
          have hlets1a := st1.internFVarS_letsEq d ty₂
          cases hrfv : st1.internFVarS d ty₂ with
          | mk fv st1a =>
            rw [hrfv] at hfvSp hlets1a; dsimp only at hfvSp hlets1a ⊢
            have hs1a := NbERedStep.ofLetsEq hfvSp.2.2.2 hlets1a
            have hs01a := hs1.trans hs1a
            have hfvExp : expandLets st.lets fv.toExpr = .fvar d (expandLets st.lets ty₂.toExpr) := by
              rw [hfvSp.2.1, expandLets_regFVar st.lets hdLt]
            have hfvBel : fv.toExpr.letsBelow st.lets.count.toNat := by
              rw [hfvSp.2.1]; exact ⟨fun hge => absurd hdLt (Nat.not_lt_of_ge hge), ht2.2.1⟩
            have hfvCr : (expandLets st.lets fv.toExpr).constsResolve (envAt st.taskLimit) = true := by
              rw [hfvExp]; exact ht2.2.2
            have hfvWs : (expandLets st.lets fv.toExpr).wscopedB (d + 1) = true := by
              rw [hfvExp]; simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨Nat.lt_succ_self d, hwt2⟩
            have hfvOk : NbEExprOk (envAt st.taskLimit) st.lets fv := ⟨hfvSp.1, hfvBel, hfvCr⟩
            have hfvBb : Nat.beq fv.bvarBound 0 = true := by
              rw [hfvSp.1.bvarBound_eq, hfvSp.2.1]; rfl
            have hcl1 : hAllBVarClosed [fv] = true := by
              unfold hAllBVarClosed; simp [hfvBb]; rfl
            have hfvs1 : ∀ s ∈ [fv], NbEExprOk (envAt st1a.taskLimit) st1a.lets s ∧
                (expandLets st1a.lets s.toExpr).wscopedB (d + 1) = true := fun s hs => by
              simp only [List.mem_singleton] at hs; subst hs
              exact ⟨hs01a.limEq ▸ hs01a.letsEq ▸ hfvOk, hs01a.letsEq ▸ hfvWs⟩
            have h2 := ih.defeqTele (d + 1) isForall body₁ body₂ [fv] st1a hdLt
              hfvSp.2.2.1 (hs01a.limEq.trans hlim)
              (hs01a.limEq ▸ hs01a.letsEq ▸ hb1) (hs01a.limEq ▸ hs01a.letsEq ▸ hb2)
              (hs01a.letsEq ▸ wscopedB_mono (Nat.le_succ d) hwb1)
              (hs01a.letsEq ▸ wscopedB_mono (Nat.le_succ d) hwb2) hfvs1 hcl1
            cases hr2 : nbeDefEqTele fuel taskCtx (d + 1) isForall body₁ body₂ [fv] st1a with
            | err st2 =>
              try dsimp only
              obtain ⟨hi2, hs2⟩ := h2.2 st2 hr2
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs01a.trans hs2⟩⟩
            | ok okb st2 =>
              try dsimp only
              obtain ⟨hi2, hs2, hdeBody⟩ := h2.1 okb st2 hr2
              cases okb with
              | false =>
                try dsimp only
                exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi2, hs01a.trans hs2, fun hf => nomatch hf⟩,
                       fun _ h => nomatch h⟩
              | true =>
                try dsimp only
                by_cases hpw : pwEqFO m₁.pw m₂.pw = true
                · rw [ite_eq_left hpw]
                  have hpwEq : m₁.pw = m₂.pw := eq_of_beq (by simpa [pwEqFO_eq] using hpw)
                  exact ⟨fun res st' h => by
                    obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
                    refine ⟨hi2, hs01a.trans hs2, fun _ => ?_⟩
                    have hdb := hs01a.limEq ▸ hs01a.letsEq ▸ hdeBody rfl
                    simp only [List.map_singleton] at hdb
                    rw [Expr.instantiateList_cons, Expr.instantiateList_nil,
                        Expr.instantiateList_cons, Expr.instantiateList_nil, hfvExp] at hdb
                    cases isForall with
                    | true =>
                      simp only [↓reduceIte] at hform; rw [hform.1, hform.2]; exact .forallE (hdeDom rfl) hdb hpwEq
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hform; rw [hform.1, hform.2]; exact .lam (hdeDom rfl) hdb hpwEq,
                    fun _ h => nomatch h⟩
                · rw [ite_eq_right hpw]
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi2, hs01a.trans hs2⟩⟩
  | appApp fn₁ fn₂ as₁ as₂ =>
    try dsimp only
    rw [hcs] at hcl
    obtain ⟨hfn1, hfn2, hwfn1, hwfn2, has1, has2, hlift⟩ := hcl
    have hdef :
        (∀ res st1,
          (match nbeDefEq fuel taskCtx d true fn₁ fn₂ st with
           | NbEBoolRes.err st1 => NbEBoolRes.err st1
           | NbEBoolRes.ok false st1 => NbEBoolRes.ok false st1
           | NbEBoolRes.ok true st1 => nbeDefEqList fuel taskCtx d as₁ as₂ st1) = .ok res st1 →
          NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st st1 ∧
          (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets b'.toExpr))) ∧
        (∀ st1,
          (match nbeDefEq fuel taskCtx d true fn₁ fn₂ st with
           | NbEBoolRes.err st1 => NbEBoolRes.err st1
           | NbEBoolRes.ok false st1 => NbEBoolRes.ok false st1
           | NbEBoolRes.ok true st1 => nbeDefEqList fuel taskCtx d as₁ as₂ st1) = .err st1 →
          NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st st1) := by
      have h1 := ih.defeq d true fn₁ fn₂ st hdLe hinv hlim hfn1 hfn2 hwfn1 hwfn2
      cases hr1 : nbeDefEq fuel taskCtx d true fn₁ fn₂ st with
      | err st1 =>
        try dsimp only
        obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
      | ok b1 st1 =>
        try dsimp only
        obtain ⟨hi1, hs1, hdeFn⟩ := h1.1 b1 st1 hr1
        cases b1 with
        | false =>
          try dsimp only
          exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun hf => nomatch hf⟩,
                 fun _ h => nomatch h⟩
        | true =>
          try dsimp only
          have h2 := ih.defEqList d as₁ as₂ st1 hdLe hi1 (hs1.limEq.trans hlim)
            (fun x hx => hs1.limEq ▸ hs1.letsEq ▸ has1 x hx)
            (fun x hx => hs1.limEq ▸ hs1.letsEq ▸ has2 x hx)
          exact ⟨fun res st' h => by
            obtain ⟨hi2, hs2, hdeA⟩ := h2.1 res st' h
            exact ⟨hi2, hs1.trans hs2, fun hr => hlift (hdeFn rfl) (hs1.limEq ▸ hs1.letsEq ▸ hdeA hr)⟩,
            fun st' h => by obtain ⟨hi2, hs2⟩ := h2.2 st' h; exact ⟨hi2, hs1.trans hs2⟩⟩
    have hsame :
        let sameConstRes : NbEBoolRes :=
          match fn₁, fn₂ with
          | .const _ _ n₁ us₁, .const _ _ n₂ us₂ =>
            if keyEqArr n₁ n₂ then
              match nbeIsEquivLvlList fuel us₁ us₂ st with
              | .err st1 => .err st1
              | .ok false st1 => .ok false st1
              | .ok true st1 => nbeDefEqConstSpineMasked fuel taskCtx d n₁ us₁ as₁ as₂ st1
            else .ok false st
          | _, _ =>
            match nbeDefEq fuel taskCtx d true fn₁ fn₂ st with
            | .err st1 => .err st1
            | .ok false st1 => .ok false st1
            | .ok true st1 => nbeDefEqList fuel taskCtx d as₁ as₂ st1
        (∀ res st1, sameConstRes = .ok res st1 →
          NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st st1 ∧
          (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets b'.toExpr))) ∧
        (∀ st1, sameConstRes = .err st1 → NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st st1) := by
      dsimp only
      cases fn₁ with
      | const h1 m1 n₁ us₁ =>
        try dsimp only
        cases fn₂ with
        | const h2 m2 n₂ us₂ =>
          try dsimp only
          by_cases hkn : keyEqArr n₁ n₂ = true
          · rw [ite_eq_left hkn]
            have hneq : n₁ = n₂ := keyEqArr_sound hkn; subst hneq
            have hl := nbeIsEquivLvlList_sound (fuel := fuel) (us := us₁) (vs := us₂) hinv
            cases hr1 : nbeIsEquivLvlList fuel us₁ us₂ st with
            | err st1 =>
              try dsimp only
              obtain ⟨hi1, hs1⟩ := hl.2 st1 hr1
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
            | ok b1 st1 =>
              try dsimp only
              obtain ⟨hi1, hs1, hlvl⟩ := hl.1 b1 st1 hr1
              cases b1 with
              | false =>
                try dsimp only
                exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun hf => nomatch hf⟩,
                       fun _ h => nomatch h⟩
              | true =>
                try dsimp only
                have hsp := ih.defEqConstSpineMasked d n₁ us₁ as₁ as₂ st1 hdLe hi1 (hs1.limEq.trans hlim)
                  (fun x hx => hs1.limEq ▸ hs1.letsEq ▸ has1 x hx)
                  (fun x hx => hs1.limEq ▸ hs1.letsEq ▸ has2 x hx)
                exact ⟨fun res st' h => by
                  obtain ⟨hi2, hs2, hdeA⟩ := hsp.1 res st' h
                  refine ⟨hi2, hs1.trans hs2, fun hr => ?_⟩
                  have hfnDe : DefEq (envAt st.taskLimit) d
                      (expandLets st.lets (HExpr.const h1 m1 n₁ us₁).toExpr)
                      (expandLets st.lets (HExpr.const h2 m2 n₁ us₂).toExpr) := by
                    rw [HExpr.toExpr, HExpr.toExpr, expandLets_const, expandLets_const]
                    exact .const (hlvl rfl)
                  exact hlift hfnDe (hs1.limEq ▸ hs1.letsEq ▸ hdeA hr),
                  fun st' h => by obtain ⟨hi2, hs2⟩ := hsp.2 st' h; exact ⟨hi2, hs1.trans hs2⟩⟩
          · rw [ite_eq_right hkn]
            exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun hf => nomatch hf⟩,
                   fun _ h => nomatch h⟩
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
        | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => try dsimp only; exact hdef
      | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
      | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => try dsimp only; exact hdef
    cases hrS : (match fn₁, fn₂ with
        | .const _ _ n₁ us₁, .const _ _ n₂ us₂ =>
          if keyEqArr n₁ n₂ then
            match nbeIsEquivLvlList fuel us₁ us₂ st with
            | NbEBoolRes.err st1 => NbEBoolRes.err st1
            | NbEBoolRes.ok false st1 => NbEBoolRes.ok false st1
            | NbEBoolRes.ok true st1 => nbeDefEqConstSpineMasked fuel taskCtx d n₁ us₁ as₁ as₂ st1
          else NbEBoolRes.ok false st
        | _, _ =>
          match nbeDefEq fuel taskCtx d true fn₁ fn₂ st with
          | NbEBoolRes.err st1 => NbEBoolRes.err st1
          | NbEBoolRes.ok false st1 => NbEBoolRes.ok false st1
          | NbEBoolRes.ok true st1 => nbeDefEqList fuel taskCtx d as₁ as₂ st1) with
    | err st1 =>
      try dsimp only
      obtain ⟨hi1, hs1⟩ := hsame.2 st1 hrS
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok b1 st1 =>
      try dsimp only
      obtain ⟨hi1, hs1, hde1⟩ := hsame.1 b1 st1 hrS
      cases b1 with
      | true =>
        try dsimp only
        exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ => hde1 rfl⟩,
               fun _ h => nomatch h⟩
      | false =>
        try dsimp only
        have hir := ih.stuckIrrel d a' b' st1 hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ ha) (hs1.limEq ▸ hs1.letsEq ▸ hb)
          (hs1.letsEq ▸ hwsA) (hs1.letsEq ▸ hwsB)
        exact ⟨fun res st' h => by
          obtain ⟨hi2, hs2, hde2⟩ := hir.1 res st' h
          exact ⟨hi2, hs1.trans hs2, fun hr => hs1.limEq ▸ hs1.letsEq ▸ hde2 hr⟩,
          fun st' h => by obtain ⟨hi2, hs2⟩ := hir.2 st' h; exact ⟨hi2, hs1.trans hs2⟩⟩
  | projSub e₁ e₂ =>
    try dsimp only
    rw [hcs] at hcl
    obtain ⟨he1, he2, hwe1, hwe2, hlift⟩ := hcl
    have h1 := ih.defeq d true e₁ e₂ st hdLe hinv hlim he1 he2 hwe1 hwe2
    cases hr1 : nbeDefEq fuel taskCtx d true e₁ e₂ st with
    | err st1 =>
      try dsimp only
      obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok b1 st1 =>
      try dsimp only
      obtain ⟨hi1, hs1, hde1⟩ := h1.1 b1 st1 hr1
      cases b1 with
      | true =>
        try dsimp only
        exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ => hlift (hde1 rfl)⟩,
               fun _ h => nomatch h⟩
      | false =>
        try dsimp only
        have hir := ih.stuckIrrel d a' b' st1 hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ ha) (hs1.limEq ▸ hs1.letsEq ▸ hb)
          (hs1.letsEq ▸ hwsA) (hs1.letsEq ▸ hwsB)
        exact ⟨fun res st' h => by
          obtain ⟨hi2, hs2, hde2⟩ := hir.1 res st' h
          exact ⟨hi2, hs1.trans hs2, fun hr => hs1.limEq ▸ hs1.letsEq ▸ hde2 hr⟩,
          fun st' h => by obtain ⟨hi2, hs2⟩ := hir.2 st' h; exact ⟨hi2, hs1.trans hs2⟩⟩
  | etaL ty₁ body₁ m₁ =>
    try dsimp only
    rw [hcs] at hcl
    obtain ⟨ht1, hb1, hwt1, hwb1, haEq⟩ := hcl
    have h1 := ih.etaCert d ty₁ body₁ m₁ b' st hdLe hinv hlim ht1 hb1 hb hwt1 hwb1 hwsB
    cases hr1 : nbeEtaCert fuel taskCtx d ty₁ body₁ m₁ b' st with
    | err st1 =>
      try dsimp only
      obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok b1 st1 =>
      try dsimp only
      obtain ⟨hi1, hs1, hde1⟩ := h1.1 b1 st1 hr1
      cases b1 with
      | true =>
        try dsimp only
        exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ => haEq ▸ hde1 rfl⟩,
               fun _ h => nomatch h⟩
      | false =>
        try dsimp only
        have hir := ih.stuckIrrel d a' b' st1 hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ ha) (hs1.limEq ▸ hs1.letsEq ▸ hb)
          (hs1.letsEq ▸ hwsA) (hs1.letsEq ▸ hwsB)
        exact ⟨fun res st' h => by
          obtain ⟨hi2, hs2, hde2⟩ := hir.1 res st' h
          exact ⟨hi2, hs1.trans hs2, fun hr => hs1.limEq ▸ hs1.letsEq ▸ hde2 hr⟩,
          fun st' h => by obtain ⟨hi2, hs2⟩ := hir.2 st' h; exact ⟨hi2, hs1.trans hs2⟩⟩
  | etaR ty₂ body₂ m₂ =>
    try dsimp only
    rw [hcs] at hcl
    obtain ⟨ht2, hb2, hwt2, hwb2, hbEq⟩ := hcl
    have h1 := ih.etaCert d ty₂ body₂ m₂ a' st hdLe hinv hlim ht2 hb2 ha hwt2 hwb2 hwsA
    cases hr1 : nbeEtaCert fuel taskCtx d ty₂ body₂ m₂ a' st with
    | err st1 =>
      try dsimp only
      obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok b1 st1 =>
      try dsimp only
      obtain ⟨hi1, hs1, hde1⟩ := h1.1 b1 st1 hr1
      cases b1 with
      | true =>
        try dsimp only
        exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ => (hbEq ▸ hde1 rfl).symm⟩,
               fun _ h => nomatch h⟩
      | false =>
        try dsimp only
        have hir := ih.stuckIrrel d a' b' st1 hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ ha) (hs1.limEq ▸ hs1.letsEq ▸ hb)
          (hs1.letsEq ▸ hwsA) (hs1.letsEq ▸ hwsB)
        exact ⟨fun res st' h => by
          obtain ⟨hi2, hs2, hde2⟩ := hir.1 res st' h
          exact ⟨hi2, hs1.trans hs2, fun hr => hs1.limEq ▸ hs1.letsEq ▸ hde2 hr⟩,
          fun st' h => by obtain ⟨hi2, hs2⟩ := hir.2 st' h; exact ⟨hi2, hs1.trans hs2⟩⟩
  | irrel =>
    try dsimp only
    exact ih.stuckIrrel d a' b' st hdLe hinv hlim ha hb hwsA hwsB

end Part1Steps

end Ix.ConIx.Verify
